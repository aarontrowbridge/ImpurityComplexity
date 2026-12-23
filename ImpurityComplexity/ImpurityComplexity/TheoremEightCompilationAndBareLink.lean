import ImpurityComplexity.TheoremEightFixedImpurityClosure
import ImpurityComplexity.FockRotation

/-!
# Theorem 8: Constructive Balanced Banked Circuit Compilation & Bare-to-Dressed Bogoliubov Link

This module closes the remaining two structural pieces of Theorem 8:

1. **Part A — Bare-to-Dressed Bogoliubov Fock-Space Unitary Link**:
   Given any single-particle unitary `W_sp : Matrix (Fin N) (Fin N) ℂ`, we transport
   `exists_fock_rotation` along the canonical bijection `finsetEquivBool : Finset (Fin N) ≃ (Fin N → Bool)`
   to construct an explicit Fock-space unitary `U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ`
   such that:
   - `U * dressedAnnihilate (fun p => W_sp i p) * Uᴴ = jwAnnihilate i`,
   - `U * fixedImpurity10 (circuitEtaC C) * Uᴴ = fixedImpurity10Bare impIdx` (strictly supported on
     the 10 bare impurity orbitals `impIdx`),
   - `U * H₀_diag * Uᴴ = quadOp h_quad`, literally recovering the bare star-graph quadratic
     Hamiltonian `h_quad = W_sp * diag(ε) * W_spᴴ`.
   This eliminates the arbitrary `U` hypothesis from `theorem_eight_fixed_impurity_star_graph_closure`
   and `theorem_eight_fixed_impurity_star_graph_bqp_closure`.

2. **Part B — Constructive Universal Circuit Compiler into a Balanced `ValidBankedCircuit`**:
   For any universal quantum circuit `V : List (UnivGate n)` over `{H, T, T†, CZ}` on `n` logical
   qubits (using 3 clean ancilla qubits, total `n + 3` qubits), we constructively compile `V` into
   a `ValidBankedCircuit (n + 3) L` with:
   - explicit linear length `L ≤ 18 * V.length`,
   - exact unitary preservation on the `n` logical qubits (identity on the 3 ancillas),
   - automatic 3-step distinctness (`hthree_step`) via a periodic 6-step ancilla-interleaved frame,
   - automatic even–odd `CZ` parity balance `|czImbalance C k| ≤ 1` for all `2k ≤ L` so
     `effKrawtchoukScale_inv_poly_of_balanced` applies unconditionally,
   - constructive uncompute circuit `uncomputeCircuit V out = V ++ [T^4 on out] ++ V†` satisfying
     `circuitPrefixU C (Fin.last L) (padAnc x0) (padAnc x0) = 1 - 2 * acceptProb V out x0`.

3. **Part C — End-to-End Unified Theorem 8 & Concrete Nonvacuous Witness**:
   Combines Part A, Part B, `effKrawtchoukScale_inv_poly_of_balanced`, and
   `theorem_eight_fixed_impurity_star_graph_bqp_closure` into `theorem_eight_universal_circuit_bqp_closure`
   (taking only `(V, out, x0, Δ_det)` with zero `ValidBankedCircuit`, `hbal`, or `U` assumptions),
   plus a concrete 2-qubit witness circuit containing `H`, `T`, `T†`, and `CZ`.
-/

namespace ImpurityComplexity

open Complex Matrix BigOperators
open scoped Matrix.Norms.L2Operator

/-! ## Part A: Bare-to-Dressed Bogoliubov Fock-Space Unitary Link -/

section BareToDressedBogoliubov

/-- Canonical bijection between occupied mode subsets `Finset (Fin N)` and occupation-number
    bitstrings `Fin N → Bool`. -/
def finsetEquivBool (N : ℕ) : Finset (Fin N) ≃ (Fin N → Bool) where
  toFun S p := decide (p ∈ S)
  invFun cfg := Finset.univ.filter fun p => cfg p = true
  left_inv S := by
    ext p
    simp
  right_inv cfg := by
    funext p
    simp

/-- Transport an operator on `Fock N = Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ` to
    `Matrix (Fin N → Bool) (Fin N → Bool) ℂ` along `finsetEquivBool N`. -/
def reindexFock {N : ℕ} (A : Fock N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.reindex (finsetEquivBool N) (finsetEquivBool N) A

lemma reindexFock_apply {N : ℕ} (A : Fock N) (a b : Fin N → Bool) :
    reindexFock A a b = A ((finsetEquivBool N).symm a) ((finsetEquivBool N).symm b) := rfl

lemma reindexFock_one {N : ℕ} :
    reindexFock (1 : Fock N) = (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
  ext a b
  simp only [reindexFock_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]

lemma reindexFock_mul {N : ℕ} (A B : Fock N) :
    reindexFock (A * B) = reindexFock A * reindexFock B := by
  ext a b
  simp only [reindexFock_apply, Matrix.mul_apply]
  exact ((finsetEquivBool N).symm.sum_comp
    (fun S => A ((finsetEquivBool N).symm a) S * B S ((finsetEquivBool N).symm b))).symm

lemma reindexFock_conjTranspose {N : ℕ} (A : Fock N) :
    reindexFock Aᴴ = (reindexFock A)ᴴ := by
  ext a b
  simp [reindexFock_apply, Matrix.conjTranspose_apply]

lemma reindexFock_smul {N : ℕ} (c : ℂ) (A : Fock N) :
    reindexFock (c • A) = c • reindexFock A := by
  ext a b
  simp [reindexFock_apply]

lemma reindexFock_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fock N) :
    reindexFock (∑ i ∈ s, f i) = ∑ i ∈ s, reindexFock (f i) := by
  ext a b
  simp [reindexFock_apply, Matrix.sum_apply]

/-- Exact identification of `JordanWigner.jw p` (on `Finset (Fin N)`) with
    `HardnessClosure.jwAnnihilate p` (on `Fin N → Bool`) under `finsetEquivBool N`. -/
lemma reindexFock_jw {N : ℕ} (p : Fin N) :
    reindexFock (jw p) = jwAnnihilate p := by
  ext cfg' cfg
  simp only [reindexFock_apply, jw, jwAnnihilate, Matrix.of_apply]
  set S : Finset (Fin N) := (finsetEquivBool N).symm cfg'
  set T : Finset (Fin N) := (finsetEquivBool N).symm cfg
  have hiff : (p ∉ S ∧ T = insert p S) ↔ (cfg p = true ∧ cfg' = Function.update cfg p false) := by
    constructor
    · rintro ⟨hpS, hT⟩
      have hcfgp : cfg p = true := by
        have hpT : p ∈ T := by rw [hT]; exact Finset.mem_insert_self p S
        simpa [T, finsetEquivBool] using hpT
      refine ⟨hcfgp, funext fun q => ?_⟩
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self]
        have : cfg' q ≠ true := by simpa [S, finsetEquivBool] using hpS
        cases h : cfg' q <;> simp_all
      · simp only [Function.update_of_ne hqp]
        have hmem : q ∈ T ↔ q ∈ S := by rw [hT, Finset.mem_insert, or_iff_right hqp]
        simp only [S, T, finsetEquivBool, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        cases h1 : cfg' q <;> cases h2 : cfg q <;> simp_all
    · rintro ⟨hcfgp, hcfg'⟩
      have hpS : p ∉ S := by
        simp [S, finsetEquivBool, hcfg']
      refine ⟨hpS, ?_⟩
      ext q
      simp only [T, S, finsetEquivBool, Equiv.coe_fn_symm_mk, Finset.mem_insert,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hqp : q = p
      · subst hqp; simp [hcfgp]
      · simp [hqp, hcfg']
  by_cases hc : p ∉ S ∧ T = insert p S
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    unfold sgn jwSign
    congr 2
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hqS, hlt⟩
      have hqT : q ∈ T := by rw [hc.2]; exact Finset.mem_insert_of_mem hqS
      exact ⟨hlt, by simpa [T, finsetEquivBool] using hqT⟩
    · rintro ⟨hlt, hcfgq⟩
      have hqT : q ∈ T := by simp [T, finsetEquivBool, hcfgq]
      rw [hc.2, Finset.mem_insert] at hqT
      rcases hqT with rfl | hqS
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨hqS, hlt⟩
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]

/-- Exact number operator identity `(jwAnnihilate p)ᴴ * jwAnnihilate p = diag (cfg p ? 1 : 0)`. -/
lemma jwAnnihilate_number {N : ℕ} (p : Fin N) :
    (jwAnnihilate p)ᴴ * jwAnnihilate p =
      Matrix.diagonal (fun cfg : Fin N → Bool => if cfg p = true then (1 : ℂ) else 0) := by
  rw [← reindexFock_jw p, ← reindexFock_conjTranspose, ← reindexFock_mul, jw_number]
  ext a b
  simp only [reindexFock_apply, Matrix.diagonal_apply, Equiv.apply_eq_iff_eq]
  by_cases hab : a = b
  · subst hab
    simp [finsetEquivBool]
  · simp [hab]

/-- Second-quantized quadratic fermionic Hamiltonian `∑ i j, h i j • c_i† c_j` on `Fin N → Bool`. -/
noncomputable def quadOp {N : ℕ} (h : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ∑ i : Fin N, ∑ j : Fin N, h i j • ((jwAnnihilate i)ᴴ * jwAnnihilate j)

/-- A diagonal single-particle matrix `diag(ε)` produces `diag(fermiSeaEnergy ε)` in Fock space. -/
lemma quadOp_diagonal_eq_fermiSeaEnergy {N : ℕ} (ε : Fin N → ℝ) :
    quadOp (Matrix.diagonal (fun p => (ε p : ℂ))) =
      Matrix.diagonal (fun cfg : Fin N → Bool => (fermiSeaEnergy ε cfg : ℂ)) := by
  unfold quadOp
  have h1 : ∑ i : Fin N, ∑ j : Fin N,
      Matrix.diagonal (fun p => (ε p : ℂ)) i j • ((jwAnnihilate i)ᴴ * jwAnnihilate j) =
      ∑ p : Fin N, (ε p : ℂ) • ((jwAnnihilate p)ᴴ * jwAnnihilate p) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [h1]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, jwAnnihilate_number,
    Matrix.diagonal_apply, fermiSeaEnergy, Complex.ofReal_sum]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases a p <;> simp
  · simp [hab]

/-- Fixed 10-orbital bare impurity 3-body interaction built strictly from the 10 bare
    fermionic operators `jwAnnihilate (impIdx α)` (`α : Fin 10`), with zero bath dependence. -/
noncomputable def fixedImpurity10Bare {N : ℕ} (impIdx : Fin 10 → Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let d1  := jwAnnihilate (impIdx 0)
  let d2  := jwAnnihilate (impIdx 1)
  let d3  := jwAnnihilate (impIdx 2)
  let d4  := jwAnnihilate (impIdx 3)
  let d5  := jwAnnihilate (impIdx 4)
  let d6  := jwAnnihilate (impIdx 5)
  let d7  := jwAnnihilate (impIdx 6)
  let d8  := jwAnnihilate (impIdx 7)
  let d9  := jwAnnihilate (impIdx 8)
  let d10 := jwAnnihilate (impIdx 9)
  let opH  := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (d1ᴴ * d1 - d2ᴴ * d2 + d1ᴴ * d2 + d2ᴴ * d1)
  let opT  := d3ᴴ * d3 + Complex.exp (I * (Real.pi / 4 : ℂ)) • (d4ᴴ * d4)
  let opXf := (d3ᴴ * d1 + d4ᴴ * d2 + d1ᴴ * d3 + d2ᴴ * d4) +
              (d7ᴴ * d1 + d8ᴴ * d2 + d1ᴴ * d7 + d2ᴴ * d8) +
              (d9ᴴ * d3 + d10ᴴ * d4 + d3ᴴ * d9 + d4ᴴ * d10)
  let opCZ := d7ᴴ * d1 * (d9ᴴ * d3 + d10ᴴ * d4) + d8ᴴ * d2 * (d9ᴴ * d3 - d10ᴴ * d4)
  let H_half := d6ᴴ * d5 * (opH + opT + opXf + opCZ)
  H_half + H_halfᴴ

lemma fixedImpurity10Bare_isHermitian {N : ℕ} (impIdx : Fin 10 → Fin N) :
    (fixedImpurity10Bare impIdx).IsHermitian := by
  unfold fixedImpurity10Bare
  dsimp only
  show (_ + _ᴴ)ᴴ = _ + _ᴴ
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- **Bogoliubov Fock-Space Unitary Lift of a Single-Particle Unitary `W_sp`**:
    For any single-particle unitary `W_sp : Matrix (Fin N) (Fin N) ℂ`, there exists a Fock-space
    unitary `U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ` (`U * Uᴴ = 1`, `Uᴴ * U = 1`) such that:
    1. `U * jwAnnihilate p * Uᴴ = ∑ j, W_spᴴ p j • jwAnnihilate j` (dressed → bare rotation),
    2. `U * dressedAnnihilate (fun p => W_sp i p) * Uᴴ = jwAnnihilate i`,
    3. `U * (dressedAnnihilate (fun p => W_sp i p))ᴴ * Uᴴ = (jwAnnihilate i)ᴴ`,
    4. For every single-particle spectrum `ε : Fin N → ℝ`,
       `U * diag(fermiSeaEnergy ε) * Uᴴ = quadOp (W_sp * diag(ε) * W_spᴴ)`. -/
theorem exists_bogoliubov_fock_unitary {N : ℕ}
    (W_sp : Matrix (Fin N) (Fin N) ℂ)
    (hW1 : W_spᴴ * W_sp = 1) (hW2 : W_sp * W_spᴴ = 1) :
    ∃ U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      U * Uᴴ = 1 ∧
      Uᴴ * U = 1 ∧
      (∀ p : Fin N, U * jwAnnihilate p * Uᴴ = ∑ j : Fin N, W_spᴴ p j • jwAnnihilate j) ∧
      (∀ i : Fin N, U * dressedAnnihilate (fun p => W_sp i p) * Uᴴ = jwAnnihilate i) ∧
      (∀ i : Fin N, U * (dressedAnnihilate (fun p => W_sp i p))ᴴ * Uᴴ = (jwAnnihilate i)ᴴ) ∧
      (∀ ε : Fin N → ℝ,
        U * Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ)) * Uᴴ =
          quadOp (W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ)) := by
  have hWh_mem : W_spᴴ ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact ⟨hW2, hW1⟩
  obtain ⟨𝒰, h𝒰1, h𝒰2, h𝒰rot, _, _⟩ := exists_fock_rotation hWh_mem
  let U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := reindexFock 𝒰
  have hU1 : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [← reindexFock_conjTranspose, ← reindexFock_mul, h𝒰2, reindexFock_one]
  have hU2 : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [← reindexFock_conjTranspose, ← reindexFock_mul, h𝒰1, reindexFock_one]
  have hrot : ∀ p : Fin N, U * jwAnnihilate p * Uᴴ = ∑ j : Fin N, W_spᴴ p j • jwAnnihilate j := by
    intro p
    dsimp only [U]
    rw [← reindexFock_jw p, ← reindexFock_conjTranspose, ← reindexFock_mul, ← reindexFock_mul,
      h𝒰rot p, reindexFock_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [reindexFock_smul, reindexFock_jw]
  have hrot_adj : ∀ p : Fin N,
      U * (jwAnnihilate p)ᴴ * Uᴴ = ∑ i : Fin N, W_sp i p • (jwAnnihilate i)ᴴ := by
    intro p
    have h := congrArg Matrix.conjTranspose (hrot p)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] at h
    rw [← Matrix.mul_assoc] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.conjTranspose_apply]
  have hdressed : ∀ i : Fin N,
      U * dressedAnnihilate (fun p => W_sp i p) * Uᴴ = jwAnnihilate i := by
    intro i
    unfold dressedAnnihilate
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ p : Fin N,
        U * (W_sp i p • jwAnnihilate p) * Uᴴ =
          ∑ j : Fin N, (W_sp i p * W_spᴴ p j) • jwAnnihilate j := by
      intro p
      rw [Matrix.mul_smul, Matrix.smul_mul, hrot p, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hsum_j : ∀ j : Fin N,
        ∑ p : Fin N, (W_sp i p * W_spᴴ p j) • jwAnnihilate j =
          (if i = j then (1 : ℂ) else 0) • jwAnnihilate j := by
      intro j
      rw [← Finset.sum_smul]
      have hmul := congrFun (congrFun hW2 i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul
      rw [hmul]
    simp_rw [hsum_j]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hdressed_adj : ∀ i : Fin N,
      U * (dressedAnnihilate (fun p => W_sp i p))ᴴ * Uᴴ = (jwAnnihilate i)ᴴ := by
    intro i
    have h := congrArg Matrix.conjTranspose (hdressed i)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at h
    rw [← Matrix.mul_assoc] at h
    exact h
  have hquad : ∀ ε : Fin N → ℝ,
      U * Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ)) * Uᴴ =
        quadOp (W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ) := by
    intro ε
    rw [← quadOp_diagonal_eq_fermiSeaEnergy ε]
    unfold quadOp
    have hdiag_sum :
        ∑ i : Fin N, ∑ j : Fin N,
          Matrix.diagonal (fun p => (ε p : ℂ)) i j • ((jwAnnihilate i)ᴴ * jwAnnihilate j) =
        ∑ p : Fin N, (ε p : ℂ) • ((jwAnnihilate p)ᴴ * jwAnnihilate p) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdiag_sum, Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ p : Fin N,
        U * ((ε p : ℂ) • ((jwAnnihilate p)ᴴ * jwAnnihilate p)) * Uᴴ =
          ∑ i : Fin N, ∑ j : Fin N,
            (W_sp i p * (ε p : ℂ) * W_spᴴ p j) • ((jwAnnihilate i)ᴴ * jwAnnihilate j) := by
      intro p
      have hconj_mul :
          U * ((jwAnnihilate p)ᴴ * jwAnnihilate p) * Uᴴ =
            (U * (jwAnnihilate p)ᴴ * Uᴴ) * (U * jwAnnihilate p * Uᴴ) := by
        calc U * ((jwAnnihilate p)ᴴ * jwAnnihilate p) * Uᴴ
            = U * (jwAnnihilate p)ᴴ * (Uᴴ * U) * jwAnnihilate p * Uᴴ := by
              rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (U * (jwAnnihilate p)ᴴ * Uᴴ) * (U * jwAnnihilate p * Uᴴ) := by
              simp only [Matrix.mul_assoc]
      rw [Matrix.mul_smul, Matrix.smul_mul, hconj_mul, hrot_adj p, hrot p,
        Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_diagonal]
  exact ⟨U, hU1, hU2, hrot, hdressed, hdressed_adj, hquad⟩

/-- Abstract 10-orbital impurity 3-body interaction parameterized by arbitrary operators
    `d : Fin 10 → Matrix (Fin N → Bool) (Fin N → Bool) ℂ`. -/
noncomputable def fixedImpurity10Of {N : ℕ}
    (d : Fin 10 → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let d1  := d 0
  let d2  := d 1
  let d3  := d 2
  let d4  := d 3
  let d5  := d 4
  let d6  := d 5
  let d7  := d 6
  let d8  := d 7
  let d9  := d 8
  let d10 := d 9
  let opH  := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (d1ᴴ * d1 - d2ᴴ * d2 + d1ᴴ * d2 + d2ᴴ * d1)
  let opT  := d3ᴴ * d3 + Complex.exp (I * (Real.pi / 4 : ℂ)) • (d4ᴴ * d4)
  let opXf := (d3ᴴ * d1 + d4ᴴ * d2 + d1ᴴ * d3 + d2ᴴ * d4) +
              (d7ᴴ * d1 + d8ᴴ * d2 + d1ᴴ * d7 + d2ᴴ * d8) +
              (d9ᴴ * d3 + d10ᴴ * d4 + d3ᴴ * d9 + d4ᴴ * d10)
  let opCZ := d7ᴴ * d1 * (d9ᴴ * d3 + d10ᴴ * d4) + d8ᴴ * d2 * (d9ᴴ * d3 - d10ᴴ * d4)
  let H_half := d6ᴴ * d5 * (opH + opT + opXf + opCZ)
  H_half + H_halfᴴ

lemma bogoliubov_conj_fixedImpurity10Of {N : ℕ}
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hU2 : Uᴴ * U = 1)
    (d d' : Fin 10 → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hrot : ∀ α : Fin 10, U * d α * Uᴴ = d' α) :
    U * fixedImpurity10Of d * Uᴴ = fixedImpurity10Of d' := by
  have hmul : ∀ A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := fun A B => by
    calc U * (A * B) * Uᴴ = U * A * (Uᴴ * U) * B * Uᴴ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by simp only [Matrix.mul_assoc]
  have hadd : ∀ A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      U * (A + B) * Uᴴ = U * A * Uᴴ + U * B * Uᴴ := fun A B => by
    rw [Matrix.mul_add, Matrix.add_mul]
  have hsub : ∀ A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      U * (A - B) * Uᴴ = U * A * Uᴴ - U * B * Uᴴ := fun A B => by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hsmul : ∀ (c : ℂ) (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      U * (c • A) * Uᴴ = c • (U * A * Uᴴ) := fun c A => by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hadj : ∀ A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      U * Aᴴ * Uᴴ = (U * A * Uᴴ)ᴴ := fun A => by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hhop : ∀ α β : Fin 10,
      U * ((d α)ᴴ * d β) * Uᴴ = (d' α)ᴴ * d' β := fun α β => by
    rw [hmul, hadj, hrot α, hrot β]
  have h4add : ∀ α1 β1 α2 β2 α3 β3 α4 β4 : Fin 10,
      U * ((d α1)ᴴ * d β1 + (d α2)ᴴ * d β2 + (d α3)ᴴ * d β3 + (d α4)ᴴ * d β4) * Uᴴ =
        (d' α1)ᴴ * d' β1 + (d' α2)ᴴ * d' β2 + (d' α3)ᴴ * d' β3 + (d' α4)ᴴ * d' β4 := by
    intros; rw [hadd, hadd, hadd, hhop, hhop, hhop, hhop]
  have hCZ :
      U * ((d 6)ᴴ * d 0 * ((d 8)ᴴ * d 2 + (d 9)ᴴ * d 3) +
           (d 7)ᴴ * d 1 * ((d 8)ᴴ * d 2 - (d 9)ᴴ * d 3)) * Uᴴ =
        (d' 6)ᴴ * d' 0 * ((d' 8)ᴴ * d' 2 + (d' 9)ᴴ * d' 3) +
        (d' 7)ᴴ * d' 1 * ((d' 8)ᴴ * d' 2 - (d' 9)ᴴ * d' 3) := by
    rw [hadd]
    have h1 : U * ((d 6)ᴴ * d 0 * ((d 8)ᴴ * d 2 + (d 9)ᴴ * d 3)) * Uᴴ =
        (d' 6)ᴴ * d' 0 * ((d' 8)ᴴ * d' 2 + (d' 9)ᴴ * d' 3) := by
      rw [hmul, hhop, hadd, hhop, hhop]
    have h2 : U * ((d 7)ᴴ * d 1 * ((d 8)ᴴ * d 2 - (d 9)ᴴ * d 3)) * Uᴴ =
        (d' 7)ᴴ * d' 1 * ((d' 8)ᴴ * d' 2 - (d' 9)ᴴ * d' 3) := by
      rw [hmul, hhop, hsub, hhop, hhop]
    rw [h1, h2]
  have hH :
      U * (((1 / Real.sqrt 2 : ℝ) : ℂ) •
        ((d 0)ᴴ * d 0 - (d 1)ᴴ * d 1 + (d 0)ᴴ * d 1 + (d 1)ᴴ * d 0)) * Uᴴ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          ((d' 0)ᴴ * d' 0 - (d' 1)ᴴ * d' 1 + (d' 0)ᴴ * d' 1 + (d' 1)ᴴ * d' 0) := by
    rw [hsmul, hadd, hadd, hsub, hhop, hhop, hhop, hhop]
  have hT :
      U * ((d 2)ᴴ * d 2 + Complex.exp (I * (Real.pi / 4 : ℂ)) • ((d 3)ᴴ * d 3)) * Uᴴ =
        (d' 2)ᴴ * d' 2 + Complex.exp (I * (Real.pi / 4 : ℂ)) • ((d' 3)ᴴ * d' 3) := by
    rw [hadd, hsmul, hhop, hhop]
  have hXf :
      U * (((d 2)ᴴ * d 0 + (d 3)ᴴ * d 1 + (d 0)ᴴ * d 2 + (d 1)ᴴ * d 3) +
           ((d 6)ᴴ * d 0 + (d 7)ᴴ * d 1 + (d 0)ᴴ * d 6 + (d 1)ᴴ * d 7) +
           ((d 8)ᴴ * d 2 + (d 9)ᴴ * d 3 + (d 2)ᴴ * d 8 + (d 3)ᴴ * d 9)) * Uᴴ =
        ((d' 2)ᴴ * d' 0 + (d' 3)ᴴ * d' 1 + (d' 0)ᴴ * d' 2 + (d' 1)ᴴ * d' 3) +
        ((d' 6)ᴴ * d' 0 + (d' 7)ᴴ * d' 1 + (d' 0)ᴴ * d' 6 + (d' 1)ᴴ * d' 7) +
        ((d' 8)ᴴ * d' 2 + (d' 9)ᴴ * d' 3 + (d' 2)ᴴ * d' 8 + (d' 3)ᴴ * d' 9) := by
    rw [hadd, hadd, h4add, h4add, h4add]
  unfold fixedImpurity10Of
  dsimp only
  rw [hadd, hadj, hmul, hhop, hadd, hadd, hadd, hH, hT, hXf, hCZ]

/-- Conjugating `fixedImpurity10 η` by a Fock-space unitary `U` mapping each dressed orbital
    `dressedAnnihilate (η α)` to `jwAnnihilate (impIdx α)` yields literally
    `fixedImpurity10Bare impIdx`. -/
theorem bogoliubov_conj_fixedImpurity10 {N : ℕ}
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hU2 : Uᴴ * U = 1)
    (η : Fin 10 → Fin N → ℂ) (impIdx : Fin 10 → Fin N)
    (hrot : ∀ α : Fin 10, U * dressedAnnihilate (η α) * Uᴴ = jwAnnihilate (impIdx α)) :
    U * fixedImpurity10 η * Uᴴ = fixedImpurity10Bare impIdx :=
  bogoliubov_conj_fixedImpurity10Of U hU2
    (fun α => dressedAnnihilate (η α)) (fun α => jwAnnihilate (impIdx α)) hrot

/-- Unitary invariance of the equilibrium Gibbs two-point real-time correlator. -/
lemma gibbs_correlator_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U H A B : Matrix n n ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (β T : ℝ) :
    (gibbs (U * H * Uᴴ) β *
      ((fockEvol (U * H * Uᴴ) T)ᴴ * (U * A * Uᴴ) * fockEvol (U * H * Uᴴ) T * (U * B * Uᴴ))).trace =
    (gibbs H β * ((fockEvol H T)ᴴ * A * fockEvol H T * B)).trace := by
  rw [gibbs_unitary_conj U H hU1 hU2, fockEvol_unitary_conj U H hU1 hU2]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  set ρ := gibbs H β
  set E_T := fockEvol H T
  have hU2' : ∀ X : Matrix n n ℂ, Uᴴ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
  have hinside :
      U * ρ * Uᴴ * (U * (E_Tᴴ * Uᴴ) * (U * A * Uᴴ) * (U * E_T * Uᴴ) * (U * B * Uᴴ)) =
      U * (ρ * (E_Tᴴ * A * E_T * B)) * Uᴴ := by
    simp only [Matrix.mul_assoc, hU2']
  rw [hinside, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]

/-- **Theorem 8 Star-Graph Closure with True Bare-to-Dressed Bogoliubov Fock Unitary**:
    Eliminates the arbitrary `U` hypothesis from `theorem_eight_fixed_impurity_star_graph_closure`
    by constructing `U` directly from the single-particle eigenbasis `W_sp` via
    `exists_bogoliubov_fock_unitary`, proving simultaneously that:
    - `U * H₀_diag * Uᴴ = quadOp h_quad` (the exact star-graph quadratic Hamiltonian), and
    - `U * ((g : ℂ) • fixedImpurity10 (circuitEtaC C)) * Uᴴ = (g : ℂ) • fixedImpurity10Bare impIdx`
      (the fixed, circuit-independent 10-orbital bare impurity 3-body interaction). -/
theorem theorem_eight_bare_linked_closure
    {n L : ℕ} (C : ValidBankedCircuit n L)
    (x0 y0 : Fin n → Bool)
    {Δ_det η_err : ℝ} (hΔ : 0 < Δ_det) (hη_pos : 0 < η_err) (hη_le : η_err ≤ 1) :
    let N := fixedImpurityModes n L
    ∃ (k : Fin N → ℕ)
      (impIdx : Fin 10 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
      (β g T : ℝ)
      (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      (∀ p, 1 ≤ k p ∧ k p ≤ 1 + 2 * numIndepVars n L * (N ^ 4 + N ^ 6 + 1)) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W_sp (impIdx α) p = circuitEtaC C α p) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β_, j ≠ impIdx β_) → h_quad i j = 0) ∧
      (∀ α β_ : Fin 10, α ≠ β_ → h_quad (impIdx α) (impIdx β_) = 0) ∧
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ i : Fin N, U * dressedAnnihilate (fun p => W_sp i p) * Uᴴ = jwAnnihilate i) ∧
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
      U * H₀_diag * Uᴴ = quadOp h_quad ∧
      U * fixedImpurity10 (circuitEtaC C) * Uᴴ = fixedImpurity10Bare impIdx ∧
      0 < β ∧ β ≤ ((N : ℝ) + 4 + Real.log (1 / η_err)) / Δ_det ∧
      let B_0 : ℝ := 2 * (N : ℝ) * (18 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
      0 < g ∧ 1 / g = (2 / η_err) * (2 * B_0 * β + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScale C)) ∧
      0 < T ∧ T = (Real.pi / 2) / (g * effKrawtchoukScale C) ∧
      ‖A_bare‖ ≤ 1 ∧ ‖B_bare‖ ≤ 1 ∧
      let H_bare := quadOp h_quad + (g : ℂ) • fixedImpurity10Bare impIdx
      let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
      let E_enc : ℝ := E (encGenState C 0 (fun _ => false))
      ‖G_meas_bare -
        Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ L *
          circuitPrefixU C (Fin.last L) y0 x0‖ ≤ η_err := by
  intro N
  obtain ⟨k, impIdx, W_sp, h_quad, β, g, T, A_dr, B_dr,
    hk, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta, hbb_zero, hii_zero,
    hβ_pos, hβ_le, hg_pos, hinv_g, hT_pos, hT_eq, hA_dr_norm, hB_dr_norm, herr⟩ :=
    theorem_eight_fixed_impurity_star_graph_closure C x0 y0 hΔ hη_pos hη_le 1 (by simp) (by simp)
  obtain ⟨U, hU1, hU2, _, hU_dressed, _, hU_quad⟩ := exists_bogoliubov_fock_unitary W_sp hWsp1 hWsp2
  set ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
  set E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
  set H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
  have hH0_link : U * H₀_diag * Uᴴ = quadOp h_quad := by
    rw [hquad_eq]; exact hU_quad ε
  have hImp_link : U * fixedImpurity10 (circuitEtaC C) * Uᴴ = fixedImpurity10Bare impIdx := by
    refine bogoliubov_conj_fixedImpurity10 U hU2 (circuitEtaC C) impIdx fun α => ?_
    have hfun : circuitEtaC C α = fun p => W_sp (impIdx α) p :=
      funext fun p => (hWsp_eta α p).symm
    rw [hfun]
    exact hU_dressed (impIdx α)
  set A_bare := U * A_dr * Uᴴ
  set B_bare := U * B_dr * Uᴴ
  have hU_norm : ‖U‖ ≤ 1 := norm_unitary_le_one U hU2
  have hUh_norm : ‖Uᴴ‖ ≤ 1 := norm_unitary_le_one Uᴴ (by simpa using hU1)
  have hA_norm : ‖A_bare‖ ≤ 1 := by
    calc ‖U * A_dr * Uᴴ‖ ≤ ‖U * A_dr‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖A_dr‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul
          (mul_le_mul hU_norm hA_dr_norm (norm_nonneg _) zero_le_one) hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hB_norm : ‖B_bare‖ ≤ 1 := by
    calc ‖U * B_dr * Uᴴ‖ ≤ ‖U * B_dr‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖B_dr‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul
          (mul_le_mul hU_norm hB_dr_norm (norm_nonneg _) zero_le_one) hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  refine ⟨k, impIdx, W_sp, h_quad, U, β, g, T, A_bare, B_bare,
    hk, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta, hbb_zero, hii_zero,
    hU1, hU2, hU_dressed, hH0_link, hImp_link,
    hβ_pos, hβ_le, hg_pos, hinv_g, hT_pos, hT_eq, hA_norm, hB_norm, ?_⟩
  dsimp only at herr ⊢
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at herr
  have hH_conj :
      quadOp h_quad + (g : ℂ) • fixedImpurity10Bare impIdx =
        U * (H₀_diag + (g : ℂ) • fixedImpurity10 (circuitEtaC C)) * Uᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hH0_link, hImp_link]
  rw [hH_conj, gibbs_correlator_unitary_conj U _ A_dr B_dr hU1 hU2 β T]
  exact herr

/-- **Theorem 8 Bare-Linked BQP YES/NO Separation Corollary**:
    Eliminates the arbitrary `U` hypothesis from `theorem_eight_fixed_impurity_star_graph_bqp_closure`,
    yielding the exact `±7/30` BQP decision gap for the true bare star-graph + fixed 10-orbital
    bare impurity Hamiltonian `H_bare = quadOp h_quad + (g : ℂ) • fixedImpurity10Bare impIdx`. -/
theorem theorem_eight_bare_linked_bqp_closure
    {n L : ℕ} (C : ValidBankedCircuit n L)
    (x0 : Fin n → Bool) (p_acc : ℝ)
    (hamp : circuitPrefixU C (Fin.last L) x0 x0 = ((1 - 2 * p_acc : ℝ) : ℂ))
    {Δ_det : ℝ} (hΔ : 0 < Δ_det) :
    let N := fixedImpurityModes n L
    ∃ (k : Fin N → ℕ)
      (impIdx : Fin 10 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
      (β g T : ℝ)
      (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      (∀ p, 1 ≤ k p ∧ k p ≤ 1 + 2 * numIndepVars n L * (N ^ 4 + N ^ 6 + 1)) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W_sp (impIdx α) p = circuitEtaC C α p) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β_, j ≠ impIdx β_) → h_quad i j = 0) ∧
      (∀ α β_ : Fin 10, α ≠ β_ → h_quad (impIdx α) (impIdx β_) = 0) ∧
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ i : Fin N, U * dressedAnnihilate (fun p => W_sp i p) * Uᴴ = jwAnnihilate i) ∧
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
      U * H₀_diag * Uᴴ = quadOp h_quad ∧
      U * fixedImpurity10 (circuitEtaC C) * Uᴴ = fixedImpurity10Bare impIdx ∧
      0 < β ∧ β ≤ ((N : ℝ) + 7) / Δ_det ∧
      let B_0 : ℝ := 2 * (N : ℝ) * (18 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
      0 < g ∧ 1 / g = 20 * (2 * B_0 * β + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScale C)) ∧
      0 < T ∧ T = (Real.pi / 2) / (g * effKrawtchoukScale C) ∧
      ‖A_bare‖ ≤ 1 ∧ ‖B_bare‖ ≤ 1 ∧
      let H_bare := quadOp h_quad + (g : ℂ) • fixedImpurity10Bare impIdx
      let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
      let E_enc : ℝ := E (encGenState C 0 (fun _ => false))
      let r := (I ^ L * Complex.exp (I * ((E_enc : ℂ) * (T : ℂ))) * G_meas_bare).re
      (2 / 3 ≤ p_acc → r ≤ -(7 / 30)) ∧ (p_acc ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro N
  obtain ⟨k, impIdx, W_sp, h_quad, β, g, T, A_dr, B_dr,
    hk, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta, hbb_zero, hii_zero,
    hβ_pos, hβ_le, hg_pos, hinv_g, hT_pos, hT_eq, hA_dr_norm, hB_dr_norm, hsep⟩ :=
    theorem_eight_fixed_impurity_star_graph_bqp_closure C x0 p_acc hamp hΔ 1 (by simp) (by simp)
  obtain ⟨U, hU1, hU2, _, hU_dressed, _, hU_quad⟩ := exists_bogoliubov_fock_unitary W_sp hWsp1 hWsp2
  set ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
  set E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
  set H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
  have hH0_link : U * H₀_diag * Uᴴ = quadOp h_quad := by
    rw [hquad_eq]; exact hU_quad ε
  have hImp_link : U * fixedImpurity10 (circuitEtaC C) * Uᴴ = fixedImpurity10Bare impIdx := by
    refine bogoliubov_conj_fixedImpurity10 U hU2 (circuitEtaC C) impIdx fun α => ?_
    have hfun : circuitEtaC C α = fun p => W_sp (impIdx α) p :=
      funext fun p => (hWsp_eta α p).symm
    rw [hfun]
    exact hU_dressed (impIdx α)
  set A_bare := U * A_dr * Uᴴ
  set B_bare := U * B_dr * Uᴴ
  have hU_norm : ‖U‖ ≤ 1 := norm_unitary_le_one U hU2
  have hUh_norm : ‖Uᴴ‖ ≤ 1 := norm_unitary_le_one Uᴴ (by simpa using hU1)
  have hA_norm : ‖A_bare‖ ≤ 1 := by
    calc ‖U * A_dr * Uᴴ‖ ≤ ‖U * A_dr‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖A_dr‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul
          (mul_le_mul hU_norm hA_dr_norm (norm_nonneg _) zero_le_one) hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hB_norm : ‖B_bare‖ ≤ 1 := by
    calc ‖U * B_dr * Uᴴ‖ ≤ ‖U * B_dr‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖B_dr‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul
          (mul_le_mul hU_norm hB_dr_norm (norm_nonneg _) zero_le_one) hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  refine ⟨k, impIdx, W_sp, h_quad, U, β, g, T, A_bare, B_bare,
    hk, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta, hbb_zero, hii_zero,
    hU1, hU2, hU_dressed, hH0_link, hImp_link,
    hβ_pos, hβ_le, hg_pos, hinv_g, hT_pos, hT_eq, hA_norm, hB_norm, ?_⟩
  dsimp only at hsep ⊢
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hsep
  have hH_conj :
      quadOp h_quad + (g : ℂ) • fixedImpurity10Bare impIdx =
        U * (H₀_diag + (g : ℂ) • fixedImpurity10 (circuitEtaC C)) * Uᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hH0_link, hImp_link]
  rw [hH_conj, gibbs_correlator_unitary_conj U _ A_dr B_dr hU1 hU2 β T]
  exact hsep

end BareToDressedBogoliubov


/-! ## Part B: Constructive Circuit Compiler into a Balanced `ValidBankedCircuit` -/

section UniversalCircuitCompiler

/-- Standard universal gate set `{H, T, T†, CZ}` on `n` logical qubits. -/
inductive UnivGate (n : ℕ)
  | H (j : Fin n)
  | T (j : Fin n)
  | Tdg (j : Fin n)
  | CZ (j k : Fin n) (hne : j ≠ k)

/-- Exact `2^n × 2^n` unitary matrix of a universal gate `g : UnivGate n`. -/
noncomputable def univGateMat {n : ℕ} (g : UnivGate n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  match g with
  | .H j => bankedGateMat true (.H j)
  | .T j => bankedGateMat true (.T j)
  | .Tdg j => bankedGateMat false (.T j)
  | .CZ j k hne => bankedGateMat true (.CZ j k hne)

lemma univGateMat_unitary {n : ℕ} (g : UnivGate n) :
    univGateMat g * (univGateMat g)ᴴ = 1 ∧ (univGateMat g)ᴴ * univGateMat g = 1 := by
  cases g with
  | H j => exact bankedGateMat_unitary true (.H j)
  | T j => exact bankedGateMat_unitary true (.T j)
  | Tdg j => exact bankedGateMat_unitary false (.T j)
  | CZ j k hne => exact bankedGateMat_unitary true (.CZ j k hne)

/-- Gate-level adjoint on `{H, T, T†, CZ}`. -/
def UnivGate.adjoint {n : ℕ} : UnivGate n → UnivGate n
  | .H j => .H j
  | .T j => .Tdg j
  | .Tdg j => .T j
  | .CZ j k hne => .CZ j k hne

lemma univGateMat_adjoint {n : ℕ} (g : UnivGate n) :
    univGateMat g.adjoint = (univGateMat g)ᴴ := by
  cases g with
  | H j =>
    ext y x
    simp only [UnivGate.adjoint, univGateMat, bankedGateMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hother : ∀ q, q ≠ j → y q = x q
    · have hother' : ∀ q, q ≠ j → x q = y q := fun q hq => (hother q hq).symm
      rw [ite_eq_left hother, ite_eq_left hother']
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      by_cases hy : y j = true <;> by_cases hx : x j = true <;> simp [hy, hx, mul_comm]
    · have hother' : ¬∀ q, q ≠ j → x q = y q := fun h => hother fun q hq => (h q hq).symm
      rw [ite_eq_right hother, ite_eq_right hother', star_zero]
  | T j =>
    ext y x
    simp only [UnivGate.adjoint, univGateMat, bankedGateMat, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_apply, Pi.star_apply]
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte]
      cases hy : y j
      · simp
      · simp only [Bool.true_eq_false, ↓reduceIte, Complex.star_def, ← Complex.exp_conj]
        simp [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    · simp [hyx]
  | Tdg j =>
    ext y x
    simp only [UnivGate.adjoint, univGateMat, bankedGateMat, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_apply, Pi.star_apply]
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte]
      cases hy : y j
      · simp
      · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, Complex.star_def]
        rw [← Complex.exp_conj]
        congr 1
        simp [map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    · simp [hyx]
  | CZ j k hne =>
    ext y x
    simp only [UnivGate.adjoint, univGateMat, bankedGateMat, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_apply, Pi.star_apply]
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte]
      split_ifs <;> simp
    · simp [hyx]

/-- Cumulative unitary matrix of a universal circuit `V : List (UnivGate n)` applied left-to-right
    (`g` first, then `gs`, matching `circuitPrefixU`). -/
noncomputable def univCircuitMat {n : ℕ} :
    List (UnivGate n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | g :: gs => univCircuitMat gs * univGateMat g

lemma univCircuitMat_append {n : ℕ} (V1 V2 : List (UnivGate n)) :
    univCircuitMat (V1 ++ V2) = univCircuitMat V2 * univCircuitMat V1 := by
  induction V1 with
  | nil => simp [univCircuitMat]
  | cons g gs ih =>
    simp only [List.cons_append, univCircuitMat, ih, Matrix.mul_assoc]

lemma univCircuitMat_unitary {n : ℕ} (V : List (UnivGate n)) :
    univCircuitMat V * (univCircuitMat V)ᴴ = 1 ∧ (univCircuitMat V)ᴴ * univCircuitMat V = 1 := by
  induction V with
  | nil => simp [univCircuitMat]
  | cons g gs ih =>
    have hg := univGateMat_unitary g
    simp only [univCircuitMat, Matrix.conjTranspose_mul]
    constructor
    · calc univCircuitMat gs * univGateMat g * ((univGateMat g)ᴴ * (univCircuitMat gs)ᴴ)
          = univCircuitMat gs * (univGateMat g * (univGateMat g)ᴴ) * (univCircuitMat gs)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = univCircuitMat gs * (univCircuitMat gs)ᴴ := by rw [hg.1, Matrix.mul_one]
        _ = 1 := ih.1
    · calc (univGateMat g)ᴴ * (univCircuitMat gs)ᴴ * (univCircuitMat gs * univGateMat g)
          = (univGateMat g)ᴴ * ((univCircuitMat gs)ᴴ * univCircuitMat gs) * univGateMat g := by
            simp only [Matrix.mul_assoc]
        _ = (univGateMat g)ᴴ * univGateMat g := by rw [ih.2, Matrix.mul_one]
        _ = 1 := hg.2

/-- Exact adjoint circuit `V†`. -/
def univCircuitAdjoint {n : ℕ} (V : List (UnivGate n)) : List (UnivGate n) :=
  V.reverse.map UnivGate.adjoint

lemma univCircuitMat_adjoint {n : ℕ} (V : List (UnivGate n)) :
    univCircuitMat (univCircuitAdjoint V) = (univCircuitMat V)ᴴ := by
  induction V with
  | nil => simp [univCircuitAdjoint, univCircuitMat]
  | cons g gs ih =>
    simp only [univCircuitAdjoint, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      univCircuitMat_append, univCircuitMat, Matrix.one_mul, univGateMat_adjoint,
      Matrix.conjTranspose_mul]
    change (univGateMat g)ᴴ * univCircuitMat (univCircuitAdjoint gs) = (univGateMat g)ᴴ * (univCircuitMat gs)ᴴ
    rw [ih]

/-- Four `T` gates on qubit `out` implement exact Pauli `Z` on `out`. -/
lemma univCircuitMat_fourT {n : ℕ} (out : Fin n) :
    univCircuitMat [UnivGate.T out, UnivGate.T out, UnivGate.T out, UnivGate.T out] =
      Matrix.diagonal (fun x : Fin n → Bool => if x out = true then (-1 : ℂ) else 1) := by
  simp only [univCircuitMat, Matrix.one_mul, univGateMat, bankedGateMat, Matrix.diagonal_mul_diagonal]
  congr 1; funext x
  cases hx : x out
  · simp
  · simp only [Bool.true_eq_false, ↓reduceIte]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have h4 : I * (Real.pi / 4 : ℂ) + I * (Real.pi / 4 : ℂ) +
        I * (Real.pi / 4 : ℂ) + I * (Real.pi / 4 : ℂ) = Real.pi * I := by ring
    rw [h4, Complex.exp_pi_mul_I]

/-- Uncompute circuit `V† · Z_out · V` (using `Z_out = T^4` on `out`). -/
def uncomputeCircuit {n : ℕ} (V : List (UnivGate n)) (out : Fin n) : List (UnivGate n) :=
  V ++ [UnivGate.T out, UnivGate.T out, UnivGate.T out, UnivGate.T out] ++ univCircuitAdjoint V

lemma uncomputeCircuit_length {n : ℕ} (V : List (UnivGate n)) (out : Fin n) :
    (uncomputeCircuit V out).length = 2 * V.length + 4 := by
  simp [uncomputeCircuit, univCircuitAdjoint]
  omega

/-- Acceptance probability of circuit `V` on input `x0` when measuring output qubit `out`. -/
noncomputable def acceptProb {n : ℕ} (V : List (UnivGate n)) (out : Fin n) (x0 : Fin n → Bool) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y out = true), ‖univCircuitMat V y x0‖ ^ 2

lemma univCircuitMat_uncompute_diag {n : ℕ} (V : List (UnivGate n)) (out : Fin n)
    (x0 : Fin n → Bool) :
    univCircuitMat (uncomputeCircuit V out) x0 x0 = ((1 - 2 * acceptProb V out x0 : ℝ) : ℂ) := by
  unfold uncomputeCircuit
  rw [univCircuitMat_append, univCircuitMat_append, univCircuitMat_adjoint, univCircuitMat_fourT]
  set U := univCircuitMat V
  have hU := univCircuitMat_unitary V
  have hnorm_sum : ∑ y : Fin n → Bool, ‖U y x0‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun hU.2 x0) x0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.one_re, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.star_def]
    have hmul := Complex.mul_conj (U y x0)
    rw [mul_comm] at hmul
    rw [hmul, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hdiag :
      (Uᴴ * (Matrix.diagonal (fun y : Fin n → Bool => if y out = true then (-1 : ℂ) else 1) * U)) x0 x0 =
      ∑ y : Fin n → Bool, ((if y out = true then (-1 : ℝ) else 1) * ‖U y x0‖ ^ 2 : ℂ) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.diagonal_mul]
    simp only [Matrix.conjTranspose_apply, Complex.star_def]
    have hmul : (starRingEnd ℂ) (U y x0) * U y x0 = ((‖U y x0‖ : ℂ) ^ 2) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    by_cases hy : y out = true
    · simp only [hy]; push_cast; linear_combination -hmul
    · simp only [hy]; push_cast; linear_combination hmul
  rw [hdiag]
  have hcast :
      (∑ y : Fin n → Bool, ((if y out = true then (-1 : ℝ) else 1) * ‖U y x0‖ ^ 2 : ℂ)) =
      (((∑ y : Fin n → Bool, (if y out = true then (-1 : ℝ) else 1) * ‖U y x0‖ ^ 2) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast]
  congr 1
  have hsplit :
      ∑ y : Fin n → Bool, (if y out = true then (-1 : ℝ) else 1) * ‖U y x0‖ ^ 2 =
      (∑ y : Fin n → Bool, ‖U y x0‖ ^ 2) -
        2 * ∑ y : Fin n → Bool, if y out = true then ‖U y x0‖ ^ 2 else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [hsplit, hnorm_sum, acceptProb, Finset.sum_filter]

/-! ### 3-Ancilla Lifting & Generic `ValidBankedCircuit` Constructor -/

/-- Logical qubit `j : Fin n` inside `Fin (n + 3)`. -/
def logQ {n : ℕ} (j : Fin n) : Fin (n + 3) := ⟨j.val, by omega⟩

/-- Three dedicated ancilla qubits `anc0, anc1, anc2` in `Fin (n + 3)`. -/
def anc0 (n : ℕ) : Fin (n + 3) := ⟨n, by omega⟩
def anc1 (n : ℕ) : Fin (n + 3) := ⟨n + 1, by omega⟩
def anc2 (n : ℕ) : Fin (n + 3) := ⟨n + 2, by omega⟩

lemma logQ_ne_anc0 {n : ℕ} (j : Fin n) : logQ j ≠ anc0 n := by
  intro h; have := congrArg Fin.val h; dsimp [logQ, anc0] at this; omega
lemma logQ_ne_anc1 {n : ℕ} (j : Fin n) : logQ j ≠ anc1 n := by
  intro h; have := congrArg Fin.val h; dsimp [logQ, anc1] at this; omega
lemma logQ_ne_anc2 {n : ℕ} (j : Fin n) : logQ j ≠ anc2 n := by
  intro h; have := congrArg Fin.val h; dsimp [logQ, anc2] at this; omega
lemma anc0_ne_anc1 (n : ℕ) : anc0 n ≠ anc1 n := by
  intro h; have := congrArg Fin.val h; dsimp [anc0, anc1] at this; omega
lemma anc0_ne_anc2 (n : ℕ) : anc0 n ≠ anc2 n := by
  intro h; have := congrArg Fin.val h; dsimp [anc0, anc2] at this; omega
lemma anc1_ne_anc2 (n : ℕ) : anc1 n ≠ anc2 n := by
  intro h; have := congrArg Fin.val h; dsimp [anc1, anc2] at this; omega
lemma logQ_inj {n : ℕ} {j k : Fin n} (h : logQ j = logQ k) : j = k := by
  apply Fin.ext; have := congrArg Fin.val h; simpa [logQ] using this

/-- Lift a logical gate `g : UnivGate n` to `UnivGate (n + 3)` acting on the first `n` qubits. -/
def liftUnivGate {n : ℕ} : UnivGate n → UnivGate (n + 3)
  | .H j => .H (logQ j)
  | .T j => .T (logQ j)
  | .Tdg j => .Tdg (logQ j)
  | .CZ j k hne => .CZ (logQ j) (logQ k) (fun h => hne (logQ_inj h))

/-- Pad a logical basis string `x : Fin n → Bool` with `|000⟩` on the three ancillas. -/
def padAnc {n : ℕ} (x : Fin n → Bool) : Fin (n + 3) → Bool :=
  fun q => if h : q.val < n then x ⟨q.val, h⟩ else false

/-- Restrict a basis string on `Fin (n + 3)` to its logical `Fin n` prefix. -/
def restrictLog {n : ℕ} (x : Fin (n + 3) → Bool) : Fin n → Bool :=
  fun j => x (logQ j)

lemma restrictLog_padAnc {n : ℕ} (x : Fin n → Bool) : restrictLog (padAnc x) = x := by
  funext j; simp [restrictLog, padAnc, logQ, j.isLt]

lemma fin_n_add_3_cases {n : ℕ} (q : Fin (n + 3)) :
    q.val < n ∨ q = anc0 n ∨ q = anc1 n ∨ q = anc2 n := by
  by_cases hlt : q.val < n
  · exact Or.inl hlt
  · right
    by_cases h0 : q.val = n
    · left; exact Fin.ext h0
    · by_cases h1 : q.val = n + 1
      · right; left; exact Fin.ext h1
      · right; right; exact Fin.ext (by dsimp [anc2]; omega)

lemma eq_iff_anc_and_restrictLog {n : ℕ} (y x : Fin (n + 3) → Bool) :
    y = x ↔
      ((y (anc0 n) = x (anc0 n) ∧ y (anc1 n) = x (anc1 n) ∧ y (anc2 n) = x (anc2 n)) ∧
        restrictLog y = restrictLog x) := by
  constructor
  · intro h; subst h; simp
  · rintro ⟨⟨h0, h1, h2⟩, hlog⟩; funext q
    rcases fin_n_add_3_cases q with hlt | rfl | rfl | rfl
    · exact congrFun hlog ⟨q.val, hlt⟩
    · exact h0
    · exact h1
    · exact h2

/-- Tensor-product structure of lifted universal gates: identity on ancillas, `univGateMat g`
    on logical qubits. -/
lemma univGateMat_lift {n : ℕ} (g : UnivGate n) (y x : Fin (n + 3) → Bool) :
    univGateMat (liftUnivGate g) y x =
      if y (anc0 n) = x (anc0 n) ∧ y (anc1 n) = x (anc1 n) ∧ y (anc2 n) = x (anc2 n) then
        univGateMat g (restrictLog y) (restrictLog x)
      else 0 := by
  cases g with
  | H j =>
    simp only [liftUnivGate, univGateMat, bankedGateMat, Matrix.of_apply]
    have hiff :
        (∀ q : Fin (n + 3), q ≠ logQ j → y q = x q) ↔
        ((y (anc0 n) = x (anc0 n) ∧ y (anc1 n) = x (anc1 n) ∧ y (anc2 n) = x (anc2 n)) ∧
         (∀ q : Fin n, q ≠ j → restrictLog y q = restrictLog x q)) := by
      constructor
      · intro h
        refine ⟨⟨h _ (logQ_ne_anc0 j).symm, h _ (logQ_ne_anc1 j).symm, h _ (logQ_ne_anc2 j).symm⟩,
          fun q hq => h (logQ q) (fun heq => hq (logQ_inj heq))⟩
      · rintro ⟨⟨h0, h1, h2⟩, hlog⟩ q hq
        rcases fin_n_add_3_cases q with hlt | rfl | rfl | rfl
        · have hqeq : q = logQ ⟨q.val, hlt⟩ := Fin.ext rfl
          rw [hqeq]
          exact hlog ⟨q.val, hlt⟩ (fun heq => hq (by rw [hqeq, heq]))
        · exact h0
        · exact h1
        · exact h2
    by_cases hanc : y (anc0 n) = x (anc0 n) ∧ y (anc1 n) = x (anc1 n) ∧ y (anc2 n) = x (anc2 n)
    · rw [ite_eq_left hanc]
      by_cases hlog : ∀ q : Fin n, q ≠ j → restrictLog y q = restrictLog x q
      · rw [ite_eq_left (hiff.mpr ⟨hanc, hlog⟩), ite_eq_left hlog]; rfl
      · rw [ite_eq_right (fun h => hlog (hiff.mp h).2), ite_eq_right hlog]
    · rw [ite_eq_right hanc, ite_eq_right (fun h => hanc (hiff.mp h).1)]
  | T j =>
    simp only [liftUnivGate, univGateMat, bankedGateMat, Matrix.diagonal_apply]
    by_cases hanc : y (anc0 n) = x (anc0 n) ∧ y (anc1 n) = x (anc1 n) ∧ y (anc2 n) = x (anc2 n)
    · rw [ite_eq_left hanc]
      by_cases hlog : restrictLog y = restrictLog x
      · rw [ite_eq_left ((eq_iff_anc_and_restrictLog y x).mpr ⟨hanc, hlog⟩), ite_eq_left hlog]; rfl
      · rw [ite_eq_right (fun h => hlog ((eq_iff_anc_and_restrictLog y x).mp h).2), ite_eq_right hlog]
    · rw [ite_eq_right hanc, ite_eq_right (fun h => hanc ((eq_iff_anc_and_restrictLog y x).mp h).1)]
  | Tdg j =>
    simp only [liftUnivGate, univGateMat, bankedGateMat, Matrix.diagonal_apply]
    by_cases hanc : y (anc0 n) = x (anc0 n) ∧ y (anc1 n) = x (anc1 n) ∧ y (anc2 n) = x (anc2 n)
    · rw [ite_eq_left hanc]
      by_cases hlog : restrictLog y = restrictLog x
      · rw [ite_eq_left ((eq_iff_anc_and_restrictLog y x).mpr ⟨hanc, hlog⟩), ite_eq_left hlog]; rfl
      · rw [ite_eq_right (fun h => hlog ((eq_iff_anc_and_restrictLog y x).mp h).2), ite_eq_right hlog]
    · rw [ite_eq_right hanc, ite_eq_right (fun h => hanc ((eq_iff_anc_and_restrictLog y x).mp h).1)]
  | CZ j k hne =>
    simp only [liftUnivGate, univGateMat, bankedGateMat, Matrix.diagonal_apply]
    by_cases hanc : y (anc0 n) = x (anc0 n) ∧ y (anc1 n) = x (anc1 n) ∧ y (anc2 n) = x (anc2 n)
    · rw [ite_eq_left hanc]
      by_cases hlog : restrictLog y = restrictLog x
      · rw [ite_eq_left ((eq_iff_anc_and_restrictLog y x).mpr ⟨hanc, hlog⟩), ite_eq_left hlog]; rfl
      · rw [ite_eq_right (fun h => hlog ((eq_iff_anc_and_restrictLog y x).mp h).2), ite_eq_right hlog]
    · rw [ite_eq_right hanc, ite_eq_right (fun h => hanc ((eq_iff_anc_and_restrictLog y x).mp h).1)]

/-- Lifted circuit matrix on `Fin (n + 3) → Bool` equals `univCircuitMat V ⊗ I_3`. -/
lemma univCircuitMat_map_lift {n : ℕ} (V : List (UnivGate n)) (y x : Fin (n + 3) → Bool) :
    univCircuitMat (V.map liftUnivGate) y x =
      if y (anc0 n) = x (anc0 n) ∧ y (anc1 n) = x (anc1 n) ∧ y (anc2 n) = x (anc2 n) then
        univCircuitMat V (restrictLog y) (restrictLog x)
      else 0 := by
  induction V generalizing y x with
  | nil =>
    simp only [List.map_nil, univCircuitMat, Matrix.one_apply]
    by_cases hanc : y (anc0 n) = x (anc0 n) ∧ y (anc1 n) = x (anc1 n) ∧ y (anc2 n) = x (anc2 n)
    · rw [ite_eq_left hanc]
      by_cases hlog : restrictLog y = restrictLog x
      · rw [ite_eq_left ((eq_iff_anc_and_restrictLog y x).mpr ⟨hanc, hlog⟩), ite_eq_left hlog]
      · rw [ite_eq_right (fun h => hlog ((eq_iff_anc_and_restrictLog y x).mp h).2), ite_eq_right hlog]
    · rw [ite_eq_right hanc, ite_eq_right (fun h => hanc ((eq_iff_anc_and_restrictLog y x).mp h).1)]
  | cons g gs ih =>
    simp only [List.map_cons, univCircuitMat, Matrix.mul_apply]
    simp_rw [ih, univGateMat_lift]
    by_cases hanc : y (anc0 n) = x (anc0 n) ∧ y (anc1 n) = x (anc1 n) ∧ y (anc2 n) = x (anc2 n)
    · rw [ite_eq_left hanc]
      let liftWith : (Fin n → Bool) → (Fin (n + 3) → Bool) := fun z q =>
        if h : q.val < n then z ⟨q.val, h⟩ else x q
      have hsum :
          ∑ z : Fin (n + 3) → Bool,
            (if y (anc0 n) = z (anc0 n) ∧ y (anc1 n) = z (anc1 n) ∧ y (anc2 n) = z (anc2 n) then
              univCircuitMat gs (restrictLog y) (restrictLog z) else 0) *
            (if z (anc0 n) = x (anc0 n) ∧ z (anc1 n) = x (anc1 n) ∧ z (anc2 n) = x (anc2 n) then
              univGateMat g (restrictLog z) (restrictLog x) else 0) =
          ∑ w : Fin n → Bool,
            univCircuitMat gs (restrictLog y) w * univGateMat g w (restrictLog x) := by
        let S : Finset (Fin (n + 3) → Bool) :=
          Finset.univ.filter fun z =>
            z (anc0 n) = x (anc0 n) ∧ z (anc1 n) = x (anc1 n) ∧ z (anc2 n) = x (anc2 n)
        have hfilt :
            ∑ z : Fin (n + 3) → Bool,
              (if y (anc0 n) = z (anc0 n) ∧ y (anc1 n) = z (anc1 n) ∧ y (anc2 n) = z (anc2 n) then
                univCircuitMat gs (restrictLog y) (restrictLog z) else 0) *
              (if z (anc0 n) = x (anc0 n) ∧ z (anc1 n) = x (anc1 n) ∧ z (anc2 n) = x (anc2 n) then
                univGateMat g (restrictLog z) (restrictLog x) else 0) =
            ∑ z ∈ S,
              univCircuitMat gs (restrictLog y) (restrictLog z) *
                univGateMat g (restrictLog z) (restrictLog x) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun z hz => ?_
            have hzx := (Finset.mem_filter.mp hz).2
            have hyz : y (anc0 n) = z (anc0 n) ∧ y (anc1 n) = z (anc1 n) ∧ y (anc2 n) = z (anc2 n) :=
              ⟨hanc.1.trans hzx.1.symm, hanc.2.1.trans hzx.2.1.symm, hanc.2.2.trans hzx.2.2.symm⟩
            simp [hyz, hzx]
          · intro z _ hz
            have hnot : ¬(z (anc0 n) = x (anc0 n) ∧ z (anc1 n) = x (anc1 n) ∧ z (anc2 n) = x (anc2 n)) := by
              intro h; exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
            simp [hnot]
        rw [hfilt]
        symm
        refine Finset.sum_nbij' liftWith restrictLog
          (fun w _ => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp [liftWith, anc0, anc1, anc2])
          (fun _ _ => Finset.mem_univ _)
          (fun w _ => by funext q; simp [restrictLog, liftWith, logQ, q.isLt])
          (fun z hz => by
            have hzx := (Finset.mem_filter.mp hz).2
            funext q
            rcases fin_n_add_3_cases q with hlt | rfl | rfl | rfl
            · simp [liftWith, hlt, restrictLog, logQ]
            · simpa [liftWith, anc0] using hzx.1.symm
            · simpa [liftWith, anc1] using hzx.2.1.symm
            · simpa [liftWith, anc2] using hzx.2.2.symm)
          (fun w _ => by
            have hrl : restrictLog (liftWith w) = w := by
              funext q; simp [restrictLog, liftWith, logQ, q.isLt]
            rw [hrl])
      exact hsum
    · rw [ite_eq_right hanc]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzx : z (anc0 n) = x (anc0 n) ∧ z (anc1 n) = x (anc1 n) ∧ z (anc2 n) = x (anc2 n)
      · have hyz : ¬(y (anc0 n) = z (anc0 n) ∧ y (anc1 n) = z (anc1 n) ∧ y (anc2 n) = z (anc2 n)) := by
          intro h; exact hanc ⟨h.1.trans hzx.1, h.2.1.trans hzx.2.1, h.2.2.trans hzx.2.2⟩
        simp [hyz]
      · simp [hzx]

lemma univCircuitMat_map_lift_padAnc {n : ℕ} (V : List (UnivGate n)) (y x : Fin n → Bool) :
    univCircuitMat (V.map liftUnivGate) (padAnc y) (padAnc x) = univCircuitMat V y x := by
  rw [univCircuitMat_map_lift]
  have hanc : padAnc y (anc0 n) = padAnc x (anc0 n) ∧
      padAnc y (anc1 n) = padAnc x (anc1 n) ∧
      padAnc y (anc2 n) = padAnc x (anc2 n) := by
    simp [padAnc, anc0, anc1, anc2]
  rw [ite_eq_left hanc, restrictLog_padAnc, restrictLog_padAnc]

/-! ### Generic `ValidBankedCircuit` Constructor from Step Sequence -/

lemma BankedGate.nextBank_of_not_actsOn {n : ℕ} (even : Bool) (g : BankedGate n)
    (cur : QBank) (j : Fin n) (h : g.actsOn j = false) :
    g.nextBank even cur j = cur := by
  cases g with
  | H q =>
    simp only [BankedGate.actsOn, beq_eq_false_iff_ne] at h
    simp [BankedGate.nextBank, h]
  | T q =>
    simp only [BankedGate.actsOn, beq_eq_false_iff_ne] at h
    simp [BankedGate.nextBank, h]
  | Xfer q src dst =>
    simp only [BankedGate.actsOn, beq_eq_false_iff_ne] at h
    simp [BankedGate.nextBank, h]
  | CZ q1 q2 hne =>
    simp only [BankedGate.actsOn, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp [BankedGate.nextBank, h.1, h.2]

lemma BankedGate.validAt_congr_actsOn {n : ℕ} (even : Bool) (g : BankedGate n)
    {bk1 bk2 : Fin n → QBank} (h : ∀ q, g.actsOn q = true → bk1 q = bk2 q) :
    g.validAt even bk1 ↔ g.validAt even bk2 := by
  cases g with
  | H q =>
    have hq := h q (by simp [BankedGate.actsOn])
    simp [BankedGate.validAt, hq]
  | T q =>
    have hq := h q (by simp [BankedGate.actsOn])
    simp [BankedGate.validAt, hq]
  | Xfer q src dst =>
    have hq := h q (by simp [BankedGate.actsOn])
    simp [BankedGate.validAt, hq]
  | CZ q1 q2 hne =>
    have h1 := h q1 (by simp [BankedGate.actsOn])
    have h2 := h q2 (by simp [BankedGate.actsOn])
    simp [BankedGate.validAt, h1, h2]

/-- Inductive generation counter value for a step sequence `steps : Fin L → BankedGate n`. -/
def computeGenVal {n L : ℕ} (steps : Fin L → BankedGate n) : ℕ → Fin n → ℕ
  | 0, _ => 0
  | r + 1, j =>
      computeGenVal steps r j +
        if h : r < L then (if (steps ⟨r, h⟩).actsOn j then 1 else 0) else 0

/-- Inductive bank map for a step sequence `steps : Fin L → BankedGate n`. -/
def computeBank {n L : ℕ} (initBank : Fin n → QBank) (steps : Fin L → BankedGate n) :
    ℕ → Fin n → QBank
  | 0, j => initBank j
  | r + 1, j =>
      if h : r < L then
        (steps ⟨r, h⟩).nextBank (r % 2 == 0) (computeBank initBank steps r j) j
      else
        computeBank initBank steps r j

lemma computeGenVal_le {n L : ℕ} (steps : Fin L → BankedGate n) (r : ℕ) (j : Fin n) :
    computeGenVal steps r j ≤ r := by
  induction r with
  | zero => simp [computeGenVal]
  | succ r ih =>
    simp only [computeGenVal]
    split_ifs <;> omega

lemma computeGenVal_mono {n L : ℕ} (steps : Fin L → BankedGate n) {r s : ℕ} (hrs : r ≤ s) (j : Fin n) :
    computeGenVal steps r j ≤ computeGenVal steps s j := by
  induction s with
  | zero =>
    have hr : r = 0 := by omega
    subst hr; exact le_rfl
  | succ s ih =>
    by_cases h : r = s + 1
    · subst h; exact le_rfl
    · have hrs' : r ≤ s := by omega
      have hstep : computeGenVal steps s j ≤ computeGenVal steps (s + 1) j := by
        simp only [computeGenVal]; split_ifs <;> omega
      exact le_trans (ih hrs') hstep

lemma computeGenVal_lt_of_actsOn {n L : ℕ} (steps : Fin L → BankedGate n)
    {r t s : ℕ} (hrt : r ≤ t) (hts : t < s) (htL : t < L) {j : Fin n}
    (hact : (steps ⟨t, htL⟩).actsOn j = true) :
    computeGenVal steps r j < computeGenVal steps s j := by
  have h1 : computeGenVal steps r j ≤ computeGenVal steps t j := computeGenVal_mono steps hrt j
  have h2 : computeGenVal steps t j < computeGenVal steps (t + 1) j := by
    simp only [computeGenVal, dite_eq_left htL, hact, ↓reduceIte]; omega
  have h3 : computeGenVal steps (t + 1) j ≤ computeGenVal steps s j := computeGenVal_mono steps hts j
  omega

lemma computeBank_eq_of_genVal_eq {n L : ℕ} (initBank : Fin n → QBank)
    (steps : Fin L → BankedGate n) {r s : ℕ} (hrs : r ≤ s) (j : Fin n)
    (heq : computeGenVal steps r j = computeGenVal steps s j) :
    computeBank initBank steps r j = computeBank initBank steps s j := by
  induction s with
  | zero =>
    have hr : r = 0 := by omega
    subst hr; rfl
  | succ s ih =>
    by_cases h : r = s + 1
    · subst h; rfl
    · have hrs' : r ≤ s := by omega
      have hm1 : computeGenVal steps r j ≤ computeGenVal steps s j := computeGenVal_mono steps hrs' j
      have hm2 : computeGenVal steps s j ≤ computeGenVal steps (s + 1) j :=
        computeGenVal_mono steps (Nat.le_succ s) j
      have hgs : computeGenVal steps r j = computeGenVal steps s j := by omega
      have hstep_eq : computeGenVal steps s j = computeGenVal steps (s + 1) j := by omega
      rw [ih hrs' hgs]
      simp only [computeBank]
      split_ifs with hsL
      · have hnot : (steps ⟨s, hsL⟩).actsOn j = false := by
          cases ha : (steps ⟨s, hsL⟩).actsOn j
          · rfl
          · exfalso
            simp only [computeGenVal, dite_eq_left hsL, ha, ↓reduceIte] at hstep_eq
            omega
        exact (BankedGate.nextBank_of_not_actsOn _ _ _ _ hnot).symm
      · rfl

/-- Construct a `ValidBankedCircuit n L` from `(initBank, steps)` plus just `hvalid` and
    `hthree_step`; `genOf`, `bankOf`, `genBank`, and `hgenBank_eq` are built automatically. -/
noncomputable def mkValidBankedCircuit {n L : ℕ}
    (initBank : Fin n → QBank) (steps : Fin L → BankedGate n)
    (hvalid : ∀ r : Fin L, (steps r).validAt (r.val % 2 == 0) (computeBank initBank steps r.val))
    (hthree : ∀ r s : Fin (L + 1), r.val + 3 ≤ s.val →
      3 ≤ (Finset.univ.filter fun j : Fin n =>
        computeGenVal steps r.val j ≠ computeGenVal steps s.val j).card) :
    ValidBankedCircuit n L where
  initBank := initBank
  steps := steps
  genOf r j := ⟨computeGenVal steps r.val j, lt_of_le_of_lt (computeGenVal_le steps r.val j) r.isLt⟩
  bankOf r j := computeBank initBank steps r.val j
  genBank j m :=
    if h : ∃ r : Fin (L + 1), computeGenVal steps r.val j = m.val then
      computeBank initBank steps (Classical.choose h).val j
    else initBank j
  hgen0 j := rfl
  hbank0 j := rfl
  hgen_step r j := by
    simp [computeGenVal, r.isLt]
  hbank_step r j := by
    simp [computeBank, r.isLt]
  hgenBank_eq r j := by
    dsimp only
    have hex : ∃ r' : Fin (L + 1), computeGenVal steps r'.val j = computeGenVal steps r.val j :=
      ⟨r, rfl⟩
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rcases le_total (Classical.choose hex).val r.val with hle | hle
    · exact computeBank_eq_of_genVal_eq initBank steps hle j hspec
    · exact (computeBank_eq_of_genVal_eq initBank steps hle j hspec.symm).symm
  hvalid r := hvalid r
  hthree_step r s hrs := by
    have h := hthree r s hrs
    convert h using 2
    ext j
    simp [Fin.ext_iff]

/-! ### 6-Step Ancilla-Interleaved Block Frame & Constructive Gate Gadgets -/

/-- A pair `(gE, gO)` of even-slot and odd-slot gates to be placed in a 6-step ancilla-interleaved
    frame `[gE, Xfer anc1 A→B, Xfer anc2 A→B, gO, Xfer anc1 B→A, Xfer anc2 B→A]`. -/
abbrev SlotPair (n : ℕ) := BankedGate (n + 3) × BankedGate (n + 3)

/-- Expand a list of `B` slot pairs into `6 * B` concrete `BankedGate (n + 3)` steps. -/
def expandBlocks {n : ℕ} (bs : List (SlotPair n)) (r : Fin (6 * bs.length)) : BankedGate (n + 3) :=
  let b : Fin bs.length := ⟨r.val / 6, Nat.div_lt_of_lt_mul (by omega)⟩
  match r.val % 6 with
  | 0 => (bs[b.val]).1
  | 1 => BankedGate.Xfer (anc1 n) .A .B
  | 2 => BankedGate.Xfer (anc2 n) .A .B
  | 3 => (bs[b.val]).2
  | 4 => BankedGate.Xfer (anc1 n) .B .A
  | _ => BankedGate.Xfer (anc2 n) .B .A

/-- Resting bank assignment: all logical qubits and `anc1, anc2` in Bank `A`,
    `anc0` in Bank `A` (when `a0B = false`) or Bank `B` (when `a0B = true`). -/
def restBank (n : ℕ) (a0B : Bool) : Fin (n + 3) → QBank :=
  fun q => if q = anc0 n then (if a0B then .B else .A) else .A

/-- Idle gate on `anc0` toggling its bank between `A` and `B` (identity unitary). -/
def idleAnc0 (n : ℕ) (a0B : Bool) : BankedGate (n + 3) :=
  if a0B then BankedGate.Xfer (anc0 n) .B .A else BankedGate.Xfer (anc0 n) .A .B

/-- Net bank transition of one slot pair `(gE, gO)` (ignoring `anc1, anc2` which round-trip `A → B → A`). -/
def pairNextBank {n : ℕ} (p : SlotPair n) (bk : Fin (n + 3) → QBank) : Fin (n + 3) → QBank :=
  fun q => p.2.nextBank false (p.1.nextBank true (bk q) q) q

/-- Validity of a single slot pair `p = (gE, gO)` starting from bank map `bk`. -/
def SlotPairValid {n : ℕ} (bk : Fin (n + 3) → QBank) (p : SlotPair n) : Prop :=
  bk (anc1 n) = .A ∧ bk (anc2 n) = .A ∧
  p.1.actsOn (anc1 n) = false ∧ p.1.actsOn (anc2 n) = false ∧
  p.2.actsOn (anc1 n) = false ∧ p.2.actsOn (anc2 n) = false ∧
  (∃ q1 : Fin (n + 3), q1.val ≤ n ∧ p.1.actsOn q1 = true) ∧
  (∃ q2 : Fin (n + 3), q2.val ≤ n ∧ p.2.actsOn q2 = true) ∧
  p.1.validAt true bk ∧
  p.2.validAt false (fun q => p.1.nextBank true (bk q) q)

/-- Net bank map after executing a list of slot pairs starting from `bk`. -/
def blockListFinalBank {n : ℕ} (bk : Fin (n + 3) → QBank) : List (SlotPair n) → (Fin (n + 3) → QBank)
  | [] => bk
  | p :: rest => blockListFinalBank (pairNextBank p bk) rest

/-- Validity of a list of slot pairs starting from `bk`. -/
def BlockListValid {n : ℕ} (bk : Fin (n + 3) → QBank) : List (SlotPair n) → Prop
  | [] => bk (anc1 n) = .A ∧ bk (anc2 n) = .A
  | p :: rest => SlotPairValid bk p ∧ BlockListValid (pairNextBank p bk) rest

/-- Unitary matrix of a list of slot pairs applied left-to-right. -/
noncomputable def blockListMat {n : ℕ} :
    List (SlotPair n) → Matrix (Fin (n + 3) → Bool) (Fin (n + 3) → Bool) ℂ
  | [] => 1
  | p :: rest => blockListMat rest * (bankedGateMat false p.2 * bankedGateMat true p.1)

/-- Net `CZ` imbalance change of a list of slot pairs. -/
def blockListDelta {n : ℕ} : List (SlotPair n) → ℤ
  | [] => 0
  | p :: rest => (isCZStep p.1 - isCZStep p.2) + blockListDelta rest

/-- Prefix `CZ`-balance invariant starting from running imbalance `bal`. -/
def BlockListBal {n : ℕ} (bal : ℤ) : List (SlotPair n) → Prop
  | [] => |bal| ≤ 1
  | p :: rest =>
      |bal| ≤ 1 ∧
      |bal + isCZStep p.1| ≤ 1 ∧
      |bal + isCZStep p.1 - isCZStep p.2| ≤ 1 ∧
      BlockListBal (bal + isCZStep p.1 - isCZStep p.2) rest

lemma blockListFinalBank_append {n : ℕ} (bk : Fin (n + 3) → QBank) (bs1 bs2 : List (SlotPair n)) :
    blockListFinalBank bk (bs1 ++ bs2) = blockListFinalBank (blockListFinalBank bk bs1) bs2 := by
  induction bs1 generalizing bk with
  | nil => rfl
  | cons p rest ih => exact ih (pairNextBank p bk)

lemma blockListValid_append {n : ℕ} {bk : Fin (n + 3) → QBank} {bs1 bs2 : List (SlotPair n)}
    (h1 : BlockListValid bk bs1) (h2 : BlockListValid (blockListFinalBank bk bs1) bs2) :
    BlockListValid bk (bs1 ++ bs2) := by
  induction bs1 generalizing bk with
  | nil => exact h2
  | cons p rest ih => exact ⟨h1.1, ih h1.2 h2⟩

lemma blockListMat_append {n : ℕ} (bs1 bs2 : List (SlotPair n)) :
    blockListMat (bs1 ++ bs2) = blockListMat bs2 * blockListMat bs1 := by
  induction bs1 with
  | nil => simp [blockListMat]
  | cons p rest ih => simp [blockListMat, ih, Matrix.mul_assoc]

lemma blockListDelta_append {n : ℕ} (bs1 bs2 : List (SlotPair n)) :
    blockListDelta (bs1 ++ bs2) = blockListDelta bs1 + blockListDelta bs2 := by
  induction bs1 with
  | nil => simp [blockListDelta]
  | cons p rest ih => simp [blockListDelta, ih]; ring

lemma blockListBal_append {n : ℕ} {bal : ℤ} {bs1 bs2 : List (SlotPair n)}
    (h1 : BlockListBal bal bs1) (h2 : BlockListBal (bal + blockListDelta bs1) bs2) :
    BlockListBal bal (bs1 ++ bs2) := by
  induction bs1 generalizing bal with
  | nil => simpa [blockListDelta] using h2
  | cons p rest ih =>
    refine ⟨h1.1, h1.2.1, h1.2.2.1, ih h1.2.2.2 ?_⟩
    simpa [blockListDelta, add_assoc, sub_eq_add_neg] using h2

lemma blockListValid_at {n : ℕ} {bk : Fin (n + 3) → QBank} {bs : List (SlotPair n)}
    (h : BlockListValid bk bs) (b : ℕ) (hb : b < bs.length) :
    SlotPairValid (blockListFinalBank bk (bs.take b)) bs[b] := by
  induction bs generalizing bk b with
  | nil => simp at hb
  | cons p rest ih =>
    cases b with
    | zero => exact h.1
    | succ b' => exact ih h.2 b' (by simpa using hb)

lemma blockListBal_at {n : ℕ} {bal : ℤ} {bs : List (SlotPair n)}
    (h : BlockListBal bal bs) (b : ℕ) (hb : b ≤ bs.length) :
    |bal + blockListDelta (bs.take b)| ≤ 1 ∧
    (∀ hlt : b < bs.length,
      |bal + blockListDelta (bs.take b) + isCZStep (bs[b]).1| ≤ 1 ∧
      |bal + blockListDelta (bs.take b) + isCZStep (bs[b]).1 - isCZStep (bs[b]).2| ≤ 1) := by
  induction bs generalizing bal b with
  | nil =>
    have hb0 : b = 0 := by simpa using hb
    subst hb0
    exact ⟨by simpa [blockListDelta, BlockListBal] using h, fun hlt => by simp at hlt⟩
  | cons p rest ih =>
    cases b with
    | zero =>
      refine ⟨by simpa [blockListDelta] using h.1, fun _ => ?_⟩
      simpa [blockListDelta] using And.intro h.2.1 h.2.2.1
    | succ b' =>
      have hrec := ih h.2.2.2 b' (by simpa using hb)
      have hdel : bal + blockListDelta ((p :: rest).take (b' + 1)) =
          (bal + isCZStep p.1 - isCZStep p.2) + blockListDelta (rest.take b') := by
        simp [blockListDelta]; ring
      rw [hdel]
      exact ⟨hrec.1, fun hlt => hrec.2 (by simpa using hlt)⟩

/-- Exact tracking of `computeBank` across `expandBlocks bs` at every block boundary `6 * b`
    and every step `r : Fin (6 * bs.length)`. -/
lemma expandBlocks_bank_and_valid {n : ℕ} (initBank : Fin (n + 3) → QBank)
    (bs : List (SlotPair n)) (hvalid : BlockListValid initBank bs) :
    (∀ b : ℕ, b ≤ bs.length →
      computeBank initBank (expandBlocks bs) (6 * b) = blockListFinalBank initBank (bs.take b)) ∧
    (∀ r : Fin (6 * bs.length),
      (expandBlocks bs r).validAt (r.val % 2 == 0)
        (computeBank initBank (expandBlocks bs) r.val)) := by
  set steps := expandBlocks bs
  have hstep_block : ∀ (b : ℕ) (hb : b < bs.length),
      let bk := blockListFinalBank initBank (bs.take b)
      computeBank initBank steps (6 * b) = bk →
      computeBank initBank steps (6 * (b + 1)) = pairNextBank bs[b] bk ∧
      (∀ rem : Fin 6,
        let r : Fin (6 * bs.length) := ⟨6 * b + rem.val, by omega⟩
        (steps r).validAt (r.val % 2 == 0) (computeBank initBank steps r.val)) := by
    intro b hb bk hbk
    have hsp : SlotPairValid bk bs[b] := blockListValid_at hvalid b hb
    rcases hsp with ⟨hanc1A, hanc2A, hp1a1, hp1a2, hp2a1, hp2a2, _, _, hp1v, hp2v⟩
    let p := bs[b]
    have hdiv : ∀ k : ℕ, k < 6 → (6 * b + k) / 6 = b := fun k hk => by omega
    have hmod : ∀ k : ℕ, k < 6 → (6 * b + k) % 6 = k := fun k hk => by omega
    have hs0 : steps ⟨6 * b + 0, by omega⟩ = p.1 := by
      simp [steps, expandBlocks, p]
    have hs1 : steps ⟨6 * b + 1, by omega⟩ = BankedGate.Xfer (anc1 n) .A .B := by
      simp [steps, expandBlocks, hmod 1 (by omega)]
    have hs2 : steps ⟨6 * b + 2, by omega⟩ = BankedGate.Xfer (anc2 n) .A .B := by
      simp [steps, expandBlocks, hmod 2 (by omega)]
    have hs3 : steps ⟨6 * b + 3, by omega⟩ = p.2 := by
      simp [steps, expandBlocks, p, hdiv 3 (by omega), hmod 3 (by omega)]
    have hs4 : steps ⟨6 * b + 4, by omega⟩ = BankedGate.Xfer (anc1 n) .B .A := by
      simp [steps, expandBlocks, hmod 4 (by omega)]
    have hs5 : steps ⟨6 * b + 5, by omega⟩ = BankedGate.Xfer (anc2 n) .B .A := by
      simp [steps, expandBlocks, hmod 5 (by omega)]
    -- Compute banks at 6b+1 .. 6b+6 explicitly
    let bk1 : Fin (n + 3) → QBank := fun q => p.1.nextBank true (bk q) q
    have hbk1 : computeBank initBank steps (6 * b + 1) = bk1 := by
      funext q
      have hlt : 6 * b < 6 * bs.length := by omega
      rw [computeBank, dite_eq_left hlt, hbk]
      have hev : (6 * b % 2 == 0) = true := by simp [show 6 * b % 2 = 0 by omega]
      rw [hev]
      have : steps ⟨6 * b, hlt⟩ = p.1 := hs0
      rw [this]
    have hbk1_a1 : bk1 (anc1 n) = .A := by
      dsimp [bk1]; rw [BankedGate.nextBank_of_not_actsOn _ _ _ _ hp1a1, hanc1A]
    have hbk1_a2 : bk1 (anc2 n) = .A := by
      dsimp [bk1]; rw [BankedGate.nextBank_of_not_actsOn _ _ _ _ hp1a2, hanc2A]
    let bk2 : Fin (n + 3) → QBank := fun q => if q = anc1 n then .B else bk1 q
    have hbk2 : computeBank initBank steps (6 * b + 2) = bk2 := by
      funext q
      have hlt : 6 * b + 1 < 6 * bs.length := by omega
      change computeBank initBank steps ((6 * b + 1) + 1) q = bk2 q
      rw [computeBank, dite_eq_left hlt, hbk1, hs1]
      rfl
    let bk3 : Fin (n + 3) → QBank := fun q =>
      if q = anc2 n then .B else if q = anc1 n then .B else bk1 q
    have hbk3 : computeBank initBank steps (6 * b + 3) = bk3 := by
      funext q
      have hlt : 6 * b + 2 < 6 * bs.length := by omega
      change computeBank initBank steps ((6 * b + 2) + 1) q = bk3 q
      rw [computeBank, dite_eq_left hlt, hbk2, hs2]
      rfl
    have hp2v_bk3 : p.2.validAt false bk3 := by
      refine (BankedGate.validAt_congr_actsOn false p.2 (bk1 := bk1) (bk2 := bk3) ?_).mp hp2v
      intro q hq
      have hq1 : q ≠ anc1 n := fun h => by rw [h, hp2a1] at hq; cases hq
      have hq2 : q ≠ anc2 n := fun h => by rw [h, hp2a2] at hq; cases hq
      simp [bk3, hq1, hq2]
    let bk4 : Fin (n + 3) → QBank := fun q =>
      if q = anc2 n then .B else if q = anc1 n then .B else p.2.nextBank false (bk1 q) q
    have hbk4 : computeBank initBank steps (6 * b + 4) = bk4 := by
      funext q
      have hlt : 6 * b + 3 < 6 * bs.length := by omega
      change computeBank initBank steps ((6 * b + 3) + 1) q = bk4 q
      rw [computeBank, dite_eq_left hlt, hbk3, hs3]
      have hodd : ((6 * b + 3) % 2 == 0) = false := by simp [show (6 * b + 3) % 2 = 1 by omega]
      rw [hodd]
      by_cases hq2 : q = anc2 n
      · subst hq2
        rw [BankedGate.nextBank_of_not_actsOn _ _ _ _ hp2a2]
        simp [bk3, bk4]
      · by_cases hq1 : q = anc1 n
        · subst hq1
          rw [BankedGate.nextBank_of_not_actsOn _ _ _ _ hp2a1]
          simp [bk3, bk4, hq2]
        · simp [bk3, bk4, hq1, hq2]
    let bk5 : Fin (n + 3) → QBank := fun q =>
      if q = anc1 n then .A else if q = anc2 n then .B else p.2.nextBank false (bk1 q) q
    have hbk5 : computeBank initBank steps (6 * b + 5) = bk5 := by
      funext q
      have hlt : 6 * b + 4 < 6 * bs.length := by omega
      change computeBank initBank steps ((6 * b + 4) + 1) q = bk5 q
      rw [computeBank, dite_eq_left hlt, hbk4, hs4]
      simp only [BankedGate.nextBank, bk4, bk5]
      by_cases hq1 : q = anc1 n
      · simp [hq1]
      · simp [hq1]
    have hbk6 : computeBank initBank steps (6 * (b + 1)) = pairNextBank p bk := by
      funext q
      have hlt : 6 * b + 5 < 6 * bs.length := by omega
      change computeBank initBank steps ((6 * b + 5) + 1) q = pairNextBank p bk q
      rw [computeBank, dite_eq_left hlt, hbk5, hs5]
      change (if q = anc2 n then QBank.A else bk5 q) =
        p.2.nextBank false (p.1.nextBank true (bk q) q) q
      by_cases hq2 : q = anc2 n
      · subst hq2
        rw [ite_eq_left rfl, BankedGate.nextBank_of_not_actsOn _ _ _ _ hp2a2,
            BankedGate.nextBank_of_not_actsOn _ _ _ _ hp1a2, hanc2A]
      · rw [ite_eq_right hq2]
        dsimp only [bk5]
        by_cases hq1 : q = anc1 n
        · subst hq1
          rw [ite_eq_left rfl, BankedGate.nextBank_of_not_actsOn _ _ _ _ hp2a1,
              BankedGate.nextBank_of_not_actsOn _ _ _ _ hp1a1, hanc1A]
        · rw [ite_eq_right hq1, ite_eq_right hq2]
    refine ⟨hbk6, fun rem => ?_⟩
    fin_cases rem
    · simp only [add_zero, show (6 * b) % 2 = 0 by omega,
        beq_self_eq_true, hbk]
      change (steps ⟨6 * b + 0, _⟩).validAt true bk
      rw [hs0]; exact hp1v
    · change (steps ⟨6 * b + 1, _⟩).validAt ((6 * b + 1) % 2 == 0) (computeBank initBank steps (6 * b + 1))
      rw [hbk1, hs1]
      exact ⟨hbk1_a1, by simp [validXfer]⟩
    · change (steps ⟨6 * b + 2, _⟩).validAt ((6 * b + 2) % 2 == 0) (computeBank initBank steps (6 * b + 2))
      rw [hbk2, hs2]
      exact ⟨by simp [bk2, (anc1_ne_anc2 n).symm, hbk1_a2], by simp [validXfer]⟩
    · change (steps ⟨6 * b + 3, _⟩).validAt ((6 * b + 3) % 2 == 0) (computeBank initBank steps (6 * b + 3))
      have hodd : ((6 * b + 3) % 2 == 0) = false := by simp [show (6 * b + 3) % 2 = 1 by omega]
      rw [hbk3, hs3, hodd]
      exact hp2v_bk3
    · change (steps ⟨6 * b + 4, _⟩).validAt ((6 * b + 4) % 2 == 0) (computeBank initBank steps (6 * b + 4))
      rw [hbk4, hs4]
      exact ⟨by simp [bk4, anc1_ne_anc2 n], by simp [validXfer]⟩
    · change (steps ⟨6 * b + 5, _⟩).validAt ((6 * b + 5) % 2 == 0) (computeBank initBank steps (6 * b + 5))
      rw [hbk5, hs5]
      exact ⟨by simp [bk5, (anc1_ne_anc2 n).symm], by simp [validXfer]⟩
  have hbound : ∀ b : ℕ, b ≤ bs.length →
      computeBank initBank steps (6 * b) = blockListFinalBank initBank (bs.take b) := by
    intro b hb
    induction b with
    | zero => simp [computeBank, blockListFinalBank]
    | succ b ih =>
      have hlt : b < bs.length := by omega
      have htake : bs.take (b + 1) = bs.take b ++ [bs[b]] := List.take_succ_eq_append_getElem hlt
      rw [htake, blockListFinalBank_append, blockListFinalBank, blockListFinalBank]
      exact (hstep_block b hlt (ih (by omega))).1
  refine ⟨hbound, fun r => ?_⟩
  let b := r.val / 6
  let rem : Fin 6 := ⟨r.val % 6, Nat.mod_lt _ (by omega)⟩
  have hb : b < bs.length := Nat.div_lt_of_lt_mul (by omega)
  have hr_eq : r = ⟨6 * b + rem.val, by omega⟩ := by apply Fin.ext; dsimp [b, rem]; omega
  rw [hr_eq]
  exact (hstep_block b hb (hbound b (by omega))).2 rem

/-- Automatic 3-step distinctness for ANY valid 6-step block expansion `expandBlocks bs`. -/
lemma expandBlocks_three_step {n : ℕ} (initBank : Fin (n + 3) → QBank)
    (bs : List (SlotPair n)) (hvalid : BlockListValid initBank bs)
    (r s : Fin (6 * bs.length + 1)) (hrs : r.val + 3 ≤ s.val) :
    3 ≤ (Finset.univ.filter fun j : Fin (n + 3) =>
      computeGenVal (expandBlocks bs) r.val j ≠ computeGenVal (expandBlocks bs) s.val j).card := by
  set steps := expandBlocks bs
  -- Find indices t0, t1, t2 in [r.val, r.val + 2] with t_m % 3 = m
  have hex_mod : ∀ m : ℕ, m < 3 → ∃ t : ℕ, r.val ≤ t ∧ t < s.val ∧ t < 6 * bs.length ∧ t % 3 = m := by
    intro m hm
    have hsL : s.val ≤ 6 * bs.length := Nat.lt_succ_iff.mp s.isLt
    by_cases h0 : r.val % 3 = m
    · exact ⟨r.val, le_rfl, by omega, by omega, h0⟩
    · by_cases h1 : (r.val + 1) % 3 = m
      · exact ⟨r.val + 1, by omega, by omega, by omega, h1⟩
      · exact ⟨r.val + 2, by omega, by omega, by omega, by omega⟩
  obtain ⟨t0, ht0r, ht0s, ht0L, ht0m⟩ := hex_mod 0 (by omega)
  obtain ⟨t1, ht1r, ht1s, ht1L, ht1m⟩ := hex_mod 1 (by omega)
  obtain ⟨t2, ht2r, ht2s, ht2L, ht2m⟩ := hex_mod 2 (by omega)
  -- At t0 (% 3 = 0, so % 6 ∈ {0, 3}), some qubit q0 ≤ n is acted on
  have hq0_ex : ∃ q0 : Fin (n + 3), q0.val ≤ n ∧ (steps ⟨t0, ht0L⟩).actsOn q0 = true := by
    let b := t0 / 6
    have hb : b < bs.length := Nat.div_lt_of_lt_mul (by omega)
    have hsp := blockListValid_at hvalid b hb
    have h6 : t0 % 6 = 0 ∨ t0 % 6 = 3 := by omega
    rcases h6 with h0 | h3
    · have hs : steps ⟨t0, ht0L⟩ = (bs[b]).1 := by simp [steps, expandBlocks, b, h0]
      rw [hs]; exact hsp.2.2.2.2.2.2.1
    · have hs : steps ⟨t0, ht0L⟩ = (bs[b]).2 := by simp [steps, expandBlocks, b, h3]
      rw [hs]; exact hsp.2.2.2.2.2.2.2.1
  obtain ⟨q0, hq0_le, hq0_act⟩ := hq0_ex
  -- At t1 (% 3 = 1, so % 6 ∈ {1, 4}), anc1 n is acted on
  have ha1_act : (steps ⟨t1, ht1L⟩).actsOn (anc1 n) = true := by
    have h6 : t1 % 6 = 1 ∨ t1 % 6 = 4 := by omega
    rcases h6 with h1 | h4
    · simp [steps, expandBlocks, h1, BankedGate.actsOn]
    · simp [steps, expandBlocks, h4, BankedGate.actsOn]
  -- At t2 (% 3 = 2, so % 6 ∈ {2, 5}), anc2 n is acted on
  have ha2_act : (steps ⟨t2, ht2L⟩).actsOn (anc2 n) = true := by
    have h6 : t2 % 6 = 2 ∨ t2 % 6 = 5 := by omega
    rcases h6 with h2 | h5
    · simp [steps, expandBlocks, h2, BankedGate.actsOn]
    · simp [steps, expandBlocks, h5, BankedGate.actsOn]
  have hq0_ne : computeGenVal steps r.val q0 ≠ computeGenVal steps s.val q0 :=
    ne_of_lt (computeGenVal_lt_of_actsOn steps ht0r ht0s ht0L hq0_act)
  have ha1_ne : computeGenVal steps r.val (anc1 n) ≠ computeGenVal steps s.val (anc1 n) :=
    ne_of_lt (computeGenVal_lt_of_actsOn steps ht1r ht1s ht1L ha1_act)
  have ha2_ne : computeGenVal steps r.val (anc2 n) ≠ computeGenVal steps s.val (anc2 n) :=
    ne_of_lt (computeGenVal_lt_of_actsOn steps ht2r ht2s ht2L ha2_act)
  have hne01 : q0 ≠ anc1 n := by intro h; rw [h] at hq0_le; simp [anc1] at hq0_le
  have hne02 : q0 ≠ anc2 n := by intro h; rw [h] at hq0_le; simp [anc2] at hq0_le
  have hne12 : anc1 n ≠ anc2 n := anc1_ne_anc2 n
  let T : Finset (Fin (n + 3)) := {q0, anc1 n, anc2 n}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne12]
    · simp [hne01, hne02]
  have hsub : T ⊆ Finset.univ.filter fun j : Fin (n + 3) =>
      computeGenVal steps r.val j ≠ computeGenVal steps s.val j := by
    intro j hj
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with rfl | rfl | rfl <;> assumption
  calc 3 = T.card := hTcard.symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Construct a `ValidBankedCircuit (n + 3) (6 * bs.length)` directly from any valid list of
    6-step slot pairs `bs`. -/
noncomputable def mkCircuitFromBlocks {n : ℕ} (initBank : Fin (n + 3) → QBank)
    (bs : List (SlotPair n)) (hvalid : BlockListValid initBank bs) :
    ValidBankedCircuit (n + 3) (6 * bs.length) :=
  mkValidBankedCircuit initBank (expandBlocks bs)
    (expandBlocks_bank_and_valid initBank bs hvalid).2
    (expandBlocks_three_step initBank bs hvalid)

/-- Exact unitary of `mkCircuitFromBlocks`: `circuitPrefixU C (Fin.last _) = blockListMat bs`. -/
lemma mkCircuitFromBlocks_unitary {n : ℕ} (initBank : Fin (n + 3) → QBank)
    (bs : List (SlotPair n)) (hvalid : BlockListValid initBank bs) :
    circuitPrefixU (mkCircuitFromBlocks initBank bs hvalid) (Fin.last (6 * bs.length)) =
      blockListMat bs := by
  set C := mkCircuitFromBlocks initBank bs hvalid
  have hprefix : ∀ b : ℕ, (hb : b ≤ bs.length) →
      circuitPrefixU C ⟨6 * b, by omega⟩ = blockListMat (bs.take b) := by
    intro b hb
    induction b with
    | zero => simp [circuitPrefixU_zero, blockListMat]
    | succ b ih =>
      have hlt : b < bs.length := by omega
      have hdiv : ∀ k : ℕ, k < 6 → (6 * b + k) / 6 = b := fun k hk => by omega
      have hmod : ∀ k : ℕ, k < 6 → (6 * b + k) % 6 = k := fun k hk => by omega
      have hstep : ∀ k : ℕ, (hk : 6 * b + k < 6 * bs.length) →
          circuitPrefixU C ⟨6 * b + k + 1, by omega⟩ =
            stepGateMat C ⟨6 * b + k, hk⟩ * circuitPrefixU C ⟨6 * b + k, by omega⟩ := fun k hk => by
        exact (circuitPrefixU_step C ⟨6 * b + k, hk⟩).symm
      have hs0 : stepGateMat C ⟨6 * b + 0, by omega⟩ = bankedGateMat true (bs[b]).1 := by
        simp [stepGateMat, C, mkCircuitFromBlocks, mkValidBankedCircuit, expandBlocks,
          show (6 * b) % 2 = 0 by omega]
      have hs1 : stepGateMat C ⟨6 * b + 1, by omega⟩ = 1 := by
        simp [stepGateMat, C, mkCircuitFromBlocks, mkValidBankedCircuit, expandBlocks,
          hmod 1 (by omega), bankedGateMat]
      have hs2 : stepGateMat C ⟨6 * b + 2, by omega⟩ = 1 := by
        simp [stepGateMat, C, mkCircuitFromBlocks, mkValidBankedCircuit, expandBlocks,
          hmod 2 (by omega), bankedGateMat]
      have hs3 : stepGateMat C ⟨6 * b + 3, by omega⟩ = bankedGateMat false (bs[b]).2 := by
        have hodd : ((6 * b + 3) % 2 == 0) = false := by simp [show (6 * b + 3) % 2 = 1 by omega]
        simp [stepGateMat, C, mkCircuitFromBlocks, mkValidBankedCircuit, expandBlocks,
          hdiv 3 (by omega), hmod 3 (by omega), hodd]
      have hs4 : stepGateMat C ⟨6 * b + 4, by omega⟩ = 1 := by
        simp [stepGateMat, C, mkCircuitFromBlocks, mkValidBankedCircuit, expandBlocks,
          hmod 4 (by omega), bankedGateMat]
      have hs5 : stepGateMat C ⟨6 * b + 5, by omega⟩ = 1 := by
        simp [stepGateMat, C, mkCircuitFromBlocks, mkValidBankedCircuit, expandBlocks,
          hmod 5 (by omega), bankedGateMat]
      have h6 : (⟨6 * (b + 1), by omega⟩ : Fin (6 * bs.length + 1)) =
          ⟨6 * b + 5 + 1, by omega⟩ := by apply Fin.ext; simp; omega
      rw [h6, hstep 5 (by omega), hs5, Matrix.one_mul,
          show (⟨6 * b + 5, by omega⟩ : Fin (6 * bs.length + 1)) = ⟨6 * b + 4 + 1, by omega⟩ from rfl,
          hstep 4 (by omega), hs4, Matrix.one_mul,
          show (⟨6 * b + 4, by omega⟩ : Fin (6 * bs.length + 1)) = ⟨6 * b + 3 + 1, by omega⟩ from rfl,
          hstep 3 (by omega), hs3,
          show (⟨6 * b + 3, by omega⟩ : Fin (6 * bs.length + 1)) = ⟨6 * b + 2 + 1, by omega⟩ from rfl,
          hstep 2 (by omega), hs2, Matrix.one_mul,
          show (⟨6 * b + 2, by omega⟩ : Fin (6 * bs.length + 1)) = ⟨6 * b + 1 + 1, by omega⟩ from rfl,
          hstep 1 (by omega), hs1, Matrix.one_mul,
          show (⟨6 * b + 1, by omega⟩ : Fin (6 * bs.length + 1)) = ⟨6 * b + 0 + 1, by omega⟩ from rfl,
          hstep 0 (by omega), hs0]
      have h0eq : (⟨6 * b + 0, by omega⟩ : Fin (6 * bs.length + 1)) = ⟨6 * b, by omega⟩ := by
        apply Fin.ext; simp
      rw [h0eq, ih (by omega), ← Matrix.mul_assoc]
      have htake : bs.take (b + 1) = bs.take b ++ [bs[b]] := List.take_succ_eq_append_getElem hlt
      rw [htake, blockListMat_append, blockListMat, blockListMat, Matrix.one_mul]
  have hlast : Fin.last (6 * bs.length) = ⟨6 * bs.length, by omega⟩ := rfl
  rw [hlast, hprefix bs.length le_rfl, List.take_length]

/-- Exact `CZ` imbalance transfer: `BlockListBal 0 bs` guarantees `|czImbalance C k| ≤ 1` for
    every `2 * k ≤ 6 * bs.length`. -/
lemma mkCircuitFromBlocks_balanced {n : ℕ} (initBank : Fin (n + 3) → QBank)
    (bs : List (SlotPair n)) (hvalid : BlockListValid initBank bs) (hbal : BlockListBal 0 bs) :
    ∀ k : ℕ, 2 * k ≤ 6 * bs.length →
      |czImbalance (mkCircuitFromBlocks initBank bs hvalid) k| ≤ 1 := by
  set C := mkCircuitFromBlocks initBank bs hvalid
  have hpair : ∀ (b : ℕ) (hb : b < bs.length),
      (isCZStep (C.steps ⟨6 * b + 0, by omega⟩) - isCZStep (C.steps ⟨6 * b + 1, by omega⟩) =
        isCZStep (bs[b]).1) ∧
      (isCZStep (C.steps ⟨6 * b + 2, by omega⟩) - isCZStep (C.steps ⟨6 * b + 3, by omega⟩) =
        -isCZStep (bs[b]).2) ∧
      (isCZStep (C.steps ⟨6 * b + 4, by omega⟩) - isCZStep (C.steps ⟨6 * b + 5, by omega⟩) = 0) := by
    intro b hb
    have hdiv : ∀ k : ℕ, k < 6 → (6 * b + k) / 6 = b := fun k hk => by omega
    have hmod : ∀ k : ℕ, k < 6 → (6 * b + k) % 6 = k := fun k hk => by omega
    refine ⟨?_, ?_, ?_⟩
    · simp [C, mkCircuitFromBlocks, mkValidBankedCircuit, expandBlocks, isCZStep, hmod 1 (by omega)]
    · simp [C, mkCircuitFromBlocks, mkValidBankedCircuit, expandBlocks, isCZStep,
        hmod 2 (by omega), hdiv 3 (by omega), hmod 3 (by omega)]
    · simp [C, mkCircuitFromBlocks, mkValidBankedCircuit, expandBlocks, isCZStep,
        hmod 4 (by omega), hmod 5 (by omega)]
  have hcz_succ : ∀ m : ℕ, (hm : 2 * m + 1 < 6 * bs.length) →
      czImbalance C (m + 1) = czImbalance C m +
        (isCZStep (C.steps ⟨2 * m, by omega⟩) - isCZStep (C.steps ⟨2 * m + 1, hm⟩)) := by
    intro m hm
    unfold czImbalance
    rw [Fin.sum_univ_castSucc]
    simp [Fin.last, hm]
  have hcz_3b : ∀ b : ℕ, b ≤ bs.length → czImbalance C (3 * b) = blockListDelta (bs.take b) := by
    intro b hb
    induction b with
    | zero => simp [czImbalance, blockListDelta]
    | succ b ih =>
      have hlt : b < bs.length := by omega
      have htake : bs.take (b + 1) = bs.take b ++ [bs[b]] := List.take_succ_eq_append_getElem hlt
      rw [htake, blockListDelta_append, blockListDelta, blockListDelta, add_zero]
      have h1 := hcz_succ (3 * b) (by omega)
      have h2 := hcz_succ (3 * b + 1) (by omega)
      have h3 := hcz_succ (3 * b + 2) (by omega)
      have hp := hpair b hlt
      have heq3 : 3 * (b + 1) = (3 * b + 2) + 1 := by omega
      rw [heq3, h3, h2, h1, ih (by omega)]
      have hc0 : (⟨2 * (3 * b), by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 0, by omega⟩ := by
        apply Fin.ext; simp; omega
      have hc1 : (⟨2 * (3 * b) + 1, by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 1, by omega⟩ := by
        apply Fin.ext; simp; omega
      have hc2 : (⟨2 * (3 * b + 1), by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 2, by omega⟩ := by
        apply Fin.ext; simp; omega
      have hc3 : (⟨2 * (3 * b + 1) + 1, by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 3, by omega⟩ := by
        apply Fin.ext; simp; omega
      have hc4 : (⟨2 * (3 * b + 2), by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 4, by omega⟩ := by
        apply Fin.ext; simp; omega
      have hc5 : (⟨2 * (3 * b + 2) + 1, by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 5, by omega⟩ := by
        apply Fin.ext; simp; omega
      rw [hc0, hc1, hc2, hc3, hc4, hc5, hp.1, hp.2.1, hp.2.2]
      ring
  intro k hk
  let b := k / 3
  let r := k % 3
  have hb : b ≤ bs.length := by omega
  have hba := blockListBal_at hbal b hb
  simp only [zero_add] at hba
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · have hk_eq : k = 3 * b := by omega
    rw [hk_eq, hcz_3b b hb]
    exact hba.1
  · have hlt : b < bs.length := by omega
    have hk_eq : k = 3 * b + 1 := by omega
    rw [hk_eq, hcz_succ (3 * b) (by omega), hcz_3b b hb]
    have hc0 : (⟨2 * (3 * b), by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 0, by omega⟩ := by
      apply Fin.ext; simp; omega
    have hc1 : (⟨2 * (3 * b) + 1, by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 1, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hc0, hc1, (hpair b hlt).1]
    exact (hba.2 hlt).1
  · have hlt : b < bs.length := by omega
    have hk_eq : k = (3 * b + 1) + 1 := by omega
    rw [hk_eq, hcz_succ (3 * b + 1) (by omega), hcz_succ (3 * b) (by omega), hcz_3b b hb]
    have hc0 : (⟨2 * (3 * b), by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 0, by omega⟩ := by
      apply Fin.ext; simp; omega
    have hc1 : (⟨2 * (3 * b) + 1, by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 1, by omega⟩ := by
      apply Fin.ext; simp; omega
    have hc2 : (⟨2 * (3 * b + 1), by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 2, by omega⟩ := by
      apply Fin.ext; simp; omega
    have hc3 : (⟨2 * (3 * b + 1) + 1, by omega⟩ : Fin (6 * bs.length)) = ⟨6 * b + 3, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hc0, hc1, hc2, hc3, (hpair b hlt).1, (hpair b hlt).2.1]
    simpa [sub_eq_add_neg, add_assoc] using (hba.2 hlt).2

/-! ### Constructive Gate-by-Gate Compilation into Balanced 6-Step Blocks -/

/-- Compile a single universal gate `g : UnivGate n` given running `(a0B, czP)` state into
    1–3 balanced 6-step slot pairs, returning `(blocks, a0B', czP')`. -/
def compileGateBlocks {n : ℕ} (a0B czP : Bool) (g : UnivGate n) :
    List (SlotPair n) × Bool × Bool :=
  match g with
  | .H j =>
      ([(.H (logQ j), idleAnc0 n a0B)], !a0B, czP)
  | .T j =>
      ([(.Xfer (logQ j) .A .B, idleAnc0 n a0B),
        (.T (logQ j), .Xfer (logQ j) .B .A)], !a0B, czP)
  | .Tdg j =>
      ([(.Xfer (logQ j) .A .B, .T (logQ j)),
        (.Xfer (logQ j) .B .A, idleAnc0 n a0B)], !a0B, czP)
  | .CZ j k hne =>
      let hne' : logQ j ≠ logQ k := fun h => hne (logQ_inj h)
      if !czP then
        ([(.Xfer (logQ k) .A .B, idleAnc0 n a0B),
          (.CZ (logQ j) (logQ k) hne', .Xfer (logQ j) .C .A),
          (.Xfer (logQ k) .D .B, .Xfer (logQ k) .B .A)], !a0B, true)
      else
        ([(.Xfer (logQ j) .A .C, .Xfer (logQ k) .A .B),
          (.Xfer (logQ k) .B .D, .CZ (logQ j) (logQ k) hne'),
          (.Xfer (logQ k) .B .A, idleAnc0 n a0B)], !a0B, false)

/-- Compile a full universal circuit `V : List (UnivGate n)` into balanced 6-step blocks. -/
def compileBlocks {n : ℕ} (a0B czP : Bool) :
    List (UnivGate n) → List (SlotPair n) × Bool × Bool
  | [] => ([], a0B, czP)
  | g :: gs =>
      let r1 := compileGateBlocks a0B czP g
      let r2 := compileBlocks r1.2.1 r1.2.2 gs
      (r1.1 ++ r2.1, r2.2.1, r2.2.2)

/-- Helper: `idleAnc0 n a0B` flips `restBank n a0B` to `restBank n (!a0B)` cleanly. -/
lemma idleAnc0_valid {n : ℕ} (even a0B : Bool) :
    (idleAnc0 n a0B).validAt even (restBank n a0B) := by
  cases a0B <;> simp [idleAnc0, BankedGate.validAt, restBank, validXfer]

lemma idleAnc0_actsOn_anc0 {n : ℕ} (a0B : Bool) :
    (idleAnc0 n a0B).actsOn (anc0 n) = true := by
  cases a0B <;> simp [idleAnc0, BankedGate.actsOn]

lemma idleAnc0_not_anc1 {n : ℕ} (a0B : Bool) :
    (idleAnc0 n a0B).actsOn (anc1 n) = false := by
  cases a0B <;> simp [idleAnc0, BankedGate.actsOn, (anc0_ne_anc1 n).symm]

lemma idleAnc0_not_anc2 {n : ℕ} (a0B : Bool) :
    (idleAnc0 n a0B).actsOn (anc2 n) = false := by
  cases a0B <;> simp [idleAnc0, BankedGate.actsOn, (anc0_ne_anc2 n).symm]

lemma idleAnc0_mat {n : ℕ} (even a0B : Bool) :
    bankedGateMat even (idleAnc0 n a0B) = 1 := by
  cases a0B <;> simp [idleAnc0, bankedGateMat]

lemma idleAnc0_nextBank {n : ℕ} (even a0B : Bool) (q : Fin (n + 3)) :
    (idleAnc0 n a0B).nextBank even (restBank n a0B q) q = restBank n (!a0B) q := by
  cases a0B <;> by_cases hq : q = anc0 n <;> simp [idleAnc0, BankedGate.nextBank, restBank, hq]

/-- Full correctness specification of `compileGateBlocks`:
    length `≤ 3`, valid from `restBank n a0B` ending at `restBank n a0B'`,
    exact matrix `univGateMat (liftUnivGate g)`, and balanced `CZ` imbalance in `{0, 1}`. -/
lemma compileGateBlocks_spec {n : ℕ} (a0B czP : Bool) (g : UnivGate n) :
    let res := compileGateBlocks a0B czP g
    res.1.length ≤ 3 ∧
    BlockListValid (restBank n a0B) res.1 ∧
    blockListFinalBank (restBank n a0B) res.1 = restBank n res.2.1 ∧
    blockListMat res.1 = univGateMat (liftUnivGate g) ∧
    BlockListBal (if czP then 1 else 0) res.1 ∧
    (if czP then (1 : ℤ) else 0) + blockListDelta res.1 = (if res.2.2 then 1 else 0) := by
  cases g with
  | H j =>
    refine ⟨by simp [compileGateBlocks], ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · refine ⟨by simp [restBank, (anc0_ne_anc1 n).symm], by simp [restBank, (anc0_ne_anc2 n).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc1 j).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc2 j).symm],
          idleAnc0_not_anc1 a0B, idleAnc0_not_anc2 a0B,
          ⟨logQ j, Nat.le_of_lt j.isLt, by simp [BankedGate.actsOn]⟩,
          ⟨anc0 n, by simp [anc0], idleAnc0_actsOn_anc0 a0B⟩,
          by simp [BankedGate.validAt, restBank, logQ_ne_anc0 j], ?_⟩
        have hbk : (fun q => (BankedGate.H (logQ j)).nextBank true (restBank n a0B q) q) = restBank n a0B := by
          funext q; by_cases hq : q = logQ j
          · subst hq; simp [BankedGate.nextBank, restBank, logQ_ne_anc0 j]
          · simp [BankedGate.nextBank, hq]
        rw [hbk]; exact idleAnc0_valid false a0B
      · constructor <;>
        · simp only [pairNextBank]
          rw [BankedGate.nextBank_of_not_actsOn _ _ _ _ (by first | exact idleAnc0_not_anc1 a0B | exact idleAnc0_not_anc2 a0B)]
          simp [BankedGate.nextBank, restBank, (logQ_ne_anc1 j).symm, (logQ_ne_anc2 j).symm,
            (anc0_ne_anc1 n).symm, (anc0_ne_anc2 n).symm]
    · funext q
      simp only [compileGateBlocks, blockListFinalBank, pairNextBank]
      have hH : (BankedGate.H (logQ j)).nextBank true (restBank n a0B q) q = restBank n a0B q := by
        by_cases hq : q = logQ j
        · subst hq; simp [BankedGate.nextBank, restBank, logQ_ne_anc0 j]
        · simp [BankedGate.nextBank, hq]
      rw [hH, idleAnc0_nextBank]
    · simp only [compileGateBlocks, blockListMat, idleAnc0_mat, Matrix.one_mul, liftUnivGate, univGateMat]
    · cases a0B <;> cases czP <;> simp [compileGateBlocks, BlockListBal, isCZStep, idleAnc0]
    · cases a0B <;> cases czP <;> simp [compileGateBlocks, blockListDelta, isCZStep, idleAnc0]
  | T j =>
    have hbk1 : pairNextBank (.Xfer (logQ j) .A .B, idleAnc0 n a0B) (restBank n a0B) =
        fun q => if q = logQ j then .B else restBank n (!a0B) q := by
      funext q
      simp only [pairNextBank]
      by_cases hqj : q = logQ j
      · subst hqj
        rw [BankedGate.nextBank_of_not_actsOn _ _ _ _ (by cases a0B <;> simp [idleAnc0, BankedGate.actsOn, logQ_ne_anc0 j])]
        simp [BankedGate.nextBank]
      · have hx : (BankedGate.Xfer (logQ j) .A .B).nextBank true (restBank n a0B q) q = restBank n a0B q := by
          simp [BankedGate.nextBank, hqj]
        rw [hx, idleAnc0_nextBank, ite_eq_right hqj]
    have hbk2 : pairNextBank (.T (logQ j), .Xfer (logQ j) .B .A)
        (fun q => if q = logQ j then .B else restBank n (!a0B) q) = restBank n (!a0B) := by
      funext q
      by_cases hqj : q = logQ j
      · subst hqj; simp [pairNextBank, BankedGate.nextBank, restBank, logQ_ne_anc0 j]
      · simp [pairNextBank, BankedGate.nextBank, hqj]
    refine ⟨by simp [compileGateBlocks], ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · refine ⟨by simp [restBank, (anc0_ne_anc1 n).symm], by simp [restBank, (anc0_ne_anc2 n).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc1 j).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc2 j).symm],
          idleAnc0_not_anc1 a0B, idleAnc0_not_anc2 a0B,
          ⟨logQ j, Nat.le_of_lt j.isLt, by simp [BankedGate.actsOn]⟩,
          ⟨anc0 n, by simp [anc0], idleAnc0_actsOn_anc0 a0B⟩,
          ⟨by simp [restBank, logQ_ne_anc0 j], by simp [validXfer]⟩, ?_⟩
        refine (BankedGate.validAt_congr_actsOn false (idleAnc0 n a0B) ?_).mpr (idleAnc0_valid false a0B)
        intro q hq
        have hq0 : q = anc0 n := by cases a0B <;> simpa [idleAnc0, BankedGate.actsOn] using hq
        subst hq0; simp [BankedGate.nextBank, (logQ_ne_anc0 j).symm]
      · rw [hbk1]
        refine ⟨by simp [restBank, (logQ_ne_anc1 j).symm, (anc0_ne_anc1 n).symm],
          by simp [restBank, (logQ_ne_anc2 j).symm, (anc0_ne_anc2 n).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc1 j).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc2 j).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc1 j).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc2 j).symm],
          ⟨logQ j, Nat.le_of_lt j.isLt, by simp [BankedGate.actsOn]⟩,
          ⟨logQ j, Nat.le_of_lt j.isLt, by simp [BankedGate.actsOn]⟩,
          by simp [BankedGate.validAt],
          ⟨by simp [BankedGate.nextBank], by simp [validXfer]⟩⟩
      · rw [hbk1, hbk2]
        exact ⟨by simp [restBank, (anc0_ne_anc1 n).symm], by simp [restBank, (anc0_ne_anc2 n).symm]⟩
    · simp only [compileGateBlocks, blockListFinalBank, hbk1, hbk2]
    · simp only [compileGateBlocks, blockListMat, idleAnc0_mat, liftUnivGate, univGateMat]
      simp [bankedGateMat]
    · cases a0B <;> cases czP <;> simp [compileGateBlocks, BlockListBal, isCZStep, idleAnc0]
    · cases a0B <;> cases czP <;> simp [compileGateBlocks, blockListDelta, isCZStep, idleAnc0]
  | Tdg j =>
    have hbk1 : pairNextBank (.Xfer (logQ j) .A .B, .T (logQ j)) (restBank n a0B) =
        fun q => if q = logQ j then .B else restBank n a0B q := by
      funext q
      by_cases hqj : q = logQ j
      · subst hqj; simp [pairNextBank, BankedGate.nextBank]
      · simp [pairNextBank, BankedGate.nextBank, hqj]
    have hbk2 : pairNextBank (.Xfer (logQ j) .B .A, idleAnc0 n a0B)
        (fun q => if q = logQ j then .B else restBank n a0B q) = restBank n (!a0B) := by
      funext q
      simp only [pairNextBank]
      by_cases hqj : q = logQ j
      · subst hqj
        rw [BankedGate.nextBank_of_not_actsOn _ _ _ _ (by cases a0B <;> simp [idleAnc0, BankedGate.actsOn, logQ_ne_anc0 j])]
        simp [BankedGate.nextBank, restBank, logQ_ne_anc0 j]
      · have hx : (BankedGate.Xfer (logQ j) .B .A).nextBank true
            (if q = logQ j then .B else restBank n a0B q) q = restBank n a0B q := by
          simp [BankedGate.nextBank, hqj]
        rw [hx, idleAnc0_nextBank]
    refine ⟨by simp [compileGateBlocks], ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · refine ⟨by simp [restBank, (anc0_ne_anc1 n).symm], by simp [restBank, (anc0_ne_anc2 n).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc1 j).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc2 j).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc1 j).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc2 j).symm],
          ⟨logQ j, Nat.le_of_lt j.isLt, by simp [BankedGate.actsOn]⟩,
          ⟨logQ j, Nat.le_of_lt j.isLt, by simp [BankedGate.actsOn]⟩,
          ⟨by simp [restBank, logQ_ne_anc0 j], by simp [validXfer]⟩,
          by simp [BankedGate.validAt, BankedGate.nextBank]⟩
      · rw [hbk1]
        refine ⟨by simp [restBank, (logQ_ne_anc1 j).symm, (anc0_ne_anc1 n).symm],
          by simp [restBank, (logQ_ne_anc2 j).symm, (anc0_ne_anc2 n).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc1 j).symm],
          by simp [BankedGate.actsOn, (logQ_ne_anc2 j).symm],
          idleAnc0_not_anc1 a0B, idleAnc0_not_anc2 a0B,
          ⟨logQ j, Nat.le_of_lt j.isLt, by simp [BankedGate.actsOn]⟩,
          ⟨anc0 n, by simp [anc0], idleAnc0_actsOn_anc0 a0B⟩,
          ⟨by simp, by simp [validXfer]⟩, ?_⟩
        refine (BankedGate.validAt_congr_actsOn false (idleAnc0 n a0B) ?_).mpr (idleAnc0_valid false a0B)
        intro q hq
        have hq0 : q = anc0 n := by cases a0B <;> simpa [idleAnc0, BankedGate.actsOn] using hq
        subst hq0; simp [BankedGate.nextBank, (logQ_ne_anc0 j).symm]
      · rw [hbk1, hbk2]
        exact ⟨by simp [restBank, (anc0_ne_anc1 n).symm], by simp [restBank, (anc0_ne_anc2 n).symm]⟩
    · simp only [compileGateBlocks, blockListFinalBank, hbk1, hbk2]
    · simp only [compileGateBlocks, blockListMat, idleAnc0_mat, liftUnivGate, univGateMat]
      simp [bankedGateMat]
    · cases a0B <;> cases czP <;> simp [compileGateBlocks, BlockListBal, isCZStep, idleAnc0]
    · cases a0B <;> cases czP <;> simp [compileGateBlocks, blockListDelta, isCZStep, idleAnc0]
  | CZ j k hne =>
    have hne' : logQ j ≠ logQ k := fun h => hne (logQ_inj h)
    cases czP with
    | false =>
      have hbk1 : pairNextBank (.Xfer (logQ k) .A .B, idleAnc0 n a0B) (restBank n a0B) =
          fun q => if q = logQ k then .B else restBank n (!a0B) q := by
        funext q; simp only [pairNextBank]
        by_cases hqk : q = logQ k
        · subst hqk
          rw [BankedGate.nextBank_of_not_actsOn _ _ _ _ (by cases a0B <;> simp [idleAnc0, BankedGate.actsOn, logQ_ne_anc0 k])]
          simp [BankedGate.nextBank]
        · have hx : (BankedGate.Xfer (logQ k) .A .B).nextBank true (restBank n a0B q) q = restBank n a0B q := by
            simp [BankedGate.nextBank, hqk]
          rw [hx, idleAnc0_nextBank, ite_eq_right hqk]
      have hbk2 : pairNextBank (.CZ (logQ j) (logQ k) hne', .Xfer (logQ j) .C .A)
          (fun q => if q = logQ k then .B else restBank n (!a0B) q) =
          fun q => if q = logQ k then .D else restBank n (!a0B) q := by
        funext q; simp only [pairNextBank]
        by_cases hqk : q = logQ k
        · subst hqk; simp [BankedGate.nextBank, hne'.symm]
        · by_cases hqj : q = logQ j
          · subst hqj; simp [BankedGate.nextBank, restBank, logQ_ne_anc0 j, hne']
          · simp [BankedGate.nextBank, hqj, hqk]
      have hbk3 : pairNextBank (.Xfer (logQ k) .D .B, .Xfer (logQ k) .B .A)
          (fun q => if q = logQ k then .D else restBank n (!a0B) q) = restBank n (!a0B) := by
        funext q
        by_cases hqk : q = logQ k
        · subst hqk; simp [pairNextBank, BankedGate.nextBank, restBank, logQ_ne_anc0 k]
        · simp [pairNextBank, BankedGate.nextBank, hqk]
      refine ⟨by simp [compileGateBlocks], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [compileGateBlocks, Bool.not_false, ↓reduceIte, BlockListValid]
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine ⟨by simp [restBank, (anc0_ne_anc1 n).symm], by simp [restBank, (anc0_ne_anc2 n).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc1 k).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc2 k).symm],
            idleAnc0_not_anc1 a0B, idleAnc0_not_anc2 a0B,
            ⟨logQ k, Nat.le_of_lt k.isLt, by simp [BankedGate.actsOn]⟩,
            ⟨anc0 n, by simp [anc0], idleAnc0_actsOn_anc0 a0B⟩,
            ⟨by simp [restBank, logQ_ne_anc0 k], by simp [validXfer]⟩, ?_⟩
          refine (BankedGate.validAt_congr_actsOn false (idleAnc0 n a0B) ?_).mpr (idleAnc0_valid false a0B)
          intro q hq
          have hq0 : q = anc0 n := by cases a0B <;> simpa [idleAnc0, BankedGate.actsOn] using hq
          subst hq0; simp [BankedGate.nextBank, (logQ_ne_anc0 k).symm]
        · rw [hbk1]
          refine ⟨by simp [restBank, (logQ_ne_anc1 k).symm, (anc0_ne_anc1 n).symm],
            by simp [restBank, (logQ_ne_anc2 k).symm, (anc0_ne_anc2 n).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc1 j).symm, (logQ_ne_anc1 k).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc2 j).symm, (logQ_ne_anc2 k).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc1 j).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc2 j).symm],
            ⟨logQ j, Nat.le_of_lt j.isLt, by simp [BankedGate.actsOn]⟩,
            ⟨logQ j, Nat.le_of_lt j.isLt, by simp [BankedGate.actsOn]⟩,
            ⟨by simp [hne', restBank, logQ_ne_anc0 j], by simp⟩,
            ⟨by simp [BankedGate.nextBank], by simp [validXfer]⟩⟩
        · rw [hbk1, hbk2]
          refine ⟨by simp [restBank, (logQ_ne_anc1 k).symm, (anc0_ne_anc1 n).symm],
            by simp [restBank, (logQ_ne_anc2 k).symm, (anc0_ne_anc2 n).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc1 k).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc2 k).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc1 k).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc2 k).symm],
            ⟨logQ k, Nat.le_of_lt k.isLt, by simp [BankedGate.actsOn]⟩,
            ⟨logQ k, Nat.le_of_lt k.isLt, by simp [BankedGate.actsOn]⟩,
            ⟨by simp, by simp [validXfer]⟩,
            ⟨by simp [BankedGate.nextBank], by simp [validXfer]⟩⟩
        · rw [hbk1, hbk2, hbk3]
          exact ⟨by simp [restBank, (anc0_ne_anc1 n).symm], by simp [restBank, (anc0_ne_anc2 n).symm]⟩
      · simp only [compileGateBlocks, Bool.not_false, ↓reduceIte, blockListFinalBank, hbk1, hbk2, hbk3]
      · simp only [compileGateBlocks, Bool.not_false, ↓reduceIte, blockListMat, idleAnc0_mat, liftUnivGate, univGateMat]
        simp [bankedGateMat]
      · cases a0B <;> simp [compileGateBlocks, BlockListBal, isCZStep, idleAnc0]
      · cases a0B <;> simp [compileGateBlocks, blockListDelta, isCZStep, idleAnc0]
    | true =>
      have hbk1 : pairNextBank (.Xfer (logQ j) .A .C, .Xfer (logQ k) .A .B) (restBank n a0B) =
          fun q => if q = logQ k then .B else if q = logQ j then .C else restBank n a0B q := by
        funext q
        by_cases hqk : q = logQ k
        · subst hqk; simp [pairNextBank, BankedGate.nextBank]
        · by_cases hqj : q = logQ j
          · subst hqj; simp [pairNextBank, BankedGate.nextBank, hqk]
          · simp [pairNextBank, BankedGate.nextBank, hqj, hqk]
      have hbk2 : pairNextBank (.Xfer (logQ k) .B .D, .CZ (logQ j) (logQ k) hne')
          (fun q => if q = logQ k then .B else if q = logQ j then .C else restBank n a0B q) =
          fun q => if q = logQ k then .B else restBank n a0B q := by
        funext q; simp only [pairNextBank]
        by_cases hqk : q = logQ k
        · subst hqk; simp [BankedGate.nextBank, hne'.symm]
        · by_cases hqj : q = logQ j
          · subst hqj; simp [BankedGate.nextBank, restBank, logQ_ne_anc0 j, hne']
          · simp [BankedGate.nextBank, hqj, hqk]
      have hbk3 : pairNextBank (.Xfer (logQ k) .B .A, idleAnc0 n a0B)
          (fun q => if q = logQ k then .B else restBank n a0B q) = restBank n (!a0B) := by
        funext q; simp only [pairNextBank]
        by_cases hqk : q = logQ k
        · subst hqk
          rw [BankedGate.nextBank_of_not_actsOn _ _ _ _ (by cases a0B <;> simp [idleAnc0, BankedGate.actsOn, logQ_ne_anc0 k])]
          simp [BankedGate.nextBank, restBank, logQ_ne_anc0 k]
        · have hx : (BankedGate.Xfer (logQ k) .B .A).nextBank true
              (if q = logQ k then .B else restBank n a0B q) q = restBank n a0B q := by
            simp [BankedGate.nextBank, hqk]
          rw [hx, idleAnc0_nextBank]
      refine ⟨by simp [compileGateBlocks], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [compileGateBlocks, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BlockListValid]
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine ⟨by simp [restBank, (anc0_ne_anc1 n).symm], by simp [restBank, (anc0_ne_anc2 n).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc1 j).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc2 j).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc1 k).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc2 k).symm],
            ⟨logQ j, Nat.le_of_lt j.isLt, by simp [BankedGate.actsOn]⟩,
            ⟨logQ k, Nat.le_of_lt k.isLt, by simp [BankedGate.actsOn]⟩,
            ⟨by simp [restBank, logQ_ne_anc0 j], by simp [validXfer]⟩,
            ⟨by simp [BankedGate.nextBank, hne'.symm, restBank, logQ_ne_anc0 k], by simp [validXfer]⟩⟩
        · rw [hbk1]
          refine ⟨by simp [restBank, (logQ_ne_anc1 k).symm, (logQ_ne_anc1 j).symm, (anc0_ne_anc1 n).symm],
            by simp [restBank, (logQ_ne_anc2 k).symm, (logQ_ne_anc2 j).symm, (anc0_ne_anc2 n).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc1 k).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc2 k).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc1 j).symm, (logQ_ne_anc1 k).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc2 j).symm, (logQ_ne_anc2 k).symm],
            ⟨logQ k, Nat.le_of_lt k.isLt, by simp [BankedGate.actsOn]⟩,
            ⟨logQ j, Nat.le_of_lt j.isLt, by simp [BankedGate.actsOn]⟩,
            ⟨by simp, by simp [validXfer]⟩,
            ⟨by simp [BankedGate.nextBank, hne'], by simp [BankedGate.nextBank]⟩⟩
        · rw [hbk1, hbk2]
          refine ⟨by simp [restBank, (logQ_ne_anc1 k).symm, (anc0_ne_anc1 n).symm],
            by simp [restBank, (logQ_ne_anc2 k).symm, (anc0_ne_anc2 n).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc1 k).symm],
            by simp [BankedGate.actsOn, (logQ_ne_anc2 k).symm],
            idleAnc0_not_anc1 a0B, idleAnc0_not_anc2 a0B,
            ⟨logQ k, Nat.le_of_lt k.isLt, by simp [BankedGate.actsOn]⟩,
            ⟨anc0 n, by simp [anc0], idleAnc0_actsOn_anc0 a0B⟩,
            ⟨by simp, by simp [validXfer]⟩, ?_⟩
          refine (BankedGate.validAt_congr_actsOn false (idleAnc0 n a0B) ?_).mpr (idleAnc0_valid false a0B)
          intro q hq
          have hq0 : q = anc0 n := by cases a0B <;> simpa [idleAnc0, BankedGate.actsOn] using hq
          subst hq0; simp [BankedGate.nextBank, (logQ_ne_anc0 k).symm]
        · rw [hbk1, hbk2, hbk3]
          exact ⟨by simp [restBank, (anc0_ne_anc1 n).symm], by simp [restBank, (anc0_ne_anc2 n).symm]⟩
      · simp only [compileGateBlocks, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          blockListFinalBank, hbk1, hbk2, hbk3]
      · simp only [compileGateBlocks, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          blockListMat, idleAnc0_mat, liftUnivGate, univGateMat]
        simp [bankedGateMat]
      · cases a0B <;> simp [compileGateBlocks, BlockListBal, isCZStep, idleAnc0]
      · cases a0B <;> simp [compileGateBlocks, blockListDelta, isCZStep, idleAnc0]

/-- Inductive specification of `compileBlocks` over arbitrary circuits `V : List (UnivGate n)`. -/
lemma compileBlocks_spec {n : ℕ} (a0B czP : Bool) (V : List (UnivGate n)) :
    let res := compileBlocks a0B czP V
    res.1.length ≤ 3 * V.length ∧
    BlockListValid (restBank n a0B) res.1 ∧
    blockListFinalBank (restBank n a0B) res.1 = restBank n res.2.1 ∧
    blockListMat res.1 = univCircuitMat (V.map liftUnivGate) ∧
    BlockListBal (if czP then 1 else 0) res.1 ∧
    (if czP then (1 : ℤ) else 0) + blockListDelta res.1 = (if res.2.2 then 1 else 0) := by
  induction V generalizing a0B czP with
  | nil =>
    refine ⟨by simp [compileBlocks], ?_, rfl, rfl, ?_, by simp [compileBlocks, blockListDelta]; rfl⟩
    · exact ⟨by simp [restBank, (anc0_ne_anc1 n).symm], by simp [restBank, (anc0_ne_anc2 n).symm]⟩
    · cases czP <;> simp [compileBlocks, BlockListBal]
  | cons g gs ih =>
    have hg := compileGateBlocks_spec a0B czP g
    set r1 := compileGateBlocks a0B czP g
    have hgs := ih r1.2.1 r1.2.2
    set r2 := compileBlocks r1.2.1 r1.2.2 gs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [compileBlocks, List.length_append, List.length_cons]
      have h1 : r1.1.length ≤ 3 := hg.1
      have h2 : r2.1.length ≤ 3 * gs.length := hgs.1
      dsimp only [r1, r2] at h1 h2
      omega
    · refine blockListValid_append hg.2.1 ?_
      rw [hg.2.2.1]
      exact hgs.2.1
    · simp only [compileBlocks, blockListFinalBank_append]
      change blockListFinalBank (blockListFinalBank (restBank n a0B) r1.1) r2.1 = restBank n r2.2.1
      rw [hg.2.2.1]
      exact hgs.2.2.1
    · simp only [compileBlocks, blockListMat_append, List.map_cons, univCircuitMat]
      rw [hg.2.2.2.1, hgs.2.2.2.1]
    · refine blockListBal_append hg.2.2.2.2.1 ?_
      rw [hg.2.2.2.2.2]
      exact hgs.2.2.2.2.1
    · simp only [compileBlocks, blockListDelta_append]
      rw [← add_assoc, hg.2.2.2.2.2]
      exact hgs.2.2.2.2.2

/-- Compiled step count of a universal circuit `V : List (UnivGate n)`. -/
def compiledLength {n : ℕ} (V : List (UnivGate n)) : ℕ :=
  6 * (compileBlocks false false V).1.length

/-- **Constructive Compiler from Universal Circuits `{H, T, T†, CZ}` into `ValidBankedCircuit`**:
    Compiles any universal circuit `V : List (UnivGate n)` into a balanced, 3-step-distinct
    `ValidBankedCircuit (n + 3) (compiledLength V)` with `compiledLength V ≤ 18 * V.length`. -/
noncomputable def compileUnivCircuit {n : ℕ} (V : List (UnivGate n)) :
    ValidBankedCircuit (n + 3) (compiledLength V) :=
  mkCircuitFromBlocks (restBank n false) (compileBlocks false false V).1
    (compileBlocks_spec false false V).2.1

theorem compileUnivCircuit_length_le {n : ℕ} (V : List (UnivGate n)) :
    compiledLength V ≤ 18 * V.length := by
  have h := (compileBlocks_spec false false V).1
  unfold compiledLength; omega

theorem compileUnivCircuit_balanced {n : ℕ} (V : List (UnivGate n)) :
    ∀ k : ℕ, 2 * k ≤ compiledLength V → |czImbalance (compileUnivCircuit V) k| ≤ 1 := by
  have hbal : BlockListBal 0 (compileBlocks false false V).1 := by
    simpa using (compileBlocks_spec false false V).2.2.2.2.1
  exact mkCircuitFromBlocks_balanced (restBank n false) (compileBlocks false false V).1
    (compileBlocks_spec false false V).2.1 hbal

theorem compileUnivCircuit_unitary {n : ℕ} (V : List (UnivGate n)) :
    circuitPrefixU (compileUnivCircuit V) (Fin.last (compiledLength V)) =
      univCircuitMat (V.map liftUnivGate) := by
  unfold compileUnivCircuit compiledLength
  rw [mkCircuitFromBlocks_unitary]
  exact (compileBlocks_spec false false V).2.2.2.1

theorem compileUncompute_diag {n : ℕ} (V : List (UnivGate n)) (out : Fin n) (x0 : Fin n → Bool) :
    circuitPrefixU (compileUnivCircuit (uncomputeCircuit V out))
      (Fin.last (compiledLength (uncomputeCircuit V out))) (padAnc x0) (padAnc x0) =
      ((1 - 2 * acceptProb V out x0 : ℝ) : ℂ) := by
  rw [compileUnivCircuit_unitary, univCircuitMat_map_lift_padAnc, univCircuitMat_uncompute_diag]

end UniversalCircuitCompiler


/-! ## Part C: End-to-End Unified Theorem 8 & Concrete Nonvacuous Witness -/

section EndToEndTheoremEight

/-- **End-to-End Unified Theorem 8 (Universal Circuit → Balanced Star-Graph Bare Impurity BQP Closure)**:
    Starting from ANY universal quantum circuit `V : List (UnivGate n)` over `{H, T, T†, CZ}`,
    ANY output qubit `out : Fin n`, ANY input bitstring `x0 : Fin n → Bool`, and ANY detuning scale
    `Δ_det > 0` — with ZERO `ValidBankedCircuit`, ZERO `hbal`, ZERO `hamp`, and ZERO arbitrary `U`
    assumptions — there exist:
    - an explicitly constructed balanced `ValidBankedCircuit (n + 3) L` with `L ≤ 36 * V.length + 72`,
    - an explicit polynomial bound `1 / effKrawtchoukScale C ≤ 4 * (L+1)^4 * (8(n+3)(L+1)+4)^6`,
    - polynomial integer dressed energies `k` (`ε p = k p * Δ_det`),
    - an exact 10-channel disjoint star-graph single-particle Hamiltonian `h_quad` (zero bath–bath
      and zero inter-impurity couplings) with unitary eigenbasis `W_sp`,
    - the exact Bogoliubov Fock-space unitary `U` derived from `W_sp` satisfying
      `U * H₀_diag * Uᴴ = quadOp h_quad` and
      `U * fixedImpurity10 (circuitEtaC C) * Uᴴ = fixedImpurity10Bare impIdx`,
    - explicit polynomial `β`, `1 / g`, `T`, and unit-norm bare observables `A_bare, B_bare`,
    such that the equilibrium Gibbs real-time correlator of the true bare Hamiltonian
    `H_bare = quadOp h_quad + (g : ℂ) • fixedImpurity10Bare impIdx` achieves the unconditional
    `±7/30` BQP YES/NO separation for `acceptProb V out x0`. -/
theorem theorem_eight_universal_circuit_bqp_closure
    {n : ℕ} (V : List (UnivGate n)) (out : Fin n) (x0 : Fin n → Bool)
    {Δ_det : ℝ} (hΔ : 0 < Δ_det) :
    let L := compiledLength (uncomputeCircuit V out)
    let C := compileUnivCircuit (uncomputeCircuit V out)
    let N := fixedImpurityModes (n + 3) L
    L ≤ 36 * V.length + 72 ∧
    (∀ k : ℕ, 2 * k ≤ L → |czImbalance C k| ≤ 1) ∧
    1 / effKrawtchoukScale C ≤
      4 * ((L + 1 : ℕ) : ℝ) ^ 4 * ((8 * (n + 3) * (L + 1) + 4 : ℕ) : ℝ) ^ 6 ∧
    ∃ (k : Fin N → ℕ)
      (impIdx : Fin 10 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
      (β g T : ℝ)
      (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      (∀ p, 1 ≤ k p ∧ k p ≤ 1 + 2 * numIndepVars (n + 3) L * (N ^ 4 + N ^ 6 + 1)) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W_sp (impIdx α) p = circuitEtaC C α p) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β_, j ≠ impIdx β_) → h_quad i j = 0) ∧
      (∀ α β_ : Fin 10, α ≠ β_ → h_quad (impIdx α) (impIdx β_) = 0) ∧
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ i : Fin N, U * dressedAnnihilate (fun p => W_sp i p) * Uᴴ = jwAnnihilate i) ∧
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
      U * H₀_diag * Uᴴ = quadOp h_quad ∧
      U * fixedImpurity10 (circuitEtaC C) * Uᴴ = fixedImpurity10Bare impIdx ∧
      0 < β ∧ β ≤ ((N : ℝ) + 7) / Δ_det ∧
      let B_0 : ℝ := 2 * (N : ℝ) * (18 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
      0 < g ∧ 1 / g = 20 * (2 * B_0 * β + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScale C)) ∧
      0 < T ∧ T = (Real.pi / 2) / (g * effKrawtchoukScale C) ∧
      ‖A_bare‖ ≤ 1 ∧ ‖B_bare‖ ≤ 1 ∧
      let H_bare := quadOp h_quad + (g : ℂ) • fixedImpurity10Bare impIdx
      let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
      let E_enc : ℝ := E (encGenState C 0 (fun _ => false))
      let r := (I ^ L * Complex.exp (I * ((E_enc : ℂ) * (T : ℂ))) * G_meas_bare).re
      (2 / 3 ≤ acceptProb V out x0 → r ≤ -(7 / 30)) ∧
      (acceptProb V out x0 ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro L C N
  have hlen : L ≤ 36 * V.length + 72 := by
    have h1 := compileUnivCircuit_length_le (uncomputeCircuit V out)
    rw [uncomputeCircuit_length] at h1
    omega
  have hbal : ∀ k : ℕ, 2 * k ≤ L → |czImbalance C k| ≤ 1 :=
    compileUnivCircuit_balanced (uncomputeCircuit V out)
  have hpoly : 1 / effKrawtchoukScale C ≤
      4 * ((L + 1 : ℕ) : ℝ) ^ 4 * ((8 * (n + 3) * (L + 1) + 4 : ℕ) : ℝ) ^ 6 :=
    effKrawtchoukScale_inv_poly_of_balanced C hbal
  have hamp : circuitPrefixU C (Fin.last L) (padAnc x0) (padAnc x0) =
      ((1 - 2 * acceptProb V out x0 : ℝ) : ℂ) :=
    compileUncompute_diag V out x0
  exact ⟨hlen, hbal, hpoly,
    theorem_eight_bare_linked_bqp_closure C (padAnc x0) (acceptProb V out x0) hamp hΔ⟩

/-! ### Concrete Nonvacuous Witness Circuit Containing `H`, `T`, `T†`, and `CZ` -/

/-- Concrete 2-qubit universal circuit exercising all four gate types (`H`, `T`, `T†`, `CZ`):
    applies `H 0 · T^4 0 · H 0 = X 0`, then `CZ 0 1`, then `T† 1 · T 1 = I`, mapping
    `|00⟩ ↦ |10⟩` so `acceptProb witnessCircuit 0 |00⟩ = 1` (a YES instance). -/
def witnessCircuit : List (UnivGate 2) :=
  [ UnivGate.H 0,
    UnivGate.T 0, UnivGate.T 0, UnivGate.T 0, UnivGate.T 0,
    UnivGate.H 0,
    UnivGate.CZ 0 1 (by decide),
    UnivGate.Tdg 1,
    UnivGate.T 1 ]

lemma witnessCircuit_acceptProb :
    acceptProb witnessCircuit 0 (fun _ => false) = 1 := by
  -- Evaluate univCircuitMat witnessCircuit = CZ 0 1 * (H 0 * Z 0 * H 0)
  have hTcancel : univGateMat (UnivGate.T (1 : Fin 2)) * univGateMat (UnivGate.Tdg (1 : Fin 2)) = 1 := by
    have h := (univGateMat_unitary (UnivGate.T (1 : Fin 2))).1
    rwa [← univGateMat_adjoint (UnivGate.T (1 : Fin 2))] at h
  have hHZH : ∀ y x : Fin 2 → Bool,
      (univGateMat (UnivGate.H (0 : Fin 2)) *
        Matrix.diagonal (fun z : Fin 2 → Bool => if z 0 = true then (-1 : ℂ) else 1) *
        univGateMat (UnivGate.H (0 : Fin 2))) y x =
      if y 0 = !x 0 ∧ y 1 = x 1 then 1 else 0 := by
    intro y x
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    have hhalf : ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
      rw [hr]; push_cast; ring
    have hsum :
        ∑ z : Fin 2 → Bool,
          (univGateMat (UnivGate.H (0 : Fin 2)) y z * (if z 0 = true then (-1 : ℂ) else 1)) *
            univGateMat (UnivGate.H (0 : Fin 2)) z x =
        ((univGateMat (UnivGate.H (0 : Fin 2)) y (fun q => if q = 0 then false else x 1) * 1) *
            univGateMat (UnivGate.H (0 : Fin 2)) (fun q => if q = 0 then false else x 1) x) +
        ((univGateMat (UnivGate.H (0 : Fin 2)) y (fun q => if q = 0 then true else x 1) * (-1 : ℂ)) *
            univGateMat (UnivGate.H (0 : Fin 2)) (fun q => if q = 0 then true else x 1) x) := by
      let z0 : Fin 2 → Bool := fun q => if q = 0 then false else x 1
      let z1 : Fin 2 → Bool := fun q => if q = 0 then true else x 1
      have hne : z0 ≠ z1 := by intro h; have := congrFun h 0; simp [z0, z1] at this
      have hpair :
          ∑ z ∈ ({z0, z1} : Finset (Fin 2 → Bool)),
            (univGateMat (UnivGate.H (0 : Fin 2)) y z * (if z 0 = true then (-1 : ℂ) else 1)) *
              univGateMat (UnivGate.H (0 : Fin 2)) z x =
          ((univGateMat (UnivGate.H (0 : Fin 2)) y z0 * 1) *
              univGateMat (UnivGate.H (0 : Fin 2)) z0 x) +
          ((univGateMat (UnivGate.H (0 : Fin 2)) y z1 * (-1 : ℂ)) *
              univGateMat (UnivGate.H (0 : Fin 2)) z1 x) := by
        rw [Finset.sum_pair hne]
        simp [z0, z1]
      rw [← hpair]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      have hnot : ¬∀ q : Fin 2, q ≠ 0 → z q = x q := by
        intro hall; apply hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases hz0 : z 0
        · left; funext q; fin_cases q
          · simp [z0, hz0]
          · simp [z0, hall 1 (by decide)]
        · right; funext q; fin_cases q
          · simp [z1, hz0]
          · simp [z1, hall 1 (by decide)]
      have hz1ne : z 1 ≠ x 1 := fun h1 => hnot fun q hq => by
        fin_cases q
        · exact absurd rfl hq
        · exact h1
      simp [univGateMat, bankedGateMat, hz1ne]
    rw [hsum]
    have hother_iff : ∀ a b : Fin 2 → Bool, (∀ q : Fin 2, q ≠ 0 → a q = b q) ↔ a 1 = b 1 := by
      intro a b; constructor
      · intro h; exact h 1 (by decide)
      · intro h q hq; fin_cases q
        · exact absurd rfl hq
        · exact h
    simp only [univGateMat, bankedGateMat, Matrix.of_apply, hother_iff]
    by_cases hy1 : y 1 = x 1
    · simp only [hy1, ↓reduceIte, and_true]
      cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp <;> linear_combination 2 * hhalf
    · simp [hy1]
  have hmat : ∀ y : Fin 2 → Bool,
      univCircuitMat witnessCircuit y (fun _ => false) =
        if y = (fun q : Fin 2 => q == 0) then 1 else 0 := by
    intro y
    have hsplit : witnessCircuit =
        [UnivGate.H (0 : Fin 2)] ++
        [UnivGate.T (0 : Fin 2), UnivGate.T 0, UnivGate.T 0, UnivGate.T 0] ++
        [UnivGate.H (0 : Fin 2)] ++
        [UnivGate.CZ (0 : Fin 2) 1 (by decide)] ++
        [UnivGate.Tdg (1 : Fin 2), UnivGate.T 1] := rfl
    rw [hsplit, univCircuitMat_append, univCircuitMat_append, univCircuitMat_append,
        univCircuitMat_append, univCircuitMat_fourT]
    have hlast : univCircuitMat [UnivGate.Tdg (1 : Fin 2), UnivGate.T 1] = 1 := by
      simpa [univCircuitMat, Matrix.one_mul] using hTcancel
    rw [hlast, Matrix.one_mul]
    simp only [univCircuitMat, Matrix.one_mul]
    have hcz : (univGateMat (UnivGate.CZ (0 : Fin 2) 1 (by decide)) *
        (univGateMat (UnivGate.H (0 : Fin 2)) *
          (Matrix.diagonal (fun z : Fin 2 → Bool => if z 0 = true then (-1 : ℂ) else 1) *
            univGateMat (UnivGate.H (0 : Fin 2))))) y (fun _ => false) =
        (if y 0 = true ∧ y 1 = true then (-1 : ℂ) else 1) *
          (if y 0 = true ∧ y 1 = false then 1 else 0) := by
      rw [← Matrix.mul_assoc (univGateMat (UnivGate.H (0 : Fin 2)))]
      change (Matrix.diagonal (fun z : Fin 2 → Bool => if z 0 = true ∧ z 1 = true then (-1 : ℂ) else 1) *
        (univGateMat (UnivGate.H (0 : Fin 2)) *
          Matrix.diagonal (fun z : Fin 2 → Bool => if z 0 = true then (-1 : ℂ) else 1) *
          univGateMat (UnivGate.H (0 : Fin 2)))) y (fun _ => false) = _
      rw [Matrix.diagonal_mul, hHZH]
      simp
    rw [hcz]
    by_cases hy : y = (fun q : Fin 2 => q == 0)
    · subst hy; simp
    · rw [ite_eq_right hy]
      by_cases h01 : y 0 = true ∧ y 1 = false
      · exfalso; apply hy; funext q; fin_cases q
        · simpa using h01.1
        · simpa using h01.2
      · simp [h01]
  unfold acceptProb
  rw [Finset.sum_eq_single (fun q : Fin 2 => q == 0)]
  · rw [hmat]; simp
  · intro y _ hy
    rw [hmat, ite_eq_right hy]; simp
  · intro h
    exfalso; apply h
    simp [Finset.mem_filter]

/-- Concrete nonvacuous YES-instance witness of `theorem_eight_universal_circuit_bqp_closure`
    for `witnessCircuit` at `Δ_det = 1`, yielding `r ≤ -(7 / 30)` with zero open assumptions. -/
theorem theorem_eight_concrete_yes_witness :
    let L := compiledLength (uncomputeCircuit witnessCircuit 0)
    let C := compileUnivCircuit (uncomputeCircuit witnessCircuit 0)
    let N := fixedImpurityModes 5 L
    L ≤ 396 ∧
    (∀ k : ℕ, 2 * k ≤ L → |czImbalance C k| ≤ 1) ∧
    1 / effKrawtchoukScale C ≤
      4 * ((L + 1 : ℕ) : ℝ) ^ 4 * ((8 * 5 * (L + 1) + 4 : ℕ) : ℝ) ^ 6 ∧
    ∃ (k : Fin N → ℕ)
      (impIdx : Fin 10 → Fin N) (_W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
      (β g T : ℝ)
      (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * 1
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
      U * H₀_diag * Uᴴ = quadOp h_quad ∧
      U * fixedImpurity10 (circuitEtaC C) * Uᴴ = fixedImpurity10Bare impIdx ∧
      0 < β ∧ 0 < g ∧ 0 < T ∧
      ‖A_bare‖ ≤ 1 ∧ ‖B_bare‖ ≤ 1 ∧
      let H_bare := quadOp h_quad + (g : ℂ) • fixedImpurity10Bare impIdx
      let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
      let E_enc : ℝ := E (encGenState C 0 (fun _ => false))
      let r := (I ^ L * Complex.exp (I * ((E_enc : ℂ) * (T : ℂ))) * G_meas_bare).re
      r ≤ -(7 / 30) := by
  have h := theorem_eight_universal_circuit_bqp_closure witnessCircuit 0 (fun _ => false)
    (Δ_det := 1) (by norm_num)
  rcases h with ⟨hlen, hbal, hpoly, k, impIdx, W_sp, h_quad, U, β, g, T, A_bare, B_bare,
    _, _, _, _, _, _, _, _, _, hU1, hU2, _, hH0, hImp, hβ, _, hg, _, hT, _, hA, hB, hyes, _⟩
  refine ⟨by simpa [witnessCircuit] using hlen, hbal, hpoly,
    k, impIdx, W_sp, h_quad, U, β, g, T, A_bare, B_bare,
    hU1, hU2, hH0, hImp, hβ, hg, hT, hA, hB, ?_⟩
  exact hyes (by rw [witnessCircuit_acceptProb]; norm_num)

end EndToEndTheoremEight

end ImpurityComplexity

