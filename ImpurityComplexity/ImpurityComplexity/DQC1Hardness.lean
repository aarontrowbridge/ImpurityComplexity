import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Infinite-temperature DQC1-completeness (Proposition 4 and Theorem 7)

This module formalizes the mathematical core of Section 7.1:
1. `dqc1_correlator_identity` & `dqc1_prob_identity` (Proposition 4): exact infinite-temperature
   DQC1 readout identities for any Hermitian unitary traceless `Z`.
2. `twoMode_car` & `majorana_pauli_algebra` (Theorem 7 encoding): concrete 4×4 realization of the
   two-mode fermionic pair `(c_a, c_b)` and its parity-even Majorana Pauli triple `(X̃, Ỹ, Z̃)`,
   proving Hermiticity, unitarity, tracelessness, `[X̃, Ỹ] = 2i Z̃`, `{X̃, Ỹ} = 0`, parity-evenness
   `[P, σ̃] = 0`, and commutation with the unused Majorana `γ_{b,2}`.
3. `off_resonant_leakage_le` (Theorem 7 swap-in error): for uniformly spaced bath energies
   `ω_j = j Δω`, `∑_{k ≠ j} V^2 / (ω_j - ω_k)^2 ≤ (π^2 / 3) (V / Δω)^2`.
4. `dqc1_ctrlU_trace_readout`, `dqc1_normalized_readout`, & `dqc1_readout_approx` (Theorem 7
   readout): exact trace formula `2^{-N} Tr(W† A W B) = 2^{1 - N_imp} Re(Tr U / d_bath)` and
   stability under approximation error.
-/

namespace ImpurityComplexity

open Matrix Complex
open scoped Matrix.Norms.L2Operator Kronecker

/-! ### 1. Proposition 4: Infinite-temperature DQC1 identities -/

section PropDQC1

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_conj_unitary (U Z : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    (Uᴴ * Z * U).trace = Z.trace := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  calc (Uᴴ * Z * U).trace = (U * (Uᴴ * Z)).trace := Matrix.trace_mul_comm (Uᴴ * Z) U
    _ = ((U * Uᴴ) * Z).trace := by rw [Matrix.mul_assoc]
    _ = Z.trace := by rw [hU', one_mul]

/-- **Proposition 4 (first identity):** For traceless `Z` (`Tr Z = 0`) and unitary `U`
    (`Uᴴ * U = 1`), with `ρ_DQC1 = d⁻¹ • (1 + Z)`,
    `d⁻¹ Tr(Uᴴ Z U Z) = Tr(Uᴴ Z U ρ_DQC1)`. -/
theorem dqc1_correlator_identity (U Z : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) (hZtr : Z.trace = 0) (d : ℂ) :
    d⁻¹ * (Uᴴ * Z * U * Z).trace =
      (Uᴴ * Z * U * (d⁻¹ • (1 + Z))).trace := by
  have htr : (Uᴴ * Z * U).trace = 0 := by rw [trace_conj_unitary U Z hU, hZtr]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_add, mul_one, Matrix.trace_add,
      htr, zero_add]

/-- **Proposition 4 (second identity):** With `P₀ = (1/2) • (1 + Z)`,
    `Tr(Uᴴ P₀ U ρ_DQC1) = (1 + d⁻¹ Tr(Uᴴ Z U Z)) / 2` when `Tr(1) = d`. -/
theorem dqc1_prob_identity (U Z : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) (hZtr : Z.trace = 0) (d : ℂ) (hd : (1 : Matrix n n ℂ).trace = d)
    (hd0 : d ≠ 0) :
    (Uᴴ * ((1 / 2 : ℂ) • (1 + Z)) * U * (d⁻¹ • (1 + Z))).trace =
      (1 + d⁻¹ * (Uᴴ * Z * U * Z).trace) / 2 := by
  have htr1 : (Uᴴ * Z * U).trace = 0 := by rw [trace_conj_unitary U Z hU, hZtr]
  have h1 : Uᴴ * ((1 / 2 : ℂ) • (1 + Z)) * U = (1 / 2 : ℂ) • (1 + Uᴴ * Z * U) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, mul_one, add_mul, hU]
  rw [h1, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have hexp : ((1 + Uᴴ * Z * U) * (1 + Z)).trace = d + (Uᴴ * Z * U * Z).trace := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add, hd, hZtr, htr1]
    ring
  rw [hexp]
  field_simp

end PropDQC1

/-! ### 2. Theorem 7: Parity-even 2-mode Majorana Pauli encoding -/

section MajoranaEncoding

noncomputable section

/-- Annihilation operator `c_a` on the 2-mode Fock space `Fin 4` (`|00⟩, |01⟩, |10⟩, |11⟩`). -/
def c_a : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1 else 0

/-- Annihilation operator `c_b` on the 2-mode Fock space `Fin 4` (with Jordan–Wigner sign). -/
def c_b : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => if i = 0 ∧ j = 1 then 1 else if i = 2 ∧ j = 3 then -1 else 0

def γ_a1 : Matrix (Fin 4) (Fin 4) ℂ := c_a + c_aᴴ
def γ_a2 : Matrix (Fin 4) (Fin 4) ℂ := I • (c_aᴴ - c_a)
def γ_b1 : Matrix (Fin 4) (Fin 4) ℂ := c_b + c_bᴴ
def γ_b2 : Matrix (Fin 4) (Fin 4) ℂ := I • (c_bᴴ - c_b)

def n_a : Matrix (Fin 4) (Fin 4) ℂ := c_aᴴ * c_a
def n_b : Matrix (Fin 4) (Fin 4) ℂ := c_bᴴ * c_b
def parity2 : Matrix (Fin 4) (Fin 4) ℂ := (1 - (2 : ℂ) • n_a) * (1 - (2 : ℂ) • n_b)

/-- Parity-even encoded Pauli operators `X̃, Ỹ, Z̃` on a 2-mode bath pair. -/
def X_tilde : Matrix (Fin 4) (Fin 4) ℂ := I • (γ_a2 * γ_b1)
def Y_tilde : Matrix (Fin 4) (Fin 4) ℂ := I • (γ_b1 * γ_a1)
def Z_tilde : Matrix (Fin 4) (Fin 4) ℂ := 1 - (2 : ℂ) • n_a

/-- Exact canonical anticommutation relations (CAR) for `(c_a, c_b)`. -/
theorem twoMode_car :
    c_a * c_a = 0 ∧ c_b * c_b = 0 ∧
    c_a * c_aᴴ + c_aᴴ * c_a = 1 ∧ c_b * c_bᴴ + c_bᴴ * c_b = 1 ∧
    c_a * c_b + c_b * c_a = 0 ∧ c_a * c_bᴴ + c_bᴴ * c_a = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
    simp [c_a, c_b, Matrix.mul_apply, Matrix.conjTranspose_apply]

private def X_tilde_nf : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1 else 0

private def Y_tilde_nf : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then I
    else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -I else 0

private def Z_tilde_nf : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -1 else 0

private def parity2_nf : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then 1
    else if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then -1 else 0

private def γ_b2_nf : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then I
    else if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then -I else 0

private lemma X_tilde_eq : X_tilde = X_tilde_nf := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [X_tilde, X_tilde_nf, γ_a2, γ_b1, c_a, c_b, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma Y_tilde_eq : Y_tilde = Y_tilde_nf := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [Y_tilde, Y_tilde_nf, γ_b1, γ_a1, c_a, c_b, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma Z_tilde_eq : Z_tilde = Z_tilde_nf := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [Z_tilde, Z_tilde_nf, n_a, c_a, Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
  norm_num

private lemma parity2_eq : parity2 = parity2_nf := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [parity2, parity2_nf, n_a, n_b, c_a, c_b, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
  norm_num

private lemma γ_b2_eq : γ_b2 = γ_b2_nf := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [γ_b2, γ_b2_nf, c_b, Matrix.conjTranspose_apply]

/-- **Theorem 7 (Encoding):** The parity-even Majorana triple `(X̃, Ỹ, Z̃)` on a 2-mode pair is
    Hermitian, involutive, traceless, obeys `[X̃, Ỹ] = 2i Z̃` and `{X̃, Ỹ} = 0`, commutes with
    fermion parity `P`, and commutes with the unused Majorana `γ_{b,2}`. -/
theorem majorana_pauli_herm_unitary_trace :
    X_tildeᴴ = X_tilde ∧ Y_tildeᴴ = Y_tilde ∧ Z_tildeᴴ = Z_tilde ∧
    X_tilde * X_tilde = 1 ∧ Y_tilde * Y_tilde = 1 ∧ Z_tilde * Z_tilde = 1 ∧
    X_tilde.trace = 0 ∧ Y_tilde.trace = 0 ∧ Z_tilde.trace = 0 := by
  rw [X_tilde_eq, Y_tilde_eq, Z_tilde_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X_tilde_nf, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Y_tilde_nf, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Z_tilde_nf, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X_tilde_nf, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Y_tilde_nf, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Z_tilde_nf, Matrix.mul_apply]
  · simp [X_tilde_nf, Matrix.trace, Fin.sum_univ_four]
  · simp [Y_tilde_nf, Matrix.trace, Fin.sum_univ_four]
  · simp [Z_tilde_nf, Matrix.trace, Fin.sum_univ_four]

theorem majorana_pauli_commutation :
    X_tilde * Y_tilde - Y_tilde * X_tilde = (2 * I) • Z_tilde ∧
    X_tilde * Y_tilde + Y_tilde * X_tilde = 0 ∧
    parity2 * X_tilde = X_tilde * parity2 ∧
    parity2 * Y_tilde = Y_tilde * parity2 ∧
    parity2 * Z_tilde = Z_tilde * parity2 ∧
    γ_b2 * X_tilde = X_tilde * γ_b2 ∧
    γ_b2 * Y_tilde = Y_tilde * γ_b2 ∧
    γ_b2 * Z_tilde = Z_tilde * γ_b2 := by
  rw [X_tilde_eq, Y_tilde_eq, Z_tilde_eq, parity2_eq, γ_b2_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
    simp [X_tilde_nf, Y_tilde_nf, Z_tilde_nf, parity2_nf, γ_b2_nf, Matrix.mul_apply] <;>
    ring

theorem majorana_pauli_algebra :
    X_tildeᴴ = X_tilde ∧ Y_tildeᴴ = Y_tilde ∧ Z_tildeᴴ = Z_tilde ∧
    X_tilde * X_tilde = 1 ∧ Y_tilde * Y_tilde = 1 ∧ Z_tilde * Z_tilde = 1 ∧
    X_tilde.trace = 0 ∧ Y_tilde.trace = 0 ∧ Z_tilde.trace = 0 ∧
    X_tilde * Y_tilde - Y_tilde * X_tilde = (2 * I) • Z_tilde ∧
    X_tilde * Y_tilde + Y_tilde * X_tilde = 0 ∧
    parity2 * X_tilde = X_tilde * parity2 ∧
    parity2 * Y_tilde = Y_tilde * parity2 ∧
    parity2 * Z_tilde = Z_tilde * parity2 ∧
    γ_b2 * X_tilde = X_tilde * γ_b2 ∧
    γ_b2 * Y_tilde = Y_tilde * γ_b2 ∧
    γ_b2 * Z_tilde = Z_tilde * γ_b2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := majorana_pauli_herm_unitary_trace
  obtain ⟨h10, h11, h12, h13, h14, h15, h16, h17⟩ := majorana_pauli_commutation
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

end

end MajoranaEncoding

/-! ### 3. Theorem 7: Off-resonant leakage bound -/

section OffResonantLeakage

/-- Partial sum of `1 / m^2` over `m ∈ {1, ..., N}` is at most `π^2 / 6`. -/
lemma sum_inv_sq_le_pi_sq_div_six (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
  have hsum : HasSum (fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
    simpa [one_div] using hasSum_zeta_two
  exact sum_le_hasSum (Finset.Icc 1 N) (fun m _ => by positivity) hsum

/-- **Theorem 7 (Off-resonant swap-in leakage bound):**
    For uniformly spaced bath energies `ω_j = j Δω` (`1 ≤ j ≤ n`, `Δω > 0`),
    `∑_{k ∈ {1..n}, k ≠ j} V^2 / (ω_j - ω_k)^2 ≤ (π^2 / 3) (V / Δω)^2`. -/
theorem off_resonant_leakage_le (n j : ℕ) (V Δω : ℝ) (hΔ : 0 < Δω) :
    ∑ k ∈ (Finset.Icc 1 n).erase j, V ^ 2 / (((j : ℝ) * Δω - (k : ℝ) * Δω) ^ 2) ≤
      (Real.pi ^ 2 / 3) * (V / Δω) ^ 2 := by
  have hfac : ∀ k ∈ (Finset.Icc 1 n).erase j,
      V ^ 2 / (((j : ℝ) * Δω - (k : ℝ) * Δω) ^ 2) =
        (V / Δω) ^ 2 * (1 / (((j : ℝ) - (k : ℝ)) ^ 2)) := by
    intro k _
    have hΔ0 : Δω ≠ 0 := hΔ.ne'
    field_simp
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
  have hsplit :
      ∑ k ∈ (Finset.Icc 1 n).erase j, (1 : ℝ) / (((j : ℝ) - (k : ℝ)) ^ 2) ≤
        Real.pi ^ 2 / 3 := by
    let S_lt := ((Finset.Icc 1 n).erase j).filter (fun k => k < j)
    let S_gt := ((Finset.Icc 1 n).erase j).filter (fun k => j < k)
    have hpart : (Finset.Icc 1 n).erase j = S_lt ∪ S_gt := by
      ext k
      simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro ⟨hne, hmem⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨⟨hne, hmem⟩, hlt⟩
        · exact Or.inr ⟨⟨hne, hmem⟩, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [S_lt, S_gt, Finset.mem_filter] at hk1 hk2
      omega
    rw [hpart, Finset.sum_union hdisj]
    have hlt_bound : ∑ k ∈ S_lt, (1 : ℝ) / (((j : ℝ) - (k : ℝ)) ^ 2) ≤ Real.pi ^ 2 / 6 := by
      have hinj : ∑ k ∈ S_lt, (1 : ℝ) / (((j : ℝ) - (k : ℝ)) ^ 2) =
          ∑ m ∈ S_lt.image (fun k => j - k), (1 : ℝ) / ((m : ℝ) ^ 2) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k < j := (Finset.mem_filter.mp hk).2
          rw [Nat.cast_sub hkj.le]
        · intro a ha b hb hab
          have haj : a < j := (Finset.mem_filter.mp ha).2
          have hbj : b < j := (Finset.mem_filter.mp hb).2
          dsimp only at hab; omega
      rw [hinj]
      have hsub : S_lt.image (fun k => j - k) ⊆ Finset.Icc 1 j := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        have hkj : k < j := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_Icc]
        omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_inv_sq_le_pi_sq_div_six j)
    have hgt_bound : ∑ k ∈ S_gt, (1 : ℝ) / (((j : ℝ) - (k : ℝ)) ^ 2) ≤ Real.pi ^ 2 / 6 := by
      have hinj : ∑ k ∈ S_gt, (1 : ℝ) / (((j : ℝ) - (k : ℝ)) ^ 2) =
          ∑ m ∈ S_gt.image (fun k => k - j), (1 : ℝ) / ((m : ℝ) ^ 2) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hjk : j < k := (Finset.mem_filter.mp hk).2
          rw [Nat.cast_sub hjk.le]
          have : ((j : ℝ) - (k : ℝ)) ^ 2 = ((k : ℝ) - (j : ℝ)) ^ 2 := by ring
          rw [this]
        · intro a ha b hb hab
          have hja : j < a := (Finset.mem_filter.mp ha).2
          have hjb : j < b := (Finset.mem_filter.mp hb).2
          dsimp only at hab; omega
      rw [hinj]
      have hsub : S_gt.image (fun k => k - j) ⊆ Finset.Icc 1 n := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        have hmem := (Finset.mem_filter.mp hk).1
        have hjk : j < k := (Finset.mem_filter.mp hk).2
        have hkn : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_erase.mp hmem).2).2
        rw [Finset.mem_Icc]
        omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_inv_sq_le_pi_sq_div_six n)
    linarith
  have hsq : 0 ≤ (V / Δω) ^ 2 := sq_nonneg _
  nlinarith

end OffResonantLeakage

/-! ### 4. Theorem 7: Infinite-temperature DQC1 readout identity & error bound -/

section DQC1Readout

variable {ι_bath : Type*} [Fintype ι_bath] [DecidableEq ι_bath]

/-- Controlled unitary on `(q₀, bath)` where `q₀ : Fin 2` is the clean qubit. -/
def ctrlU (U : Matrix ι_bath ι_bath ℂ) : Matrix (Fin 2 × ι_bath) (Fin 2 × ι_bath) ℂ :=
  (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ) +
  (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U

/-- Pauli X on `Fin 2`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private lemma kronecker_conjTranspose {l m p q : Type*} (A : Matrix l m ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, k⟩ ⟨j, r⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

/-- **Theorem 7 (Core DQC1 trace readout):**
    For any matrix `U` on the bath,
    `Tr((ctrlU U)ᴴ * (X ⊗ 1) * (ctrlU U) * (X ⊗ 1)) = 2 * Re(Tr U)`. -/
theorem dqc1_ctrlU_trace_readout (U : Matrix ι_bath ι_bath ℂ) :
    ((ctrlU U)ᴴ * (pauliX ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) * (ctrlU U) *
      (pauliX ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ))).trace =
      ((2 : ℝ) * U.trace.re : ℂ) := by
  have hP0 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP1 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hctrlH : (ctrlU U)ᴴ =
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ) +
      (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Uᴴ := by
    simp [ctrlU, Matrix.conjTranspose_add, kronecker_conjTranspose, hP0, hP1]
  have hX_P0_X : pauliX * (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * pauliX = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]
  have hX_P1_X : pauliX * (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * pauliX = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]
  have hP0_P1 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 0, 1] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hP1_P0 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hP0_sq : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hP1_sq : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 0, 1] = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hconj :
      (pauliX ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) * (ctrlU U) *
      (pauliX ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) =
      (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ) +
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U := by
    simp only [ctrlU, mul_add, add_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      hX_P0_X, hX_P1_X]
  have hassoc :
      (ctrlU U)ᴴ * (pauliX ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) * (ctrlU U) *
        (pauliX ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) =
      (ctrlU U)ᴴ * ((pauliX ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) * (ctrlU U) *
        (pauliX ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ))) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hconj, hctrlH]
  simp only [mul_add, add_mul, ← Matrix.mul_kronecker_mul, hP0_P1, hP1_P0, hP0_sq, hP1_sq,
    Matrix.zero_kronecker, zero_add, add_zero, one_mul, mul_one, Matrix.trace_add,
    Matrix.trace_kronecker]
  have htr0 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).trace = 1 := by simp [Matrix.trace]
  have htr1 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).trace = 1 := by simp [Matrix.trace]
  rw [htr0, htr1, one_mul, one_mul, Matrix.trace_conjTranspose, star_def, add_comm, Complex.add_conj]
  push_cast
  ring

/-- **Theorem 7 (Full normalized DQC1 correlator readout):**
    Dividing by total Hilbert-space dimension `d_imp * d_bath` yields
    `(d_imp * d_bath)⁻¹ * (2 * Re(Tr U)) = (2 / d_imp) * Re(Tr U / d_bath)`. -/
theorem dqc1_normalized_readout (U : Matrix ι_bath ι_bath ℂ) (d_imp d_bath : ℝ)
    (hd_imp : 0 < d_imp) (hd_bath : 0 < d_bath) :
    ((d_imp * d_bath : ℝ) : ℂ)⁻¹ *
      ((ctrlU U)ᴴ * (pauliX ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) * (ctrlU U) *
        (pauliX ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ))).trace =
      ((2 / d_imp) * (U.trace.re / d_bath) : ℝ) := by
  rw [dqc1_ctrlU_trace_readout]
  push_cast
  have h1 : (d_imp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_imp.ne'
  have h2 : (d_bath : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_bath.ne'
  field_simp

/-- **Theorem 7 (Correlator approximation stability):**
    If two evolutions `U_act` and `U_ideal` agree on the initialized subspace `P` to operator-norm
    error `‖(U_act - U_ideal) * P‖ ≤ ε` (with `Pᴴ = P`, `P * B = B`, `B * P = B`, `‖A‖ ≤ 1`,
    and trace-norm bound `‖Tr(X B)‖ ≤ ‖X‖ * w`), then
    `|Tr(U_actᴴ A U_act B) - Tr(U_idealᴴ A U_ideal B)| ≤ 2 ε w`. -/
theorem dqc1_readout_approx {n : Type*} [Fintype n] [DecidableEq n]
    (U_act U_ideal A B P : Matrix n n ℂ)
    (hPH : Pᴴ = P) (hPB : P * B = B) (hBP : B * P = B)
    {w : ℝ} (hw : 0 ≤ w)
    (h_err : ∀ X : Matrix n n ℂ, ‖(X * B).trace‖ ≤ ‖X‖ * w)
    (hU_act : ‖U_act‖ ≤ 1) (hU_ideal : ‖U_ideal‖ ≤ 1) (hA : ‖A‖ ≤ 1)
    {ε : ℝ} (hε : ‖(U_act - U_ideal) * P‖ ≤ ε) :
    ‖(U_actᴴ * A * U_act * B).trace - (U_idealᴴ * A * U_ideal * B).trace‖ ≤ 2 * ε * w := by
  have h1 : (U_actᴴ * A * ((U_act - U_ideal) * P) * B).trace =
      (U_actᴴ * A * U_act * B).trace - (U_actᴴ * A * U_ideal * B).trace := by
    have hm : U_actᴴ * A * ((U_act - U_ideal) * P) * B =
        U_actᴴ * A * U_act * B - U_actᴴ * A * U_ideal * B := by
      calc U_actᴴ * A * ((U_act - U_ideal) * P) * B
          = U_actᴴ * A * ((U_act - U_ideal) * (P * B)) := by simp only [Matrix.mul_assoc]
        _ = U_actᴴ * A * ((U_act - U_ideal) * B) := by rw [hPB]
        _ = U_actᴴ * A * U_act * B - U_actᴴ * A * U_ideal * B := by noncomm_ring
    rw [hm, Matrix.trace_sub]
  have h2 : (A * U_ideal * B * ((U_act - U_ideal) * P)ᴴ).trace =
      (U_actᴴ * A * U_ideal * B).trace - (U_idealᴴ * A * U_ideal * B).trace := by
    rw [Matrix.conjTranspose_mul, hPH, Matrix.conjTranspose_sub]
    have hm : A * U_ideal * B * (P * (U_actᴴ - U_idealᴴ)) =
        A * U_ideal * B * U_actᴴ - A * U_ideal * B * U_idealᴴ := by
      calc A * U_ideal * B * (P * (U_actᴴ - U_idealᴴ))
          = A * U_ideal * (B * P) * (U_actᴴ - U_idealᴴ) := by simp only [Matrix.mul_assoc]
        _ = A * U_ideal * B * (U_actᴴ - U_idealᴴ) := by rw [hBP]
        _ = A * U_ideal * B * U_actᴴ - A * U_ideal * B * U_idealᴴ := by noncomm_ring
    rw [hm, Matrix.trace_sub]
    have ha : (A * U_ideal * B * U_actᴴ).trace = (U_actᴴ * A * U_ideal * B).trace := by
      rw [Matrix.trace_mul_comm (A * U_ideal * B) U_actᴴ]; simp only [Matrix.mul_assoc]
    have hb : (A * U_ideal * B * U_idealᴴ).trace = (U_idealᴴ * A * U_ideal * B).trace := by
      rw [Matrix.trace_mul_comm (A * U_ideal * B) U_idealᴴ]; simp only [Matrix.mul_assoc]
    rw [ha, hb]
  have h2' : (((U_act - U_ideal) * P)ᴴ * (A * U_ideal) * B).trace =
      (U_actᴴ * A * U_ideal * B).trace - (U_idealᴴ * A * U_ideal * B).trace := by
    rw [← h2, Matrix.mul_assoc (((U_act - U_ideal) * P)ᴴ) (A * U_ideal) B,
        Matrix.trace_mul_comm (((U_act - U_ideal) * P)ᴴ) (A * U_ideal * B)]
  have hdecomp :
      (U_actᴴ * A * U_act * B).trace - (U_idealᴴ * A * U_ideal * B).trace =
        ((U_actᴴ * A * ((U_act - U_ideal) * P)) * B).trace +
        ((((U_act - U_ideal) * P)ᴴ * (A * U_ideal)) * B).trace := by
    rw [h1, h2']; ring
  have hnorm_adj : ∀ M : Matrix n n ℂ, ‖Mᴴ‖ = ‖M‖ := fun M =>
    Matrix.l2_opNorm_conjTranspose M
  have hb1 : ‖U_actᴴ * A * ((U_act - U_ideal) * P)‖ ≤ ε := by
    calc ‖U_actᴴ * A * ((U_act - U_ideal) * P)‖
        ≤ ‖U_actᴴ * A‖ * ‖(U_act - U_ideal) * P‖ := norm_mul_le _ _
      _ ≤ (‖U_actᴴ‖ * ‖A‖) * ε := by
          gcongr
          exact norm_mul_le _ _
      _ = (‖U_act‖ * ‖A‖) * ε := by rw [hnorm_adj]
      _ ≤ (1 * 1) * ε := by
          have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
          gcongr
      _ = ε := by ring
  have hb2 : ‖((U_act - U_ideal) * P)ᴴ * (A * U_ideal)‖ ≤ ε := by
    calc ‖((U_act - U_ideal) * P)ᴴ * (A * U_ideal)‖
        ≤ ‖((U_act - U_ideal) * P)ᴴ‖ * ‖A * U_ideal‖ := norm_mul_le _ _
      _ = ‖(U_act - U_ideal) * P‖ * ‖A * U_ideal‖ := by rw [hnorm_adj]
      _ ≤ ε * (‖A‖ * ‖U_ideal‖) := by
          have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
          exact mul_le_mul hε (norm_mul_le _ _) (norm_nonneg _) hε0
      _ ≤ ε * (1 * 1) := by
          have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
          gcongr
      _ = ε := by ring
  rw [hdecomp]
  calc ‖((U_actᴴ * A * ((U_act - U_ideal) * P)) * B).trace +
        ((((U_act - U_ideal) * P)ᴴ * (A * U_ideal)) * B).trace‖
      ≤ ‖((U_actᴴ * A * ((U_act - U_ideal) * P)) * B).trace‖ +
        ‖((((U_act - U_ideal) * P)ᴴ * (A * U_ideal)) * B).trace‖ := norm_add_le _ _
    _ ≤ ‖U_actᴴ * A * ((U_act - U_ideal) * P)‖ * w +
        ‖((U_act - U_ideal) * P)ᴴ * (A * U_ideal)‖ * w := add_le_add (h_err _) (h_err _)
    _ ≤ ε * w + ε * w := by gcongr
    _ = 2 * ε * w := by ring

end DQC1Readout

end ImpurityComplexity
