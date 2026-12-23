import ImpurityComplexity.ModesDenseValues
import ImpurityComplexity.ModesZeroBetaBounds

/-!
# Cost in the number of modes for sparse impurity Hamiltonians

The last sentence of Proposition `prop:modes`: the factor `4^{N_orb} = 2^m` of `prop_modes` is the
cost of applying a dense `H_imp(s)`. `prop_modes_sparse`: if `h₀`, the drives `H_imp(s)` and the
external operators have at most `S` nonzero entries in every row and column in the occupation basis,
at positions that are the same for all instances and times (`SparseDrive`), one program needs at
most `S 4^((P + 1) m (M + 1)) X^K` steps. A sum of `k` terms with at most `r` entries in a row has
`S = k r` (`suppIn_sum`), and for `S = poly(m)` the factor is absorbed by `X^K` (`prop_modes_drop`).
The external operators must be sparse as well: applying a dense one costs `2^m` for each entry of
the vector. `prop_modes_sparse_discrete` is the same for discrete baths. All hold for `β ≥ 0`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Exchange Sectorial MeasureTheory Arith Set
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

variable {m P M : ℕ} {Ω : Type u}

/-! ## Sparse drives -/

/-- **Sparse Hamiltonians and operators.** The Hamiltonian `h₀` has at most `S` nonzero entries in
    every row, at positions that are the same for all instances; the Hamiltonians `h(s)` of a leg
    have at most `S` in every row, at positions that are the same for all instances and all times of
    the leg; the external operator of a leg has at most `S` in every row and every column, at the
    same positions for all instances. For the Hermitian Hamiltonians the bound on the columns
    follows. Rows and columns are the `2^m` occupation states of the impurity. -/
structure SparseDrive (S : ℕ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)) : Prop where
  prep : ∃ Z : Finset (Pos m), (∀ a, (Z.filter fun p => p.1 = a).card ≤ S) ∧
    ∀ ω, SuppIn Z (h₀ ω)
  ham : ∀ g ∈ l, ∃ Z : Finset (Pos m), (∀ a, (Z.filter fun p => p.1 = a).card ≤ S) ∧
    ∀ ω, ∀ s ∈ Icc 0 (g ω).t, SuppIn Z ((g ω).h s)
  op : ∀ g ∈ l, ∃ Z : Finset (Pos m), Pat S Z ∧ ∀ ω, SuppIn Z (g ω).A

/-- Every family of drives is sparse with `S = 2^m`. -/
lemma SparseDrive.dense (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)) : SparseDrive (2 ^ m) h₀ l where
  prep := ⟨Finset.univ, (Pat.dense _).row, fun _ p hp => absurd (Finset.mem_univ p) hp⟩
  ham _ _ := ⟨Finset.univ, (Pat.dense _).row, fun _ _ _ p hp => absurd (Finset.mem_univ p) hp⟩
  op _ _ := ⟨Finset.univ, Pat.dense _, fun _ p hp => absurd (Finset.mem_univ p) hp⟩

/-- **A sum of `k` sparse terms is sparse.** If the term `i` has at most `r` entries in every row,
    in the positions `Zs i`, the sum has at most `k r`, in positions that do not depend on the
    terms. -/
lemma suppIn_sum {k r : ℕ} (Zs : Fin k → Finset (Pos m))
    (hZ : ∀ i a, ((Zs i).filter fun p => p.1 = a).card ≤ r) : ∃ Z : Finset (Pos m),
      (∀ a, (Z.filter fun p => p.1 = a).card ≤ k * r) ∧
        ∀ h : Fin k → IOp m, (∀ i, SuppIn (Zs i) (h i)) → SuppIn Z (∑ i, h i) := by
  classical
  refine ⟨Finset.univ.biUnion Zs, fun a => ?_, fun h hh p hp => ?_⟩
  · rw [Finset.filter_biUnion]
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => hZ i a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun i _ => hh i p fun h2 => hp ?_
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h2⟩

/-- The constant steps of a sparse drive are sparse. -/
lemma SparseDrive.pats {S : ℕ} {T B ℓ : ℝ} {h₀ : Ω → IOp m} {l : List (Ω → FLeg m P)}
    (HS : SparseDrive S h₀ l) (H : DriveAdmissible T B ℓ h₀ l) (hS : 1 ≤ S) {N : ℕ} (hN : N ≠ 0) :
    (∃ Z, Pat (min S (2 ^ m)) Z ∧ ∀ ω, SuppIn Z (h₀ ω)) ∧
      ∀ s ∈ l.flatMap (famRefine N), (∃ Z, Pat (min S (2 ^ m)) Z ∧ ∀ ω, SuppIn Z (s ω).h) ∧
        ∃ Z, Pat (min S (2 ^ m)) Z ∧ ∀ ω, SuppIn Z (s ω).A := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  constructor
  · obtain ⟨Z, h1, h2⟩ := HS.prep
    obtain ⟨h3, h4⟩ := Pat.symm h1
    exact ⟨_, h3.min, fun ω => h4 _ (H.prep ω).2.1 (h2 ω)⟩
  · intro s hs
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨Z, h1, h2⟩ := HS.ham g hg
    obtain ⟨h3, h4⟩ := Pat.symm h1
    have hH : ∀ ω s, ((g ω).h s).IsHermitian := fun ω => (H.leg ω g hg).1.1
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨ZA, a1, a2⟩ := HS.op g hg
      exact ⟨⟨_, h3.min, fun ω => h4 _ (hH ω 0) (h2 ω 0 ⟨le_rfl, (g ω).t_nonneg⟩)⟩, ZA, a1.min, a2⟩
    · obtain ⟨j, hj, rfl⟩ := mem_famSteps hs
      exact ⟨⟨_, h3.min, fun ω => h4 _ (hH ω _) (h2 ω _ (grid_mem_Icc (g ω).t_nonneg hj))⟩,
        _, Pat.diag.mono (le_min hS Nat.one_le_two_pow), fun _ => suppIn_one⟩

/-! ## The program -/

/-- **The program for sparse Hamiltonians**, `β ≥ 0`, for any correlators that the auxiliary
    correlators with enough constant steps for each leg reproduce up to `δ/4`. `Tgt ω c`: `c` is the
    correlator of the instance `ω`. -/
theorem modes_coreS : ∃ K : ℕ, ∀ (m P M S : ℕ) (T L δ Q B ℓ : ℝ), 0 ≤ T → 1 ≤ L → 0 < δ →
    δ < 1 / 2 → 1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → 0 ≤ ℓ → 1 ≤ S → ∀ (Ω : Type u) (β : Ω → ℝ)
      (z : Ω → Fin M → ℂ) (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (h₀ : Ω → IOp m)
      (l : List (Ω → FLeg m P))
      (Tgt : Ω → ℂ → Prop), NodeData₀ P T L Q β z W → DriveAdmissible T B ℓ h₀ l →
      SparseDrive S h₀ l →
      (∀ ω, ∀ N : ℕ, N ≠ 0 → 32 * (P + 1) * ℓ * (1 + m * (4 * Q + 2)) * L ^ 2 / δ ≤ N →
        ∃ c, Tgt ω c ∧ (Real.exp (-β ω * ‖h₀ ω‖) / 2 ≤
          ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ ∧
          ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
            ((l.map fun g => g ω).flatMap (FLeg.refine N))‖ ≤
              2 * ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖) ∧
          ‖auxCorrF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
            ((l.map fun g => g ω).flatMap (FLeg.refine N)) - c‖ ≤ δ / 4) →
        ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
          LevelBits (modeInputs β z W h₀ l N) {out} k b (δ / 2) ∧
          (∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          (k : ℝ) ≤ S * 4 ^ ((P + 1) * (m * (M + 1))) *
            ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (b : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (N : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          ∀ ω, ∃ c, Tgt ω c ∧ ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K, hK⟩ := MPar.poly_S
  refine ⟨K, fun m P M S T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ hS Ω β z W h₀ l Tgt A H
    HS hT0 => ?_⟩
  let θ : MPar := ⟨l.length, P, m, M, L, δ, Q, B, ℓ, hL, hδ, hδ2, hQ, hM, hB, hℓ⟩
  have hNs : θ.Ns ≠ 0 := by unfold MPar.Ns; omega
  obtain ⟨S', hS'def⟩ : ∃ S', S' = min S (2 ^ m) := ⟨_, rfl⟩
  have hS1 : 1 ≤ S' := hS'def ▸ le_min hS Nat.one_le_two_pow
  have hS2 : S' ≤ 2 ^ m := hS'def ▸ min_le_right _ _
  have hS3 : S' ≤ S := hS'def ▸ min_le_left _ _
  obtain ⟨hp0, hp1⟩ := HS.pats H hS hNs
  rw [← hS'def] at hp0 hp1
  obtain ⟨h1R, hR1, hR2⟩ := θ.one_le_R
  obtain ⟨d1, d2, d3⟩ := θ.D_ok
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hTL : ∀ ω, T ≤ L ∧ β ω ≤ L ∧ T + β ω ≤ L := fun ω => by
    have h1 := A.len ω
    have h2 := A.β_nonneg ω
    have h3 : 0 ≤ P * T := mul_nonneg hP hT
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hq0 : 0 ≤ Q * (1 + Q) := by nlinarith
  have hqR : Q * (1 + Q) ≤ θ.R := by
    have e1 : 0 ≤ θ.B := hB
    have e2 : 1 ≤ θ.L := hL
    have e3 : θ.Q * (1 + θ.Q) = Q * (1 + Q) := rfl
    linarith
  have hKn : NKnown (fun ω => nodeFam (z ω) (W ω)) (modeInputs β z W h₀ l θ.Ns) β Q θ.R θ.μ :=
    A.known hQ hqR θ.Ns
  have hR := H.refine hNs
  have hin := modeInputs_le_of_nonneg (N := θ.Ns) A hT hB hL hQ H
  have hz := θ.z₀_pos
  have hlen : (l.flatMap (famRefine θ.Ns)).length = θ.J := by
    rw [length_famRefine_flatMap]; rfl
  obtain ⟨za, zb, hc, hval⟩ := sparse_valuesS (P := P) (E := θ.E) (D := θ.D) (T := L) (δ := θ.δ')
    hS2 hKn (fun ω => A.β_nonneg ω) (.inl rfl) (h₀ := h₀)
    (fun x hx => .inr (.inr (.inr (.inr (.inl hx))))) (l := l.flatMap (famRefine θ.Ns))
    (fun s hs => ⟨stepIn_sub β z W h₀ l hNs hs, hR.kind s hs⟩) hp0 hp1 (card_auxG m P M m)
    (card_mode m P M) rfl d1 d2 d3 θ.N_eq.le hB θ.δ'_pos θ.δ'_lt (fun ω => (H.prep ω).2.2)
    (fun ω s hs => (hR.step ω s hs).2) (fun ω => by
      have := hR.time ω; linarith [(hTL ω).2.2]) (by rw [hlen]; exact hR1)
  rw [hlen] at hc
  obtain ⟨-, c₀', hc₀', hsgn'⟩ := sgn_const (l.flatMap (famRefine θ.Ns)) hR.kind
  obtain ⟨c₀, hc₀, hs1, hsgn⟩ : ∃ c₀ ∈ gauss, ‖c₀‖ ≤ 1 ∧
      ∀ ω, sgnF ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) = c₀ := by
    by_cases h : ‖c₀'‖ ≤ 1
    · exact ⟨c₀', hc₀', h, hsgn'⟩
    · refine ⟨1, gauss.one_mem, by simp, fun ω => absurd ?_ h⟩
      rw [← hsgn' ω]; exact (norm_sgnF _).le
  have key : ∀ ω, θ.μ ≤ ‖zb ω‖ ∧ ‖za ω / zb ω‖ ≤ 3 ∧
      ∃ c, Tgt ω c ∧ ‖c₀ * (za ω / zb ω) - c‖ ≤ δ / 2 := fun ω => by
    obtain ⟨c, hcω, ⟨a1, a2⟩, a3⟩ := hT0 ω θ.Ns hNs (by
      refine (Nat.le_ceil _).trans ?_
      show _ ≤ ((⌈_⌉₊ + 1 : ℕ) : ℝ)
      push_cast
      exact le_add_of_nonneg_right zero_le_one)
    rw [← famRefine_flatMap] at a2 a3
    have hz2 : θ.z₀ ≤ ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ := by
      refine le_trans ?_ a1
      unfold MPar.z₀
      gcongr ?_ / 2
      refine Real.exp_le_exp.mpr ?_
      have h5 : β ω * ‖h₀ ω‖ ≤ L * B :=
        mul_le_mul (hTL ω).2.1 (H.prep ω).2.2 (norm_nonneg _) (by linarith)
      show -(L * B) ≤ _
      linarith
    have hδ4 : δ / 4 < 1 / 2 := by linarith
    obtain ⟨e1, e2⟩ := norm_div_sub_div_le hz (show 0 < δ / 4 by positivity) hδ4 hz2 a2
      (hval ω).1 (hval ω).2
    have hb0 : 0 < ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ :=
      hz.trans_le hz2
    have hab : ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
        ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
        auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ ≤ 2 := by
      rw [norm_div, div_le_iff₀ hb0]; exact a2
    have hzb : θ.μ ≤ ‖zb ω‖ := by
      have h1 := norm_sub_norm_le (auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
        ([] : List (FStep m P))) (zb ω)
      rw [norm_sub_rev] at h1
      have h2 := (hval ω).2
      have h3 : θ.δ' ≤ θ.z₀ / 2 := by
        have : θ.δ' = θ.z₀ * (δ / 4) / 8 := rfl
        rw [this]; nlinarith
      unfold MPar.μ; linarith
    refine ⟨hzb, ?_, c, hcω, ?_⟩
    · have := norm_sub_norm_le (za ω / zb ω) (auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
        ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
          auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P)))
      linarith
    · have e : c₀ * (za ω / zb ω) - c = c₀ * (za ω / zb ω - auxValF (nodeFam (z ω) (W ω)) (β ω)
          (h₀ ω) ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
            auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))) +
          (auxCorrF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
            ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) - c) := by
        rw [auxCorrF, hsgn ω]; ring
      rw [e]
      have f1 : ‖c₀ * (za ω / zb ω - auxValF (nodeFam (z ω) (W ω)) (β ω)
          (h₀ ω) ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
            auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P)))‖ ≤ δ / 4 := by
        rw [norm_mul]
        exact (mul_le_mul hs1 e2 (norm_nonneg _) zero_le_one).trans (one_mul _).le
      refine (norm_add_le_of_le f1 a3).trans ?_
      linarith
  have h3R : (3 : ℝ) ≤ θ.R := by
    have e1 : 0 ≤ θ.B := hB
    have e2 : 1 ≤ θ.L := hL
    have e3 : 0 ≤ θ.Q * (1 + θ.Q) := hq0
    linarith
  have hprog : DComputes θ.R θ.μ (modeInputs β z W h₀ l θ.Ns) {fun ω => c₀ * (za ω / zb ω)}
      (θ.kS S') θ.d :=
    hc.bind (k' := 3) (d' := 2) fun S₁ _ g1 =>
      (((dcost_gauss hc₀ (hs1.trans h1R)).le le_rfl (Nat.zero_le _)).mul
        (dcost_div (g1 (.inl rfl)) (g1 (.inr rfl)) (fun ω => (key ω).1)
          fun ω => (key ω).2.1.trans h3R) fun ω => by
            rw [norm_mul]
            exact (mul_le_mul hs1 (key ω).2.1 (norm_nonneg _) zero_le_one).trans
              (by linarith)).le (by omega) le_rfl
  have hinR : ∀ x ∈ modeInputs β z W h₀ l θ.Ns, ∀ ω, ‖x ω‖ ≤ θ.R := fun x hx ω =>
    (hin x hx ω).trans hR2
  have hd0 : θ.d ≠ 0 := by unfold MPar.d; omega
  have hBit := hprog.levelBits hinR h1R θ.μ_pos θ.μ_le (show 0 < δ / 2 by positivity)
    (by linarith) hd0
  obtain ⟨-, hpow⟩ := bits_spec θ.d h1R θ.μ_pos θ.μ_le (show 0 < δ / 2 by positivity)
    (by linarith)
  obtain ⟨k1, k2, k3⟩ := hK θ
  refine ⟨θ.Ns, fun ω => c₀ * (za ω / zb ω), θ.kS S', θ.b, hBit,
    fun x hx ω => (hinR x hx ω).trans (hpow hd0), ?_, k2, k3, fun ω => (key ω).2.2⟩
  have eN : (θ.N : ℝ) = 4 ^ ((P + 1) * (m * (M + 1))) := by
    have : θ.N = 4 ^ ((P + 1) * (m * (M + 1))) := by
      show 4 ^ ((P + 1) * (m + M * m)) = _
      congr 1; ring
    rw [this]; push_cast; rfl
  have k4 := k1 S' hS1
  rw [eN] at k4
  refine k4.trans ?_
  have hX0 : 0 ≤ θ.X := by linarith [θ.le_X.1]
  have hS4 : (S' : ℝ) ≤ S := by exact_mod_cast hS3
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS4 (by positivity))
    (pow_nonneg hX0 K)

/-- **Proposition `prop:modes` for sparse Hamiltonians**: the factor `2^m = 4^{N_orb}` drops out.
    There is a universal constant `K` such that the following holds for all numbers `m` of channels,
    `P + 1` of folds, `M` of nodes and `S ≥ 1`. Let a family `Ω` of instances consist of a density
    `Γ` and an `ε`-quadrature with `M` nodes for it, `ε = δ/(32 m² (2 (P + 1) T + β)²)`, `β ≥ 0`
    (`ModeData₀`), of `h₀`, and of driven legs with Lipschitz constant `ℓ`, Hamiltonians of norm at
    most `B` and total time at most `T` (`DriveAdmissible`). Let `h₀`, `H_imp(s)` and the external
    operators have at most `S` nonzero entries in every row and column in the occupation basis, at
    positions fixed for the family (`SparseDrive`). One program computes the driven correlators of
    the continuous baths of all instances up to `δ/2` from the `modeInputs`, in at most
    `S 4^((P + 1) m (M + 1)) X^K` steps, and every run with rounding to `2^{-b}`, `b ≤ X^K`, stays
    within `δ/2` of the exact run. `X` is as in `prop_modes`. -/
theorem prop_modes_sparse : ∃ K : ℕ, ∀ (m P M S : ℕ) (T L δ Q B ℓ : ℝ), 0 ≤ T → 1 ≤ L → 0 < δ →
    δ < 1 / 2 → 1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → 0 ≤ ℓ → 1 ≤ S → ∀ (Ω : Type u) (β : Ω → ℝ)
      (Γ : Ω → ℂ → Matrix (Fin m) (Fin m) ℂ) (z : Ω → Fin M → ℂ)
      (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)),
      ModeData₀ P T L δ Q β Γ z W → DriveAdmissible T B ℓ h₀ l →
        SparseDrive S h₀ l → ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
          LevelBits (modeInputs β z W h₀ l N) {out} k b (δ / 2) ∧
          (∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          (k : ℝ) ≤ S * 4 ^ ((P + 1) * (m * (M + 1))) *
            ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (b : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (N : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          ∀ ω, ∃ c, IsDrivenCorrF (Γ ω) (β ω) T (h₀ ω) (l.map fun g => g ω) c ∧
            ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K, hK⟩ := modes_coreS.{u}
  refine ⟨K, fun m P M S T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ hS Ω β Γ z W h₀ l A H HS => ?_⟩
  refine hK m P M S T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ hS Ω β z W h₀ l
    (fun ω c => IsDrivenCorrF (Γ ω) (β ω) T (h₀ ω) (l.map fun g => g ω) c) A.toNodeData₀ H HS ?_
  intro ω N hN hNK
  have hβ := A.β_nonneg ω
  obtain ⟨c, hcω⟩ := exists_corrD_of_nonneg (A.int ω) (A.pos ω) hβ hT (H.prep ω).1 (H.prep ω).2.1 hℓ
    (H.good ω) (H.time' ω)
  obtain ⟨hε0, hεW⟩ := eps_len_of_nonneg (m := m) (P := P) (A.len_pos ω) hδ
  obtain ⟨a1, a3⟩ := node_driven_of_nonneg (A.int ω) (A.pos ω) hβ hT (A.quad ω) hε0 (by linarith)
    (H.prep ω).1 (H.prep ω).2.1 hℓ (H.good ω) (H.time' ω) hcω hN
  refine ⟨c, hcω, a1, a3.trans ?_⟩
  have hb : bΓ (Γ ω) ≤ m * (4 * Q + 2) := by
    unfold bΓ
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h2 : 4 * (∫ x : ℝ, ‖Γ ω x‖) + 2 ≤ 4 * Q + 2 := by linarith [A.mass ω]
    refine (Real.sqrt_le_sqrt h2).trans ?_
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have := steps_small_of_nonneg (P := P) (m := m) hT (A.len ω) hβ hδ hℓ (bΓ_nonneg (Γ ω)) hb hN hNK
  linarith

/-- **The factor `4^{N_orb}` drops out** (last sentence of Proposition `prop:modes`): if the number
    `S` of nonzero entries in a row is at most polynomial in the number of channels,
    `S ≤ (m + 1)^j`, the number of steps is at most `4^((P + 1) m (M + 1)) X^K`, with `K` depending
    only on `j`. A sum of polynomially many terms, each a product of creation and annihilation
    operators, is of this kind (`suppIn_sum`). -/
theorem prop_modes_drop (j : ℕ) : ∃ K : ℕ, ∀ (m P M S : ℕ) (T L δ Q B ℓ : ℝ), 0 ≤ T → 1 ≤ L →
    0 < δ → δ < 1 / 2 → 1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → 0 ≤ ℓ → 1 ≤ S →
    S ≤ (m + 1) ^ j → ∀ (Ω : Type u) (β : Ω → ℝ)
      (Γ : Ω → ℂ → Matrix (Fin m) (Fin m) ℂ) (z : Ω → Fin M → ℂ)
      (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)),
      ModeData₀ P T L δ Q β Γ z W → DriveAdmissible T B ℓ h₀ l →
        SparseDrive S h₀ l → ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
          LevelBits (modeInputs β z W h₀ l N) {out} k b (δ / 2) ∧
          (∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          (k : ℝ) ≤ 4 ^ ((P + 1) * (m * (M + 1))) *
            ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (b : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (N : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          ∀ ω, ∃ c, IsDrivenCorrF (Γ ω) (β ω) T (h₀ ω) (l.map fun g => g ω) c ∧
            ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K, hK⟩ := prop_modes_sparse.{u}
  refine ⟨K + j, fun m P M S T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ hS hSj Ω β Γ z W h₀ l A H HS =>
    ?_⟩
  obtain ⟨N, out, k, b, r1, r2, r3, r4, r5, r6⟩ :=
    hK m P M S T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ hS Ω β Γ z W h₀ l A H HS
  let θ : MPar := ⟨l.length, P, m, M, L, δ, Q, B, ℓ, hL, hδ, hδ2, hQ, hM, hB, hℓ⟩
  have hX : 1 ≤ θ.X := by linarith [θ.le_X.1]
  have hm : (m : ℝ) + 1 ≤ θ.X := θ.le_X.2.2.2.1
  have e : θ.X ^ K ≤ θ.X ^ (K + j) := pow_le_pow_right₀ hX (Nat.le_add_right _ _)
  refine ⟨N, out, k, b, r1, r2, r3.trans ?_, r4.trans e, r5.trans e, r6⟩
  have h1 : (S : ℝ) ≤ θ.X ^ j := by
    have : (S : ℝ) ≤ ((m : ℝ) + 1) ^ j := by exact_mod_cast hSj
    exact this.trans (pow_le_pow_left₀ (by positivity) hm j)
  show (S : ℝ) * 4 ^ ((P + 1) * (m * (M + 1))) * θ.X ^ K ≤
    4 ^ ((P + 1) * (m * (M + 1))) * θ.X ^ (K + j)
  calc _ ≤ θ.X ^ j * 4 ^ ((P + 1) * (m * (M + 1))) * θ.X ^ K := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- **Proposition `prop:modes` for sparse Hamiltonians and discrete baths** with any numbers of
    levels, `β ≥ 0`. As `prop_modes_discrete`, with `S` in place of `2^m`. -/
theorem prop_modes_sparse_discrete : ∃ K : ℕ, ∀ (m P M S : ℕ) (T L δ Q B ℓ : ℝ), 0 ≤ T → 1 ≤ L →
    0 < δ → δ < 1 / 2 → 1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → 0 ≤ ℓ → 1 ≤ S →
    ∀ (Ω : Type u) (β : Ω → ℝ) (Lb : Ω → ℕ)
      (D : ∀ ω, DiscreteModel m (Lb ω)) (z : Ω → Fin M → ℂ)
      (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)),
      DiscreteData₀ P T L δ Q β D z W → DriveAdmissible T B ℓ h₀ l →
        SparseDrive S h₀ l → ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
          LevelBits (modeInputs β z W h₀ l N) {out} k b (δ / 2) ∧
          (∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          (k : ℝ) ≤ S * 4 ^ ((P + 1) * (m * (M + 1))) *
            ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (b : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (N : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          ∀ ω, ∃ U, Props (D ω) (l.map fun g => g ω) U ∧
            ‖out ω - corrD (D ω) (β ω) (h₀ ω) (l.map fun g => g ω) U‖ ≤ δ / 2 := by
  obtain ⟨K, hK⟩ := modes_coreS.{u}
  refine ⟨K, fun m P M S T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ hS Ω β Lb D z W h₀ l A H HS => ?_⟩
  have key := hK m P M S T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ hS Ω β z W h₀ l
    (fun ω c => ∃ U, Props (D ω) (l.map fun g => g ω) U ∧
      c = corrD (D ω) (β ω) (h₀ ω) (l.map fun g => g ω) U) A.toNodeData₀ H HS ?_
  · obtain ⟨N, out, k, b, r1, r2, r3, r4, r5, r6⟩ := key
    refine ⟨N, out, k, b, r1, r2, r3, r4, r5, fun ω => ?_⟩
    obtain ⟨c, ⟨U, hU, rfl⟩, h⟩ := r6 ω
    exact ⟨U, hU, h⟩
  intro ω N hN hNK
  have hβ := A.β_nonneg ω
  obtain ⟨U, hU⟩ := exists_props (D ω) hℓ (H.good ω)
  obtain ⟨hε0, hεW⟩ := eps_len_of_nonneg (m := m) (P := P) (A.len_pos ω) hδ
  obtain ⟨r1, r2⟩ := refine_okF hN _ (H.good ω)
  obtain ⟨a1, a2⟩ := folds_sharp_of_nonneg (D ω) (nodeFam (z ω) (W ω)) (H.prep ω).1
    (H.prep ω).2.1 hβ
    ((l.map fun g => g ω).flatMap (FLeg.refine N)) r1 (r2.trans_le (H.time' ω)) hε0 (A.quad ω)
      (by linarith)
  have a4 := corrD_sub_le (D ω) hβ hℓ le_rfl hN (H.prep ω).2.1 (H.good ω) (H.time' ω) hU
  rw [norm_sub_rev] at a4
  have hv0 : 0 ≤ (D ω).v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hv : (D ω).v ≤ m * (4 * Q + 2) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      have : (D ω).v = 0 := Finset.sum_eq_zero fun α => α.elim0
      rw [this]; simp
    · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
      have := A.v_le ω
      nlinarith
  have h5 := steps_small_of_nonneg (P := P) (m := m) hT (A.len ω) hβ hδ hℓ hv0 hv hN hNK
  refine ⟨_, ⟨U, hU, rfl⟩, a1, ?_⟩
  have t := norm_sub_le_norm_sub_add_norm_sub
    (auxCorrF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ((l.map fun g => g ω).flatMap (FLeg.refine N)))
    (corrF (D ω) (β ω) (h₀ ω) ((l.map fun g => g ω).flatMap (FLeg.refine N)))
    (corrD (D ω) (β ω) (h₀ ω) (l.map fun g => g ω) U)
  linarith

end ImpurityComplexity.Folds
