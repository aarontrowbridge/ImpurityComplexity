import ImpurityComplexity.Dqc1Sampling

/-!
# Combining one-clean-qubit estimates

`combine_estimate`: a finite combination `∑ₖ cₖ Tr (Pₖ(t) Qₖ)/d` of correlators of traceless
Hermitian `Pₖ, Qₖ` is estimated to error `δ` with probability at least `1 - η` from `K` clean-qubit
experiments with `n ≥ 2 W² log (2K/η)/δ²` repetitions each, where `K` is the number of terms and
`W = ∑ₖ |cₖ|`: each term gets error `δ/W` and failure probability `η/K`, and a union bound finishes.
`correlator_expand` writes `Tr (A(t) B)/d` for `A = a₀ + ∑ aᵣ Pᵣ`, `B = b₀ + ∑ bₛ Qₛ` as such a
combination, and `dqc1_combine` estimates it.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Real Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The empirical mean is measurable. -/
lemma measurable_sampleMean {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (sampleMean X n) := by
  unfold sampleMean
  fun_prop

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] {U : Matrix m m ℂ}

/-- **Combining the terms.** Let `X k i` be, for each term `k`, independent samples in `[0, 1]`
    whose mean is the probability of `Pₖ(t) = 1` in `(1 + Qₖ)/d`. With `W = ∑ₖ |cₖ|`, `K` terms and
    `n ≥ 2 W² log (2K/η)/δ²` samples per term (`K n` in total), the combination of the estimates
    is within `δ` of `∑ₖ cₖ Tr (Pₖ(t) Qₖ)/d` with probability at least `1 - η`. -/
theorem combine_estimate {κ : Type*} [Fintype κ] (hU : Uᴴ * U = 1) {P Q : κ → Matrix m m ℂ}
    (hP : ∀ k, (P k).IsHermitian) (hQ : ∀ k, (Q k).IsHermitian) (hP0 : ∀ k, (P k).trace = 0)
    (hQ0 : ∀ k, (Q k).trace = 0) (c : κ → ℂ) {X : κ → ℕ → Ω → ℝ} (hind : ∀ k, iIndepFun (X k) μ)
    (hm : ∀ k i, Measurable (X k i)) (hb : ∀ k i, ∀ᵐ ω ∂μ, X k i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ k i, μ[X k i] =
      (Uᴴ * ((2⁻¹ : ℂ) • (1 + P k)) * U * ((Fintype.card m : ℂ)⁻¹ • (1 + Q k))).trace.re)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {n : ℕ}
    (hn : 2 * (∑ k, ‖c k‖) ^ 2 * Real.log (2 * Fintype.card κ / η) / δ ^ 2 ≤ n) :
    1 - η ≤ μ.real {ω | ‖∑ k, c k * ((2 * sampleMean (X k) n ω - 1 : ℝ) : ℂ) -
      ∑ k, c k * ((Uᴴ * P k * U * Q k).trace / Fintype.card m)‖ < δ} := by
  set W := ∑ k, ‖c k‖
  set e : κ → Ω → ℂ := fun k ω ↦ ((2 * sampleMean (X k) n ω - 1 : ℝ) : ℂ) -
    (Uᴴ * P k * U * Q k).trace / Fintype.card m
  have hsum : ∀ ω, ∑ k, c k * ((2 * sampleMean (X k) n ω - 1 : ℝ) : ℂ) -
      ∑ k, c k * ((Uᴴ * P k * U * Q k).trace / Fintype.card m) = ∑ k, c k * e k ω := by
    intro ω; simp only [e, mul_sub, Finset.sum_sub_distrib]
  rcases (Finset.sum_nonneg fun k _ ↦ norm_nonneg (c k) : 0 ≤ W).eq_or_lt with hW | hW
  · have hc : ∀ k, c k = 0 := fun k ↦ norm_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg _).mp hW.symm k (Finset.mem_univ k))
    refine prob_ge_one_sub (t := ∅) (fun ω ↦ Or.inl ?_) (by simpa using hη.le)
    simp [hc, hδ]
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_lt_of_sum_lt (Finset.sum_const_zero.trans_lt hW)
  have hK : (0 : ℝ) < Fintype.card κ := by
    have : Nonempty κ := ⟨k₀⟩
    exact_mod_cast Fintype.card_pos
  set G : κ → Set Ω := fun k ↦ {ω | ‖e k ω‖ < δ / W}
  have hG : ∀ k, μ.real (G k)ᶜ ≤ η / Fintype.card κ := by
    intro k
    have hn' : 2 * Real.log (2 / (η / Fintype.card κ)) / (δ / W) ^ 2 ≤ n := by
      convert hn using 1; field_simp
    have h := reflection_estimate hU (hP k) (hQ k) (hP0 k) (hQ0 k) (hind k) (hm k) (hb k)
      (hp k) (div_pos hδ hW) (div_pos hη hK) hn'
    have hmeas : MeasurableSet (G k) := by
      have := measurable_sampleMean (hm k) n
      exact measurableSet_lt (by fun_prop) measurable_const
    rw [probReal_compl_eq_one_sub hmeas]
    linarith
  refine prob_ge_one_sub (t := ⋃ k, (G k)ᶜ) (fun ω ↦ ?_) ?_
  · by_cases h : ∀ k, ω ∈ G k
    · left
      simp only [Set.mem_ofPred_eq, hsum]
      calc ‖∑ k, c k * e k ω‖ ≤ ∑ k, ‖c k‖ * ‖e k ω‖ := by
            simpa only [norm_mul] using norm_sum_le Finset.univ fun k ↦ c k * e k ω
        _ < ∑ k, ‖c k‖ * (δ / W) :=
            Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (h k).le (norm_nonneg _))
              ⟨k₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (h k₀) hk₀⟩
        _ = δ := by rw [← Finset.sum_mul]; exact mul_div_cancel₀ δ hW.ne'
    · right
      simpa using h
  · calc μ.real (⋃ k, (G k)ᶜ) ≤ ∑ k, μ.real (G k)ᶜ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _k : κ, η / Fintype.card κ := Finset.sum_le_sum fun k _ ↦ hG k
      _ = η := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-- **Expansion into reflections.** For `A = a₀ + ∑ᵣ aᵣ Pᵣ` and `B = b₀ + ∑ₛ bₛ Qₛ` with traceless
    `Pᵣ, Qₛ`, `Tr (A(t) B)/d = a₀ b₀ + ∑ᵣₛ aᵣ bₛ Tr (Pᵣ(t) Qₛ)/d`. -/
theorem correlator_expand {R S : Type*} [Fintype R] [Fintype S] (hU : Uᴴ * U = 1) (a₀ b₀ : ℂ)
    (a : R → ℂ) (b : S → ℂ) {P : R → Matrix m m ℂ} {Q : S → Matrix m m ℂ}
    (hP0 : ∀ r, (P r).trace = 0) (hQ0 : ∀ s, (Q s).trace = 0) :
    (Uᴴ * (a₀ • 1 + ∑ r, a r • P r) * U * (b₀ • 1 + ∑ s, b s • Q s)).trace / Fintype.card m =
      a₀ * b₀ + ∑ k : R × S, a k.1 * b k.2 *
        ((Uᴴ * P k.1 * U * Q k.2).trace / Fintype.card m) := by
  have hd : (Fintype.card m : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : Uᴴ * (a₀ • 1 + ∑ r, a r • P r) * U = a₀ • 1 + ∑ r, a r • (Uᴴ * P r * U) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU, Matrix.mul_sum, Matrix.sum_mul]
  rw [h1]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.sum_mul, Matrix.mul_sum, trace_add, trace_smul, trace_sum, trace_one,
    hQ0, trace_heisenberg hU, hP0, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero,
    zero_add, Fintype.sum_prod_type]
  rw [add_div, Finset.sum_div]
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring

/-- **Estimating `Tr (A(t) B)/d` at `β = 0`.** Expand `A = a₀ + ∑ᵣ aᵣ Pᵣ`, `B = b₀ + ∑ₛ bₛ Qₛ` into
    traceless Hermitian `Pᵣ, Qₛ` and run the clean-qubit experiment of each pair `(r, s)`
    `n ≥ 2 W² log (2K/η)/δ²` times, where `K = |R| |S|` and `W = (∑ᵣ |aᵣ|)(∑ₛ |bₛ|)`: `K n`
    repetitions in total. Then `a₀ b₀ + ∑ᵣₛ aᵣ bₛ (2 X̄ᵣₛ - 1)` is within `δ` of the correlator with
    probability at least `1 - η`. -/
theorem dqc1_combine {R S : Type*} [Fintype R] [Fintype S] (hU : Uᴴ * U = 1) (a₀ b₀ : ℂ)
    (a : R → ℂ) (b : S → ℂ) {P : R → Matrix m m ℂ} {Q : S → Matrix m m ℂ}
    (hP : ∀ r, (P r).IsHermitian) (hQ : ∀ s, (Q s).IsHermitian) (hP0 : ∀ r, (P r).trace = 0)
    (hQ0 : ∀ s, (Q s).trace = 0) {X : R × S → ℕ → Ω → ℝ} (hind : ∀ k, iIndepFun (X k) μ)
    (hm : ∀ k i, Measurable (X k i)) (hb : ∀ k i, ∀ᵐ ω ∂μ, X k i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ k i, μ[X k i] =
      (Uᴴ * ((2⁻¹ : ℂ) • (1 + P k.1)) * U * ((Fintype.card m : ℂ)⁻¹ • (1 + Q k.2))).trace.re)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {n : ℕ}
    (hn : 2 * ((∑ r, ‖a r‖) * ∑ s, ‖b s‖) ^ 2 *
      Real.log (2 * (Fintype.card R * Fintype.card S) / η) / δ ^ 2 ≤ n) :
    1 - η ≤ μ.real {ω | ‖a₀ * b₀ + ∑ k : R × S, a k.1 * b k.2 *
        ((2 * sampleMean (X k) n ω - 1 : ℝ) : ℂ) - (Uᴴ * (a₀ • 1 + ∑ r, a r • P r) * U *
          (b₀ • 1 + ∑ s, b s • Q s)).trace / Fintype.card m‖ < δ} := by
  have hW : ∑ k : R × S, ‖a k.1 * b k.2‖ = (∑ r, ‖a r‖) * ∑ s, ‖b s‖ := by
    simp [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have h := combine_estimate (κ := R × S) (n := n) (P := fun k ↦ P k.1) (Q := fun k ↦ Q k.2) hU
    (fun k ↦ hP k.1) (fun k ↦ hQ k.2) (fun k ↦ hP0 k.1) (fun k ↦ hQ0 k.2) (fun k ↦ a k.1 * b k.2)
    hind hm hb hp hδ hη
    (by rwa [hW, Fintype.card_prod, Nat.cast_mul])
  simpa only [correlator_expand hU a₀ b₀ a b hP0 hQ0, add_sub_add_left_eq_sub] using h

end ImpurityComplexity
