import ImpurityComplexity.BetaZero
import Mathlib.Probability.Moments.SubGaussian

/-!
# Sampling the one-clean-qubit experiment

`hoeffding_mean`: the empirical mean of `n` independent samples in `[0, 1]` with mean `p` is `ε` or
more away from `p` with probability at most `2 exp (-2 n ε²)` (Hoeffding). `mean_estimate`:
`n ≥ log (2/η)/(2 ε²)` samples put it within `ε` of `p` with probability at least `1 - η`.
`dqc1_estimate`: repeating the clean-qubit measurement of `BetaZero` `n ≥ 2 log (2/η)/δ²` times,
twice the empirical mean minus one is within `δ` of the correlator at `β = 0` with probability at
least `1 - η`; `reflection_estimate` is the same for traceless Hermitian `P, Q`.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Real Matrix

section Sampling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {p : ℝ}

/-- The empirical mean of the first `n` samples. -/
noncomputable def sampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, X i ω) / n

/-- One tail of a sum of `n` independent `1/4`-sub-Gaussian variables. -/
lemma sum_tail_le {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y μ)
    (hY : ∀ i, HasSubgaussianMGF (Y i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | n * ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤ exp (-2 * n * ε ^ 2) := by
  refine (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (fun i _ ↦ hY i)
    (by positivity)).trans_eq ?_
  have : (0 : ℝ) < n := by exact_mod_cast hn
  congr 1
  simp
  field_simp

/-- **Hoeffding's inequality** for the empirical mean of independent samples in `[0, 1]`. -/
theorem hoeffding_mean (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ i, μ[X i] = p) (n : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |sampleMean X n ω - p|} ≤ 2 * exp (-2 * n * ε ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using measureReal_le_one.trans (by norm_num : (1 : ℝ) ≤ 2)
  have hsub : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - p) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro i
    simpa [hp i] using hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (hb i)
  have h1 := sum_tail_le (Y := fun i ω ↦ X i ω - p)
    (hind.comp (fun _ x ↦ x - p) (fun _ ↦ measurable_id.sub_const p)) hsub hn hε
  have h2 := sum_tail_le (Y := fun i ω ↦ -(X i ω - p))
    (hind.comp (fun _ x ↦ -(x - p)) (fun _ ↦ (measurable_id.sub_const p).neg))
    (fun i ↦ (hsub i).neg) hn hε
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hss : {ω | ε ≤ |sampleMean X n ω - p|} ⊆
      {ω | n * ε ≤ ∑ i ∈ Finset.range n, (X i ω - p)} ∪
        {ω | n * ε ≤ ∑ i ∈ Finset.range n, -(X i ω - p)} := by
    intro ω hω
    have he : sampleMean X n ω - p = (∑ i ∈ Finset.range n, (X i ω - p)) / n := by
      rw [sampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    simp only [Set.mem_union, Set.mem_ofPred_eq, he, abs_div, Nat.abs_cast, le_div_iff₀ hn',
      Finset.sum_neg_distrib] at hω ⊢
    rcases le_abs'.mp hω with h | h
    · right; linarith
    · left; linarith
  calc μ.real _ ≤ _ := measureReal_mono hss
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

/-- `n ≥ log (2/η)/(2 ε²)` makes `2 exp (-2 n ε²)` at most `η`. -/
lemma two_exp_le {n : ℕ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hn : Real.log (2 / η) / (2 * ε ^ 2) ≤ n) : 2 * exp (-2 * n * ε ^ 2) ≤ η := by
  rw [div_le_iff₀ (by positivity), Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hη] at hn
  have : exp (-2 * n * ε ^ 2) * exp (n * (2 * ε ^ 2)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  nlinarith [Real.exp_pos (-2 * n * ε ^ 2)]

/-- If every outcome lies in `s` or in `t` and `t` has probability at most `η`, then `s` has
    probability at least `1 - η`. -/
lemma prob_ge_one_sub {s t : Set Ω} (h : ∀ ω, ω ∈ s ∨ ω ∈ t) {η : ℝ} (ht : μ.real t ≤ η) :
    1 - η ≤ μ.real s := by
  have h1 := measureReal_union_le (μ := μ) s t
  rw [(Set.eq_univ_of_forall h : s ∪ t = Set.univ), probReal_univ] at h1
  linarith

/-- **Number of samples.** With `n ≥ log (2/η)/(2 ε²)` the empirical mean is within `ε` of `p` with
    probability at least `1 - η`. -/
theorem mean_estimate (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ i, μ[X i] = p) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) {n : ℕ} (hn : Real.log (2 / η) / (2 * ε ^ 2) ≤ n) :
    1 - η ≤ μ.real {ω | |sampleMean X n ω - p| < ε} :=
  prob_ge_one_sub (fun ω ↦ lt_or_ge |sampleMean X n ω - p| ε)
    ((hoeffding_mean hind hm hb hp n hε.le).trans (two_exp_le hε hη hn))

/-- **Estimating a real `C` from samples with mean `(1 + C)/2`.** With `n ≥ 2 log (2/η)/δ²`, twice
    the empirical mean minus one is within `δ` of `C` with probability at least `1 - η`. -/
theorem affine_estimate (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) {C : ℂ} (hC : C.im = 0)
    (hp : ∀ i, μ[X i] = ((1 + C) / 2).re) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {n : ℕ}
    (hn : 2 * Real.log (2 / η) / δ ^ 2 ≤ n) :
    1 - η ≤ μ.real {ω | ‖((2 * sampleMean X n ω - 1 : ℝ) : ℂ) - C‖ < δ} := by
  have hn' : Real.log (2 / η) / (2 * (δ / 2) ^ 2) ≤ n := by
    convert hn using 1; field_simp
  refine (mean_estimate hind hm hb hp (half_pos hδ) hη hn').trans (measureReal_mono ?_)
  intro ω hω
  have hC' : C = (C.re : ℂ) := Complex.ext rfl (by simp [hC])
  have hre : ((1 + C) / 2).re = (1 + C.re) / 2 := by simp
  simp only [Set.mem_ofPred_eq, hre] at hω ⊢
  rw [hC', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_lt] at hω ⊢
  constructor <;> linarith [hω.1, hω.2]

end Sampling

section Correlator

/-- The trace of a product of two Hermitian matrices is real. -/
lemma trace_mul_im_eq_zero {m : Type*} [Fintype m] {A B : Matrix m m ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {δ η : ℝ} {n : ℕ}

/-- **Sampling a reflection.** Let `P, Q` be traceless and Hermitian and let `X i` be independent
    samples in `[0, 1]` whose mean is the probability of `P(t) = 1` in `(1 + Q)/d`. With
    `n ≥ 2 log (2/η)/δ²` samples, twice the empirical mean minus one is within `δ` of
    `Tr (P(t) Q)/d` with probability at least `1 - η`. -/
theorem reflection_estimate {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {U P Q : Matrix m m ℂ} (hU : Uᴴ * U = 1) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hP0 : P.trace = 0) (hQ0 : Q.trace = 0) (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i, μ[X i] =
      (Uᴴ * ((2⁻¹ : ℂ) • (1 + P)) * U * ((Fintype.card m : ℂ)⁻¹ • (1 + Q))).trace.re)
    (hδ : 0 < δ) (hη : 0 < η) (hn : 2 * Real.log (2 / η) / δ ^ 2 ≤ n) :
    1 - η ≤ μ.real {ω | ‖((2 * sampleMean X n ω - 1 : ℝ) : ℂ) -
      (Uᴴ * P * U * Q).trace / Fintype.card m‖ < δ} := by
  refine affine_estimate hind hm hb ?_ (fun i ↦ (hp i).trans ?_) hδ hη hn
  · rw [Complex.div_natCast_im,
      trace_mul_im_eq_zero (isHermitian_conjTranspose_mul_mul U hP) hQ, zero_div]
  · rw [reflection_prob_eq hU hP0 hQ0]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ}

lemma zImp_isHermitian : (zImp ι).IsHermitian := by
  rw [IsHermitian, zImp, conjTranspose_kronecker, conjTranspose_one]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The autocorrelator of `Z` at `β = 0` is real. -/
lemma correlator_im_eq_zero : (rhoZero ι * (Uᴴ * zImp ι * U) * zImp ι).trace.im = 0 := by
  rw [trace_rhoZero, Complex.div_natCast_im,
    trace_mul_im_eq_zero (isHermitian_conjTranspose_mul_mul U zImp_isHermitian) zImp_isHermitian,
    zero_div]

/-- **Sampling the clean qubit.** Let `X i` be independent outcomes in `[0, 1]` (for example
    Bernoulli) whose mean is the probability of reading `0` on the clean qubit at time `t`. With
    `n ≥ 2 log (2/η)/δ²` repetitions, for instance `n = ⌈2 log (2/η)/δ²⌉`, twice the empirical mean
    minus one is within `δ` of the correlator `C_ZZ(t)` at `β = 0` with probability at least
    `1 - η`. -/
theorem dqc1_estimate [Nonempty ι] (hU : Uᴴ * U = 1) (hind : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i, μ[X i] = (Uᴴ * p0Imp ι * U * rhoDQC1 ι).trace.re) (hδ : 0 < δ) (hη : 0 < η)
    (hn : 2 * Real.log (2 / η) / δ ^ 2 ≤ n) :
    1 - η ≤ μ.real {ω | ‖((2 * sampleMean X n ω - 1 : ℝ) : ℂ) -
      (rhoZero ι * (Uᴴ * zImp ι * U) * zImp ι).trace‖ < δ} :=
  affine_estimate hind hm hb correlator_im_eq_zero
    (fun i ↦ (hp i).trans (by rw [dqc1_prob_eq_half_one_add_correlator hU])) hδ hη hn

end Correlator

end ImpurityComplexity
