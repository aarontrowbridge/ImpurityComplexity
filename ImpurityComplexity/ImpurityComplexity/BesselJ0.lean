import ImpurityComplexity.FloquetPeierls
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# `J₀` is the Bessel function

`besselJ0 A = Σ (-1)^k (A/2)^{2k}/(k!)²`. `periodAvg_eq_besselJ0`: the period average `J0 A Ω` of
`cos(A sin Ωu)` in `FloquetPeierls` is `besselJ0 A`, by the series of the cosine and
`∫₀^{2π} sin^{2k} = 2π (2k)!/(4^k (k!)²)`. `besselJ0_eq`: on the real axis `besselJ0` is Mathlib's
`Complex.besselJ 0`, so it is analytic (`analyticAt_besselJ0`). `exists_besselJ0_eq_zero`: it
vanishes in `(2, 3)`.
-/

namespace ImpurityComplexity.Floquet.Peierls

open Real MeasureTheory Finset Nat Filter Topology

/-- The Bessel function `J₀(A) = Σ_k (-1)^k (A/2)^{2k}/(k!)²`. -/
noncomputable def besselJ0 (A : ℝ) : ℝ := ∑' k : ℕ, (-1) ^ k * (A / 2) ^ (2 * k) / (k ! : ℝ) ^ 2

/-- Wallis: `∏_{i<n} (2i+1)/(2i+2) = (2n)!/(4^n (n!)²)`. -/
lemma prod_wallis (n : ℕ) : ∏ i ∈ range n, (2 * (i : ℝ) + 1) / (2 * i + 2) =
    ((2 * n) ! : ℝ) / (4 ^ n * (n ! : ℝ) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, factorial_succ,
      factorial_succ, factorial_succ n]
    have h1 : (n ! : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * n) ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma integral_sin_pow_two_pi (n : ℕ) : ∫ x in (0 : ℝ)..2 * π, sin x ^ (2 * n) =
    2 * π * ((2 * n) ! : ℝ) / (4 ^ n * (n ! : ℝ) ^ 2) := by
  have hc : ∀ a b : ℝ, IntervalIntegrable (fun x => sin x ^ (2 * n)) volume a b := fun a b =>
    (continuous_sin.pow _).intervalIntegrable _ _
  have h1 : ∫ x in π..2 * π, sin x ^ (2 * n) = ∫ x in (0 : ℝ)..π, sin x ^ (2 * n) := by
    have h2 := intervalIntegral.integral_comp_add_right (fun x => sin x ^ (2 * n)) π (a := 0)
      (b := π)
    have h3 : ∫ x in (0 : ℝ)..π, sin (x + π) ^ (2 * n) = ∫ x in (0 : ℝ)..π, sin x ^ (2 * n) :=
      intervalIntegral.integral_congr fun x _ => by
        rw [sin_add_pi, (even_two_mul n).neg_pow]
    rw [zero_add, show π + π = 2 * π by ring] at h2
    exact h2.symm.trans h3
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π)), h1,
    integral_sin_pow_even, prod_wallis]
  ring

/-- The period average as an average over `θ = Ωu ∈ [0, 2π]`. -/
lemma J0_eq_avg (A : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    J0 A Ω = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, cos (A * sin θ) := by
  have := intervalIntegral.integral_comp_mul_left (fun θ => cos (A * sin θ)) hΩ (a := 0)
    (b := 2 * π / Ω)
  rw [mul_zero, mul_div_cancel₀ _ hΩ, smul_eq_mul] at this
  rw [J0]
  simp only [ph]
  rw [this]
  field_simp

/-- The series of the cosine, integrated term by term. -/
lemma hasSum_integral_cos (A : ℝ) : HasSum (fun k : ℕ => 2 * π * ((-1) ^ k * (A / 2) ^ (2 * k) /
    (k ! : ℝ) ^ 2)) (∫ θ in (0 : ℝ)..2 * π, cos (A * sin θ)) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := 2 * π) (F := fun k θ => (-1) ^ k * (A * sin θ) ^ (2 * k) / ((2 * k) ! : ℝ))
    (f := fun θ => cos (A * sin θ)) (fun k _ => |A| ^ (2 * k) / ((2 * k) ! : ℝ))
    (fun k => (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun k => ae_of_all _ fun θ _ => by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_mul, mul_pow, abs_of_pos (by positivity : (0 : ℝ) < ((2 * k) ! : ℝ))]
      gcongr
      calc |A| ^ (2 * k) * |sin θ| ^ (2 * k) ≤ |A| ^ (2 * k) * 1 := by
            gcongr; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one θ)
        _ = _ := mul_one _)
    (ae_of_all _ fun θ _ => (Real.hasSum_cosh |A|).summable)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ => Real.hasSum_cos (A * sin θ))
  convert h using 1
  funext k
  have e : (fun θ => (-1) ^ k * (A * sin θ) ^ (2 * k) / ((2 * k) ! : ℝ)) =
      fun θ => (-1) ^ k * A ^ (2 * k) / ((2 * k) ! : ℝ) * sin θ ^ (2 * k) := by
    funext θ; rw [mul_pow]; ring
  rw [e, intervalIntegral.integral_const_mul, integral_sin_pow_two_pi]
  have h1 : (k ! : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * k) ! : ℝ) ≠ 0 := by positivity
  have e4 : (4 : ℝ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [e4, div_pow]
  field_simp

lemma hasSum_besselJ0 (A : ℝ) :
    HasSum (fun k : ℕ => (-1) ^ k * (A / 2) ^ (2 * k) / (k ! : ℝ) ^ 2) (besselJ0 A) := by
  have h := (hasSum_integral_cos A).div_const (2 * π)
  have e : (fun k : ℕ => 2 * π * ((-1) ^ k * (A / 2) ^ (2 * k) / (k ! : ℝ) ^ 2) / (2 * π)) =
      fun k : ℕ => (-1) ^ k * (A / 2) ^ (2 * k) / (k ! : ℝ) ^ 2 := by
    funext k; field_simp
  rw [e] at h
  rw [besselJ0, h.tsum_eq]
  exact h

/-- **`J₀` is the Bessel function.** The period average `(Ω/2π) ∫₀^{2π/Ω} cos(A sin Ωu) du` is
    `Σ (-1)^k (A/2)^{2k}/(k!)²`. -/
theorem periodAvg_eq_besselJ0 (A : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) : J0 A Ω = besselJ0 A := by
  have h := (hasSum_integral_cos A).div_const (2 * π)
  have e : (fun k : ℕ => 2 * π * ((-1) ^ k * (A / 2) ^ (2 * k) / (k ! : ℝ) ^ 2) / (2 * π)) =
      fun k : ℕ => (-1) ^ k * (A / 2) ^ (2 * k) / (k ! : ℝ) ^ 2 := by
    funext k; field_simp
  rw [e] at h
  rw [J0_eq_avg A hΩ, besselJ0, h.tsum_eq]
  ring

/-- `besselJ0` is Mathlib's Bessel function `J₀` on the real axis. -/
theorem besselJ0_eq (A : ℝ) : (besselJ0 A : ℂ) = Complex.besselJ 0 A := by
  rw [Complex.besselJ, Complex.cpow_zero, one_mul, zero_add, Complex.regularizedHGFun,
    Complex.regularizedHGFunSeries, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq, besselJ0, Complex.ofReal_tsum]
  congr 1
  funext k
  rw [Complex.regularizedHGFunCoeff]
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton, smul_eq_mul]
  rw [show (1 : ℂ) + k = k + 1 by ring, Complex.Gamma_nat_eq_factorial]
  have h1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast (factorial_pos k).ne'
  push_cast
  rw [neg_pow (((A : ℂ) / 2) ^ 2) k, ← pow_mul, mul_comm 2 k]
  field_simp

/-- **`J₀` is the Bessel function**, as Mathlib's `Complex.besselJ 0`. -/
theorem J0_eq_besselJ (A : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) : (J0 A Ω : ℂ) = Complex.besselJ 0 A := by
  rw [periodAvg_eq_besselJ0 A hΩ, besselJ0_eq]

theorem analyticAt_besselJ0 (x : ℝ) : AnalyticAt ℝ besselJ0 x := by
  have h : besselJ0 = fun x : ℝ => (Complex.besselJ 0 x).re := by
    funext x; rw [← besselJ0_eq, Complex.ofReal_re]
  rw [h]
  have h1 : AnalyticAt ℂ (Complex.besselJ 0) (x : ℂ) := by
    simpa using Complex.analyticAt_besselJ_int 0 (x : ℂ)
  exact Complex.reCLM.analyticAt _ |>.comp ((h1.restrictScalars (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.analyticAt x))

theorem continuous_besselJ0 : Continuous besselJ0 :=
  continuous_iff_continuousAt.mpr fun x => (analyticAt_besselJ0 x).continuousAt

lemma besselJ0_two_pos : 0 < besselJ0 2 := by
  have h := hasSum_besselJ0 2
  have e : (fun k : ℕ => (-1) ^ k * ((2 : ℝ) / 2) ^ (2 * k) / (k ! : ℝ) ^ 2) =
      fun k : ℕ => (-1) ^ k * (1 / (k ! : ℝ) ^ 2) := by
    funext k; rw [div_self two_ne_zero, one_pow]; ring
  rw [e] at h
  have ha : Antitone fun k : ℕ => 1 / (k ! : ℝ) ^ 2 := by
    refine antitone_nat_of_succ_le fun n => ?_
    have h1 : (n ! : ℝ) ≤ ((n + 1) ! : ℝ) := by exact_mod_cast factorial_le (by omega)
    have h2 : (0 : ℝ) < n ! := by positivity
    gcongr
  have := ha.alternating_series_le_tendsto h.tendsto_sum_nat 2
  simp [Finset.sum_range_succ, factorial] at this
  norm_num at this
  linarith

lemma besselJ0_three_neg : besselJ0 3 < 0 := by
  have h := hasSum_besselJ0 3
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [range_one, sum_singleton, pow_zero, mul_zero, factorial_zero, Nat.cast_one,
    one_pow, div_one, one_mul] at h'
  set u : ℕ → ℝ := fun k => (3 / 2) ^ (2 * (k + 1)) / ((k + 1) ! : ℝ) ^ 2 with hu
  have e : (fun k : ℕ => (-1) ^ (k + 1) * ((3 : ℝ) / 2) ^ (2 * (k + 1)) / ((k + 1) ! : ℝ) ^ 2) =
      fun k => -((-1) ^ k * u k) := by
    funext k; rw [hu, pow_succ]; ring
  rw [e] at h'
  have h2 := h'.neg
  simp only [neg_neg, neg_sub] at h2
  have ha : Antitone u := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [hu]
    simp only
    rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 2 by ring, pow_add, factorial_succ (n + 1)]
    have h3 : (0 : ℝ) < ((n + 1) ! : ℝ) := by positivity
    have h4 : (2 : ℝ) ≤ (n + 1 + 1 : ℕ) := by push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    push_cast at h4 ⊢
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : (3 / 2 : ℝ) ^ 2 * ((n + 1) ! : ℝ) ^ 2 ≤
        (((n : ℝ) + 1 + 1) * ((n + 1) ! : ℝ)) ^ 2 := by
      rw [mul_pow]
      gcongr
      nlinarith
    have h6 : (0 : ℝ) ≤ (3 / 2) ^ (2 * (n + 1)) := by positivity
    nlinarith
  have := ha.alternating_series_le_tendsto h2.tendsto_sum_nat 2
  rw [hu] at this
  simp [Finset.sum_range_succ, factorial] at this
  norm_num at this
  linarith

/-- `J₀` has a zero in `(2, 3)`. -/
theorem exists_besselJ0_eq_zero : ∃ x ∈ Set.Ioo (2 : ℝ) 3, besselJ0 x = 0 :=
  intermediate_value_Ioo' (by norm_num) continuous_besselJ0.continuousOn
    ⟨besselJ0_three_neg, besselJ0_two_pos⟩

end ImpurityComplexity.Floquet.Peierls
