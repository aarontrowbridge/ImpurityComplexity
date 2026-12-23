import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Fock cutoff of a displaced thermal mode

A boson mode that starts in the thermal state of mean occupation `ν` and is coupled linearly to a
bounded impurity is in the thermal state displaced by an amplitude `α`. This state is the Gaussian
mixture of the coherent states `|z⟩` with density `e^{-|z - α|²/ν} / (πν)`, so the probability of
`n` quanta is `dispThermal ν α n = ∫ z, e^{-|z - α|²/ν} / (πν) · e^{-|z|²} |z|^{2n} / n!`.
`hasSum_dispThermal` gives its generating function, `dispThermal_tail_le_eps` the cutoff: at least
`N` quanta have probability at most `ε` once `N ≥ 2|α|² + (2ν + 3) log(2/ε)`. `dispThermal_zero`
checks that `α = 0` gives the Bose–Einstein distribution.
-/

namespace ImpurityComplexity

open MeasureTheory Real

/-- The probability of `n` quanta in the coherent state `|z⟩`. -/
noncomputable def coherentProb (z : ℂ) (n : ℕ) : ℝ :=
  Real.exp (-‖z‖ ^ 2) * (‖z‖ ^ 2) ^ n / (n.factorial : ℝ)

/-- The weight of the coherent state `|z⟩` in the thermal state of mean occupation `ν`, displaced by
    `α`. -/
noncomputable def glauberP (ν : ℝ) (α z : ℂ) : ℝ := (π * ν)⁻¹ * Real.exp (-‖z - α‖ ^ 2 / ν)

/-- **The displaced thermal distribution**: the probability of `n` quanta in a mode that is in the
    thermal state of mean occupation `ν > 0` displaced by `α`. -/
noncomputable def dispThermal (ν : ℝ) (α : ℂ) (n : ℕ) : ℝ :=
  ∫ z : ℂ, glauberP ν α z * coherentProb z n

variable {ν : ℝ} {α : ℂ}

lemma coherentProb_nonneg (z : ℂ) (n : ℕ) : 0 ≤ coherentProb z n := by
  unfold coherentProb; positivity

lemma glauberP_nonneg (hν : 0 < ν) (z : ℂ) : 0 ≤ glauberP ν α z := by
  unfold glauberP; positivity

lemma dispThermal_nonneg (hν : 0 < ν) (n : ℕ) : 0 ≤ dispThermal ν α n :=
  integral_nonneg fun z => mul_nonneg (glauberP_nonneg hν z) (coherentProb_nonneg z n)

lemma continuous_glauberP : Continuous (glauberP ν α) := by unfold glauberP; fun_prop

lemma continuous_coherentProb (n : ℕ) : Continuous fun z => coherentProb z n := by
  unfold coherentProb; fun_prop

/-- The generating function of a coherent state. -/
lemma hasSum_coherentProb (z : ℂ) (x : ℝ) :
    HasSum (fun n => x ^ n * coherentProb z n) (Real.exp ((x - 1) * ‖z‖ ^ 2)) := by
  have h : HasSum (fun n : ℕ => (x * ‖z‖ ^ 2) ^ n / (n.factorial : ℝ))
      (Real.exp (x * ‖z‖ ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (x * ‖z‖ ^ 2)
  have h2 := h.mul_left (Real.exp (-‖z‖ ^ 2))
  rw [← Real.exp_add, show -‖z‖ ^ 2 + x * ‖z‖ ^ 2 = (x - 1) * ‖z‖ ^ 2 by ring] at h2
  refine h2.congr_fun fun n => ?_
  unfold coherentProb; rw [mul_pow]; ring

/-- Completing the square: `-|z - α|²/ν + y |z|²` for `ν y < 1`. -/
lemma glauberP_mul_exp (hν : 0 < ν) {y : ℝ} (hy : ν * y < 1) (z : ℂ) :
    glauberP ν α z * Real.exp (y * ‖z‖ ^ 2) =
      (π * ν)⁻¹ * Real.exp (y * ‖α‖ ^ 2 / (1 - ν * y)) *
        Real.exp (-((1 - ν * y) / ν) * ‖z - ((1 - ν * y)⁻¹ : ℝ) • α‖ ^ 2) := by
  have hb : 0 < 1 - ν * y := by linarith
  have e : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a b + ‖b‖ ^ 2 := fun a b =>
    norm_sub_sq_real a b
  rw [glauberP, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  rw [e, e, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

/-- A Gaussian integral over the complex plane. -/
lemma integral_gauss {b : ℝ} (hb : 0 < b) (c : ℂ) :
    ∫ z : ℂ, Real.exp (-b * ‖z - c‖ ^ 2) = π / b := by
  rw [integral_sub_right_eq_self (fun z : ℂ => Real.exp (-b * ‖z‖ ^ 2)) c,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb, Complex.finrank_real_complex]
  norm_num

lemma integrable_gauss {b : ℝ} (hb : 0 < b) (c : ℂ) :
    Integrable fun z : ℂ => Real.exp (-b * ‖z - c‖ ^ 2) :=
  Integrable.of_integral_ne_zero (by rw [integral_gauss hb]; positivity)

lemma integrable_glauberP_mul_exp (hν : 0 < ν) {y : ℝ} (hy : ν * y < 1) :
    Integrable fun z : ℂ => glauberP ν α z * Real.exp (y * ‖z‖ ^ 2) := by
  have hb : 0 < (1 - ν * y) / ν := by have : 0 < 1 - ν * y := by linarith
                                      positivity
  simp only [glauberP_mul_exp hν hy]
  exact (integrable_gauss hb _).const_mul _

lemma integral_glauberP_mul_exp (hν : 0 < ν) {y : ℝ} (hy : ν * y < 1) :
    ∫ z : ℂ, glauberP ν α z * Real.exp (y * ‖z‖ ^ 2) =
      (1 - ν * y)⁻¹ * Real.exp (y * ‖α‖ ^ 2 / (1 - ν * y)) := by
  have hb' : 0 < 1 - ν * y := by linarith
  have hb : 0 < (1 - ν * y) / ν := by positivity
  simp only [glauberP_mul_exp hν hy]
  rw [integral_const_mul, integral_gauss hb]
  field_simp

/-- **The generating function of the displaced thermal distribution.** For `0 ≤ x` and
    `ν (x - 1) < 1`, `∑ n, x^n p_n = exp((x - 1)|α|² / (1 - ν (x - 1))) / (1 - ν (x - 1))`. With
    `q = ν/(ν + 1)` this is `((1 - q)/(1 - q x)) exp(|α|² (x - 1)(1 - q)/(1 - q x))`. -/
theorem hasSum_dispThermal (hν : 0 < ν) {x : ℝ} (hx : 0 ≤ x) (hx1 : ν * (x - 1) < 1) :
    HasSum (fun n => x ^ n * dispThermal ν α n)
      ((1 - ν * (x - 1))⁻¹ * Real.exp ((x - 1) * ‖α‖ ^ 2 / (1 - ν * (x - 1)))) := by
  have hF : ∀ z : ℂ, HasSum (fun n => glauberP ν α z * (x ^ n * coherentProb z n))
      (glauberP ν α z * Real.exp ((x - 1) * ‖z‖ ^ 2)) := fun z =>
    (hasSum_coherentProb z x).mul_left _
  have h := hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun n (z : ℂ) => glauberP ν α z * (x ^ n * coherentProb z n))
    (f := fun z => glauberP ν α z * Real.exp ((x - 1) * ‖z‖ ^ 2))
    (fun n z => glauberP ν α z * (x ^ n * coherentProb z n))
    (fun n => (continuous_glauberP.mul
      (continuous_const.mul (continuous_coherentProb n))).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (glauberP_nonneg hν z)
        (mul_nonneg (pow_nonneg hx n) (coherentProb_nonneg z n)))])
    (Filter.Eventually.of_forall fun z => (hF z).summable)
    (by simp only [(hF _).tsum_eq]; exact integrable_glauberP_mul_exp hν hx1)
    (Filter.Eventually.of_forall hF)
  rw [integral_glauberP_mul_exp hν hx1] at h
  refine h.congr_fun fun n => ?_
  rw [dispThermal, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)

/-- The probabilities add up to one. -/
theorem hasSum_dispThermal_one (hν : 0 < ν) : HasSum (dispThermal ν α) 1 := by
  have h := hasSum_dispThermal (α := α) hν zero_le_one (by simp)
  simpa using h

/-- Without displacement the distribution is that of Bose and Einstein, `(1 - q) q^n` with
    `q = ν/(ν + 1)`. -/
theorem dispThermal_zero (hν : 0 < ν) (n : ℕ) :
    dispThermal ν 0 n = (1 - ν / (ν + 1)) * (ν / (ν + 1)) ^ n := by
  have hb : 0 < 1 + 1 / ν := by positivity
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2 * n : ℕ)) (b := 1 + 1 / ν)
    (by norm_num) (by have : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
                      linarith) hb
  have e : ∀ z : ℂ, glauberP ν 0 z * coherentProb z n = (π * ν)⁻¹ / (n.factorial : ℝ) *
      (‖z‖ ^ ((2 * n : ℕ) : ℝ) * Real.exp (-(1 + 1 / ν) * ‖z‖ ^ (2 : ℝ))) := fun z => by
    rw [glauberP, coherentProb, sub_zero, Real.rpow_natCast, Real.rpow_two,
      show -(1 + 1 / ν) * ‖z‖ ^ 2 = -‖z‖ ^ 2 / ν + -‖z‖ ^ 2 by ring, Real.exp_add, pow_mul]
    ring
  have e1 : ((((2 * n : ℕ) : ℝ) + 2) / 2) = (n : ℝ) + 1 := by push_cast; ring
  have e2 : -(((2 * n : ℕ) : ℝ) + 2) / 2 = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [dispThermal]
  simp only [e]
  rw [integral_const_mul, h, e1, e2, Real.Gamma_nat_eq_factorial, Real.rpow_neg hb.le,
    Real.rpow_natCast]
  have e3 : 1 + 1 / ν = (ν + 1) / ν := by field_simp
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hν1 : ν + 1 ≠ 0 := by positivity
  rw [e3, ← inv_pow, inv_div, pow_succ]
  field_simp
  ring

/-- **Chernoff bound.** For `x ≥ 1` with `ν (x - 1) < 1` the probability of at least `N` quanta is
    at most `x^{-N}` times the generating function. -/
theorem dispThermal_tail_le (hν : 0 < ν) {x : ℝ} (hx : 1 ≤ x) (hx1 : ν * (x - 1) < 1) (N : ℕ) :
    ∑' k, dispThermal ν α (N + k) ≤ (x ^ N)⁻¹ *
      ((1 - ν * (x - 1))⁻¹ * Real.exp ((x - 1) * ‖α‖ ^ 2 / (1 - ν * (x - 1)))) := by
  have hx0 : 0 < x := by linarith
  have h := hasSum_dispThermal (α := α) hν hx0.le hx1
  have hn := fun n => dispThermal_nonneg (α := α) hν n
  have h1 := (hasSum_dispThermal_one (α := α) hν).summable
  have h2 : Summable fun k => dispThermal ν α (N + k) := by
    have := (summable_nat_add_iff N).mpr h1
    simpa [add_comm] using this
  have h3 : Summable fun k => x ^ (N + k) * dispThermal ν α (N + k) := by
    have := (summable_nat_add_iff N).mpr h.summable
    simpa [add_comm] using this
  have h4 : ∑' k, x ^ (N + k) * dispThermal ν α (N + k) ≤
      ∑' n, x ^ n * dispThermal ν α n := by
    have h5 := h.summable.sum_add_tsum_nat_add N
    have h6 : 0 ≤ ∑ i ∈ Finset.range N, x ^ i * dispThermal ν α i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hx0.le i) (hn i)
    have h7 : ∑' k, x ^ (N + k) * dispThermal ν α (N + k) =
        ∑' k, x ^ (k + N) * dispThermal ν α (k + N) := by simp only [add_comm]
    rw [h7]; linarith
  rw [← h.tsum_eq, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ h4
  rw [← tsum_mul_right]
  refine h2.mul_right _ |>.tsum_le_tsum (fun k => ?_) h3
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hn _)
  rw [pow_add]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)

/-- The probability of at least `N` quanta is at most `2 exp(|α|²/(ν + 2) - N/(2ν + 3))`. -/
theorem dispThermal_tail_le_exp (hν : 0 < ν) (N : ℕ) :
    ∑' k, dispThermal ν α (N + k) ≤
      2 * Real.exp (‖α‖ ^ 2 / (ν + 2) - N / (2 * ν + 3)) := by
  set y := 1 / (2 * (ν + 1)) with hy
  have hy0 : 0 < y := by positivity
  have h1 : 1 - ν * y = (ν + 2) / (2 * (ν + 1)) := by rw [hy]; field_simp; ring
  have h2 : ν * (1 + y - 1) < 1 := by
    have : 0 < 1 - ν * y := by rw [h1]; positivity
    linarith [show ν * (1 + y - 1) = ν * y by ring]
  refine (dispThermal_tail_le hν (by linarith : 1 ≤ 1 + y) h2 N).trans ?_
  rw [add_sub_cancel_left, h1, inv_div]
  have h3 : 2 * (ν + 1) / (ν + 2) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h4 : y * ‖α‖ ^ 2 / ((ν + 2) / (2 * (ν + 1))) = ‖α‖ ^ 2 / (ν + 2) := by rw [hy]; field_simp
  have h5 : ((1 + y) ^ N)⁻¹ ≤ Real.exp (-(N / (2 * ν + 3))) := by
    have h6 : 1 / (2 * ν + 3) ≤ Real.log (1 + y) := by
      have h7 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + y by linarith)
      have h8 : 1 - (1 + y)⁻¹ = 1 / (2 * ν + 3) := by rw [hy]; field_simp; ring
      linarith
    have h9 : (1 + y) ^ N = Real.exp (N * Real.log (1 + y)) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
    rw [h9, ← Real.exp_neg]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rwa [mul_one_div] at this
  rw [h4]
  calc _ ≤ Real.exp (-(N / (2 * ν + 3))) * (2 * Real.exp (‖α‖ ^ 2 / (ν + 2))) := by gcongr
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- **The Fock cutoff of a displaced thermal mode.** For mean thermal occupation `ν > 0`,
    displacement `α` and `ε > 0`, at least `N` quanta have probability at most `ε` once `N ≥ 2|α|²
    + (2ν + 3) log(2/ε)`. -/
theorem dispThermal_tail_le_eps (hν : 0 < ν) {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hN : 2 * ‖α‖ ^ 2 + (2 * ν + 3) * Real.log (2 / ε) ≤ N) :
    ∑' k, dispThermal ν α (N + k) ≤ ε := by
  refine (dispThermal_tail_le_exp hν N).trans ?_
  have h1 : ‖α‖ ^ 2 / (ν + 2) - N / (2 * ν + 3) ≤ -Real.log (2 / ε) := by
    have h2 : (2 * ‖α‖ ^ 2 + (2 * ν + 3) * Real.log (2 / ε)) / (2 * ν + 3) ≤ N / (2 * ν + 3) := by
      gcongr
    have h3 : (2 * ‖α‖ ^ 2 + (2 * ν + 3) * Real.log (2 / ε)) / (2 * ν + 3) =
        2 * ‖α‖ ^ 2 / (2 * ν + 3) + Real.log (2 / ε) := by field_simp
    have h4 : ‖α‖ ^ 2 / (ν + 2) ≤ 2 * ‖α‖ ^ 2 / (2 * ν + 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ‖α‖]
    linarith
  calc 2 * Real.exp (‖α‖ ^ 2 / (ν + 2) - N / (2 * ν + 3)) ≤ 2 * Real.exp (-Real.log (2 / ε)) := by
        gcongr
    _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- **The cutoff for `M` modes.** If the cutoff `N` satisfies `N ≥ 2|α_j|² + (2ν_j + 3) log(2M/ε)`
    for all `M ≥ 1` modes, the probabilities that a mode holds at least `N` quanta add up to at
    most `ε`. -/
theorem dispThermal_modes {M : ℕ} (hM : 0 < M) {ν : Fin M → ℝ} {α : Fin M → ℂ} (hν : ∀ j, 0 < ν j)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hN : ∀ j, 2 * ‖α j‖ ^ 2 + (2 * ν j + 3) * Real.log (2 * M / ε) ≤ N) :
    ∑ j, ∑' k, dispThermal (ν j) (α j) (N + k) ≤ ε := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  calc _ ≤ ∑ _j : Fin M, ε / M := Finset.sum_le_sum fun j _ =>
        dispThermal_tail_le_eps (hν j) (by positivity) (by rw [div_div_eq_mul_div]; exact hN j)
    _ = ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end ImpurityComplexity
