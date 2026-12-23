import ImpurityComplexity.SectorialBath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The thermal factors are bounded on the sectors

`g_u(ω) e^{-iωs}` with `g_u(ω) = e^{uω}/(1 + e^{βω})`, `0 ≤ u ≤ β`, `s ≥ 0` is admissible, uniformly
in temperature and time.
-/

namespace ImpurityComplexity.Sectorial

open Complex

/-- `max(1, |e^z|) ≤ 2 |1 + e^z|` on `|Im z| ≤ |Re z|`. -/
lemma max_le_two_mul {z : ℂ} (h : |z.im| ≤ |z.re|) : max 1 ‖exp z‖ ≤ 2 * ‖1 + exp z‖ := by
  have hpi := Real.pi_gt_three
  by_cases h1 : |z.im| ≤ Real.pi / 2
  · have hc : 0 ≤ (exp z).re := by
      rw [exp_re]
      exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (abs_le.mp h1).1 (abs_le.mp h1).2)
    have h2 : 1 ≤ ‖1 + exp z‖ := by
      refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm _))
      simp only [add_re, one_re]; linarith
    have h3 : ‖exp z‖ ≤ ‖1 + exp z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply]
      simp only [add_re, one_re, add_im, one_im, zero_add]
      nlinarith
    exact max_le (by linarith) (by linarith [norm_nonneg (1 + exp z)])
  · have h2 : 3 / 2 ≤ |z.re| := by linarith
    have h3 : |‖exp z‖ - 1| ≤ ‖1 + exp z‖ := by
      have := abs_norm_sub_norm_le (exp z) (-1)
      rwa [norm_neg, norm_one, sub_neg_eq_add, add_comm] at this
    rw [norm_exp] at h3 ⊢
    rcases le_total 0 z.re with h4 | h4
    · rw [abs_of_nonneg h4] at h2
      have h5 : 2 ≤ Real.exp z.re := by linarith [Real.add_one_le_exp z.re]
      have h6 := (le_abs_self _).trans h3
      exact max_le (by linarith) (by linarith)
    · rw [abs_of_nonpos h4] at h2
      have h5 : Real.exp z.re * 2 ≤ 1 := by
        have h7 : 2 ≤ Real.exp (-z.re) := by linarith [Real.add_one_le_exp (-z.re)]
        have h8 : Real.exp z.re * Real.exp (-z.re) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos z.re]
      have h6 := (neg_le_abs _).trans h3
      exact max_le (by linarith) (by linarith [Real.exp_pos z.re])

/-- `g_u(ω) = e^{uω}/(1 + e^{βω})`. -/
noncomputable def gu (β u : ℝ) (ω : ℂ) : ℂ := exp (u * ω) / (1 + exp (β * ω))

lemma one_add_exp_ne {β : ℝ} (_hβ : 0 ≤ β) {ω : ℂ} (h : |ω.im| ≤ |ω.re|) :
    1 + exp (β * ω) ≠ 0 := by
  have h1 : |(β * ω).im| ≤ |(β * ω).re| := by
    rw [re_ofReal_mul, im_ofReal_mul, abs_mul, abs_mul]; gcongr
  have := (le_max_left _ _).trans (max_le_two_mul h1)
  intro h0; rw [h0, norm_zero] at this; linarith

/-- **`|g_u| ≤ 2` on the sectors.** -/
lemma norm_gu_le {β u : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) {ω : ℂ} (h : |ω.im| ≤ |ω.re|) :
    ‖gu β u ω‖ ≤ 2 := by
  have hβ := hu.trans huβ
  have h1 : |(β * ω).im| ≤ |(β * ω).re| := by
    rw [re_ofReal_mul, im_ofReal_mul, abs_mul, abs_mul]; gcongr
  have h2 := max_le_two_mul h1
  have h3 : ‖exp (u * ω)‖ ≤ max 1 ‖exp (β * ω)‖ := by
    rw [norm_exp, norm_exp, re_ofReal_mul, re_ofReal_mul]
    rcases le_total 0 ω.re with h4 | h4
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (by gcongr))
    · exact le_max_of_le_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu h4))
  rw [gu, norm_div, div_le_iff₀ (norm_pos_iff.mpr (one_add_exp_ne hβ h))]
  exact h3.trans h2

/-- The factors of the kernel are admissible. -/
theorem adm_kernel {β u s : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) (hs : 0 ≤ s) :
    Adm fun ω => gu β u ω * exp (-I * ω * s) where
  diff := by
    intro z hz
    have := one_add_exp_ne (hu.trans huβ) (ω := z) (le_of_lt hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold gu
    fun_prop (disch := assumption)
  bound := by
    intro z hz h0
    rw [norm_mul]
    have h1 : ‖exp (-I * z * s)‖ ≤ 1 := by
      rw [norm_exp, Real.exp_le_one_iff]
      simp; nlinarith
    calc _ ≤ 2 * 1 := mul_le_mul (norm_gu_le hu huβ hz) h1 (norm_nonneg _) zero_le_two
      _ = 2 := by norm_num

end ImpurityComplexity.Sectorial
