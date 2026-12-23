import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The thermal weight in a complex sector

`|e^{uω} / (1 + e^{βω})| ≤ 2` for `0 ≤ u ≤ β`, on the double sector `|Im ω| ≤ |Re ω|` and on the
strip `|Im βω| ≤ π/2`. The bound is uniform in `β`, so the quadrature contour can enter the lower
half plane at a temperature-independent angle.
-/

namespace ImpurityComplexity

open Complex

lemma one_add_exp_lower (z : ℂ) (hz : |z.im| ≤ Real.pi / 2 ∨ |z.im| ≤ |z.re|) :
    1 ≤ 2 * ‖1 + exp z‖ ∧ Real.exp z.re ≤ 2 * ‖1 + exp z‖ := by
  have hre : (1 + exp z).re = 1 + Real.exp z.re * Real.cos z.im := by simp [exp_re]
  have him : (1 + exp z).im = Real.exp z.re * Real.sin z.im := by simp [exp_im]
  have hx := Real.exp_pos z.re
  have hsq : ‖1 + exp z‖ ^ 2 =
      1 + 2 * Real.exp z.re * Real.cos z.im + Real.exp z.re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq z.im]
  have hn := norm_nonneg (1 + exp z)
  by_cases h : |z.im| ≤ Real.pi / 2
  · have hc : 0 ≤ Real.cos z.im := Real.cos_nonneg_of_mem_Icc (abs_le.mp h)
    have h1 : 0 ≤ Real.exp z.re * Real.cos z.im := mul_nonneg hx.le hc
    constructor <;> nlinarith
  · have h2 := hz.resolve_left h
    have hx2 : 1 < |z.re| := by linarith [not_le.mp h, Real.pi_gt_three]
    have hc := Real.neg_one_le_cos z.im
    have h3 : (Real.exp z.re - 1) ^ 2 ≤ ‖1 + exp z‖ ^ 2 := by rw [hsq]; nlinarith
    have h4 := abs_le_of_sq_le_sq' h3 hn
    rcases lt_abs.mp hx2 with h5 | h5
    · have := Real.add_one_le_exp z.re
      constructor <;> linarith [h4.2]
    · have h6 := Real.add_one_le_exp (-z.re)
      have h7 : Real.exp z.re * Real.exp (-z.re) = 1 := by rw [← Real.exp_add]; simp
      have h8 : Real.exp z.re ≤ 1 / 2 := by nlinarith
      constructor <;> linarith [h4.1]

/-- **Uniform bound on the thermal weight.** -/
theorem fermi_weight_le_two {β u : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) (w : ℂ)
    (hw : |w.im| ≤ |w.re| ∨ |β * w.im| ≤ Real.pi / 2) :
    ‖exp (u * w) / (1 + exp (β * w))‖ ≤ 2 := by
  have hβ : 0 ≤ β := hu.trans huβ
  have h := one_add_exp_lower (β * w) (by
    rw [re_ofReal_mul, im_ofReal_mul]
    rcases hw with h | h
    · right; rw [abs_mul, abs_mul]; gcongr
    · left; exact h)
  rw [re_ofReal_mul] at h
  have hpos : 0 < ‖1 + exp (β * w)‖ := by linarith [h.1]
  rw [norm_div, div_le_iff₀ hpos, Complex.norm_exp, re_ofReal_mul]
  rcases le_total 0 w.re with h0 | h0
  · exact (Real.exp_le_exp.mpr (by gcongr)).trans h.2
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu h0)).trans h.1

end ImpurityComplexity
