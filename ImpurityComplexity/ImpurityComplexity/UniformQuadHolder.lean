import ImpurityComplexity.ThermalFactor
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Hölder bounds for the kernel of a mode

`kernel_holder`: `g_u(z) e^{-izs}` is `κ`-Hölder in the time `s` and in the imaginary time `u`, with
constant `4 |z|^κ`, uniformly in the temperature. `modes_holder`: a sum of modes with weights `w_k`
is `κ`-Hölder with constant `4 ∑ |w_k| (1 + |z_k|)^κ`.
-/

namespace ImpurityComplexity.Sectorial

open Complex

/-- Interpolation between a Lipschitz bound and a trivial bound. -/
lemma le_rpow_of_le {x y c κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (h1 : x ≤ c) (h2 : x ≤ c * y) : x ≤ c * y ^ κ := by
  rcases le_total y 1 with h | h
  · rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h2
      exact h2.trans (by positivity)
    · refine h2.trans ?_
      gcongr
      calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
        _ ≤ y ^ κ := Real.rpow_le_rpow_of_exponent_ge h0 h hκ1
  · exact h1.trans (le_mul_of_one_le_right hc (Real.one_le_rpow h hκ))

/-- The factor `e^{-izs}` is Lipschitz in the time. -/
lemma norm_mode_exp_sub_le {z : ℂ} (hz0 : z.im ≤ 0) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    ‖exp (-I * z * s) - exp (-I * z * s')‖ ≤ ‖z‖ * |s - s'| := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun x : ℝ => exp (-I * z * x))
      (exp (-I * z * x) * (-I * z)) (Set.Ici 0) x := fun x _ => by
    have h1 : HasDerivAt (fun x : ℝ => -I * z * (x : ℂ)) (-I * z) x := by
      simpa using (hasDerivAt_id x).ofReal_comp.const_mul (-I * z)
    exact h1.cexp.hasDerivWithinAt
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖z‖) hd
    (fun x hx => by
      have hx0 : (0 : ℝ) ≤ x := hx
      have h1 : ‖exp (-I * z * x)‖ ≤ 1 := by
        rw [norm_exp, Real.exp_le_one_iff]
        simp; nlinarith
      rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) h1) hs' hs
  rwa [Real.norm_eq_abs] at h

/-- The thermal factor is Lipschitz in the imaginary time. -/
lemma norm_gu_imag_sub_le {β : ℝ} {z : ℂ} (hz : |z.im| ≤ |z.re|) {u u' : ℝ} (hu : u ∈ Set.Icc 0 β)
    (hu' : u' ∈ Set.Icc 0 β) : ‖gu β u z - gu β u' z‖ ≤ 2 * ‖z‖ * |u - u'| := by
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) β, HasDerivWithinAt (fun x : ℝ => gu β x z)
      (gu β x z * z) (Set.Icc 0 β) x := fun x _ => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z x := by
      simpa using (hasDerivAt_id x).ofReal_comp.mul_const z
    have h2 := (h1.cexp.div_const (1 + exp (β * z))).hasDerivWithinAt (s := Set.Icc 0 β)
    rw [mul_div_right_comm] at h2
    exact h2
  have h := (convex_Icc (0 : ℝ) β).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * ‖z‖) hd
    (fun x hx => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_gu_le hx.1 hx.2 hz) (norm_nonneg _)) hu' hu
  rwa [Real.norm_eq_abs] at h

/-- **Hölder bound for one mode.** For `|Im z| ≤ |Re z|`, `Im z ≤ 0`, `0 ≤ κ ≤ 1`, times
    `s, s' ≥ 0` and `u, u' ∈ [0, β]`, the kernel `g_u(z) e^{-izs}` of one mode changes by at most
    `4 |z|^κ (|s - s'|^κ + |u - u'|^κ)`. The constant does not depend on `β`. -/
theorem kernel_holder {β κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {z : ℂ} (hz : |z.im| ≤ |z.re|)
    (hz0 : z.im ≤ 0) {s s' u u' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (hu : u ∈ Set.Icc 0 β)
    (hu' : u' ∈ Set.Icc 0 β) :
    ‖gu β u z * exp (-I * z * s) - gu β u' z * exp (-I * z * s')‖ ≤
      4 * ‖z‖ ^ κ * (|s - s'| ^ κ + |u - u'| ^ κ) := by
  have he : ∀ {x : ℝ}, 0 ≤ x → ‖exp (-I * z * x)‖ ≤ 1 := fun {x} hx => by
    rw [norm_exp, Real.exp_le_one_iff]
    simp; nlinarith
  have hg := norm_gu_le hu.1 hu.2 hz
  have hg' := norm_gu_le hu'.1 hu'.2 hz
  have h1 : ‖gu β u z - gu β u' z‖ ≤ 4 * (‖z‖ * |u - u'|) ^ κ := by
    refine le_rpow_of_le hκ hκ1 (by norm_num) (by positivity) ?_ ?_
    · exact (norm_sub_le _ _).trans (by linarith)
    · refine (norm_gu_imag_sub_le hz hu hu').trans ?_
      have : 0 ≤ ‖z‖ * |u - u'| := by positivity
      linarith
  have h2 : ‖exp (-I * z * s) - exp (-I * z * s')‖ ≤ 2 * (‖z‖ * |s - s'|) ^ κ := by
    refine le_rpow_of_le hκ hκ1 (by norm_num) (by positivity) ?_ ?_
    · exact (norm_sub_le _ _).trans (by linarith [he hs, he hs'])
    · refine (norm_mode_exp_sub_le hz0 hs hs').trans ?_
      have : 0 ≤ ‖z‖ * |s - s'| := by positivity
      linarith
  rw [Real.mul_rpow (norm_nonneg _) (abs_nonneg _)] at h1 h2
  have e : gu β u z * exp (-I * z * s) - gu β u' z * exp (-I * z * s') =
      (gu β u z - gu β u' z) * exp (-I * z * s) +
        gu β u' z * (exp (-I * z * s) - exp (-I * z * s')) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ 4 * (‖z‖ ^ κ * |u - u'| ^ κ) * 1 + 2 * (2 * (‖z‖ ^ κ * |s - s'| ^ κ)) := by
        gcongr
        exact he hs
    _ = _ := by ring

/-- **Hölder bound for a sum of modes.** If `∑ |w_k| (1 + |z_k|)^κ ≤ C`, the kernel
    `∑ w_k g_u(z_k) e^{-i z_k s}` is `κ`-Hölder in `(s, u)` with constant `4 C`. -/
theorem modes_holder {ι : Type*} [Fintype ι] {β κ C : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {z w : ι → ℂ}
    (hz : ∀ k, |(z k).im| ≤ |(z k).re|) (hz0 : ∀ k, (z k).im ≤ 0)
    (hw : ∑ k, ‖w k‖ * (1 + ‖z k‖) ^ κ ≤ C) {s s' u u' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hu : u ∈ Set.Icc 0 β) (hu' : u' ∈ Set.Icc 0 β) :
    ‖(∑ k, w k * (gu β u (z k) * exp (-I * z k * s))) -
        ∑ k, w k * (gu β u' (z k) * exp (-I * z k * s'))‖ ≤
      4 * C * (|s - s'| ^ κ + |u - u'| ^ κ) := by
  rw [← Finset.sum_sub_distrib]
  have h0 : 0 ≤ |s - s'| ^ κ + |u - u'| ^ κ := by positivity
  calc _ ≤ ∑ k, ‖w k‖ * (1 + ‖z k‖) ^ κ * (4 * (|s - s'| ^ κ + |u - u'| ^ κ)) := by
        refine norm_sum_le_of_le _ fun k _ => ?_
        rw [← mul_sub, norm_mul, mul_assoc ‖w k‖]
        gcongr
        refine (kernel_holder hκ hκ1 (hz k) (hz0 k) hs hs' hu hu').trans ?_
        have h1 : ‖z k‖ ^ κ ≤ (1 + ‖z k‖) ^ κ :=
          Real.rpow_le_rpow (norm_nonneg _) (by linarith) hκ
        calc _ = ‖z k‖ ^ κ * (4 * (|s - s'| ^ κ + |u - u'| ^ κ)) := by ring
          _ ≤ _ := by gcongr
    _ = (∑ k, ‖w k‖ * (1 + ‖z k‖) ^ κ) * (4 * (|s - s'| ^ κ + |u - u'| ^ κ)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ C * (4 * (|s - s'| ^ κ + |u - u'| ^ κ)) := by gcongr
    _ = _ := by ring

end ImpurityComplexity.Sectorial
