import ImpurityComplexity.FloquetRule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Periodically driven bands: the Peierls instance

For `ε_k(s) = -2 cos(k - A sin Ωs)` take `ε̄_k = -2 J₀ cos k` with `J₀` the period average of
`cos(A sin Ωu)`. Then `ψ_k(s) = ∫₀^s (ε_k - ε̄_k)` is built from two `2π/Ω`-periodic integrals,
so `|∂_k ψ| ≤ 48π/Ω` for `|Im k| ≤ 1`, and `quadrature` gives `peierls`:
`O((1 + 1/Ω) log² (1/ε))` nodes for all `0 ≤ s' ≤ s ≤ t`.
-/

namespace ImpurityComplexity.Floquet.Peierls

open Complex MeasureTheory Sectorial

lemma cos_re' (z : ℂ) : (cos z).re = Real.cos z.re * Real.cosh z.im := by
  have h := cos_add_mul_I (z.re : ℂ) (z.im : ℂ)
  rw [re_add_im] at h
  rw [h]
  simp [mul_re, mul_im, cos_ofReal_re, cos_ofReal_im, sin_ofReal_re, sin_ofReal_im,
    cosh_ofReal_re, cosh_ofReal_im, sinh_ofReal_re, sinh_ofReal_im]

lemma cos_im' (z : ℂ) : (cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  have h := cos_add_mul_I (z.re : ℂ) (z.im : ℂ)
  rw [re_add_im] at h
  rw [h]
  simp [mul_re, mul_im, cos_ofReal_re, cos_ofReal_im, sin_ofReal_re, sin_ofReal_im,
    cosh_ofReal_re, cosh_ofReal_im, sinh_ofReal_re, sinh_ofReal_im]

lemma sin_re' (z : ℂ) : (sin z).re = Real.sin z.re * Real.cosh z.im := by
  have h := sin_add_mul_I (z.re : ℂ) (z.im : ℂ)
  rw [re_add_im] at h
  rw [h]
  simp [mul_re, mul_im, cos_ofReal_re, cos_ofReal_im, sin_ofReal_re, sin_ofReal_im,
    cosh_ofReal_re, cosh_ofReal_im, sinh_ofReal_re, sinh_ofReal_im]

lemma sin_im' (z : ℂ) : (sin z).im = Real.cos z.re * Real.sinh z.im := by
  have h := sin_add_mul_I (z.re : ℂ) (z.im : ℂ)
  rw [re_add_im] at h
  rw [h]
  simp [mul_re, mul_im, cos_ofReal_re, cos_ofReal_im, sin_ofReal_re, sin_ofReal_im,
    cosh_ofReal_re, cosh_ofReal_im, sinh_ofReal_re, sinh_ofReal_im]

lemma abs_sinh_le (b : ℝ) : |Real.sinh b| ≤ |b| * Real.cosh b := by
  have h := (convex_uIcc (0 : ℝ) b).norm_image_sub_le_of_norm_deriv_le (f := Real.sinh)
    (C := Real.cosh b) (fun x _ => Real.differentiable_sinh.differentiableAt) (fun x hx => by
      rw [Real.deriv_sinh, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos x)]
      refine Real.cosh_le_cosh.mpr ?_
      rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.sinh_zero, mul_comm] using h

lemma cosh_le_two {b : ℝ} (hb : |b| ≤ 1) : Real.cosh b ≤ 2 := by
  have h1 : Real.cosh b ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by rw [abs_one]; exact hb)
  have h2 : Real.cosh 1 = (Real.exp 1 + Real.exp (-1)) / 2 := Real.cosh_eq 1
  have h3 := Real.exp_one_lt_d9
  have h4 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

lemma norm_cos_le {z : ℂ} (hz : |z.im| ≤ 1) : ‖cos z‖ ≤ 4 := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [cos_re', cos_im', abs_neg, abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _)]
  have h1 := Real.abs_cos_le_one z.re
  have h2 := Real.abs_sin_le_one z.re
  have h3 := (Real.abs_sinh_lt_cosh (x := z.im)).le
  have h4 := cosh_le_two hz
  have h5 := Real.cosh_pos z.im
  nlinarith [abs_nonneg (Real.cos z.re), abs_nonneg (Real.sin z.re), abs_nonneg (Real.sinh z.im)]

lemma norm_sin_le {z : ℂ} (hz : |z.im| ≤ 1) : ‖sin z‖ ≤ 4 := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sin_re', sin_im', abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _)]
  have h1 := Real.abs_cos_le_one z.re
  have h2 := Real.abs_sin_le_one z.re
  have h3 := (Real.abs_sinh_lt_cosh (x := z.im)).le
  have h4 := cosh_le_two hz
  have h5 := Real.cosh_pos z.im
  nlinarith [abs_nonneg (Real.cos z.re), abs_nonneg (Real.sin z.re), abs_nonneg (Real.sinh z.im)]

/-- Jordan's inequality on both sides of `0`. -/
lemma abs_sin_ge {x : ℝ} (hx : |x| ≤ Real.pi / 2) : 2 / Real.pi * |x| ≤ |Real.sin x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact (Real.mul_le_sin h hx).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hx ⊢
    have := Real.mul_le_sin (x := -x) (by linarith) hx
    rw [Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

/-- `|cos a| ≥ (2/π) dist(a, ±π/2)` on `[-π, π]`. -/
lemma abs_cos_ge {a : ℝ} (ha : |a| ≤ Real.pi) :
    2 / Real.pi * min |a - Real.pi / 2| |a + Real.pi / 2| ≤ |Real.cos a| := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.mp ha
  have h0 : 0 ≤ 2 / Real.pi := by positivity
  rcases le_total 0 a with h | h
  · have e : Real.cos a = Real.sin (Real.pi / 2 - a) := (Real.sin_pi_div_two_sub a).symm
    rw [e]
    refine le_trans ?_ (abs_sin_ge (abs_le.mpr ⟨by linarith, by linarith⟩))
    rw [abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) h0
  · have e : Real.cos a = Real.sin (a + Real.pi / 2) := (Real.sin_add_pi_div_two a).symm
    rw [e]
    refine le_trans ?_ (abs_sin_ge (abs_le.mpr ⟨by linarith, by linarith⟩))
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) h0


lemma dS_le {S : Finset ℝ} {s : ℝ} (hs : s ∈ S) (x : ℝ) : dS S x ≤ |x - s| := by
  have := Metric.infDist_le_dist_of_mem (x := x) (show s ∈ (S : Set ℝ) from hs)
  rwa [Real.dist_eq] at this

/-! ## The drive -/

section Drive

variable (A Ω : ℝ)

/-- The drive `A sin Ωu`. -/
noncomputable def ph (u : ℝ) : ℝ := A * Real.sin (Ω * u)

/-- `J₀ = (Ω/2π) ∫₀^{2π/Ω} cos(A sin Ωu) du`, the period average of the hopping. -/
noncomputable def J0 : ℝ := Ω / (2 * Real.pi) * ∫ u in 0..2 * Real.pi / Ω, Real.cos (ph A Ω u)

noncomputable def Ic (s : ℝ) : ℝ := ∫ u in 0..s, Real.cos (ph A Ω u)

noncomputable def Is (s : ℝ) : ℝ := ∫ u in 0..s, Real.sin (ph A Ω u)

/-- The band `ε_k(v) = -2 cos(k - A sin Ωv)`. -/
noncomputable def eps (v : ℝ) (k : ℂ) : ℂ := -2 * cos (k - (ph A Ω v : ℂ))

/-- The averaged band `ε̄_k = -2 J₀ cos k`. -/
noncomputable def ebar (k : ℂ) : ℂ := -2 * J0 A Ω * cos k

/-- `ψ_k(s) = ∫₀^s (ε_k(v) - ε̄_k) dv`. -/
noncomputable def psi (s : ℝ) (k : ℂ) : ℂ :=
  -2 * cos k * ((Ic A Ω s - J0 A Ω * s : ℝ) : ℂ) - 2 * sin k * (Is A Ω s : ℂ)

lemma cont_ph : Continuous (ph A Ω) := by unfold ph; fun_prop

variable {A Ω}

lemma per_ph (hΩ : Ω ≠ 0) : Function.Periodic (ph A Ω) (2 * Real.pi / Ω) := by
  intro u
  have : Ω * (u + 2 * Real.pi / Ω) = Ω * u + 2 * Real.pi := by field_simp
  simp only [ph, this, Real.sin_add_two_pi]

lemma ph_half (hΩ : Ω ≠ 0) (u : ℝ) : ph A Ω (u + Real.pi / Ω) = -ph A Ω u := by
  have : Ω * (u + Real.pi / Ω) = Ω * u + Real.pi := by field_simp
  simp only [ph, this, Real.sin_add_pi]; ring

lemma int_sin (hΩ : Ω ≠ 0) : ∫ u in 0..2 * Real.pi / Ω, Real.sin (ph A Ω u) = 0 := by
  have hc : Continuous fun u => Real.sin (ph A Ω u) := Real.continuous_sin.comp (cont_ph A Ω)
  have e : 2 * Real.pi / Ω = Real.pi / Ω + Real.pi / Ω := by ring
  have h2 : ∫ u in Real.pi / Ω..Real.pi / Ω + Real.pi / Ω, Real.sin (ph A Ω u) =
      -∫ u in 0..Real.pi / Ω, Real.sin (ph A Ω u) := by
    rw [← intervalIntegral.integral_neg]
    have := intervalIntegral.integral_comp_add_right (fun u => Real.sin (ph A Ω u))
      (a := 0) (b := Real.pi / Ω) (Real.pi / Ω)
    rw [zero_add] at this
    rw [← this]
    congr 1; ext u
    rw [ph_half hΩ, Real.sin_neg]
  rw [e, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), h2, add_neg_cancel]

lemma abs_int_le {f : ℝ → ℝ} (hf : ∀ u, |f u| ≤ 1) (s : ℝ) : |∫ u in 0..s, f u| ≤ |s| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := 1)
    (f := f) fun u _ => by rw [Real.norm_eq_abs]; exact hf u
  rwa [Real.norm_eq_abs, one_mul, sub_zero] at this

lemma abs_J0_le (hΩ : 0 < Ω) : |J0 A Ω| ≤ 1 := by
  have h := abs_int_le (fun u => Real.abs_cos_le_one (ph A Ω u)) (2 * Real.pi / Ω)
  have hpi := Real.pi_pos
  rw [J0, abs_mul, abs_of_pos (by positivity : 0 < Ω / (2 * Real.pi)),
    abs_of_pos (by positivity : 0 < 2 * Real.pi / Ω)] at *
  calc Ω / (2 * Real.pi) * |∫ u in 0..2 * Real.pi / Ω, Real.cos (ph A Ω u)|
      ≤ Ω / (2 * Real.pi) * (2 * Real.pi / Ω) := by gcongr
    _ = 1 := by field_simp

/-- `∫₀^s cos(A sin Ωu) du - J₀ s` is `2π/Ω`-periodic, hence `O(1/Ω)`. -/
lemma abs_Ic_le (hΩ : 0 < Ω) (s : ℝ) : |Ic A Ω s - J0 A Ω * s| ≤ 4 * Real.pi / Ω := by
  have hpi := Real.pi_pos
  have hT : 0 < 2 * Real.pi / Ω := by positivity
  have hc : Continuous fun u => Real.cos (ph A Ω u) := Real.continuous_cos.comp (cont_ph A Ω)
  have hp : Function.Periodic (fun s => Ic A Ω s - J0 A Ω * s) (2 * Real.pi / Ω) := by
    intro s
    have h1 := ((per_ph (A := A) hΩ.ne').comp Real.cos).intervalIntegral_add_eq_add 0 s
      fun a b => hc.intervalIntegrable a b
    have h2 : J0 A Ω * (2 * Real.pi / Ω) = Ic A Ω (2 * Real.pi / Ω) := by
      rw [J0, Ic]; field_simp
    simp only [Function.comp_def, zero_add] at h1
    simp only [Ic] at h2 ⊢
    rw [h1, mul_add, h2]; ring
  obtain ⟨y, ⟨hy0, hyT⟩, hy⟩ := hp.exists_mem_Ico₀ hT s
  rw [hy]
  have h1 := abs_int_le (fun u => Real.abs_cos_le_one (ph A Ω u)) y
  have h2 := abs_J0_le (A := A) hΩ
  rw [abs_of_nonneg hy0] at h1
  have h3 : |J0 A Ω * y| ≤ 1 * y := by
    rw [abs_mul, abs_of_nonneg hy0]; exact mul_le_mul_of_nonneg_right h2 hy0
  calc |Ic A Ω y - J0 A Ω * y| ≤ |Ic A Ω y| + |J0 A Ω * y| := abs_sub _ _
    _ ≤ y + 1 * y := add_le_add h1 h3
    _ ≤ 4 * Real.pi / Ω := by
        have : 4 * Real.pi / Ω = 2 * (2 * Real.pi / Ω) := by ring
        linarith

/-- `∫₀^s sin(A sin Ωu) du` is `2π/Ω`-periodic, hence `O(1/Ω)`. -/
lemma abs_Is_le (hΩ : 0 < Ω) (s : ℝ) : |Is A Ω s| ≤ 2 * Real.pi / Ω := by
  have hpi := Real.pi_pos
  have hT : 0 < 2 * Real.pi / Ω := by positivity
  have hc : Continuous fun u => Real.sin (ph A Ω u) := Real.continuous_sin.comp (cont_ph A Ω)
  have hp : Function.Periodic (Is A Ω) (2 * Real.pi / Ω) := by
    intro s
    have h1 := ((per_ph (A := A) hΩ.ne').comp Real.sin).intervalIntegral_add_eq_add 0 s
      fun a b => hc.intervalIntegrable a b
    simp only [Function.comp_def, zero_add] at h1
    simp only [Is]
    rw [h1, int_sin hΩ.ne', add_zero]
  obtain ⟨y, ⟨hy0, hyT⟩, hy⟩ := hp.exists_mem_Ico₀ hT s
  rw [hy]
  have h1 := abs_int_le (fun u => Real.abs_sin_le_one (ph A Ω u)) y
  rw [abs_of_nonneg hy0] at h1
  exact h1.trans hyT.le

end Drive


/-! ## The Peierls band satisfies the hypotheses of Proposition 3(c) -/

section Band

variable {A Ω : ℝ}

lemma eps_zero : eps A Ω 0 = fun k => -2 * cos k := by
  funext k; simp [eps, ph]

/-- `∫_{s'}^s ε_k(v) dv = Φ_k(s) - Φ_k(s')`. -/
lemma int_eps (k : ℂ) (s s' : ℝ) :
    ∫ v in s'..s, eps A Ω v k =
      phase (ebar A Ω) (psi A Ω) s k - phase (ebar A Ω) (psi A Ω) s' k := by
  have e : ∀ v, eps A Ω v k = (-2 * cos k) * (Real.cos (ph A Ω v) : ℂ) +
      (-2 * sin k) * (Real.sin (ph A Ω v) : ℂ) := by
    intro v; rw [eps, cos_sub, ofReal_cos, ofReal_sin]; ring
  have hc : Continuous fun u => Real.cos (ph A Ω u) := Real.continuous_cos.comp (cont_ph A Ω)
  have hs : Continuous fun u => Real.sin (ph A Ω u) := Real.continuous_sin.comp (cont_ph A Ω)
  have i1 : ∫ v in s'..s, (Real.cos (ph A Ω v) : ℂ) = ((Ic A Ω s - Ic A Ω s' : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, Ic, Ic, intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have i2 : ∫ v in s'..s, (Real.sin (ph A Ω v) : ℂ) = ((Is A Ω s - Is A Ω s' : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, Is, Is, intervalIntegral.integral_interval_sub_left
      (hs.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
  simp_rw [e]
  rw [intervalIntegral.integral_add (f := fun v => -2 * cos k * (Real.cos (ph A Ω v) : ℂ))
    (g := fun v => -2 * sin k * (Real.sin (ph A Ω v) : ℂ))
    ((continuous_const.mul (continuous_ofReal.comp hc)).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_ofReal.comp hs)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, i1, i2]
  simp only [phase, ebar, psi]
  push_cast
  ring

lemma hasDeriv_psi (s : ℝ) (z : ℂ) : HasDerivAt (psi A Ω s)
    (2 * sin z * ((Ic A Ω s - J0 A Ω * s : ℝ) : ℂ) - 2 * cos z * (Is A Ω s : ℂ)) z := by
  have h := (((hasDerivAt_cos z).const_mul (-2)).mul_const ((Ic A Ω s - J0 A Ω * s : ℝ) : ℂ)).sub
    (((hasDerivAt_sin z).const_mul 2).mul_const (Is A Ω s : ℂ))
  convert h using 1
  · funext y; simp only [psi, Pi.sub_apply]
  · ring

/-- `|∂_k ψ_k(s)| ≤ 48π/Ω` for `|Im k| ≤ 1`. -/
lemma norm_deriv_psi (hΩ : 0 < Ω) (s : ℝ) {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖deriv (psi A Ω s) z‖ ≤ 48 * Real.pi / Ω := by
  rw [(hasDeriv_psi s z).deriv]
  have h1 := abs_Ic_le (A := A) hΩ s
  have h2 := abs_Is_le (A := A) hΩ s
  have h3 := norm_sin_le hz
  have h4 := norm_cos_le hz
  calc ‖2 * sin z * ((Ic A Ω s - J0 A Ω * s : ℝ) : ℂ) - 2 * cos z * (Is A Ω s : ℂ)‖
      ≤ ‖2 * sin z * ((Ic A Ω s - J0 A Ω * s : ℝ) : ℂ)‖ + ‖2 * cos z * (Is A Ω s : ℂ)‖ :=
        norm_sub_le _ _
    _ = 2 * ‖sin z‖ * |Ic A Ω s - J0 A Ω * s| + 2 * ‖cos z‖ * |Is A Ω s| := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    _ ≤ 2 * 4 * (4 * Real.pi / Ω) + 2 * 4 * (2 * Real.pi / Ω) := by gcongr
    _ = 48 * Real.pi / Ω := by ring

lemma psi_real (s x : ℝ) : (psi A Ω s x).im = 0 := by
  rw [psi, ← ofReal_cos, ← ofReal_sin]
  simp

lemma band_im {S : Finset ℝ} (h0 : (0 : ℝ) ∈ S) {σ : ℝ} (hσ4 : σ ≤ 1 / 4) {z : ℂ}
    (hz : z ∈ band S σ) : |z.im| ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := hz
  have h4 := dS_le_abs h0 z.re
  have h5 : |z.re| ≤ Real.pi := abs_le.mpr ⟨h2.le, h3.le⟩
  have h6 := Real.pi_le_four
  have h7 : |z.im| < σ * dS S z.re := h1
  have h8 : σ * dS S z.re ≤ 1 / 4 * Real.pi :=
    mul_le_mul hσ4 (h4.trans h5) (dS_nonneg _ _) (by norm_num)
  linarith

/-- `ε_k(0) = -2 cos k` lies in the sectors `|Im ω| ≤ |Re ω|` once `±π/2 ∈ S` and `σ ≤ 1/4`. -/
lemma sect {S : Finset ℝ} (h1 : Real.pi / 2 ∈ S) (h1' : -(Real.pi / 2) ∈ S) {σ : ℝ}
    (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) {z : ℂ} (hz : z ∈ band S σ) :
    |(eps A Ω 0 z).im| ≤ |(eps A Ω 0 z).re| := by
  have hpi := Real.pi_pos
  have h4 := Real.pi_le_four
  obtain ⟨hd, hr1, hr2⟩ := hz
  have hd : |z.im| < σ * dS S z.re := hd
  have e1 : (eps A Ω 0 z).re = -2 * (Real.cos z.re * Real.cosh z.im) := by
    rw [eps_zero]; simp [cos_re']
  have e2 : (eps A Ω 0 z).im = -2 * -(Real.sin z.re * Real.sinh z.im) := by
    rw [eps_zero]; simp [cos_im']
  rw [e1, e2]
  simp only [abs_mul, abs_neg, abs_two, abs_of_pos (Real.cosh_pos z.im)]
  have a1 := dS_le h1 z.re
  have a2 := dS_le h1' z.re
  rw [sub_neg_eq_add] at a2
  have a3 := abs_cos_ge (a := z.re) (abs_le.mpr ⟨hr1.le, hr2.le⟩)
  have a4 : σ * dS S z.re ≤ 2 / Real.pi * min |z.re - Real.pi / 2| |z.re + Real.pi / 2| := by
    have : σ ≤ 2 / Real.pi := by
      rw [le_div_iff₀ hpi]; nlinarith
    exact mul_le_mul this (le_min a1 a2) (dS_nonneg _ _) (by positivity)
  have a5 := abs_sinh_le z.im
  have a6 := Real.abs_sin_le_one z.re
  have a7 : |z.im| ≤ |Real.cos z.re| := by linarith
  have a8 : |Real.sinh z.im| ≤ |Real.cos z.re| * Real.cosh z.im :=
    a5.trans (mul_le_mul_of_nonneg_right a7 (Real.cosh_pos _).le)
  have a9 : |Real.sin z.re| * |Real.sinh z.im| ≤ |Real.sinh z.im| :=
    mul_le_of_le_one_left (abs_nonneg _) a6
  linarith

lemma im_ebar (z : ℂ) :
    (ebar A Ω z).im = 2 * J0 A Ω * (Real.sin z.re * Real.sinh z.im) := by
  have : (ebar A Ω z).im = -2 * J0 A Ω * (cos z).im := by simp [ebar]
  rw [this, cos_im']; ring

/-- `Im ε̄_k ≤ 0` on one half of each component once `0 ∈ S`. -/
lemma half {S : Finset ℝ} (h0 : (0 : ℝ) ∈ S) (σ : ℝ) :
    ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ s ∈ S, s ≤ x ∨ y ≤ s) → ∃ w : ℝ, (w = 1 ∨ w = -1) ∧
      ∀ z ∈ band S σ, x < z.re → z.re < y → w * z.im ≤ 0 → (ebar A Ω z).im ≤ 0 := by
  intro x _ y _ _ hc
  obtain ⟨q, hq, hsin⟩ : ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
      ∀ z ∈ band S σ, x < z.re → z.re < y → 0 ≤ q * Real.sin z.re := by
    rcases hc 0 h0 with h | h
    · refine ⟨1, Or.inl rfl, fun z hz h1 _ => ?_⟩
      rw [one_mul]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hz.2.2.le
    · refine ⟨-1, Or.inr rfl, fun z hz _ h2 => ?_⟩
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -z.re) (by linarith) (by linarith [hz.2.1])
      rw [Real.sin_neg] at this
      linarith
  have key : ∀ z : ℂ, (ebar A Ω z).im =
      2 * (q * J0 A Ω) * (q * Real.sin z.re) * Real.sinh z.im := by
    intro z; rw [im_ebar]; rcases hq with rfl | rfl <;> ring
  by_cases hJ : 0 ≤ q * J0 A Ω
  · refine ⟨1, Or.inl rfl, fun z hz h1 h2 hw => ?_⟩
    rw [key]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (hsin z hz h1 h2))
      (Real.sinh_nonpos_iff.mpr (by linarith))
  · refine ⟨-1, Or.inr rfl, fun z hz h1 h2 hw => ?_⟩
    rw [key]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (hsin z hz h1 h2)) (Real.sinh_nonneg_iff.mpr (by linarith))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Peierls band satisfies the hypotheses of Proposition 3(c) with `D = 48π/Ω`. -/
lemma band_peierls {S : Finset ℝ} (h0 : (0 : ℝ) ∈ S) (h1 : Real.pi / 2 ∈ S)
    (h1' : -(Real.pi / 2) ∈ S) {σ C r a : ℝ} (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) {Γ : ℂ → E}
    (hΓ : DifferentiableOn ℂ Γ (band S σ))
    (hn : ∀ z ∈ band S σ, dS S z.re ≤ 1 → ‖Γ z‖ ≤ C * dS S z.re ^ (r - 1))
    (hf : ∀ z ∈ band S σ, 1 ≤ dS S z.re → ‖Γ z‖ ≤ C * dS S z.re ^ (-1 - a))
    (hΩ : 0 < Ω) (t : ℝ) :
    Band S σ C r a Γ (eps A Ω 0) (ebar A Ω) (psi A Ω) t (48 * Real.pi / Ω) where
  diffΓ := hΓ
  near := hn
  far := hf
  diff0 := by
    rw [eps_zero]; exact (by fun_prop : Differentiable ℂ fun k => -2 * cos k).differentiableOn
  sect z hz := sect h1 h1' hσ hσ4 hz
  diffbar := (by unfold ebar; fun_prop : Differentiable ℂ (ebar A Ω)).differentiableOn
  half := half h0 σ
  diffψ s _ z _ := (hasDeriv_psi s z).differentiableAt.differentiableWithinAt
  real s _ x _ := psi_real s x
  deriv_le s _ z hz := norm_deriv_psi hΩ s (band_im h0 hσ4 hz)

end Band


/-! ## One rule for all times -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The driven integrand `g_u(ε_k(0)) e^{-i ∫_{s'}^s ε_k(v) dv} Γ(k)`. -/
noncomputable def drv (Γ : ℂ → E) (A Ω β u s s' : ℝ) (k : ℂ) : E :=
  (gu β u (eps A Ω 0 k) * exp (-I * ∫ v in s'..s, eps A Ω v k)) • Γ k

/-- **Proposition 3(c) for the Peierls band** `ε_k(s) = -2 cos(k - A sin Ωs)`. Let `S ⊆ [-π, π]`
    contain `0, ±π/2, ±π`, and let `Γ` satisfy Definition 1 on the sectors over `(-π, π) ∖ S` with
    opening `σ ≤ 1/4`. Then `O((1 + 1/Ω) log² (1/ε))` complex momenta approximate the driven
    family to `ε`, uniformly in `0 ≤ s' ≤ s ≤ t`, `0 ≤ u ≤ β`; the constant does not depend on
    `A`, `Ω`, `t` or `β`. -/
theorem peierls {S : Finset ℝ} (h0 : (0 : ℝ) ∈ S) (h1 : Real.pi / 2 ∈ S)
    (h1' : -(Real.pi / 2) ∈ S) (hπ : Real.pi ∈ S) (hπ' : -Real.pi ∈ S)
    (hS : ∀ x ∈ S, |x| ≤ Real.pi) {σ C r a : ℝ} (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ Γ : ℂ → E, DifferentiableOn ℂ Γ (band S σ) →
      (∀ z ∈ band S σ, dS S z.re ≤ 1 → ‖Γ z‖ ≤ C * dS S z.re ^ (r - 1)) →
      (∀ z ∈ band S σ, 1 ≤ dS S z.re → ‖Γ z‖ ≤ C * dS S z.re ^ (-1 - a)) →
      ∀ A Ω t : ℝ, 0 < Ω → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ l : List (ℂ × ℂ),
        (l.length : ℝ) ≤ K * (1 + 1 / Ω) * Real.log (1 / ε) ^ 2 ∧
        (∀ p ∈ l, p.1 ∈ band S σ) ∧ mass Γ l ≤ K * Real.log (1 / ε) ∧
        ∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s' → s' ≤ s → s ≤ t →
          IntervalIntegrable (fun k : ℝ => drv Γ A Ω β u s s' k) volume (-Real.pi) Real.pi ∧
          ‖(∫ k in (-Real.pi)..Real.pi, drv Γ A Ω β u s s' k) -
            ruleSum l (drv Γ A Ω β u s s')‖ ≤ ε := by
  have hpi := Real.pi_pos
  obtain ⟨K0, hK0, hq⟩ := quadrature (E := E) hπ hπ' hS hσ (by linarith) hC hr ha
  refine ⟨K0 * (1 + 48 * Real.pi), by positivity, fun Γ hΓ hn hf A Ω t hΩ ε hε hε2 => ?_⟩
  obtain ⟨l, l1, l2, l3, l4⟩ := hq Γ (eps A Ω 0) (ebar A Ω) (psi A Ω) t (48 * Real.pi / Ω)
    (by positivity) (band_peierls h0 h1 h1' hσ hσ4 hΓ hn hf hΩ t) ε hε hε2
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have he : ∀ β u s s' : ℝ,
      drv Γ A Ω β u s s' = kern Γ (eps A Ω 0) (ebar A Ω) (psi A Ω) β u s s' := by
    intro β u s s'; funext k; rw [drv, kern, int_eps]
  refine ⟨l, ?_, l2, ?_, fun β u s s' hu huβ hs' hss hst => ?_⟩
  · have hD : 1 + 48 * Real.pi / Ω ≤ (1 + 48 * Real.pi) * (1 + 1 / Ω) := by
      have e : 48 * Real.pi / Ω = 48 * Real.pi * (1 / Ω) := by ring
      have : 0 ≤ 1 / Ω := by positivity
      rw [e]; nlinarith
    calc (l.length : ℝ) ≤ K0 * (1 + 48 * Real.pi / Ω) * Real.log (1 / ε) ^ 2 := l1
      _ ≤ K0 * ((1 + 48 * Real.pi) * (1 + 1 / Ω)) * Real.log (1 / ε) ^ 2 := by gcongr
      _ = _ := by ring
  · refine l3.trans ?_
    have : K0 * Real.log (1 / ε) * 1 ≤ K0 * Real.log (1 / ε) * (1 + 48 * Real.pi) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · rw [he]
    exact l4 β u s s' hu huβ hs' hss hst

end ImpurityComplexity.Floquet.Peierls
