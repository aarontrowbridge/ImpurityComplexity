import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Analytic continuation from Taylor coefficients at the origin

Let `F = ∑ c_k z^k` be entire, `|c_k| ≤ Λ^k`, and `|F| ≤ 2` on the strip `-η ≤ Re z ≤ β + η` with
`η = 1/(2Λ)`. The strip is the image of the unit disk under the explicit map `strip`. The first
`N + 1` coefficients then determine `F(it)` to accuracy `δ`, through weights that depend on
`β, Λ, t, N` only, once `N ≥ 2κ log(16κ/δ)`.
-/

namespace ImpurityComplexity

open Complex Metric Set

/-! ### Taylor coefficients on the unit disk -/

/-- The `n`-th Taylor coefficient at `0`, as a Cauchy integral over `|ζ| = 1/6`. -/
noncomputable def coeff (n : ℕ) (f : ℂ → ℂ) : ℂ := (cauchyPowerSeries f 0 (1 / 6)).coeff n

section Coeff

variable {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))

include hf

lemma hasPowerSeries {R : ℝ} (h0 : 0 < R) (h1 : R < 1) :
    HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R) 0 (ENNReal.ofReal R) := by
  lift R to NNReal using h0.le
  rw [ENNReal.ofReal_coe_nnreal]
  exact (hf.mono (closedBall_subset_ball h1)).hasFPowerSeriesOnBall (by exact_mod_cast h0)

lemma coeff_eq {R : ℝ} (h0 : 0 < R) (h1 : R < 1) (n : ℕ) :
    coeff n f = (cauchyPowerSeries f 0 R).coeff n := by
  have := (hasPowerSeries hf (R := 1 / 6) (by norm_num) (by norm_num)).hasFPowerSeriesAt
    |>.eq_formalMultilinearSeries (hasPowerSeries hf h0 h1).hasFPowerSeriesAt
  rw [coeff, this]

/-- Cauchy's estimate. -/
lemma norm_coeff_le {R C : ℝ} (h0 : 0 < R) (h1 : R < 1) (hC : ∀ z, ‖z‖ = R → ‖f z‖ ≤ C) (n : ℕ) :
    ‖coeff n f‖ ≤ C / R ^ n := by
  rw [coeff_eq hf h0 h1, ← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  refine (norm_cauchyPowerSeries_le f 0 R n).trans ?_
  have h2 : ∫ θ : ℝ in (0)..2 * Real.pi, ‖f (circleMap 0 R θ)‖ ≤ C * (2 * Real.pi) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun θ => ‖f (circleMap 0 R θ)‖) (C := C) (fun θ _ => by
        rw [norm_norm]; exact hC _ (by simp [abs_of_pos h0]))
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h
    exact (le_abs_self _).trans h
  rw [abs_of_pos h0, inv_pow, div_eq_mul_inv]
  gcongr
  rw [inv_mul_le_iff₀ Real.two_pi_pos]; linarith

lemma hasSum_coeff {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun n => coeff n f * z ^ n) (f z) := by
  obtain ⟨R, h1, h2⟩ := exists_between hz
  have h0 : 0 < R := (norm_nonneg z).trans_lt h1
  have h := (hasPowerSeries hf h0 h2).hasSum (y := z) (by
    rw [Metric.eball_ofReal]; simpa using h1)
  rw [zero_add] at h
  convert h using 2 with n
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← coeff_eq hf h0 h2, smul_eq_mul, mul_comm]

lemma coeff_sub_smul (hg : DifferentiableOn ℂ g (ball 0 1)) (c : ℂ) (n : ℕ) :
    coeff n (fun z => f z - c * g z) = coeff n f - c * coeff n g := by
  have hint : ∀ {u : ℂ → ℂ}, DifferentiableOn ℂ u (ball 0 1) →
      CircleIntegrable (fun z => (1 / (z - 0)) ^ n • (z - 0)⁻¹ • u z) 0 (1 / 6) := by
    intro u hu
    refine ContinuousOn.circleIntegrable (by norm_num) ?_
    have hz : ∀ z ∈ sphere (0 : ℂ) (1 / 6), z - 0 ≠ 0 := by
      intro z hz h
      rw [sub_zero] at h; rw [h] at hz; norm_num at hz
    have hu' : ContinuousOn u (sphere 0 (1 / 6)) :=
      hu.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
    have hi : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (sphere 0 (1 / 6)) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hz
    exact ((hi.pow n).smul (hi.smul hu')).congr fun z _ => by simp [one_div]
  have hap : ∀ u : ℂ → ℂ, coeff n u = (2 * Real.pi * I : ℂ)⁻¹ •
      ∮ z in C(0, 1 / 6), (1 / (z - 0)) ^ n • (z - 0)⁻¹ • u z := fun u =>
    cauchyPowerSeries_apply u 0 (1 / 6) n 1
  have hint2 : CircleIntegrable (fun z => c * ((1 / (z - 0)) ^ n • (z - 0)⁻¹ • g z)) 0 (1 / 6) := by
    have h := hint (hg.const_mul c)
    have e : (fun z => (1 / (z - 0)) ^ n • (z - 0)⁻¹ • (c * g z)) =
        fun z => c * ((1 / (z - 0)) ^ n • (z - 0)⁻¹ • g z) := by
      ext z; simp only [smul_eq_mul]; ring
    rwa [e] at h
  rw [hap, hap, hap, mul_smul_comm, ← circleIntegral.integral_const_mul, ← smul_sub,
    ← circleIntegral.integral_sub (hint hf) hint2]
  congr 2; ext z; simp only [smul_eq_mul]; ring

end Coeff

/-- A function that is `O(ζ^{N+1})` has no coefficients up to order `N`. -/
lemma coeff_eq_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {C r : ℝ} {N : ℕ}
    (hr : 0 < r) (hr1 : r < 1) (hC : 0 ≤ C) (h : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ C * ‖z‖ ^ (N + 1)) {n : ℕ}
    (hn : n ≤ N) : coeff n f = 0 := by
  by_contra hne
  have hpos : 0 < ‖coeff n f‖ := norm_pos_iff.mpr hne
  set R := min r (‖coeff n f‖ / (2 * (C + 1))) with hR
  have hR0 : 0 < R := lt_min hr (by positivity)
  have hRr : R ≤ r := min_le_left _ _
  have h1 := norm_coeff_le hf hR0 (hRr.trans_lt hr1) (C := C * R ^ (N + 1))
    (fun z hz => by rw [← hz]; exact h z (hz.le.trans hRr)) n
  have h2 : C * R ^ (N + 1) / R ^ n ≤ C * R := by
    rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hR0.le (hRr.trans hr1.le) (Nat.succ_le_succ hn)) hC
  have h3 : C * R ≤ (C + 1) * (‖coeff n f‖ / (2 * (C + 1))) := by
    gcongr
    · linarith
    · exact min_le_right _ _
  have h4 : (C + 1) * (‖coeff n f‖ / (2 * (C + 1))) = ‖coeff n f‖ / 2 := by field_simp
  linarith

/-! ### The disk and the strip -/

/-- Conformal map from the unit disk to the strip `-bϑ/π < Re z < b - bϑ/π` with `0 ↦ 0`. -/
noncomputable def strip (b ϑ : ℝ) (ζ : ℂ) : ℂ :=
  (b / (Real.pi * I)) * (log (1 - exp (-(2 * ϑ : ℝ) * I) * ζ) - log (1 - ζ))

section Strip

variable {b ϑ : ℝ}

lemma norm_phase (x : ℝ) : ‖exp (-(x : ℂ) * I)‖ = 1 := by
  have := Complex.norm_exp_ofReal_mul_I (-x); simpa using this

lemma one_sub_mem {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ slitPlane := by
  left
  have := (abs_le.mp (Complex.abs_re_le_norm w)).2
  simp only [sub_re, one_re]; linarith

lemma norm_phase_mul (x : ℝ) (ζ : ℂ) : ‖exp (-(x : ℂ) * I) * ζ‖ = ‖ζ‖ := by
  rw [norm_mul, norm_phase, one_mul]

lemma hasDerivAt_strip {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasDerivAt (strip b ϑ) ((b / (Real.pi * I)) *
      (-exp (-(2 * ϑ : ℝ) * I) / (1 - exp (-(2 * ϑ : ℝ) * I) * ζ) - -1 / (1 - ζ))) ζ := by
  set q := exp (-(2 * ϑ : ℝ) * I) with hq
  have h1 : HasDerivAt (fun ζ : ℂ => 1 - q * ζ) (-q) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul q).const_sub 1
  have h2 : HasDerivAt (fun ζ : ℂ => 1 - ζ) (-1) ζ := by
    simpa using (hasDerivAt_id ζ).const_sub 1
  exact ((h1.clog (one_sub_mem (by rwa [hq, norm_phase_mul]))).sub
    (h2.clog (one_sub_mem hζ))).const_mul _

lemma differentiableOn_strip : DifferentiableOn ℂ (strip b ϑ) (ball 0 1) := fun ζ hζ =>
  (hasDerivAt_strip (by simpa using hζ)).differentiableAt.differentiableWithinAt

/-- The disk is mapped into the strip. -/
lemma strip_re_mem (hb : 0 < b) (h0 : 0 < ϑ) (h1 : ϑ ≤ Real.pi / 2) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    -(b * ϑ / Real.pi) ≤ (strip b ϑ ζ).re ∧ (strip b ϑ ζ).re ≤ b - b * ϑ / Real.pi := by
  set q := exp (-(2 * ϑ : ℝ) * I) with hq
  set u := 1 - q * ζ with hu
  set v := 1 - ζ with hv
  have hus : u ∈ slitPlane := one_sub_mem (by rwa [hq, norm_phase_mul])
  have hvs : v ∈ slitPlane := one_sub_mem hζ
  have hu0 := slitPlane_ne_zero hus
  have hv0 := slitPlane_ne_zero hvs
  have hpi := Real.pi_pos
  have hre : (strip b ϑ ζ).re = b / Real.pi * (arg u - arg v) := by
    have : strip b ϑ ζ = ((b / Real.pi : ℝ) : ℂ) * (-I * (log u - log v)) := by
      rw [strip, ← hq, div_mul_eq_div_div, Complex.div_I]; push_cast; ring
    rw [this, re_ofReal_mul]; simp [log_im]
  have hre1 : ∀ w : ℂ, ‖w‖ < 1 → 0 < (1 - w).re := fun w hw => by
    have := (abs_le.mp (Complex.abs_re_le_norm w)).2
    rw [sub_re, one_re]; linarith
  have hau : -(Real.pi / 2) < arg u ∧ arg u < Real.pi / 2 := abs_lt.mp
    (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre1 _ (by rwa [hq, norm_phase_mul]))))
  have hav : -(Real.pi / 2) < arg v ∧ arg v < Real.pi / 2 := abs_lt.mp
    (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre1 _ hζ)))
  -- `sin (arg u - arg v + ϑ) > 0`
  have hsin : 0 < Real.sin (arg u - arg v + ϑ) := by
    have hqre : q.re = Real.cos ϑ ^ 2 - Real.sin ϑ ^ 2 := by
      rw [hq, exp_re]; simp [Real.cos_two_mul, Real.cos_sq']; ring
    have hqim : q.im = -(2 * Real.sin ϑ * Real.cos ϑ) := by
      rw [hq, exp_im]; simp [Real.sin_two_mul]
    have hs : 0 < Real.sin ϑ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hsc := Real.sin_sq_add_cos_sq ϑ
    have hz2 : ζ.re ^ 2 + ζ.im ^ 2 < 1 := by
      have := Complex.sq_norm ζ
      rw [normSq_apply] at this
      nlinarith [norm_nonneg ζ]
    have hU : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hV : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have e : Real.sin (arg u - arg v + ϑ) =
        Real.sin ϑ * (1 - (ζ.re ^ 2 + ζ.im ^ 2)) / (‖u‖ * ‖v‖) := by
      rw [Real.sin_add, Real.sin_sub, Real.cos_sub, sin_arg, sin_arg, cos_arg hu0, cos_arg hv0]
      have hure : u.re = 1 - (q.re * ζ.re - q.im * ζ.im) := by simp [hu]
      have huim : u.im = -(q.re * ζ.im + q.im * ζ.re) := by simp [hu]
      have hvre : v.re = 1 - ζ.re := by simp [hv]
      have hvim : v.im = -ζ.im := by simp [hv]
      rw [hure, huim, hvre, hvim, hqre, hqim]
      field_simp
      have hc2 : Real.cos ϑ ^ 2 = 1 - Real.sin ϑ ^ 2 := by linarith
      have hc3 : Real.cos ϑ ^ 3 = Real.cos ϑ * (1 - Real.sin ϑ ^ 2) := by rw [← hc2]; ring
      ring_nf
      simp only [hc2, hc3]
      ring
    rw [e]
    have : 0 < 1 - (ζ.re ^ 2 + ζ.im ^ 2) := by linarith
    positivity
  have key : 0 < arg u - arg v + ϑ ∧ arg u - arg v + ϑ < Real.pi := by
    constructor
    · by_contra h
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := arg u - arg v + ϑ) (by linarith)
        (by linarith [hau.1, hav.2])
      linarith
    · by_contra h
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := arg u - arg v + ϑ - 2 * Real.pi)
        (by linarith [hau.2, hav.1]) (by linarith)
      rw [Real.sin_sub_two_pi] at this
      linarith
  have hbp : 0 < b / Real.pi := by positivity
  rw [hre]
  have e1 : b * ϑ / Real.pi = b / Real.pi * ϑ := by ring
  have e2 : b - b / Real.pi * ϑ = b / Real.pi * (Real.pi - ϑ) := by field_simp
  rw [e1, e2, ← mul_neg]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith [key.1]) hbp.le,
    mul_le_mul_of_nonneg_left (by linarith [key.2]) hbp.le⟩

/-- Near the origin the map is Lipschitz. -/
lemma norm_strip_le (hb : 0 < b) (h0 : 0 < ϑ) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 6) :
    ‖strip b ϑ ζ‖ ≤ 6 * (b * ϑ / Real.pi) * ‖ζ‖ := by
  set q := exp (-(2 * ϑ : ℝ) * I) with hq
  have hpi := Real.pi_pos
  have hq1 : ‖1 - q‖ ≤ 2 * ϑ := by
    have h1 : ‖1 - q‖ ^ 2 = (2 * Real.sin ϑ) ^ 2 := by
      have hre : q.re = 1 - 2 * Real.sin ϑ ^ 2 := by
        rw [hq, exp_re]; simp [Real.cos_two_mul, Real.cos_sq']; ring
      have him : q.im = -(2 * Real.sin ϑ * Real.cos ϑ) := by
        rw [hq, exp_im]; simp [Real.sin_two_mul]
      rw [Complex.sq_norm, normSq_apply]
      simp only [sub_re, sub_im, one_re, one_im, hre, him]
      nlinarith [Real.sin_sq_add_cos_sq ϑ, sq_nonneg (Real.sin ϑ),
        congrArg (fun x => Real.sin ϑ ^ 2 * x) (Real.sin_sq_add_cos_sq ϑ)]
    have h2 : |Real.sin ϑ| ≤ ϑ := (Real.abs_sin_le_abs (x := ϑ)).trans (abs_of_pos h0).le
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [h1]
    nlinarith [_root_.sq_abs (Real.sin ϑ), abs_nonneg (Real.sin ϑ)]
  have hd : ∀ z ∈ closedBall (0 : ℂ) (1 / 6), ‖deriv (strip b ϑ) z‖ ≤ 6 * (b * ϑ / Real.pi) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 6 := by simpa using hz
    have hz1 : ‖z‖ < 1 := by linarith
    have hb1 : ∀ w : ℂ, ‖w‖ ≤ 1 / 6 → 5 / 6 ≤ ‖1 - w‖ := by
      intro w hw
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one] at this; linarith
    have hu := hb1 (q * z) (by rwa [hq, norm_phase_mul])
    have hv := hb1 z hz'
    have hu0 : 1 - q * z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hv0 : 1 - z ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [(hasDerivAt_strip hz1).deriv, ← hq]
    have e : -q / (1 - q * z) - -1 / (1 - z) = (1 - q) / ((1 - q * z) * (1 - z)) := by
      field_simp; ring
    have hbn : ‖(b : ℂ) / (Real.pi * I)‖ = b / Real.pi := by
      rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hpi.le]
    rw [e, norm_mul, hbn, norm_div, norm_mul]
    have h3 : (25 / 36 : ℝ) ≤ ‖1 - q * z‖ * ‖1 - z‖ := by nlinarith
    have h4 : ‖1 - q‖ / (‖1 - q * z‖ * ‖1 - z‖) ≤ 6 * ϑ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc b / Real.pi * (‖1 - q‖ / (‖1 - q * z‖ * ‖1 - z‖)) ≤ b / Real.pi * (6 * ϑ) := by gcongr
      _ = _ := by ring
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := strip b ϑ)
    (s := closedBall (0 : ℂ) (1 / 6)) (x := 0) (y := ζ)
    (fun z hz => (hasDerivAt_strip (by
      have : ‖z‖ ≤ 1 / 6 := by simpa using hz
      linarith)).differentiableAt) hd (convex_closedBall _ _) (by simp) (by simpa using hζ)
  simpa [strip] using h

/-- The preimage of `it`. -/
noncomputable def point (b ϑ t : ℝ) : ℂ :=
  ((Real.exp (-(Real.pi * t / b)) : ℝ) - 1) /
    ((Real.exp (-(Real.pi * t / b)) : ℝ) - exp (-(2 * ϑ : ℝ) * I))

/-- `κ(t) = 1 + sinh²(πt/2b) / sin² ϑ`. -/
noncomputable def kappa (b ϑ t : ℝ) : ℝ :=
  1 + Real.sinh (Real.pi * t / (2 * b)) ^ 2 / Real.sin ϑ ^ 2

lemma one_le_kappa (t : ℝ) : 1 ≤ kappa b ϑ t := by
  unfold kappa; have : 0 ≤ Real.sinh (Real.pi * t / (2 * b)) ^ 2 / Real.sin ϑ ^ 2 := by positivity
  linarith

lemma point_spec (hb : 0 < b) (h0 : 0 < ϑ) (h1 : ϑ ≤ Real.pi / 2) (t : ℝ) :
    ‖point b ϑ t‖ ^ 2 = 1 - 1 / kappa b ϑ t ∧ strip b ϑ (point b ϑ t) = I * t := by
  set q := exp (-(2 * ϑ : ℝ) * I) with hq
  set r := Real.exp (-(Real.pi * t / b)) with hr
  have hpi := Real.pi_pos
  have hr0 : 0 < r := Real.exp_pos _
  have hs : 0 < Real.sin ϑ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hre : q.re = 1 - 2 * Real.sin ϑ ^ 2 := by
    rw [hq, exp_re]; simp [Real.cos_two_mul, Real.cos_sq']; ring
  have him : q.im = -(2 * Real.sin ϑ * Real.cos ϑ) := by
    rw [hq, exp_im]; simp [Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq ϑ
  have hD : ‖(r : ℂ) - q‖ ^ 2 = (r - 1) ^ 2 + 4 * r * Real.sin ϑ ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, hre, him]
    have hc2 : Real.cos ϑ ^ 2 = 1 - Real.sin ϑ ^ 2 := by linarith
    ring_nf; rw [hc2]; ring
  have hDpos : 0 < (r - 1) ^ 2 + 4 * r * Real.sin ϑ ^ 2 := by positivity
  have hne : (r : ℂ) - q ≠ 0 := by
    intro h; rw [h] at hD; simp at hD; linarith
  have hsinh : 4 * r * Real.sinh (Real.pi * t / (2 * b)) ^ 2 = (r - 1) ^ 2 := by
    have e : r = Real.exp (-(Real.pi * t / (2 * b))) ^ 2 := by
      rw [hr, ← Real.exp_natCast_mul]; congr 1; push_cast; field_simp
    rw [Real.sinh_eq, e]
    have h2 : Real.exp (-(Real.pi * t / (2 * b))) * Real.exp (Real.pi * t / (2 * b)) = 1 := by
      rw [← Real.exp_add]; simp
    set x := Real.exp (-(Real.pi * t / (2 * b)))
    set y := Real.exp (Real.pi * t / (2 * b))
    have : 4 * x ^ 2 * ((y - x) / 2) ^ 2 = (x * y - x ^ 2) ^ 2 := by ring
    rw [this, h2]; ring
  have hnorm : ‖point b ϑ t‖ ^ 2 = 1 - 1 / kappa b ϑ t := by
    have hk : kappa b ϑ t = ((r - 1) ^ 2 + 4 * r * Real.sin ϑ ^ 2) / (4 * r * Real.sin ϑ ^ 2) := by
      rw [kappa, ← hsinh]; field_simp; ring
    have hn : ‖(r : ℂ) - 1‖ ^ 2 = (r - 1) ^ 2 := by
      rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, _root_.sq_abs]
    rw [point, ← hq, ← hr, norm_div, div_pow, hD, hn, hk]
    field_simp
    ring
  refine ⟨hnorm, ?_⟩
  have hlt : ‖point b ϑ t‖ < 1 := by
    have : 0 < 1 / kappa b ϑ t := by have := one_le_kappa (b := b) (ϑ := ϑ) t; positivity
    nlinarith [norm_nonneg (point b ϑ t)]
  have e : 1 - q * point b ϑ t = r * (1 - point b ϑ t) := by
    rw [point, ← hq, ← hr]; field_simp; ring
  rw [strip, ← hq, e, log_ofReal_mul hr0 (slitPlane_ne_zero (one_sub_mem hlt)), hr, Real.log_exp,
    add_sub_cancel_right, div_mul_eq_div_div, Complex.div_I]
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  push_cast; field_simp

end Strip

/-! ### The continuation -/

/-- Weight of the `k`-th Taylor coefficient. It depends on `b, ϑ, t` and the order `N` only. -/
noncomputable def weight (b ϑ t : ℝ) (N k : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), coeff n (fun ζ => strip b ϑ ζ ^ k) * point b ϑ t ^ n

/-- **Continuation from noisy Taylor coefficients.** -/
theorem continuation {β Λ : ℝ} (hβ : 0 ≤ β) (hΛ : 0 < Λ) {F : ℂ → ℂ} {c : ℕ → ℂ}
    (hc : ∀ k, ‖c k‖ ≤ Λ ^ k) (hF : ∀ z, HasSum (fun k => c k * z ^ k) (F z))
    (hd : Differentiable ℂ F)
    (hB : ∀ z : ℂ, -(1 / (2 * Λ)) ≤ z.re → z.re ≤ β + 1 / (2 * Λ) → ‖F z‖ ≤ 2)
    {b ϑ : ℝ} (hbdef : b = β + 1 / Λ) (hϑ : ϑ = Real.pi / (2 * Λ * b)) (t : ℝ) {δ ε : ℝ}
    (hδ : 0 < δ) {N : ℕ} (hN : 2 * kappa b ϑ t * Real.log (16 * kappa b ϑ t / δ) ≤ N)
    {c' : ℕ → ℂ} (hc' : ∀ k ≤ N, ‖c' k - c k‖ ≤ ε * Λ ^ k) (hε : ε * 6 ^ (N + 1) ≤ δ / 2) :
    ‖F (I * t) - ∑ k ∈ Finset.range (N + 1), weight b ϑ t N k * c' k‖ ≤ δ := by
  have hpi := Real.pi_pos
  have hb : 0 < b := by rw [hbdef]; positivity
  have hη : b * ϑ / Real.pi = 1 / (2 * Λ) := by rw [hϑ]; field_simp
  have h0 : 0 < ϑ := by rw [hϑ]; positivity
  have hΛb : 1 ≤ Λ * b := by
    rw [hbdef, mul_add, mul_one_div_cancel hΛ.ne']; nlinarith [mul_nonneg hΛ.le hβ]
  have h1 : ϑ ≤ Real.pi / 2 := by
    rw [hϑ, mul_assoc]
    gcongr
    linarith
  set g := strip b ϑ with hg
  set p := point b ϑ t with hp
  set κ := kappa b ϑ t with hκ
  have hκ1 : 1 ≤ κ := one_le_kappa t
  obtain ⟨hp2, hpt⟩ := point_spec hb h0 h1 t
  rw [← hp] at hp2 hpt
  have hgd : DifferentiableOn ℂ g (ball 0 1) := differentiableOn_strip
  have hgk : ∀ k, DifferentiableOn ℂ (fun ζ => g ζ ^ k) (ball 0 1) := fun k => hgd.pow k
  have hGd : DifferentiableOn ℂ (fun ζ => F (g ζ)) (ball 0 1) := hd.comp_differentiableOn hgd
  have hG2 : ∀ ζ, ‖ζ‖ < 1 → ‖F (g ζ)‖ ≤ 2 := by
    intro ζ hζ
    obtain ⟨h2, h3⟩ := strip_re_mem hb h0 h1 hζ
    rw [hη] at h2 h3
    refine hB _ h2 (h3.trans (le_of_eq ?_))
    rw [hbdef]; field_simp; ring
  -- the coefficients of `F ∘ g` are bounded by 2
  have hφ : ∀ n, ‖coeff n (fun ζ => F (g ζ))‖ ≤ 2 := by
    intro n
    have h2 : Filter.Tendsto (fun R : ℝ => 2 / R ^ n) (nhdsWithin 1 (Iio 1)) (nhds (2 / 1 ^ n)) := by
      have : ContinuousAt (fun R : ℝ => 2 / R ^ n) 1 :=
        continuousAt_const.div (continuousAt_id.pow n) (by change (1 : ℝ) ^ n ≠ 0; simp)
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    rw [one_pow, div_one] at h2
    refine ge_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with R hR
    exact norm_coeff_le hGd hR.1 hR.2 (fun z hz => hG2 z (hz ▸ hR.2)) n
  -- they are linear combinations of the `c k`
  have hφc : ∀ n ≤ N, coeff n (fun ζ => F (g ζ)) =
      ∑ k ∈ Finset.range (N + 1), c k * coeff n (fun ζ => g ζ ^ k) := by
    intro n hn
    have hdiff : ∀ s : Finset ℕ, DifferentiableOn ℂ
        (fun ζ => F (g ζ) - ∑ k ∈ s, c k * g ζ ^ k) (ball 0 1) := fun s =>
      hGd.sub (DifferentiableOn.fun_sum fun k _ => (hgk k).const_mul (c k))
    have hlin : ∀ s : Finset ℕ, coeff n (fun ζ => F (g ζ) - ∑ k ∈ s, c k * g ζ ^ k) =
        coeff n (fun ζ => F (g ζ)) - ∑ k ∈ s, c k * coeff n (fun ζ => g ζ ^ k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        have := coeff_sub_smul (hdiff s) (hgk i) (c i) n
        rw [Finset.sum_insert hi, add_comm, ← sub_sub, ← ih, ← this]
        congr 1; ext ζ; rw [Finset.sum_insert hi]; ring
    rw [← sub_eq_zero, ← hlin]
    refine coeff_eq_zero (hdiff _) (r := 1 / 6) (C := 2 * 3 ^ (N + 1)) (N := N) (by norm_num)
      (by norm_num) (by positivity) (fun ζ hζ => ?_) hn
    have hgs : Λ * ‖g ζ‖ ≤ 3 * ‖ζ‖ := by
      have := norm_strip_le hb h0 hζ
      rw [hη] at this
      calc Λ * ‖g ζ‖ ≤ Λ * (6 * (1 / (2 * Λ)) * ‖ζ‖) := by gcongr
        _ = 3 * ‖ζ‖ := by field_simp; ring
    have hx : Λ * ‖g ζ‖ ≤ 1 / 2 := by linarith
    have hx0 : 0 ≤ Λ * ‖g ζ‖ := by positivity
    have hs := (hasSum_nat_add_iff' (N + 1)).mpr (hF (g ζ))
    have hgeo : HasSum (fun m : ℕ => (Λ * ‖g ζ‖) ^ (N + 1) * (Λ * ‖g ζ‖) ^ m)
        ((Λ * ‖g ζ‖) ^ (N + 1) * (1 - Λ * ‖g ζ‖)⁻¹) :=
      (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left _
    have h2 := tsum_of_norm_bounded hgeo (f := fun m => c (m + (N + 1)) * g ζ ^ (m + (N + 1)))
      (fun m => by
        rw [norm_mul, norm_pow, ← pow_add, add_comm (N + 1) m, mul_pow]
        gcongr; exact hc _)
    rw [hs.tsum_eq] at h2
    refine h2.trans ?_
    have h3 : (1 - Λ * ‖g ζ‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc (Λ * ‖g ζ‖) ^ (N + 1) * (1 - Λ * ‖g ζ‖)⁻¹ ≤ (3 * ‖ζ‖) ^ (N + 1) * 2 :=
          mul_le_mul (by gcongr) h3 (inv_nonneg.mpr (by linarith)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  -- truncation
  have hκ0 : 0 < κ := by linarith
  have hplt : ‖p‖ ≤ 1 - 1 / (2 * κ) := by
    have h2 : 0 ≤ 1 - 1 / (2 * κ) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    refine abs_le_of_sq_le_sq' ?_ h2 |>.2
    rw [hp2]
    have : (1 - 1 / (2 * κ)) ^ 2 = 1 - 1 / κ + (1 / (2 * κ)) ^ 2 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg (1 / (2 * κ))]
  have hp1 : ‖p‖ < 1 := by
    have : 0 < 1 / (2 * κ) := by positivity
    linarith
  have htail : ‖F (I * t) - ∑ n ∈ Finset.range (N + 1), coeff n (fun ζ => F (g ζ)) * p ^ n‖
      ≤ δ / 4 := by
    have hs := (hasSum_nat_add_iff' (N + 1)).mpr (hasSum_coeff hGd hp1)
    simp only [show g p = I * t from hpt] at hs
    have hgeo : HasSum (fun m : ℕ => 2 * ‖p‖ ^ (N + 1) * ‖p‖ ^ m)
        (2 * ‖p‖ ^ (N + 1) * (1 - ‖p‖)⁻¹) :=
      (hasSum_geometric_of_lt_one (norm_nonneg _) hp1).mul_left _
    have h2 := tsum_of_norm_bounded hgeo
      (f := fun m => coeff (m + (N + 1)) (fun ζ => F (g ζ)) * p ^ (m + (N + 1)))
      (fun m => by
        rw [norm_mul, norm_pow, pow_add, mul_assoc, mul_comm (‖p‖ ^ (N + 1))]
        gcongr; exact hφ _)
    rw [hs.tsum_eq] at h2
    refine h2.trans ?_
    have h3 : (1 - ‖p‖)⁻¹ ≤ 2 * κ := by
      rw [inv_le_comm₀ (by linarith) (by positivity), ← one_div]; linarith
    have h4 : ‖p‖ ^ (N + 1) ≤ δ / (16 * κ) := by
      have h5 : ‖p‖ ≤ Real.exp (-(1 / (2 * κ))) := by
        have := Real.add_one_le_exp (-(1 / (2 * κ))); linarith
      calc ‖p‖ ^ (N + 1) ≤ Real.exp (-(1 / (2 * κ))) ^ (N + 1) := by gcongr
        _ = Real.exp (-((N + 1 : ℕ) / (2 * κ))) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (16 * κ / δ)) := by
          gcongr
          rw [le_div_iff₀ (by positivity)]
          push_cast; linarith
        _ = δ / (16 * κ) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc 2 * ‖p‖ ^ (N + 1) * (1 - ‖p‖)⁻¹ ≤ 2 * (δ / (16 * κ)) * (2 * κ) :=
          mul_le_mul (by gcongr) h3 (inv_nonneg.mpr (by linarith)) (by positivity)
      _ = δ / 4 := by field_simp; ring
  -- noise
  have hexact : ∑ n ∈ Finset.range (N + 1), coeff n (fun ζ => F (g ζ)) * p ^ n =
      ∑ k ∈ Finset.range (N + 1), weight b ϑ t N k * c k := by
    have : ∀ n ∈ Finset.range (N + 1), coeff n (fun ζ => F (g ζ)) * p ^ n =
        ∑ k ∈ Finset.range (N + 1), coeff n (fun ζ => g ζ ^ k) * p ^ n * c k := by
      intro n hn
      rw [hφc n (by simpa [Nat.lt_succ_iff] using hn), Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [weight, Finset.sum_mul]
  have hε0 : 0 ≤ ε := by simpa using (norm_nonneg _).trans (hc' 0 (Nat.zero_le _))
  have hw : ∀ k, ‖weight b ϑ t N k‖ ≤ (1 / (2 * Λ)) ^ k * (6 ^ (N + 1) / 5) := by
    intro k
    have h2 : ∀ n, ‖coeff n (fun ζ => g ζ ^ k) * p ^ n‖ ≤ (1 / (2 * Λ)) ^ k * 6 ^ n := by
      intro n
      have h3 := norm_coeff_le (hgk k) (R := 1 / 6) (C := (1 / (2 * Λ)) ^ k) (by norm_num)
        (by norm_num) (fun z hz => by
          rw [norm_pow]
          have := norm_strip_le hb h0 hz.le
          rw [hη, hz] at this
          gcongr; linarith) n
      rw [norm_mul, norm_pow]
      calc _ ≤ (1 / (2 * Λ)) ^ k / (1 / 6) ^ n * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hp1.le
        _ = _ := by rw [mul_one, one_div (6 : ℝ), inv_pow, div_inv_eq_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => h2 n).trans ?_)
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
    gcongr
    · linarith
    · norm_num
  have hnoise : ‖∑ k ∈ Finset.range (N + 1), weight b ϑ t N k * (c' k - c k)‖ ≤ δ / 2 := by
    have h2 : ∀ k ∈ Finset.range (N + 1), ‖weight b ϑ t N k * (c' k - c k)‖ ≤
        ε * (6 ^ (N + 1) / 5) * (1 / 2) ^ k := by
      intro k hk
      rw [norm_mul]
      calc _ ≤ (1 / (2 * Λ)) ^ k * (6 ^ (N + 1) / 5) * (ε * Λ ^ k) := by
            gcongr
            · exact hw k
            · exact hc' k (by simpa [Nat.lt_succ_iff] using hk)
        _ = ε * (6 ^ (N + 1) / 5) * (1 / (2 * Λ) * Λ) ^ k := by rw [mul_pow]; ring
        _ = _ := by rw [show 1 / (2 * Λ) * Λ = 1 / 2 by field_simp]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h2).trans ?_)
    rw [← Finset.mul_sum]
    have h3 : ∑ k ∈ Finset.range (N + 1), ((1 : ℝ) / 2) ^ k ≤ 2 := sum_geometric_two_le _
    calc _ ≤ ε * (6 ^ (N + 1) / 5) * 2 := by gcongr
      _ ≤ ε * 6 ^ (N + 1) := by
        have : 0 ≤ ε * 6 ^ (N + 1) := by positivity
        linarith
      _ ≤ δ / 2 := hε
  have e : F (I * t) - ∑ k ∈ Finset.range (N + 1), weight b ϑ t N k * c' k =
      (F (I * t) - ∑ n ∈ Finset.range (N + 1), coeff n (fun ζ => F (g ζ)) * p ^ n) -
        ∑ k ∈ Finset.range (N + 1), weight b ϑ t N k * (c' k - c k) := by
    rw [hexact]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

/-- `κ(t) ≤ 1 + 6(Λt)²` for `|t| ≤ b = β + 1/Λ`. -/
theorem kappa_le {β Λ : ℝ} (hβ : 0 ≤ β) (hΛ : 0 < Λ) {b ϑ : ℝ} (hbdef : b = β + 1 / Λ)
    (hϑ : ϑ = Real.pi / (2 * Λ * b)) {t : ℝ} (ht : |t| ≤ b) :
    kappa b ϑ t ≤ 1 + 6 * (Λ * t) ^ 2 := by
  have hpi := Real.pi_pos
  have hb : 0 < b := by rw [hbdef]; positivity
  have hΛb : 1 ≤ Λ * b := by
    rw [hbdef, mul_add, mul_one_div_cancel hΛ.ne']; nlinarith [mul_nonneg hΛ.le hβ]
  have h0 : 0 < ϑ := by rw [hϑ]; positivity
  have h1 : ϑ ≤ Real.pi / 2 := by
    rw [hϑ, mul_assoc]
    gcongr
    linarith
  have hs : 1 / (Λ * b) ≤ Real.sin ϑ := by
    have := Real.mul_le_sin h0.le h1
    have e : 2 / Real.pi * ϑ = 1 / (Λ * b) := by rw [hϑ]; field_simp
    rwa [e] at this
  -- `sinh` is convex on `[0, ∞)`
  have hsinh : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.sinh (Real.pi / 2 * s) ≤ s * (12 / 5) := by
    intro s hs0 hs1
    have hconv : ConvexOn ℝ (Ici 0) Real.sinh := by
      refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn
        Real.differentiable_sinh.differentiableOn ?_
      rw [Real.deriv_sinh, interior_Ici]
      intro x hx y hy hxy
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_pos (mem_Ioi.mp hx), abs_of_pos (mem_Ioi.mp hy)]; exact hxy)
    have h2 := hconv.2 (show (0 : ℝ) ∈ Ici (0 : ℝ) from mem_Ici.mpr le_rfl)
      (show Real.pi / 2 ∈ Ici (0 : ℝ) from mem_Ici.mpr (by positivity))
      (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
    simp only [smul_eq_mul, mul_zero, Real.sinh_zero, zero_add] at h2
    have h3 : Real.sinh (Real.pi / 2) ≤ 12 / 5 := by
      have h4 : Real.pi / 2 ≤ 8 / 5 := by have := Real.pi_lt_d2; linarith
      have h5 : Real.exp (8 / 5) ≤ 496 / 100 := by
        have h6 : Real.exp (8 / 5) ^ 5 = Real.exp 1 ^ 8 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
        have h7 : Real.exp 1 ^ 8 ≤ 2.7182818286 ^ 8 := by gcongr; exact Real.exp_one_lt_d9.le
        by_contra h; push Not at h
        have h8 : (496 / 100 : ℝ) ^ 5 < Real.exp (8 / 5) ^ 5 := by gcongr
        rw [h6] at h8; norm_num at h7 h8; linarith
      have h9 : (1 / 5 : ℝ) ≤ Real.exp (-(8 / 5)) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
      calc Real.sinh (Real.pi / 2) ≤ Real.sinh (8 / 5) := Real.sinh_le_sinh.mpr h4
        _ ≤ 12 / 5 := by rw [Real.sinh_eq]; linarith
    rw [mul_comm]; nlinarith
  have hsq : Real.sinh (Real.pi * t / (2 * b)) ^ 2 ≤ (|t| / b * (12 / 5)) ^ 2 := by
    have e : Real.sinh (Real.pi * t / (2 * b)) ^ 2 = Real.sinh (Real.pi / 2 * (|t| / b)) ^ 2 := by
      have : Real.pi / 2 * (|t| / b) = |Real.pi * t / (2 * b)| := by
        rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by positivity : 0 < 2 * b)]
        field_simp
      rw [this, ← Real.abs_sinh, _root_.sq_abs]
    rw [e]
    have h2 : 0 ≤ Real.sinh (Real.pi / 2 * (|t| / b)) := Real.sinh_nonneg_iff.mpr (by positivity)
    gcongr
    exact hsinh _ (by positivity) ((div_le_one hb).mpr ht)
  have hsp : 0 < 1 / (Λ * b) := by positivity
  rw [kappa]
  have : Real.sinh (Real.pi * t / (2 * b)) ^ 2 / Real.sin ϑ ^ 2 ≤
      (|t| / b * (12 / 5)) ^ 2 / (1 / (Λ * b)) ^ 2 := by gcongr
  have e : (|t| / b * (12 / 5)) ^ 2 / (1 / (Λ * b)) ^ 2 = 144 / 25 * (Λ * t) ^ 2 := by
    rw [mul_pow, div_pow, _root_.sq_abs]; field_simp; ring
  rw [e] at this
  nlinarith [sq_nonneg (Λ * t)]

end ImpurityComplexity
