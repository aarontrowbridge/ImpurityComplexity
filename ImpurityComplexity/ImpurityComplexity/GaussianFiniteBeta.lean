import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Polynomial-Time Quadrature for Gapless Gaussian Baths at Finite Temperature (`β > 0`)

This file formalizes the complete resolution of Open Question 4 (Remark 2):
for a gapless Gaussian bath `Γ(ω) = Γ₀ exp(-(ω / W)^2)` at **any** inverse temperature `β > 0`,
a pole-corrected shifted trapezoidal rule achieves uniform error `≤ 2 Γ₀ W ε` for all `s ≥ 0`
and `u ∈ [0, β]` using at most
`M_trap + M_pole ≤ 3.27 log(1/ε) + 1.17 β W √(log(1/ε)) + 4 ≤ 4 log(1/ε) + 2 β W √(log(1/ε)) + 4`
modes, with uniform-in-`β` weights `‖W_m‖, ‖c_j‖ ≤ 6 Γ₀ W √(log(1/ε)) ε^(-3/32)`.

Combined with the `O((log(2 + β W) + log log(1/ε)) log(1/ε))` sectorial bound, this eliminates
the `log log(1/ε)` factor unconditionally for all `β ≥ 0`.
-/

namespace ImpurityComplexity

set_option autoImplicit false

open Complex Real MeasureTheory Filter Topology
open scoped FourierTransform

/-! ### Section 1: Elementary `g_u` bound and Matsubara pole separation -/

section ThermalBounds

/-- The thermal bath factor `g_u(z) = exp(u z) / (1 + exp(β z))`. -/
noncomputable def fermiThermal (β u : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (u * z) / (1 + Complex.exp (β * z))

/-- The Fermi-Dirac occupation `n(ω) = 1 / (1 + exp(β ω))`. -/
noncomputable def gaussianFermiOcc (β : ℝ) (ω : ℂ) : ℂ :=
  1 / (1 + Complex.exp (β * ω))

/-- If `cos(β y) ≥ 0`, then `Re(exp(β(x - i y))) ≥ 0`. -/
lemma exp_re_nonneg_of_cos_nonneg {β y : ℝ} (hcos : 0 ≤ Real.cos (β * y)) (x : ℝ) :
    0 ≤ (Complex.exp ((β : ℂ) * ((x : ℂ) - I * (y : ℂ)))).re := by
  have h1 : ((β : ℂ) * ((x : ℂ) - I * (y : ℂ))).re = β * x := by simp
  have h2 : ((β : ℂ) * ((x : ℂ) - I * (y : ℂ))).im = -(β * y) := by simp
  rw [Complex.exp_re, h1, h2, Real.cos_neg]
  exact mul_nonneg (Real.exp_pos _).le hcos

/-- If `cos(β y) ≥ 0`, then `‖1 + exp(β(x - i y))‖ ≥ max 1 (exp(β x))`. -/
lemma norm_one_add_exp_ge_of_cos_nonneg {β y : ℝ} (hcos : 0 ≤ Real.cos (β * y)) (x : ℝ) :
    1 ≤ ‖1 + Complex.exp ((β : ℂ) * ((x : ℂ) - I * (y : ℂ)))‖ ∧
    Real.exp (β * x) ≤ ‖1 + Complex.exp ((β : ℂ) * ((x : ℂ) - I * (y : ℂ)))‖ := by
  set w : ℂ := Complex.exp ((β : ℂ) * ((x : ℂ) - I * (y : ℂ))) with hw
  have hre : 0 ≤ w.re := exp_re_nonneg_of_cos_nonneg hcos x
  have hnorm_w : ‖w‖ = Real.exp (β * x) := by
    rw [hw, Complex.norm_exp]; simp
  have hsq : ‖1 + w‖ ^ 2 = 1 + 2 * w.re + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  constructor
  · have h1 : (1 : ℝ) ^ 2 ≤ ‖1 + w‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp h1
  · rw [← hnorm_w]
    have h2 : ‖w‖ ^ 2 ≤ ‖1 + w‖ ^ 2 := by nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

lemma one_add_exp_ne_zero_of_cos_nonneg {β y : ℝ} (hcos : 0 ≤ Real.cos (β * y)) (x : ℝ) :
    1 + Complex.exp ((β : ℂ) * ((x : ℂ) - I * (y : ℂ))) ≠ 0 := by
  have h1 := (norm_one_add_exp_ge_of_cos_nonneg hcos x).1
  intro h0
  rw [h0, norm_zero] at h1
  linarith

/-- **Elementary `g_u` bound:** For `cos(β y) ≥ 0`, all `x : ℝ`, and `u ∈ [0, β]`,
    `‖exp(u (x - i y)) / (1 + exp(β (x - i y)))‖ ≤ 1`. -/
theorem fermiThermal_norm_le_one {β y u : ℝ} (hcos : 0 ≤ Real.cos (β * y))
    (hu : u ∈ Set.Icc 0 β) (x : ℝ) :
    ‖fermiThermal β u ((x : ℂ) - I * (y : ℂ))‖ ≤ 1 := by
  rw [fermiThermal, norm_div]
  have ⟨h1, h2⟩ := norm_one_add_exp_ge_of_cos_nonneg hcos x
  have hpos : 0 < ‖1 + Complex.exp ((β : ℂ) * ((x : ℂ) - I * (y : ℂ)))‖ := by linarith
  rw [div_le_one hpos, Complex.norm_exp]
  have hre : ((u : ℂ) * ((x : ℂ) - I * (y : ℂ))).re = u * x := by simp
  rw [hre]
  rcases le_total 0 x with hx | hx
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu.2 hx)).trans h2
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu.1 hx)).trans h1

/-- **Matsubara pole separation:** If `β > 0` and `cos(β y) ≥ 0`, then `y` stays at distance
    at least `π / (2 β)` from every Matsubara frequency `(2 j + 1) π / β`. -/
theorem matsubara_pole_sep_of_cos_nonneg {β y : ℝ} (hβ : 0 < β) (hcos : 0 ≤ Real.cos (β * y))
    (j : ℤ) :
    Real.pi / (2 * β) ≤ |y - (2 * (j : ℝ) + 1) * Real.pi / β| := by
  by_contra hlt
  push Not at hlt
  set θ : ℝ := β * y - (2 * (j : ℝ) + 1) * Real.pi
  have hθ_abs : |θ| < Real.pi / 2 := by
    have hmul : β * |y - (2 * (j : ℝ) + 1) * Real.pi / β| < β * (Real.pi / (2 * β)) :=
      mul_lt_mul_of_pos_left hlt hβ
    have hlhs : β * |y - (2 * (j : ℝ) + 1) * Real.pi / β| = |θ| := by
      calc β * |y - (2 * (j : ℝ) + 1) * Real.pi / β|
          = |β| * |y - (2 * (j : ℝ) + 1) * Real.pi / β| := by rw [abs_of_pos hβ]
        _ = |β * (y - (2 * (j : ℝ) + 1) * Real.pi / β)| := (abs_mul _ _).symm
        _ = |θ| := by congr 1; simp only [θ]; field_simp [hβ.ne']
    have hrhs : β * (Real.pi / (2 * β)) = Real.pi / 2 := by field_simp [hβ.ne']
    linarith
  have hθ_Ioo : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp hθ_abs
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_Ioo
  have hcos_eq : Real.cos (β * y) = -Real.cos θ := by
    have hβy : β * y = (θ + Real.pi) + (j : ℤ) * (2 * Real.pi) := by
      simp only [θ]; ring
    rw [hβy, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  linarith

end ThermalBounds

/-! ### Section 2: Rounding parameters off Matsubara poles (`α`, `h`, `ν_*`, `M₀`) -/

section RoundingParams

/-- Round `θ` down to the largest `θ' ≤ θ` with `cos θ' ≥ 0` (no-op if `cos θ ≥ 0`). -/
noncomputable def roundDownCos (θ : ℝ) : ℝ :=
  if 0 ≤ Real.cos θ then θ
  else 2 * (⌊θ / (2 * Real.pi)⌋ : ℝ) * Real.pi + Real.pi / 2

/-- Round `θ` to the nearest `θ'` with `cos θ' ≥ 0` (no-op if `cos θ ≥ 0`). -/
noncomputable def nearestCos (θ : ℝ) : ℝ :=
  if 0 ≤ Real.cos θ then θ
  else if θ - 2 * (⌊θ / (2 * Real.pi)⌋ : ℝ) * Real.pi ≤ Real.pi then
    2 * (⌊θ / (2 * Real.pi)⌋ : ℝ) * Real.pi + Real.pi / 2
  else
    2 * (⌊θ / (2 * Real.pi)⌋ : ℝ) * Real.pi + 3 * Real.pi / 2

lemma cos_two_mul_int_mul_pi_add_pi_div_two (q : ℤ) :
    Real.cos (2 * (q : ℝ) * Real.pi + Real.pi / 2) = 0 := by
  have h : 2 * (q : ℝ) * Real.pi + Real.pi / 2 = Real.pi / 2 + q * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]

lemma cos_two_mul_int_mul_pi_add_three_pi_div_two (q : ℤ) :
    Real.cos (2 * (q : ℝ) * Real.pi + 3 * Real.pi / 2) = 0 := by
  have h : 2 * (q : ℝ) * Real.pi + 3 * Real.pi / 2 = (Real.pi / 2 + Real.pi) + q * (2 * Real.pi) := by
    ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

lemma cos_roundDownCos_nonneg (θ : ℝ) : 0 ≤ Real.cos (roundDownCos θ) := by
  unfold roundDownCos
  split_ifs with h
  · exact h
  · rw [cos_two_mul_int_mul_pi_add_pi_div_two]

lemma cos_nearestCos_nonneg (θ : ℝ) : 0 ≤ Real.cos (nearestCos θ) := by
  unfold nearestCos
  split_ifs with h1 h2
  · exact h1
  · rw [cos_two_mul_int_mul_pi_add_pi_div_two]
  · rw [cos_two_mul_int_mul_pi_add_three_pi_div_two]

/-- If `cos θ < 0`, then the remainder `r = θ - 2 ⌊θ / (2π)⌋ π` lies in `(π/2, 3π/2)`. -/
lemma rem_mem_Ioo_of_cos_neg {θ : ℝ} (hneg : Real.cos θ < 0) :
    let r := θ - 2 * (⌊θ / (2 * Real.pi)⌋ : ℝ) * Real.pi
    Real.pi / 2 < r ∧ r < 3 * Real.pi / 2 := by
  intro r
  set q : ℤ := ⌊θ / (2 * Real.pi)⌋
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hq1 : (q : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
  have hq2 : θ / (2 * Real.pi) < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ h2pi).mp hq1
    simp only [r]; linarith
  have hr2pi : r < 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi).mp hq2
    simp only [r]; linarith
  have hcos_r : Real.cos r = Real.cos θ := by
    have hθ : θ = r + q * (2 * Real.pi) := by simp only [r]; ring
    rw [hθ, Real.cos_add_int_mul_two_pi]
  constructor
  · by_contra hle
    push Not at hle
    have hge : 0 ≤ Real.cos r :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
    linarith
  · by_contra hge
    push Not at hge
    have hcos_shift : Real.cos r = Real.cos (r - 2 * Real.pi) := by
      have : r = (r - 2 * Real.pi) + 2 * Real.pi := by ring
      conv_lhs => rw [this, Real.cos_add_two_pi]
    have hnonneg : 0 ≤ Real.cos (r - 2 * Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
    linarith

lemma roundDownCos_bounds {θ : ℝ} (hθ : 0 < θ) :
    (1 / 3) * θ < roundDownCos θ ∧ roundDownCos θ ≤ θ := by
  unfold roundDownCos
  split_ifs with h
  · exact ⟨by linarith, le_rfl⟩
  · push Not at h
    obtain ⟨hr1, hr2⟩ := rem_mem_Ioo_of_cos_neg h
    set q : ℤ := ⌊θ / (2 * Real.pi)⌋
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by
      have : 0 ≤ θ / (2 * Real.pi) := div_nonneg hθ.le (by positivity)
      exact_mod_cast Int.floor_nonneg.mpr this
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor
    · nlinarith
    · linarith

lemma nearestCos_dist_le_pi_div_two (θ : ℝ) : |nearestCos θ - θ| ≤ Real.pi / 2 := by
  unfold nearestCos
  split_ifs with h1 h2
  · rw [sub_self, abs_zero]; positivity
  · push Not at h1
    obtain ⟨hr1, _⟩ := rem_mem_Ioo_of_cos_neg h1
    rw [abs_le]; constructor <;> linarith
  · push Not at h1 h2
    obtain ⟨_, hr2⟩ := rem_mem_Ioo_of_cos_neg h1
    rw [abs_le]; constructor <;> linarith

lemma nearestCos_dist_le_half {θ : ℝ} (hθ : 0 ≤ θ) : |nearestCos θ - θ| ≤ θ / 2 := by
  unfold nearestCos
  split_ifs with h1 h2
  · rw [sub_self, abs_zero]; linarith
  · push Not at h1
    obtain ⟨hr1, _⟩ := rem_mem_Ioo_of_cos_neg h1
    set q : ℤ := ⌊θ / (2 * Real.pi)⌋
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hθ (by positivity))
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [abs_le]; constructor <;> nlinarith
  · push Not at h1 h2
    obtain ⟨_, hr2⟩ := rem_mem_Ioo_of_cos_neg h1
    set q : ℤ := ⌊θ / (2 * Real.pi)⌋
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hθ (by positivity))
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [abs_le]; constructor <;> nlinarith

/-- Target shift depth `α_target = √(3 L / 32)` in dimensionless units (`W = 1`). -/
noncomputable def alphaTarget (ε : ℝ) : ℝ :=
  Real.sqrt (3 * Real.log (1 / ε) / 32)

/-- Rounded shift depth `α = roundDown(β̃ * α_target) / β̃`. -/
noncomputable def alphaParam (βtilde ε : ℝ) : ℝ :=
  roundDownCos (βtilde * alphaTarget ε) / βtilde

/-- Trapezoidal step size `h = 2 π α / L`. -/
noncomputable def hParam (βtilde ε : ℝ) : ℝ :=
  2 * Real.pi * alphaParam βtilde ε / Real.log (1 / ε)

/-- Optimal shift height `ν_opt = π / h = L / (2 α)`. -/
noncomputable def nuOptParam (βtilde ε : ℝ) : ℝ :=
  Real.pi / hParam βtilde ε

/-- Rounded Matsubara cutoff `ν_* = nearest(β̃ * ν_opt) / β̃`. -/
noncomputable def nuStarParam (βtilde ε : ℝ) : ℝ :=
  nearestCos (βtilde * nuOptParam βtilde ε) / βtilde

/-- Trapezoidal truncation index `M₀ = ⌈√(L + α^2) / h⌉₊`. -/
noncomputable def M0Param (βtilde ε : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt (Real.log (1 / ε) + (alphaParam βtilde ε) ^ 2) / hParam βtilde ε)

lemma log_one_div_gt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    1 < Real.log (1 / ε) := by
  have hL_ge : Real.log 4 ≤ Real.log (1 / ε) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε0]; linarith
  have hlog4_gt : (1 : ℝ) < Real.log 4 := by
    have : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
  linarith

lemma log_one_div_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    0 < Real.log (1 / ε) := lt_trans zero_lt_one (log_one_div_gt_one hε0 hε1)

/-- Complete specification of the rounded dimensionless parameters `(α, h, ν_opt, ν_*)`. -/
theorem rounding_params_spec {βtilde ε : ℝ} (hβ : 0 < βtilde) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    let L := Real.log (1 / ε)
    let α_t := alphaTarget ε
    let α := alphaParam βtilde ε
    let h := hParam βtilde ε
    let ν_opt := nuOptParam βtilde ε
    let ν_s := nuStarParam βtilde ε
    0 ≤ Real.cos (βtilde * α) ∧
    (1 / 3) * α_t < α ∧ α ≤ α_t ∧
    0 < h ∧
    ν_opt = L / (2 * α) ∧
    Real.sqrt (8 * L / 3) ≤ ν_opt ∧
    0 ≤ Real.cos (βtilde * ν_s) ∧
    ν_s ^ 2 - 2 * Real.pi * (ν_s - α) / h ≤ -L ∧
    (5 / 3) * α ≤ ν_s - α ∧
    |ν_s - ν_opt| ≤ Real.pi / (2 * βtilde) ∧
    |ν_s - ν_opt| ≤ ν_opt / 2 := by
  intro L α_t α h ν_opt ν_s
  have hL : 0 < L := log_one_div_pos hε0 hε1
  have hαt_pos : 0 < α_t := Real.sqrt_pos.mpr (by positivity)
  have hβαt_pos : 0 < βtilde * α_t := mul_pos hβ hαt_pos
  have hcos_α : 0 ≤ Real.cos (βtilde * α) := by
    have : βtilde * α = roundDownCos (βtilde * α_t) := mul_div_cancel₀ _ hβ.ne'
    rw [this]; exact cos_roundDownCos_nonneg _
  obtain ⟨hα_lo', hα_hi'⟩ := roundDownCos_bounds hβαt_pos
  have hα_lo : (1 / 3) * α_t < α := by
    simp only [α, alphaParam]
    rw [lt_div_iff₀ hβ]; linarith
  have hα_hi : α ≤ α_t := by
    simp only [α, alphaParam]
    rw [div_le_iff₀ hβ]; linarith
  have hα_pos : 0 < α := lt_trans (by positivity) hα_lo
  have hh_pos : 0 < h := by
    simp only [h, hParam]; positivity
  have hνopt_eq : ν_opt = L / (2 * α) := by
    have h1 : h = 2 * Real.pi * α / L := rfl
    have h2 : ν_opt = Real.pi / h := rfl
    rw [h2, h1]
    field_simp [Real.pi_ne_zero, hL.ne', hα_pos.ne']
  have hαt_sq : α_t ^ 2 = 3 * L / 32 := Real.sq_sqrt (by positivity)
  have hα_sq_le : α ^ 2 ≤ 3 * L / 32 := by
    calc α ^ 2 ≤ α_t ^ 2 := pow_le_pow_left₀ hα_pos.le hα_hi 2
      _ = 3 * L / 32 := hαt_sq
  have hνopt_pos : 0 < ν_opt := by rw [hνopt_eq]; positivity
  have hνopt_sq_ge : 8 * L / 3 ≤ ν_opt ^ 2 := by
    rw [hνopt_eq, div_pow, mul_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hνopt_ge : Real.sqrt (8 * L / 3) ≤ ν_opt := by
    rw [← Real.sqrt_sq hνopt_pos.le]
    exact Real.sqrt_le_sqrt hνopt_sq_ge
  have hcos_νs : 0 ≤ Real.cos (βtilde * ν_s) := by
    have : βtilde * ν_s = nearestCos (βtilde * ν_opt) := mul_div_cancel₀ _ hβ.ne'
    rw [this]; exact cos_nearestCos_nonneg _
  have hdist_eq : |ν_s - ν_opt| = |nearestCos (βtilde * ν_opt) - βtilde * ν_opt| / βtilde := by
    have hνs_def : ν_s = nearestCos (βtilde * ν_opt) / βtilde := rfl
    calc |ν_s - ν_opt|
        = |(nearestCos (βtilde * ν_opt) - βtilde * ν_opt) / βtilde| := by
          rw [hνs_def]; congr 1; field_simp [hβ.ne']
      _ = |nearestCos (βtilde * ν_opt) - βtilde * ν_opt| / |βtilde| := abs_div _ _
      _ = |nearestCos (βtilde * ν_opt) - βtilde * ν_opt| / βtilde := by rw [abs_of_pos hβ]
  have hdist_pi : |ν_s - ν_opt| ≤ Real.pi / (2 * βtilde) := by
    have h1 := nearestCos_dist_le_pi_div_two (βtilde * ν_opt)
    rw [hdist_eq, div_le_iff₀ hβ]
    calc |nearestCos (βtilde * ν_opt) - βtilde * ν_opt|
        ≤ Real.pi / 2 := h1
      _ = Real.pi / (2 * βtilde) * βtilde := by field_simp [hβ.ne']
  have hdist_half : |ν_s - ν_opt| ≤ ν_opt / 2 := by
    have h1 := nearestCos_dist_le_half (mul_pos hβ hνopt_pos).le
    rw [hdist_eq, div_le_iff₀ hβ]
    linarith
  have hquad : ν_s ^ 2 - 2 * Real.pi * (ν_s - α) / h ≤ -L := by
    have h2pi_h : 2 * Real.pi / h = 2 * ν_opt := by
      simp only [ν_opt, nuOptParam]; ring
    have h2νa : 2 * ν_opt * α = L := by
      rw [hνopt_eq]; field_simp [hα_pos.ne']
    have hid : ν_s ^ 2 - 2 * Real.pi * (ν_s - α) / h = (ν_s - ν_opt) ^ 2 - ν_opt ^ 2 + L := by
      have : 2 * Real.pi * (ν_s - α) / h = (2 * Real.pi / h) * (ν_s - α) := by ring
      rw [this, h2pi_h]
      nlinarith [h2νa]
    have hsq_dist : (ν_s - ν_opt) ^ 2 ≤ (ν_opt / 2) ^ 2 := by
      rw [← sq_abs (ν_s - ν_opt)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdist_half 2
    rw [hid]
    nlinarith
  have hgap : (5 / 3) * α ≤ ν_s - α := by
    have hνs_lo : ν_opt / 2 ≤ ν_s := by linarith [(abs_le.mp hdist_half).1]
    have hνopt_ge_a : (16 / 3) * α ≤ ν_opt := by
      rw [hνopt_eq, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  exact ⟨hcos_α, hα_lo, hα_hi, hh_pos, hνopt_eq, hνopt_ge, hcos_νs, hquad, hgap, hdist_pi, hdist_half⟩

end RoundingParams

/-! ### Section 3: Finite-strip residue shift & exact Poisson summation -/

section ResidueShift

/-- The `j`-th positive Matsubara frequency `ν_j = (2 j + 1) π / β`. -/
noncomputable def matsubaraFreq (β : ℝ) (j : ℕ) : ℝ :=
  (2 * (j : ℝ) + 1) * Real.pi / β

/-- The finite set of Matsubara pole indices `j : ℕ` with `a < ν_j < b`. -/
noncomputable def stripPoleFinset (β a b : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil (β * b / Real.pi) + 1)).filter
    fun j => a < matsubaraFreq β j ∧ matsubaraFreq β j < b

lemma mem_stripPoleFinset_iff {β a b : ℝ} (hβ : 0 < β) (j : ℕ) :
    j ∈ stripPoleFinset β a b ↔ a < matsubaraFreq β j ∧ matsubaraFreq β j < b := by
  simp only [stripPoleFinset, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro ⟨_, hlt⟩
  have h1 : (2 * (j : ℝ) + 1) < β * b / Real.pi := by
    rw [matsubaraFreq] at hlt
    have hmul := (div_lt_iff₀ hβ).mp hlt
    rw [lt_div_iff₀ Real.pi_pos]
    linarith
  have h2 : (j : ℝ) < β * b / Real.pi := by linarith
  have h3 : (j : ℝ) < (Nat.ceil (β * b / Real.pi) : ℝ) + 1 :=
    lt_of_lt_of_le h2 (by linarith [Nat.le_ceil (β * b / Real.pi)])
  exact_mod_cast h3

/-- `exp(β * (-I * ν_j)) = -1`. -/
lemma exp_matsubara_eq_neg_one {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    Complex.exp ((β : ℂ) * (-I * (matsubaraFreq β j : ℂ))) = -1 := by
  have harg : (β : ℂ) * (-I * (matsubaraFreq β j : ℂ)) =
      -(((2 * (j : ℝ) + 1 : ℝ) * Real.pi : ℝ) * I) := by
    simp only [matsubaraFreq]
    push_cast
    field_simp [hβ.ne']
  rw [harg, Complex.exp_neg]
  have hexp : Complex.exp ((((2 * (j : ℝ) + 1 : ℝ) * Real.pi : ℝ) : ℂ) * I) = -1 := by
    rw [Complex.exp_mul_I]
    have hcos : Real.cos ((2 * (j : ℝ) + 1) * Real.pi) = -1 := by
      have : (2 * (j : ℝ) + 1) * Real.pi = Real.pi + (j : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    have hsin : Real.sin ((2 * (j : ℝ) + 1) * Real.pi) = 0 := by
      have : (2 * (j : ℝ) + 1) * Real.pi = Real.pi + (j : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    simp
  rw [hexp, inv_neg, inv_one]

/-- Zeros of `1 + exp(β z)` in the closed strip `-b ≤ z.im ≤ -a` (with `0 ≤ a < b` and
    `cos(β a), cos(β b) ≥ 0`) are precisely the Matsubara poles `-I * ν_j` for `j ∈ stripPoleFinset`. -/
lemma one_add_exp_eq_zero_iff_mem_poles {β a b : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (hcosa : 0 ≤ Real.cos (β * a)) (hcosb : 0 ≤ Real.cos (β * b))
    {z : ℂ} (hz : z.im ∈ Set.Icc (-b) (-a)) :
    1 + Complex.exp ((β : ℂ) * z) = 0 ↔
      ∃ j ∈ stripPoleFinset β a b, z = -I * (matsubaraFreq β j : ℂ) := by
  constructor
  · intro h0
    have hexp : Complex.exp ((β : ℂ) * z) = -1 := eq_neg_of_add_eq_zero_right h0
    have hre : z.re = 0 := by
      have hn := congrArg norm hexp
      rw [Complex.norm_exp, norm_neg, norm_one] at hn
      have hre0 : ((β : ℂ) * z).re = 0 := by
        simpa [Real.log_exp, Real.log_one] using congrArg Real.log hn
      simp only [Complex.re_ofReal_mul] at hre0
      exact (mul_eq_zero.mp hre0).resolve_left hβ.ne'
    have him_cos : Real.cos (β * z.im) = -1 := by
      have h1 := congrArg Complex.re hexp
      rw [Complex.exp_re] at h1
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, hre, mul_zero, Real.exp_zero,
        one_mul, Complex.neg_re, Complex.one_re] at h1
      exact h1
    have hne_a : z.im ≠ -a := by
      intro heq; rw [heq, mul_neg, Real.cos_neg] at him_cos; linarith
    have hne_b : z.im ≠ -b := by
      intro heq; rw [heq, mul_neg, Real.cos_neg] at him_cos; linarith
    have hexp_eq : Complex.exp ((β : ℂ) * z) = Complex.exp (Real.pi * I) := by
      rw [hexp, Complex.exp_pi_mul_I]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨k, hk⟩ := hexp_eq
    have him_eq : β * z.im = (2 * (k : ℝ) + 1) * Real.pi := by
      have h1 := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at h1
      linarith
    have hz_neg : z.im < 0 := by
      have : z.im < -a := lt_of_le_of_ne hz.2 hne_a
      linarith
    have hk_neg : (2 * (k : ℝ) + 1) < 0 := by
      have h1 : β * z.im < 0 := mul_neg_of_pos_of_neg hβ hz_neg
      have h2 : (2 * (k : ℝ) + 1) * Real.pi < 0 := by linarith
      nlinarith [Real.pi_pos]
    have hk_int : k < 0 := by
      by_contra hge; push Not at hge
      have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      linarith
    set j : ℕ := (-k - 1).toNat
    have hj_cast : (2 * (j : ℝ) + 1) = -(2 * (k : ℝ) + 1) := by
      have hj_int : (j : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega)
      have : (2 * (j : ℤ) + 1) = -(2 * k + 1) := by omega
      exact_mod_cast this
    have hνj : matsubaraFreq β j = -z.im := by
      rw [matsubaraFreq, hj_cast]
      field_simp [hβ.ne']
      linarith
    have hj_mem : j ∈ stripPoleFinset β a b := by
      rw [mem_stripPoleFinset_iff hβ, hνj]
      exact ⟨by linarith [lt_of_le_of_ne hz.2 hne_a], by linarith [lt_of_le_of_ne hz.1 hne_b.symm]⟩
    refine ⟨j, hj_mem, ?_⟩
    apply Complex.ext
    · simp [hre]
    · simp [hνj]
  · rintro ⟨j, _, rfl⟩
    rw [exp_matsubara_eq_neg_one hβ j]
    ring

/-- Explicit elementary integral `∫ x in -R..R, 1 / (x + I * d) = -2 * I * arctan (R / d)`. -/
lemma integral_inv_add_I_mul (d R : ℝ) (hd : d ≠ 0) :
    (∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + I * (d : ℂ))) =
      -2 * I * ((Real.arctan (R / d) : ℝ) : ℂ) := by
  have hsplit : ∀ x : ℝ, (1 : ℂ) / ((x : ℂ) + I * (d : ℂ)) =
      (((x / (x ^ 2 + d ^ 2) : ℝ) : ℂ) + (-I) * ((d / (x ^ 2 + d ^ 2) : ℝ) : ℂ)) := by
    intro x
    have hden_pos : (0 : ℝ) < x ^ 2 + d ^ 2 := by positivity
    have hdenC : ((x : ℂ) + I * (d : ℂ)) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this; exact hd this
    have hdenR : ((x : ℂ) ^ 2 + (d : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast hden_pos.ne'
    rw [div_eq_iff hdenC]
    push_cast
    field_simp [hdenR]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hsplit]
  have hcont_den : Continuous (fun x : ℝ => x ^ 2 + d ^ 2) :=
    (continuous_pow 2).add continuous_const
  have hcont1 : Continuous (fun x : ℝ => x / (x ^ 2 + d ^ 2)) :=
    continuous_id.div hcont_den (fun x => (by positivity : (0 : ℝ) < x ^ 2 + d ^ 2).ne')
  have hcont2 : Continuous (fun x : ℝ => d / (x ^ 2 + d ^ 2)) :=
    continuous_const.div hcont_den (fun x => (by positivity : (0 : ℝ) < x ^ 2 + d ^ 2).ne')
  have hi1 : IntervalIntegrable (fun x : ℝ => ((x / (x ^ 2 + d ^ 2) : ℝ) : ℂ)) volume (-R) R :=
    (Complex.continuous_ofReal.comp hcont1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ => (-I) * ((d / (x ^ 2 + d ^ 2) : ℝ) : ℂ)) volume (-R) R :=
    ((Complex.continuous_ofReal.comp hcont2).const_mul (-I)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hodd : (∫ x : ℝ in -R..R, x / (x ^ 2 + d ^ 2)) = 0 := by
    have h1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (1 / 2) * Real.log (t ^ 2 + d ^ 2))
        (x / (x ^ 2 + d ^ 2)) x := by
      intro x
      have hpos : (0 : ℝ) < x ^ 2 + d ^ 2 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 + d ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).add_const (d ^ 2))
      have hd2 := (hd1.log hpos.ne').const_mul (1 / 2 : ℝ)
      convert hd2 using 1
      field_simp [hpos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x)
          (hcont1.intervalIntegrable _ _)]
    simp
  have heven : (∫ x : ℝ in -R..R, d / (x ^ 2 + d ^ 2)) = 2 * Real.arctan (R / d) := by
    have h1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.arctan (t / d)) (d / (x ^ 2 + d ^ 2)) x := by
      intro x
      have hd1 : HasDerivAt (fun t : ℝ => t / d) (1 / d) x := by
        simpa using (hasDerivAt_id x).div_const d
      have hd2 := (Real.hasDerivAt_arctan (x / d)).comp x hd1
      have hval : 1 / (1 + (x / d) ^ 2) * (1 / d) = d / (x ^ 2 + d ^ 2) := by
        have hpos : (0 : ℝ) < x ^ 2 + d ^ 2 := by positivity
        have hpos2 : (0 : ℝ) < 1 + (x / d) ^ 2 := by positivity
        field_simp [hd, hpos.ne', hpos2.ne']
        ring
      rw [hval] at hd2
      exact hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x)
          (hcont2.intervalIntegrable _ _)]
    rw [neg_div, Real.arctan_neg]
    ring
  rw [hodd, heven]
  push_cast
  ring

lemma tendsto_integral_inv_add_I_mul_pos {d : ℝ} (hd : 0 < d) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + I * (d : ℂ)))
      atTop (nhds (-I * Real.pi)) := by
  simp_rw [integral_inv_add_I_mul d _ hd.ne']
  have hdiv : Tendsto (fun R : ℝ => R / d) atTop atTop :=
    Filter.Tendsto.atTop_div_const hd tendsto_id
  have harctan : Tendsto (fun R : ℝ => Real.arctan (R / d)) atTop (nhds (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv
  have hC : Tendsto (fun R : ℝ => -2 * I * ((Real.arctan (R / d) : ℝ) : ℂ))
      atTop (nhds (-2 * I * ((Real.pi / 2 : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.tendsto _ |>.comp harctan).const_mul (-2 * I)
  convert hC using 1
  push_cast; ring

lemma tendsto_integral_inv_add_I_mul_neg {d : ℝ} (hd : d < 0) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + I * (d : ℂ)))
      atTop (nhds (I * Real.pi)) := by
  simp_rw [integral_inv_add_I_mul d _ hd.ne]
  have hdiv : Tendsto (fun R : ℝ => R / d) atTop atBot := by
    have h1 : Tendsto (fun R : ℝ => R / (-d)) atTop atTop :=
      Filter.Tendsto.atTop_div_const (neg_pos.mpr hd) tendsto_id
    have h2 : (fun R : ℝ => R / d) = fun R => -(R / (-d)) := by
      funext R; rw [div_neg, neg_neg]
    rw [h2]
    exact tendsto_neg_atTop_atBot.comp h1
  have harctan : Tendsto (fun R : ℝ => Real.arctan (R / d)) atTop (nhds (-(Real.pi / 2))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hdiv
  have hC : Tendsto (fun R : ℝ => -2 * I * ((Real.arctan (R / d) : ℝ) : ℂ))
      atTop (nhds (-2 * I * ((-(Real.pi / 2) : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.tendsto _ |>.comp harctan).const_mul (-2 * I)
  convert hC using 1
  push_cast; ring

/-- Removable singularity limit for `1 / (1 - exp w) + 1 / w → 1 / 2` as `w → 0`. -/
lemma tendsto_inv_one_sub_exp_add_inv :
    Tendsto (fun w : ℂ => 1 / (1 - Complex.exp w) + 1 / w) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2 : ℂ)) := by
  have hden : Tendsto (fun w : ℂ => (1 - Complex.exp w) / w) (nhdsWithin 0 {0}ᶜ) (nhds (-1 : ℂ)) := by
    have hd : HasDerivAt (fun w : ℂ => 1 - Complex.exp w) (-1) 0 := by
      simpa using (Complex.hasDerivAt_exp 0).const_sub 1
    have h := hd.tendsto_slope_zero
    simp only [zero_add, Complex.exp_zero, sub_self, sub_zero, smul_eq_mul] at h
    exact h.congr fun w => by rw [div_eq_inv_mul]
  have hnum : Tendsto (fun w : ℂ => (1 + w - Complex.exp w) / w ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (-(1 / 2 : ℂ))) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 (ε / 2), lt_min zero_lt_one (by linarith), fun w hw_ne hw_dist => ?_⟩
    have hw0 : w ≠ 0 := hw_ne
    have hw_norm : ‖w‖ < min 1 (ε / 2) := by simpa [dist_zero_right] using hw_dist
    have hw1 : ‖w‖ ≤ 1 := (lt_of_lt_of_le hw_norm (min_le_left _ _)).le
    have hbound := Complex.exp_bound hw1 (n := 3) (by norm_num)
    have hsum3 : (∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℂ)) = 1 + w + w ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum3] at hbound
    have hdiff : (1 + w - Complex.exp w) / w ^ 2 - (-(1 / 2 : ℂ)) =
        -(Complex.exp w - (1 + w + w ^ 2 / 2)) / w ^ 2 := by
      field_simp [hw0]; ring
    rw [dist_eq_norm, hdiff, norm_div, norm_neg, norm_pow]
    have hle : ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 * (4 / 6) := by
      have h4 : (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ) : ℝ)) ≤ 4 / 6 := by
        norm_num [Nat.factorial]
      calc ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖
          ≤ ‖w‖ ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ) : ℝ)) := hbound
        _ ≤ ‖w‖ ^ 3 * (4 / 6) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hdiv_le : ‖w‖ ^ 3 * (4 / 6) / ‖w‖ ^ 2 = ‖w‖ * (4 / 6) := by
      field_simp [hw_pos.ne']
    have hlt2 : ‖w‖ < ε / 2 := lt_of_lt_of_le hw_norm (min_le_right _ _)
    calc ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ / ‖w‖ ^ 2
        ≤ ‖w‖ ^ 3 * (4 / 6) / ‖w‖ ^ 2 := div_le_div_of_nonneg_right hle (by positivity)
      _ = ‖w‖ * (4 / 6) := hdiv_le
      _ < ε := by nlinarith
  have hquot : Tendsto (fun w : ℂ => ((1 + w - Complex.exp w) / w ^ 2) / ((1 - Complex.exp w) / w))
      (nhdsWithin 0 {0}ᶜ) (nhds ((-(1 / 2 : ℂ)) / (-1 : ℂ))) :=
    hnum.div hden (by norm_num)
  have hval : (-(1 / 2 : ℂ)) / (-1 : ℂ) = 1 / 2 := by norm_num
  rw [hval] at hquot
  refine hquot.congr' ?_
  have hev : ∀ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ, 1 - Complex.exp w ≠ 0 := by
    have h1 := hden.eventually (isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0))
    filter_upwards [h1, self_mem_nhdsWithin] with w hw1 hw0
    intro hzero
    rw [hzero, zero_div] at hw1
    exact hw1 rfl
  filter_upwards [hev, self_mem_nhdsWithin] with w hw_exp hw0
  have hw0' : w ≠ 0 := hw0
  field_simp [hw0', hw_exp]
  ring

/-- Removable singularity limit at a simple Matsubara pole `z_j = -I * ν_j`:
    `H(z) / (1 + exp(β z)) - (-H(z_j) / β) / (z - z_j) → -deriv H z_j / β + H(z_j) / 2`. -/
lemma tendsto_pole_subtracted {β : ℝ} (hβ : 0 < β) (j : ℕ) {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    let zj : ℂ := -I * (matsubaraFreq β j : ℂ)
    let res : ℂ := -(H zj / (β : ℂ))
    Tendsto (fun z : ℂ => H z / (1 + Complex.exp ((β : ℂ) * z)) - res / (z - zj))
      (nhdsWithin zj {zj}ᶜ) (nhds (-deriv H zj / (β : ℂ) + H zj / 2)) := by
  intro zj res
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hmap : Tendsto (fun z : ℂ => (β : ℂ) * (z - zj)) (nhdsWithin zj {zj}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : ContinuousAt (fun z : ℂ => (β : ℂ) * (z - zj)) zj :=
        continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
      have ht : Tendsto (fun z : ℂ => (β : ℂ) * (z - zj)) (nhds zj) (nhds 0) := by
        simpa [sub_self, mul_zero] using hc.tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero hβC (sub_ne_zero.mpr hz)
  have hterm2 : Tendsto (fun z : ℂ => H zj * (1 / (1 - Complex.exp ((β : ℂ) * (z - zj))) +
      1 / ((β : ℂ) * (z - zj)))) (nhdsWithin zj {zj}ᶜ) (nhds (H zj * (1 / 2 : ℂ))) :=
    (tendsto_inv_one_sub_exp_add_inv.comp hmap).const_mul (H zj)
  have hslopeH : Tendsto (fun z : ℂ => (H z - H zj) / (z - zj))
      (nhdsWithin zj {zj}ᶜ) (nhds (deriv H zj)) := by
    have h := (hH zj).hasDerivAt.tendsto_slope
    exact h.congr fun z => by rw [slope_def_field]
  have hden : Tendsto (fun z : ℂ => (1 - Complex.exp ((β : ℂ) * (z - zj))) / (z - zj))
      (nhdsWithin zj {zj}ᶜ) (nhds (-(β : ℂ))) := by
    have hd : HasDerivAt (fun z : ℂ => 1 - Complex.exp ((β : ℂ) * (z - zj))) (-(β : ℂ)) zj := by
      have h1 : HasDerivAt (fun z : ℂ => (β : ℂ) * (z - zj)) (β : ℂ) zj := by
        simpa using ((hasDerivAt_id zj).sub_const zj).const_mul (β : ℂ)
      have h2 := h1.cexp
      simpa [sub_self, mul_zero, Complex.exp_zero] using h2.const_sub 1
    have h := hd.tendsto_slope
    exact h.congr fun z => by simp [slope_def_field, sub_self, mul_zero, Complex.exp_zero]
  have hterm1 : Tendsto (fun z : ℂ => ((H z - H zj) / (z - zj)) /
      ((1 - Complex.exp ((β : ℂ) * (z - zj))) / (z - zj)))
      (nhdsWithin zj {zj}ᶜ) (nhds (deriv H zj / (-(β : ℂ)))) :=
    hslopeH.div hden (neg_ne_zero.mpr hβC)
  have hsum := hterm1.add hterm2
  have hlim : deriv H zj / (-(β : ℂ)) + H zj * (1 / 2 : ℂ) = -deriv H zj / (β : ℂ) + H zj / 2 := by
    ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  have hev : ∀ᶠ z in nhdsWithin zj {zj}ᶜ, 1 - Complex.exp ((β : ℂ) * (z - zj)) ≠ 0 := by
    have h1 := hden.eventually (isOpen_ne.mem_nhds (neg_ne_zero.mpr hβC))
    filter_upwards [h1, self_mem_nhdsWithin] with z hz1 hz0
    intro hzero
    rw [hzero, zero_div] at hz1
    exact hz1 rfl
  filter_upwards [hev, self_mem_nhdsWithin] with z hz_exp hz_ne
  have hz_sub : z - zj ≠ 0 := sub_ne_zero.mpr hz_ne
  have hexp_eq : 1 + Complex.exp ((β : ℂ) * z) = 1 - Complex.exp ((β : ℂ) * (z - zj)) := by
    have hsplit : (β : ℂ) * z = (β : ℂ) * zj + (β : ℂ) * (z - zj) := by ring
    rw [hsplit, Complex.exp_add, exp_matsubara_eq_neg_one hβ j]
    ring
  rw [hexp_eq]
  simp only [res]
  field_simp [hz_sub, hz_exp, hβC]
  ring

/-- Helper: `Tendsto` of a finite sum of complex-valued functions. -/
lemma tendsto_finset_sum_complex {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Gaussian integrability along a horizontal line `x ↦ exp(-(x - I y)^2 + c (x - I y)) / (1 + exp(β (x - I y)))`. -/
lemma integrable_gaussian_fermi_line {β y : ℝ} (hcos : 0 ≤ Real.cos (β * y)) (c : ℂ) :
    Integrable (fun x : ℝ =>
      Complex.exp (-((x : ℂ) - I * (y : ℂ)) ^ 2 + c * ((x : ℂ) - I * (y : ℂ))) /
        (1 + Complex.exp ((β : ℂ) * ((x : ℂ) - I * (y : ℂ))))) := by
  have hline : Continuous (fun x : ℝ => (x : ℂ) - I * (y : ℂ)) :=
    Complex.continuous_ofReal.sub continuous_const
  have hnum : Continuous (fun x : ℝ =>
      Complex.exp (-((x : ℂ) - I * (y : ℂ)) ^ 2 + c * ((x : ℂ) - I * (y : ℂ)))) :=
    Complex.continuous_exp.comp (((hline.pow 2).neg).add (continuous_const.mul hline))
  have hden : Continuous (fun x : ℝ =>
      1 + Complex.exp ((β : ℂ) * ((x : ℂ) - I * (y : ℂ)))) :=
    continuous_const.add (Complex.continuous_exp.comp (continuous_const.mul hline))
  have hcont : Continuous (fun x : ℝ =>
      Complex.exp (-((x : ℂ) - I * (y : ℂ)) ^ 2 + c * ((x : ℂ) - I * (y : ℂ))) /
        (1 + Complex.exp ((β : ℂ) * ((x : ℂ) - I * (y : ℂ))))) := by
    simp_rw [div_eq_mul_inv]
    exact hnum.mul (hden.inv₀ (fun x => one_add_exp_ne_zero_of_cos_nonneg hcos x))
  set C0 : ℝ := Real.exp (y ^ 2 + c.re ^ 2 / 4 + c.im * y)
  have hdom : Integrable (fun x : ℝ => C0 * Real.exp (-(x - c.re / 2) ^ 2)) := by
    have h1 : Integrable (fun x : ℝ => Real.exp (-1 * x ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq zero_lt_one
    have h2 : Integrable (fun x : ℝ => Real.exp (-1 * (x - c.re / 2) ^ 2)) :=
      h1.comp_sub_right (c.re / 2)
    simpa [neg_one_mul] using h2.const_mul C0
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_div, Complex.norm_exp]
  have h1 := (norm_one_add_exp_ge_of_cos_nonneg hcos x).1
  have hre : (-((x : ℂ) - I * (y : ℂ)) ^ 2 + c * ((x : ℂ) - I * (y : ℂ))).re =
      y ^ 2 + c.re ^ 2 / 4 + c.im * y - (x - c.re / 2) ^ 2 := by
    simp only [sq, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [hre, sub_eq_add_neg, Real.exp_add]
  exact div_le_self (by positivity) h1

/-- Helper: interval integral of a finite sum of complex-valued functions. -/
lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x : ℝ in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have h1 : (fun x => ∑ j ∈ s, f j x) = (∑ j ∈ s, f j) := by ext x; simp
      rw [h1]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Pointwise bound on vertical edges `x = ±R`, `y ∈ [-b, -a]` for `R ≥ max 1 (log 2 / β)`. -/
lemma norm_gaussian_fermi_vert_le {β b : ℝ} (c : ℂ)
    {sgn R y : ℝ} (hsgn : |sgn| = 1) (hR_pos : 0 < R) (hβR : Real.log 2 ≤ β * R)
    (hy : |y| ≤ b) :
    ‖Complex.exp (-(((sgn * R : ℝ) : ℂ) + (y : ℝ) * I) ^ 2 +
        c * (((sgn * R : ℝ) : ℂ) + (y : ℝ) * I)) /
      (1 + Complex.exp ((β : ℂ) * (((sgn * R : ℝ) : ℂ) + (y : ℝ) * I)))‖ ≤
      (2 * Real.exp (b ^ 2 + |c.im| * b)) * Real.exp (-R ^ 2 + |c.re| * R) := by
  set z : ℂ := ((sgn * R : ℝ) : ℂ) + (y : ℝ) * I with hz
  set w : ℂ := Complex.exp ((β : ℂ) * z) with hw
  rw [norm_div]
  have hden_ge : (1 / 2 : ℝ) ≤ ‖1 + w‖ := by
    have htri : |‖w‖ - 1| ≤ ‖1 + w‖ := by
      have h1 := abs_norm_sub_norm_le w (-1)
      have h2 : w - (-1 : ℂ) = 1 + w := by ring
      rw [h2, norm_neg, norm_one] at h1
      exact h1
    have hnorm_w : ‖w‖ = Real.exp (β * (sgn * R)) := by
      rw [hw, Complex.norm_exp]; simp [hz]
    rw [hnorm_w] at htri
    rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
    · have hexp2 : 2 ≤ Real.exp (β * (1 * R)) := by
        rw [one_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr hβR
      linarith [(le_abs_self _).trans htri]
    · have hexp2 : Real.exp (β * (-1 * R)) ≤ 1 / 2 := by
        have h2 : 2 ≤ Real.exp (β * R) := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          exact Real.exp_le_exp.mpr hβR
        have : β * (-1 * R) = -(β * R) := by ring
        rw [this, Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2
      linarith [(neg_le_abs _).trans htri]
  have hH_bd : ‖Complex.exp (-z ^ 2 + c * z)‖ ≤
      Real.exp (b ^ 2 + |c.im| * b) * Real.exp (-R ^ 2 + |c.re| * R) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hreH : (-z ^ 2 + c * z).re = y ^ 2 - (sgn * R) ^ 2 + c.re * (sgn * R) - c.im * y := by
      simp only [hz, sq, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hreH]
    have hre_abs : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_pos hR_pos]
    have hsqR : (sgn * R) ^ 2 = R ^ 2 := by rw [mul_pow, ← sq_abs sgn, hsgn]; ring
    have hy_sq : y ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hcre : c.re * (sgn * R) ≤ |c.re| * R := by
      calc c.re * (sgn * R) ≤ |c.re * (sgn * R)| := le_abs_self _
        _ = |c.re| * |sgn * R| := abs_mul _ _
        _ = |c.re| * R := by rw [hre_abs]
    have hcim : -(c.im * y) ≤ |c.im| * b := by
      calc -(c.im * y) ≤ |-(c.im * y)| := le_abs_self _
        _ = |c.im| * |y| := by rw [abs_neg, abs_mul]
        _ ≤ |c.im| * b := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    linarith
  calc ‖Complex.exp (-z ^ 2 + c * z)‖ / ‖1 + w‖
      ≤ (Real.exp (b ^ 2 + |c.im| * b) * Real.exp (-R ^ 2 + |c.re| * R)) / (1 / 2) :=
        div_le_div₀ (by positivity) hH_bd (by norm_num) hden_ge
    _ = (2 * Real.exp (b ^ 2 + |c.im| * b)) * Real.exp (-R ^ 2 + |c.re| * R) := by ring

set_option maxHeartbeats 400000 in
/-- **Finite-strip residue shift for Gaussian-Fermi integrands:**
    For `β > 0`, `0 ≤ a < b`, `cos(β a) ≥ 0`, `cos(β b) ≥ 0`, and any `c : ℂ`,
    shifting `H(z) / (1 + exp(β z))` with `H(z) = exp(-z^2 + c z)` from `Im z = -a` to `Im z = -b`
    picks up the residues at all Matsubara poles `-I ν_j` (`a < ν_j < b`):
    `∫ x, G(x - I a) = ∫ x, G(x - I b) + (2 π I / β) ∑_{a < ν_j < b} H(-I ν_j)`. -/
theorem horizontal_strip_residue_shift {β a b : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) (hab : a < b)
    (hcosa : 0 ≤ Real.cos (β * a)) (hcosb : 0 ≤ Real.cos (β * b)) (c : ℂ) :
    let H : ℂ → ℂ := fun z => Complex.exp (-z ^ 2 + c * z)
    let G : ℂ → ℂ := fun z => H z / (1 + Complex.exp ((β : ℂ) * z))
    (∫ x : ℝ, G ((x : ℂ) - I * (a : ℂ))) =
      (∫ x : ℝ, G ((x : ℂ) - I * (b : ℂ))) +
        (2 * Real.pi * I / (β : ℂ)) *
          ∑ j ∈ stripPoleFinset β a b, H (-I * (matsubaraFreq β j : ℂ)) := by
  intro H G
  set S : Finset ℕ := stripPoleFinset β a b with hS
  let zPole : ℕ → ℂ := fun j => -I * (matsubaraFreq β j : ℂ)
  let res : ℕ → ℂ := fun j => -(H (zPole j) / (β : ℂ))
  have hH_diff : Differentiable ℂ H := by
    intro z
    exact ((differentiableAt_id.pow 2).neg.add ((differentiableAt_const c).mul differentiableAt_id)).cexp
  have hzPole_inj : Function.Injective zPole := by
    intro j₁ j₂ h
    have him := congrArg Complex.im h
    simp only [zPole, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, neg_mul, zero_add,
      neg_inj, matsubaraFreq] at him
    have h1 : (2 * (j₁ : ℝ) + 1) * Real.pi = (2 * (j₂ : ℝ) + 1) * Real.pi :=
      (div_left_inj₀ hβ.ne').mp him
    have h2 : (j₁ : ℝ) = (j₂ : ℝ) := by
      have := mul_right_cancel₀ Real.pi_ne_zero h1; linarith
    exact_mod_cast h2
  -- Define the pole-subtracted function extended continuously at each pole `zPole j` (`j ∈ S`).
  classical
  let G_reg : ℂ → ℂ := fun z =>
    if h : ∃ j ∈ S, z = zPole j then
      let j := h.choose
      (-deriv H (zPole j) / (β : ℂ) + H (zPole j) / 2) -
        ∑ k ∈ S.erase j, res k / (zPole j - zPole k)
    else
      G z - ∑ k ∈ S, res k / (z - zPole k)
  -- For `z ∉ zPole '' S`, `G_reg z` is the ordinary difference `G z - ∑ res k / (z - zPole k)`.
  have hGreg_off : ∀ z : ℂ, (∀ j ∈ S, z ≠ zPole j) →
      G_reg z = G z - ∑ k ∈ S, res k / (z - zPole k) := by
    intro z hz
    have hnot : ¬ ∃ j ∈ S, z = zPole j := by push Not; exact hz
    simp only [G_reg, dite_eq_right_iff]
    intro h; exact (hnot h).elim
  -- For `j ∈ S`, `G_reg` is continuous at `zPole j`.
  have hGreg_cont_pole : ∀ j ∈ S, ContinuousAt G_reg (zPole j) := by
    intro j hj
    have hval : G_reg (zPole j) = (-deriv H (zPole j) / (β : ℂ) + H (zPole j) / 2) -
        ∑ k ∈ S.erase j, res k / (zPole j - zPole k) := by
      dsimp only [G_reg]
      split_ifs with h
      · have hch : h.choose = j := (hzPole_inj h.choose_spec.2).symm
        simp only [hch]
      · exact (h ⟨j, hj, rfl⟩).elim
    rw [continuousAt_iff_punctured_nhds, hval]
    have ht1 : Tendsto (fun z : ℂ => G z - res j / (z - zPole j))
        (nhdsWithin (zPole j) {zPole j}ᶜ)
        (nhds (-deriv H (zPole j) / (β : ℂ) + H (zPole j) / 2)) :=
      tendsto_pole_subtracted hβ j hH_diff
    have ht2 : Tendsto (fun z : ℂ => ∑ k ∈ S.erase j, res k / (z - zPole k))
        (nhdsWithin (zPole j) {zPole j}ᶜ)
        (nhds (∑ k ∈ S.erase j, res k / (zPole j - zPole k))) := by
      refine tendsto_finset_sum_complex _ fun k hk => ?_
      have hne : zPole j - zPole k ≠ 0 := by
        refine sub_ne_zero.mpr fun heq => ?_
        exact (Finset.ne_of_mem_erase hk) (hzPole_inj heq.symm)
      have hc : ContinuousAt (fun z : ℂ => res k / (z - zPole k)) (zPole j) := by
        simp_rw [div_eq_mul_inv]
        exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hne)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsub := ht1.sub ht2
    refine hsub.congr' ?_
    have hev_other : ∀ᶠ z in nhdsWithin (zPole j) {zPole j}ᶜ,
        ∀ k ∈ S.erase j, z ≠ zPole k := by
      have hopen : IsOpen ((zPole '' (S.erase j : Set ℕ))ᶜ) :=
        ((S.erase j).finite_toSet.image zPole).isClosed.isOpen_compl
      have hmem : zPole j ∈ (zPole '' (S.erase j : Set ℕ))ᶜ := by
        rintro ⟨k, hk, heq⟩
        exact (Finset.ne_of_mem_erase hk) (hzPole_inj heq)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz k hk heq
      exact hz ⟨k, hk, heq.symm⟩
    filter_upwards [hev_other, self_mem_nhdsWithin] with z hz_other hz_ne
    have hz_all : ∀ k ∈ S, z ≠ zPole k := by
      intro k hk
      by_cases hkj : k = j
      · subst hkj; exact hz_ne
      · exact hz_other k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
    rw [hGreg_off z hz_all]
    have hsplit : ∑ k ∈ S, res k / (z - zPole k) =
        res j / (z - zPole j) + ∑ k ∈ S.erase j, res k / (z - zPole k) :=
      (Finset.add_sum_erase _ _ hj).symm
    rw [hsplit]
    ring
  -- At any point `z` in the closed strip `-b ≤ z.im ≤ -a` that is not a pole, `G_reg` is differentiable.
  have hGreg_diff_off : ∀ z : ℂ, z.im ∈ Set.Icc (-b) (-a) → (∀ j ∈ S, z ≠ zPole j) →
      DifferentiableAt ℂ G_reg z := by
    intro z hz_strip hz_off
    have hden_ne : 1 + Complex.exp ((β : ℂ) * z) ≠ 0 := by
      intro h0
      obtain ⟨j, hj, rfl⟩ := (one_add_exp_eq_zero_iff_mem_poles hβ ha hcosa hcosb hz_strip).mp h0
      exact hz_off j hj rfl
    have hdiff_expr : DifferentiableAt ℂ (fun w : ℂ => G w - ∑ k ∈ S, res k / (w - zPole k)) z := by
      have hG : DifferentiableAt ℂ G z := by
        unfold G
        simp_rw [div_eq_mul_inv]
        exact (hH_diff z).mul (((differentiableAt_const (1 : ℂ)).add
          (((differentiableAt_const (β : ℂ)).mul differentiableAt_id).cexp)).inv hden_ne)
      have hsum : DifferentiableAt ℂ (fun w : ℂ => ∑ k ∈ S, res k / (w - zPole k)) z :=
        DifferentiableAt.fun_sum fun k hk => by
          simp_rw [div_eq_mul_inv]
          exact (differentiableAt_const (res k)).mul
            ((differentiableAt_id.sub (differentiableAt_const (zPole k))).inv
              (sub_ne_zero.mpr (hz_off k hk)))
      exact hG.sub hsum
    have hopen : IsOpen ((zPole '' (S : Set ℕ))ᶜ) :=
      (S.finite_toSet.image zPole).isClosed.isOpen_compl
    have hmem : z ∈ (zPole '' (S : Set ℕ))ᶜ := by
      rintro ⟨k, hk, heq⟩; exact hz_off k hk heq.symm
    refine hdiff_expr.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with w hw
    apply hGreg_off w
    intro k hk heq
    exact hw ⟨k, hk, heq.symm⟩
  -- For any `R > 0`, apply Cauchy-Goursat on the rectangle `[-R, R] × [-b, -a]`.
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ x : ℝ in -R..R, G_reg ((x : ℂ) + (-b : ℝ) * I)) -
      (∫ x : ℝ in -R..R, G_reg ((x : ℂ) + (-a : ℝ) * I)) +
      I * (∫ y : ℝ in -b..-a, G_reg ((R : ℂ) + (y : ℝ) * I)) -
      I * (∫ y : ℝ in -b..-a, G_reg ((-R : ℂ) + (y : ℝ) * I)) = 0 := by
    intro R hR
    set z₀ : ℂ := (-R : ℝ) + (-b : ℝ) * I
    set w₀ : ℂ := (R : ℝ) + (-a : ℝ) * I
    have hz₀_re : z₀.re = -R := by simp [z₀]
    have hz₀_im : z₀.im = -b := by simp [z₀]
    have hw₀_re : w₀.re = R := by simp [w₀]
    have hw₀_im : w₀.im = -a := by simp [w₀]
    have hset_count : (zPole '' (S : Set ℕ)).Countable := (S.finite_toSet.image zPole).countable
    have hc : ContinuousOn G_reg (Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im) := by
      intro z hz
      have hz_im : z.im ∈ Set.Icc (-b) (-a) := by
        have hmem := hz.2
        rw [hz₀_im, hw₀_im, Set.uIcc_of_le (by linarith)] at hmem
        exact hmem
      by_cases hex : ∃ j ∈ S, z = zPole j
      · obtain ⟨j, hj, rfl⟩ := hex
        exact (hGreg_cont_pole j hj).continuousWithinAt
      · push Not at hex
        exact (hGreg_diff_off z hz_im hex).continuousAt.continuousWithinAt
    have hd : ∀ z ∈ Set.Ioo (min z₀.re w₀.re) (max z₀.re w₀.re) ×ℂ
        Set.Ioo (min z₀.im w₀.im) (max z₀.im w₀.im) \ (zPole '' (S : Set ℕ)),
        DifferentiableAt ℂ G_reg z := by
      intro z ⟨hz_rect, hz_not⟩
      have hz_im : z.im ∈ Set.Icc (-b) (-a) := by
        have hmem := hz_rect.2
        rw [hz₀_im, hw₀_im, min_eq_left (by linarith), max_eq_right (by linarith)] at hmem
        exact Set.Ioo_subset_Icc_self hmem
      refine hGreg_diff_off z hz_im fun j hj heq => hz_not ⟨j, hj, heq.symm⟩
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      G_reg z₀ w₀ (zPole '' (S : Set ℕ)) hset_count hc hd
    simpa [hz₀_re, hz₀_im, hw₀_re, hw₀_im, smul_eq_mul] using hcg
  -- Decompose `G_reg` along any horizontal line `Im z = -y` avoiding the poles.
  have hline_eq : ∀ y : ℝ, 0 ≤ Real.cos (β * y) → (∀ k ∈ S, matsubaraFreq β k ≠ y) → ∀ R : ℝ,
      (∫ x : ℝ in -R..R, G_reg ((x : ℂ) + (-y : ℝ) * I)) =
      (∫ x : ℝ in -R..R, G ((x : ℂ) - I * (y : ℂ))) -
      ∑ k ∈ S, res k * (∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + I * ((matsubaraFreq β k - y : ℝ) : ℂ))) := by
    intro y hcosy hy_ne R
    have hpt : ∀ x : ℝ, G_reg ((x : ℂ) + (-y : ℝ) * I) =
        G ((x : ℂ) - I * (y : ℂ)) -
        ∑ k ∈ S, res k * ((1 : ℂ) / ((x : ℂ) + I * ((matsubaraFreq β k - y : ℝ) : ℂ))) := by
      intro x
      have harg : (x : ℂ) + (-y : ℝ) * I = (x : ℂ) - I * (y : ℂ) := by push_cast; ring
      rw [hGreg_off]
      · rw [harg]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [zPole, mul_one_div]
        congr 1; push_cast; ring
      · intro j hj heq
        have him := congrArg Complex.im heq
        simp only [zPole, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.neg_im, mul_one,
          mul_zero, add_zero, zero_add, neg_mul] at him
        exact hy_ne j hj (by linarith)
    simp_rw [hpt]
    have hintG : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) - I * (y : ℂ))) volume (-R) R :=
      (integrable_gaussian_fermi_line hcosy c).intervalIntegrable
    have hintP : ∀ k ∈ S, IntervalIntegrable
        (fun x : ℝ => res k * ((1 : ℂ) / ((x : ℂ) + I * ((matsubaraFreq β k - y : ℝ) : ℂ))))
        volume (-R) R := by
      intro k hk
      have hne : matsubaraFreq β k - y ≠ 0 := sub_ne_zero.mpr (hy_ne k hk)
      have hcont : Continuous (fun x : ℝ =>
          res k * ((1 : ℂ) / ((x : ℂ) + I * ((matsubaraFreq β k - y : ℝ) : ℂ)))) := by
        simp_rw [one_div]
        refine continuous_const.mul ((Complex.continuous_ofReal.add continuous_const).inv₀ fun x h0 => ?_)
        have him := congrArg Complex.im h0
        simp at him; exact hne him
      exact hcont.intervalIntegrable _ _
    have hintSum : IntervalIntegrable
        (fun x : ℝ => ∑ k ∈ S, res k * ((1 : ℂ) / ((x : ℂ) + I * ((matsubaraFreq β k - y : ℝ) : ℂ))))
        volume (-R) R := by
      have hfun : (fun x : ℝ => ∑ k ∈ S, res k * ((1 : ℂ) / ((x : ℂ) + I * ((matsubaraFreq β k - y : ℝ) : ℂ)))) =
          ∑ k ∈ S, fun x : ℝ => res k * ((1 : ℂ) / ((x : ℂ) + I * ((matsubaraFreq β k - y : ℝ) : ℂ))) := by
        ext x; simp
      rw [hfun]
      exact IntervalIntegrable.sum S hintP
    rw [intervalIntegral.integral_sub hintG hintSum,
        intervalIntegral_finset_sum_complex S hintP]
    congr 1
    refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
  have hbot_eq := hline_eq b hcosb (fun k hk => ((mem_stripPoleFinset_iff hβ k).mp hk).2.ne)
  have htop_eq := hline_eq a hcosa (fun k hk => ((mem_stripPoleFinset_iff hβ k).mp hk).1.ne')
  -- Vertical edges tend to `0` as `R → ∞`.
  have hvert_tendsto : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ y : ℝ in -b..-a, G_reg (((sgn * R : ℝ) : ℂ) + (y : ℝ) * I))
        atTop (nhds 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set C1 : ℝ := 2 * Real.exp (b ^ 2 + |c.im| * b)
    set C2 : ℝ := ∑ k ∈ S, ‖res k‖
    have hbound : ∀ᶠ R : ℝ in atTop,
        ‖∫ y : ℝ in -b..-a, G_reg (((sgn * R : ℝ) : ℂ) + (y : ℝ) * I)‖ ≤
          (b - a) * (C1 * Real.exp (-R ^ 2 + |c.re| * R) + C2 / R) := by
      filter_upwards [Filter.eventually_ge_atTop (max 1 (Real.log 2 / β))] with R hR
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
      have hβR : Real.log 2 ≤ β * R := by
        have := (le_max_right _ _).trans hR
        exact (div_le_iff₀ hβ).mp this |>.trans_eq (mul_comm R β)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -b) (b := -a)
        (f := fun y : ℝ => G_reg (((sgn * R : ℝ) : ℂ) + (y : ℝ) * I))
        (C := C1 * Real.exp (-R ^ 2 + |c.re| * R) + C2 / R) fun y hy => ?_
      · rw [show |-a - -b| = b - a by rw [show -a - -b = b - a by ring, abs_of_pos (by linarith)]] at hle
        linarith
      · have hy' : y ∈ Set.Icc (-b) (-a) := by
          rw [Set.uIoc_of_le (by linarith)] at hy
          exact ⟨hy.1.le, hy.2⟩
        have hre_abs : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_pos hR_pos]
        have hoff : ∀ j ∈ S, ((sgn * R : ℝ) : ℂ) + (y : ℝ) * I ≠ zPole j := by
          intro j _ heq
          have hre := congrArg Complex.re heq
          simp only [zPole, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, mul_zero, sub_zero,
            add_zero, neg_zero, zero_mul] at hre
          have : |sgn * R| = 0 := by rw [hre, abs_zero]
          linarith
        rw [hGreg_off _ hoff]
        have hy_abs : |y| ≤ b := abs_le.mpr ⟨hy'.1, by linarith [hy'.2]⟩
        have hG_bd : ‖G (((sgn * R : ℝ) : ℂ) + (y : ℝ) * I)‖ ≤
            C1 * Real.exp (-R ^ 2 + |c.re| * R) :=
          norm_gaussian_fermi_vert_le c hsgn hR_pos hβR hy_abs
        have hP_bd : ‖∑ k ∈ S, res k / ((((sgn * R : ℝ) : ℂ) + (y : ℝ) * I) - zPole k)‖ ≤
            C2 / R := by
          calc ‖∑ k ∈ S, res k / ((((sgn * R : ℝ) : ℂ) + (y : ℝ) * I) - zPole k)‖
              ≤ ∑ k ∈ S, ‖res k / ((((sgn * R : ℝ) : ℂ) + (y : ℝ) * I) - zPole k)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ k ∈ S, ‖res k‖ / R := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [norm_div]
                refine div_le_div_of_nonneg_left (norm_nonneg _) hR_pos ?_
                have hre_z : ((((sgn * R : ℝ) : ℂ) + (y : ℝ) * I) - zPole k).re = sgn * R := by
                  simp [zPole]
                calc R = |sgn * R| := hre_abs.symm
                  _ = |((((sgn * R : ℝ) : ℂ) + (y : ℝ) * I) - zPole k).re| := by rw [hre_z]
                  _ ≤ ‖(((sgn * R : ℝ) : ℂ) + (y : ℝ) * I) - zPole k‖ := Complex.abs_re_le_norm _
            _ = C2 / R := by rw [← Finset.sum_div]
        exact (norm_sub_le _ _).trans (add_le_add hG_bd hP_bd)
    have ht_exp : Tendsto (fun R : ℝ => Real.exp (-R ^ 2 + |c.re| * R)) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_atBot]
      intro M
      filter_upwards [Filter.eventually_ge_atTop (max (|c.re| + 1) (max 0 (-M)))] with R hR
      have h1 : |c.re| + 1 ≤ R := (le_max_left _ _).trans hR
      have h2 : -M ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
      have h3 : 0 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
      nlinarith
    have ht_inv : Tendsto (fun R : ℝ => C2 / R) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have ht_rhs : Tendsto (fun R : ℝ =>
        (b - a) * (C1 * Real.exp (-R ^ 2 + |c.re| * R) + C2 / R)) atTop (nhds 0) := by
      simpa using ((ht_exp.const_mul C1).add ht_inv).const_mul (b - a)
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound ht_rhs
  -- Now combine limits of all four edges as `R → ∞`!
  have hbot_tendsto : Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, G_reg ((x : ℂ) + (-b : ℝ) * I))
      atTop (nhds ((∫ x : ℝ, G ((x : ℂ) - I * (b : ℂ))) -
        ∑ k ∈ S, res k * (I * Real.pi))) := by
    simp_rw [hbot_eq]
    refine (MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_gaussian_fermi_line hcosb c) tendsto_neg_atTop_atBot tendsto_id).sub ?_
    refine tendsto_finset_sum_complex S fun k hk => ?_
    have hneg : matsubaraFreq β k - b < 0 := sub_neg.mpr ((mem_stripPoleFinset_iff hβ k).mp hk).2
    exact (tendsto_integral_inv_add_I_mul_neg hneg).const_mul (res k)
  have htop_tendsto : Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, G_reg ((x : ℂ) + (-a : ℝ) * I))
      atTop (nhds ((∫ x : ℝ, G ((x : ℂ) - I * (a : ℂ))) -
        ∑ k ∈ S, res k * (-I * Real.pi))) := by
    simp_rw [htop_eq]
    refine (MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_gaussian_fermi_line hcosa c) tendsto_neg_atTop_atBot tendsto_id).sub ?_
    refine tendsto_finset_sum_complex S fun k hk => ?_
    have hpos : 0 < matsubaraFreq β k - a := sub_pos.mpr ((mem_stripPoleFinset_iff hβ k).mp hk).1
    exact (tendsto_integral_inv_add_I_mul_pos hpos).const_mul (res k)
  have hright_tendsto : Tendsto (fun R : ℝ => I * ∫ y : ℝ in -b..-a, G_reg ((R : ℂ) + (y : ℝ) * I))
      atTop (nhds 0) := by
    have h := hvert_tendsto 1 (by norm_num)
    simp only [one_mul] at h
    simpa using h.const_mul I
  have hleft_tendsto : Tendsto (fun R : ℝ => I * ∫ y : ℝ in -b..-a, G_reg ((-R : ℂ) + (y : ℝ) * I))
      atTop (nhds 0) := by
    have h := hvert_tendsto (-1) (by norm_num)
    simp only [neg_one_mul, Complex.ofReal_neg] at h
    simpa using h.const_mul I
  have hall_tendsto := ((hbot_tendsto.sub htop_tendsto).add hright_tendsto).sub hleft_tendsto
  have hall_zero : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in -R..R, G_reg ((x : ℂ) + (-b : ℝ) * I)) -
      (∫ x : ℝ in -R..R, G_reg ((x : ℂ) + (-a : ℝ) * I)) +
      I * (∫ y : ℝ in -b..-a, G_reg ((R : ℂ) + (y : ℝ) * I)) -
      I * (∫ y : ℝ in -b..-a, G_reg ((-R : ℂ) + (y : ℝ) * I))) atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    exact (hrect R hR).symm
  have heq0 := tendsto_nhds_unique hall_tendsto hall_zero
  simp only [add_zero, sub_zero] at heq0
  have hsum_res : (∑ k ∈ S, res k * (I * Real.pi)) - (∑ k ∈ S, res k * (-I * Real.pi)) =
      -(2 * Real.pi * I / (β : ℂ)) * ∑ k ∈ S, H (zPole k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [res]; ring
  have hrearr : (∫ x : ℝ, G ((x : ℂ) - I * (a : ℂ))) =
      (∫ x : ℝ, G ((x : ℂ) - I * (b : ℂ))) -
      ((∑ k ∈ S, res k * (I * Real.pi)) - (∑ k ∈ S, res k * (-I * Real.pi))) := by
    linear_combination -heq0
  rw [hrearr, hsum_res]
  ring

end ResidueShift

/-! ### Section 3b: Exact Poisson summation, aliasing & tail bounds, and `≤ 2 Γ₀ W ε` error bound -/

section QuadratureError

/-- Helper: split a summable `ℤ`-indexed series into `0`, positive, and negative parts. -/
private lemma tsum_int_split' {f : ℤ → ℂ} (hf : Summable f) :
    ∑' k : ℤ, f k = f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  have hpos : Summable (fun n : ℕ => f (n : ℤ)) :=
    hf.comp_injective (fun a b h => by omega)
  have hneg : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    hf.comp_injective (fun a b h => by omega)
  rw [tsum_of_nat_of_neg_add_one hpos hneg, hpos.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]

/-- Helper: geometric series `∑'_{n : ℕ} r ^ (n + 1) = r / (1 - r)` for `0 ≤ r < 1`. -/
private lemma tsum_geom_succ_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, r ^ (n + 1)) = r / (1 - r) := by
  have h1 : (fun n : ℕ => r ^ (n + 1)) = fun n : ℕ => r * r ^ n := by
    funext n; rw [pow_succ']
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- Helper: complex geometric series `∑'_{n : ℕ} (r : ℂ) ^ (n + 1) = r / (1 - r)` for `0 ≤ r < 1`. -/
private lemma tsum_geom_succ_complex {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ((r : ℂ) ^ (n + 1))) = (r : ℂ) / (1 - (r : ℂ)) := by
  have h1 : (fun n : ℕ => ((r : ℂ) ^ (n + 1))) = fun n : ℕ => ((r ^ (n + 1) : ℝ) : ℂ) := by
    funext n; push_cast; rfl
  rw [h1, ← Complex.ofReal_tsum, tsum_geom_succ_real hr0 hr1]
  push_cast; rfl

/-- Helper: integral comparison for the Gaussian Riemann sum tail:
    `∑' k : ℕ, h * exp(-((M₀ + 1 + k) h)^2) ≤ exp(-R^2) / (2 R)` whenever `0 < R ≤ M₀ h`. -/
lemma tsum_gaussian_tail_le {h R : ℝ} (hh : 0 < h) (hR : 0 < R) (M₀ : ℕ)
    (hM₀ : R ≤ (M₀ : ℝ) * h) :
    Summable (fun k : ℕ => h * Real.exp (-(((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2)) ∧
    (∑' k : ℕ, h * Real.exp (-(((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2)) ≤
      Real.exp (-R ^ 2) / (2 * R) := by
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, h * Real.exp (-(((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2)) ≤
        Real.exp (-R ^ 2) / (2 * R) := by
    intro N
    have hstep : ∀ k : ℕ,
        h * Real.exp (-(((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2) ≤
          ∫ x : ℝ in ((M₀ + k : ℕ) : ℝ) * h..((M₀ + (k + 1) : ℕ) : ℝ) * h, Real.exp (-x ^ 2) := by
      intro k
      set a : ℝ := ((M₀ + k : ℕ) : ℝ) * h
      set b : ℝ := ((M₀ + (k + 1) : ℕ) : ℝ) * h
      have hba : b - a = h := by simp only [a, b]; push_cast; ring
      have hab : a ≤ b := by linarith
      have ha0 : 0 ≤ a := by positivity
      have hconst : h * Real.exp (-(((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2) =
          ∫ _x : ℝ in a..b, Real.exp (-b ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hba]
        congr 3; simp only [b]; push_cast; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
        ((Real.continuous_exp.comp ((continuous_pow 2).neg)).intervalIntegrable _ _) fun x hx => ?_
      apply Real.exp_le_exp.mpr
      have hx_le : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (le_trans ha0 hx.1) hx.2 2
      linarith
    have hsum_le :
        (∑ k ∈ Finset.range N, h * Real.exp (-(((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2)) ≤
          ∑ k ∈ Finset.range N,
            ∫ x : ℝ in ((M₀ + k : ℕ) : ℝ) * h..((M₀ + (k + 1) : ℕ) : ℝ) * h, Real.exp (-x ^ 2) :=
      Finset.sum_le_sum fun k _ => hstep k
    have hadj :
        (∑ k ∈ Finset.range N,
            ∫ x : ℝ in ((M₀ + k : ℕ) : ℝ) * h..((M₀ + (k + 1) : ℕ) : ℝ) * h, Real.exp (-x ^ 2)) =
          ∫ x : ℝ in ((M₀ + 0 : ℕ) : ℝ) * h..((M₀ + N : ℕ) : ℝ) * h, Real.exp (-x ^ 2) := by
      exact intervalIntegral.sum_integral_adjacent_intervals (f := fun x : ℝ => Real.exp (-x ^ 2))
        (a := fun k : ℕ => ((M₀ + k : ℕ) : ℝ) * h) fun k _ =>
          (Real.continuous_exp.comp ((continuous_pow 2).neg)).intervalIntegrable _ _
    have hA_le_B : ((M₀ + 0 : ℕ) : ℝ) * h ≤ ((M₀ + N : ℕ) : ℝ) * h := by
      have : ((M₀ + 0 : ℕ) : ℝ) ≤ ((M₀ + N : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_left (Nat.zero_le N) M₀
      exact mul_le_mul_of_nonneg_right this hh.le
    have hmono :
        (∫ x : ℝ in ((M₀ + 0 : ℕ) : ℝ) * h..((M₀ + N : ℕ) : ℝ) * h, Real.exp (-x ^ 2)) ≤
          ∫ x : ℝ in ((M₀ + 0 : ℕ) : ℝ) * h..((M₀ + N : ℕ) : ℝ) * h, (x / R) * Real.exp (-x ^ 2) := by
      refine intervalIntegral.integral_mono_on hA_le_B
        ((Real.continuous_exp.comp ((continuous_pow 2).neg)).intervalIntegrable _ _)
        (((continuous_id.div_const R).mul (Real.continuous_exp.comp ((continuous_pow 2).neg))).intervalIntegrable _ _)
        fun x hx => ?_
      have hxR : R ≤ x := le_trans hM₀ (by simpa using hx.1)
      have h1 : 1 ≤ x / R := (one_le_div hR).mpr hxR
      calc Real.exp (-x ^ 2) = 1 * Real.exp (-x ^ 2) := (one_mul _).symm
        _ ≤ (x / R) * Real.exp (-x ^ 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hftc :
        (∫ x : ℝ in ((M₀ + 0 : ℕ) : ℝ) * h..((M₀ + N : ℕ) : ℝ) * h, (x / R) * Real.exp (-x ^ 2)) =
          (-(1 / (2 * R)) * Real.exp (-(((M₀ + N : ℕ) : ℝ) * h) ^ 2)) -
          (-(1 / (2 * R)) * Real.exp (-(((M₀ + 0 : ℕ) : ℝ) * h) ^ 2)) := by
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(1 / (2 * R)) * Real.exp (-t ^ 2))
          ((x / R) * Real.exp (-x ^ 2)) x := by
        intro x
        have hd1 : HasDerivAt (fun t : ℝ => -t ^ 2) (-(2 * x)) x := by
          simpa [neg_one_mul] using (hasDerivAt_pow 2 x).const_mul (-1 : ℝ)
        have hd2 := (hd1.exp).const_mul (-(1 / (2 * R)))
        have hval : -(1 / (2 * R)) * (Real.exp (-x ^ 2) * -(2 * x)) = (x / R) * Real.exp (-x ^ 2) := by
          field_simp [hR.ne']
        rw [hval] at hd2
        exact hd2
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (((continuous_id.div_const R).mul (Real.continuous_exp.comp ((continuous_pow 2).neg))).intervalIntegrable _ _)
    have hfinal :
        (-(1 / (2 * R)) * Real.exp (-(((M₀ + N : ℕ) : ℝ) * h) ^ 2)) -
        (-(1 / (2 * R)) * Real.exp (-(((M₀ + 0 : ℕ) : ℝ) * h) ^ 2)) ≤
          Real.exp (-R ^ 2) / (2 * R) := by
      have hpos1 : 0 ≤ (1 / (2 * R)) * Real.exp (-(((M₀ + N : ℕ) : ℝ) * h) ^ 2) := by positivity
      have hRsq : R ^ 2 ≤ (((M₀ + 0 : ℕ) : ℝ) * h) ^ 2 := by
        simpa using pow_le_pow_left₀ hR.le hM₀ 2
      have hexp_le : Real.exp (-(((M₀ + 0 : ℕ) : ℝ) * h) ^ 2) ≤ Real.exp (-R ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / (2 * R)) * Real.exp (-(((M₀ + 0 : ℕ) : ℝ) * h) ^ 2) ≤
          Real.exp (-R ^ 2) / (2 * R) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hexp_le (by positivity)
      linarith
    linarith
  have hsum : Summable (fun k : ℕ => h * Real.exp (-(((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2)) :=
    summable_of_sum_range_le (fun _ => by positivity) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- Dimensionless exact Gaussian bath correlation function (`Γ₀ = 1`, `W = 1`):
    `J(s, u) = (1 / π) ∫ ω : ℝ, exp(-ω^2) g_u(ω) exp(-i ω s)`. -/
noncomputable def gaussianBathJDimless (β s u : ℝ) : ℂ :=
  ((1 / Real.pi : ℝ) : ℂ) *
    ∫ ω : ℝ, Complex.exp (-((ω : ℂ) ^ 2)) * fermiThermal β u (ω : ℂ) *
      Complex.exp (-I * (ω : ℂ) * (s : ℂ))

/-- Physical Gaussian bath correlation function (`Γ(ω) = Γ₀ exp(-(ω/W)^2)`):
    `J(s, u) = (Γ₀ / π) ∫ ω : ℝ, exp(-(ω/W)^2) g_u(ω) exp(-i ω s)`. -/
noncomputable def gaussianBathJ (Γ₀ W β s u : ℝ) : ℂ :=
  ((Γ₀ / Real.pi : ℝ) : ℂ) *
    ∫ ω : ℝ, Complex.exp (-(((ω / W : ℝ) : ℂ) ^ 2)) * fermiThermal β u (ω : ℂ) *
      Complex.exp (-I * (ω : ℂ) * (s : ℂ))

/-- Dimensionless Matsubara pole weight:
    `c_j = (2 i / β) exp(ν_j^2) / (1 - exp(2 π (ν_j - α) / h))`. -/
noncomputable def poleWeightDimless (β ε : ℝ) (j : ℕ) : ℂ :=
  let νj := matsubaraFreq β j
  (2 * I / (β : ℂ)) * Complex.exp ((νj ^ 2 : ℝ) : ℂ) /
    (1 - Complex.exp ((2 * Real.pi * (νj - alphaParam β ε) / hParam β ε : ℝ) : ℂ))

/-- Dimensionless pole-corrected shifted trapezoidal approximant. -/
noncomputable def gaussianBathJApproxDimless (β ε s u : ℝ) : ℂ :=
  let α := alphaParam β ε
  let h := hParam β ε
  let νs := nuStarParam β ε
  let M₀ := M0Param β ε
  (∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ),
    ((h / Real.pi : ℝ) : ℂ) * Complex.exp (-((m : ℂ) * (h : ℂ) - I * (α : ℂ)) ^ 2) *
      fermiThermal β u ((m : ℂ) * (h : ℂ) - I * (α : ℂ)) *
      Complex.exp (-I * ((m : ℂ) * (h : ℂ) - I * (α : ℂ)) * (s : ℂ))) +
  (∑ j ∈ stripPoleFinset β 0 νs,
    poleWeightDimless β ε j *
      Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
      Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ))

/-- Physical trapezoidal node `ω_m = W (m h - i α)`. -/
noncomputable def trapNode (W β ε : ℝ) (m : ℤ) : ℂ :=
  (W : ℂ) * ((m : ℂ) * (hParam (β * W) ε : ℂ) - I * (alphaParam (β * W) ε : ℂ))

/-- Physical trapezoidal weight `W_m = (Γ₀ W h / π) exp(-(ω_m / W)^2)`. -/
noncomputable def trapWeight (Γ₀ W β ε : ℝ) (m : ℤ) : ℂ :=
  ((Γ₀ * W * hParam (β * W) ε / Real.pi : ℝ) : ℂ) *
    Complex.exp (-((m : ℂ) * (hParam (β * W) ε : ℂ) - I * (alphaParam (β * W) ε : ℂ)) ^ 2)

/-- Physical Matsubara pole index finset `{ j : ℕ | 0 < ν_j < W ν_* }`. -/
noncomputable def poleFinset (β W ε : ℝ) : Finset ℕ :=
  stripPoleFinset (β * W) 0 (nuStarParam (β * W) ε)

/-- Physical Matsubara pole weight `c_j = Γ₀ W * poleWeightDimless (β W) ε j`. -/
noncomputable def poleWeight (Γ₀ W β ε : ℝ) (j : ℕ) : ℂ :=
  ((Γ₀ * W : ℝ) : ℂ) * poleWeightDimless (β * W) ε j

/-- Physical pole-corrected shifted trapezoidal approximant `J_tilde(s, u)`. -/
noncomputable def gaussianBathJApprox (Γ₀ W β ε s u : ℝ) : ℂ :=
  let M₀ := M0Param (β * W) ε
  (∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ),
    trapWeight Γ₀ W β ε m *
      fermiThermal β u (trapNode W β ε m) *
      Complex.exp (-I * trapNode W β ε m * (s : ℂ))) +
  (∑ j ∈ poleFinset β W ε,
    poleWeight Γ₀ W β ε j *
      Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
      Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ))

/-- Helper: `gaussianBathJ Γ₀ W β s u = (Γ₀ * W) * gaussianBathJDimless (β * W) (W * s) (W * u)`. -/
lemma gaussianBathJ_rescale {Γ₀ W β s u : ℝ} (hW : 0 < W) :
    gaussianBathJ Γ₀ W β s u =
      ((Γ₀ * W : ℝ) : ℂ) * gaussianBathJDimless (β * W) (W * s) (W * u) := by
  unfold gaussianBathJ gaussianBathJDimless
  have hsub :
      (∫ ω : ℝ, Complex.exp (-(((ω / W : ℝ) : ℂ) ^ 2)) * fermiThermal β u (ω : ℂ) *
        Complex.exp (-I * (ω : ℂ) * (s : ℂ))) =
      W • ∫ x : ℝ, Complex.exp (-((x : ℂ) ^ 2)) * fermiThermal (β * W) (W * u) (x : ℂ) *
        Complex.exp (-I * (x : ℂ) * ((W * s : ℝ) : ℂ)) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun ω : ℝ => Complex.exp (-(((ω / W : ℝ) : ℂ) ^ 2)) * fermiThermal β u (ω : ℂ) *
        Complex.exp (-I * (ω : ℂ) * (s : ℂ))) W
    rw [abs_of_pos (inv_pos.mpr hW)] at hcomp
    have hsmul : W • (W⁻¹ • ∫ ω : ℝ, Complex.exp (-(((ω / W : ℝ) : ℂ) ^ 2)) *
        fermiThermal β u (ω : ℂ) * Complex.exp (-I * (ω : ℂ) * (s : ℂ))) =
        ∫ ω : ℝ, Complex.exp (-(((ω / W : ℝ) : ℂ) ^ 2)) * fermiThermal β u (ω : ℂ) *
          Complex.exp (-I * (ω : ℂ) * (s : ℂ)) := by
      rw [smul_smul, mul_inv_cancel₀ hW.ne', one_smul]
    rw [← hsmul, ← hcomp]
    apply congrArg (W • ·)
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hmul : W * x / W = x := mul_div_cancel_left₀ x hW.ne'
    rw [hmul]
    simp only [fermiThermal]
    have h1 : (u : ℂ) * ((W * x : ℝ) : ℂ) = ((W * u : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
    have h2 : (β : ℂ) * ((W * x : ℝ) : ℂ) = ((β * W : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
    have h3 : -I * ((W * x : ℝ) : ℂ) * (s : ℂ) = -I * (x : ℂ) * ((W * s : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, h2, h3]
  rw [hsub, Complex.real_smul]
  push_cast
  ring

/-- Helper: `gaussianBathJApprox Γ₀ W β ε s u = (Γ₀ * W) * gaussianBathJApproxDimless (β * W) ε (W * s) (W * u)`. -/
lemma gaussianBathJApprox_rescale {Γ₀ W β ε s u : ℝ} (hW : 0 < W) :
    gaussianBathJApprox Γ₀ W β ε s u =
      ((Γ₀ * W : ℝ) : ℂ) * gaussianBathJApproxDimless (β * W) ε (W * s) (W * u) := by
  unfold gaussianBathJApprox gaussianBathJApproxDimless
  set α : ℝ := alphaParam (β * W) ε
  set h : ℝ := hParam (β * W) ε
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun m _ => ?_
    set z : ℂ := (m : ℂ) * (h : ℂ) - I * (α : ℂ)
    have hW1 : trapWeight Γ₀ W β ε m = ((Γ₀ * W : ℝ) : ℂ) * (((h / Real.pi : ℝ) : ℂ) * Complex.exp (-z ^ 2)) := by
      simp only [trapWeight, z, h, α]; push_cast; ring
    have hNode : trapNode W β ε m = (W : ℂ) * z := rfl
    have hFT : fermiThermal β u ((W : ℂ) * z) = fermiThermal (β * W) (W * u) z := by
      simp only [fermiThermal]
      have h1 : (u : ℂ) * ((W : ℂ) * z) = ((W * u : ℝ) : ℂ) * z := by push_cast; ring
      have h2 : (β : ℂ) * ((W : ℂ) * z) = ((β * W : ℝ) : ℂ) * z := by push_cast; ring
      rw [h1, h2]
    have hExp : Complex.exp (-I * ((W : ℂ) * z) * (s : ℂ)) = Complex.exp (-I * z * ((W * s : ℝ) : ℂ)) := by
      have h3 : -I * ((W : ℂ) * z) * (s : ℂ) = -I * z * ((W * s : ℝ) : ℂ) := by push_cast; ring
      rw [h3]
    rw [hW1, hNode, hFT, hExp]
    ring
  · unfold poleFinset
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [poleWeight, matsubaraFreq]
    have h1 : -I * (u : ℂ) * (((2 * (j : ℝ) + 1) * Real.pi / β : ℝ) : ℂ) =
        -I * ((W * u : ℝ) : ℂ) * (((2 * (j : ℝ) + 1) * Real.pi / (β * W) : ℝ) : ℂ) := by
      push_cast; field_simp [hW.ne']
    have h2 : ((2 * (j : ℝ) + 1) * Real.pi / β * s) =
        ((2 * (j : ℝ) + 1) * Real.pi / (β * W) * (W * s)) := by
      field_simp [hW.ne']
    rw [h1, h2]
    ring

set_option maxHeartbeats 1200000 in
/-- **Dimensionless pole-corrected shifted trapezoidal error bound:**
    For any `β > 0`, `ε ∈ (0, 1/4]`, `s ≥ 0`, and `u ∈ [0, β]`,
    `‖gaussianBathJDimless β s u - gaussianBathJApproxDimless β ε s u‖ ≤ 2 * ε`. -/
theorem gaussian_finite_beta_quadrature_bound_dimless {β ε : ℝ} (hβ : 0 < β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) {s u : ℝ} (hs : 0 ≤ s) (hu : u ∈ Set.Icc 0 β) :
    ‖gaussianBathJDimless β s u - gaussianBathJApproxDimless β ε s u‖ ≤ 2 * ε := by
  set L : ℝ := Real.log (1 / ε)
  set α : ℝ := alphaParam β ε
  set h : ℝ := hParam β ε
  set ν_opt : ℝ := nuOptParam β ε
  set ν_s : ℝ := nuStarParam β ε
  set M₀ : ℕ := M0Param β ε
  have hL_gt1 : 1 < L := log_one_div_gt_one hε0 hε1
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt1
  have hexp_negL : Real.exp (-L) = ε := by
    simp only [L, one_div, Real.log_inv, neg_neg]
    exact Real.exp_log hε0
  obtain ⟨hcos_α, hα_lo, hα_hi, hh_pos, hνopt_eq, _, hcos_νs, hquad_νs, hgap_νs, _, _⟩ :=
    rounding_params_spec hβ hε0 hε1
  have hα_pos : 0 < α :=
    lt_trans (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 3 * L / 32))) hα_lo
  have hα_lt_νs : α < ν_s := by linarith
  have hcos_0 : 0 ≤ Real.cos (β * 0) := by simp
  have h2pi_a_h : 2 * Real.pi * α / h = L := by
    have : h = 2 * Real.pi * α / L := rfl
    rw [this]; field_simp [Real.pi_ne_zero, hα_pos.ne', hL_pos.ne']
  -- Define the integrand `H_k` and `G_k` for each Fourier mode `k : ℤ`.
  let c₀ : ℂ := (u : ℂ) - I * (s : ℂ)
  let ck : ℤ → ℂ := fun k => c₀ - 2 * Real.pi * I * (k : ℂ) / (h : ℂ)
  let Hk : ℤ → ℂ → ℂ := fun k z => Complex.exp (-z ^ 2 + ck k * z)
  let Gk : ℤ → ℂ → ℂ := fun k z => Hk k z / (1 + Complex.exp ((β : ℂ) * z))
  -- The shifted line integrand `ϕ(x) = G₀(x - I α)` and its scaled version `f(t) = ϕ(h t)`.
  let ϕ : ℝ → ℂ := fun x => Gk 0 ((x : ℂ) - I * (α : ℂ))
  let f : ℝ → ℂ := fun t => ϕ (h * t)
  have hGk0_eq : ∀ z : ℂ, Gk 0 z =
      Complex.exp (-z ^ 2) * fermiThermal β u z * Complex.exp (-I * z * (s : ℂ)) := by
    intro z
    simp only [Gk, Hk, ck, c₀, fermiThermal, Int.cast_zero, mul_zero, div_eq_mul_inv]
    have hrearr : Complex.exp (-z ^ 2) * (Complex.exp ((u : ℂ) * z) * (1 + Complex.exp ((β : ℂ) * z))⁻¹) *
        Complex.exp (-I * z * (s : ℂ)) =
        (Complex.exp (-z ^ 2) * Complex.exp ((u : ℂ) * z) * Complex.exp (-I * z * (s : ℂ))) *
        (1 + Complex.exp ((β : ℂ) * z))⁻¹ := by ring
    rw [hrearr, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; ring
  -- Pointwise norm bound on `ϕ(x)`.
  have hϕ_norm : ∀ x : ℝ, ‖ϕ x‖ ≤ Real.exp (α ^ 2 - x ^ 2) := by
    intro x
    simp only [ϕ]
    rw [hGk0_eq]
    rw [norm_mul, norm_mul]
    have hg : ‖fermiThermal β u ((x : ℂ) - I * (α : ℂ))‖ ≤ 1 :=
      fermiThermal_norm_le_one hcos_α hu x
    have hs_bd : ‖Complex.exp (-I * ((x : ℂ) - I * (α : ℂ)) * (s : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-I * ((x : ℂ) - I * (α : ℂ)) * (s : ℂ)).re = -(α * s) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]; nlinarith
    have hgauss : ‖Complex.exp (-((x : ℂ) - I * (α : ℂ)) ^ 2)‖ = Real.exp (α ^ 2 - x ^ 2) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [sq, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    calc ‖Complex.exp (-((x : ℂ) - I * (α : ℂ)) ^ 2)‖ *
          ‖fermiThermal β u ((x : ℂ) - I * (α : ℂ))‖ *
          ‖Complex.exp (-I * ((x : ℂ) - I * (α : ℂ)) * (s : ℂ))‖
        ≤ Real.exp (α ^ 2 - x ^ 2) * 1 * 1 := by
          rw [hgauss]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le) hs_bd (norm_nonneg _)
            (by positivity)
      _ = Real.exp (α ^ 2 - x ^ 2) := by ring
  -- Express `h * 𝓕 f k` in terms of `Gk k`.
  have hFf_eq : ∀ k : ℤ, (h : ℂ) * (𝓕 f (k : ℝ)) =
      Complex.exp ((2 * Real.pi * (k : ℝ) * α / h : ℝ) : ℂ) *
        ∫ x : ℝ, Gk k ((x : ℂ) - I * (α : ℂ)) := by
    intro k
    rw [Real.fourier_eq']
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, f, ϕ]
    have hcomp := Measure.integral_comp_mul_left
      (fun x : ℝ => Complex.exp (((-2 * Real.pi * ((k : ℝ) * (x / h)) : ℝ) : ℂ) * I) *
        Gk 0 ((x : ℂ) - I * (α : ℂ))) h
    rw [abs_of_pos (inv_pos.mpr hh_pos)] at hcomp
    have hEq1 : (fun t : ℝ => Complex.exp (((-2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * I) *
        Gk 0 (((h * t : ℝ) : ℂ) - I * (α : ℂ))) =
        fun t : ℝ => Complex.exp (((-2 * Real.pi * ((k : ℝ) * ((h * t) / h)) : ℝ) : ℂ) * I) *
          Gk 0 (((h * t : ℝ) : ℂ) - I * (α : ℂ)) := by
      funext t; rw [mul_div_cancel_left₀ t hh_pos.ne']
    rw [hEq1, hcomp, Complex.real_smul]
    have hmul : (h : ℂ) * ((h⁻¹ : ℝ) : ℂ) = 1 := by
      push_cast; exact mul_inv_cancel₀ (by exact_mod_cast hh_pos.ne')
    rw [← mul_assoc, hmul, one_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Gk, Hk, ck]
    conv_lhs => rw [← mul_div_assoc, ← Complex.exp_add]
    conv_rhs => rw [← mul_div_assoc, ← Complex.exp_add]
    have hexp_arg : ((-2 * Real.pi * ((k : ℝ) * (x / h)) : ℝ) : ℂ) * I +
        (-((x : ℂ) - I * (α : ℂ)) ^ 2 + (c₀ - 2 * Real.pi * I * (0 : ℤ) / (h : ℂ)) * ((x : ℂ) - I * (α : ℂ))) =
        ((2 * Real.pi * (k : ℝ) * α / h : ℝ) : ℂ) +
        (-((x : ℂ) - I * (α : ℂ)) ^ 2 + (c₀ - 2 * Real.pi * I * (k : ℂ) / (h : ℂ)) * ((x : ℂ) - I * (α : ℂ))) := by
      have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh_pos.ne'
      push_cast
      field_simp [hhC]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hexp_arg]
  -- Evaluate `Hk k (-I * νj)` for any `k : ℤ` and `j : ℕ`.
  have hHk_pole : ∀ (k : ℤ) (j : ℕ),
      Complex.exp ((2 * Real.pi * (k : ℝ) * α / h : ℝ) : ℂ) *
        Hk k (-I * (matsubaraFreq β j : ℂ)) =
      Hk 0 (-I * (matsubaraFreq β j : ℂ)) *
        Complex.exp ((2 * Real.pi * (k : ℝ) * (α - matsubaraFreq β j) / h : ℝ) : ℂ) := by
    intro k j
    simp only [Hk, ck, Int.cast_zero, mul_zero, zero_div, sub_zero]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh_pos.ne'
    push_cast
    field_simp [hhC]
    ring_nf
    rw [Complex.I_sq]
    ring
  -- Also evaluate `Hk 0 (-I * νj)`.
  have hH0_pole : ∀ j : ℕ,
      Hk 0 (-I * (matsubaraFreq β j : ℂ)) =
        Complex.exp (((matsubaraFreq β j) ^ 2 : ℝ) : ℂ) *
          Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
          Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ) := by
    intro j
    simp only [Hk, ck, c₀, Int.cast_zero, mul_zero, zero_div, sub_zero]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  -- Define the shifted-strip remainders `R_neg n` (`k = -(n+1)`) and `R_pos n` (`k = n+1`),
  -- and the pole sets `S_lo = (0, α)`, `S_hi = (α, ν_s)`, `S_all = (0, ν_s)`.
  set S_lo : Finset ℕ := stripPoleFinset β 0 α
  set S_hi : Finset ℕ := stripPoleFinset β α ν_s
  set S_all : Finset ℕ := stripPoleFinset β 0 ν_s
  have hS_disj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := ((mem_stripPoleFinset_iff hβ j).mp hj1).2
    have h2 := ((mem_stripPoleFinset_iff hβ j).mp hj2).1
    linarith
  have hS_union : S_lo ∪ S_hi = S_all := by
    ext j
    simp only [Finset.mem_union, S_lo, S_hi, S_all, mem_stripPoleFinset_iff hβ]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, lt_trans h2 hα_lt_νs⟩
      · exact ⟨lt_trans hα_pos h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hne : matsubaraFreq β j ≠ α := by
        have hsep := matsubara_pole_sep_of_cos_nonneg hβ hcos_α (j : ℤ)
        intro heq
        have h0 : |α - (2 * ((j : ℤ) : ℝ) + 1) * Real.pi / β| = 0 := by
          rw [matsubaraFreq] at heq
          simp only [Int.cast_natCast, heq, sub_self, abs_zero]
        have hpos_sep : 0 < Real.pi / (2 * β) := by positivity
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨h1, hlt⟩
      · right; exact ⟨hgt, h2⟩
  let R_neg : ℕ → ℂ := fun n =>
    Complex.exp ((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α / h : ℝ) : ℂ) *
      ∫ x : ℝ, Gk (-((n + 1 : ℕ) : ℤ)) (x : ℂ)
  let R_pos : ℕ → ℂ := fun n =>
    Complex.exp ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α / h : ℝ) : ℂ) *
      ∫ x : ℝ, Gk (((n + 1 : ℕ) : ℤ)) ((x : ℂ) - I * (ν_s : ℂ))
  -- Norm bounds on `R_neg n` and `R_pos n`: both `≤ √π * ε^(n+1)`.
  have hR_neg_norm : ∀ n : ℕ, ‖R_neg n‖ ≤ Real.sqrt Real.pi * ε ^ (n + 1) := by
    intro n
    simp only [R_neg, norm_mul, Complex.norm_exp, Complex.ofReal_re]
    have hint_bd : ‖∫ x : ℝ, Gk (-((n + 1 : ℕ) : ℤ)) (x : ℂ)‖ ≤ Real.sqrt Real.pi := by
      have hpt : ∀ x : ℝ, ‖Gk (-((n + 1 : ℕ) : ℤ)) (x : ℂ)‖ ≤ Real.exp (-x ^ 2) := by
        intro x
        have hEq : Gk (-((n + 1 : ℕ) : ℤ)) (x : ℂ) =
            Complex.exp (-((x : ℂ) ^ 2)) * fermiThermal β u (x : ℂ) *
              Complex.exp (-I * (x : ℂ) * (s : ℂ)) *
              Complex.exp (2 * Real.pi * I * (((n + 1 : ℕ) : ℂ)) * (x : ℂ) / (h : ℂ)) := by
          simp only [Gk, Hk, ck, c₀, fermiThermal]
          have hrearr : Complex.exp (-((x : ℂ) ^ 2)) *
              (Complex.exp ((u : ℂ) * (x : ℂ)) / (1 + Complex.exp ((β : ℂ) * (x : ℂ)))) *
              Complex.exp (-I * (x : ℂ) * (s : ℂ)) *
              Complex.exp (2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * (x : ℂ) / (h : ℂ)) =
              (Complex.exp (-((x : ℂ) ^ 2)) * Complex.exp ((u : ℂ) * (x : ℂ)) *
                Complex.exp (-I * (x : ℂ) * (s : ℂ)) *
                Complex.exp (2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * (x : ℂ) / (h : ℂ))) /
                (1 + Complex.exp ((β : ℂ) * (x : ℂ))) := by ring
          rw [hrearr]
          congr 1
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast; ring
        rw [hEq, norm_mul, norm_mul, norm_mul]
        have h1 : ‖Complex.exp (-((x : ℂ) ^ 2))‖ = Real.exp (-x ^ 2) := by
          rw [Complex.norm_exp]; congr 1; simp [sq]
        have h2 : ‖fermiThermal β u (x : ℂ)‖ ≤ 1 := by
          simpa using fermiThermal_norm_le_one hcos_0 hu x
        have h3 : ‖Complex.exp (-I * (x : ℂ) * (s : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        have h4 : ‖Complex.exp (2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * (x : ℂ) / (h : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]
          have hre : (2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * (x : ℂ) / (h : ℂ)).re = 0 := by
            have : 2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * (x : ℂ) / (h : ℂ) =
                ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x / h : ℝ) : ℂ) * I := by
              push_cast; ring
            rw [this]; simp
          rw [hre, Real.exp_zero]
        rw [h1, h3, h4, mul_one, mul_one]
        exact mul_le_of_le_one_right (Real.exp_pos _).le h2
      have hgauss_int : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
        simpa [neg_one_mul] using integral_gaussian (1 : ℝ)
      calc ‖∫ x : ℝ, Gk (-((n + 1 : ℕ) : ℤ)) (x : ℂ)‖
          ≤ ∫ x : ℝ, ‖Gk (-((n + 1 : ℕ) : ℤ)) (x : ℂ)‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, Real.exp (-x ^ 2) := by
            refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (by simpa using integrable_exp_neg_mul_sq zero_lt_one) (Filter.Eventually.of_forall hpt)
        _ = Real.sqrt Real.pi := hgauss_int
    have hexp_eq : Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α / h) = ε ^ (n + 1) := by
      have : -2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α / h = ((n + 1 : ℕ) : ℝ) * (-L) := by
        rw [← h2pi_a_h]; ring
      rw [this, Real.exp_natCast_mul, hexp_negL]
    rw [hexp_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right hint_bd (by positivity)
  have hR_pos_norm : ∀ n : ℕ, ‖R_pos n‖ ≤ Real.sqrt Real.pi * ε ^ (n + 1) := by
    intro n
    simp only [R_pos, norm_mul, Complex.norm_exp, Complex.ofReal_re]
    have hint_bd : ‖∫ x : ℝ, Gk (((n + 1 : ℕ) : ℤ)) ((x : ℂ) - I * (ν_s : ℂ))‖ ≤
        Real.exp (ν_s ^ 2 - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h) * Real.sqrt Real.pi := by
      have hpt : ∀ x : ℝ, ‖Gk (((n + 1 : ℕ) : ℤ)) ((x : ℂ) - I * (ν_s : ℂ))‖ ≤
          Real.exp (ν_s ^ 2 - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h) * Real.exp (-x ^ 2) := by
        intro x
        set z : ℂ := (x : ℂ) - I * (ν_s : ℂ)
        have hEq : Gk (((n + 1 : ℕ) : ℤ)) z =
            Complex.exp (-z ^ 2) * fermiThermal β u z * Complex.exp (-I * z * (s : ℂ)) *
              Complex.exp (-2 * Real.pi * I * (((n + 1 : ℕ) : ℂ)) * z / (h : ℂ)) := by
          simp only [Gk, Hk, ck, c₀, fermiThermal]
          have hrearr : Complex.exp (-z ^ 2) *
              (Complex.exp ((u : ℂ) * z) / (1 + Complex.exp ((β : ℂ) * z))) *
              Complex.exp (-I * z * (s : ℂ)) *
              Complex.exp (-2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * z / (h : ℂ)) =
              (Complex.exp (-z ^ 2) * Complex.exp ((u : ℂ) * z) *
                Complex.exp (-I * z * (s : ℂ)) *
                Complex.exp (-2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * z / (h : ℂ))) /
                (1 + Complex.exp ((β : ℂ) * z)) := by ring
          rw [hrearr]
          congr 1
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast; ring
        rw [hEq, norm_mul, norm_mul, norm_mul]
        have h1 : ‖Complex.exp (-z ^ 2)‖ = Real.exp (ν_s ^ 2 - x ^ 2) := by
          rw [Complex.norm_exp]; congr 1
          simp only [z, sq, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.sub_re,
            Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        have h2 : ‖fermiThermal β u z‖ ≤ 1 := fermiThermal_norm_le_one hcos_νs hu x
        have h3 : ‖Complex.exp (-I * z * (s : ℂ))‖ ≤ 1 := by
          rw [Complex.norm_exp, Real.exp_le_one_iff]
          have hre : (-I * z * (s : ℂ)).re = -(ν_s * s) := by
            simp [z, Complex.mul_re, Complex.mul_im]
          rw [hre]; nlinarith [hα_pos, hα_lt_νs]
        have h4 : ‖Complex.exp (-2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * z / (h : ℂ))‖ =
            Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h) := by
          rw [Complex.norm_exp]; congr 1
          have harg : -2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) * z / (h : ℂ) =
              ((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h : ℝ) : ℂ) +
              ((-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x / h : ℝ) : ℂ) * I := by
            simp only [z]; push_cast
            have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh_pos.ne'
            field_simp [hhC]; ring_nf; rw [Complex.I_sq]; ring
          rw [harg]; simp
        rw [h1, h4]
        calc Real.exp (ν_s ^ 2 - x ^ 2) * ‖fermiThermal β u z‖ *
              ‖Complex.exp (-I * z * (s : ℂ))‖ *
              Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h)
            ≤ Real.exp (ν_s ^ 2 - x ^ 2) * 1 * 1 *
              Real.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h) := by
              have h12 : Real.exp (ν_s ^ 2 - x ^ 2) * ‖fermiThermal β u z‖ *
                  ‖Complex.exp (-I * z * (s : ℂ))‖ ≤ Real.exp (ν_s ^ 2 - x ^ 2) * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) h3 (norm_nonneg _)
                  (by positivity)
              exact mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
          _ = Real.exp (ν_s ^ 2 - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h) * Real.exp (-x ^ 2) := by
              rw [mul_one, mul_one, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hgauss_int : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
        simpa [neg_one_mul] using integral_gaussian (1 : ℝ)
      calc ‖∫ x : ℝ, Gk (((n + 1 : ℕ) : ℤ)) ((x : ℂ) - I * (ν_s : ℂ))‖
          ≤ ∫ x : ℝ, ‖Gk (((n + 1 : ℕ) : ℤ)) ((x : ℂ) - I * (ν_s : ℂ))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, Real.exp (ν_s ^ 2 - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h) * Real.exp (-x ^ 2) := by
            have hg_int : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
              simpa [neg_one_mul] using integrable_exp_neg_mul_sq zero_lt_one
            refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hg_int.const_mul _) (Filter.Eventually.of_forall hpt)
        _ = Real.exp (ν_s ^ 2 - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h) * Real.sqrt Real.pi := by
            rw [MeasureTheory.integral_const_mul, hgauss_int]
    have hexp_le : Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α / h) *
        Real.exp (ν_s ^ 2 - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h) ≤ ε ^ (n + 1) := by
      rw [← Real.exp_add, ← hexp_negL, ← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have hstep : 2 * Real.pi * (ν_s - α) / h ≥ (5 / 3) * L := by
        have h1 : 2 * Real.pi * ((5 / 3) * α) / h = (5 / 3) * L := by rw [← h2pi_a_h]; ring
        have h2 : 2 * Real.pi * ((5 / 3) * α) / h ≤ 2 * Real.pi * (ν_s - α) / h :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap_νs (by positivity)) hh_pos.le
        linarith
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hdecomp : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α / h +
          (ν_s ^ 2 - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h) =
          (ν_s ^ 2 - 2 * Real.pi * (ν_s - α) / h) - (n : ℝ) * (2 * Real.pi * (ν_s - α) / h) := by
        push_cast; ring
      rw [hdecomp]
      have hmul : (n : ℝ) * ((5 / 3) * L) ≤ (n : ℝ) * (2 * Real.pi * (ν_s - α) / h) :=
        mul_le_mul_of_nonneg_left hstep hn0
      push_cast
      nlinarith
    calc Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α / h) *
          ‖∫ x : ℝ, Gk (((n + 1 : ℕ) : ℤ)) ((x : ℂ) - I * (ν_s : ℂ))‖
        ≤ Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α / h) *
          (Real.exp (ν_s ^ 2 - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h) * Real.sqrt Real.pi) :=
          mul_le_mul_of_nonneg_left hint_bd (Real.exp_pos _).le
      _ = (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * α / h) *
          Real.exp (ν_s ^ 2 - 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ν_s / h)) * Real.sqrt Real.pi := by ring
      _ ≤ ε ^ (n + 1) * Real.sqrt Real.pi := mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg _)
      _ = Real.sqrt Real.pi * ε ^ (n + 1) := mul_comm _ _
  -- Shift every Fourier mode using `horizontal_strip_residue_shift`!
  have hFf_zero : (h : ℂ) * (𝓕 f (0 : ℝ)) =
      (∫ x : ℝ, Gk 0 (x : ℂ)) -
        (2 * Real.pi * I / (β : ℂ)) * ∑ j ∈ S_lo, Hk 0 (-I * (matsubaraFreq β j : ℂ)) := by
    have h0 := hFf_eq 0
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero, Complex.exp_zero,
      one_mul] at h0
    have hshift := horizontal_strip_residue_shift hβ le_rfl hα_pos hcos_0 hcos_α (ck 0)
    simp only [Complex.ofReal_zero, mul_zero, sub_zero] at hshift
    rw [h0]
    linear_combination -hshift
  have hFf_neg : ∀ n : ℕ, (h : ℂ) * (𝓕 f ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) =
      R_neg n - (2 * Real.pi * I / (β : ℂ)) *
        ∑ j ∈ S_lo, Hk 0 (-I * (matsubaraFreq β j : ℂ)) *
          ((Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) ^ (n + 1) := by
    intro n
    have hk := hFf_eq (-((n + 1 : ℕ) : ℤ))
    have hshift := horizontal_strip_residue_shift hβ le_rfl hα_pos hcos_0 hcos_α
      (ck (-((n + 1 : ℕ) : ℤ)))
    simp only [Complex.ofReal_zero, mul_zero, sub_zero] at hshift
    have hint_eq : (∫ x : ℝ, Gk (-((n + 1 : ℕ) : ℤ)) ((x : ℂ) - I * (α : ℂ))) =
        (∫ x : ℝ, Gk (-((n + 1 : ℕ) : ℤ)) (x : ℂ)) -
          (2 * Real.pi * I / (β : ℂ)) *
            ∑ j ∈ S_lo, Hk (-((n + 1 : ℕ) : ℤ)) (-I * (matsubaraFreq β j : ℂ)) := by
      linear_combination -hshift
    rw [hk, hint_eq, mul_sub]
    apply congrArg₂ (· - ·)
    · simp only [R_neg]
      apply congrArg (· * ∫ x : ℝ, Gk (-((n + 1 : ℕ) : ℤ)) (x : ℂ))
      congr 2; push_cast; ring
    · rw [mul_left_comm, Finset.mul_sum]
      apply congrArg ((2 * Real.pi * I / (β : ℂ)) * ·)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hHk_pole]
      apply congrArg (Hk 0 (-I * (matsubaraFreq β j : ℂ)) * ·)
      rw [← Complex.ofReal_pow, ← Complex.ofReal_exp, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
  have hFf_pos : ∀ n : ℕ, (h : ℂ) * (𝓕 f ((((n + 1 : ℕ) : ℤ) : ℝ))) =
      R_pos n + (2 * Real.pi * I / (β : ℂ)) *
        ∑ j ∈ S_hi, Hk 0 (-I * (matsubaraFreq β j : ℂ)) *
          ((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) ^ (n + 1) := by
    intro n
    have hk := hFf_eq (((n + 1 : ℕ) : ℤ))
    have hshift := horizontal_strip_residue_shift hβ hα_pos.le hα_lt_νs hcos_α hcos_νs
      (ck (((n + 1 : ℕ) : ℤ)))
    rw [hk, hshift, mul_add]
    apply congrArg₂ (· + ·)
    · simp only [R_pos, Int.cast_natCast]; rfl
    · rw [mul_left_comm, Finset.mul_sum]
      apply congrArg ((2 * Real.pi * I / (β : ℂ)) * ·)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hHk_pole]
      apply congrArg (Hk 0 (-I * (matsubaraFreq β j : ℂ)) * ·)
      rw [← Complex.ofReal_pow, ← Complex.ofReal_exp, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
  -- Summability of `R_neg`, `R_pos`, and the Fourier modes `k ↦ 𝓕 f k`.
  have hR_neg_summable : Summable R_neg := by
    refine Summable.of_norm ?_
    have hgeom : Summable (fun n : ℕ => Real.sqrt Real.pi * ε ^ (n + 1)) := by
      simpa [pow_succ'] using
        ((summable_geometric_of_lt_one hε0.le (by linarith)).mul_left ε).mul_left (Real.sqrt Real.pi)
    exact hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hR_neg_norm
  have hR_pos_summable : Summable R_pos := by
    refine Summable.of_norm ?_
    have hgeom : Summable (fun n : ℕ => Real.sqrt Real.pi * ε ^ (n + 1)) := by
      simpa [pow_succ'] using
        ((summable_geometric_of_lt_one hε0.le (by linarith)).mul_left ε).mul_left (Real.sqrt Real.pi)
    exact hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hR_pos_norm
  have hlo_summable : ∀ j ∈ S_lo, Summable (fun n : ℕ =>
      Hk 0 (-I * (matsubaraFreq β j : ℂ)) *
        ((Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) ^ (n + 1)) := by
    intro j hj
    have hlt : matsubaraFreq β j < α := ((mem_stripPoleFinset_iff hβ j).mp hj).2
    have hr1 : Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hh_pos)
    have hnorm : ‖((Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hr1
    have hg : Summable (fun n : ℕ =>
        ((Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) ^ (n + 1)) := by
      simpa [pow_succ'] using (summable_geometric_of_norm_lt_one hnorm).mul_left _
    exact hg.mul_left _
  have hhi_summable : ∀ j ∈ S_hi, Summable (fun n : ℕ =>
      Hk 0 (-I * (matsubaraFreq β j : ℂ)) *
        ((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) ^ (n + 1)) := by
    intro j hj
    have hgt : α < matsubaraFreq β j := ((mem_stripPoleFinset_iff hβ j).mp hj).1
    have hr1 : Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hh_pos)
    have hnorm : ‖((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hr1
    have hg : Summable (fun n : ℕ =>
        ((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) ^ (n + 1)) := by
      simpa [pow_succ'] using (summable_geometric_of_norm_lt_one hnorm).mul_left _
    exact hg.mul_left _
  have hsum_hi : Summable (fun n : ℕ => ∑ j ∈ S_hi, Hk 0 (-I * (matsubaraFreq β j : ℂ)) *
      ((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) ^ (n + 1)) := by
    refine (summable_sum hhi_summable).congr fun n => ?_; simp
  have hsum_lo : Summable (fun n : ℕ => ∑ j ∈ S_lo, Hk 0 (-I * (matsubaraFreq β j : ℂ)) *
      ((Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) ^ (n + 1)) := by
    refine (summable_sum hlo_summable).congr fun n => ?_; simp
  have hhFf_summable : Summable (fun k : ℤ => (h : ℂ) * 𝓕 f (k : ℝ)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · rw [← summable_nat_add_iff 1]
      refine (hR_pos_summable.add (hsum_hi.mul_left (2 * Real.pi * I / (β : ℂ)))).congr fun n => ?_
      simpa [Int.cast_natCast] using (hFf_pos n).symm
    · rw [← summable_nat_add_iff 1]
      refine (hR_neg_summable.sub (hsum_lo.mul_left (2 * Real.pi * I / (β : ℂ)))).congr fun n => ?_
      simpa [Int.cast_neg, Int.cast_natCast] using (hFf_neg n).symm
  have hFf_summable : Summable (fun k : ℤ => 𝓕 f (k : ℝ)) := by
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh_pos.ne'
    simpa [← mul_assoc, inv_mul_cancel₀ hhC] using hhFf_summable.mul_left ((h : ℂ)⁻¹)
  -- Apply Poisson summation to `f(t) = ϕ(h t)` at `x = 0`!
  have hf_cont : Continuous f := by
    have hline : Continuous (fun t : ℝ => ((h * t : ℝ) : ℂ) - I * (α : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).sub continuous_const
    have hnum : Continuous (fun t : ℝ => Hk 0 (((h * t : ℝ) : ℂ) - I * (α : ℂ))) :=
      Complex.continuous_exp.comp (((hline.pow 2).neg).add (continuous_const.mul hline))
    have hden : Continuous (fun t : ℝ => 1 + Complex.exp ((β : ℂ) * (((h * t : ℝ) : ℂ) - I * (α : ℂ)))) :=
      continuous_const.add (Complex.continuous_exp.comp (continuous_const.mul hline))
    show Continuous (fun t : ℝ => Hk 0 (((h * t : ℝ) : ℂ) - I * (α : ℂ)) /
      (1 + Complex.exp ((β : ℂ) * (((h * t : ℝ) : ℂ) - I * (α : ℂ)))))
    simp_rw [div_eq_mul_inv]
    exact hnum.mul (hden.inv₀ fun t => one_add_exp_ne_zero_of_cos_nonneg hcos_α (h * t))
  have hf_decay : f =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.exp (α ^ 2) / h ^ 2, ?_⟩
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    have hpt : ∀ t : ℝ, 1 ≤ |t| → ‖f t‖ ≤ (Real.exp (α ^ 2) / h ^ 2) * ‖|t| ^ (-(2 : ℝ))‖ := by
      intro t ht
      have ht0 : t ≠ 0 := fun h0 => by rw [h0, abs_zero] at ht; linarith
      have h1 : ‖f t‖ ≤ Real.exp (α ^ 2 - (h * t) ^ 2) := hϕ_norm (h * t)
      have h2 : (h * t) ^ 2 ≤ Real.exp ((h * t) ^ 2) := by linarith [Real.add_one_le_exp ((h * t) ^ 2)]
      have h3 : Real.exp (-(h * t) ^ 2) ≤ 1 / (h * t) ^ 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) h2
      have h4 : ‖|t| ^ (-(2 : ℝ))‖ = 1 / t ^ 2 := by
        rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg t),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, inv_eq_one_div]
      rw [h4]
      calc ‖f t‖ ≤ Real.exp (α ^ 2 - (h * t) ^ 2) := h1
        _ = Real.exp (α ^ 2) * Real.exp (-(h * t) ^ 2) := by rw [sub_eq_add_neg, Real.exp_add]
        _ ≤ Real.exp (α ^ 2) * (1 / (h * t) ^ 2) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = (Real.exp (α ^ 2) / h ^ 2) * (1 / t ^ 2) := by field_simp [hh_pos.ne', ht0]
    constructor
    · filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with t ht
      exact hpt t (by rw [abs_of_nonpos (by linarith)]; linarith)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      exact hpt t (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hpoiss := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont one_lt_two
    hf_decay hFf_summable 0
  have hpoiss0 : ∑' m : ℤ, f (m : ℝ) = ∑' k : ℤ, 𝓕 f (k : ℝ) := by
    have hf0 : ∀ k : ℤ, AddCircle.fourier k ((0 : ℝ) : UnitAddCircle) = 1 := by
      intro k; rw [AddCircle.fourier_coe_apply]; simp
    simpa [zero_add, hf0] using hpoiss
  -- Multiply Poisson summation by `h / π` and simplify the RHS using our shifted Fourier modes!
  have hpoiss_scaled :
      ((h / Real.pi : ℝ) : ℂ) * (∑' m : ℤ, f (m : ℝ)) =
        ((1 / Real.pi : ℝ) : ℂ) * (∑' k : ℤ, (h : ℂ) * 𝓕 f (k : ℝ)) := by
    rw [tsum_mul_left, ← mul_assoc, hpoiss0]
    apply congrArg (· * ∑' k : ℤ, 𝓕 f (k : ℝ))
    push_cast; ring
  have hsum_Fk :
      (∑' k : ℤ, (h : ℂ) * 𝓕 f (k : ℝ)) =
        (∫ x : ℝ, Gk 0 (x : ℂ)) +
        (∑' n : ℕ, R_pos n) + (∑' n : ℕ, R_neg n) -
        ((Real.pi : ℂ) * ∑ j ∈ S_all,
          poleWeightDimless β ε j *
            Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
            Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ)) := by
    rw [tsum_int_split' hhFf_summable, Int.cast_zero, hFf_zero]
    have hpos_sum : (∑' n : ℕ, (h : ℂ) * 𝓕 f (((n + 1 : ℕ) : ℤ) : ℝ)) =
        (∑' n : ℕ, R_pos n) + (2 * Real.pi * I / (β : ℂ)) *
          ∑ j ∈ S_hi, Hk 0 (-I * (matsubaraFreq β j : ℂ)) *
            ((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) /
            (1 - ((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ)) := by
      simp_rw [hFf_pos]
      rw [hR_pos_summable.tsum_add (hsum_hi.mul_left _), tsum_mul_left,
        Summable.tsum_finsetSum hhi_summable]
      apply congrArg₂ (· + ·) rfl
      apply congrArg ((2 * Real.pi * I / (β : ℂ)) * ·)
      refine Finset.sum_congr rfl fun j hj => ?_
      have hgt : α < matsubaraFreq β j := ((mem_stripPoleFinset_iff hβ j).mp hj).1
      have hr1 : Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hh_pos)
      rw [tsum_mul_left, tsum_geom_succ_complex (Real.exp_pos _).le hr1, ← mul_div_assoc]
    have hneg_sum : (∑' n : ℕ, (h : ℂ) * 𝓕 f ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) =
        (∑' n : ℕ, R_neg n) - (2 * Real.pi * I / (β : ℂ)) *
          ∑ j ∈ S_lo, Hk 0 (-I * (matsubaraFreq β j : ℂ)) *
            ((Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) /
            (1 - ((Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ)) := by
      simp_rw [hFf_neg]
      rw [hR_neg_summable.tsum_sub (hsum_lo.mul_left _), tsum_mul_left,
        Summable.tsum_finsetSum hlo_summable]
      apply congrArg₂ (· - ·) rfl
      apply congrArg ((2 * Real.pi * I / (β : ℂ)) * ·)
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : matsubaraFreq β j < α := ((mem_stripPoleFinset_iff hβ j).mp hj).2
      have hr1 : Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hh_pos)
      rw [tsum_mul_left, tsum_geom_succ_complex (Real.exp_pos _).le hr1, ← mul_div_assoc]
    rw [hpos_sum, hneg_sum]
    -- Combine the `S_lo` and `S_hi` pole sums into `-π * ∑ j ∈ S_all, poleWeightDimless ...`!
    have hlo_comb :
        (2 * Real.pi * I / (β : ℂ)) * ∑ j ∈ S_lo, Hk 0 (-I * (matsubaraFreq β j : ℂ)) +
        (2 * Real.pi * I / (β : ℂ)) * ∑ j ∈ S_lo, Hk 0 (-I * (matsubaraFreq β j : ℂ)) *
          ((Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) /
          (1 - ((Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ)) =
        (Real.pi : ℂ) * ∑ j ∈ S_lo,
          poleWeightDimless β ε j *
            Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
            Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : matsubaraFreq β j < α := ((mem_stripPoleFinset_iff hβ j).mp hj).2
      set q : ℝ := Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h)
      have hq_lt1 : q < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hh_pos)
      have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hq_cast : Complex.exp ((2 * Real.pi * (matsubaraFreq β j - α) / h : ℝ) : ℂ) = (q : ℂ) :=
        (Complex.ofReal_exp _).symm
      simp only [poleWeightDimless, hH0_pole]
      change (2 * (Real.pi : ℂ) * I / (β : ℂ)) *
          (Complex.exp (((matsubaraFreq β j) ^ 2 : ℝ) : ℂ) *
            Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
            Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ) +
          Complex.exp (((matsubaraFreq β j) ^ 2 : ℝ) : ℂ) *
            Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
            Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ) * (q : ℂ) / (1 - (q : ℂ))) =
        (Real.pi : ℂ) * ((2 * I / (β : ℂ)) * Complex.exp (((matsubaraFreq β j) ^ 2 : ℝ) : ℂ) /
          (1 - Complex.exp ((2 * Real.pi * (matsubaraFreq β j - α) / h : ℝ) : ℂ)) *
          Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
          Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ))
      rw [hq_cast]
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      field_simp [h1q, hβC]
      ring
    have hhi_comb :
        (2 * Real.pi * I / (β : ℂ)) * ∑ j ∈ S_hi, Hk 0 (-I * (matsubaraFreq β j : ℂ)) *
          ((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) /
          (1 - ((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ)) =
        -((Real.pi : ℂ) * ∑ j ∈ S_hi,
          poleWeightDimless β ε j *
            Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
            Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ)) := by
      rw [← neg_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hgt : α < matsubaraFreq β j := ((mem_stripPoleFinset_iff hβ j).mp hj).1
      set q : ℝ := Real.exp (2 * Real.pi * (matsubaraFreq β j - α) / h)
      have hq_gt1 : 1 < q :=
        Real.one_lt_exp_iff.mpr (div_pos (by nlinarith [Real.pi_pos]) hh_pos)
      have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
      have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hqinv : ((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) = (q : ℂ)⁻¹ := by
        have : -2 * Real.pi * (matsubaraFreq β j - α) / h = -(2 * Real.pi * (matsubaraFreq β j - α) / h) := by
          ring
        rw [this, Real.exp_neg, Complex.ofReal_inv]
      have h1qinv : (1 : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
        have hlt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      have hq_cast : Complex.exp ((2 * Real.pi * (matsubaraFreq β j - α) / h : ℝ) : ℂ) = (q : ℂ) :=
        (Complex.ofReal_exp _).symm
      simp only [poleWeightDimless, hH0_pole]
      change (2 * (Real.pi : ℂ) * I / (β : ℂ)) *
          (Complex.exp (((matsubaraFreq β j) ^ 2 : ℝ) : ℂ) *
            Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
            Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ) *
            ((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ) /
            (1 - ((Real.exp (-2 * Real.pi * (matsubaraFreq β j - α) / h) : ℝ) : ℂ))) =
        -(Real.pi : ℂ) * ((2 * I / (β : ℂ)) * Complex.exp (((matsubaraFreq β j) ^ 2 : ℝ) : ℂ) /
          (1 - Complex.exp ((2 * Real.pi * (matsubaraFreq β j - α) / h : ℝ) : ℂ)) *
          Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
          Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ))
      rw [hqinv, hq_cast]
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      have hqsub1 : (q : ℂ) - 1 ≠ 0 := fun h0 => h1q (by linear_combination -h0)
      have h1qinv_eq : (1 : ℂ) - (q : ℂ)⁻¹ = ((q : ℂ) - 1) / (q : ℂ) := by
        field_simp [hq_ne]
      rw [h1qinv_eq]
      field_simp [hq_ne, h1q, hqsub1, hβC]
      ring
    rw [← hS_union, Finset.sum_union hS_disj, mul_add]
    linear_combination hhi_comb - hlo_comb
  -- Therefore `gaussianBathJDimless β s u - (T_∞ + poleSum) = -(1/π) (∑' R_pos + ∑' R_neg)`.
  have hJ_eq : gaussianBathJDimless β s u = ((1 / Real.pi : ℝ) : ℂ) * ∫ x : ℝ, Gk 0 (x : ℂ) := by
    unfold gaussianBathJDimless
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => (hGk0_eq (x : ℂ)).symm)
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hdecomp :
      gaussianBathJDimless β s u - gaussianBathJApproxDimless β ε s u =
        (((h / Real.pi : ℝ) : ℂ) * (∑' m : ℤ, f (m : ℝ)) -
          ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), ((h / Real.pi : ℝ) : ℂ) * f (m : ℝ)) -
        ((1 / Real.pi : ℝ) : ℂ) * ((∑' n : ℕ, R_pos n) + (∑' n : ℕ, R_neg n)) := by
    have htrap_eq :
        (∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), ((h / Real.pi : ℝ) : ℂ) * f (m : ℝ)) =
        ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ),
          ((h / Real.pi : ℝ) : ℂ) * Complex.exp (-((m : ℂ) * (h : ℂ) - I * (α : ℂ)) ^ 2) *
            fermiThermal β u ((m : ℂ) * (h : ℂ) - I * (α : ℂ)) *
            Complex.exp (-I * ((m : ℂ) * (h : ℂ) - I * (α : ℂ)) * (s : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f, ϕ, hGk0_eq]
      have hmh : (((h * (m : ℝ) : ℝ) : ℂ) - I * (α : ℂ)) = (m : ℂ) * (h : ℂ) - I * (α : ℂ) := by
        push_cast; ring
      rw [hmh]; ring
    have hpoiss_rearr :
        ((h / Real.pi : ℝ) : ℂ) * (∑' m : ℤ, f (m : ℝ)) =
          gaussianBathJDimless β s u +
          ((1 / Real.pi : ℝ) : ℂ) * ((∑' n : ℕ, R_pos n) + (∑' n : ℕ, R_neg n)) -
          ∑ j ∈ S_all, poleWeightDimless β ε j *
            Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
            Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ) := by
      have hmul_pi : ((1 / Real.pi : ℝ) : ℂ) * (Real.pi : ℂ) = 1 := by
        push_cast; exact one_div_mul_cancel hpiC
      rw [hpoiss_scaled, hsum_Fk, hJ_eq, mul_sub, mul_add, mul_add, ← mul_assoc, hmul_pi, one_mul]
      ring
    change gaussianBathJDimless β s u -
        ((∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ),
          ((h / Real.pi : ℝ) : ℂ) * Complex.exp (-((m : ℂ) * (h : ℂ) - I * (α : ℂ)) ^ 2) *
            fermiThermal β u ((m : ℂ) * (h : ℂ) - I * (α : ℂ)) *
            Complex.exp (-I * ((m : ℂ) * (h : ℂ) - I * (α : ℂ)) * (s : ℂ))) +
        (∑ j ∈ S_all, poleWeightDimless β ε j *
          Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
          Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ))) = _
    rw [← htrap_eq]
    linear_combination -hpoiss_rearr
  -- Bound 1: Aliasing remainder `‖(1/π) (∑' R_pos + ∑' R_neg)‖ ≤ (8 / (3 √π)) * ε`.
  have halias_bd :
      ‖((1 / Real.pi : ℝ) : ℂ) * ((∑' n : ℕ, R_pos n) + (∑' n : ℕ, R_neg n))‖ ≤
        (8 / (3 * Real.sqrt Real.pi)) * ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hgeom : Summable (fun n : ℕ => Real.sqrt Real.pi * ε ^ (n + 1)) := by
      simpa [pow_succ'] using
        ((summable_geometric_of_lt_one hε0.le (by linarith)).mul_left ε).mul_left (Real.sqrt Real.pi)
    have hgeom_val : (∑' n : ℕ, Real.sqrt Real.pi * ε ^ (n + 1)) =
        Real.sqrt Real.pi * (ε / (1 - ε)) := by
      rw [tsum_mul_left, tsum_geom_succ_real hε0.le (by linarith)]
    have hp : ‖∑' n : ℕ, R_pos n‖ ≤ Real.sqrt Real.pi * (ε / (1 - ε)) :=
      (norm_tsum_le_tsum_norm hR_pos_summable.norm).trans
        ((Summable.tsum_le_tsum hR_pos_norm hR_pos_summable.norm hgeom).trans_eq hgeom_val)
    have hn : ‖∑' n : ℕ, R_neg n‖ ≤ Real.sqrt Real.pi * (ε / (1 - ε)) :=
      (norm_tsum_le_tsum_norm hR_neg_summable.norm).trans
        ((Summable.tsum_le_tsum hR_neg_norm hR_neg_summable.norm hgeom).trans_eq hgeom_val)
    have hsum_bd : ‖(∑' n : ℕ, R_pos n) + (∑' n : ℕ, R_neg n)‖ ≤
        2 * Real.sqrt Real.pi * (ε / (1 - ε)) := by
      calc ‖(∑' n : ℕ, R_pos n) + (∑' n : ℕ, R_neg n)‖
          ≤ ‖∑' n : ℕ, R_pos n‖ + ‖∑' n : ℕ, R_neg n‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have h1 : (1 / Real.pi) * (2 * Real.sqrt Real.pi * (ε / (1 - ε))) =
        (2 / Real.sqrt Real.pi) * (ε / (1 - ε)) := by
      have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']
      rw [hsq]
    have h2 : ε / (1 - ε) ≤ (4 / 3) * ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - ε)]; nlinarith
    calc (1 / Real.pi) * ‖(∑' n : ℕ, R_pos n) + (∑' n : ℕ, R_neg n)‖
        ≤ (1 / Real.pi) * (2 * Real.sqrt Real.pi * (ε / (1 - ε))) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = (2 / Real.sqrt Real.pi) * (ε / (1 - ε)) := h1
      _ ≤ (2 / Real.sqrt Real.pi) * ((4 / 3) * ε) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (8 / (3 * Real.sqrt Real.pi)) * ε := by ring
  -- Bound 2: Truncation tail `≤ (1 / Real.pi) * ε`.
  have htail_bd :
      ‖((h / Real.pi : ℝ) : ℂ) * (∑' m : ℤ, f (m : ℝ)) -
        ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), ((h / Real.pi : ℝ) : ℂ) * f (m : ℝ)‖ ≤
        (1 / Real.pi) * ε := by
    set R : ℝ := Real.sqrt (L + α ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_le : R ≤ (M₀ : ℝ) * h := (div_le_iff₀ hh_pos).mp (Nat.le_ceil (R / h))
    obtain ⟨htail_sum, htail_le⟩ := tsum_gaussian_tail_le hh_pos hR_pos M₀ hR_le
    let g : ℤ → ℂ := fun m => ((h / Real.pi : ℝ) : ℂ) * f (m : ℝ)
    have hg_norm : ∀ m : ℤ, ‖g m‖ ≤ (1 / Real.pi) * Real.exp (α ^ 2) * (h * Real.exp (-((m : ℝ) * h) ^ 2)) := by
      intro m
      simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ h / Real.pi)]
      calc (h / Real.pi) * ‖f (m : ℝ)‖
          ≤ (h / Real.pi) * Real.exp (α ^ 2 - (h * (m : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (hϕ_norm (h * (m : ℝ))) (by positivity)
        _ = (1 / Real.pi) * Real.exp (α ^ 2) * (h * Real.exp (-((m : ℝ) * h) ^ 2)) := by
            rw [sub_eq_add_neg, Real.exp_add, mul_comm h (m : ℝ)]; ring
    have hg_summable : Summable g := by
      refine Summable.of_norm ?_
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · rw [← summable_nat_add_iff (M₀ + 1)]
        refine (htail_sum.mul_left ((1 / Real.pi) * Real.exp (α ^ 2))).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun k => ?_
        have h1 := hg_norm ((k + (M₀ + 1) : ℕ) : ℤ)
        have hcast : (((k + (M₀ + 1) : ℕ) : ℤ) : ℝ) = ((M₀ + 1 + k : ℕ) : ℝ) := by
          push_cast; ring
        rwa [hcast] at h1
      · rw [← summable_nat_add_iff (M₀ + 1)]
        refine (htail_sum.mul_left ((1 / Real.pi) * Real.exp (α ^ 2))).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun k => ?_
        have h1 := hg_norm (-((k + (M₀ + 1) : ℕ) : ℤ))
        simp only [Int.cast_neg, Int.cast_natCast] at h1
        have hcast : (-((k + (M₀ + 1) : ℕ) : ℝ) * h) ^ 2 = (((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2 := by
          push_cast; ring
        rwa [hcast] at h1
    have hsplit : ∑' m : ℤ, g m =
        (∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), g m) +
        (∑' k : ℕ, g ((M₀ + 1 + k : ℕ) : ℤ)) +
        (∑' k : ℕ, g (-((M₀ + 1 + k : ℕ) : ℤ))) := by
      rw [tsum_int_split' hg_summable]
      have hp : Summable (fun n : ℕ => g ((n + 1 : ℕ) : ℤ)) :=
        hg_summable.comp_injective (fun a b h => by omega)
      have hn : Summable (fun n : ℕ => g (-((n + 1 : ℕ) : ℤ))) :=
        hg_summable.comp_injective (fun a b h => by omega)
      rw [← hp.sum_add_tsum_nat_add M₀, ← hn.sum_add_tsum_nat_add M₀]
      have hIcc : ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), g m =
          g 0 + (∑ i ∈ Finset.range M₀, g ((i + 1 : ℕ) : ℤ)) +
          ∑ i ∈ Finset.range M₀, g (-((i + 1 : ℕ) : ℤ)) := by
        induction M₀ with
        | zero => simp
        | succ k ih =>
          have h1 : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
              insert ((k + 1 : ℕ) : ℤ) (insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
              Finset.sum_range_succ, Finset.sum_range_succ]
          ring
      rw [hIcc]
      have hcongr1 : ∑' n : ℕ, g ((n + M₀ + 1 : ℕ) : ℤ) = ∑' n : ℕ, g ((M₀ + 1 + n : ℕ) : ℤ) := by
        apply tsum_congr; intro n; congr 1; omega
      have hcongr2 : ∑' n : ℕ, g (-((n + M₀ + 1 : ℕ) : ℤ)) = ∑' n : ℕ, g (-((M₀ + 1 + n : ℕ) : ℤ)) := by
        apply tsum_congr; intro n; congr 1; omega
      rw [hcongr1, hcongr2]; ring
    have hdiff_eq : ((h / Real.pi : ℝ) : ℂ) * (∑' m : ℤ, f (m : ℝ)) -
        ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), g m =
        (∑' k : ℕ, g ((M₀ + 1 + k : ℕ) : ℤ)) + (∑' k : ℕ, g (-((M₀ + 1 + k : ℕ) : ℤ))) := by
      rw [← tsum_mul_left]
      change (∑' m : ℤ, g m) - ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), g m = _
      rw [hsplit]; ring
    rw [show (∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), ((h / Real.pi : ℝ) : ℂ) * f (m : ℝ)) =
        ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), g m from rfl, hdiff_eq]
    have ht1 : ‖∑' k : ℕ, g ((M₀ + 1 + k : ℕ) : ℤ)‖ ≤
        (1 / Real.pi) * Real.exp (α ^ 2) * (Real.exp (-R ^ 2) / (2 * R)) := by
      calc ‖∑' k : ℕ, g ((M₀ + 1 + k : ℕ) : ℤ)‖
          ≤ ∑' k : ℕ, ‖g ((M₀ + 1 + k : ℕ) : ℤ)‖ :=
            norm_tsum_le_tsum_norm (hg_summable.norm.comp_injective (fun a b h => by omega))
        _ ≤ ∑' k : ℕ, (1 / Real.pi) * Real.exp (α ^ 2) * (h * Real.exp (-(((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2)) :=
            Summable.tsum_le_tsum (fun k => by simpa using hg_norm ((M₀ + 1 + k : ℕ) : ℤ))
              (hg_summable.norm.comp_injective (fun a b h => by omega))
              (htail_sum.mul_left _)
        _ = (1 / Real.pi) * Real.exp (α ^ 2) * ∑' k : ℕ, h * Real.exp (-(((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2) :=
            tsum_mul_left
        _ ≤ (1 / Real.pi) * Real.exp (α ^ 2) * (Real.exp (-R ^ 2) / (2 * R)) :=
            mul_le_mul_of_nonneg_left htail_le (by positivity)
    have ht2 : ‖∑' k : ℕ, g (-((M₀ + 1 + k : ℕ) : ℤ))‖ ≤
        (1 / Real.pi) * Real.exp (α ^ 2) * (Real.exp (-R ^ 2) / (2 * R)) := by
      calc ‖∑' k : ℕ, g (-((M₀ + 1 + k : ℕ) : ℤ))‖
          ≤ ∑' k : ℕ, ‖g (-((M₀ + 1 + k : ℕ) : ℤ))‖ :=
            norm_tsum_le_tsum_norm (hg_summable.norm.comp_injective (fun a b h => by omega))
        _ ≤ ∑' k : ℕ, (1 / Real.pi) * Real.exp (α ^ 2) * (h * Real.exp (-(((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2)) :=
            Summable.tsum_le_tsum (fun k => by
              have h1 := hg_norm (-((M₀ + 1 + k : ℕ) : ℤ))
              simp only [Int.cast_neg, Int.cast_natCast] at h1
              have hsq : (-((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2 = (((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2 := by
                push_cast; ring
              rwa [hsq] at h1)
              (hg_summable.norm.comp_injective (fun a b h => by omega))
              (htail_sum.mul_left _)
        _ = (1 / Real.pi) * Real.exp (α ^ 2) * ∑' k : ℕ, h * Real.exp (-(((M₀ + 1 + k : ℕ) : ℝ) * h) ^ 2) :=
            tsum_mul_left
        _ ≤ (1 / Real.pi) * Real.exp (α ^ 2) * (Real.exp (-R ^ 2) / (2 * R)) :=
            mul_le_mul_of_nonneg_left htail_le (by positivity)
    have hR_ge1 : 1 ≤ R := by
      have : 1 ≤ L + α ^ 2 := by nlinarith [sq_nonneg α]
      calc (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt (L + α ^ 2) := Real.sqrt_le_sqrt this
    have hexp_prod : Real.exp (α ^ 2) * Real.exp (-R ^ 2) = ε := by
      rw [← Real.exp_add, Real.sq_sqrt (by positivity : 0 ≤ L + α ^ 2)]
      have : α ^ 2 + -(L + α ^ 2) = -L := by ring
      rw [this, hexp_negL]
    calc ‖(∑' k : ℕ, g ((M₀ + 1 + k : ℕ) : ℤ)) + (∑' k : ℕ, g (-((M₀ + 1 + k : ℕ) : ℤ)))‖
        ≤ ‖∑' k : ℕ, g ((M₀ + 1 + k : ℕ) : ℤ)‖ + ‖∑' k : ℕ, g (-((M₀ + 1 + k : ℕ) : ℤ))‖ :=
          norm_add_le _ _
      _ ≤ 2 * ((1 / Real.pi) * Real.exp (α ^ 2) * (Real.exp (-R ^ 2) / (2 * R))) := by linarith
      _ = (1 / (Real.pi * R)) * (Real.exp (α ^ 2) * Real.exp (-R ^ 2)) := by field_simp [Real.pi_ne_zero, hR_pos.ne']
      _ = (1 / (Real.pi * R)) * ε := by rw [hexp_prod]
      _ ≤ (1 / Real.pi) * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε0.le
          exact one_div_le_one_div_of_le Real.pi_pos (by nlinarith [Real.pi_pos])
  -- Combine aliasing + truncation: `(8 / (3 √π) + 1 / π) * ε ≤ 2 * ε`!
  have hconst_le : 8 / (3 * Real.sqrt Real.pi) + 1 / Real.pi ≤ 2 := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hsqrt_pi : (1.772 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.772)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have h1 : 8 / (3 * Real.sqrt Real.pi) ≤ 8 / (3 * 1.772) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h2 : 1 / Real.pi ≤ 1 / 3.1415 :=
      one_div_le_one_div_of_le (by norm_num) hpi.le
    linarith
  rw [hdecomp]
  calc ‖(((h / Real.pi : ℝ) : ℂ) * (∑' m : ℤ, f (m : ℝ)) -
          ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), ((h / Real.pi : ℝ) : ℂ) * f (m : ℝ)) -
        ((1 / Real.pi : ℝ) : ℂ) * ((∑' n : ℕ, R_pos n) + (∑' n : ℕ, R_neg n))‖
      ≤ ‖((h / Real.pi : ℝ) : ℂ) * (∑' m : ℤ, f (m : ℝ)) -
          ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), ((h / Real.pi : ℝ) : ℂ) * f (m : ℝ)‖ +
        ‖((1 / Real.pi : ℝ) : ℂ) * ((∑' n : ℕ, R_pos n) + (∑' n : ℕ, R_neg n))‖ := norm_sub_le _ _
    _ ≤ (1 / Real.pi) * ε + (8 / (3 * Real.sqrt Real.pi)) * ε := add_le_add htail_bd halias_bd
    _ = (8 / (3 * Real.sqrt Real.pi) + 1 / Real.pi) * ε := by ring
    _ ≤ 2 * ε := mul_le_mul_of_nonneg_right hconst_le hε0.le

/-- **General finite-temperature Gaussian bath quadrature bound:**
    For any `Γ₀ > 0`, `W > 0`, `β > 0`, `ε ∈ (0, 1/4]`, `s ≥ 0`, and `u ∈ [0, β]`,
    `‖gaussianBathJ Γ₀ W β s u - gaussianBathJApprox Γ₀ W β ε s u‖ ≤ 2 * Γ₀ * W * ε`. -/
theorem gaussian_finite_beta_quadrature_bound {Γ₀ W β ε : ℝ}
    (hΓ₀ : 0 < Γ₀) (hW : 0 < W) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {s u : ℝ} (hs : 0 ≤ s) (hu : u ∈ Set.Icc 0 β) :
    ‖gaussianBathJ Γ₀ W β s u - gaussianBathJApprox Γ₀ W β ε s u‖ ≤ 2 * Γ₀ * W * ε := by
  rw [gaussianBathJ_rescale hW, gaussianBathJApprox_rescale hW, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hu' : W * u ∈ Set.Icc 0 (β * W) :=
    ⟨mul_nonneg hW.le hu.1, by nlinarith [hu.2]⟩
  have hbd := gaussian_finite_beta_quadrature_bound_dimless (mul_pos hβ hW) hε0 hε1
    (mul_nonneg hW.le hs) hu'
  calc Γ₀ * W * ‖gaussianBathJDimless (β * W) (W * s) (W * u) -
        gaussianBathJApproxDimless (β * W) ε (W * s) (W * u)‖
      ≤ Γ₀ * W * (2 * ε) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 2 * Γ₀ * W * ε := by ring

end QuadratureError

/-! ### Section 4: Mode counts, uniform-in-`β` weight bounds, and `log log(1/ε)` elimination -/

section ModeCountAndWeights

/-- Number of trapezoidal modes `M_trap = 2 M₀ + 1`. -/
noncomputable def trapModeCount (β W ε : ℝ) : ℕ :=
  2 * M0Param (β * W) ε + 1

/-- Number of Matsubara pole modes `M_pole = #(poleFinset β W ε)`. -/
noncomputable def poleModeCount (β W ε : ℝ) : ℕ :=
  (poleFinset β W ε).card

/-- Tight mode count bound: `M_trap + M_pole ≤ 3.27 log(1/ε) + 1.17 β W √(log(1/ε)) + 4`. -/
theorem gaussian_finite_beta_mode_count_tight {β W ε : ℝ}
    (hβ : 0 < β) (hW : 0 < W) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    let L := Real.log (1 / ε)
    ((trapModeCount β W ε + poleModeCount β W ε : ℕ) : ℝ) ≤
      3.27 * L + 1.17 * β * W * Real.sqrt L + 4 := by
  intro L
  set βtilde : ℝ := β * W
  have hβt : 0 < βtilde := mul_pos hβ hW
  have hL_pos : 0 < L := log_one_div_pos hε0 hε1
  set α_t : ℝ := alphaTarget ε
  set α : ℝ := alphaParam βtilde ε
  set h : ℝ := hParam βtilde ε
  set ν_opt : ℝ := nuOptParam βtilde ε
  set ν_s : ℝ := nuStarParam βtilde ε
  set M₀ : ℕ := M0Param βtilde ε
  obtain ⟨_, hα_lo, hα_hi, hh_pos, hνopt_eq, _, _, _, _, hdist_pi, _⟩ :=
    rounding_params_spec hβt hε0 hε1
  have hαt_pos : 0 < α_t := Real.sqrt_pos.mpr (by positivity)
  have hα_pos : 0 < α := lt_trans (by positivity) hα_lo
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  -- Bound 1: `M_trap = 2 M₀ + 1 ≤ 3.27 * L + 3`.
  have htrap : ((trapModeCount β W ε : ℕ) : ℝ) ≤ 3.27 * L + 3 := by
    have hceil : (M₀ : ℝ) < Real.sqrt (L + α ^ 2) / h + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.sqrt_nonneg _) hh_pos.le)
    have hα_sq : α ^ 2 ≤ 3 * L / 32 := by
      calc α ^ 2 ≤ α_t ^ 2 := pow_le_pow_left₀ hα_pos.le hα_hi 2
        _ = 3 * L / 32 := Real.sq_sqrt (by positivity)
    have hnum_le : Real.sqrt (L + α ^ 2) ≤ Real.sqrt (35 * L / 32) :=
      Real.sqrt_le_sqrt (by linarith)
    have hratio : 2 * Real.sqrt (L + α ^ 2) / h ≤ 3.27 * L := by
      have h1 : 2 * Real.sqrt (L + α ^ 2) / h = L * Real.sqrt (L + α ^ 2) / (Real.pi * α) := by
        have hh_def : h = 2 * Real.pi * α / L := rfl
        rw [hh_def]; field_simp [Real.pi_ne_zero, hα_pos.ne', hL_pos.ne']
      rw [h1]
      have h2 : L * Real.sqrt (L + α ^ 2) / (Real.pi * α) ≤
          L * Real.sqrt (35 * L / 32) / (Real.pi * ((1 / 3) * α_t)) := by
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le hL_pos.le)
          (by positivity) (mul_le_mul_of_nonneg_left hα_lo.le Real.pi_pos.le)
      have h3 : Real.sqrt (35 * L / 32) / α_t = Real.sqrt (35 / 3) := by
        have hαt_def : α_t = Real.sqrt (3 * L / 32) := rfl
        rw [hαt_def, ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ 35 * L / 32)]
        congr 1; field_simp [hL_pos.ne']
      have h4 : L * Real.sqrt (35 * L / 32) / (Real.pi * ((1 / 3) * α_t)) =
          (3 * Real.sqrt (35 / 3) / Real.pi) * L := by
        have : L * Real.sqrt (35 * L / 32) / (Real.pi * ((1 / 3) * α_t)) =
            (3 * (Real.sqrt (35 * L / 32) / α_t) / Real.pi) * L := by
          field_simp [Real.pi_ne_zero, hαt_pos.ne']
        rw [this, h3]
      have h5 : 3 * Real.sqrt (35 / 3) / Real.pi ≤ 3.27 := by
        rw [div_le_iff₀ Real.pi_pos]
        have hsq : (3 * Real.sqrt (35 / 3)) ^ 2 ≤ (3.27 * Real.pi) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 35 / 3)]
          nlinarith
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      calc L * Real.sqrt (L + α ^ 2) / (Real.pi * α)
          ≤ L * Real.sqrt (35 * L / 32) / (Real.pi * ((1 / 3) * α_t)) := h2
        _ = (3 * Real.sqrt (35 / 3) / Real.pi) * L := h4
        _ ≤ 3.27 * L := mul_le_mul_of_nonneg_right h5 hL_pos.le
    simp only [trapModeCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2ceil : 2 * (M₀ : ℝ) < 2 * Real.sqrt (L + α ^ 2) / h + 2 := by
      have : 2 * (Real.sqrt (L + α ^ 2) / h) = 2 * Real.sqrt (L + α ^ 2) / h := by ring
      linarith
    linarith
  -- Bound 2: `M_pole ≤ 1.17 * β * W * √L + 1`.
  have hpole : ((poleModeCount β W ε : ℕ) : ℝ) ≤ 1.17 * β * W * Real.sqrt L + 1 := by
    set K : ℕ := (poleFinset β W ε).card
    have hK_le : (K : ℝ) ≤ βtilde * ν_s / (2 * Real.pi) + 1 / 2 := by
      by_cases hK0 : K = 0
      · rw [hK0, Nat.cast_zero]
        have hνs_nonneg : 0 ≤ ν_s := by
          obtain ⟨_, _, _, _, _, _, _, _, hgap, _, _⟩ := rounding_params_spec hβt hε0 hε1
          linarith
        positivity
      · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
        have hsub : poleFinset β W ε ⊆ Finset.range (Nat.ceil (βtilde * ν_s / (2 * Real.pi) + 1 / 2)) := by
          intro j hj
          rw [Finset.mem_range]
          have hlt : matsubaraFreq βtilde j < ν_s := ((mem_stripPoleFinset_iff hβt j).mp hj).2
          rw [matsubaraFreq] at hlt
          have h1 : (2 * (j : ℝ) + 1) * Real.pi < βtilde * ν_s := by
            have := (div_lt_iff₀ hβt).mp hlt; linarith
          have h2 : (j : ℝ) < βtilde * ν_s / (2 * Real.pi) - 1 / 2 := by
            rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
            linarith
          have h3 : (j : ℝ) < (Nat.ceil (βtilde * ν_s / (2 * Real.pi) + 1 / 2) : ℝ) :=
            lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
          exact_mod_cast h3
        -- Better: every `j ∈ poleFinset` has `2 j + 1 < βtilde * ν_s / π`, so `poleFinset` has
        -- all elements `< ⌊(βtilde * ν_s / π + 1) / 2⌋`, hence `K ≤ βtilde * ν_s / (2 π) + 1/2`!
        have hsub2 : poleFinset β W ε ⊆ Finset.range (Nat.floor (βtilde * ν_s / (2 * Real.pi) + 1 / 2)) := by
          intro j hj
          rw [Finset.mem_range]
          have hlt : matsubaraFreq βtilde j < ν_s := ((mem_stripPoleFinset_iff hβt j).mp hj).2
          rw [matsubaraFreq] at hlt
          have h1 : (2 * (j : ℝ) + 1) * Real.pi < βtilde * ν_s := by
            have := (div_lt_iff₀ hβt).mp hlt; linarith
          have h2 : (j : ℝ) + 1 < βtilde * ν_s / (2 * Real.pi) + 1 / 2 := by
            have : (2 * (j : ℝ) + 1) / 2 < βtilde * ν_s / (2 * Real.pi) := by
              rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
            linarith
          have h3 : (j + 1 : ℕ) ≤ Nat.floor (βtilde * ν_s / (2 * Real.pi) + 1 / 2) :=
            Nat.le_floor (by push_cast; linarith)
          omega
        have hcard : K ≤ Nat.floor (βtilde * ν_s / (2 * Real.pi) + 1 / 2) :=
          (Finset.card_le_card hsub2).trans (by simp)
        have hνs_nonneg : 0 ≤ ν_s := by
          obtain ⟨_, _, _, _, _, _, _, _, hgap, _, _⟩ := rounding_params_spec hβt hε0 hε1
          linarith
        exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
    have hνs_hi : ν_s ≤ ν_opt + Real.pi / (2 * βtilde) := by
      linarith [(abs_le.mp hdist_pi).2]
    have hνopt_hi : ν_opt ≤ Real.sqrt (24 * L) := by
      have hνopt_eq' : ν_opt = L / (2 * α) := hνopt_eq
      rw [hνopt_eq']
      have h1 : L / (2 * α) ≤ L / (2 * ((1 / 3) * α_t)) :=
        div_le_div_of_nonneg_left hL_pos.le (by positivity) (by linarith)
      have h2 : L / (2 * ((1 / 3) * α_t)) = Real.sqrt (24 * L) := by
        have hpos1 : 0 < L / (2 * ((1 / 3) * α_t)) := by positivity
        rw [← Real.sqrt_sq hpos1.le]
        congr 1
        rw [div_pow, mul_pow, mul_pow, show α_t ^ 2 = 3 * L / 32 from Real.sq_sqrt (by positivity)]
        field_simp [hL_pos.ne']
        ring
      linarith
    have hconst : Real.sqrt 24 / (2 * Real.pi) ≤ 1.17 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (Real.sqrt 24) ^ 2 ≤ (1.17 * (2 * Real.pi)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]
        nlinarith
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
    have hterm : βtilde * ν_s / (2 * Real.pi) ≤ 1.17 * β * W * Real.sqrt L + 1 / 4 := by
      have h1 : βtilde * ν_s / (2 * Real.pi) ≤ βtilde * (ν_opt + Real.pi / (2 * βtilde)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hνs_hi hβt.le) (by positivity)
      have h2 : βtilde * (ν_opt + Real.pi / (2 * βtilde)) / (2 * Real.pi) =
          βtilde * (ν_opt / (2 * Real.pi)) + 1 / 4 := by
        field_simp [Real.pi_ne_zero, hβt.ne']; ring
      have h3 : ν_opt / (2 * Real.pi) ≤ 1.17 * Real.sqrt L := by
        calc ν_opt / (2 * Real.pi) ≤ Real.sqrt (24 * L) / (2 * Real.pi) :=
              div_le_div_of_nonneg_right hνopt_hi (by positivity)
          _ = (Real.sqrt 24 / (2 * Real.pi)) * Real.sqrt L := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]; ring
          _ ≤ 1.17 * Real.sqrt L := mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)
      have h4 : βtilde * (ν_opt / (2 * Real.pi)) ≤ 1.17 * β * W * Real.sqrt L := by
        have := mul_le_mul_of_nonneg_left h3 hβt.le
        simp only [βtilde] at this; linarith
      linarith
    simp only [poleModeCount]
    linarith
  push_cast
  linarith

/-- Clean mode count bound: `M_trap + M_pole ≤ 4 log(1/ε) + 2 β W √(log(1/ε)) + 4`. -/
theorem gaussian_finite_beta_mode_count {β W ε : ℝ}
    (hβ : 0 < β) (hW : 0 < W) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    let L := Real.log (1 / ε)
    ((trapModeCount β W ε + poleModeCount β W ε : ℕ) : ℝ) ≤
      4 * L + 2 * β * W * Real.sqrt L + 4 := by
  intro L
  have htight := gaussian_finite_beta_mode_count_tight hβ hW hε0 hε1
  have hL : 0 < L := log_one_div_pos hε0 hε1
  have h2 : 0 ≤ β * W * Real.sqrt L := by positivity
  linarith

/-- Uniform-in-`β` bound on trapezoidal weights:
    `‖W_m‖ ≤ Γ₀ W ε^(-3/32) ≤ 6 Γ₀ W √(log(1/ε)) ε^(-3/32)`. -/
theorem gaussian_finite_beta_trap_weight_bound {Γ₀ W β ε : ℝ}
    (hΓ₀ : 0 < Γ₀) (hW : 0 < W) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (m : ℤ) :
    let L := Real.log (1 / ε)
    ‖trapWeight Γ₀ W β ε m‖ ≤ Γ₀ * W * ε ^ (-(3 : ℝ) / 32) ∧
    ‖trapWeight Γ₀ W β ε m‖ ≤ 6 * Γ₀ * W * Real.sqrt L * ε ^ (-(3 : ℝ) / 32) := by
  intro L
  set βtilde : ℝ := β * W
  have hβt : 0 < βtilde := mul_pos hβ hW
  have hL_gt1 : 1 < L := log_one_div_gt_one hε0 hε1
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt1
  set α : ℝ := alphaParam βtilde ε
  set h : ℝ := hParam βtilde ε
  obtain ⟨_, hα_lo, hα_hi, hh_pos, _, _, _, _, _, _, _⟩ := rounding_params_spec hβt hε0 hε1
  have hα_pos : 0 < α :=
    lt_trans (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 3 * L / 32))) hα_lo
  have hα_sq : α ^ 2 ≤ 3 * L / 32 := by
    calc α ^ 2 ≤ (alphaTarget ε) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_hi 2
      _ = 3 * L / 32 := Real.sq_sqrt (by positivity)
  have hexp_pow : Real.exp (3 * L / 32) = ε ^ (-(3 : ℝ) / 32) := by
    rw [Real.rpow_def_of_pos hε0]
    congr 1
    simp only [L, one_div, Real.log_inv]
    ring
  have hh_div_pi : h / Real.pi ≤ 1 := by
    have h1 : h / Real.pi = 2 * α / L := by
      have : h = 2 * Real.pi * α / L := rfl
      rw [this]; field_simp [Real.pi_ne_zero]
    rw [h1, div_le_one hL_pos]
    have hsq : (2 * α) ^ 2 ≤ L ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) hL_pos.le).mp hsq
  have hbd1 : ‖trapWeight Γ₀ W β ε m‖ ≤ Γ₀ * W * ε ^ (-(3 : ℝ) / 32) := by
    unfold trapWeight
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    have hre : (-((m : ℂ) * (h : ℂ) - I * (α : ℂ)) ^ 2).re = α ^ 2 - ((m : ℝ) * h) ^ 2 := by
      simp only [sq, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
        Complex.intCast_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    have hexp_le : Real.exp (α ^ 2 - ((m : ℝ) * h) ^ 2) ≤ ε ^ (-(3 : ℝ) / 32) := by
      rw [← hexp_pow]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((m : ℝ) * h)])
    have hpref : Γ₀ * W * h / Real.pi ≤ Γ₀ * W := by
      calc Γ₀ * W * h / Real.pi = (Γ₀ * W) * (h / Real.pi) := by ring
        _ ≤ (Γ₀ * W) * 1 := mul_le_mul_of_nonneg_left hh_div_pi (by positivity)
        _ = Γ₀ * W := mul_one _
    exact mul_le_mul hpref hexp_le (Real.exp_pos _).le (by positivity)
  have hsqrtL_ge1 : 1 ≤ Real.sqrt L := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL_gt1.le
  refine ⟨hbd1, hbd1.trans ?_⟩
  have hpow_pos : 0 < ε ^ (-(3 : ℝ) / 32) := Real.rpow_pos_of_pos hε0 _
  calc Γ₀ * W * ε ^ (-(3 : ℝ) / 32)
      = 1 * (Γ₀ * W * ε ^ (-(3 : ℝ) / 32)) := (one_mul _).symm
    _ ≤ (6 * Real.sqrt L) * (Γ₀ * W * ε ^ (-(3 : ℝ) / 32)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 6 * Γ₀ * W * Real.sqrt L * ε ^ (-(3 : ℝ) / 32) := by ring

set_option maxHeartbeats 400000 in
/-- Uniform-in-`β` bound on Matsubara pole weights:
    for every `j ∈ poleFinset β W ε`, `‖c_j‖ ≤ 6 Γ₀ W √(log(1/ε)) ε^(-3/32)` (independent of `β`!). -/
theorem gaussian_finite_beta_pole_weight_bound {Γ₀ W β ε : ℝ}
    (hΓ₀ : 0 < Γ₀) (hW : 0 < W) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {j : ℕ} (hj : j ∈ poleFinset β W ε) :
    let L := Real.log (1 / ε)
    ‖poleWeight Γ₀ W β ε j‖ ≤ 6 * Γ₀ * W * Real.sqrt L * ε ^ (-(3 : ℝ) / 32) := by
  intro L
  set βtilde : ℝ := β * W
  have hβt : 0 < βtilde := mul_pos hβ hW
  have hL_gt1 : 1 < L := log_one_div_gt_one hε0 hε1
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt1
  set α_t : ℝ := alphaTarget ε
  set α : ℝ := alphaParam βtilde ε
  set h : ℝ := hParam βtilde ε
  set ν_opt : ℝ := nuOptParam βtilde ε
  set ν_s : ℝ := nuStarParam βtilde ε
  set νj : ℝ := matsubaraFreq βtilde j
  obtain ⟨hcos_α, hα_lo, hα_hi, hh_pos, hνopt_eq, _, _, hquad_νs, hgap_νs, _, hdist_half⟩ :=
    rounding_params_spec hβt hε0 hε1
  have hαt_pos : 0 < α_t := Real.sqrt_pos.mpr (by positivity)
  have hα_pos : 0 < α := lt_trans (by positivity) hα_lo
  have hα_sq : α ^ 2 ≤ 3 * L / 32 := by
    calc α ^ 2 ≤ α_t ^ 2 := pow_le_pow_left₀ hα_pos.le hα_hi 2
      _ = 3 * L / 32 := Real.sq_sqrt (by positivity)
  have hexp_pow : Real.exp (3 * L / 32) = ε ^ (-(3 : ℝ) / 32) := by
    rw [Real.rpow_def_of_pos hε0]
    congr 1; simp only [L, one_div, Real.log_inv]; ring
  obtain ⟨hνj_pos, hνj_lt⟩ := (mem_stripPoleFinset_iff hβt j).mp hj
  -- Separation `|νj - α| ≥ π / (2 βtilde)` implies `δ = 2 π |νj - α| / h ≥ π^2 / (βtilde * h)`.
  have hsep : Real.pi / (2 * βtilde) ≤ |νj - α| := by
    have h1 := matsubara_pole_sep_of_cos_nonneg hβt hcos_α (j : ℤ)
    rw [abs_sub_comm] at h1
    simpa [νj, matsubaraFreq] using h1
  set δ : ℝ := 2 * Real.pi * |νj - α| / h
  have hδ_ge : Real.pi ^ 2 / (βtilde * h) ≤ δ := by
    have h1 : 2 * Real.pi * (Real.pi / (2 * βtilde)) / h ≤ 2 * Real.pi * |νj - α| / h :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsep (by positivity)) hh_pos.le
    have h2 : 2 * Real.pi * (Real.pi / (2 * βtilde)) / h = Real.pi ^ 2 / (βtilde * h) := by
      field_simp [hβt.ne', hh_pos.ne']
    linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  -- `1 / (1 - exp(-δ)) ≤ 1 + 1 / δ ≤ 1 + βtilde * h / π^2`.
  have hgeom_den : 1 / (1 - Real.exp (-δ)) ≤ 1 + βtilde * h / Real.pi ^ 2 := by
    have hexp_lt1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : Real.exp (-δ) ≤ 1 / (1 + δ) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp δ])
    have h2 : δ / (1 + δ) ≤ 1 - Real.exp (-δ) := by
      have : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp [(by positivity : 0 < 1 + δ).ne']; ring
      linarith
    have h3 : 1 / (1 - Real.exp (-δ)) ≤ 1 + 1 / δ := by
      have : 1 / (δ / (1 + δ)) = 1 + 1 / δ := by field_simp [hδ_pos.ne']; ring
      rw [← this]
      exact one_div_le_one_div_of_le (by positivity) h2
    have h4 : 1 / δ ≤ βtilde * h / Real.pi ^ 2 := by
      have : 1 / (Real.pi ^ 2 / (βtilde * h)) = βtilde * h / Real.pi ^ 2 := by
        field_simp [Real.pi_ne_zero, hβt.ne', hh_pos.ne']
      rw [← this]
      exact one_div_le_one_div_of_le (by positivity) hδ_ge
    linarith
  -- Key bound on `‖poleWeightDimless βtilde ε j‖`:
  -- In both cases `νj < α` and `α < νj`, the exponential factor is `≤ exp(α^2)` and denominator is `1 - exp(-δ)`.
  have hdim_bd : ‖poleWeightDimless βtilde ε j‖ ≤
      (2 / βtilde) * (1 + βtilde * h / Real.pi ^ 2) * Real.exp (α ^ 2) := by
    unfold poleWeightDimless
    set t : ℝ := 2 * Real.pi * (νj - α) / h
    have hden_norm : ‖(1 : ℂ) - Complex.exp (t : ℂ)‖ = |1 - Real.exp t| := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    rw [norm_div, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hβt.le, Complex.norm_exp, Complex.ofReal_re]
    change (2 / βtilde) * Real.exp (νj ^ 2) / ‖(1 : ℂ) - Complex.exp (t : ℂ)‖ ≤ _
    rw [hden_norm]
    rcases lt_or_gt_of_ne (show νj ≠ α by intro heq; rw [heq, sub_self, abs_zero] at hsep; linarith [show 0 < Real.pi / (2 * βtilde) by positivity]) with hlt | hgt
    · -- Case A: `0 < νj < α`, so `t = -δ < 0` and `νj^2 ≤ α^2`.
      have ht_eq : t = -δ := by
        simp only [t, δ, abs_of_neg (sub_neg.mpr hlt)]; ring
      have h1et : |1 - Real.exp t| = 1 - Real.exp (-δ) := by
        rw [ht_eq, abs_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))]
      rw [h1et]
      have hνj_sq : Real.exp (νj ^ 2) ≤ Real.exp (α ^ 2) :=
        Real.exp_le_exp.mpr (pow_le_pow_left₀ hνj_pos.le hlt.le 2)
      calc (2 / βtilde) * Real.exp (νj ^ 2) / (1 - Real.exp (-δ))
          = (2 / βtilde) * (1 / (1 - Real.exp (-δ))) * Real.exp (νj ^ 2) := by ring
        _ ≤ (2 / βtilde) * (1 + βtilde * h / Real.pi ^ 2) * Real.exp (α ^ 2) := by
            have h1 : (2 / βtilde) * (1 / (1 - Real.exp (-δ))) ≤
                (2 / βtilde) * (1 + βtilde * h / Real.pi ^ 2) :=
              mul_le_mul_of_nonneg_left hgeom_den (by positivity)
            exact mul_le_mul h1 hνj_sq (Real.exp_pos _).le (by positivity)
    · -- Case B: `α < νj < ν_s`, so `t = δ > 0`, factor out `exp(t)` from denominator:
      -- `exp(νj^2) / (exp(δ) - 1) = exp(νj^2 - δ) / (1 - exp(-δ))`, and `νj^2 - δ ≤ α^2` by convexity!
      have ht_eq : t = δ := by simp only [t, δ, abs_of_pos (sub_pos.mpr hgt)]
      have h1et : |1 - Real.exp t| = Real.exp δ * (1 - Real.exp (-δ)) := by
        rw [ht_eq, abs_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr hδ_pos))]
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
      rw [h1et]
      have hconv : νj ^ 2 - δ ≤ α ^ 2 := by
        -- `ϕ(ν) = ν^2 - (2π/h)(ν - α)` is convex on `[α, ν_s]`, with `ϕ(α) = α^2` and `ϕ(ν_s) ≤ -L < α^2`.
        have hlen : 0 < ν_s - α := by linarith
        have h1 : (νj - α) * (ν_s - νj) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        have hδ_eq : δ = (2 * Real.pi / h) * (νj - α) := by rw [← ht_eq]; simp only [t]; ring
        have hνs_ineq : ν_s ^ 2 - (2 * Real.pi / h) * (ν_s - α) ≤ α ^ 2 := by
          have : 2 * Real.pi * (ν_s - α) / h = (2 * Real.pi / h) * (ν_s - α) := by ring
          linarith [sq_nonneg α]
        -- Direct algebraic convexity identity:
        -- `(ν_s - α) * (νj^2 - α^2 - (2π/h)(νj - α)) = (νj - α) * (ν_s^2 - α^2 - (2π/h)(ν_s - α)) - (ν_s - α)(νj - α)(ν_s - νj)`!
        have hid : (ν_s - α) * (νj ^ 2 - α ^ 2 - (2 * Real.pi / h) * (νj - α)) =
            (νj - α) * (ν_s ^ 2 - α ^ 2 - (2 * Real.pi / h) * (ν_s - α)) -
              (ν_s - α) * ((νj - α) * (ν_s - νj)) := by ring
        have hrhs : (νj - α) * (ν_s ^ 2 - α ^ 2 - (2 * Real.pi / h) * (ν_s - α)) -
            (ν_s - α) * ((νj - α) * (ν_s - νj)) ≤ 0 := by
          nlinarith
        have hmul_le : (ν_s - α) * (νj ^ 2 - α ^ 2 - (2 * Real.pi / h) * (νj - α)) ≤ 0 := by
          linarith
        have : νj ^ 2 - α ^ 2 - (2 * Real.pi / h) * (νj - α) ≤ 0 :=
          nonpos_of_mul_nonpos_right hmul_le hlen
        linarith
      have hdiv_exp : Real.exp (νj ^ 2) / Real.exp δ = Real.exp (νj ^ 2 - δ) :=
        (Real.exp_sub _ _).symm
      have hexp_le : Real.exp (νj ^ 2 - δ) ≤ Real.exp (α ^ 2) := Real.exp_le_exp.mpr hconv
      calc (2 / βtilde) * Real.exp (νj ^ 2) / (Real.exp δ * (1 - Real.exp (-δ)))
          = (2 / βtilde) * (1 / (1 - Real.exp (-δ))) * (Real.exp (νj ^ 2) / Real.exp δ) := by
            rw [div_eq_mul_inv, mul_inv_rev]; ring
        _ = (2 / βtilde) * (1 / (1 - Real.exp (-δ))) * Real.exp (νj ^ 2 - δ) := by rw [hdiv_exp]
        _ ≤ (2 / βtilde) * (1 + βtilde * h / Real.pi ^ 2) * Real.exp (α ^ 2) := by
            have h1 : (2 / βtilde) * (1 / (1 - Real.exp (-δ))) ≤
                (2 / βtilde) * (1 + βtilde * h / Real.pi ^ 2) :=
              mul_le_mul_of_nonneg_left hgeom_den (by positivity)
            exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
  -- Now bound `(2 / βtilde) * (1 + βtilde * h / π^2) = 2 / βtilde + 2 h / π^2 ≤ 6 √L`, independent of `β`!
  -- Because `π / βtilde ≤ νj < ν_s ≤ (3/2) ν_opt ≤ (3/2) √(24 L) = 3 √(6 L)`!
  have hinv_β : 2 / βtilde ≤ 2 * ν_s / Real.pi := by
    have h1 : Real.pi / βtilde ≤ νj := by
      change Real.pi / βtilde ≤ matsubaraFreq βtilde j
      rw [matsubaraFreq]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) j]) hβt.le
    have h2 : Real.pi / βtilde ≤ ν_s := le_trans h1 hνj_lt.le
    rw [div_le_div_iff₀ hβt Real.pi_pos]
    have := (div_le_iff₀ hβt).mp h2
    linarith
  have hνs_hi : ν_s ≤ (3 / 2) * Real.sqrt (24 * L) := by
    have h1 : ν_s ≤ (3 / 2) * ν_opt := by linarith [(abs_le.mp hdist_half).2]
    have h2 : ν_opt ≤ Real.sqrt (24 * L) := by
      have hνopt_eq' : ν_opt = L / (2 * α) := hνopt_eq
      rw [hνopt_eq']
      have h2a : L / (2 * α) ≤ L / (2 * ((1 / 3) * α_t)) :=
        div_le_div_of_nonneg_left hL_pos.le (by positivity) (by linarith)
      have h2b : L / (2 * ((1 / 3) * α_t)) = Real.sqrt (24 * L) := by
        have hpos1 : 0 < L / (2 * ((1 / 3) * α_t)) := by positivity
        rw [← Real.sqrt_sq hpos1.le]
        congr 1
        rw [div_pow, mul_pow, mul_pow, show α_t ^ 2 = 3 * L / 32 from Real.sq_sqrt (by positivity)]
        field_simp [hL_pos.ne']; ring
      linarith
    linarith
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hterm1 : 2 * ν_s / Real.pi ≤ 5 * Real.sqrt L := by
    have h1 : 2 * ν_s / Real.pi ≤ (3 * Real.sqrt 24 / Real.pi) * Real.sqrt L := by
      calc 2 * ν_s / Real.pi ≤ 2 * ((3 / 2) * Real.sqrt (24 * L)) / Real.pi :=
            div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
        _ = (3 * Real.sqrt 24 / Real.pi) * Real.sqrt L := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]; ring
    have h2 : 3 * Real.sqrt 24 / Real.pi ≤ 5 := by
      rw [div_le_iff₀ Real.pi_pos]
      have hsq : (3 * Real.sqrt 24) ^ 2 ≤ (5 * Real.pi) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]
        nlinarith
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    calc 2 * ν_s / Real.pi ≤ (3 * Real.sqrt 24 / Real.pi) * Real.sqrt L := h1
      _ ≤ 5 * Real.sqrt L := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have hterm2 : 2 * h / Real.pi ^ 2 ≤ Real.sqrt L := by
    have h1 : 2 * h / Real.pi ^ 2 = 4 * α / (Real.pi * L) := by
      have : h = 2 * Real.pi * α / L := rfl
      rw [this]; field_simp [Real.pi_ne_zero, hL_pos.ne']; ring
    rw [h1]
    have h2 : 4 * α / (Real.pi * L) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hsq1 : (4 * α) ^ 2 ≤ 3 * L / 2 := by nlinarith [hα_sq]
      have hpi2 : (3 / 2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [hpi]
      have hL2 : L ≤ L ^ 2 := by nlinarith [hL_gt1]
      have hsq2 : 3 * L / 2 ≤ (Real.pi * L) ^ 2 := by rw [mul_pow]; nlinarith [hpi2, hL2]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp (hsq1.trans hsq2)
    have hsqrtL_ge1 : 1 ≤ Real.sqrt L := by
      calc (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL_gt1.le
    linarith
  have hpref_bd : (2 / βtilde) * (1 + βtilde * h / Real.pi ^ 2) ≤ 6 * Real.sqrt L := by
    have heq : (2 / βtilde) * (1 + βtilde * h / Real.pi ^ 2) = 2 / βtilde + 2 * h / Real.pi ^ 2 := by
      field_simp [hβt.ne', Real.pi_ne_zero]
    rw [heq]; linarith
  have hexp_le : Real.exp (α ^ 2) ≤ ε ^ (-(3 : ℝ) / 32) := by
    rw [← hexp_pow]; exact Real.exp_le_exp.mpr hα_sq
  unfold poleWeight
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc Γ₀ * W * ‖poleWeightDimless βtilde ε j‖
      ≤ Γ₀ * W * ((2 / βtilde) * (1 + βtilde * h / Real.pi ^ 2) * Real.exp (α ^ 2)) :=
        mul_le_mul_of_nonneg_left hdim_bd (by positivity)
    _ ≤ Γ₀ * W * (6 * Real.sqrt L * ε ^ (-(3 : ℝ) / 32)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hpref_bd hexp_le (Real.exp_pos _).le (by positivity)
    _ = 6 * Γ₀ * W * Real.sqrt L * ε ^ (-(3 : ℝ) / 32) := by ring

/-- **Unconditional elimination of `log log(1/ε)` for all `β ≥ 0`:**
    Combining the finite-`β` Gaussian quadrature mode count `O(log(1/ε) + β W √(log(1/ε)))`
    with the sectorial mode count `O((log(2 + β W) + log log(1/ε)) log(1/ε))` eliminates
    the `log log(1/ε)` factor unconditionally for every `β ≥ 0`, `W > 0`, `ε ∈ (0, 1/4]`. -/
theorem gaussian_finite_beta_elim_loglog {β W ε A₁ A₂ A₃ B₁ B₂ : ℝ}
    (hβ : 0 ≤ β) (hW : 0 < W) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB₁ : 0 ≤ B₁) :
    let L := Real.log (1 / ε)
    min (A₁ * L + A₂ * (β * W) * Real.sqrt L + A₃)
        (B₁ * (Real.log (2 + β * W) + Real.log L) * L + B₂) ≤
      max ((A₁ + A₂) / Real.log 2) (3 * B₁) * Real.log (2 + β * W) * L + max A₃ B₂ := by
  intro L
  have hL_gt1 : 1 < L := log_one_div_gt_one hε0 hε1
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (2 + β * W) :=
    Real.log_le_log (by norm_num) (by linarith [mul_nonneg hβ hW.le])
  have hlog_pos : 0 < Real.log (2 + β * W) := lt_of_lt_of_le hlog2_pos hlog_ge
  by_cases hcase : β * W ≤ Real.sqrt L
  · -- Case 1: `β W ≤ √L`, so the finite-`β` Gaussian quadrature uses `≤ (A₁ + A₂) L + A₃`.
    have h1 : (β * W) * Real.sqrt L ≤ L := by
      calc (β * W) * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L :=
            mul_le_mul_of_nonneg_right hcase (Real.sqrt_nonneg _)
        _ = L := Real.mul_self_sqrt hL_pos.le
    have h2 : A₁ * L + A₂ * (β * W) * Real.sqrt L + A₃ ≤ (A₁ + A₂) * L + max A₃ B₂ := by
      have : A₂ * (β * W) * Real.sqrt L ≤ A₂ * L := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hA₂
      linarith [le_max_left A₃ B₂]
    have h3 : (A₁ + A₂) * L ≤ ((A₁ + A₂) / Real.log 2) * Real.log (2 + β * W) * L := by
      have hratio : 1 ≤ Real.log (2 + β * W) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
      have hmul : (A₁ + A₂) * 1 ≤ (A₁ + A₂) * (Real.log (2 + β * W) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hratio (by linarith)
      have hEq : (A₁ + A₂) * (Real.log (2 + β * W) / Real.log 2) =
          ((A₁ + A₂) / Real.log 2) * Real.log (2 + β * W) := by ring
      rw [mul_one, hEq] at hmul
      exact mul_le_mul_of_nonneg_right hmul hL_pos.le
    have h4 : ((A₁ + A₂) / Real.log 2) * Real.log (2 + β * W) * L ≤
        max ((A₁ + A₂) / Real.log 2) (3 * B₁) * Real.log (2 + β * W) * L := by
      have := mul_le_mul_of_nonneg_right (le_max_left ((A₁ + A₂) / Real.log 2) (3 * B₁))
        (mul_nonneg hlog_pos.le hL_pos.le)
      linarith
    exact (min_le_left _ _).trans (by linarith)
  · -- Case 2: `√L < β W`, so `L < (2 + β W)^2`, hence `log L ≤ 2 log(2 + β W)`!
    push Not at hcase
    have hL_lt : L < (2 + β * W) ^ 2 := by
      have h1 : Real.sqrt L < 2 + β * W := by linarith
      calc L = (Real.sqrt L) ^ 2 := (Real.sq_sqrt hL_pos.le).symm
        _ < (2 + β * W) ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num)
    have hlogL_le : Real.log L ≤ 2 * Real.log (2 + β * W) := by
      have h1 : Real.log L ≤ Real.log ((2 + β * W) ^ 2) :=
        Real.log_le_log hL_pos hL_lt.le
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have h2 : B₁ * (Real.log (2 + β * W) + Real.log L) * L + B₂ ≤
        (3 * B₁) * Real.log (2 + β * W) * L + max A₃ B₂ := by
      have hsum : Real.log (2 + β * W) + Real.log L ≤ 3 * Real.log (2 + β * W) := by linarith
      have hmul : B₁ * (Real.log (2 + β * W) + Real.log L) * L ≤
          B₁ * (3 * Real.log (2 + β * W)) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hB₁) hL_pos.le
      linarith [le_max_right A₃ B₂]
    have h3 : (3 * B₁) * Real.log (2 + β * W) * L ≤
        max ((A₁ + A₂) / Real.log 2) (3 * B₁) * Real.log (2 + β * W) * L := by
      have := mul_le_mul_of_nonneg_right (le_max_right ((A₁ + A₂) / Real.log 2) (3 * B₁))
        (mul_nonneg hlog_pos.le hL_pos.le)
      linarith
    exact (min_le_right _ _).trans (by linarith)

/-- Concrete corollary combining `trapModeCount + poleModeCount` with any sectorial bound
    `B₁ * (log(2 + β W) + log log(1/ε)) * log(1/ε) + B₂`: eliminates `log log(1/ε)` for all `β > 0`. -/
theorem gaussian_finite_beta_mode_count_elim_loglog {β W ε B₁ B₂ : ℝ}
    (hβ : 0 < β) (hW : 0 < W) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hB₁ : 0 ≤ B₁) :
    let L := Real.log (1 / ε)
    min (((trapModeCount β W ε + poleModeCount β W ε : ℕ) : ℝ))
        (B₁ * (Real.log (2 + β * W) + Real.log L) * L + B₂) ≤
      max (6 / Real.log 2) (3 * B₁) * Real.log (2 + β * W) * L + max 4 B₂ := by
  intro L
  have hM := gaussian_finite_beta_mode_count hβ hW hε0 hε1
  have hM' : ((trapModeCount β W ε + poleModeCount β W ε : ℕ) : ℝ) ≤
      4 * L + 2 * (β * W) * Real.sqrt L + 4 := by
    linarith [hM]
  have helim := gaussian_finite_beta_elim_loglog hβ.le hW hε0 hε1
    (A₁ := 4) (A₂ := 2) (A₃ := 4) (B₁ := B₁) (B₂ := B₂) (by norm_num) (by norm_num) hB₁
  have h42 : (4 : ℝ) + 2 = 6 := by norm_num
  rw [h42] at helim
  exact (min_le_min_right _ hM').trans helim

end ModeCountAndWeights

/-! ### Section 5: Matsubara pole-mode auxiliary-bath identity -/

section PoleModeAuxiliaryBath

/-- **Matsubara pole-limit identity for `W_δ * n(ω_δ)`:**
    For `ω_j = -I * ν_j` (`exp(β ω_j) = -1`), taking `ω_δ = ω_j + δ` and `W_δ = -c_j * β * δ`,
    we have `W_δ * n(ω_δ) → c_j` as `δ → 0` (`δ ≠ 0`). -/
theorem matsubara_pole_limit_occ {β : ℝ} (hβ : 0 < β) (j : ℕ) (c_j : ℂ) :
    let ω_j : ℂ := -I * (matsubaraFreq β j : ℂ)
    Tendsto (fun δ : ℂ => (-c_j * (β : ℂ) * δ) * gaussianFermiOcc β (ω_j + δ))
      (nhdsWithin 0 {0}ᶜ) (nhds c_j) := by
  intro ω_j
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hden : Tendsto (fun δ : ℂ => (Complex.exp ((β : ℂ) * δ) - 1) / ((β : ℂ) * δ))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 : ℂ)) := by
    have hd : HasDerivAt (fun δ : ℂ => Complex.exp ((β : ℂ) * δ)) (β : ℂ) 0 := by
      have h1 : HasDerivAt (fun δ : ℂ => (β : ℂ) * δ) (β : ℂ) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (β : ℂ)
      simpa [mul_zero, Complex.exp_zero] using h1.cexp
    have hslope := hd.tendsto_slope_zero
    simp only [zero_add, mul_zero, Complex.exp_zero, smul_eq_mul] at hslope
    have hdiv := hslope.div_const (β : ℂ)
    rw [div_self hβC] at hdiv
    refine hdiv.congr fun δ => ?_
    ring
  have hinv : Tendsto (fun δ : ℂ => c_j * ((Complex.exp ((β : ℂ) * δ) - 1) / ((β : ℂ) * δ))⁻¹)
      (nhdsWithin 0 {0}ᶜ) (nhds (c_j * (1 : ℂ)⁻¹)) :=
    (hden.inv₀ one_ne_zero).const_mul c_j
  rw [inv_one, mul_one] at hinv
  refine hinv.congr' ?_
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℂ) {0}ᶜ, Complex.exp ((β : ℂ) * δ) - 1 ≠ 0 := by
    have h1 := hden.eventually (isOpen_ne.mem_nhds one_ne_zero)
    filter_upwards [h1, self_mem_nhdsWithin] with δ hδ1 _
    intro hzero
    rw [hzero, zero_div] at hδ1
    exact hδ1 rfl
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδ_exp hδ0
  have hδ0' : δ ≠ 0 := hδ0
  have hexp_eq : 1 + Complex.exp ((β : ℂ) * (ω_j + δ)) = -(Complex.exp ((β : ℂ) * δ) - 1) := by
    rw [mul_add, Complex.exp_add, exp_matsubara_eq_neg_one hβ j]
    ring
  simp only [gaussianFermiOcc, hexp_eq]
  field_simp [hβC, hδ0', hδ_exp]

/-- **Matsubara pole-limit identity for `W_δ * (1 - n(ω_δ))`:**
    For `ω_j = -I * ν_j`, taking `ω_δ = ω_j + δ` and `W_δ = -c_j * β * δ`,
    we have `W_δ * (1 - n(ω_δ)) → -c_j` as `δ → 0` (`δ ≠ 0`). -/
theorem matsubara_pole_limit_one_sub_occ {β : ℝ} (hβ : 0 < β) (j : ℕ) (c_j : ℂ) :
    let ω_j : ℂ := -I * (matsubaraFreq β j : ℂ)
    Tendsto (fun δ : ℂ => (-c_j * (β : ℂ) * δ) * (1 - gaussianFermiOcc β (ω_j + δ)))
      (nhdsWithin 0 {0}ᶜ) (nhds (-c_j)) := by
  intro ω_j
  have hocc := matsubara_pole_limit_occ hβ j c_j
  have hmul : Tendsto (fun δ : ℂ =>
      ((-c_j * (β : ℂ) * δ) * gaussianFermiOcc β (ω_j + δ)) * (-Complex.exp ((β : ℂ) * δ)))
      (nhdsWithin 0 {0}ᶜ) (nhds (c_j * (-1))) := by
    have hexp : Tendsto (fun δ : ℂ => -Complex.exp ((β : ℂ) * δ))
        (nhdsWithin 0 {0}ᶜ) (nhds (-1 : ℂ)) := by
      have hc : ContinuousAt (fun δ : ℂ => -Complex.exp ((β : ℂ) * δ)) 0 :=
        (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousAt
      have ht : Tendsto (fun δ : ℂ => -Complex.exp ((β : ℂ) * δ)) (nhds 0) (nhds (-1 : ℂ)) := by
        simpa [mul_zero, Complex.exp_zero] using hc.tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    exact hocc.mul hexp
  rw [mul_neg_one] at hmul
  refine hmul.congr' ?_
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℂ) {0}ᶜ, 1 + Complex.exp ((β : ℂ) * (ω_j + δ)) ≠ 0 := by
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hd : HasDerivAt (fun δ : ℂ => 1 - Complex.exp ((β : ℂ) * δ)) (-(β : ℂ)) 0 := by
      have h1 : HasDerivAt (fun δ : ℂ => (β : ℂ) * δ) (β : ℂ) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (β : ℂ)
      simpa [mul_zero, Complex.exp_zero] using h1.cexp.const_sub 1
    have h1 := hd.tendsto_slope_zero.eventually (isOpen_ne.mem_nhds (neg_ne_zero.mpr hβC))
    filter_upwards [h1, self_mem_nhdsWithin] with δ hδ1 _
    intro h0
    have h2 : 1 - Complex.exp ((β : ℂ) * δ) = 0 := by
      rw [mul_add, Complex.exp_add, exp_matsubara_eq_neg_one hβ j] at h0
      linear_combination h0
    simp only [zero_add, mul_zero, Complex.exp_zero, sub_self, smul_eq_mul, h2, mul_zero] at hδ1
    exact hδ1 rfl
  filter_upwards [hev] with δ hden
  have hexp_eq : Complex.exp ((β : ℂ) * (ω_j + δ)) = -Complex.exp ((β : ℂ) * δ) := by
    rw [mul_add, Complex.exp_add, exp_matsubara_eq_neg_one hβ j]
    ring
  simp only [gaussianFermiOcc]
  field_simp [hden]
  rw [hexp_eq]
  ring

/-- **Contour-block reproduction identity for Matsubara pole modes:**
    Setting `(A_j, B_j) = (-c_j, c_j)` at frequency `ω_j = -I * ν_j` gives:
    - `A_j * exp(-ω_j * (β - u)) * exp(-I * ω_j * s) = c_j * exp(-I * u * ν_j) * exp(-ν_j * s)`
    - `B_j * exp(ω_j * u) * exp(-I * ω_j * s) = c_j * exp(-I * u * ν_j) * exp(-ν_j * s)`
    - `A_j + B_j = 0` (preserving `⟨⟨1, 0| G_R = 0`). -/
theorem matsubara_pole_contour_identity {β : ℝ} (hβ : 0 < β) (j : ℕ) (c_j : ℂ)
    {u : ℝ} (_hu : u ∈ Set.Icc 0 β) (s : ℝ) :
    let ν_j : ℝ := matsubaraFreq β j
    let ω_j : ℂ := -I * (ν_j : ℂ)
    (-c_j) * Complex.exp (-ω_j * ((β - u : ℝ) : ℂ)) * Complex.exp (-I * ω_j * (s : ℂ)) =
      c_j * Complex.exp (-I * (u : ℂ) * (ν_j : ℂ)) * Complex.exp (-(ν_j * s : ℝ) : ℂ) ∧
    c_j * Complex.exp (ω_j * (u : ℂ)) * Complex.exp (-I * ω_j * (s : ℂ)) =
      c_j * Complex.exp (-I * (u : ℂ) * (ν_j : ℂ)) * Complex.exp (-(ν_j * s : ℝ) : ℂ) ∧
    (-c_j) + c_j = 0 := by
  intro ν_j ω_j
  have hexp_neg_β : Complex.exp (-ω_j * (β : ℂ)) = -1 := by
    have h1 : -ω_j * (β : ℂ) = -((β : ℂ) * ω_j) := by ring
    rw [h1, Complex.exp_neg, exp_matsubara_eq_neg_one hβ j, inv_neg, inv_one]
  have hexp_s : Complex.exp (-I * ω_j * (s : ℂ)) = Complex.exp (-(ν_j * s : ℝ) : ℂ) := by
    congr 1
    simp only [ω_j]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hexp_u : Complex.exp (ω_j * (u : ℂ)) = Complex.exp (-I * (u : ℂ) * (ν_j : ℂ)) := by
    congr 1; simp only [ω_j]; ring
  refine ⟨?_, ?_, neg_add_cancel c_j⟩
  · have hsplit : -ω_j * ((β - u : ℝ) : ℂ) = -ω_j * (β : ℂ) + ω_j * (u : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, hexp_neg_β, hexp_u, hexp_s]
    ring
  · rw [hexp_u, hexp_s]

end PoleModeAuxiliaryBath

end ImpurityComplexity
