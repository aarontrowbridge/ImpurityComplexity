import ImpurityComplexity.SpinBosonCutoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic

/-!
# Open Question 5: Bounded Impurity in a Smooth Bosonic Bath ($2^{O(\log^3 X)}$ Blueprint)

This module formalizes the six core analytical and operator-theoretic lemmas
underlying the $2^{O(\log^3 X)}$ complexity bound for a bounded impurity
coupled to a smooth bosonic bath:

1. **Sectorial bound on the Bose–Einstein thermal kernel**
   (`bosonic_thermal_kernel_large_bound`, `bosonic_thermal_kernel_small_bound`,
   `bosonic_thermal_kernel_sectorial_bound`):
   Uniform bounds on `g_u^B(ω) = exp(u ω) / (exp(β ω) - 1)` in the sector
   `|Im ω| ≤ |Re ω|` for `u ∈ [0, β]`: at most `3 / 2` when `β ‖ω‖ ≥ π / 2`,
   at most `8 / (β ‖ω‖)` when `0 < β ‖ω‖ ≤ π / 2`, and uniformly at most
   `8 * (1 + 1 / (β ‖ω‖))` (via the sharp bound `1 + √2 / (β ‖ω‖)`).
2. **$\beta$-independent $L^1$ cancellation for the correlated real–imaginary
   mixed kernel** (`bosonic_mixed_denom_ge`,
   `bosonic_mixed_kernel_beta_independent_L1`, `bosonic_ohmic_min_integral_le`):
   `‖exp(β (x - i γ)) - 1‖ ≥ |exp(β x) - 1|`,
   `∫₀^β ‖exp(τ (x - i γ)) / (exp(β (x - i γ)) - 1)‖ dτ ≤ 1 / |x|`,
   and the Ohmic integral `∫₀¹ min(t, 1 / x) dx ≤ 1 + log(1 + t)`.
3. **Quantum exponential moment inequality and Gaussian-in-`√K` tail**
   (`bosonic_exp_moment_step_bound_sinh`, `bosonic_exp_moment_step_bound`,
   `bosonic_gaussian_sqrt_tail`):
   For `f_α(n) = exp(2 α √(n + α²))` (`α ≥ 1`),
   `((f_α(n+1) - f_α(n)) / √(f_α(n) f_α(n+1))) √(n+1) ≤ 2 sinh(1/2) α ≤ (11/10) α`,
   implying the Markov + optimized-`α` tail bound
   `exp(-(1/2) (√K - c v s)²)` for `√K ≥ c v s + 2`.
4. **CPTP Fock-truncation anticommutator cancellation & boundary support**
   (`cptp_truncation_Lk_mul_eq`, `cptp_truncation_anticommutator_eq`,
   `cptp_truncation_dissipator_diff_eq`, `cptp_truncation_boundary_support`,
   `cptp_truncation_frob_le`):
   For the orthogonal Fock projection `Q` onto `deg < K` and any strictly
   lowering operator `L`, `L_K := Q L Q` satisfies `L_Kᴴ L_K = Q (Lᴴ L) Q`,
   the anticommutator `Q (Lᴴ L ρ + ρ Lᴴ L) Q` cancels identically against
   `L_Kᴴ L_K (Q ρ Q) + (Q ρ Q) L_Kᴴ L_K`, and `Q L (1 - Q)` is supported solely
   on the single boundary transition `K → K - 1`.
5. **Weyl / Gibbs partition ratio bound** (`quarter_ratio_poly_eq`,
   `quarter_ratio_le_four`, `gibbs_quarter_ratio_le_four`):
   `(1 - x⁴) / (1 - x) = 1 + x + x² + x³ ≤ 4` on `[0, 1)`, hence
   `∏_{m < M} (1 - exp(-β ω_m)) / (1 - exp(-β ω_m / 4)) ≤ 4^M`.
6. **Bosonic quasipolynomial Liouville & correlated-thermal complexity bound**
   (`bosonic_correlated_dim_quasipoly`):
   `(M_mix + 1)^{n_*} 2^{n_*} d_imp² (K + 1)^{2 M} ≤ exp(C_tot (log X)³)`
   for explicit `C_tot = C_n (C_M + 3) + 2 log d_imp + 2 C_M C_K`.
-/

namespace ImpurityComplexity

open Real Complex MeasureTheory Set Matrix

/-! ### 1. Sectorial bound on the bosonic Bose–Einstein thermal kernel -/

private lemma abs_re_ge_norm_div_sqrt_two {ω : ℂ} (hsec : |ω.im| ≤ |ω.re|) :
    ‖ω‖ ≤ Real.sqrt 2 * |ω.re| := by
  have hsq : ‖ω‖ ^ 2 ≤ (Real.sqrt 2 * |ω.re|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2),
      sq_abs]
    have him : ω.im ^ 2 ≤ ω.re ^ 2 := by
      have h := sq_le_sq.mpr hsec
      simpa using h
    nlinarith
  have h1 : 0 ≤ ‖ω‖ := norm_nonneg ω
  have h2 : 0 ≤ Real.sqrt 2 * |ω.re| := by positivity
  nlinarith [sq_nonneg (‖ω‖ - Real.sqrt 2 * |ω.re|)]

private lemma re_ne_zero_of_sectorial {ω : ℂ} (hω : ω ≠ 0) (hsec : |ω.im| ≤ |ω.re|) :
    ω.re ≠ 0 := by
  intro hre
  apply hω
  rw [hre, abs_zero] at hsec
  have him : ω.im = 0 := abs_nonpos_iff.mp hsec
  exact Complex.ext hre him

private lemma bosonic_kernel_le_exp_ratio {β u : ℝ} {ω : ℂ}
    (hβ : 0 < β) (hu : u ∈ Set.Icc (0 : ℝ) β) (hre : ω.re ≠ 0) :
    ‖Complex.exp ((u : ℂ) * ω) / (Complex.exp ((β : ℂ) * ω) - 1)‖ ≤
      Real.exp (β * |ω.re|) / (Real.exp (β * |ω.re|) - 1) := by
  rw [norm_div, Complex.norm_exp]
  have hure : ((u : ℂ) * ω).re = u * ω.re := by simp
  have hβre : ((β : ℂ) * ω).re = β * ω.re := by simp
  rw [hure]
  have hdenom_rev : |Real.exp (β * ω.re) - 1| ≤ ‖Complex.exp ((β : ℂ) * ω) - 1‖ := by
    have h := abs_norm_sub_norm_le (Complex.exp ((β : ℂ) * ω)) (1 : ℂ)
    rw [Complex.norm_exp, hβre, norm_one] at h
    exact h
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · have habs : |ω.re| = -ω.re := abs_of_neg hneg
    have hxpos : 0 < β * |ω.re| := mul_pos hβ (abs_pos.mpr hre)
    have hexp_lt1 : Real.exp (β * ω.re) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith
    have h1m_pos : 0 < 1 - Real.exp (β * ω.re) := by linarith
    have hdenom_ge : 1 - Real.exp (β * ω.re) ≤ ‖Complex.exp ((β : ℂ) * ω) - 1‖ := by
      rw [abs_of_neg (by linarith)] at hdenom_rev
      linarith
    have hnum_le : Real.exp (u * ω.re) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hu.1]
    have hstep : Real.exp (u * ω.re) / ‖Complex.exp ((β : ℂ) * ω) - 1‖ ≤
        1 / (1 - Real.exp (β * ω.re)) := by
      calc Real.exp (u * ω.re) / ‖Complex.exp ((β : ℂ) * ω) - 1‖
          ≤ 1 / ‖Complex.exp ((β : ℂ) * ω) - 1‖ :=
            div_le_div_of_nonneg_right hnum_le (norm_nonneg _)
        _ ≤ 1 / (1 - Real.exp (β * ω.re)) :=
            one_div_le_one_div_of_le h1m_pos hdenom_ge
    refine le_trans hstep ?_
    have heq : 1 / (1 - Real.exp (β * ω.re)) =
        Real.exp (β * |ω.re|) / (Real.exp (β * |ω.re|) - 1) := by
      rw [habs, mul_neg, Real.exp_neg]
      have hexp_gt1 : 1 < Real.exp (β * (-ω.re)) := by
        rw [Real.one_lt_exp_iff]; nlinarith
      have hne1 : Real.exp (β * (-ω.re)) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hne2 : Real.exp (β * (-ω.re)) - 1 ≠ 0 := by linarith
      have hne3 : 1 - (Real.exp (β * (-ω.re)))⁻¹ ≠ 0 := by
        intro h
        have : (Real.exp (β * (-ω.re)))⁻¹ = 1 := by linarith
        have : Real.exp (β * (-ω.re)) = 1 := inv_eq_one.mp this
        linarith
      field_simp [hne1, hne2, hne3]
    exact le_of_eq heq
  · have habs : |ω.re| = ω.re := abs_of_pos hpos
    have hexp_gt1 : 1 < Real.exp (β * ω.re) := by
      rw [Real.one_lt_exp_iff]
      exact mul_pos hβ hpos
    have hm1_pos : 0 < Real.exp (β * ω.re) - 1 := by linarith
    have hdenom_ge : Real.exp (β * ω.re) - 1 ≤ ‖Complex.exp ((β : ℂ) * ω) - 1‖ := by
      rw [abs_of_pos hm1_pos] at hdenom_rev
      exact hdenom_rev
    have hnum_le : Real.exp (u * ω.re) ≤ Real.exp (β * ω.re) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hu.2]
    rw [habs]
    calc Real.exp (u * ω.re) / ‖Complex.exp ((β : ℂ) * ω) - 1‖
        ≤ Real.exp (β * ω.re) / ‖Complex.exp ((β : ℂ) * ω) - 1‖ :=
          div_le_div_of_nonneg_right hnum_le (norm_nonneg _)
      _ ≤ Real.exp (β * ω.re) / (Real.exp (β * ω.re) - 1) :=
          div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hm1_pos hdenom_ge

/-- Sharp uniform sectorial bound on the bosonic Bose–Einstein thermal kernel:
`‖exp(u ω) / (exp(β ω) - 1)‖ ≤ 1 + √2 / (β ‖ω‖)` for all `β > 0`, `u ∈ [0, β]`,
`ω ≠ 0`, and `|Im ω| ≤ |Re ω|`. -/
theorem bosonic_thermal_kernel_bound_sharp
    (β u : ℝ) (ω : ℂ) (hβ : 0 < β) (hu : u ∈ Set.Icc (0 : ℝ) β)
    (hω : ω ≠ 0) (hsec : |ω.im| ≤ |ω.re|) :
    ‖Complex.exp ((u : ℂ) * ω) / (Complex.exp ((β : ℂ) * ω) - 1)‖ ≤
      1 + Real.sqrt 2 / (β * ‖ω‖) := by
  have hre : ω.re ≠ 0 := re_ne_zero_of_sectorial hω hsec
  have hxpos : 0 < β * |ω.re| := mul_pos hβ (abs_pos.mpr hre)
  have h1 : ‖Complex.exp ((u : ℂ) * ω) / (Complex.exp ((β : ℂ) * ω) - 1)‖ ≤
      Real.exp (β * |ω.re|) / (Real.exp (β * |ω.re|) - 1) :=
    bosonic_kernel_le_exp_ratio hβ hu hre
  have hexp_ge : β * |ω.re| ≤ Real.exp (β * |ω.re|) - 1 := by
    linarith [Real.add_one_le_exp (β * |ω.re|)]
  have hm1_pos : 0 < Real.exp (β * |ω.re|) - 1 := lt_of_lt_of_le hxpos hexp_ge
  have hratio_eq :
      Real.exp (β * |ω.re|) / (Real.exp (β * |ω.re|) - 1) =
        1 + 1 / (Real.exp (β * |ω.re|) - 1) := by
    field_simp [ne_of_gt hm1_pos]
    ring
  have h2 : 1 + 1 / (Real.exp (β * |ω.re|) - 1) ≤ 1 + 1 / (β * |ω.re|) := by
    gcongr
  have hnorm_le : β * ‖ω‖ ≤ Real.sqrt 2 * (β * |ω.re|) := by
    have h := abs_re_ge_norm_div_sqrt_two hsec
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hβ)
    linarith
  have hβω_pos : 0 < β * ‖ω‖ := mul_pos hβ (norm_pos_iff.mpr hω)
  have h3 : 1 / (β * |ω.re|) ≤ Real.sqrt 2 / (β * ‖ω‖) := by
    rw [div_le_div_iff₀ hxpos hβω_pos]
    linarith
  linarith [h1, hratio_eq, h2, h3]

/-- Large-argument sectorial bound on the bosonic thermal kernel:
when `β ‖ω‖ ≥ π / 2`, `‖exp(u ω) / (exp(β ω) - 1)‖ ≤ 3 / 2`. -/
theorem bosonic_thermal_kernel_large_bound
    (β u : ℝ) (ω : ℂ) (hβ : 0 < β) (hu : u ∈ Set.Icc (0 : ℝ) β)
    (hω : ω ≠ 0) (hsec : |ω.im| ≤ |ω.re|) (hlarge : Real.pi / 2 ≤ β * ‖ω‖) :
    ‖Complex.exp ((u : ℂ) * ω) / (Complex.exp ((β : ℂ) * ω) - 1)‖ ≤ 3 / 2 := by
  have hre : ω.re ≠ 0 := re_ne_zero_of_sectorial hω hsec
  have h1 : ‖Complex.exp ((u : ℂ) * ω) / (Complex.exp ((β : ℂ) * ω) - 1)‖ ≤
      Real.exp (β * |ω.re|) / (Real.exp (β * |ω.re|) - 1) :=
    bosonic_kernel_le_exp_ratio hβ hu hre
  have hx_ge : (111 / 100 : ℝ) ≤ β * |ω.re| := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hnorm_le : β * ‖ω‖ ≤ Real.sqrt 2 * (β * |ω.re|) := by
      have h := abs_re_ge_norm_div_sqrt_two hsec
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hβ)
      linarith
    have hsq_ge : (Real.pi / 2) ^ 2 ≤ (Real.sqrt 2 * (β * |ω.re|)) ^ 2 := by
      have hpi_nn : 0 ≤ Real.pi / 2 := by linarith
      exact pow_le_pow_left₀ hpi_nn (le_trans hlarge hnorm_le) 2
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)] at hsq_ge
    have hx_nn : 0 ≤ β * |ω.re| := by positivity
    have hsq_num : (111 / 100 : ℝ) ^ 2 ≤ (β * |ω.re|) ^ 2 := by
      have hpi2 : (3.1415 / 2 : ℝ) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        nlinarith
      nlinarith
    nlinarith [sq_nonneg (β * |ω.re| - 111 / 100)]
  have hexp_ge3 : (3 : ℝ) ≤ Real.exp (β * |ω.re|) := by
    have hmono : Real.exp (111 / 100 : ℝ) ≤ Real.exp (β * |ω.re|) :=
      Real.exp_le_exp.mpr hx_ge
    have htaylor := Real.sum_le_exp_of_nonneg (x := (111 / 100 : ℝ)) (by norm_num) 5
    simp [Finset.sum_range_succ, Nat.factorial] at htaylor
    linarith
  have hm1_pos : 0 < Real.exp (β * |ω.re|) - 1 := by linarith
  have h2 : Real.exp (β * |ω.re|) / (Real.exp (β * |ω.re|) - 1) ≤ 3 / 2 := by
    rw [div_le_iff₀ hm1_pos]
    linarith
  exact le_trans h1 h2

/-- Small-argument sectorial bound on the bosonic thermal kernel:
when `0 < β ‖ω‖ ≤ π / 2`, `‖exp(u ω) / (exp(β ω) - 1)‖ ≤ 8 / (β ‖ω‖)`. -/
theorem bosonic_thermal_kernel_small_bound
    (β u : ℝ) (ω : ℂ) (hβ : 0 < β) (hu : u ∈ Set.Icc (0 : ℝ) β)
    (hω : ω ≠ 0) (hsec : |ω.im| ≤ |ω.re|) (hsmall : β * ‖ω‖ ≤ Real.pi / 2) :
    ‖Complex.exp ((u : ℂ) * ω) / (Complex.exp ((β : ℂ) * ω) - 1)‖ ≤ 8 / (β * ‖ω‖) := by
  have hsharp := bosonic_thermal_kernel_bound_sharp β u ω hβ hu hω hsec
  have hβω_pos : 0 < β * ‖ω‖ := mul_pos hβ (norm_pos_iff.mpr hω)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    have h : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hcomb : 1 + Real.sqrt 2 / (β * ‖ω‖) ≤ 8 / (β * ‖ω‖) := by
    rw [show (1 : ℝ) + Real.sqrt 2 / (β * ‖ω‖) = (β * ‖ω‖ + Real.sqrt 2) / (β * ‖ω‖) by
      field_simp [ne_of_gt hβω_pos]]
    apply div_le_div_of_nonneg_right _ (le_of_lt hβω_pos)
    linarith
  exact le_trans hsharp hcomb

/-- Combined uniform sectorial bound on the bosonic Bose–Einstein thermal kernel:
for all `β > 0`, `u ∈ [0, β]`, `ω ≠ 0` with `|Im ω| ≤ |Re ω|`,
`‖exp(u ω) / (exp(β ω) - 1)‖ ≤ 8 * (1 + 1 / (β ‖ω‖))`. -/
theorem bosonic_thermal_kernel_sectorial_bound
    (β u : ℝ) (ω : ℂ) (hβ : 0 < β) (hu : u ∈ Set.Icc (0 : ℝ) β)
    (hω : ω ≠ 0) (hsec : |ω.im| ≤ |ω.re|) :
    ‖Complex.exp ((u : ℂ) * ω) / (Complex.exp ((β : ℂ) * ω) - 1)‖ ≤
      8 * (1 + 1 / (β * ‖ω‖)) := by
  have hsharp := bosonic_thermal_kernel_bound_sharp β u ω hβ hu hω hsec
  have hβω_pos : 0 < β * ‖ω‖ := mul_pos hβ (norm_pos_iff.mpr hω)
  have hsqrt2 : Real.sqrt 2 ≤ 8 := by
    have h : Real.sqrt 2 ≤ Real.sqrt 64 := Real.sqrt_le_sqrt (by norm_num)
    have h64 : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hdiv : Real.sqrt 2 / (β * ‖ω‖) ≤ 8 / (β * ‖ω‖) :=
    div_le_div_of_nonneg_right hsqrt2 (le_of_lt hβω_pos)
  linarith [show 8 * (1 + 1 / (β * ‖ω‖)) = 8 + 8 / (β * ‖ω‖) by ring]

/-! ### 2. β-independent L¹ cancellation for the correlated real–imaginary mixed kernel -/

/-- Reverse-triangle lower bound on the bosonic mixed-kernel denominator:
`‖exp(β (x - i γ)) - 1‖ ≥ |exp(β x) - 1|`. -/
theorem bosonic_mixed_denom_ge (β x γ : ℝ) :
    |Real.exp (β * x) - 1| ≤
      ‖Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) - 1‖ := by
  have h := abs_norm_sub_norm_le
    (Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ)))) (1 : ℂ)
  rw [Complex.norm_exp, norm_one] at h
  have hre : ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))).re = β * x := by
    simp [Complex.mul_re, Complex.sub_re]
  rw [hre] at h
  exact h

/-- Exact `β`-independent `L¹` cancellation bound for the correlated real–imaginary
mixed bosonic kernel: for all `β > 0`, `x ≠ 0`, and `γ : ℝ`,
`∫ τ in 0..β, ‖exp(τ (x - i γ)) / (exp(β (x - i γ)) - 1)‖ ≤ 1 / |x|`. -/
theorem bosonic_mixed_kernel_beta_independent_L1
    (β x γ : ℝ) (hβ : 0 < β) (hx : x ≠ 0) :
    ∫ τ in (0 : ℝ)..β,
      ‖Complex.exp ((τ : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) /
        (Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) - 1)‖ ≤
      1 / |x| := by
  set D : ℝ := ‖Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) - 1‖
  have hβx_ne : β * x ≠ 0 := mul_ne_zero (ne_of_gt hβ) hx
  have hexp_ne : Real.exp (β * x) - 1 ≠ 0 := by
    intro h
    have heq : Real.exp (β * x) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact hβx_ne (Real.exp_injective heq)
  have habs_pos : 0 < |Real.exp (β * x) - 1| := abs_pos.mpr hexp_ne
  have hD_ge : |Real.exp (β * x) - 1| ≤ D := bosonic_mixed_denom_ge β x γ
  have hD_pos : 0 < D := lt_of_lt_of_le habs_pos hD_ge
  have hrew : (fun τ : ℝ =>
      ‖Complex.exp ((τ : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) /
        (Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) - 1)‖) =
      fun τ : ℝ => Real.exp (τ * x) / D := by
    ext τ
    rw [norm_div, Complex.norm_exp]
    have hre : ((τ : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))).re = τ * x := by
      simp [Complex.mul_re, Complex.sub_re]
    rw [hre]
  rw [hrew, intervalIntegral.integral_div]
  have hint_exp : IntervalIntegrable (fun τ : ℝ => Real.exp (τ * x)) volume 0 β :=
    (by fun_prop : Continuous (fun τ : ℝ => Real.exp (τ * x))).intervalIntegrable 0 β
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) β,
      HasDerivAt (fun t : ℝ => Real.exp (t * x) / x) (Real.exp (τ * x)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun t : ℝ => t * x) x τ := by
      simpa using (hasDerivAt_id τ).mul_const x
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * x)) (Real.exp (τ * x) * x) τ := h1.exp
    convert h2.div_const x using 1
    field_simp [hx]
  have heval : ∫ τ in (0 : ℝ)..β, Real.exp (τ * x) = (Real.exp (β * x) - 1) / x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
    simp only [zero_mul, Real.exp_zero]
    ring
  rw [heval]
  have hquot_eq : (Real.exp (β * x) - 1) / x = |Real.exp (β * x) - 1| / |x| := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hexp_lt : Real.exp (β * x) < 1 := by
        rw [Real.exp_lt_one_iff]; nlinarith
      rw [abs_of_neg (by linarith), abs_of_neg hneg]
      ring
    · have hexp_gt : 1 < Real.exp (β * x) := by
        rw [Real.one_lt_exp_iff]; exact mul_pos hβ hpos
      rw [abs_of_pos (by linarith), abs_of_pos hpos]
  rw [hquot_eq]
  have hdiv_le : (|Real.exp (β * x) - 1| / |x|) / D ≤
      (|Real.exp (β * x) - 1| / |x|) / |Real.exp (β * x) - 1| := by
    apply div_le_div_of_nonneg_left _ habs_pos hD_ge
    exact div_nonneg (le_of_lt habs_pos) (abs_nonneg x)
  refine le_trans hdiv_le ?_
  have hsimp : (|Real.exp (β * x) - 1| / |x|) / |Real.exp (β * x) - 1| = 1 / |x| := by
    field_simp [ne_of_gt habs_pos, ne_of_gt (abs_pos.mpr hx)]
  exact le_of_eq hsimp

/-- Ohmic integral bound: for all `t ≥ 0`,
`∫ x in 0..1, min t (1 / x) ≤ 1 + Real.log (1 + t)`. -/
theorem bosonic_ohmic_min_integral_le (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..1, min t (1 / x) ≤ 1 + Real.log (1 + t) := by
  by_cases ht1 : t ≤ 1
  · have hcongr : ∫ x in (0 : ℝ)..1, min t (1 / x) = ∫ _x in (0 : ℝ)..1, t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hx_pos : 0 < x := hx.1
      have h1x : 1 ≤ 1 / x := by
        rw [le_div_iff₀ hx_pos, one_mul]
        exact hx.2
      exact min_eq_left (le_trans ht1 h1x)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    have hlog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    linarith
  · push Not at ht1
    have ht_pos : 0 < t := by linarith
    set a : ℝ := 1 / t
    have ha_pos : 0 < a := by positivity
    have ha_lt1 : a < 1 := by
      change 1 / t < 1
      rw [div_lt_one ht_pos]
      exact ht1
    have hcongr1 : ∀ x ∈ Set.uIoc (0 : ℝ) a, min t (1 / x) = t := by
      intro x hx
      rw [Set.uIoc_of_le (le_of_lt ha_pos)] at hx
      have h1x : t ≤ 1 / x := by
        rw [le_div_iff₀ hx.1]
        have hxa : x ≤ 1 / t := hx.2
        have hmul := mul_le_mul_of_nonneg_left hxa (le_of_lt ht_pos)
        rw [mul_one_div_cancel (ne_of_gt ht_pos)] at hmul
        linarith
      exact min_eq_left h1x
    have hcongr2 : ∀ x ∈ Set.uIoc a (1 : ℝ), min t (1 / x) = 1 / x := by
      intro x hx
      rw [Set.uIoc_of_le (le_of_lt ha_lt1)] at hx
      have hx_pos : 0 < x := lt_trans ha_pos hx.1
      have h1x : 1 / x ≤ t := by
        rw [div_le_iff₀ hx_pos]
        have hxa : 1 / t ≤ x := le_of_lt hx.1
        have hmul := mul_le_mul_of_nonneg_left hxa (le_of_lt ht_pos)
        rw [mul_one_div_cancel (ne_of_gt ht_pos)] at hmul
        linarith
      exact min_eq_right h1x
    have hint1 : IntervalIntegrable (fun x : ℝ => min t (1 / x)) volume 0 a := by
      have hconst : IntervalIntegrable (fun _ : ℝ => t) volume 0 a := intervalIntegrable_const
      refine hconst.congr ?_
      intro x hx
      exact (hcongr1 x hx).symm
    have hint2 : IntervalIntegrable (fun x : ℝ => min t (1 / x)) volume a 1 := by
      have hinv : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / x) volume a 1 := by
        apply ContinuousOn.intervalIntegrable
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt ha_lt1)] at hx
        have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha_pos hx.1)
        exact (continuousAt_const.div continuousAt_id hx_ne).continuousWithinAt
      refine hinv.congr ?_
      intro x hx
      exact (hcongr2 x hx).symm
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    rw [hsplit]
    have hval1 : ∫ x in (0 : ℝ)..a, min t (1 / x) = 1 := by
      have hc : ∫ x in (0 : ℝ)..a, min t (1 / x) = ∫ _x in (0 : ℝ)..a, t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        exact hcongr1 x hx
      rw [hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      change (1 / t) * t = 1
      field_simp [ne_of_gt ht_pos]
    have hval2 : ∫ x in a..(1 : ℝ), min t (1 / x) = Real.log t := by
      have hc : ∫ x in a..(1 : ℝ), min t (1 / x) = ∫ x in a..(1 : ℝ), (1 : ℝ) / x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        exact hcongr2 x hx
      rw [hc]
      have hderiv : ∀ x ∈ Set.uIcc a (1 : ℝ),
          HasDerivAt Real.log ((1 : ℝ) / x) x := by
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt ha_lt1)] at hx
        have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha_pos hx.1)
        simpa [one_div] using Real.hasDerivAt_log hx_ne
      have hinv_int : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / x) volume a 1 := by
        apply ContinuousOn.intervalIntegrable
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt ha_lt1)] at hx
        have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha_pos hx.1)
        exact (continuousAt_const.div continuousAt_id hx_ne).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinv_int, Real.log_one]
      change 0 - Real.log (1 / t) = Real.log t
      rw [Real.log_div one_ne_zero (ne_of_gt ht_pos), Real.log_one]
      ring
    rw [hval1, hval2]
    have hlog_le : Real.log t ≤ Real.log (1 + t) :=
      Real.log_le_log ht_pos (by linarith)
    linarith

/-! ### 3. Quantum exponential moment inequality and Gaussian-in-`√K` tail -/

/-- Exponential Fock-moment weight `f_α(n) = exp(2 α √(n + α²))`. -/
noncomputable def bosonicExpWeight (α : ℝ) (n : ℕ) : ℝ :=
  Real.exp (2 * α * Real.sqrt ((n : ℝ) + α ^ 2))

private lemma hasDerivAt_sinh_aux (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have hfn : Real.sinh = fun y : ℝ => (Real.exp y - Real.exp (-y)) / 2 := by
    ext y; exact Real.sinh_eq y
  rw [hfn, Real.cosh_eq]
  have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  convert (h1.sub h2).div_const 2 using 1
  ring

private lemma hasDerivAt_cosh_aux (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have hfn : Real.cosh = fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2 := by
    ext y; exact Real.cosh_eq y
  rw [hfn, Real.sinh_eq]
  have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  convert (h1.add h2).div_const 2 using 1
  ring

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sinh_convexOn_nonneg : ConvexOn ℝ (Set.Ici (0 : ℝ)) Real.sinh := by
  apply convexOn_of_deriv2_nonneg (convex_Ici 0)
  · exact Real.continuous_sinh.continuousOn
  · exact Differentiable.differentiableOn (fun x => (hasDerivAt_sinh_aux x).differentiableAt)
  · have hderiv : deriv Real.sinh = Real.cosh := by
      ext x; exact (hasDerivAt_sinh_aux x).deriv
    rw [hderiv]
    exact Differentiable.differentiableOn (fun x => (hasDerivAt_cosh_aux x).differentiableAt)
  · intro x hx
    have hderiv1 : deriv Real.sinh = Real.cosh := by
      ext y; exact (hasDerivAt_sinh_aux y).deriv
    have hderiv2 : deriv Real.cosh = Real.sinh := by
      ext y; exact (hasDerivAt_cosh_aux y).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hderiv1, hderiv2]
    rw [interior_Ici] at hx
    exact sinh_nonneg_of_nonneg (le_of_lt hx)

private lemma sinh_le_two_sinh_half_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.sinh u ≤ 2 * Real.sinh (1 / 2) * u := by
  have hconv := sinh_convexOn_nonneg.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (show (0 : ℝ) ≤ 1 - 2 * u by linarith)
    (show (0 : ℝ) ≤ 2 * u by linarith)
    (by ring : (1 - 2 * u) + 2 * u = 1)
  have harg : (1 - 2 * u) • (0 : ℝ) + (2 * u) • (1 / 2 : ℝ) = u := by
    simp only [smul_eq_mul]; ring
  rw [harg] at hconv
  simp only [smul_eq_mul, Real.sinh_zero, mul_zero, zero_add] at hconv
  linarith

private lemma two_sinh_half_le : 2 * Real.sinh (1 / 2 : ℝ) ≤ 11 / 10 := by
  rw [Real.sinh_eq]
  have hhalf_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 1.65 := by
    nlinarith [sq_nonneg (Real.exp (1 / 2 : ℝ) - 1.65)]
  have hexp_gt : 1.64 < Real.exp (1 / 2 : ℝ) := by
    nlinarith [sq_nonneg (Real.exp (1 / 2 : ℝ) - 1.64)]
  have hinv : Real.exp (-(1 / 2 : ℝ)) = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg (1 / 2)
  have hinv_gt : (1.65 : ℝ)⁻¹ < Real.exp (-(1 / 2 : ℝ)) := by
    rw [hinv]
    exact inv_strictAnti₀ hhalf_pos hexp_lt
  have h1 : (2 : ℝ) * ((Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ))) / 2) =
      Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ)) := by ring
  rw [h1]
  have hinv_num : (6 / 10 : ℝ) ≤ (1.65 : ℝ)⁻¹ := by norm_num
  linarith

/-- Sharp step bound for the quantum exponential moment weight `f_α(n)`:
for all `α ≥ 1` and `n : ℕ`,
`((f_α(n+1) - f_α(n)) / √(f_α(n) f_α(n+1))) * √(n+1) ≤ 2 sinh(1/2) * α`. -/
theorem bosonic_exp_moment_step_bound_sinh (α : ℝ) (hα : 1 ≤ α) (n : ℕ) :
    (bosonicExpWeight α (n + 1) - bosonicExpWeight α n) /
        Real.sqrt (bosonicExpWeight α n * bosonicExpWeight α (n + 1)) *
      Real.sqrt ((n : ℝ) + 1) ≤
      2 * Real.sinh (1 / 2) * α := by
  set A : ℝ := 2 * α * Real.sqrt ((n : ℝ) + α ^ 2)
  set B : ℝ := 2 * α * Real.sqrt (((n + 1 : ℕ) : ℝ) + α ^ 2)
  set u : ℝ := (B - A) / 2
  have hα_pos : 0 < α := by linarith
  have hdenom : Real.sqrt (bosonicExpWeight α n * bosonicExpWeight α (n + 1)) =
      Real.exp ((A + B) / 2) := by
    change Real.sqrt (Real.exp A * Real.exp B) = Real.exp ((A + B) / 2)
    rw [← Real.exp_add]
    have hsq : Real.exp ((A + B) / 2) ^ 2 = Real.exp (A + B) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  have hratio : (bosonicExpWeight α (n + 1) - bosonicExpWeight α n) /
      Real.sqrt (bosonicExpWeight α n * bosonicExpWeight α (n + 1)) = 2 * Real.sinh u := by
    rw [hdenom]
    change (Real.exp B - Real.exp A) / Real.exp ((A + B) / 2) = 2 * Real.sinh ((B - A) / 2)
    rw [Real.sinh_eq]
    have hpos : Real.exp ((A + B) / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hB : Real.exp B / Real.exp ((A + B) / 2) = Real.exp ((B - A) / 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hA : Real.exp A / Real.exp ((A + B) / 2) = Real.exp (-((B - A) / 2)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [sub_div, hB, hA]
    ring
  rw [hratio]
  set s0 : ℝ := Real.sqrt ((n : ℝ) + α ^ 2)
  set s1 : ℝ := Real.sqrt (((n + 1 : ℕ) : ℝ) + α ^ 2)
  have hs0_ge_α : α ≤ s0 := by
    have h : α ^ 2 ≤ (n : ℝ) + α ^ 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq (le_of_lt hα_pos)).symm
      _ ≤ Real.sqrt ((n : ℝ) + α ^ 2) := Real.sqrt_le_sqrt h
  have hs1_ge_α : α ≤ s1 := by
    have h : α ^ 2 ≤ ((n + 1 : ℕ) : ℝ) + α ^ 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
    calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq (le_of_lt hα_pos)).symm
      _ ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) + α ^ 2) := Real.sqrt_le_sqrt h
  have hs0_ge_sn : Real.sqrt ((n : ℝ) + 1) ≤ s0 := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have hs1_ge_sn : Real.sqrt ((n : ℝ) + 1) ≤ s1 := by
    apply Real.sqrt_le_sqrt
    push_cast
    nlinarith
  have hsum_pos : 0 < s1 + s0 := by linarith
  have hdiff_mul : (s1 - s0) * (s1 + s0) = 1 := by
    have h1 : s1 ^ 2 = ((n + 1 : ℕ) : ℝ) + α ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h0 : s0 ^ 2 = (n : ℝ) + α ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hdiff : (s1 - s0) * (s1 + s0) = s1 ^ 2 - s0 ^ 2 := by ring
    rw [hdiff, h1, h0]
    push_cast
    ring
  have hu_eq : u = α / (s1 + s0) := by
    change (2 * α * s1 - 2 * α * s0) / 2 = α / (s1 + s0)
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    calc (2 * α * s1 - 2 * α * s0) / 2 * (s1 + s0)
        = α * ((s1 - s0) * (s1 + s0)) := by ring
      _ = α * 1 := by rw [hdiff_mul]
      _ = α := mul_one α
  have hu_nn : 0 ≤ u := by
    rw [hu_eq]; positivity
  have hu_le_half : u ≤ 1 / 2 := by
    rw [hu_eq, div_le_iff₀ hsum_pos]
    linarith
  have hu_sqrt_le : u * Real.sqrt ((n : ℝ) + 1) ≤ α / 2 := by
    rw [hu_eq]
    have hsn_nn : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
    have hle : 2 * Real.sqrt ((n : ℝ) + 1) ≤ s1 + s0 := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hsum_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hsinh_le := sinh_le_two_sinh_half_mul hu_nn hu_le_half
  have hsinh_pos : 0 ≤ Real.sinh (1 / 2 : ℝ) := sinh_nonneg_of_nonneg (by norm_num)
  have hsn_nn : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
  calc (2 * Real.sinh u) * Real.sqrt ((n : ℝ) + 1)
      ≤ (2 * (2 * Real.sinh (1 / 2) * u)) * Real.sqrt ((n : ℝ) + 1) := by gcongr
    _ = (4 * Real.sinh (1 / 2)) * (u * Real.sqrt ((n : ℝ) + 1)) := by ring
    _ ≤ (4 * Real.sinh (1 / 2)) * (α / 2) := by
        apply mul_le_mul_of_nonneg_left hu_sqrt_le (by positivity)
    _ = 2 * Real.sinh (1 / 2) * α := by ring

/-- Concrete numerical step bound for the quantum exponential moment weight:
for all `α ≥ 1` and `n : ℕ`,
`((f_α(n+1) - f_α(n)) / √(f_α(n) f_α(n+1))) * √(n+1) ≤ (11 / 10) * α`. -/
theorem bosonic_exp_moment_step_bound (α : ℝ) (hα : 1 ≤ α) (n : ℕ) :
    (bosonicExpWeight α (n + 1) - bosonicExpWeight α n) /
        Real.sqrt (bosonicExpWeight α n * bosonicExpWeight α (n + 1)) *
      Real.sqrt ((n : ℝ) + 1) ≤
      (11 / 10 : ℝ) * α := by
  refine le_trans (bosonic_exp_moment_step_bound_sinh α hα n) ?_
  have hα_nn : 0 ≤ α := by linarith
  exact mul_le_mul_of_nonneg_right two_sinh_half_le hα_nn

/-- Markov + optimized-`α` Gaussian-in-`√K` tail bound:
if a nonnegative distribution `p : ℕ → ℝ` satisfies the exponential-moment
growth bound `∑' n, f_α(n) p(n) ≤ f_α(0) exp(c α v s)` for all `α ≥ 1`, then
for every `K : ℕ` with `√K ≥ c v s + 2`,
`∑' n, (if K ≤ n then p n else 0) ≤ exp(-(1/2) (√K - c v s)²)`. -/
theorem bosonic_gaussian_sqrt_tail
    (p : ℕ → ℝ) (c v s : ℝ) (K : ℕ)
    (hp : ∀ n : ℕ, 0 ≤ p n)
    (hsum : ∀ α : ℝ, 1 ≤ α → Summable (fun n : ℕ => bosonicExpWeight α n * p n))
    (hmom : ∀ α : ℝ, 1 ≤ α →
      (∑' n : ℕ, bosonicExpWeight α n * p n) ≤
        bosonicExpWeight α 0 * Real.exp (c * α * v * s))
    (hK : c * v * s + 2 ≤ Real.sqrt (K : ℝ)) :
    (∑' n : ℕ, if K ≤ n then p n else 0) ≤
      Real.exp (-(1 / 2 : ℝ) * (Real.sqrt (K : ℝ) - c * v * s) ^ 2) := by
  have hmarkov : ∀ α : ℝ, 1 ≤ α →
      (∑' n : ℕ, if K ≤ n then p n else 0) ≤
        Real.exp (2 * α ^ 2 - 2 * α * Real.sqrt ((K : ℝ) + α ^ 2) + c * α * v * s) := by
    intro α hα
    have hα_pos : 0 < α := by linarith
    have hfK_pos : 0 < bosonicExpWeight α K := Real.exp_pos _
    have hterm : ∀ n : ℕ,
        (if K ≤ n then p n else 0) ≤
          (bosonicExpWeight α K)⁻¹ * (bosonicExpWeight α n * p n) := by
      intro n
      split_ifs with hKn
      · have hf_mono : bosonicExpWeight α K ≤ bosonicExpWeight α n := by
          unfold bosonicExpWeight
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.sqrt_le_sqrt
          have hKn' : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hKn
          linarith
        have h1 : bosonicExpWeight α K * p n ≤ bosonicExpWeight α n * p n :=
          mul_le_mul_of_nonneg_right hf_mono (hp n)
        calc p n = (bosonicExpWeight α K)⁻¹ * (bosonicExpWeight α K * p n) := by
              field_simp [ne_of_gt hfK_pos]
          _ ≤ (bosonicExpWeight α K)⁻¹ * (bosonicExpWeight α n * p n) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hfK_pos))
      · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hfK_pos))
          (mul_nonneg (le_of_lt (Real.exp_pos _)) (hp n))
    have hsum_rhs : Summable (fun n : ℕ =>
        (bosonicExpWeight α K)⁻¹ * (bosonicExpWeight α n * p n)) :=
      (hsum α hα).mul_left _
    have hsum_lhs : Summable (fun n : ℕ => if K ≤ n then p n else 0) := by
      apply Summable.of_nonneg_of_le _ hterm hsum_rhs
      intro n
      split_ifs
      · exact hp n
      · exact le_rfl
    have hle := hsum_lhs.tsum_le_tsum hterm hsum_rhs
    rw [tsum_mul_left] at hle
    have hmom_α := hmom α hα
    have hstep : (bosonicExpWeight α K)⁻¹ * (∑' n : ℕ, bosonicExpWeight α n * p n) ≤
        (bosonicExpWeight α K)⁻¹ * (bosonicExpWeight α 0 * Real.exp (c * α * v * s)) :=
      mul_le_mul_of_nonneg_left hmom_α (inv_nonneg.mpr (le_of_lt hfK_pos))
    refine le_trans (le_trans hle hstep) ?_
    have hf0 : bosonicExpWeight α 0 = Real.exp (2 * α ^ 2) := by
      unfold bosonicExpWeight
      simp only [Nat.cast_zero, zero_add, Real.sqrt_sq (le_of_lt hα_pos)]
      congr 1; ring
    rw [hf0]
    unfold bosonicExpWeight
    rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  set M : ℝ := c * v * s
  set R : ℝ := Real.sqrt (K : ℝ)
  by_cases hM : 0 ≤ M
  · set α : ℝ := (R - M) / 2
    have hα : 1 ≤ α := by
      change 1 ≤ (R - M) / 2
      linarith
    refine le_trans (hmarkov α hα) ?_
    apply Real.exp_le_exp.mpr
    have hsqrt_ge : R ≤ Real.sqrt ((K : ℝ) + α ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg α])
    have hα_nn : 0 ≤ α := by linarith
    have h1 : 2 * α ^ 2 - 2 * α * Real.sqrt ((K : ℝ) + α ^ 2) + c * α * v * s ≤
        2 * α ^ 2 - 2 * α * R + M * α := by
      have : c * α * v * s = M * α := by ring
      nlinarith
    have h2 : 2 * α ^ 2 - 2 * α * R + M * α = -(1 / 2 : ℝ) * R * (R - M) := by
      change 2 * ((R - M) / 2) ^ 2 - 2 * ((R - M) / 2) * R + M * ((R - M) / 2) = _
      ring
    have h3 : -(1 / 2 : ℝ) * R * (R - M) ≤ -(1 / 2 : ℝ) * (R - M) ^ 2 := by
      nlinarith
    linarith
  · push Not at hM
    set α : ℝ := max 1 ((R - M) ^ 2 / (2 * (-M)))
    have hα1 : 1 ≤ α := le_max_left _ _
    have hα2 : (R - M) ^ 2 / (2 * (-M)) ≤ α := le_max_right _ _
    refine le_trans (hmarkov α hα1) ?_
    apply Real.exp_le_exp.mpr
    have hα_pos : 0 < α := by linarith
    have hsqrt_ge : α ≤ Real.sqrt ((K : ℝ) + α ^ 2) := by
      calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq (le_of_lt hα_pos)).symm
        _ ≤ Real.sqrt ((K : ℝ) + α ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) K])
    have hterm1 : 2 * α ^ 2 - 2 * α * Real.sqrt ((K : ℝ) + α ^ 2) ≤ 0 := by
      nlinarith
    have hnegM_pos : 0 < -M := by linarith
    have hmul : (R - M) ^ 2 / 2 ≤ (-M) * α := by
      have h := mul_le_mul_of_nonneg_left hα2 (le_of_lt hnegM_pos)
      have hsimp : (-M) * ((R - M) ^ 2 / (2 * (-M))) = (R - M) ^ 2 / 2 := by
        field_simp [ne_of_gt hnegM_pos, ne_of_lt hM]
      linarith
    have hMα : c * α * v * s = M * α := by ring
    linarith

/-! ### 4. CPTP Fock-truncation anticommutator cancellation & boundary support -/

/-- Orthogonal Fock projection onto the truncated sector `deg i < K`. -/
def fockProj {n : Type*} [DecidableEq n] (deg : n → ℕ) (K : ℕ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => if deg i < K then (1 : ℂ) else 0)

lemma fockProj_mul_self {n : Type*} [Fintype n] [DecidableEq n] (deg : n → ℕ) (K : ℕ) :
    fockProj deg K * fockProj deg K = fockProj deg K := by
  unfold fockProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  split_ifs <;> simp

lemma fockProj_conjTranspose {n : Type*} [DecidableEq n] (deg : n → ℕ) (K : ℕ) :
    (fockProj deg K)ᴴ = fockProj deg K := by
  unfold fockProj
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  split_ifs with h <;> simp [h]

/-- Pure algebraic identity for a jump operator preserving the range of an
orthogonal projection (`L Q = Q L Q`): `L_Kᴴ L_K = Q (Lᴴ L) Q` where `L_K = Q L Q`. -/
theorem cptp_truncation_Lk_mul_eq {n : Type*} [Fintype n]
    (Q L : Matrix n n ℂ)
    (hQ_herm : Qᴴ = Q)
    (hL_inv : L * Q = Q * L * Q) :
    let L_K := Q * L * Q
    L_Kᴴ * L_K = Q * (Lᴴ * L) * Q := by
  intro L_K
  have hLK : L_K = L * Q := hL_inv.symm
  rw [hLK, Matrix.conjTranspose_mul, hQ_herm]
  simp only [Matrix.mul_assoc]

lemma fock_lowering_preserves_proj {n : Type*} [Fintype n] [DecidableEq n]
    (deg : n → ℕ) (K : ℕ) (L : Matrix n n ℂ)
    (hL_lower : ∀ i j : n, L i j ≠ 0 → deg i + 1 = deg j) :
    L * fockProj deg K = fockProj deg K * L * fockProj deg K := by
  ext i j
  unfold fockProj
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hLij : L i j = 0
  · simp [hLij]
  · have hdeg := hL_lower i j hLij
    by_cases hj : deg j < K
    · have hi : deg i < K := by omega
      simp [hi, hj]
    · simp [hj]

lemma fock_lowering_number_comm {n : Type*} [Fintype n] [DecidableEq n]
    (deg : n → ℕ) (K : ℕ) (L : Matrix n n ℂ)
    (hL_lower : ∀ i j : n, L i j ≠ 0 → deg i + 1 = deg j) :
    fockProj deg K * (Lᴴ * L) = (Lᴴ * L) * fockProj deg K := by
  ext i j
  unfold fockProj
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hdeg_eq : deg i = deg j
  · rw [hdeg_eq]
    by_cases hj : deg j < K <;> simp [hj]
  · have hzero : (Lᴴ * L) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : L k i = 0
      · simp [Matrix.conjTranspose_apply, hki]
      · by_cases hkj : L k j = 0
        · simp [hkj]
        · exfalso
          have h1 := hL_lower k i hki
          have h2 := hL_lower k j hkj
          exact hdeg_eq (by omega)
    simp [hzero]

/-- CPTP Fock-truncation anticommutator cancellation theorem:
for the orthogonal projection `Q = fockProj deg K` onto `deg < K` and any
operator `L` strictly lowering `deg` by `1`, `L_K := Q * L * Q` satisfies
1. `L_Kᴴ * L_K = Q * (Lᴴ * L) * Q`, and
2. `Q * (Lᴴ * L * ρ + ρ * Lᴴ * L) * Q = L_Kᴴ * L_K * (Q * ρ * Q) + (Q * ρ * Q) * (L_Kᴴ * L_K)`
identically for every matrix `ρ`. -/
theorem cptp_truncation_anticommutator_eq {n : Type*} [Fintype n] [DecidableEq n]
    (deg : n → ℕ) (K : ℕ) (L ρ : Matrix n n ℂ)
    (hL_lower : ∀ i j : n, L i j ≠ 0 → deg i + 1 = deg j) :
    let Q := fockProj deg K
    let L_K := Q * L * Q
    L_Kᴴ * L_K = Q * (Lᴴ * L) * Q ∧
      Q * (Lᴴ * L * ρ + ρ * Lᴴ * L) * Q =
        L_Kᴴ * L_K * (Q * ρ * Q) + (Q * ρ * Q) * (L_Kᴴ * L_K) := by
  intro Q L_K
  have hQ_idem : Q * Q = Q := fockProj_mul_self deg K
  have hQ_herm : Qᴴ = Q := fockProj_conjTranspose deg K
  have hL_inv : L * Q = Q * L * Q := fock_lowering_preserves_proj deg K L hL_lower
  have hcomm : Q * (Lᴴ * L) = (Lᴴ * L) * Q := fock_lowering_number_comm deg K L hL_lower
  have hLk : L_Kᴴ * L_K = Q * (Lᴴ * L) * Q :=
    cptp_truncation_Lk_mul_eq Q L hQ_herm hL_inv
  refine ⟨hLk, ?_⟩
  rw [hLk, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · calc Q * (Lᴴ * L * ρ) * Q
        = (Q * (Lᴴ * L)) * ρ * Q := by simp only [Matrix.mul_assoc]
      _ = ((Lᴴ * L) * Q) * ρ * Q := by rw [hcomm]
      _ = (Lᴴ * L) * (Q * Q) * ρ * Q := by rw [hQ_idem]
      _ = ((Lᴴ * L) * Q) * Q * ρ * Q := by simp only [Matrix.mul_assoc]
      _ = (Q * (Lᴴ * L)) * Q * ρ * Q := by rw [← hcomm]
      _ = (Q * (Lᴴ * L) * Q) * (Q * ρ * Q) := by
            calc (Q * (Lᴴ * L)) * Q * ρ * Q
                = Q * (Lᴴ * L) * (Q * Q) * ρ * Q := by rw [hQ_idem]
              _ = (Q * (Lᴴ * L) * Q) * (Q * ρ * Q) := by simp only [Matrix.mul_assoc]
  · calc Q * (ρ * Lᴴ * L) * Q
        = Q * ρ * ((Lᴴ * L) * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * ρ * (Q * (Lᴴ * L)) := by rw [← hcomm]
      _ = Q * ρ * ((Q * Q) * (Lᴴ * L)) := by rw [hQ_idem]
      _ = Q * ρ * Q * (Q * (Lᴴ * L)) := by simp only [Matrix.mul_assoc]
      _ = Q * ρ * Q * ((Lᴴ * L) * Q) := by rw [hcomm]
      _ = (Q * ρ * Q) * (Q * (Lᴴ * L) * Q) := by
            calc Q * ρ * Q * ((Lᴴ * L) * Q)
                = Q * ρ * (Q * Q) * ((Lᴴ * L) * Q) := by rw [hQ_idem]
              _ = (Q * ρ * Q) * (Q * (Lᴴ * L) * Q) := by simp only [Matrix.mul_assoc]

/-- Exact Lindblad dissipator truncation difference: because the anticommutator
cancels identically, the projected dissipator difference reduces purely to the
jump-term boundary leakage `Q * L * (ρ - Q * ρ * Q) * Lᴴ * Q`. -/
theorem cptp_truncation_dissipator_diff_eq {n : Type*} [Fintype n] [DecidableEq n]
    (deg : n → ℕ) (K : ℕ) (L ρ : Matrix n n ℂ)
    (hL_lower : ∀ i j : n, L i j ≠ 0 → deg i + 1 = deg j) :
    let Q := fockProj deg K
    let L_K := Q * L * Q
    Q * (L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L)) * Q -
      (L_K * (Q * ρ * Q) * L_Kᴴ -
        (1 / 2 : ℂ) • (L_Kᴴ * L_K * (Q * ρ * Q) + (Q * ρ * Q) * (L_Kᴴ * L_K))) =
      Q * L * (ρ - Q * ρ * Q) * Lᴴ * Q := by
  intro Q L_K
  have hanti := (cptp_truncation_anticommutator_eq deg K L ρ hL_lower).2
  have hQ_herm : Qᴴ = Q := fockProj_conjTranspose deg K
  have hQ_idem : Q * Q = Q := fockProj_mul_self deg K
  have hjump : L_K * (Q * ρ * Q) * L_Kᴴ = Q * L * (Q * ρ * Q) * Lᴴ * Q := by
    change (Q * L * Q) * (Q * ρ * Q) * (Q * L * Q)ᴴ = Q * L * (Q * ρ * Q) * Lᴴ * Q
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ_herm]
    calc Q * L * Q * (Q * ρ * Q) * (Q * (Lᴴ * Q))
        = Q * L * (Q * Q) * ρ * (Q * Q) * Lᴴ * Q := by simp only [Matrix.mul_assoc]
      _ = Q * L * Q * ρ * Q * Lᴴ * Q := by rw [hQ_idem]
      _ = Q * L * (Q * ρ * Q) * Lᴴ * Q := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hanti, hjump]
  calc Q * (L * ρ * Lᴴ) * Q -
        (1 / 2 : ℂ) • (L_Kᴴ * L_K * (Q * ρ * Q) + (Q * ρ * Q) * (L_Kᴴ * L_K)) -
        (Q * L * (Q * ρ * Q) * Lᴴ * Q -
          (1 / 2 : ℂ) • (L_Kᴴ * L_K * (Q * ρ * Q) + (Q * ρ * Q) * (L_Kᴴ * L_K)))
      = Q * (L * ρ * Lᴴ) * Q - Q * L * (Q * ρ * Q) * Lᴴ * Q := by abel
    _ = Q * L * (ρ - Q * ρ * Q) * Lᴴ * Q := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Single-shell boundary support of the Fock-truncation leakage operator:
`Q * L * (1 - Q)` is supported exclusively on the transition `deg j = K` to
`deg i + 1 = K`. -/
theorem cptp_truncation_boundary_support {n : Type*} [Fintype n] [DecidableEq n]
    (deg : n → ℕ) (K : ℕ) (L : Matrix n n ℂ)
    (hL_lower : ∀ i j : n, L i j ≠ 0 → deg i + 1 = deg j)
    (i j : n) (h : (fockProj deg K * L * (1 - fockProj deg K)) i j ≠ 0) :
    deg i + 1 = K ∧ deg j = K := by
  have h1m : (1 - fockProj deg K) =
      Matrix.diagonal (fun k => if deg k < K then (0 : ℂ) else 1) := by
    unfold fockProj
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : deg a < K <;> simp [ha]
    · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
  rw [h1m] at h
  unfold fockProj at h
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  by_cases hi : deg i < K
  · by_cases hj : deg j < K
    · simp [hi, hj] at h
    · simp [hi, hj] at h
      have hdeg := hL_lower i j h
      omega
  · simp [hi] at h

/-- Schur / Frobenius contraction of the Fock projection `A ↦ Q * A * Q`:
`∑ i, ∑ j, ‖(Q * A * Q) i j‖² ≤ ∑ i, ∑ j, ‖A i j‖²`. -/
theorem cptp_truncation_frob_le {n : Type*} [Fintype n] [DecidableEq n]
    (deg : n → ℕ) (K : ℕ) (A : Matrix n n ℂ) :
    ∑ i : n, ∑ j : n, ‖(fockProj deg K * A * fockProj deg K) i j‖ ^ 2 ≤
      ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  unfold fockProj
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : deg i < K <;> by_cases hj : deg j < K <;> simp [hi, hj]

/-! ### 5. Weyl / Gibbs partition ratio bound -/

/-- Exact polynomial factorization `(1 - x⁴) / (1 - x) = 1 + x + x² + x³` for `x ∈ [0, 1)`. -/
theorem quarter_ratio_poly_eq {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (1 - x ^ 4) / (1 - x) = 1 + x + x ^ 2 + x ^ 3 := by
  have hne : 1 - x ≠ 0 := by linarith [hx.2]
  field_simp [hne]
  ring

/-- Scalar quarter-ratio bound: for all `x ∈ [0, 1)`, `(1 - x⁴) / (1 - x) ≤ 4`. -/
theorem quarter_ratio_le_four {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (1 - x ^ 4) / (1 - x) ≤ 4 := by
  rw [quarter_ratio_poly_eq hx]
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := le_of_lt hx.2
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx3 : x ^ 3 ≤ 1 := by nlinarith
  linarith

/-- Weyl / Gibbs partition ratio bound across `M` bosonic modes of positive
frequencies `ω : Fin M → ℝ` at inverse temperature `β > 0`:
`∏ m, (1 - exp(-β ω_m)) / (1 - exp(-β ω_m / 4)) ≤ 4 ^ M`. -/
theorem gibbs_quarter_ratio_le_four
    (M : ℕ) (β : ℝ) (ω : Fin M → ℝ) (hβ : 0 < β) (hω : ∀ m : Fin M, 0 < ω m) :
    (∏ m : Fin M, (1 - Real.exp (-(β * ω m))) / (1 - Real.exp (-(β * ω m / 4)))) ≤
      (4 : ℝ) ^ M := by
  have hterm_nonneg : ∀ m : Fin M,
      0 ≤ (1 - Real.exp (-(β * ω m))) / (1 - Real.exp (-(β * ω m / 4))) := by
    intro m
    have hpos1 : 0 < β * ω m := mul_pos hβ (hω m)
    have hpos4 : 0 < β * ω m / 4 := by linarith
    have hlt1 : Real.exp (-(β * ω m)) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    have hlt4 : Real.exp (-(β * ω m / 4)) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    exact div_nonneg (by linarith) (by linarith)
  have hterm_le : ∀ m : Fin M,
      (1 - Real.exp (-(β * ω m))) / (1 - Real.exp (-(β * ω m / 4))) ≤ 4 := by
    intro m
    set x : ℝ := Real.exp (-(β * ω m / 4))
    have hx : x ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨le_of_lt (Real.exp_pos _), ?_⟩
      rw [Real.exp_lt_one_iff]
      have hpos : 0 < β * ω m := mul_pos hβ (hω m)
      linarith
    have hx4 : x ^ 4 = Real.exp (-(β * ω m)) := by
      change Real.exp (-(β * ω m / 4)) ^ 4 = Real.exp (-(β * ω m))
      rw [← Real.exp_natCast_mul]
      congr 1; ring
    rw [← hx4]
    exact quarter_ratio_le_four hx
  have hprod : ∀ s : Finset (Fin M),
      (∏ m ∈ s, (1 - Real.exp (-(β * ω m))) / (1 - Real.exp (-(β * ω m / 4)))) ≤
        (4 : ℝ) ^ s.card := by
    intro s
    refine Finset.induction_on s (by simp) ?_
    intro a s ha ih
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hprod_nn : 0 ≤ ∏ m ∈ s,
        (1 - Real.exp (-(β * ω m))) / (1 - Real.exp (-(β * ω m / 4))) :=
      Finset.prod_nonneg (fun m _ => hterm_nonneg m)
    exact mul_le_mul (hterm_le a) ih hprod_nn (by norm_num)
  simpa using hprod Finset.univ

/-! ### 6. Bosonic quasipolynomial Liouville & correlated-thermal complexity bound -/

/-- Quasipolynomial complexity bound `2^{O(log³ X)}` for the Ohmic/super-Ohmic
correlated-thermal bosonic bath expansion:
with `M, M_mix ≤ C_M (log X)²`, `n_* ≤ C_n log X`, and `K + 1 ≤ X^{C_K}`
(for `X ≥ e`), the total expansion dimension
`(M_mix + 1)^{n_*} 2^{n_*} d_imp² (K + 1)^{2 M}` is bounded by
`exp((C_n (C_M + 3) + 2 log d_imp + 2 C_M C_K) (log X)³)`. -/
theorem bosonic_correlated_dim_quasipoly
    (X C_M C_n C_K : ℝ) (M M_mix n_star d_imp K : ℕ)
    (hX : Real.exp 1 ≤ X)
    (hCM : 0 ≤ C_M) (hCn : 0 ≤ C_n) (hCK : 0 ≤ C_K)
    (hM : (M : ℝ) ≤ C_M * (Real.log X) ^ 2)
    (hM_mix : (M_mix : ℝ) ≤ C_M * (Real.log X) ^ 2)
    (hn : (n_star : ℝ) ≤ C_n * Real.log X)
    (hK : ((K + 1 : ℕ) : ℝ) ≤ X ^ C_K) :
    ((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star * (d_imp : ℝ) ^ 2 *
        ((K + 1 : ℕ) : ℝ) ^ (2 * M) ≤
      Real.exp ((C_n * (C_M + 3) + 2 * Real.log (d_imp : ℝ) + 2 * C_M * C_K) *
        (Real.log X) ^ 3) := by
  set L : ℝ := Real.log X
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hL_ge1 : 1 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 1) hX
    rwa [Real.log_exp] at h
  have hL_pos : 0 < L := by linarith
  have hL_sq : L ≤ L ^ 2 := by nlinarith
  have hL_cube : L ^ 2 ≤ L ^ 3 := by nlinarith
  have hL_ge1_cube : 1 ≤ L ^ 3 := by nlinarith
  -- Factor 1: (M_mix + 1)^n_star ≤ exp(C_n * (C_M + 2) * L^3)
  have hF1 : ((M_mix + 1 : ℕ) : ℝ) ^ n_star ≤
      Real.exp (C_n * (C_M + 2) * L ^ 3) := by
    have hm_pos : (0 : ℝ) < ((M_mix + 1 : ℕ) : ℝ) := by positivity
    have hlog_m : Real.log ((M_mix + 1 : ℕ) : ℝ) ≤ (C_M + 2) * L := by
      have hm_le : ((M_mix + 1 : ℕ) : ℝ) ≤ (C_M + 1) * L ^ 2 := by
        push_cast
        nlinarith
      have h1 : Real.log ((M_mix + 1 : ℕ) : ℝ) ≤ Real.log ((C_M + 1) * L ^ 2) :=
        Real.log_le_log hm_pos hm_le
      have h2 : Real.log ((C_M + 1) * L ^ 2) = Real.log (C_M + 1) + 2 * Real.log L := by
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
        ring
      have h3 : Real.log (C_M + 1) ≤ C_M := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < C_M + 1)]
      have h4 : Real.log L ≤ L := by
        linarith [Real.log_le_sub_one_of_pos hL_pos]
      nlinarith
    have hpow_eq : ((M_mix + 1 : ℕ) : ℝ) ^ n_star =
        Real.exp ((n_star : ℝ) * Real.log ((M_mix + 1 : ℕ) : ℝ)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hm_pos]
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have hstep1 : (n_star : ℝ) * Real.log ((M_mix + 1 : ℕ) : ℝ) ≤
        (C_n * L) * ((C_M + 2) * L) := by
      have hlog_nn : 0 ≤ Real.log ((M_mix + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_pos M_mix)
      exact mul_le_mul hn hlog_m hlog_nn (by positivity)
    have hstep2 : (C_n * L) * ((C_M + 2) * L) ≤ C_n * (C_M + 2) * L ^ 3 := by
      have heq : (C_n * L) * ((C_M + 2) * L) = C_n * (C_M + 2) * L ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hL_cube (by positivity)
    exact le_trans hstep1 hstep2
  -- Factor 2: 2^n_star ≤ exp(C_n * L^3)
  have hF2 : (2 : ℝ) ^ n_star ≤ Real.exp (C_n * L ^ 3) := by
    have hpow_eq : (2 : ℝ) ^ n_star = Real.exp ((n_star : ℝ) * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : (n_star : ℝ) * Real.log 2 ≤ (C_n * L) * 1 :=
      mul_le_mul hn hlog2 hlog2_nn (by positivity)
    nlinarith
  -- Factor 3: d_imp^2 ≤ exp(2 * log(d_imp) * L^3)
  have hF3 : (d_imp : ℝ) ^ 2 ≤ Real.exp (2 * Real.log (d_imp : ℝ) * L ^ 3) := by
    by_cases hd : d_imp = 0
    · subst hd
      simp
    · have hd_pos : (0 : ℝ) < (d_imp : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hd_ge1 : (1 : ℝ) ≤ (d_imp : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      have hlogd_nn : 0 ≤ Real.log (d_imp : ℝ) := Real.log_nonneg hd_ge1
      have hsq_eq : (d_imp : ℝ) ^ 2 = Real.exp (2 * Real.log (d_imp : ℝ)) := by
        rw [show (2 : ℝ) * Real.log (d_imp : ℝ) = ((2 : ℕ) : ℝ) * Real.log (d_imp : ℝ) by norm_num,
          Real.exp_natCast_mul, Real.exp_log hd_pos]
      rw [hsq_eq]
      apply Real.exp_le_exp.mpr
      nlinarith
  -- Factor 4: (K + 1)^(2 * M) ≤ exp(2 * C_M * C_K * L^3) via bosonic_hilbert_dim_quasipoly
  have hF4 : ((K + 1 : ℕ) : ℝ) ^ (2 * M) ≤ Real.exp (2 * C_M * C_K * L ^ 3) := by
    have hK_exp : ((K + 1 : ℕ) : ℝ) ≤ Real.exp (C_K * L) := by
      have hrpow : X ^ C_K = Real.exp (C_K * L) := by
        rw [Real.rpow_def_of_pos hX_pos]
        exact congrArg Real.exp (mul_comm _ _)
      rwa [hrpow] at hK
    have hX_ge1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ Real.exp 1 := by
        rw [Real.one_le_exp_iff]; norm_num
      exact le_trans this hX
    have hhalf := bosonic_hilbert_dim_quasipoly X C_M C_K M K hX_ge1 hCK hM hK_exp
    have hpow2 : ((K + 1 : ℕ) : ℝ) ^ (2 * M) = (((K + 1 : ℕ) : ℝ) ^ M) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hpow2]
    have hle : (((K + 1 : ℕ) : ℝ) ^ M) ^ 2 ≤ (Real.exp (C_M * C_K * L ^ 3)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    refine le_trans hle ?_
    rw [sq, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  -- Combine all four factors
  have h12 : ((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star ≤
      Real.exp (C_n * (C_M + 2) * L ^ 3) * Real.exp (C_n * L ^ 3) :=
    mul_le_mul hF1 hF2 (by positivity) (le_of_lt (Real.exp_pos _))
  have h123 : ((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star * (d_imp : ℝ) ^ 2 ≤
      (Real.exp (C_n * (C_M + 2) * L ^ 3) * Real.exp (C_n * L ^ 3)) *
        Real.exp (2 * Real.log (d_imp : ℝ) * L ^ 3) :=
    mul_le_mul h12 hF3 (by positivity) (by positivity)
  have h1234 :
      ((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star * (d_imp : ℝ) ^ 2 *
          ((K + 1 : ℕ) : ℝ) ^ (2 * M) ≤
        ((Real.exp (C_n * (C_M + 2) * L ^ 3) * Real.exp (C_n * L ^ 3)) *
          Real.exp (2 * Real.log (d_imp : ℝ) * L ^ 3)) *
          Real.exp (2 * C_M * C_K * L ^ 3) :=
    mul_le_mul h123 hF4 (by positivity) (by positivity)
  refine le_trans h1234 ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end ImpurityComplexity
