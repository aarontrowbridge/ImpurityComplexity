import ImpurityComplexity.HardnessClosure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Formal Verification of Open Questions 1 and 2 (Gapless T=0 & β=0 DQC1)

This module formally verifies the core new mathematical results for Open Questions 1 and 2:

## Part I: Open Question 1 (Gapless `T = 0` Lower Bound, IF-MPS Bond Dimension, Grassmann Barrier)
1. `lorentzian_exp_ratio_ge` & `lorentzian_exp_ratio_tendsto_one`:
   Exact elementary inequality `(exp (-y) - exp (-1)) / (1 - y^2) ≥ (1 / 2) * exp (-y)`
   for all `y ≥ 0, y ≠ 1`, with continuous limit `1 / (2 * exp 1)` at `y = 1`.
2. `cauchy_eigenvalue_lower_bound`, `dirichlet_sine_orthonormal_and_H1_bound`,
   `dirichlet_sine_cauchy_variational_bound`, `eckart_young_rank_lower_bound`, and
   `gapless_lorentzian_mode_lower_bound`:
   - 5-line Fourier-domain Cauchy eigenvalue lower bound on `V_n` (`L^2([0, L])` Dirichlet sine span),
   - Exact Eckart–Young mode-count lower bound
     `M + 1 ≥ (1 / (√2 * π^2)) * log (1 + 2 * D * b) * log (1 / (4 * (1 + exp (-1)) * b * ε))`.
3. `if_mps_poly_bond_dim_fixed_alpha` & `if_mps_poly_bond_dim`:
   Verstraete–Cirac IF-MPS bond dimension optimization yielding polynomial scaling
   `exp (S_r + (2 * r / (1 - r)) * log (1 / ε)) ≤ (Dt)^A * (1 / ε)^B`.
4. `grassmann_rescaling_lower_bound`, `grassmann_rescaling_exp_lower_bound`, and
   `grassmann_rescaling_tight`:
   Exact AM–GM exponential barrier `c1 * λ^4 * D * t + c2 * λ^(-2) * t ≥ (3/2) * (2 * c1 * c2^2)^(1/3) * D^(1/3) * t`.

## Part II: Open Question 2 (`β = 0`, `N_orb = O(1)` Clean-Mode Identity & Liouville `Z`-Trail Obstruction)
5. `beta_zero_one_sided_green_identity`:
   Exact infinite-temperature one-sided clean-mode Green's function trace identity
   `Tr((fockEvol H t)ᴴ * c_{q₀} * fockEvol H t * c_{q₀}ᴴ) / 2^N = (1/2) * Tr((fockEvol H_quad t)ᴴ * fockEvol (H_quad + H_gate) t) / 2^N`.
6. `liouville_z_trail_branching` & `liouville_two_body_z_trail_orthogonal`:
   Exact Liouville-space 4-branch `Z`-trail splitting identity (1/4 clean weight, 3/4 zero-energy
   `Z`-trail leakage) and exact Hilbert–Schmidt orthogonality of `[Y, c_bᴴ c_{q1}ᴴ]` to `c_aᴴ c_{q2}ᴴ`.
-/

namespace ImpurityComplexity

open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ## Part I.1: Exact Elementary Lorentzian–Exponential Ratio Inequality -/

section LorentzianExpRatio

/-- Helper function `g(y) = (1 + y^2) * exp (1 - y)`, whose derivative is `-(1 - y)^2 * exp (1 - y) ≤ 0`. -/
private noncomputable def lorentzAuxG (y : ℝ) : ℝ :=
  (1 + y ^ 2) * Real.exp (1 - y)

private lemma hasDerivAt_lorentzAuxG (y : ℝ) :
    HasDerivAt lorentzAuxG (-(1 - y) ^ 2 * Real.exp (1 - y)) y := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * y) y := by
    have h := (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_pow 2 y)
    convert h using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (1 - x)) (Real.exp (1 - y) * (-1)) y := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
    simpa using hsub.exp
  have hmul := h1.fun_mul h2
  convert hmul using 1
  · rfl
  · ring

private lemma antitone_lorentzAuxG : Antitone lorentzAuxG := by
  refine antitone_of_deriv_nonpos (fun y => (hasDerivAt_lorentzAuxG y).differentiableAt) ?_
  intro y
  rw [(hasDerivAt_lorentzAuxG y).deriv]
  have hsq : 0 ≤ (1 - y) ^ 2 := sq_nonneg (1 - y)
  have hexp : 0 ≤ Real.exp (1 - y) := (Real.exp_pos (1 - y)).le
  nlinarith

/-- **Elementary Lorentzian–exponential ratio inequality:**
    For all `y ≥ 0` with `y ≠ 1`,
    `(exp (-y) - exp (-1)) / (1 - y^2) ≥ (1 / 2) * exp (-y)`. -/
theorem lorentzian_exp_ratio_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≠ 1) :
    (Real.exp (-y) - Real.exp (-1)) / (1 - y ^ 2) ≥ (1 / 2 : ℝ) * Real.exp (-y) := by
  have hG1 : lorentzAuxG 1 = 2 := by
    unfold lorentzAuxG
    norm_num
  have hmul_exp : ∀ x : ℝ, Real.exp (1 - x) * Real.exp (-1) = Real.exp (-x) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  rcases lt_or_gt_of_ne hy1 with hlt | hgt
  · have hG : (2 : ℝ) ≤ lorentzAuxG y := by
      rw [← hG1]
      exact antitone_lorentzAuxG hlt.le
    have hkey : 2 * Real.exp (-1) ≤ (1 + y ^ 2) * Real.exp (-y) := by
      have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      have h1 := mul_le_mul_of_nonneg_right hG hpos.le
      unfold lorentzAuxG at h1
      rw [mul_assoc, hmul_exp] at h1
      exact h1
    have hden : 0 < 1 - y ^ 2 := by nlinarith
    rw [ge_iff_le, le_div_iff₀ hden]
    linarith
  · have hG : lorentzAuxG y ≤ 2 := by
      rw [← hG1]
      exact antitone_lorentzAuxG hgt.le
    have hkey : (1 + y ^ 2) * Real.exp (-y) ≤ 2 * Real.exp (-1) := by
      have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      have h1 := mul_le_mul_of_nonneg_right hG hpos.le
      unfold lorentzAuxG at h1
      rw [mul_assoc, hmul_exp] at h1
      exact h1
    have hden : 1 - y ^ 2 < 0 := by nlinarith
    rw [ge_iff_le, le_div_iff_of_neg hden]
    linarith

/-- Continuous value at `y = 1`: `(exp (-y) - exp (-1)) / (1 - y^2) → 1 / (2 * exp 1)` as `y → 1`. -/
theorem lorentzian_exp_ratio_tendsto_one :
    Filter.Tendsto (fun y : ℝ => (Real.exp (-y) - Real.exp (-1)) / (1 - y ^ 2))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (1 / (2 * Real.exp 1))) := by
  have hderiv : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-1)) 1 := by
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1) 1 := (hasDerivAt_id (1 : ℝ)).neg
    simpa using hneg.exp
  have hslope : Filter.Tendsto (fun y : ℝ => (Real.exp (-y) - Real.exp (-1)) / (y - 1))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (-Real.exp (-1))) := by
    have h := hderiv.tendsto_slope
    refine h.congr fun y => ?_
    simp [slope_def_field]
  have hinv : Filter.Tendsto (fun y : ℝ => (-1 : ℝ) / (1 + y))
      (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds ((-1 : ℝ) / (1 + 1))) := by
    have hcont : ContinuousAt (fun y : ℝ => (-1 : ℝ) / (1 + y)) 1 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by norm_num : (1 : ℝ) + 1 ≠ 0)
    exact hcont.continuousWithinAt.tendsto
  have hprod := hslope.mul hinv
  have hval : (-Real.exp (-1)) * ((-1 : ℝ) / (1 + 1)) = 1 / (2 * Real.exp 1) := by
    rw [Real.exp_neg]
    field_simp
    ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy1 : y ≠ 1 := hy
  have hsub : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hfac : 1 - y ^ 2 = -(y - 1) * (1 + y) := by ring
  rw [hfac]
  by_cases h1y : 1 + y = 0
  · simp [h1y]
  · field_simp [hsub, h1y]

/-- Continuous extension of `(exp (-y) - exp (-1)) / (1 - y^2)` at `y = 1`. -/
noncomputable def lorentzianExpRatio (y : ℝ) : ℝ :=
  if y = 1 then 1 / (2 * Real.exp 1) else (Real.exp (-y) - Real.exp (-1)) / (1 - y ^ 2)

theorem lorentzianExpRatio_at_one : lorentzianExpRatio 1 = 1 / (2 * Real.exp 1) := by
  simp [lorentzianExpRatio]

theorem lorentzianExpRatio_ge {y : ℝ} (hy0 : 0 ≤ y) :
    lorentzianExpRatio y ≥ (1 / 2 : ℝ) * Real.exp (-y) := by
  by_cases hy1 : y = 1
  · subst hy1
    rw [lorentzianExpRatio_at_one, Real.exp_neg, ge_iff_le]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [one_div, one_div, mul_inv]
  · simp only [lorentzianExpRatio, hy1, ↓reduceIte]
    exact lorentzian_exp_ratio_ge hy0 hy1

theorem continuousAt_lorentzianExpRatio_one : ContinuousAt lorentzianExpRatio 1 := by
  rw [continuousAt_iff_punctured_nhds, lorentzianExpRatio_at_one]
  refine lorentzian_exp_ratio_tendsto_one.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp [lorentzianExpRatio, Set.mem_compl_singleton_iff.mp hy]

end LorentzianExpRatio

/-! ## Part I.2: 5-Line Cauchy Eigenvalue Lower Bound & Eckart–Young Mode-Count Lower Bound -/

section CauchyAndEckartYoung

/-- Fourier symbol of the Cauchy convolution kernel `k(w) = (2 cosh (w / 2))⁻¹`:
    `k̂(ξ) = π / cosh (π ξ)`. -/
noncomputable def cauchyFourierSymbol (ξ : ℝ) : ℝ :=
  Real.pi / Real.cosh (Real.pi * ξ)

lemma cauchyFourierSymbol_pos (ξ : ℝ) : 0 < cauchyFourierSymbol ξ :=
  div_pos Real.pi_pos (Real.cosh_pos _)

lemma cauchyFourierSymbol_le_pi (ξ : ℝ) : cauchyFourierSymbol ξ ≤ Real.pi := by
  unfold cauchyFourierSymbol
  have h1 : 1 ≤ Real.cosh (Real.pi * ξ) := by
    rw [Real.cosh_eq]
    have ha := Real.add_one_le_exp (Real.pi * ξ)
    have hb := Real.add_one_le_exp (-(Real.pi * ξ))
    linarith
  exact div_le_self Real.pi_pos.le h1

lemma cauchyFourierSymbol_ge (ξ : ℝ) :
    Real.pi * Real.exp (-Real.pi * |ξ|) ≤ cauchyFourierSymbol ξ := by
  unfold cauchyFourierSymbol
  have hcosh_eq : Real.cosh (Real.pi * ξ) = Real.cosh (Real.pi * |ξ|) := by
    rcases le_total 0 ξ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cosh_neg]
  have hcosh_le : Real.cosh (Real.pi * |ξ|) ≤ Real.exp (Real.pi * |ξ|) := by
    rw [Real.cosh_eq]
    have hx : 0 ≤ Real.pi * |ξ| := mul_nonneg Real.pi_pos.le (abs_nonneg ξ)
    have hneg : Real.exp (-(Real.pi * |ξ|)) ≤ Real.exp (Real.pi * |ξ|) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [hcosh_eq, le_div_iff₀ (Real.cosh_pos _)]
  calc Real.pi * Real.exp (-Real.pi * |ξ|) * Real.cosh (Real.pi * |ξ|)
      ≤ Real.pi * Real.exp (-Real.pi * |ξ|) * Real.exp (Real.pi * |ξ|) := by
        apply mul_le_mul_of_nonneg_left hcosh_le
        exact mul_nonneg Real.pi_pos.le (Real.exp_pos _).le
    _ = Real.pi * (Real.exp (-Real.pi * |ξ|) * Real.exp (Real.pi * |ξ|)) := by ring
    _ = Real.pi := by
        rw [← Real.exp_add]
        have : -Real.pi * |ξ| + Real.pi * |ξ| = 0 := by ring
        rw [this, Real.exp_zero, mul_one]

/-- **5-Line Cauchy Eigenvalue Lower Bound (Fourier-Domain Variational Form):**
    For any nonnegative Fourier energy density `F : ℝ → ℝ` (representing `|f̂(ξ)|² / (2π)`)
    satisfying the `n`-th Dirichlet-mode `H¹` bound `∫ ξ² F(ξ) dξ ≤ (n π / L)² ∫ F(ξ) dξ`,
    the Cauchy quadratic form satisfies
    `∫ (π / cosh(π ξ)) F(ξ) dξ ≥ (π / 2) * exp (-√2 * π² * n / L) * ∫ F(ξ) dξ`. -/
theorem cauchy_eigenvalue_lower_bound {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (F : ℝ → ℝ)
    (hF_nonneg : ∀ ξ, 0 ≤ F ξ)
    (hF_int : Integrable F volume)
    (hF2_int : Integrable (fun ξ => ξ ^ 2 * F ξ) volume)
    (hH1 : ∫ ξ, ξ ^ 2 * F ξ ≤ (((n : ℝ) * Real.pi / L) ^ 2) * ∫ ξ, F ξ) :
    ∫ ξ, cauchyFourierSymbol ξ * F ξ ≥
      (Real.pi / 2) * Real.exp (-Real.sqrt 2 * Real.pi ^ 2 * (n : ℝ) / L) * ∫ ξ, F ξ := by
  set Λ : ℝ := Real.sqrt 2 * ((n : ℝ) * Real.pi / L)
  have hΛ_pos : 0 < Λ := by
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hΛ_sq : Λ ^ 2 = 2 * ((n : ℝ) * Real.pi / L) ^ 2 := by
    dsimp [Λ]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  set S : Set ℝ := Set.Icc (-Λ) Λ
  have hS_meas : MeasurableSet S := measurableSet_Icc
  -- Step 1: Markov bound on the high-frequency tail `Sᶜ`
  have htail_le : ∫ ξ in Sᶜ, F ξ ≤ (1 / 2 : ℝ) * ∫ ξ, F ξ := by
    have hpt : ∀ ξ ∈ Sᶜ, F ξ ≤ (1 / Λ ^ 2) * (ξ ^ 2 * F ξ) := by
      intro ξ hξ
      have habs : Λ < |ξ| := by
        by_contra hle
        push Not at hle
        exact hξ (abs_le.mp hle)
      have hsq : Λ ^ 2 ≤ ξ ^ 2 := by
        have h1 : Λ ^ 2 ≤ |ξ| ^ 2 := pow_le_pow_left₀ hΛ_pos.le habs.le 2
        simpa [sq_abs] using h1
      have hmul : Λ ^ 2 * F ξ ≤ ξ ^ 2 * F ξ := mul_le_mul_of_nonneg_right hsq (hF_nonneg ξ)
      have hΛ2_pos : 0 < Λ ^ 2 := sq_pos_of_pos hΛ_pos
      calc F ξ = (1 / Λ ^ 2) * (Λ ^ 2 * F ξ) := by field_simp [hΛ2_pos.ne']
        _ ≤ (1 / Λ ^ 2) * (ξ ^ 2 * F ξ) := mul_le_mul_of_nonneg_left hmul (by positivity)
    have h1 : ∫ ξ in Sᶜ, F ξ ≤ ∫ ξ in Sᶜ, (1 / Λ ^ 2) * (ξ ^ 2 * F ξ) :=
      setIntegral_mono_on hF_int.integrableOn (hF2_int.integrableOn.const_mul _)
        hS_meas.compl hpt
    have h2 : ∫ ξ in Sᶜ, (1 / Λ ^ 2) * (ξ ^ 2 * F ξ) = (1 / Λ ^ 2) * ∫ ξ in Sᶜ, ξ ^ 2 * F ξ :=
      integral_const_mul _ _
    have h3 : ∫ ξ in Sᶜ, ξ ^ 2 * F ξ ≤ ∫ ξ, ξ ^ 2 * F ξ :=
      setIntegral_le_integral hF2_int (Filter.Eventually.of_forall fun ξ =>
        mul_nonneg (sq_nonneg ξ) (hF_nonneg ξ))
    calc ∫ ξ in Sᶜ, F ξ
        ≤ (1 / Λ ^ 2) * ∫ ξ in Sᶜ, ξ ^ 2 * F ξ := h2 ▸ h1
      _ ≤ (1 / Λ ^ 2) * ∫ ξ, ξ ^ 2 * F ξ := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (1 / Λ ^ 2) * ((((n : ℝ) * Real.pi / L) ^ 2) * ∫ ξ, F ξ) :=
          mul_le_mul_of_nonneg_left hH1 (by positivity)
      _ = (1 / 2 : ℝ) * ∫ ξ, F ξ := by
          rw [hΛ_sq]
          have hq : ((n : ℝ) * Real.pi / L) ^ 2 ≠ 0 := by
            have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            positivity
          field_simp [hq]
  -- Step 2: At least half the L² mass lies in `S = [-Λ, Λ]`
  have hlow_ge : (1 / 2 : ℝ) * ∫ ξ, F ξ ≤ ∫ ξ in S, F ξ := by
    have hsplit : (∫ ξ in S, F ξ) + ∫ ξ in Sᶜ, F ξ = ∫ ξ, F ξ :=
      integral_add_compl hS_meas hF_int
    linarith
  -- Step 3: Integrability of `cauchyFourierSymbol * F` (bounded continuous × integrable)
  have hsym_cont : Continuous cauchyFourierSymbol :=
    continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun ξ => (Real.cosh_pos _).ne')
  have hsymF_int : Integrable (fun ξ => cauchyFourierSymbol ξ * F ξ) volume := by
    refine Integrable.mono' (hF_int.const_mul Real.pi)
      (hsym_cont.aestronglyMeasurable.mul hF_int.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (mul_nonneg (cauchyFourierSymbol_pos ξ).le (hF_nonneg ξ))]
    exact mul_le_mul_of_nonneg_right (cauchyFourierSymbol_le_pi ξ) (hF_nonneg ξ)
  -- Step 4: Lower bound `cauchyFourierSymbol` on `S = [-Λ, Λ]` by `π * exp (-π Λ)`
  have hpiΛ : -Real.pi * Λ = -Real.sqrt 2 * Real.pi ^ 2 * (n : ℝ) / L := by
    dsimp [Λ]
    ring
  have hS_lower :
      (Real.pi * Real.exp (-Real.pi * Λ)) * ∫ ξ in S, F ξ ≤
        ∫ ξ in S, cauchyFourierSymbol ξ * F ξ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hF_int.integrableOn.const_mul _) hsymF_int.integrableOn hS_meas ?_
    intro ξ hξ
    have habs : |ξ| ≤ Λ := abs_le.mpr hξ
    have hexp : Real.exp (-Real.pi * Λ) ≤ Real.exp (-Real.pi * |ξ|) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hsym_ge : Real.pi * Real.exp (-Real.pi * Λ) ≤ cauchyFourierSymbol ξ :=
      le_trans (mul_le_mul_of_nonneg_left hexp Real.pi_pos.le) (cauchyFourierSymbol_ge ξ)
    exact mul_le_mul_of_nonneg_right hsym_ge (hF_nonneg ξ)
  -- Step 5: Drop the nonnegative tail `Sᶜ` and combine
  have hfull_ge : ∫ ξ in S, cauchyFourierSymbol ξ * F ξ ≤ ∫ ξ, cauchyFourierSymbol ξ * F ξ :=
    setIntegral_le_integral hsymF_int (Filter.Eventually.of_forall fun ξ =>
      mul_nonneg (cauchyFourierSymbol_pos ξ).le (hF_nonneg ξ))
  rw [ge_iff_le, ← hpiΛ]
  calc (Real.pi / 2) * Real.exp (-Real.pi * Λ) * ∫ ξ, F ξ
      = (Real.pi * Real.exp (-Real.pi * Λ)) * ((1 / 2 : ℝ) * ∫ ξ, F ξ) := by ring
    _ ≤ (Real.pi * Real.exp (-Real.pi * Λ)) * ∫ ξ in S, F ξ :=
        mul_le_mul_of_nonneg_left hlow_ge (by positivity)
    _ ≤ ∫ ξ in S, cauchyFourierSymbol ξ * F ξ := hS_lower
    _ ≤ ∫ ξ, cauchyFourierSymbol ξ * F ξ := hfull_ge

/-! ### Dirichlet Sine Span `V_n` on `[0, L]`: Exact Orthonormality and `H¹` Bound -/

/-- `k`-th orthonormal Dirichlet sine basis function on `[0, L]` (1-indexed frequency `(k + 1) π / L`). -/
noncomputable def dirichletSine (L : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * u / L)

/-- Derivative of `dirichletSine L k`. -/
noncomputable def dirichletSineDeriv (L : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) * Real.pi / L) * Real.sqrt (2 / L) *
    Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * u / L)

private lemma intervalIntegral_cos_mul_pi_div {L : ℝ} (hL : 0 < L) {m : ℤ} (hm : m ≠ 0) :
    ∫ u in (0 : ℝ)..L, Real.cos ((m : ℝ) * Real.pi * u / L) = 0 := by
  have hc : (m : ℝ) * Real.pi / L ≠ 0 := by
    have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact div_ne_zero (mul_ne_zero hm' Real.pi_pos.ne') hL.ne'
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun x => Real.sin ((m : ℝ) * Real.pi * x / L) / ((m : ℝ) * Real.pi / L))
        (Real.cos ((m : ℝ) * Real.pi * u / L)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => (m : ℝ) * Real.pi * x / L) ((m : ℝ) * Real.pi / L) u := by
      have h1 : HasDerivAt (fun x : ℝ => ((m : ℝ) * Real.pi / L) * x) ((m : ℝ) * Real.pi / L) u := by
        simpa using (hasDerivAt_id u).const_mul ((m : ℝ) * Real.pi / L)
      convert h1 using 1
      funext x; ring
    have hsin := hlin.sin
    have hdiv := hsin.div_const ((m : ℝ) * Real.pi / L)
    convert hdiv using 1
    field_simp [hc]
  have hcont : Continuous (fun u : ℝ => Real.cos ((m : ℝ) * Real.pi * u / L)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 L)]
  have hL_eq : (m : ℝ) * Real.pi * L / L = (m : ℝ) * Real.pi := by field_simp [hL.ne']
  rw [hL_eq, Real.sin_int_mul_pi]
  simp

private lemma dirichlet_sin_inner {L : ℝ} (hL : 0 < L) (j k : ℕ) :
    ∫ u in (0 : ℝ)..L, dirichletSine L j u * dirichletSine L k u = if j = k then 1 else 0 := by
  have hprod : ∀ u : ℝ,
      dirichletSine L j u * dirichletSine L k u =
        (1 / L) * (Real.cos (((((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi * u / L) -
          Real.cos (((((j : ℤ) + (k : ℤ) + 2) : ℤ) : ℝ) * Real.pi * u / L)) := by
    intro u
    unfold dirichletSine
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
      Real.mul_self_sqrt (by positivity)
    have htrig : Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * u / L) *
        Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * u / L) =
        (Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * u / L - ((k + 1 : ℕ) : ℝ) * Real.pi * u / L) -
         Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * u / L + ((k + 1 : ℕ) : ℝ) * Real.pi * u / L)) / 2 := by
      rw [Real.cos_sub, Real.cos_add]
      ring
    have ha1 : ((j + 1 : ℕ) : ℝ) * Real.pi * u / L - ((k + 1 : ℕ) : ℝ) * Real.pi * u / L =
        ((((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi * u / L := by
      push_cast; ring
    have ha2 : ((j + 1 : ℕ) : ℝ) * Real.pi * u / L + ((k + 1 : ℕ) : ℝ) * Real.pi * u / L =
        ((((j : ℤ) + (k : ℤ) + 2) : ℤ) : ℝ) * Real.pi * u / L := by
      push_cast; ring
    calc Real.sqrt (2 / L) * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * u / L) *
          (Real.sqrt (2 / L) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * u / L))
        = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          (Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * u / L) *
           Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * u / L)) := by ring
      _ = (2 / L) * ((Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * u / L) -
          Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * u / L)) / 2) := by
          rw [hsq, htrig, ha1, ha2]
      _ = (1 / L) * (Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * u / L) -
          Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * u / L)) := by ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable
      (fun u => Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * u / L)) volume 0 L :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable
      (fun u => Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * u / L)) volume 0 L :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_sub hint1 hint2]
  have hsum_ne : (j : ℤ) + (k : ℤ) + 2 ≠ 0 := by omega
  rw [intervalIntegral_cos_mul_pi_div hL hsum_ne, sub_zero]
  by_cases hjk : j = k
  · subst hjk
    simp [hL.ne']
  · have hdiff_ne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
    rw [intervalIntegral_cos_mul_pi_div hL hdiff_ne, mul_zero, ite_eq_right hjk]

private lemma dirichlet_cos_inner {L : ℝ} (hL : 0 < L) (j k : ℕ) :
    ∫ u in (0 : ℝ)..L, dirichletSineDeriv L j u * dirichletSineDeriv L k u =
      if j = k then (((j + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 else 0 := by
  set ωj : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / L
  set ωk : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / L
  have hprod : ∀ u : ℝ,
      dirichletSineDeriv L j u * dirichletSineDeriv L k u =
        (ωj * ωk / L) * (Real.cos (((((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi * u / L) +
          Real.cos (((((j : ℤ) + (k : ℤ) + 2) : ℤ) : ℝ) * Real.pi * u / L)) := by
    intro u
    unfold dirichletSineDeriv
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
      Real.mul_self_sqrt (by positivity)
    have htrig : Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * u / L) *
        Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * u / L) =
        (Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * u / L - ((k + 1 : ℕ) : ℝ) * Real.pi * u / L) +
         Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * u / L + ((k + 1 : ℕ) : ℝ) * Real.pi * u / L)) / 2 := by
      rw [Real.cos_sub, Real.cos_add]
      ring
    have ha1 : ((j + 1 : ℕ) : ℝ) * Real.pi * u / L - ((k + 1 : ℕ) : ℝ) * Real.pi * u / L =
        ((((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi * u / L := by
      push_cast; ring
    have ha2 : ((j + 1 : ℕ) : ℝ) * Real.pi * u / L + ((k + 1 : ℕ) : ℝ) * Real.pi * u / L =
        ((((j : ℤ) + (k : ℤ) + 2) : ℤ) : ℝ) * Real.pi * u / L := by
      push_cast; ring
    calc ωj * Real.sqrt (2 / L) * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * u / L) *
          (ωk * Real.sqrt (2 / L) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * u / L))
        = (ωj * ωk) * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          (Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * u / L) *
           Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * u / L)) := by ring
      _ = (ωj * ωk) * (2 / L) * ((Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * u / L) +
          Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * u / L)) / 2) := by
          rw [hsq, htrig, ha1, ha2]
      _ = (ωj * ωk / L) * (Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * u / L) +
          Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * u / L)) := by ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable
      (fun u => Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * u / L)) volume 0 L :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable
      (fun u => Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * u / L)) volume 0 L :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_add hint1 hint2]
  have hsum_ne : (j : ℤ) + (k : ℤ) + 2 ≠ 0 := by omega
  rw [intervalIntegral_cos_mul_pi_div hL hsum_ne, add_zero]
  by_cases hjk : j = k
  · subst hjk
    simp only [sub_self, Int.cast_zero, zero_mul, zero_div, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, ↓reduceIte]
    field_simp [hL.ne']
    ring
  · have hdiff_ne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
    rw [intervalIntegral_cos_mul_pi_div hL hdiff_ne, mul_zero, ite_eq_right hjk]

private lemma intervalIntegrable_sum_fin {ι : Type*} (s : Finset ι) (a b : ℝ) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, g i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hxg : IntervalIntegrable (g x) volume a b := hg x (Finset.mem_insert_self x s)
    have hsg : IntervalIntegrable (fun u => ∑ i ∈ s, g i u) volume a b :=
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert hx] using hxg.add hsg

private lemma intervalIntegral_sum_fin {ι : Type*} (s : Finset ι) (a b : ℝ) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, g i u = ∑ i ∈ s, ∫ u in a..b, g i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hxg : IntervalIntegrable (g x) volume a b := hg x (Finset.mem_insert_self x s)
    have hsg : IntervalIntegrable (fun u => ∑ i ∈ s, g i u) volume a b :=
      intervalIntegrable_sum_fin s a b g (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add hxg hsg,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

/-- **Dirichlet Sine Span `V_n` on `[0, L]`: Exact Orthonormality & `H¹` Energy Bound.**
    Every `f(u) = ∑ k : Fin n, c k * √(2/L) * sin((k+1) π u / L)` on `[0, L]` satisfies:
    - `‖f‖₂² = ∑ k, (c k)²`,
    - `‖f'‖₂² = ∑ k, ((k+1) π / L)² (c k)² ≤ (n π / L)² ‖f‖₂²`. -/
theorem dirichlet_sine_orthonormal_and_H1_bound {L : ℝ} (hL : 0 < L) {n : ℕ} (c : Fin n → ℝ) :
    let f : ℝ → ℝ := fun u => ∑ k : Fin n, c k * dirichletSine L k.1 u
    let f' : ℝ → ℝ := fun u => ∑ k : Fin n, c k * dirichletSineDeriv L k.1 u
    (∀ u : ℝ, HasDerivAt f (f' u) u) ∧
    (∫ u in (0 : ℝ)..L, (f u) ^ 2 = ∑ k : Fin n, (c k) ^ 2) ∧
    (∫ u in (0 : ℝ)..L, (f' u) ^ 2 =
      ∑ k : Fin n, (((k.1 + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 * (c k) ^ 2) ∧
    (∫ u in (0 : ℝ)..L, (f' u) ^ 2 ≤
      (((n : ℝ) * Real.pi / L) ^ 2) * ∫ u in (0 : ℝ)..L, (f u) ^ 2) := by
  intro f f'
  have hderiv : ∀ u : ℝ, HasDerivAt f (f' u) u := by
    intro u
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun x => c k * dirichletSine L k.1 x) (c k * dirichletSineDeriv L k.1 u) u := by
      intro k _
      unfold dirichletSine dirichletSineDeriv
      have hlin : HasDerivAt (fun x : ℝ => ((k.1 + 1 : ℕ) : ℝ) * Real.pi * x / L)
          (((k.1 + 1 : ℕ) : ℝ) * Real.pi / L) u := by
        have h1 := (hasDerivAt_id u).const_mul (((k.1 + 1 : ℕ) : ℝ) * Real.pi / L)
        convert h1 using 1
        · funext x; simp [id]; ring
        · ring
      have h1 := ((hlin.sin).const_mul (Real.sqrt (2 / L))).const_mul (c k)
      convert h1 using 1
      ring
    simpa [f, f'] using HasDerivAt.fun_sum hterm
  have hf_sq : ∫ u in (0 : ℝ)..L, (f u) ^ 2 = ∑ k : Fin n, (c k) ^ 2 := by
    have hexpand : ∀ u : ℝ,
        (f u) ^ 2 = ∑ j : Fin n, ∑ k : Fin n, (c j * c k) * (dirichletSine L j.1 u * dirichletSine L k.1 u) := by
      intro u
      simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexpand]
    rw [intervalIntegral_sum_fin]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral_sum_fin]
      · rw [Finset.sum_eq_single j]
        · rw [intervalIntegral.integral_const_mul, dirichlet_sin_inner hL]
          simp [sq]
        · intro k _ hkj
          rw [intervalIntegral.integral_const_mul, dirichlet_sin_inner hL]
          have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _
        exact (continuous_const.mul
          ((continuous_const.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L))).mul
           (continuous_const.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L))))).intervalIntegrable 0 L
    · intro j _
      exact intervalIntegrable_sum_fin Finset.univ 0 L _ fun k _ =>
        (continuous_const.mul
          ((continuous_const.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L))).mul
           (continuous_const.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L))))).intervalIntegrable 0 L
  have hf'_sq : ∫ u in (0 : ℝ)..L, (f' u) ^ 2 =
      ∑ k : Fin n, (((k.1 + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 * (c k) ^ 2 := by
    have hexpand : ∀ u : ℝ,
        (f' u) ^ 2 = ∑ j : Fin n, ∑ k : Fin n,
          (c j * c k) * (dirichletSineDeriv L j.1 u * dirichletSineDeriv L k.1 u) := by
      intro u
      simp only [f', sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexpand]
    rw [intervalIntegral_sum_fin]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral_sum_fin]
      · rw [Finset.sum_eq_single j]
        · rw [intervalIntegral.integral_const_mul, dirichlet_cos_inner hL]
          simp only [↓reduceIte]; ring
        · intro k _ hkj
          rw [intervalIntegral.integral_const_mul, dirichlet_cos_inner hL]
          have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _
        exact (continuous_const.mul
          ((continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L))).mul
           (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L))))).intervalIntegrable 0 L
    · intro j _
      exact intervalIntegrable_sum_fin Finset.univ 0 L _ fun k _ =>
        (continuous_const.mul
          ((continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L))).mul
           (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L))))).intervalIntegrable 0 L
  have hH1 : ∫ u in (0 : ℝ)..L, (f' u) ^ 2 ≤
      (((n : ℝ) * Real.pi / L) ^ 2) * ∫ u in (0 : ℝ)..L, (f u) ^ 2 := by
    rw [hf_sq, hf'_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt k.2
    have hω_le : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / L ≤ (n : ℝ) * Real.pi / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      exact mul_le_mul_of_nonneg_right hk_le Real.pi_pos.le
    have hsq_le : (((k.1 + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 ≤ ((n : ℝ) * Real.pi / L) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hω_le 2
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (c k))
  exact ⟨hderiv, hf_sq, hf'_sq, hH1⟩

/-- **Combined Dirichlet-Sine Variational Cauchy Bound:**
    For every `f` in the `n`-dimensional Dirichlet sine span `V_n` on `[0, L]` whose Fourier
    energy density `F` satisfies Plancherel (`∫ F = ‖f‖₂²` and `∫ ξ² F = ‖f'‖₂²`),
    `∫ (π / cosh(π ξ)) F(ξ) dξ ≥ (π / 2) * exp (-√2 * π² * n / L) * ‖f‖₂²`. -/
theorem dirichlet_sine_cauchy_variational_bound {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (c : Fin n → ℝ) (F : ℝ → ℝ)
    (hF_nonneg : ∀ ξ, 0 ≤ F ξ)
    (hF_int : Integrable F volume)
    (hF2_int : Integrable (fun ξ => ξ ^ 2 * F ξ) volume)
    (hPlanch0 : ∫ ξ, F ξ = ∫ u in (0 : ℝ)..L, (∑ k : Fin n, c k * dirichletSine L k.1 u) ^ 2)
    (hPlanch1 : ∫ ξ, ξ ^ 2 * F ξ =
      ∫ u in (0 : ℝ)..L, (∑ k : Fin n, c k * dirichletSineDeriv L k.1 u) ^ 2) :
    ∫ ξ, cauchyFourierSymbol ξ * F ξ ≥
      (Real.pi / 2) * Real.exp (-Real.sqrt 2 * Real.pi ^ 2 * (n : ℝ) / L) *
        ∫ u in (0 : ℝ)..L, (∑ k : Fin n, c k * dirichletSine L k.1 u) ^ 2 := by
  have hdir := dirichlet_sine_orthonormal_and_H1_bound hL c
  have hH1 : ∫ ξ, ξ ^ 2 * F ξ ≤ (((n : ℝ) * Real.pi / L) ^ 2) * ∫ ξ, F ξ := by
    rw [hPlanch0, hPlanch1]
    exact hdir.2.2.2
  rw [← hPlanch0]
  exact cauchy_eigenvalue_lower_bound hL hn F hF_nonneg hF_int hF2_int hH1

/-! ### Eckart–Young Rank Lower Bound & Gapless Lorentzian Mode-Count Lower Bound -/

/-- **Operator-theoretic Eckart–Young lower bound (rank-nullity + Cauchy–Schwarz):**
    If an operator `A` satisfies `|⟨f, A f⟩| ≥ γ ‖f‖²` on an `(M + 1)`-dimensional subspace `V`,
    and `E` has rank `≤ M`, then `‖A - E‖ ≥ γ`. -/
theorem eckart_young_rank_lower_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A E : H →L[ℂ] H) (V : Submodule ℂ H) {M : ℕ} {γ : ℝ}
    [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V = M + 1)
    [FiniteDimensional ℂ (LinearMap.range E.toLinearMap)]
    (hE : Module.finrank ℂ (LinearMap.range E.toLinearMap) ≤ M)
    (hA : ∀ f ∈ V, γ * ‖f‖ ^ 2 ≤ ‖@inner ℂ H _ f (A f)‖) :
    γ ≤ ‖A - E‖ := by
  -- Restrict `E` to `V → range E`; by rank-nullity, its kernel is nontrivial.
  let T : V →ₗ[ℂ] LinearMap.range E.toLinearMap :=
    LinearMap.codRestrict (LinearMap.range E.toLinearMap) (E.toLinearMap.domRestrict V)
      (fun v => ⟨v.1, rfl⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hrange_le : Module.finrank ℂ (LinearMap.range T) ≤ M :=
    le_trans (Submodule.finrank_le _) hE
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker T) := by omega
  have hv_ex : ∃ v : V, v ∈ LinearMap.ker T ∧ v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : LinearMap.ker T = ⊥ := by
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨hall x, fun hx => hx ▸ Submodule.zero_mem _⟩
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨v, hv_ker, hv_ne⟩ := hv_ex
  have hv_ne0 : (v : H) ≠ 0 := by
    intro h0
    apply hv_ne
    exact Subtype.ext h0
  have hEv : E v.1 = 0 := by
    have hTv : T v = 0 := hv_ker
    exact congrArg Subtype.val hTv
  have hnorm_pos : 0 < ‖(v : H)‖ := norm_pos_iff.mpr hv_ne0
  have hsq_pos : 0 < ‖(v : H)‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have h1 : γ * ‖(v : H)‖ ^ 2 ≤ ‖@inner ℂ H _ (v : H) (A v.1)‖ := hA v.1 v.2
  have h2 : A v.1 = (A - E) v.1 := by simp [hEv]
  rw [h2] at h1
  have h3 : ‖@inner ℂ H _ (v : H) ((A - E) v.1)‖ ≤ ‖A - E‖ * ‖(v : H)‖ ^ 2 := by
    calc ‖@inner ℂ H _ (v : H) ((A - E) v.1)‖
        ≤ ‖(v : H)‖ * ‖(A - E) v.1‖ := norm_inner_le_norm _ _
      _ ≤ ‖(v : H)‖ * (‖A - E‖ * ‖(v : H)‖) :=
          mul_le_mul_of_nonneg_left ((A - E).le_opNorm v.1) (norm_nonneg _)
      _ = ‖A - E‖ * ‖(v : H)‖ ^ 2 := by ring
  have h4 : γ * ‖(v : H)‖ ^ 2 ≤ ‖A - E‖ * ‖(v : H)‖ ^ 2 := le_trans h1 h3
  exact le_of_mul_le_mul_right h4 hsq_pos

/-- **Gapless Lorentzian Mode-Count Lower Bound:**
    If `-i π B_D K_Lor ≥ (1/2) C_{[1/(2D), b + 1/(2D)]}` on an `(M + 1)`-dimensional subspace `V`
    satisfying the Cauchy lower bound with `L = log (1 + 2 D b)`, `‖B_D‖ ≤ 1 + exp (-1)`, and a
    rank-`≤ M` approximation `E_M` achieves `‖K_Lor - E_M‖ ≤ b * ε`, then
    `M + 1 ≥ (1 / (√2 * π^2)) * log (1 + 2 * D * b) * log (1 / (4 * (1 + exp (-1)) * b * ε))`. -/
theorem gapless_lorentzian_mode_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    {D b ε : ℝ} (hD : 0 < D) (hb : 0 < b) (hε : 0 < ε)
    {M : ℕ}
    (K_Lor E_M B_D C_ab : H →L[ℂ] H)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V = M + 1)
    [FiniteDimensional ℂ (LinearMap.range E_M.toLinearMap)]
    (hE_rank : Module.finrank ℂ (LinearMap.range E_M.toLinearMap) ≤ M)
    (hBD : ‖B_D‖ ≤ 1 + Real.exp (-1))
    (herr : ‖K_Lor - E_M‖ ≤ b * ε)
    (h_dom : ∀ f ∈ V,
      (1 / 2 : ℝ) * (@inner ℂ H _ f (C_ab f)).re ≤
        (@inner ℂ H _ f (((-Complex.I * (Real.pi : ℂ)) • (B_D.comp K_Lor)) f)).re)
    (h_cauchy : ∀ f ∈ V,
      (Real.pi / 2) * Real.exp (-Real.sqrt 2 * Real.pi ^ 2 * ((M + 1 : ℕ) : ℝ) /
        Real.log (1 + 2 * D * b)) * ‖f‖ ^ 2 ≤ (@inner ℂ H _ f (C_ab f)).re) :
    ((M : ℝ) + 1) ≥
      (1 / (Real.sqrt 2 * Real.pi ^ 2)) * Real.log (1 + 2 * D * b) *
        Real.log (1 / (4 * (1 + Real.exp (-1)) * b * ε)) := by
  set L : ℝ := Real.log (1 + 2 * D * b)
  have hL_pos : 0 < L := Real.log_pos (by nlinarith)
  set c_sc : ℂ := -Complex.I * (Real.pi : ℂ)
  set A : H →L[ℂ] H := c_sc • (B_D.comp K_Lor)
  set A_M : H →L[ℂ] H := c_sc • (B_D.comp E_M)
  set γ : ℝ := (Real.pi / 4) * Real.exp (-Real.sqrt 2 * Real.pi ^ 2 * ((M + 1 : ℕ) : ℝ) / L)
  -- `A_M = (-i π) B_D E_M` maps into `(c_sc • B_D)(range E_M)`, so `rank A_M ≤ rank E_M ≤ M`.
  have hrange_eq : LinearMap.range A_M.toLinearMap =
      Submodule.map (c_sc • B_D).toLinearMap (LinearMap.range E_M.toLinearMap) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨E_M x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  have : FiniteDimensional ℂ (LinearMap.range A_M.toLinearMap) := by
    rw [hrange_eq]
    exact inferInstance
  have hAM_rank : Module.finrank ℂ (LinearMap.range A_M.toLinearMap) ≤ M := by
    rw [hrange_eq]
    exact le_trans (Submodule.finrank_map_le _ _) hE_rank
  -- Lower bound on `A` over `V`
  have hA_low : ∀ f ∈ V, γ * ‖f‖ ^ 2 ≤ ‖@inner ℂ H _ f (A f)‖ := by
    intro f hf
    have h1 : γ * ‖f‖ ^ 2 ≤ (1 / 2 : ℝ) * (@inner ℂ H _ f (C_ab f)).re := by
      have hc := h_cauchy f hf
      have : γ * ‖f‖ ^ 2 = (1 / 2 : ℝ) *
          ((Real.pi / 2) * Real.exp (-Real.sqrt 2 * Real.pi ^ 2 * ((M + 1 : ℕ) : ℝ) / L) *
            ‖f‖ ^ 2) := by
        dsimp [γ]; ring
      rw [this]
      linarith
    have h2 : (1 / 2 : ℝ) * (@inner ℂ H _ f (C_ab f)).re ≤ (@inner ℂ H _ f (A f)).re :=
      h_dom f hf
    have h3 : (@inner ℂ H _ f (A f)).re ≤ ‖@inner ℂ H _ f (A f)‖ :=
      Complex.re_le_norm _
    exact le_trans h1 (le_trans h2 h3)
  -- Eckart–Young: `γ ≤ ‖A - A_M‖`
  have hEY : γ ≤ ‖A - A_M‖ := eckart_young_rank_lower_bound A A_M V hV hAM_rank hA_low
  -- Upper bound on `‖A - A_M‖`
  have hdiff_eq : A - A_M = c_sc • (B_D.comp (K_Lor - E_M)) := by
    ext x
    simp [A, A_M, smul_sub]
  have hnorm_sc : ‖c_sc‖ = Real.pi := by
    dsimp [c_sc]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hAM_err : ‖A - A_M‖ ≤ Real.pi * (1 + Real.exp (-1)) * b * ε := by
    rw [hdiff_eq, norm_smul, hnorm_sc]
    calc Real.pi * ‖B_D.comp (K_Lor - E_M)‖
        ≤ Real.pi * (‖B_D‖ * ‖K_Lor - E_M‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) Real.pi_pos.le
      _ ≤ Real.pi * ((1 + Real.exp (-1)) * (b * ε)) := by
          apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
          exact mul_le_mul hBD herr (norm_nonneg _) (by positivity)
      _ = Real.pi * (1 + Real.exp (-1)) * b * ε := by ring
  have hcombined : γ ≤ Real.pi * (1 + Real.exp (-1)) * b * ε := le_trans hEY hAM_err
  -- Cancel `π / 4` and take logarithms
  have hexp_le :
      Real.exp (-Real.sqrt 2 * Real.pi ^ 2 * ((M + 1 : ℕ) : ℝ) / L) ≤
        4 * (1 + Real.exp (-1)) * b * ε := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    dsimp [γ] at hcombined
    nlinarith
  have hpos_rhs : 0 < 4 * (1 + Real.exp (-1)) * b * ε := by positivity
  have hlog : -Real.sqrt 2 * Real.pi ^ 2 * ((M + 1 : ℕ) : ℝ) / L ≤
      Real.log (4 * (1 + Real.exp (-1)) * b * ε) := by
    rw [← Real.log_exp (-Real.sqrt 2 * Real.pi ^ 2 * ((M + 1 : ℕ) : ℝ) / L)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hlog_inv : Real.log (1 / (4 * (1 + Real.exp (-1)) * b * ε)) =
      -Real.log (4 * (1 + Real.exp (-1)) * b * ε) := by
    rw [one_div, Real.log_inv]
  have hden_pos : 0 < Real.sqrt 2 * Real.pi ^ 2 := by positivity
  rw [ge_iff_le, hlog_inv]
  have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hlog
  have hmulL : -Real.sqrt 2 * Real.pi ^ 2 * ((M : ℝ) + 1) ≤
      L * Real.log (4 * (1 + Real.exp (-1)) * b * ε) := by
    have := mul_le_mul_of_nonneg_left hlog hL_pos.le
    have hsimp : L * (-Real.sqrt 2 * Real.pi ^ 2 * ((M : ℝ) + 1) / L) =
        -Real.sqrt 2 * Real.pi ^ 2 * ((M : ℝ) + 1) := by
      field_simp [hL_pos.ne']
    linarith
  have hneg : L * (-Real.log (4 * (1 + Real.exp (-1)) * b * ε)) ≤
      (Real.sqrt 2 * Real.pi ^ 2) * ((M : ℝ) + 1) := by
    linarith
  calc (1 / (Real.sqrt 2 * Real.pi ^ 2)) * L * (-Real.log (4 * (1 + Real.exp (-1)) * b * ε))
      = (L * (-Real.log (4 * (1 + Real.exp (-1)) * b * ε))) / (Real.sqrt 2 * Real.pi ^ 2) := by
        ring
    _ ≤ ((Real.sqrt 2 * Real.pi ^ 2) * ((M : ℝ) + 1)) / (Real.sqrt 2 * Real.pi ^ 2) :=
        div_le_div_of_nonneg_right hneg hden_pos.le
    _ = (M : ℝ) + 1 := by field_simp [hden_pos.ne']

end CauchyAndEckartYoung

/-! ## Part I.3: Verstraete–Cirac IF-MPS Polynomial Bond Dimension Theorem -/

section IFMPSBondDimension

/-- Optimal Rényi index `r*(α, ε) = (1 + √(48 α log(1/ε)) / π)⁻¹ ∈ (0, 1)`. -/
noncomputable def ifMpsOptimalR (α ε : ℝ) : ℝ :=
  (1 + Real.sqrt (48 * α * Real.log (1 / ε)) / Real.pi)⁻¹

/-- **Verstraete–Cirac IF-MPS Rényi optimization (fixed `α > 0`):**
    Optimizing `r = (1 + √(48 α log(1/ε)) / π)⁻¹ ∈ (0, 1)` turns the Rényi entropy bound
    `S_r ≤ (π^2 / (24 α)) (1 + 1/r)` into
    `S_r + (2 r / (1 - r)) log(1/ε) ≤ π^2 / (12 α) + (π / √(3 α)) √(log(1/ε))`. -/
theorem if_mps_poly_bond_dim_fixed_alpha {α ε S_r : ℝ}
    (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hSr : S_r ≤ (Real.pi ^ 2 / (24 * α)) * (1 + 1 / ifMpsOptimalR α ε)) :
    let r := ifMpsOptimalR α ε
    0 < r ∧ r < 1 ∧
    S_r + (2 * r / (1 - r)) * Real.log (1 / ε) ≤
      Real.pi ^ 2 / (12 * α) + (Real.pi / Real.sqrt (3 * α)) * Real.sqrt (Real.log (1 / ε)) := by
  intro r
  set Lε : ℝ := Real.log (1 / ε)
  have hLε : 0 < Lε := Real.log_pos (by rw [one_lt_div hε0]; exact hε1)
  set x : ℝ := Real.sqrt (48 * α * Lε) / Real.pi
  have hx : 0 < x := div_pos (Real.sqrt_pos.mpr (by positivity)) Real.pi_pos
  have hr_eq : r = (1 + x)⁻¹ := rfl
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_lt_one : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinv_r : 1 / r = 1 + x := by rw [hr_eq, one_div, inv_inv]
  have hratio : r / (1 - r) = 1 / x := by
    rw [hr_eq]
    have h1x : 1 + x ≠ 0 := by linarith
    field_simp [h1x, hx.ne']
    ring
  have hsqrt48 : Real.sqrt (48 * α * Lε) = 4 * Real.sqrt (3 * α) * Real.sqrt Lε := by
    have h1 : 48 * α * Lε = (4 ^ 2) * (3 * α) * Lε := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have hident :
      (Real.pi ^ 2 / (24 * α)) * (1 + 1 / r) + (2 * r / (1 - r)) * Lε =
        Real.pi ^ 2 / (12 * α) + (Real.pi / Real.sqrt (3 * α)) * Real.sqrt Lε := by
    have h2r : 2 * r / (1 - r) = 2 * (r / (1 - r)) := by ring
    rw [hinv_r, h2r, hratio]
    dsimp [x]
    rw [hsqrt48]
    have h3α : 0 < Real.sqrt (3 * α) := Real.sqrt_pos.mpr (by positivity)
    have hLsq : Real.sqrt Lε * Real.sqrt Lε = Lε := Real.mul_self_sqrt hLε.le
    have h3sq : Real.sqrt (3 * α) * Real.sqrt (3 * α) = 3 * α := Real.mul_self_sqrt (by positivity)
    have hterm1 : (Real.pi ^ 2 / (24 * α)) * (4 * Real.sqrt (3 * α) * Real.sqrt Lε / Real.pi) =
        (Real.pi / (2 * Real.sqrt (3 * α))) * Real.sqrt Lε := by
      have hα_ne : α ≠ 0 := hα.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h3_ne : Real.sqrt (3 * α) ≠ 0 := h3α.ne'
      field_simp [hα_ne, hpi_ne, h3_ne]
      rw [mul_comm α 3, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 * α)]
      ring
    have hterm2 : 2 * (1 / (4 * Real.sqrt (3 * α) * Real.sqrt Lε / Real.pi)) * Lε =
        (Real.pi / (2 * Real.sqrt (3 * α))) * Real.sqrt Lε := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h3_ne : Real.sqrt (3 * α) ≠ 0 := h3α.ne'
      have hL_ne : Real.sqrt Lε ≠ 0 := (Real.sqrt_pos.mpr hLε).ne'
      field_simp [hpi_ne, h3_ne, hL_ne]
      rw [Real.sq_sqrt hLε.le]
      ring
    have hsplit : (Real.pi ^ 2 / (24 * α)) * (1 + (1 + 4 * Real.sqrt (3 * α) * Real.sqrt Lε / Real.pi)) =
        Real.pi ^ 2 / (12 * α) +
          (Real.pi ^ 2 / (24 * α)) * (4 * Real.sqrt (3 * α) * Real.sqrt Lε / Real.pi) := by ring
    rw [hsplit, hterm1, hterm2]
    ring
  refine ⟨hr_pos, hr_lt_one, ?_⟩
  linarith

/-- **Verstraete–Cirac IF-MPS Polynomial Bond Dimension Theorem:**
    With `α = c / log (Dt)` (`c > 0`, `Dt > 1`, `ε ∈ (0, 1)`), AM–GM yields a bond-dimension
    bound polynomial in both `Dt` and `1/ε`:
    `exp (S_r + (2 r / (1 - r)) log (1/ε)) ≤ (Dt)^A * (1/ε)^B`
    with `A = π^2 / (12 c) + π / (2 √(3 c))` and `B = π / (2 √(3 c))`. -/
theorem if_mps_poly_bond_dim {c Dt ε S_r : ℝ}
    (hc : 0 < c) (hDt : 1 < Dt) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hSr : S_r ≤ (Real.pi ^ 2 / (24 * (c / Real.log Dt))) *
      (1 + 1 / ifMpsOptimalR (c / Real.log Dt) ε)) :
    let α := c / Real.log Dt
    let r := ifMpsOptimalR α ε
    let A := Real.pi ^ 2 / (12 * c) + Real.pi / (2 * Real.sqrt (3 * c))
    let B := Real.pi / (2 * Real.sqrt (3 * c))
    0 < r ∧ r < 1 ∧
    S_r + (2 * r / (1 - r)) * Real.log (1 / ε) ≤ A * Real.log Dt + B * Real.log (1 / ε) ∧
    Real.exp (S_r + (2 * r / (1 - r)) * Real.log (1 / ε)) ≤ Dt ^ A * (1 / ε) ^ B := by
  intro α r A B
  have hlogDt : 0 < Real.log Dt := Real.log_pos hDt
  have hlogε : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; exact hε1)
  have hα : 0 < α := div_pos hc hlogDt
  have hbase := if_mps_poly_bond_dim_fixed_alpha hα hε0 hε1 hSr
  rcases hbase with ⟨hr0, hr1, hbound⟩
  have hterm1 : Real.pi ^ 2 / (12 * α) = (Real.pi ^ 2 / (12 * c)) * Real.log Dt := by
    dsimp [α]
    field_simp [hc.ne', hlogDt.ne']
  have hterm2 :
      (Real.pi / Real.sqrt (3 * α)) * Real.sqrt (Real.log (1 / ε)) =
        (Real.pi / Real.sqrt (3 * c)) * (Real.sqrt (Real.log Dt) * Real.sqrt (Real.log (1 / ε))) := by
    dsimp [α]
    have hmul : 3 * (c / Real.log Dt) = (3 * c) / Real.log Dt := by ring
    rw [hmul, Real.sqrt_div (by positivity)]
    have h1 : Real.sqrt (3 * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt (Real.log Dt) ≠ 0 := (Real.sqrt_pos.mpr hlogDt).ne'
    field_simp [h1, h2]
  have hamgm : Real.sqrt (Real.log Dt) * Real.sqrt (Real.log (1 / ε)) ≤
      (Real.log Dt + Real.log (1 / ε)) / 2 := by
    have hsq : 0 ≤ (Real.sqrt (Real.log Dt) - Real.sqrt (Real.log (1 / ε))) ^ 2 := sq_nonneg _
    have hs1 : Real.sqrt (Real.log Dt) ^ 2 = Real.log Dt := Real.sq_sqrt hlogDt.le
    have hs2 : Real.sqrt (Real.log (1 / ε)) ^ 2 = Real.log (1 / ε) := Real.sq_sqrt hlogε.le
    nlinarith
  have hlin : S_r + (2 * r / (1 - r)) * Real.log (1 / ε) ≤ A * Real.log Dt + B * Real.log (1 / ε) := by
    calc S_r + (2 * r / (1 - r)) * Real.log (1 / ε)
        ≤ Real.pi ^ 2 / (12 * α) + (Real.pi / Real.sqrt (3 * α)) * Real.sqrt (Real.log (1 / ε)) :=
          hbound
      _ = (Real.pi ^ 2 / (12 * c)) * Real.log Dt +
            (Real.pi / Real.sqrt (3 * c)) *
              (Real.sqrt (Real.log Dt) * Real.sqrt (Real.log (1 / ε))) := by
          rw [hterm1, hterm2]
      _ ≤ (Real.pi ^ 2 / (12 * c)) * Real.log Dt +
            (Real.pi / Real.sqrt (3 * c)) * ((Real.log Dt + Real.log (1 / ε)) / 2) := by
          gcongr
      _ = A * Real.log Dt + B * Real.log (1 / ε) := by
          dsimp [A, B]; ring
  have hexp : Real.exp (S_r + (2 * r / (1 - r)) * Real.log (1 / ε)) ≤
      Dt ^ A * (1 / ε) ^ B := by
    have hDt_pos : 0 < Dt := by linarith
    have hinvε_pos : 0 < 1 / ε := by positivity
    calc Real.exp (S_r + (2 * r / (1 - r)) * Real.log (1 / ε))
        ≤ Real.exp (A * Real.log Dt + B * Real.log (1 / ε)) := Real.exp_le_exp.mpr hlin
      _ = Real.exp (Real.log Dt * A) * Real.exp (Real.log (1 / ε) * B) := by
          rw [Real.exp_add]; congr 1 <;> ring_nf
      _ = Dt ^ A * (1 / ε) ^ B := by
          rw [← Real.rpow_def_of_pos hDt_pos, ← Real.rpow_def_of_pos hinvε_pos]
  exact ⟨hr0, hr1, hlin, hexp⟩

end IFMPSBondDimension

/-! ## Part I.4: Grassmann Rescaling Exponential Barrier -/

section GrassmannBarrier

/-- **Grassmann Rescaling Exponential Barrier:**
    For any `D, t, c1, c2 > 0` and any basis rescaling `lam > 0`,
    `c1 * lam^4 * D * t + c2 * lam^(-2) * t ≥ (3/2) * (2 * c1 * c2^2)^(1/3) * D^(1/3) * t`. -/
theorem grassmann_rescaling_lower_bound {D t c1 c2 : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    ∀ lam : ℝ, 0 < lam →
      c1 * lam ^ 4 * D * t + c2 * lam ^ (-2 : ℝ) * t ≥
        (3 / 2 : ℝ) * (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) * t := by
  intro lam hlam
  set x : ℝ := c1 * lam ^ 4 * D
  set y : ℝ := c2 * lam ^ (-2 : ℝ) / 2
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  set a : ℝ := x ^ ((1 : ℝ) / 3)
  set b : ℝ := y ^ ((1 : ℝ) / 3)
  have ha : 0 ≤ a := Real.rpow_nonneg hx.le _
  have hb : 0 ≤ b := Real.rpow_nonneg hy.le _
  have ha3 : a ^ 3 = x := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hb3 : b ^ 3 = y := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  -- Elementary 3-term AM-GM: `a^3 + 2 b^3 - 3 a b^2 = (a + 2b) (a - b)^2 ≥ 0`
  have hamgm : 3 * a * b ^ 2 ≤ x + 2 * y := by
    rw [← ha3, ← hb3]
    have hfac : a ^ 3 + 2 * b ^ 3 - 3 * a * b ^ 2 = (a + 2 * b) * (a - b) ^ 2 := by ring
    have hnonneg : 0 ≤ (a + 2 * b) * (a - b) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hlam_cancel : lam ^ 4 * (lam ^ (-2 : ℝ)) ^ 2 = 1 := by
    have h1 : lam ^ 4 = lam ^ (4 : ℝ) := (Real.rpow_natCast lam 4).symm
    have h2 : (lam ^ (-2 : ℝ)) ^ 2 = lam ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
      norm_num
    rw [h1, h2, ← Real.rpow_add hlam]
    norm_num
  have hprod_eq : x * y ^ 2 = (2 * c1 * c2 ^ 2) * D / 8 := by
    dsimp [x, y]
    calc c1 * lam ^ 4 * D * (c2 * lam ^ (-2 : ℝ) / 2) ^ 2
        = (c1 * c2 ^ 2 * D / 4) * (lam ^ 4 * (lam ^ (-2 : ℝ)) ^ 2) := by ring
      _ = (c1 * c2 ^ 2 * D / 4) * 1 := by rw [hlam_cancel]
      _ = (2 * c1 * c2 ^ 2) * D / 8 := by ring
  have hgeom : 3 * a * b ^ 2 =
      (3 / 2 : ℝ) * (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by
    have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
      have h8eq : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
      rw [h8eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hpow : a * b ^ 2 = (x * y ^ 2) ^ ((1 : ℝ) / 3) := by
      dsimp [a, b]
      rw [Real.mul_rpow hx.le (sq_nonneg y)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      congr 1
      ring
    calc 3 * a * b ^ 2
        = 3 * (a * b ^ 2) := by ring
      _ = 3 * (x * y ^ 2) ^ ((1 : ℝ) / 3) := by rw [hpow]
      _ = 3 * (((2 * c1 * c2 ^ 2) * D) / 8) ^ ((1 : ℝ) / 3) := by rw [hprod_eq]
      _ = 3 * (((2 * c1 * c2 ^ 2) * D) ^ ((1 : ℝ) / 3) / (8 : ℝ) ^ ((1 : ℝ) / 3)) := by
          rw [Real.div_rpow (by positivity) (by norm_num)]
      _ = 3 * (((2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)) / 2) := by
          rw [h8, Real.mul_rpow (by positivity) hD.le]
      _ = (3 / 2 : ℝ) * (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by ring
  have hsum_eq : c1 * lam ^ 4 * D * t + c2 * lam ^ (-2 : ℝ) * t = (x + 2 * y) * t := by
    dsimp [x, y]; ring
  rw [ge_iff_le, hsum_eq, ← hgeom]
  exact mul_le_mul_of_nonneg_right hamgm ht.le

/-- Exponentiated form: no basis rescaling `lam > 0` eliminates the `exp (Θ(D^(1/3) t))` norm blowup. -/
theorem grassmann_rescaling_exp_lower_bound {D t c1 c2 : ℝ}
    (hD : 0 < D) (ht : 0 < t) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    ∀ lam : ℝ, 0 < lam →
      Real.exp (c1 * lam ^ 4 * D * t + c2 * lam ^ (-2 : ℝ) * t) ≥
        Real.exp ((3 / 2 : ℝ) * (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) * t) := by
  intro lam hlam
  exact Real.exp_le_exp.mpr (grassmann_rescaling_lower_bound hD ht hc1 hc2 lam hlam)

/-- Tightness witness: equality in `grassmann_rescaling_lower_bound` is attained at
    `lam_opt = (c2 / (2 * c1 * D))^(1/6)`. -/
theorem grassmann_rescaling_tight {D t c1 c2 : ℝ}
    (hD : 0 < D) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    let lam_opt := (c2 / (2 * c1 * D)) ^ ((1 : ℝ) / 6)
    0 < lam_opt ∧
    c1 * lam_opt ^ 4 * D * t + c2 * lam_opt ^ (-2 : ℝ) * t =
      (3 / 2 : ℝ) * (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) * t := by
  intro lam_opt
  have hbase : 0 < c2 / (2 * c1 * D) := by positivity
  have hlam : 0 < lam_opt := Real.rpow_pos_of_pos hbase _
  have hpow4 : lam_opt ^ 4 = (c2 / (2 * c1 * D)) ^ ((2 : ℝ) / 3) := by
    dsimp [lam_opt]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
    norm_num
  have hpowm2 : lam_opt ^ (-2 : ℝ) = (c2 / (2 * c1 * D)) ^ (-(1 : ℝ) / 3) := by
    dsimp [lam_opt]
    rw [← Real.rpow_mul hbase.le]
    norm_num
  have hterm1 : c1 * lam_opt ^ 4 * D =
      (1 / 2 : ℝ) * (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by
    rw [hpow4]
    have hlhs_pos : 0 < c1 * (c2 / (2 * c1 * D)) ^ ((2 : ℝ) / 3) * D := by positivity
    have hrhs_pos : 0 < (1 / 2 : ℝ) * (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by
      positivity
    have hcube : (c1 * (c2 / (2 * c1 * D)) ^ ((2 : ℝ) / 3) * D) ^ 3 =
        ((1 / 2 : ℝ) * (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)) ^ 3 := by
      have hp1 : ((c2 / (2 * c1 * D)) ^ ((2 : ℝ) / 3)) ^ 3 = (c2 / (2 * c1 * D)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
        norm_num
      have hp2 : ((2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = 2 * c1 * c2 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hp3 : (D ^ ((1 : ℝ) / 3)) ^ 3 = D := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
        norm_num
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hp1, hp2, hp3]
      field_simp [hc1.ne', hD.ne']
    exact (pow_left_inj₀ hlhs_pos.le hrhs_pos.le (by norm_num : 3 ≠ 0)).mp hcube
  have hterm2 : c2 * lam_opt ^ (-2 : ℝ) =
      (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by
    rw [hpowm2]
    have hlhs_pos : 0 < c2 * (c2 / (2 * c1 * D)) ^ (-(1 : ℝ) / 3) := by positivity
    have hrhs_pos : 0 < (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := by positivity
    have hcube : (c2 * (c2 / (2 * c1 * D)) ^ (-(1 : ℝ) / 3)) ^ 3 =
        ((2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)) ^ 3 := by
      have hp1 : ((c2 / (2 * c1 * D)) ^ (-(1 : ℝ) / 3)) ^ 3 = (c2 / (2 * c1 * D))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le,
          show (-(1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      have hp2 : ((2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = 2 * c1 * c2 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hp3 : (D ^ ((1 : ℝ) / 3)) ^ 3 = D := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
        norm_num
      rw [mul_pow, mul_pow, hp1, hp2, hp3, inv_div]
      field_simp [hc2.ne']
    exact (pow_left_inj₀ hlhs_pos.le hrhs_pos.le (by norm_num : 3 ≠ 0)).mp hcube
  refine ⟨hlam, ?_⟩
  calc c1 * lam_opt ^ 4 * D * t + c2 * lam_opt ^ (-2 : ℝ) * t
      = (c1 * lam_opt ^ 4 * D + c2 * lam_opt ^ (-2 : ℝ)) * t := by ring
    _ = ((1 / 2 : ℝ) * (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) +
          (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3)) * t := by rw [hterm1, hterm2]
    _ = (3 / 2 : ℝ) * (2 * c1 * c2 ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) * t := by ring

end GrassmannBarrier

/-! ## Part II: Open Question 2 (`β = 0` Clean-Mode Identity & Liouville `Z`-Trail Obstruction) -/

section JordanWignerAlgebra

variable {N : ℕ}

/-- Jordan–Wigner number operator `n_p = c_pᴴ c_p`. -/
def jwNumOp (p : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (jwAnnihilate p)ᴴ * jwAnnihilate p

/-- Jordan–Wigner Pauli-`Z` parity operator `z_p = 1 - 2 n_p`. -/
def jwZ (p : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  1 - (2 : ℂ) • jwNumOp p

lemma jwAnnihilate_sq (p : Fin N) : jwAnnihilate p * jwAnnihilate p = 0 := by
  ext cfg' cfg
  simp only [Matrix.mul_apply, Matrix.zero_apply, jwAnnihilate, Matrix.of_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h1 : k p = true ∧ cfg' = Function.update k p false
  · by_cases h2 : cfg p = true ∧ k = Function.update cfg p false
    · exfalso
      have hk : k p = false := by rw [h2.2]; simp
      exact Bool.false_ne_true (hk.symm.trans h1.1)
    · simp [h1, h2]
  · simp [h1]

lemma jwCreate_sq (p : Fin N) : (jwAnnihilate p)ᴴ * (jwAnnihilate p)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (jwAnnihilate_sq p)
  simpa [Matrix.conjTranspose_mul] using h

lemma jwNumOp_herm (p : Fin N) : (jwNumOp p).IsHermitian := by
  unfold jwNumOp Matrix.IsHermitian
  simp [Matrix.conjTranspose_mul]

lemma jwNumOp_sq (p : Fin N) : jwNumOp p * jwNumOp p = jwNumOp p := by
  unfold jwNumOp
  have hcar : jwAnnihilate p * (jwAnnihilate p)ᴴ = 1 - (jwAnnihilate p)ᴴ * jwAnnihilate p :=
    eq_sub_of_add_eq' (jw_fock_car p)
  calc (jwAnnihilate p)ᴴ * jwAnnihilate p * ((jwAnnihilate p)ᴴ * jwAnnihilate p)
      = (jwAnnihilate p)ᴴ * (jwAnnihilate p * (jwAnnihilate p)ᴴ) * jwAnnihilate p := by
          simp only [Matrix.mul_assoc]
    _ = (jwAnnihilate p)ᴴ * (1 - (jwAnnihilate p)ᴴ * jwAnnihilate p) * jwAnnihilate p := by
          rw [hcar]
    _ = (jwAnnihilate p)ᴴ * jwAnnihilate p -
          ((jwAnnihilate p)ᴴ * (jwAnnihilate p)ᴴ) * (jwAnnihilate p * jwAnnihilate p) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = (jwAnnihilate p)ᴴ * jwAnnihilate p := by
          rw [jwCreate_sq, jwAnnihilate_sq, Matrix.zero_mul, sub_zero]

lemma jwNumOp_mul_jwAnnihilate (p : Fin N) : jwNumOp p * jwAnnihilate p = 0 := by
  unfold jwNumOp
  rw [Matrix.mul_assoc, jwAnnihilate_sq, Matrix.mul_zero]

lemma jwAnnihilate_mul_jwNumOp (p : Fin N) : jwAnnihilate p * jwNumOp p = jwAnnihilate p := by
  unfold jwNumOp
  have hcar : jwAnnihilate p * (jwAnnihilate p)ᴴ = 1 - (jwAnnihilate p)ᴴ * jwAnnihilate p :=
    eq_sub_of_add_eq' (jw_fock_car p)
  calc jwAnnihilate p * ((jwAnnihilate p)ᴴ * jwAnnihilate p)
      = (jwAnnihilate p * (jwAnnihilate p)ᴴ) * jwAnnihilate p := by rw [Matrix.mul_assoc]
    _ = (1 - (jwAnnihilate p)ᴴ * jwAnnihilate p) * jwAnnihilate p := by rw [hcar]
    _ = jwAnnihilate p - (jwAnnihilate p)ᴴ * (jwAnnihilate p * jwAnnihilate p) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = jwAnnihilate p := by rw [jwAnnihilate_sq, Matrix.mul_zero, sub_zero]

lemma jwNumOp_mul_jwCreate (p : Fin N) : jwNumOp p * (jwAnnihilate p)ᴴ = (jwAnnihilate p)ᴴ := by
  have h := congrArg Matrix.conjTranspose (jwAnnihilate_mul_jwNumOp p)
  simpa [Matrix.conjTranspose_mul, (jwNumOp_herm p).eq] using h

lemma jwCreate_mul_jwNumOp (p : Fin N) : (jwAnnihilate p)ᴴ * jwNumOp p = 0 := by
  have h := congrArg Matrix.conjTranspose (jwNumOp_mul_jwAnnihilate p)
  simpa [Matrix.conjTranspose_mul, (jwNumOp_herm p).eq] using h

lemma jwAnnihilate_mul_jwCreate (p : Fin N) :
    jwAnnihilate p * (jwAnnihilate p)ᴴ = 1 - jwNumOp p :=
  eq_sub_of_add_eq' (jw_fock_car p)

/-- Intertwining property for matrix exponentials: if `A * X = X * B`, then
    `NormedSpace.exp A * X = X * NormedSpace.exp B`. -/
lemma matrix_exp_intertwine {n : Type*} [Fintype n] [DecidableEq n]
    (A B X : Matrix n n ℂ) (h : A * X = X * B) :
    NormedSpace.exp A * X = X * NormedSpace.exp B := by
  have hpow : ∀ k : ℕ, A ^ k * X = X * B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsumA : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) :=
    NormedSpace.expSeries_summable' A
  have hsumB : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • B ^ k) :=
    NormedSpace.expSeries_summable' B
  have hL : (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) * X =
      ∑' k : ℕ, (((k.factorial : ℂ)⁻¹) • A ^ k) * X :=
    (hsumA.hasSum.mul_right X).tsum_eq.symm
  have hR : X * (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • B ^ k) =
      ∑' k : ℕ, X * (((k.factorial : ℂ)⁻¹) • B ^ k) :=
    (hsumB.hasSum.mul_left X).tsum_eq.symm
  rw [hL, hR]
  refine tsum_congr fun k => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hpow k]

lemma fockEvol_intertwine_mat {n : Type*} [Fintype n] [DecidableEq n]
    (H₁ H₂ X : Matrix n n ℂ) (h : H₁ * X = X * H₂) (t : ℝ) :
    fockEvol H₁ t * X = X * fockEvol H₂ t := by
  unfold fockEvol heat
  refine matrix_exp_intertwine _ _ X ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, h]

/-- Key algebraic trace-halving identity: if `M` commutes with `jwAnnihilate p`, then
    `Tr(M * n_p) = Tr(M * (1 - n_p)) = (1/2) Tr(M)` and `Tr(M * z_p) = 0`. -/
lemma trace_mul_jwNumOp_eq_half {M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {p : Fin N}
    (hcomm : M * jwAnnihilate p = jwAnnihilate p * M) :
    (M * jwNumOp p).trace = (M * (1 - jwNumOp p)).trace ∧
    (M * (1 - jwNumOp p)).trace = (1 / 2 : ℂ) * M.trace ∧
    (M * jwZ p).trace = 0 := by
  have heq : (M * (1 - jwNumOp p)).trace = (M * jwNumOp p).trace := by
    rw [← jwAnnihilate_mul_jwCreate p, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
      Matrix.trace_mul_comm (jwAnnihilate p), Matrix.mul_assoc]
    rfl
  have hsum : (M * jwNumOp p).trace + (M * (1 - jwNumOp p)).trace = M.trace := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have hhalf : (M * (1 - jwNumOp p)).trace = (1 / 2 : ℂ) * M.trace := by
    rw [heq] at hsum ⊢
    linear_combination (1 / 2 : ℂ) * hsum
  have hz : (M * jwZ p).trace = 0 := by
    have hsplit : jwZ p = (1 - jwNumOp p) - jwNumOp p := by
      unfold jwZ
      ext i j; simp; ring
    rw [hsplit, Matrix.mul_sub, Matrix.trace_sub, heq, sub_self]
  exact ⟨heq.symm, hhalf, hz⟩

/-! ### Part II.5: Exact `β = 0` One-Sided Clean-Mode Identity -/

/-- **Exact `β = 0` One-Sided Clean-Mode Green's Function Identity:**
    For a distinguished mode `q₀ : Fin N` and Hermitian Hamiltonians `H_quad, H_gate` commuting
    with `jwAnnihilate q₀` (hence acting strictly on the remaining `N - 1` modes), with
    `n₀ := (jwAnnihilate q₀)ᴴ * jwAnnihilate q₀` and `H := H_quad + n₀ * H_gate`, we have:
    - `H` is Hermitian, `[n₀, H_quad] = 0`, `[n₀, H_gate] = 0`, and
    - for all `t : ℝ`,
      `((fockEvol H t)ᴴ * jwAnnihilate q₀ * fockEvol H t * (jwAnnihilate q₀)ᴴ).trace / (2 : ℂ) ^ N =`
      `  (1 / 2 : ℂ) * ((fockEvol H_quad t)ᴴ * fockEvol (H_quad + H_gate) t).trace / (2 : ℂ) ^ N`. -/
theorem beta_zero_one_sided_green_identity
    (q₀ : Fin N) (H_quad H_gate : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hHq_herm : H_quad.IsHermitian) (hHg_herm : H_gate.IsHermitian)
    (hHq_c : H_quad * jwAnnihilate q₀ = jwAnnihilate q₀ * H_quad)
    (hHg_c : H_gate * jwAnnihilate q₀ = jwAnnihilate q₀ * H_gate) :
    let n₀ := (jwAnnihilate q₀)ᴴ * jwAnnihilate q₀
    let H := H_quad + n₀ * H_gate
    H.IsHermitian ∧
    n₀ * H_quad = H_quad * n₀ ∧
    n₀ * H_gate = H_gate * n₀ ∧
    ∀ t : ℝ,
      ((fockEvol H t)ᴴ * jwAnnihilate q₀ * fockEvol H t * (jwAnnihilate q₀)ᴴ).trace / (2 : ℂ) ^ N =
        (1 / 2 : ℂ) * ((fockEvol H_quad t)ᴴ * fockEvol (H_quad + H_gate) t).trace / (2 : ℂ) ^ N := by
  intro n₀ H
  have hHq_cd : H_quad * (jwAnnihilate q₀)ᴴ = (jwAnnihilate q₀)ᴴ * H_quad := by
    have h := congrArg Matrix.conjTranspose hHq_c
    simpa [Matrix.conjTranspose_mul, hHq_herm.eq] using h.symm
  have hHg_cd : H_gate * (jwAnnihilate q₀)ᴴ = (jwAnnihilate q₀)ᴴ * H_gate := by
    have h := congrArg Matrix.conjTranspose hHg_c
    simpa [Matrix.conjTranspose_mul, hHg_herm.eq] using h.symm
  have hn₀_Hq : n₀ * H_quad = H_quad * n₀ := by
    dsimp [n₀]
    rw [Matrix.mul_assoc, ← hHq_c, ← Matrix.mul_assoc, ← hHq_cd, Matrix.mul_assoc]
  have hn₀_Hg : n₀ * H_gate = H_gate * n₀ := by
    dsimp [n₀]
    rw [Matrix.mul_assoc, ← hHg_c, ← Matrix.mul_assoc, ← hHg_cd, Matrix.mul_assoc]
  have hn₀_eq : n₀ = jwNumOp q₀ := rfl
  have hH_herm : H.IsHermitian := by
    dsimp [H, Matrix.IsHermitian]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hHq_herm.eq, hHg_herm.eq,
      hn₀_eq, (jwNumOp_herm q₀).eq, ← hn₀_eq, hn₀_Hg]
  refine ⟨hH_herm, hn₀_Hq, hn₀_Hg, ?_⟩
  intro t
  set p₀ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := 1 - jwNumOp q₀
  -- Intertwining 1: `H * cᴴ = cᴴ * (H_quad + H_gate)`
  have hH_cd : H * (jwAnnihilate q₀)ᴴ = (jwAnnihilate q₀)ᴴ * (H_quad + H_gate) := by
    calc H * (jwAnnihilate q₀)ᴴ
        = H_quad * (jwAnnihilate q₀)ᴴ + n₀ * (H_gate * (jwAnnihilate q₀)ᴴ) := by
            dsimp [H]; rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (jwAnnihilate q₀)ᴴ * H_quad + (jwNumOp q₀ * (jwAnnihilate q₀)ᴴ) * H_gate := by
            rw [hHq_cd, hHg_cd, ← Matrix.mul_assoc, hn₀_eq]
      _ = (jwAnnihilate q₀)ᴴ * H_quad + (jwAnnihilate q₀)ᴴ * H_gate := by
            rw [jwNumOp_mul_jwCreate q₀]
      _ = (jwAnnihilate q₀)ᴴ * (H_quad + H_gate) := (Matrix.mul_add _ _ _).symm
  -- Intertwining 2: `H * p₀ = H_quad * p₀` and `H_quad * p₀ = p₀ * H_quad`
  have hHq_p₀ : H_quad * p₀ = p₀ * H_quad := by
    dsimp [p₀]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← hn₀_eq, hn₀_Hq]
  have hH_p₀ : H * p₀ = p₀ * H_quad := by
    have hn₀p₀ : jwNumOp q₀ * p₀ = 0 := by
      dsimp [p₀]
      rw [Matrix.mul_sub, Matrix.mul_one, jwNumOp_sq, sub_self]
    calc H * p₀ = H_quad * p₀ + (n₀ * H_gate) * p₀ := by dsimp [H]; rw [Matrix.add_mul]
      _ = H_quad * p₀ + H_gate * (jwNumOp q₀ * p₀) := by
            rw [hn₀_Hg, hn₀_eq, Matrix.mul_assoc]
      _ = H_quad * p₀ := by rw [hn₀p₀, Matrix.mul_zero, add_zero]
      _ = p₀ * H_quad := hHq_p₀
  -- Intertwining 3: `(H_quad + H_gate) * p₀ = p₀ * (H_quad + H_gate)`
  have hH1_p₀ : (H_quad + H_gate) * p₀ = p₀ * (H_quad + H_gate) := by
    have hHg_p₀ : H_gate * p₀ = p₀ * H_gate := by
      dsimp [p₀]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← hn₀_eq, hn₀_Hg]
    rw [Matrix.add_mul, Matrix.mul_add, hHq_p₀, hHg_p₀]
  have hU_cd : fockEvol H t * (jwAnnihilate q₀)ᴴ =
      (jwAnnihilate q₀)ᴴ * fockEvol (H_quad + H_gate) t :=
    fockEvol_intertwine_mat H (H_quad + H_gate) (jwAnnihilate q₀)ᴴ hH_cd t
  have hU_p₀ : fockEvol H (-t) * p₀ = p₀ * fockEvol H_quad (-t) :=
    fockEvol_intertwine_mat H H_quad p₀ hH_p₀ (-t)
  have hUq_p₀ : fockEvol H_quad (-t) * p₀ = p₀ * fockEvol H_quad (-t) :=
    fockEvol_intertwine_mat H_quad H_quad p₀ hHq_p₀ (-t)
  have hU1_p₀ : fockEvol (H_quad + H_gate) t * p₀ = p₀ * fockEvol (H_quad + H_gate) t :=
    fockEvol_intertwine_mat (H_quad + H_gate) (H_quad + H_gate) p₀ hH1_p₀ t
  -- Simplify the product inside the trace to `M * p₀`
  set M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    (fockEvol H_quad t)ᴴ * fockEvol (H_quad + H_gate) t
  have hprod : (fockEvol H t)ᴴ * jwAnnihilate q₀ * fockEvol H t * (jwAnnihilate q₀)ᴴ = M * p₀ := by
    rw [fockEvol_conjTranspose H hH_herm t]
    calc fockEvol H (-t) * jwAnnihilate q₀ * fockEvol H t * (jwAnnihilate q₀)ᴴ
        = fockEvol H (-t) * jwAnnihilate q₀ * (fockEvol H t * (jwAnnihilate q₀)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = fockEvol H (-t) * (jwAnnihilate q₀ * (jwAnnihilate q₀)ᴴ) * fockEvol (H_quad + H_gate) t := by
            rw [hU_cd]; simp only [Matrix.mul_assoc]
      _ = (fockEvol H (-t) * p₀) * fockEvol (H_quad + H_gate) t := by
            rw [jwAnnihilate_mul_jwCreate q₀]
      _ = (fockEvol H_quad (-t) * p₀) * fockEvol (H_quad + H_gate) t := by
            rw [hU_p₀, ← hUq_p₀]
      _ = fockEvol H_quad (-t) * (fockEvol (H_quad + H_gate) t * p₀) := by
            rw [Matrix.mul_assoc, ← hU1_p₀]
      _ = M * p₀ := by
            dsimp [M]
            rw [fockEvol_conjTranspose H_quad hHq_herm t, Matrix.mul_assoc]
  -- `M` commutes with `jwAnnihilate q₀`, so `Tr(M * p₀) = (1/2) Tr(M)`
  have hM_comm : M * jwAnnihilate q₀ = jwAnnihilate q₀ * M := by
    have hH1_c : (H_quad + H_gate) * jwAnnihilate q₀ = jwAnnihilate q₀ * (H_quad + H_gate) := by
      rw [Matrix.add_mul, Matrix.mul_add, hHq_c, hHg_c]
    have h1 := fockEvol_intertwine_mat H_quad H_quad (jwAnnihilate q₀) hHq_c (-t)
    have h2 := fockEvol_intertwine_mat (H_quad + H_gate) (H_quad + H_gate) (jwAnnihilate q₀) hH1_c t
    dsimp [M]
    rw [fockEvol_conjTranspose H_quad hHq_herm t, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1,
      Matrix.mul_assoc]
  have htr : (M * p₀).trace = (1 / 2 : ℂ) * M.trace := (trace_mul_jwNumOp_eq_half hM_comm).2.1
  rw [hprod, htr]

/-! ### Part II.6: Full Jordan–Wigner CAR & Liouville 4-Branch `Z`-Trail Identities -/

private lemma jwSign_update_gt {p q : Fin N} (hgt : q < p) (cfg : Fin N → Bool) (b : Bool) :
    jwSign q (Function.update cfg p b) = jwSign q cfg := by
  unfold jwSign
  congr 2
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hrq, hupd⟩
    have hrp' : r ≠ p := ne_of_lt (lt_trans hrq hgt)
    exact ⟨hrq, by simpa [Function.update_of_ne hrp'] using hupd⟩
  · rintro ⟨hrq, hcfg⟩
    have hrp' : r ≠ p := ne_of_lt (lt_trans hrq hgt)
    exact ⟨hrq, by simpa [Function.update_of_ne hrp'] using hcfg⟩

private lemma jwSign_update_lt_flip {p q : Fin N} (hlt : p < q) (cfg : Fin N → Bool) (b : Bool)
    (hdiff : cfg p ≠ b) :
    jwSign q (Function.update cfg p b) = -jwSign q cfg := by
  unfold jwSign
  set S₁ := Finset.univ.filter (fun r : Fin N => r < q ∧ Function.update cfg p b r = true)
  set S₂ := Finset.univ.filter (fun r : Fin N => r < q ∧ cfg r = true)
  set S₀ := Finset.univ.filter (fun r : Fin N => r < q ∧ r ≠ p ∧ cfg r = true)
  have hS₀_eq : S₀ = Finset.univ.filter (fun r : Fin N => r < q ∧ r ≠ p ∧
      Function.update cfg p b r = true) := by
    ext r
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hrq, hrp, h⟩; exact ⟨hrq, hrp, by simp [Function.update_of_ne hrp, h]⟩
    · rintro ⟨hrq, hrp, h⟩; exact ⟨hrq, hrp, by simpa [Function.update_of_ne hrp] using h⟩
  have hp_not_S₀ : p ∉ S₀ := by simp [S₀]
  cases hb : b
  · have hcp : cfg p = true := by cases h : cfg p <;> simp_all
    have hS1_eq : S₁ = S₀ := by
      ext r
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hrp : r = p
      · subst hrp; simp [hb]
      · simp [hrp]
    have hS2_eq : S₂ = insert p S₀ := by
      ext r
      simp only [S₂, S₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hrp : r = p
      · subst hrp; simp [hlt, hcp]
      · simp [hrp]
    rw [hS1_eq, hS2_eq, Finset.card_insert_of_notMem hp_not_S₀, pow_succ]
    ring
  · have hcp : cfg p = false := by cases h : cfg p <;> simp_all
    have hS1_eq : S₁ = insert p S₀ := by
      ext r
      rw [hS₀_eq]
      simp only [S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hrp : r = p
      · subst hrp; simp [hlt, hb]
      · simp [hrp]
    have hS2_eq : S₂ = S₀ := by
      ext r
      simp only [S₂, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hrp : r = p
      · subst hrp; simp [hcp]
      · simp [hrp]
    rw [hS1_eq, hS2_eq, Finset.card_insert_of_notMem hp_not_S₀, pow_succ]
    ring

/-- Distinct-mode Jordan–Wigner annihilation anticommutation: `c_p c_q = - c_q c_p` for `p ≠ q`. -/
lemma jwAnnihilate_anticomm {p q : Fin N} (hpq : p ≠ q) :
    jwAnnihilate p * jwAnnihilate q = -(jwAnnihilate q * jwAnnihilate p) := by
  ext cfg' cfg
  simp only [Matrix.mul_apply, Matrix.neg_apply, jwAnnihilate, Matrix.of_apply]
  have hterm : ∀ (r s : Fin N) (hrs : r ≠ s),
      ∑ k : Fin N → Bool,
        (if k r = true ∧ cfg' = Function.update k r false then jwSign r k else 0) *
        (if cfg s = true ∧ k = Function.update cfg s false then jwSign s cfg else 0) =
      if cfg r = true ∧ cfg s = true ∧
          cfg' = Function.update (Function.update cfg s false) r false
      then jwSign r (Function.update cfg s false) * jwSign s cfg else 0 := by
    intro r s hrs
    by_cases hcs : cfg s = true
    · rw [Finset.sum_eq_single (Function.update cfg s false)]
      · simp only [hcs, true_and, ↓reduceIte, Function.update_of_ne hrs]
        split_ifs <;> simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hcs]
  rw [hterm p q hpq, hterm q p hpq.symm]
  have hcomm_upd : Function.update (Function.update cfg q false) p false =
      Function.update (Function.update cfg p false) q false :=
    Function.update_comm hpq.symm false false cfg
  by_cases hcond : cfg p = true ∧ cfg q = true ∧
      cfg' = Function.update (Function.update cfg q false) p false
  · have hcond' : cfg q = true ∧ cfg p = true ∧
        cfg' = Function.update (Function.update cfg p false) q false :=
      ⟨hcond.2.1, hcond.1, hcond.2.2.trans hcomm_upd⟩
    rw [ite_eq_left hcond, ite_eq_left hcond']
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · rw [jwSign_update_gt hlt, jwSign_update_lt_flip hlt cfg false (by simp [hcond.1])]
      ring
    · rw [jwSign_update_lt_flip hgt cfg false (by simp [hcond.2.1]), jwSign_update_gt hgt]
      ring
  · have hcond' : ¬(cfg q = true ∧ cfg p = true ∧
        cfg' = Function.update (Function.update cfg p false) q false) := by
      intro h; exact hcond ⟨h.2.1, h.1, h.2.2.trans hcomm_upd.symm⟩
    simp [hcond, hcond']

lemma jwCreate_anticomm {p q : Fin N} (hpq : p ≠ q) :
    (jwAnnihilate p)ᴴ * (jwAnnihilate q)ᴴ = -((jwAnnihilate q)ᴴ * (jwAnnihilate p)ᴴ) := by
  have h := congrArg Matrix.conjTranspose (jwAnnihilate_anticomm hpq.symm)
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg] using h

/-- Distinct-mode mixed CAR: `c_p c_qᴴ = - c_qᴴ c_p` for `p ≠ q`. -/
lemma jwAnnihilate_create_anticomm {p q : Fin N} (hpq : p ≠ q) :
    jwAnnihilate p * (jwAnnihilate q)ᴴ = -((jwAnnihilate q)ᴴ * jwAnnihilate p) := by
  ext cfg' cfg
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply,
    jwAnnihilate, Matrix.of_apply]
  -- LHS: `c_p * c_qᴴ`
  have hlhs : ∑ k : Fin N → Bool,
      (if k p = true ∧ cfg' = Function.update k p false then jwSign p k else 0) *
      star (if k q = true ∧ cfg = Function.update k q false then jwSign q k else 0) =
      if cfg p = true ∧ cfg q = false ∧
          cfg' = Function.update (Function.update cfg q true) p false
      then jwSign p (Function.update cfg q true) * jwSign q (Function.update cfg q true) else 0 := by
    by_cases hcq : cfg q = false
    · rw [Finset.sum_eq_single (Function.update cfg q true)]
      · have h1 : Function.update cfg q true q = true := by simp
        have h2 : Function.update (Function.update cfg q true) q false = cfg := by
          funext r; by_cases hrq : r = q
          · subst hrq; simp [hcq]
          · simp [Function.update_of_ne hrq]
        rw [h1, h2]
        simp only [hcq, true_and, ↓reduceIte, Function.update_of_ne hpq, star_jwSign]
        split_ifs <;> simp
      · intro k _ hk
        by_cases hc : k q = true ∧ cfg = Function.update k q false
        · exfalso; apply hk
          funext r; by_cases hrq : r = q
          · subst hrq; simp [hc.1]
          · have := congrFun hc.2 r; simpa [Function.update_of_ne hrq] using this.symm
        · simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right (by intro h; exact hcq h.2.1)]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hc : k q = true ∧ cfg = Function.update k q false
      · exfalso; apply hcq; rw [hc.2]; simp
      · simp [hc]
  -- RHS: `c_qᴴ * c_p`
  have hrhs : ∑ k : Fin N → Bool,
      star (if cfg' q = true ∧ k = Function.update cfg' q false then jwSign q cfg' else 0) *
      (if cfg p = true ∧ k = Function.update cfg p false then jwSign p cfg else 0) =
      if cfg p = true ∧ cfg q = false ∧
          cfg' = Function.update (Function.update cfg p false) q true
      then jwSign q (Function.update (Function.update cfg p false) q true) * jwSign p cfg else 0 := by
    by_cases hcp : cfg p = true
    · rw [Finset.sum_eq_single (Function.update cfg p false)]
      · simp only [hcp, true_and, ↓reduceIte]
        by_cases hc : cfg' q = true ∧ Function.update cfg p false = Function.update cfg' q false
        · have hcq : cfg q = false := by
            have := congrFun hc.2 q
            simpa [Function.update_of_ne hpq.symm] using this
          have hcfg' : cfg' = Function.update (Function.update cfg p false) q true := by
            funext r; by_cases hrq : r = q
            · subst hrq; simp [hc.1]
            · have := congrFun hc.2 r; simpa [Function.update_of_ne hrq] using this.symm
          rw [ite_eq_left hc, ite_eq_left ⟨hcq, hcfg'⟩, hcfg', star_jwSign]
        · have hnc : ¬(cfg q = false ∧ cfg' = Function.update (Function.update cfg p false) q true) := by
            rintro ⟨hcq, hcfg'⟩
            apply hc
            refine ⟨by rw [hcfg']; simp, ?_⟩
            funext r; by_cases hrq : r = q
            · subst hrq; simp [Function.update_of_ne hpq.symm, hcq]
            · rw [hcfg']; simp [Function.update_of_ne hrq]
          simp [hc, hnc]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hcp]
  rw [hlhs, hrhs]
  have hcomm_upd : Function.update (Function.update cfg q true) p false =
      Function.update (Function.update cfg p false) q true :=
    Function.update_comm hpq.symm true false cfg
  by_cases hcond : cfg p = true ∧ cfg q = false ∧
      cfg' = Function.update (Function.update cfg q true) p false
  · have hcond' : cfg p = true ∧ cfg q = false ∧
        cfg' = Function.update (Function.update cfg p false) q true :=
      ⟨hcond.1, hcond.2.1, hcond.2.2.trans hcomm_upd⟩
    rw [ite_eq_left hcond, ite_eq_left hcond']
    rw [← hcomm_upd]
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · -- `p < q`: updating `q` doesn't change `jwSign p`, updating `p` flips `jwSign q`
      rw [jwSign_update_gt hlt cfg true,
        jwSign_update_lt_flip hlt (Function.update cfg q true) false
          (by simp [Function.update_of_ne hpq, hcond.1])]
      ring
    · -- `q < p`: updating `q` flips `jwSign p`, updating `p` doesn't change `jwSign q`
      rw [jwSign_update_lt_flip hgt cfg true (by simp [hcond.2.1]),
        jwSign_update_gt hgt (Function.update cfg q true) false]
      ring
  · have hcond' : ¬(cfg p = true ∧ cfg q = false ∧
        cfg' = Function.update (Function.update cfg p false) q true) := by
      intro h; exact hcond ⟨h.1, h.2.1, h.2.2.trans hcomm_upd.symm⟩
    simp [hcond, hcond']

lemma jwCreate_annihilate_anticomm {p q : Fin N} (hpq : p ≠ q) :
    (jwAnnihilate p)ᴴ * jwAnnihilate q = -(jwAnnihilate q * (jwAnnihilate p)ᴴ) := by
  have h := jwAnnihilate_create_anticomm hpq.symm
  rw [h, neg_neg]

lemma jwNumOp_comm_jwAnnihilate_of_ne {p q : Fin N} (hpq : p ≠ q) :
    jwNumOp p * jwAnnihilate q = jwAnnihilate q * jwNumOp p := by
  unfold jwNumOp
  rw [Matrix.mul_assoc, jwAnnihilate_anticomm hpq, Matrix.mul_neg, ← Matrix.mul_assoc,
    jwCreate_annihilate_anticomm hpq, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

lemma jwNumOp_comm_jwCreate_of_ne {p q : Fin N} (hpq : p ≠ q) :
    jwNumOp p * (jwAnnihilate q)ᴴ = (jwAnnihilate q)ᴴ * jwNumOp p := by
  have h := congrArg Matrix.conjTranspose (jwNumOp_comm_jwAnnihilate_of_ne hpq)
  simpa [Matrix.conjTranspose_mul, (jwNumOp_herm p).eq] using h.symm

lemma jwNumOp_comm (p q : Fin N) : jwNumOp p * jwNumOp q = jwNumOp q * jwNumOp p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · calc jwNumOp p * jwNumOp q
        = (jwNumOp p * (jwAnnihilate q)ᴴ) * jwAnnihilate q := by
            simp only [jwNumOp, Matrix.mul_assoc]
      _ = (jwAnnihilate q)ᴴ * (jwNumOp p * jwAnnihilate q) := by
            rw [jwNumOp_comm_jwCreate_of_ne hpq, Matrix.mul_assoc]
      _ = jwNumOp q * jwNumOp p := by
            rw [jwNumOp_comm_jwAnnihilate_of_ne hpq, ← Matrix.mul_assoc]; rfl

lemma jwZ_herm (p : Fin N) : (jwZ p).IsHermitian := by
  unfold jwZ Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    (jwNumOp_herm p).eq]
  simp

lemma jwZ_sq (p : Fin N) : jwZ p * jwZ p = 1 := by
  unfold jwZ
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, jwNumOp_sq]
  ext i j
  simp
  ring

lemma jwZ_comm_jwAnnihilate_of_ne {p q : Fin N} (hpq : p ≠ q) :
    jwZ p * jwAnnihilate q = jwAnnihilate q * jwZ p := by
  unfold jwZ
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, jwNumOp_comm_jwAnnihilate_of_ne hpq]

lemma jwZ_comm_jwCreate_of_ne {p q : Fin N} (hpq : p ≠ q) :
    jwZ p * (jwAnnihilate q)ᴴ = (jwAnnihilate q)ᴴ * jwZ p := by
  unfold jwZ
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, jwNumOp_comm_jwCreate_of_ne hpq]

lemma jwZ_comm_jwNumOp (p q : Fin N) : jwZ p * jwNumOp q = jwNumOp q * jwZ p := by
  unfold jwZ
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, jwNumOp_comm]

lemma jwZ_comm (p q : Fin N) : jwZ p * jwZ q = jwZ q * jwZ p := by
  unfold jwZ
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul]
  rw [jwNumOp_comm p q]
  ext i j
  simp
  ring

lemma trace_one_fock : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ).trace = (2 : ℂ) ^ N := by
  rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_cast

lemma trace_one_sub_jwNumOp (p : Fin N) : (1 - jwNumOp p).trace = (2 : ℂ) ^ N / 2 := by
  have h1 : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * jwAnnihilate p =
      jwAnnihilate p * (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by simp
  have h := (trace_mul_jwNumOp_eq_half h1).2.1
  rw [Matrix.one_mul, trace_one_fock] at h
  rw [h]; ring

lemma jwNumOp_eq_half_sub_jwZ (p : Fin N) :
    jwNumOp p = (1 / 2 : ℂ) • (1 - jwZ p) := by
  unfold jwZ
  ext i j; simp

lemma one_sub_jwNumOp_eq_half_add_jwZ (p : Fin N) :
    1 - jwNumOp p = (1 / 2 : ℂ) • (1 + jwZ p) := by
  unfold jwZ
  ext i j; simp; ring

private lemma half_z_branch_identity {n : Type*} [Fintype n] [DecidableEq n]
    (za zq zh : Matrix n n ℂ) :
    ((1 / 2 : ℂ) • (1 + za)) * ((1 / 2 : ℂ) • (1 + zq)) * ((1 / 2 : ℂ) • (1 - zh)) +
      ((1 / 2 : ℂ) • (1 - za)) * ((1 / 2 : ℂ) • (1 - zq)) * ((1 / 2 : ℂ) • (1 + zh)) =
    (1 / 4 : ℂ) • (1 + za * zq - za * zh - zq * zh) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Exact Liouville-Space 4-Branch `Z`-Trail Splitting Identity:**
    For 4 pairwise distinct modes `a, b, q, h : Fin N`, with
    `X := c_aᴴ c_b c_qᴴ c_h` and `A := c_aᴴ c_qᴴ c_h`, the Liouville commutator
    `[Xᴴ, A] = Xᴴ A - A Xᴴ` splits identically into 4 pairwise Hilbert–Schmidt orthogonal branches
    of equal norm squared `(1/4) * ‖[Xᴴ, A]‖_HS²`:
    `[Xᴴ, A] = (1/4) c_bᴴ + (1/4) c_bᴴ z_a z_q - (1/4) c_bᴴ z_a z_h - (1/4) c_bᴴ z_q z_h`.
    Hence exactly `1/4` of the Hilbert–Schmidt norm squared remains in the clean 1-operator
    subspace `span{c_bᴴ}` and `3/4` leaks into zero-energy `Z`-trail strings that commute with
    every diagonal quadratic Hamiltonian `∑ r, E r • n_r`. -/
theorem liouville_z_trail_branching {a b q h : Fin N}
    (hab : a ≠ b) (haq : a ≠ q) (hah : a ≠ h) (hbq : b ≠ q) (hbh : b ≠ h) (hqh : q ≠ h) :
    let X := (jwAnnihilate a)ᴴ * jwAnnihilate b * (jwAnnihilate q)ᴴ * jwAnnihilate h
    let A := (jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ * jwAnnihilate h
    let comm := Xᴴ * A - A * Xᴴ
    let T0 := (jwAnnihilate b)ᴴ
    let T1 := (jwAnnihilate b)ᴴ * jwZ a * jwZ q
    let T2 := (jwAnnihilate b)ᴴ * jwZ a * jwZ h
    let T3 := (jwAnnihilate b)ᴴ * jwZ q * jwZ h
    let R := comm - (1 / 4 : ℂ) • T0
    -- 1. Exact 4-branch operator decomposition
    comm = (1 / 4 : ℂ) • T0 + (1 / 4 : ℂ) • T1 - (1 / 4 : ℂ) • T2 - (1 / 4 : ℂ) • T3 ∧
    -- 2. Pairwise Hilbert–Schmidt orthogonality of all 4 branches
    (T0ᴴ * T1).trace = 0 ∧ (T0ᴴ * T2).trace = 0 ∧ (T0ᴴ * T3).trace = 0 ∧
    (T1ᴴ * T2).trace = 0 ∧ (T1ᴴ * T3).trace = 0 ∧ (T2ᴴ * T3).trace = 0 ∧
    -- 3. Equal Hilbert–Schmidt norm squared of all 4 branches
    (T0ᴴ * T0).trace = (2 : ℂ) ^ N / 2 ∧
    (T1ᴴ * T1).trace = (2 : ℂ) ^ N / 2 ∧
    (T2ᴴ * T2).trace = (2 : ℂ) ^ N / 2 ∧
    (T3ᴴ * T3).trace = (2 : ℂ) ^ N / 2 ∧
    -- 4. Exact 1/4 clean weight vs 3/4 Z-trail leakage in HS norm squared
    (commᴴ * comm).trace = (1 / 4 : ℂ) * ((2 : ℂ) ^ N / 2) ∧
    (T0ᴴ * comm).trace = (1 / 4 : ℂ) * ((2 : ℂ) ^ N / 2) ∧
    (T0ᴴ * R).trace = 0 ∧
    (((1 / 4 : ℂ) • T0)ᴴ * ((1 / 4 : ℂ) • T0)).trace = (1 / 4 : ℂ) * (commᴴ * comm).trace ∧
    (Rᴴ * R).trace = (3 / 4 : ℂ) * (commᴴ * comm).trace ∧
    -- 5. Zero-energy property: Z-trail strings commute with every diagonal bath Hamiltonian
    (∀ E : Fin N → ℝ,
      let H0 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := ∑ r : Fin N, (E r : ℂ) • jwNumOp r
      H0 * (jwZ a * jwZ q) = (jwZ a * jwZ q) * H0 ∧
      H0 * (jwZ a * jwZ h) = (jwZ a * jwZ h) * H0 ∧
      H0 * (jwZ q * jwZ h) = (jwZ q * jwZ h) * H0) := by
  intro X A comm T0 T1 T2 T3 R
  have hX_dag : Xᴴ = (jwAnnihilate h)ᴴ * jwAnnihilate q * (jwAnnihilate b)ᴴ * jwAnnihilate a := by
    dsimp [X]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  -- Compute `Xᴴ * A = c_bᴴ * (1 - n_a) * (1 - n_q) * n_h`
  have hXA : Xᴴ * A = (jwAnnihilate b)ᴴ * (1 - jwNumOp a) * (1 - jwNumOp q) * jwNumOp h := by
    rw [hX_dag]
    dsimp [A]
    -- Move `c_bᴴ` to the far left (crosses `c_q` and `c_hᴴ`: 2 swaps -> +1)
    have hstep1 :
        (jwAnnihilate h)ᴴ * jwAnnihilate q * (jwAnnihilate b)ᴴ * jwAnnihilate a *
          ((jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ * jwAnnihilate h) =
        (jwAnnihilate b)ᴴ * (jwAnnihilate h)ᴴ * jwAnnihilate q *
          (jwAnnihilate a * (jwAnnihilate a)ᴴ) * (jwAnnihilate q)ᴴ * jwAnnihilate h := by
      have s1 : jwAnnihilate q * (jwAnnihilate b)ᴴ = -((jwAnnihilate b)ᴴ * jwAnnihilate q) :=
        jwAnnihilate_create_anticomm hbq.symm
      have s2 : (jwAnnihilate h)ᴴ * (jwAnnihilate b)ᴴ = -((jwAnnihilate b)ᴴ * (jwAnnihilate h)ᴴ) :=
        jwCreate_anticomm hbh.symm
      calc (jwAnnihilate h)ᴴ * jwAnnihilate q * (jwAnnihilate b)ᴴ * jwAnnihilate a *
            ((jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ * jwAnnihilate h)
          = (jwAnnihilate h)ᴴ * (jwAnnihilate q * (jwAnnihilate b)ᴴ) *
              (jwAnnihilate a * (jwAnnihilate a)ᴴ) * (jwAnnihilate q)ᴴ * jwAnnihilate h := by
              simp only [Matrix.mul_assoc]
        _ = -(((jwAnnihilate h)ᴴ * (jwAnnihilate b)ᴴ) * jwAnnihilate q *
              (jwAnnihilate a * (jwAnnihilate a)ᴴ) * (jwAnnihilate q)ᴴ * jwAnnihilate h) := by
              rw [s1]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = (jwAnnihilate b)ᴴ * (jwAnnihilate h)ᴴ * jwAnnihilate q *
              (jwAnnihilate a * (jwAnnihilate a)ᴴ) * (jwAnnihilate q)ᴴ * jwAnnihilate h := by
              rw [s2]; simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    rw [hstep1, jwAnnihilate_mul_jwCreate a]
    -- Commute `1 - n_a` past `c_q` and `c_hᴴ`
    have hna_q : jwAnnihilate q * (1 - jwNumOp a) = (1 - jwNumOp a) * jwAnnihilate q := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        jwNumOp_comm_jwAnnihilate_of_ne haq]
    have hna_h : (jwAnnihilate h)ᴴ * (1 - jwNumOp a) = (1 - jwNumOp a) * (jwAnnihilate h)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        jwNumOp_comm_jwCreate_of_ne hah]
    have hnq_h : (jwAnnihilate h)ᴴ * (1 - jwNumOp q) = (1 - jwNumOp q) * (jwAnnihilate h)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        jwNumOp_comm_jwCreate_of_ne hqh]
    calc (jwAnnihilate b)ᴴ * (jwAnnihilate h)ᴴ * jwAnnihilate q * (1 - jwNumOp a) *
          (jwAnnihilate q)ᴴ * jwAnnihilate h
        = (jwAnnihilate b)ᴴ * (jwAnnihilate h)ᴴ * (jwAnnihilate q * (1 - jwNumOp a)) *
            (jwAnnihilate q)ᴴ * jwAnnihilate h := by simp only [Matrix.mul_assoc]
      _ = (jwAnnihilate b)ᴴ * ((jwAnnihilate h)ᴴ * (1 - jwNumOp a)) *
            (jwAnnihilate q * (jwAnnihilate q)ᴴ) * jwAnnihilate h := by
            rw [hna_q]; simp only [Matrix.mul_assoc]
      _ = (jwAnnihilate b)ᴴ * (1 - jwNumOp a) * ((jwAnnihilate h)ᴴ * (1 - jwNumOp q)) *
            jwAnnihilate h := by
            rw [hna_h, jwAnnihilate_mul_jwCreate q]; simp only [Matrix.mul_assoc]
      _ = (jwAnnihilate b)ᴴ * (1 - jwNumOp a) * (1 - jwNumOp q) * jwNumOp h := by
            rw [hnq_h]; unfold jwNumOp; simp only [Matrix.mul_assoc]
  -- Compute `A * Xᴴ = -(c_bᴴ * n_a * n_q * (1 - n_h))`
  have hAX : A * Xᴴ = -((jwAnnihilate b)ᴴ * jwNumOp a * jwNumOp q * (1 - jwNumOp h)) := by
    rw [hX_dag]
    dsimp [A]
    -- Move `c_bᴴ` to the far left (crosses `c_q, c_hᴴ, c_h, c_qᴴ, c_aᴴ`: 5 swaps -> -1)
    have s1 : jwAnnihilate q * (jwAnnihilate b)ᴴ = -((jwAnnihilate b)ᴴ * jwAnnihilate q) :=
      jwAnnihilate_create_anticomm hbq.symm
    have s2 : (jwAnnihilate h)ᴴ * (jwAnnihilate b)ᴴ = -((jwAnnihilate b)ᴴ * (jwAnnihilate h)ᴴ) :=
      jwCreate_anticomm hbh.symm
    have s3 : jwAnnihilate h * (jwAnnihilate b)ᴴ = -((jwAnnihilate b)ᴴ * jwAnnihilate h) :=
      jwAnnihilate_create_anticomm hbh.symm
    have s4 : (jwAnnihilate q)ᴴ * (jwAnnihilate b)ᴴ = -((jwAnnihilate b)ᴴ * (jwAnnihilate q)ᴴ) :=
      jwCreate_anticomm hbq.symm
    have s5 : (jwAnnihilate a)ᴴ * (jwAnnihilate b)ᴴ = -((jwAnnihilate b)ᴴ * (jwAnnihilate a)ᴴ) :=
      jwCreate_anticomm hab
    have hstep1 :
        (jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ * jwAnnihilate h *
          ((jwAnnihilate h)ᴴ * jwAnnihilate q * (jwAnnihilate b)ᴴ * jwAnnihilate a) =
        -((jwAnnihilate b)ᴴ * (jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ *
          (jwAnnihilate h * (jwAnnihilate h)ᴴ) * jwAnnihilate q * jwAnnihilate a) := by
      calc (jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ * jwAnnihilate h *
            ((jwAnnihilate h)ᴴ * jwAnnihilate q * (jwAnnihilate b)ᴴ * jwAnnihilate a)
          = (jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ * jwAnnihilate h * (jwAnnihilate h)ᴴ *
              (jwAnnihilate q * (jwAnnihilate b)ᴴ) * jwAnnihilate a := by
              simp only [Matrix.mul_assoc]
        _ = -((jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ * jwAnnihilate h *
              ((jwAnnihilate h)ᴴ * (jwAnnihilate b)ᴴ) * jwAnnihilate q * jwAnnihilate a) := by
              rw [s1]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = (jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ *
              (jwAnnihilate h * (jwAnnihilate b)ᴴ) * (jwAnnihilate h)ᴴ *
              jwAnnihilate q * jwAnnihilate a := by
              rw [s2]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = -((jwAnnihilate a)ᴴ * ((jwAnnihilate q)ᴴ * (jwAnnihilate b)ᴴ) *
              jwAnnihilate h * (jwAnnihilate h)ᴴ * jwAnnihilate q * jwAnnihilate a) := by
              rw [s3]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = ((jwAnnihilate a)ᴴ * (jwAnnihilate b)ᴴ) * (jwAnnihilate q)ᴴ *
              jwAnnihilate h * (jwAnnihilate h)ᴴ * jwAnnihilate q * jwAnnihilate a := by
              rw [s4]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = -((jwAnnihilate b)ᴴ * (jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ *
              (jwAnnihilate h * (jwAnnihilate h)ᴴ) * jwAnnihilate q * jwAnnihilate a) := by
              rw [s5]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [hstep1, jwAnnihilate_mul_jwCreate h]
    have hnh_q : (1 - jwNumOp h) * jwAnnihilate q = jwAnnihilate q * (1 - jwNumOp h) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        jwNumOp_comm_jwAnnihilate_of_ne hqh.symm]
    have hnh_a : (1 - jwNumOp h) * jwAnnihilate a = jwAnnihilate a * (1 - jwNumOp h) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        jwNumOp_comm_jwAnnihilate_of_ne hah.symm]
    have hnq_a : jwNumOp q * jwAnnihilate a = jwAnnihilate a * jwNumOp q :=
      jwNumOp_comm_jwAnnihilate_of_ne haq.symm
    apply congrArg Neg.neg
    calc (jwAnnihilate b)ᴴ * (jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ * (1 - jwNumOp h) *
          jwAnnihilate q * jwAnnihilate a
        = (jwAnnihilate b)ᴴ * (jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ *
            ((1 - jwNumOp h) * jwAnnihilate q) * jwAnnihilate a := by
            simp only [Matrix.mul_assoc]
      _ = (jwAnnihilate b)ᴴ * (jwAnnihilate a)ᴴ * jwNumOp q *
            ((1 - jwNumOp h) * jwAnnihilate a) := by
            rw [hnh_q]; unfold jwNumOp; simp only [Matrix.mul_assoc]
      _ = (jwAnnihilate b)ᴴ * (jwAnnihilate a)ᴴ * (jwNumOp q * jwAnnihilate a) *
            (1 - jwNumOp h) := by
            rw [hnh_a]; simp only [Matrix.mul_assoc]
      _ = (jwAnnihilate b)ᴴ * jwNumOp a * jwNumOp q * (1 - jwNumOp h) := by
            rw [hnq_a]; unfold jwNumOp; simp only [Matrix.mul_assoc]
  -- Step 1: Exact 4-branch operator decomposition
  have hcomm_eq : comm =
      (1 / 4 : ℂ) • T0 + (1 / 4 : ℂ) • T1 - (1 / 4 : ℂ) • T2 - (1 / 4 : ℂ) • T3 := by
    have hinner :
        (1 - jwNumOp a) * (1 - jwNumOp q) * jwNumOp h +
          jwNumOp a * jwNumOp q * (1 - jwNumOp h) =
        (1 / 4 : ℂ) • (1 + jwZ a * jwZ q - jwZ a * jwZ h - jwZ q * jwZ h) := by
      rw [one_sub_jwNumOp_eq_half_add_jwZ a, one_sub_jwNumOp_eq_half_add_jwZ q,
        one_sub_jwNumOp_eq_half_add_jwZ h,
        jwNumOp_eq_half_sub_jwZ a, jwNumOp_eq_half_sub_jwZ q, jwNumOp_eq_half_sub_jwZ h]
      exact half_z_branch_identity (jwZ a) (jwZ q) (jwZ h)
    dsimp [comm, T0, T1, T2, T3]
    rw [hXA, hAX, sub_neg_eq_add]
    calc (jwAnnihilate b)ᴴ * (1 - jwNumOp a) * (1 - jwNumOp q) * jwNumOp h +
          (jwAnnihilate b)ᴴ * jwNumOp a * jwNumOp q * (1 - jwNumOp h)
        = (jwAnnihilate b)ᴴ * ((1 - jwNumOp a) * (1 - jwNumOp q) * jwNumOp h +
            jwNumOp a * jwNumOp q * (1 - jwNumOp h)) := by
            rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = (jwAnnihilate b)ᴴ *
            ((1 / 4 : ℂ) • (1 + jwZ a * jwZ q - jwZ a * jwZ h - jwZ q * jwZ h)) := by
            rw [hinner]
      _ = (1 / 4 : ℂ) • (jwAnnihilate b)ᴴ +
            (1 / 4 : ℂ) • ((jwAnnihilate b)ᴴ * jwZ a * jwZ q) -
            (1 / 4 : ℂ) • ((jwAnnihilate b)ᴴ * jwZ a * jwZ h) -
            (1 / 4 : ℂ) • ((jwAnnihilate b)ᴴ * jwZ q * jwZ h) := by
            rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
              smul_sub, smul_sub, smul_add]
            simp only [Matrix.mul_assoc]
  -- Helper for Hilbert-Schmidt traces of `(1 - n_b) * (jwZ r * jwZ s)` with `r, s, b` distinct
  have htr_zz : ∀ {r s : Fin N}, r ≠ b → s ≠ b → r ≠ s →
      ((1 - jwNumOp b) * jwZ r * jwZ s).trace = 0 := by
    intro r s hrb hsb hrs
    have hcomm_s : ((1 - jwNumOp b) * jwZ r) * jwAnnihilate s =
        jwAnnihilate s * ((1 - jwNumOp b) * jwZ r) := by
      have h1 : (1 - jwNumOp b) * jwAnnihilate s = jwAnnihilate s * (1 - jwNumOp b) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          jwNumOp_comm_jwAnnihilate_of_ne hsb.symm]
      rw [Matrix.mul_assoc, jwZ_comm_jwAnnihilate_of_ne hrs, ← Matrix.mul_assoc, h1,
        Matrix.mul_assoc]
    exact (trace_mul_jwNumOp_eq_half hcomm_s).2.2
  have hT_norm : ∀ {r s : Fin N}, r ≠ b → s ≠ b →
      (((jwAnnihilate b)ᴴ * jwZ r * jwZ s)ᴴ * ((jwAnnihilate b)ᴴ * jwZ r * jwZ s)).trace =
        (2 : ℂ) ^ N / 2 := by
    intro r s hrb hsb
    have h1 : ((jwAnnihilate b)ᴴ * jwZ r * jwZ s)ᴴ * ((jwAnnihilate b)ᴴ * jwZ r * jwZ s) =
        1 - jwNumOp b := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (jwZ_herm r).eq, (jwZ_herm s).eq]
      calc jwZ s * (jwZ r * jwAnnihilate b) * ((jwAnnihilate b)ᴴ * jwZ r * jwZ s)
          = jwZ s * jwZ r * (jwAnnihilate b * (jwAnnihilate b)ᴴ) * jwZ r * jwZ s := by
              simp only [Matrix.mul_assoc]
        _ = jwZ s * jwZ r * (1 - jwNumOp b) * jwZ r * jwZ s := by
              rw [jwAnnihilate_mul_jwCreate b]
        _ = jwZ s * (1 - jwNumOp b) * (jwZ r * jwZ r) * jwZ s := by
              have hcr : jwZ r * (1 - jwNumOp b) = (1 - jwNumOp b) * jwZ r := by
                rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
                  jwZ_comm_jwNumOp]
              rw [Matrix.mul_assoc (jwZ s) (jwZ r), hcr]; simp only [Matrix.mul_assoc]
        _ = (1 - jwNumOp b) * (jwZ s * jwZ s) := by
              rw [jwZ_sq, Matrix.mul_one]
              have hcs : jwZ s * (1 - jwNumOp b) = (1 - jwNumOp b) * jwZ s := by
                rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
                  jwZ_comm_jwNumOp]
              rw [hcs, Matrix.mul_assoc]
        _ = 1 - jwNumOp b := by rw [jwZ_sq, Matrix.mul_one]
    rw [h1, trace_one_sub_jwNumOp b]
  have hT0_T0 : (T0ᴴ * T0).trace = (2 : ℂ) ^ N / 2 := by
    dsimp [T0]
    rw [Matrix.conjTranspose_conjTranspose, jwAnnihilate_mul_jwCreate b, trace_one_sub_jwNumOp b]
  have hT1_T1 : (T1ᴴ * T1).trace = (2 : ℂ) ^ N / 2 := hT_norm hab hbq.symm
  have hT2_T2 : (T2ᴴ * T2).trace = (2 : ℂ) ^ N / 2 := hT_norm hab hbh.symm
  have hT3_T3 : (T3ᴴ * T3).trace = (2 : ℂ) ^ N / 2 := hT_norm hbq.symm hbh.symm
  -- Pairwise orthogonality
  have hT0_T1 : (T0ᴴ * T1).trace = 0 := by
    dsimp [T0, T1]
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      jwAnnihilate_mul_jwCreate b]
    exact htr_zz hab hbq.symm haq
  have hT0_T2 : (T0ᴴ * T2).trace = 0 := by
    dsimp [T0, T2]
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      jwAnnihilate_mul_jwCreate b]
    exact htr_zz hab hbh.symm hah
  have hT0_T3 : (T0ᴴ * T3).trace = 0 := by
    dsimp [T0, T3]
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      jwAnnihilate_mul_jwCreate b]
    exact htr_zz hbq.symm hbh.symm hqh
  have hcross : ∀ {r s u : Fin N}, r ≠ b → s ≠ b → u ≠ b → s ≠ u →
      (((jwAnnihilate b)ᴴ * jwZ r * jwZ s)ᴴ * ((jwAnnihilate b)ᴴ * jwZ r * jwZ u)).trace = 0 := by
    intro r s u hrb hsb hub hsu
    have h1 : ((jwAnnihilate b)ᴴ * jwZ r * jwZ s)ᴴ * ((jwAnnihilate b)ᴴ * jwZ r * jwZ u) =
        (1 - jwNumOp b) * jwZ s * jwZ u := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (jwZ_herm r).eq, (jwZ_herm s).eq]
      have hcr : jwZ r * (1 - jwNumOp b) = (1 - jwNumOp b) * jwZ r := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, jwZ_comm_jwNumOp]
      have hcs : jwZ s * (1 - jwNumOp b) = (1 - jwNumOp b) * jwZ s := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, jwZ_comm_jwNumOp]
      calc jwZ s * (jwZ r * jwAnnihilate b) * ((jwAnnihilate b)ᴴ * jwZ r * jwZ u)
          = jwZ s * (jwZ r * (jwAnnihilate b * (jwAnnihilate b)ᴴ)) * jwZ r * jwZ u := by
              simp only [Matrix.mul_assoc]
        _ = jwZ s * ((1 - jwNumOp b) * jwZ r) * jwZ r * jwZ u := by
              rw [jwAnnihilate_mul_jwCreate b, hcr]
        _ = (jwZ s * (1 - jwNumOp b)) * (jwZ r * jwZ r) * jwZ u := by
              simp only [Matrix.mul_assoc]
        _ = (1 - jwNumOp b) * jwZ s * jwZ u := by
              rw [jwZ_sq, Matrix.mul_one, hcs]
    rw [h1]
    exact htr_zz hsb hub hsu
  have hT1_T2 : (T1ᴴ * T2).trace = 0 := hcross hab hbq.symm hbh.symm hqh
  have hT1_T3 : (T1ᴴ * T3).trace = 0 := by
    have hT1_sw : T1 = (jwAnnihilate b)ᴴ * jwZ q * jwZ a := by
      dsimp [T1]; rw [Matrix.mul_assoc, jwZ_comm a q, ← Matrix.mul_assoc]
    rw [hT1_sw]
    exact hcross hbq.symm hab hbh.symm hah
  have hT2_T3 : (T2ᴴ * T3).trace = 0 := by
    have hT2_sw : T2 = (jwAnnihilate b)ᴴ * jwZ h * jwZ a := by
      dsimp [T2]; rw [Matrix.mul_assoc, jwZ_comm a h, ← Matrix.mul_assoc]
    have hT3_sw : T3 = (jwAnnihilate b)ᴴ * jwZ h * jwZ q := by
      dsimp [T3]; rw [Matrix.mul_assoc, jwZ_comm q h, ← Matrix.mul_assoc]
    rw [hT2_sw, hT3_sw]
    exact hcross hbh.symm hab hbq.symm haq
  -- Symmetric orthogonal pairs via conjTranspose
  have hsym_orth : ∀ {U V : Matrix (Fin N → Bool) (Fin N → Bool) ℂ},
      (Uᴴ * V).trace = 0 → (Vᴴ * U).trace = 0 := by
    intro U V h0
    have hc := congrArg star h0
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_zero] at hc
    exact hc
  have hT1_T0 := hsym_orth hT0_T1
  have hT2_T0 := hsym_orth hT0_T2
  have hT3_T0 := hsym_orth hT0_T3
  have hT2_T1 := hsym_orth hT1_T2
  have hT3_T1 := hsym_orth hT1_T3
  have hT3_T2 := hsym_orth hT2_T3
  -- Compute `(T0ᴴ * comm).trace`, `(T0ᴴ * R).trace`, `(commᴴ * comm).trace`, `(Rᴴ * R).trace`
  have hT0_comm : (T0ᴴ * comm).trace = (1 / 4 : ℂ) * ((2 : ℂ) ^ N / 2) := by
    rw [hcomm_eq]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      hT0_T0, hT0_T1, hT0_T2, hT0_T3]
    ring
  have hR_eq : R = (1 / 4 : ℂ) • T1 - (1 / 4 : ℂ) • T2 - (1 / 4 : ℂ) • T3 := by
    dsimp [R]
    rw [hcomm_eq]
    abel
  have hT0_R : (T0ᴴ * R).trace = 0 := by
    rw [hR_eq]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, hT0_T1, hT0_T2, hT0_T3]
    ring
  have hq4 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by norm_num
  have hRR : (Rᴴ * R).trace = (3 / 16 : ℂ) * ((2 : ℂ) ^ N / 2) := by
    rw [hR_eq]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hq4,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      hT1_T1, hT2_T2, hT3_T3, hT1_T2, hT1_T3, hT2_T1, hT2_T3, hT3_T1, hT3_T2]
    ring
  have hclean_sq : (((1 / 4 : ℂ) • T0)ᴴ * ((1 / 4 : ℂ) • T0)).trace =
      (1 / 16 : ℂ) * ((2 : ℂ) ^ N / 2) := by
    simp only [Matrix.conjTranspose_smul, hq4, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, hT0_T0]
    ring
  have hcomm_sq : (commᴴ * comm).trace = (1 / 4 : ℂ) * ((2 : ℂ) ^ N / 2) := by
    have hsplit : comm = (1 / 4 : ℂ) • T0 + R := by dsimp [R]; abel
    have hR_T0 : (Rᴴ * T0).trace = 0 := hsym_orth hT0_R
    rw [hsplit]
    simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    have hcr1 : (((1 / 4 : ℂ) • T0)ᴴ * R).trace = 0 := by
      simp only [Matrix.conjTranspose_smul, hq4, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, hT0_R, mul_zero]
    have hcr2 : (Rᴴ * ((1 / 4 : ℂ) • T0)).trace = 0 := by
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hR_T0, mul_zero]
    rw [hclean_sq, hRR, hcr1, hcr2]
    ring
  have hclean_frac :
      (((1 / 4 : ℂ) • T0)ᴴ * ((1 / 4 : ℂ) • T0)).trace = (1 / 4 : ℂ) * (commᴴ * comm).trace := by
    rw [hclean_sq, hcomm_sq]; ring
  have hR_frac : (Rᴴ * R).trace = (3 / 4 : ℂ) * (commᴴ * comm).trace := by
    rw [hRR, hcomm_sq]; ring
  -- Zero-energy property
  have hzero_energy : ∀ E : Fin N → ℝ,
      let H0 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := ∑ r : Fin N, (E r : ℂ) • jwNumOp r
      H0 * (jwZ a * jwZ q) = (jwZ a * jwZ q) * H0 ∧
      H0 * (jwZ a * jwZ h) = (jwZ a * jwZ h) * H0 ∧
      H0 * (jwZ q * jwZ h) = (jwZ q * jwZ h) * H0 := by
    intro E H0
    have hcomm_pair : ∀ u v : Fin N, H0 * (jwZ u * jwZ v) = (jwZ u * jwZ v) * H0 := by
      intro u v
      dsimp [H0]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul]
      have hcr : jwNumOp r * (jwZ u * jwZ v) = jwZ u * jwZ v * jwNumOp r := by
        rw [← Matrix.mul_assoc, ← jwZ_comm_jwNumOp u r, Matrix.mul_assoc,
          ← jwZ_comm_jwNumOp v r, ← Matrix.mul_assoc]
      rw [hcr]
    exact ⟨hcomm_pair a q, hcomm_pair a h, hcomm_pair q h⟩
  exact ⟨hcomm_eq, hT0_T1, hT0_T2, hT0_T3, hT1_T2, hT1_T3, hT2_T3,
    hT0_T0, hT1_T1, hT2_T2, hT3_T3, hcomm_sq, hT0_comm, hT0_R, hclean_frac, hR_frac,
    hzero_energy⟩

/-- **Exact 2-Body Liouville `Z`-Trail Orthogonality:**
    For 4 pairwise distinct modes `a, b, q1, q2 : Fin N`, with
    `Y := c_aᴴ c_b c_{q2}ᴴ c_{q1}`, `B := c_bᴴ c_{q1}ᴴ`, and `target := c_aᴴ c_{q2}ᴴ`:
    - `[Y, B] = (1/2) * target * (z_b + z_{q1})` (100% pure `Z`-trail, zero identity component),
    - `([Y, B]ᴴ * target).trace = 0` (exact Hilbert–Schmidt orthogonality). -/
theorem liouville_two_body_z_trail_orthogonal {a b q1 q2 : Fin N}
    (hab : a ≠ b) (haq1 : a ≠ q1) (haq2 : a ≠ q2)
    (hbq1 : b ≠ q1) (hbq2 : b ≠ q2) (hq12 : q1 ≠ q2) :
    let Y := (jwAnnihilate a)ᴴ * jwAnnihilate b * (jwAnnihilate q2)ᴴ * jwAnnihilate q1
    let B := (jwAnnihilate b)ᴴ * (jwAnnihilate q1)ᴴ
    let target := (jwAnnihilate a)ᴴ * (jwAnnihilate q2)ᴴ
    let M := Y * B - B * Y
    M = (1 / 2 : ℂ) • (target * (jwZ b + jwZ q1)) ∧
    (Mᴴ * target).trace = 0 := by
  intro Y B target M
  -- Compute `Y * B = target * (1 - n_b) * (1 - n_{q1})`
  have hYB : Y * B = target * (1 - jwNumOp b) * (1 - jwNumOp q1) := by
    dsimp [Y, B, target]
    have s1 : jwAnnihilate q1 * (jwAnnihilate b)ᴴ = -((jwAnnihilate b)ᴴ * jwAnnihilate q1) :=
      jwAnnihilate_create_anticomm hbq1.symm
    have s2 : (jwAnnihilate q2)ᴴ * (jwAnnihilate b)ᴴ = -((jwAnnihilate b)ᴴ * (jwAnnihilate q2)ᴴ) :=
      jwCreate_anticomm hbq2.symm
    have hnb_q2 : (1 - jwNumOp b) * (jwAnnihilate q2)ᴴ = (jwAnnihilate q2)ᴴ * (1 - jwNumOp b) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        jwNumOp_comm_jwCreate_of_ne hbq2]
    calc (jwAnnihilate a)ᴴ * jwAnnihilate b * (jwAnnihilate q2)ᴴ * jwAnnihilate q1 *
          ((jwAnnihilate b)ᴴ * (jwAnnihilate q1)ᴴ)
        = (jwAnnihilate a)ᴴ * jwAnnihilate b * (jwAnnihilate q2)ᴴ *
            (jwAnnihilate q1 * (jwAnnihilate b)ᴴ) * (jwAnnihilate q1)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = -((jwAnnihilate a)ᴴ * jwAnnihilate b * ((jwAnnihilate q2)ᴴ * (jwAnnihilate b)ᴴ) *
            jwAnnihilate q1 * (jwAnnihilate q1)ᴴ) := by
            rw [s1]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = (jwAnnihilate a)ᴴ * (jwAnnihilate b * (jwAnnihilate b)ᴴ) * (jwAnnihilate q2)ᴴ *
            (jwAnnihilate q1 * (jwAnnihilate q1)ᴴ) := by
            rw [s2]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = (jwAnnihilate a)ᴴ * ((1 - jwNumOp b) * (jwAnnihilate q2)ᴴ) * (1 - jwNumOp q1) := by
            rw [jwAnnihilate_mul_jwCreate b, jwAnnihilate_mul_jwCreate q1]
            simp only [Matrix.mul_assoc]
      _ = (jwAnnihilate a)ᴴ * (jwAnnihilate q2)ᴴ * (1 - jwNumOp b) * (1 - jwNumOp q1) := by
            rw [hnb_q2]; simp only [Matrix.mul_assoc]
  -- Compute `B * Y = target * n_b * n_{q1}`
  have hBY : B * Y = target * jwNumOp b * jwNumOp q1 := by
    dsimp [Y, B, target]
    have s1 : (jwAnnihilate q1)ᴴ * (jwAnnihilate a)ᴴ = -((jwAnnihilate a)ᴴ * (jwAnnihilate q1)ᴴ) :=
      jwCreate_anticomm haq1.symm
    have s2 : (jwAnnihilate b)ᴴ * (jwAnnihilate a)ᴴ = -((jwAnnihilate a)ᴴ * (jwAnnihilate b)ᴴ) :=
      jwCreate_anticomm hab.symm
    have s3 : jwAnnihilate b * (jwAnnihilate q2)ᴴ = -((jwAnnihilate q2)ᴴ * jwAnnihilate b) :=
      jwAnnihilate_create_anticomm hbq2
    have s4 : (jwAnnihilate q1)ᴴ * (jwAnnihilate q2)ᴴ = -((jwAnnihilate q2)ᴴ * (jwAnnihilate q1)ᴴ) :=
      jwCreate_anticomm hq12
    have s5 : (jwAnnihilate b)ᴴ * (jwAnnihilate q2)ᴴ = -((jwAnnihilate q2)ᴴ * (jwAnnihilate b)ᴴ) :=
      jwCreate_anticomm hbq2
    have s6 : (jwAnnihilate q1)ᴴ * jwAnnihilate b = -(jwAnnihilate b * (jwAnnihilate q1)ᴴ) :=
      jwCreate_annihilate_anticomm hbq1.symm
    calc (jwAnnihilate b)ᴴ * (jwAnnihilate q1)ᴴ *
          ((jwAnnihilate a)ᴴ * jwAnnihilate b * (jwAnnihilate q2)ᴴ * jwAnnihilate q1)
        = (jwAnnihilate b)ᴴ * ((jwAnnihilate q1)ᴴ * (jwAnnihilate a)ᴴ) *
            jwAnnihilate b * (jwAnnihilate q2)ᴴ * jwAnnihilate q1 := by
            simp only [Matrix.mul_assoc]
      _ = -(((jwAnnihilate b)ᴴ * (jwAnnihilate a)ᴴ) * (jwAnnihilate q1)ᴴ *
            jwAnnihilate b * (jwAnnihilate q2)ᴴ * jwAnnihilate q1) := by
            rw [s1]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = (jwAnnihilate a)ᴴ * (jwAnnihilate b)ᴴ * (jwAnnihilate q1)ᴴ *
            (jwAnnihilate b * (jwAnnihilate q2)ᴴ) * jwAnnihilate q1 := by
            rw [s2]; simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -((jwAnnihilate a)ᴴ * (jwAnnihilate b)ᴴ * ((jwAnnihilate q1)ᴴ * (jwAnnihilate q2)ᴴ) *
            jwAnnihilate b * jwAnnihilate q1) := by
            rw [s3]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = (jwAnnihilate a)ᴴ * ((jwAnnihilate b)ᴴ * (jwAnnihilate q2)ᴴ) *
            (jwAnnihilate q1)ᴴ * jwAnnihilate b * jwAnnihilate q1 := by
            rw [s4]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -((jwAnnihilate a)ᴴ * (jwAnnihilate q2)ᴴ * (jwAnnihilate b)ᴴ *
            ((jwAnnihilate q1)ᴴ * jwAnnihilate b) * jwAnnihilate q1) := by
            rw [s5]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = (jwAnnihilate a)ᴴ * (jwAnnihilate q2)ᴴ * jwNumOp b * jwNumOp q1 := by
            rw [s6]; unfold jwNumOp
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  -- Exact commutator formula: `M = (1/2) • (target * (z_b + z_{q1}))`
  have hM_eq : M = (1 / 2 : ℂ) • (target * (jwZ b + jwZ q1)) := by
    have hdiff : (1 - jwNumOp b) * (1 - jwNumOp q1) - jwNumOp b * jwNumOp q1 =
        (1 / 2 : ℂ) • (jwZ b + jwZ q1) := by
      unfold jwZ
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      ext i j; simp; ring
    dsimp [M]
    rw [hYB, hBY]
    calc target * (1 - jwNumOp b) * (1 - jwNumOp q1) - target * jwNumOp b * jwNumOp q1
        = target * ((1 - jwNumOp b) * (1 - jwNumOp q1)) - target * (jwNumOp b * jwNumOp q1) := by
            simp only [Matrix.mul_assoc]
      _ = target * ((1 - jwNumOp b) * (1 - jwNumOp q1) - jwNumOp b * jwNumOp q1) :=
            (Matrix.mul_sub _ _ _).symm
      _ = target * ((1 / 2 : ℂ) • (jwZ b + jwZ q1)) := by rw [hdiff]
      _ = (1 / 2 : ℂ) • (target * (jwZ b + jwZ q1)) := Matrix.mul_smul _ _ _
  -- Hilbert–Schmidt orthogonality: `(Mᴴ * target).trace = 0`
  have ht_dag_t : targetᴴ * target = (1 - jwNumOp a) * (1 - jwNumOp q2) := by
    dsimp [target]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    have hna_q2 : jwAnnihilate q2 * (1 - jwNumOp a) = (1 - jwNumOp a) * jwAnnihilate q2 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        jwNumOp_comm_jwAnnihilate_of_ne haq2]
    calc jwAnnihilate q2 * jwAnnihilate a * ((jwAnnihilate a)ᴴ * (jwAnnihilate q2)ᴴ)
        = jwAnnihilate q2 * (jwAnnihilate a * (jwAnnihilate a)ᴴ) * (jwAnnihilate q2)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (jwAnnihilate q2 * (1 - jwNumOp a)) * (jwAnnihilate q2)ᴴ := by
            rw [jwAnnihilate_mul_jwCreate a]
      _ = (1 - jwNumOp a) * (jwAnnihilate q2 * (jwAnnihilate q2)ᴴ) := by
            rw [hna_q2, Matrix.mul_assoc]
      _ = (1 - jwNumOp a) * (1 - jwNumOp q2) := by rw [jwAnnihilate_mul_jwCreate q2]
  have htr_z : ∀ {r : Fin N}, r ≠ a → r ≠ q2 →
      ((1 - jwNumOp a) * (1 - jwNumOp q2) * jwZ r).trace = 0 := by
    intro r hra hrq2
    have hcomm_r : ((1 - jwNumOp a) * (1 - jwNumOp q2)) * jwAnnihilate r =
        jwAnnihilate r * ((1 - jwNumOp a) * (1 - jwNumOp q2)) := by
      have h1 : (1 - jwNumOp a) * jwAnnihilate r = jwAnnihilate r * (1 - jwNumOp a) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          jwNumOp_comm_jwAnnihilate_of_ne hra.symm]
      have h2 : (1 - jwNumOp q2) * jwAnnihilate r = jwAnnihilate r * (1 - jwNumOp q2) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          jwNumOp_comm_jwAnnihilate_of_ne hrq2.symm]
      rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    exact (trace_mul_jwNumOp_eq_half hcomm_r).2.2
  have horth : (Mᴴ * target).trace = 0 := by
    have hq2 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hM_eq, Matrix.conjTranspose_smul, hq2, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_add, (jwZ_herm b).eq, (jwZ_herm q1).eq,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc, ht_dag_t, Matrix.trace_mul_comm (jwZ b + jwZ q1),
      Matrix.mul_add, Matrix.trace_add,
      htr_z hab.symm hbq2, htr_z haq1.symm hq12]
    ring
  exact ⟨hM_eq, horth⟩

end JordanWignerAlgebra

/-! ## Concrete Witnesses -/

section ConcreteWitnesses

/-- Concrete witness for Item 1 at `y = 0`: `1 - exp (-1) ≥ 1 / 2`. -/
theorem lorentzian_exp_ratio_witness_zero :
    1 - Real.exp (-1) ≥ (1 / 2 : ℝ) := by
  have h := lorentzian_exp_ratio_ge (y := 0) le_rfl (by norm_num)
  simpa using h

/-- Concrete witness for Item 2 (Dirichlet sine `n = 1`, `L = 1`, `c = 1`):
    `∫_0^1 (√2 sin(π u))² du = 1` and `∫_0^1 (π √2 cos(π u))² du = π²`. -/
theorem dirichlet_sine_witness_n1 :
    (∫ u in (0 : ℝ)..1, (dirichletSine 1 0 u) ^ 2 = 1) ∧
    (∫ u in (0 : ℝ)..1, (dirichletSineDeriv 1 0 u) ^ 2 = Real.pi ^ 2) := by
  have h := dirichlet_sine_orthonormal_and_H1_bound (L := 1) one_pos (n := 1) (fun _ => 1)
  rcases h with ⟨_, h1, h2, _⟩
  refine ⟨?_, ?_⟩
  · simpa using h1
  · simpa using h2

/-- Concrete witness for Item 3 (`c = 1, Dt = 10, ε = 1/10, S_r = 0`). -/
theorem if_mps_poly_bond_dim_witness :
    let α := (1 : ℝ) / Real.log 10
    let r := ifMpsOptimalR α (1 / 10)
    let A := Real.pi ^ 2 / 12 + Real.pi / (2 * Real.sqrt 3)
    let B := Real.pi / (2 * Real.sqrt 3)
    0 < r ∧ r < 1 ∧
    Real.exp ((2 * r / (1 - r)) * Real.log 10) ≤ (10 : ℝ) ^ A * (10 : ℝ) ^ B := by
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hα : 0 < (1 : ℝ) / Real.log 10 := div_pos one_pos hlog
  have hLε : 0 < Real.log (1 / (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
  have hr_pos : 0 < ifMpsOptimalR ((1 : ℝ) / Real.log 10) (1 / 10) := by
    unfold ifMpsOptimalR
    have : 0 < Real.sqrt (48 * ((1 : ℝ) / Real.log 10) * Real.log (1 / (1 / 10))) / Real.pi :=
      div_pos (Real.sqrt_pos.mpr (by positivity)) Real.pi_pos
    exact inv_pos.mpr (by linarith)
  have hSr : (0 : ℝ) ≤ (Real.pi ^ 2 / (24 * ((1 : ℝ) / Real.log 10))) *
      (1 + 1 / ifMpsOptimalR ((1 : ℝ) / Real.log 10) (1 / 10)) := by positivity
  have h := if_mps_poly_bond_dim (c := 1) (Dt := 10) (ε := 1 / 10) (S_r := 0)
    one_pos (by norm_num) (by norm_num) (by norm_num) hSr
  rcases h with ⟨hr0, hr1, _, hexp⟩
  refine ⟨hr0, hr1, ?_⟩
  have h10 : (1 : ℝ) / (1 / 10 : ℝ) = 10 := by norm_num
  simpa [h10] using hexp

/-- Concrete witness for Item 4 (`D = 8, t = 1, c1 = 1, c2 = 2`):
    `∀ lam > 0, 8 * lam^4 + 2 * lam^(-2) ≥ 6`, attained at `lam = (1/8)^(1/6)`. -/
theorem grassmann_rescaling_witness :
    (∀ lam : ℝ, 0 < lam → 8 * lam ^ 4 + 2 * lam ^ (-2 : ℝ) ≥ 6) ∧
    (8 * ((1 / 8 : ℝ) ^ ((1 : ℝ) / 6)) ^ 4 + 2 * ((1 / 8 : ℝ) ^ ((1 : ℝ) / 6)) ^ (-2 : ℝ) = 6) := by
  have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    have h8eq : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hval : (3 / 2 : ℝ) * (2 * 1 * (2 : ℝ) ^ 2) ^ ((1 : ℝ) / 3) * (8 : ℝ) ^ ((1 : ℝ) / 3) * 1 = 6 := by
    have h2 : (2 * 1 * (2 : ℝ) ^ 2) = 8 := by norm_num
    rw [h2, h8]
    norm_num
  constructor
  · intro lam hlam
    have h := grassmann_rescaling_lower_bound (D := 8) (t := 1) (c1 := 1) (c2 := 2)
      (by norm_num) one_pos one_pos (by norm_num) lam hlam
    rw [hval] at h
    linarith
  · have ht := (grassmann_rescaling_tight (D := 8) (t := 1) (c1 := 1) (c2 := 2)
      (by norm_num) one_pos (by norm_num)).2
    have hfrac : (2 : ℝ) / (2 * 1 * 8) = 1 / 8 := by norm_num
    rw [hfrac, hval] at ht
    linarith

/-- Concrete 4-mode witness instantiating `liouville_z_trail_branching` on `Fin 4`
    (modes `0, 1, 2, 3`, Fock dimension `2^4 = 16`). -/
theorem liouville_z_trail_branching_witness_fin4 :
    let a : Fin 4 := 0
    let b : Fin 4 := 1
    let q : Fin 4 := 2
    let h : Fin 4 := 3
    let X := (jwAnnihilate a)ᴴ * jwAnnihilate b * (jwAnnihilate q)ᴴ * jwAnnihilate h
    let A := (jwAnnihilate a)ᴴ * (jwAnnihilate q)ᴴ * jwAnnihilate h
    let comm := Xᴴ * A - A * Xᴴ
    let T0 := (jwAnnihilate b)ᴴ
    (commᴴ * comm).trace = (2 : ℂ) ∧
    (T0ᴴ * comm).trace = (2 : ℂ) ∧
    (((1 / 4 : ℂ) • T0)ᴴ * ((1 / 4 : ℂ) • T0)).trace = (1 / 4 : ℂ) * (commᴴ * comm).trace := by
  have h4 := liouville_z_trail_branching (N := 4)
    (a := 0) (b := 1) (q := 2) (h := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases h4 with ⟨_, _, _, _, _, _, _, _, _, _, _, hcsq, ht0c, _, hclean, _, _⟩
  refine ⟨?_, ?_, hclean⟩
  · exact hcsq.trans (by norm_num)
  · exact ht0c.trans (by norm_num)

/-- Concrete 4-mode witness instantiating `liouville_two_body_z_trail_orthogonal` on `Fin 4`. -/
theorem liouville_two_body_orthogonal_witness_fin4 :
    let Y := (jwAnnihilate (0 : Fin 4))ᴴ * jwAnnihilate 1 * (jwAnnihilate 3)ᴴ * jwAnnihilate 2
    let B := (jwAnnihilate (1 : Fin 4))ᴴ * (jwAnnihilate 2)ᴴ
    let target := (jwAnnihilate (0 : Fin 4))ᴴ * (jwAnnihilate 3)ᴴ
    ((Y * B - B * Y)ᴴ * target).trace = 0 :=
  (liouville_two_body_z_trail_orthogonal (N := 4)
    (a := 0) (b := 1) (q1 := 2) (q2 := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2

/-- Concrete 2-mode witness instantiating `beta_zero_one_sided_green_identity` on `Fin 2`
    with `q₀ = 0`, `H_quad = jwNumOp 1`, `H_gate = jwNumOp 1`. -/
theorem beta_zero_one_sided_green_witness_fin2 (t : ℝ) :
    let n₀ := (jwAnnihilate (0 : Fin 2))ᴴ * jwAnnihilate 0
    let H_quad := jwNumOp (1 : Fin 2)
    let H_gate := jwNumOp (1 : Fin 2)
    let H := H_quad + n₀ * H_gate
    ((fockEvol H t)ᴴ * jwAnnihilate 0 * fockEvol H t * (jwAnnihilate 0)ᴴ).trace / (2 : ℂ) ^ 2 =
      (1 / 2 : ℂ) * ((fockEvol H_quad t)ᴴ * fockEvol (H_quad + H_gate) t).trace / (2 : ℂ) ^ 2 :=
  (beta_zero_one_sided_green_identity (N := 2) 0 (jwNumOp 1) (jwNumOp 1)
    (jwNumOp_herm 1) (jwNumOp_herm 1)
    (jwNumOp_comm_jwAnnihilate_of_ne (by decide))
    (jwNumOp_comm_jwAnnihilate_of_ne (by decide))).2.2.2 t

end ConcreteWitnesses

end ImpurityComplexity
