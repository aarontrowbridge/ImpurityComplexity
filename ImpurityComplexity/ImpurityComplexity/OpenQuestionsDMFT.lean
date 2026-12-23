import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

/-!
# Open Question 3: DMFT Beyond the Contractive Regime

This file formalizes five core results for Open Question 3 on dynamical mean-field theory (DMFT)
beyond the contractive regime:

1. **Counterexample A**: Instant failure of uniform sectoriality at `U = 0`, `r = 2` for a
   semicircle initial bath with `t₀ < t_* / √2`, producing an exact isolated real-axis pole
   `ω_pole = t_*^2 / √(t_*^2 - t₀^2) > 2 t₀` with positive Dirac delta weight
   `W_δ = t_*^2 * (c₁ - 2) / (2 * (c₁ - 1)) > 0` (`c₁ = t_*^2 / t₀^2`).
2. **Counterexample B**: Exact Chebyshev continued-fraction closed form for the `U = 0` DMFT
   iterates `Δ_iter`, exact exponential pole equation for an analytic Lorentzian bath
   `Δ₀(z) = t_*^2 / (z + i γ)`, uniform `O(1/r)` pinching of `|Im θ|` for `γ < t_*`, and
   unconditional existence of a pole `z` with `0 < -Im z ≤ γ / (r + 1)` for all `γ > 0`.
3. **Friedel-pinned Kondo pole**: Uniform lower bound on `‖ω^2 + T_K^2‖` and uniform upper bound
   `‖T_K^2 / (ω^2 + T_K^2)‖ ≤ √((1 + σ^2) / (1 - σ^2))` across the sectorial wedge
   `|Im ω| ≤ σ |Re ω|` (`0 < σ < 1`) as `T_K → 0^+`.
4. **`U = 0` Matsubara contraction**: Exact fixed-point identity and `t`-independent strict
   contraction bound at every finite temperature `β > 0`.
5. **Global `β = 0` quench contraction**: Exact Gaussian–Bielecki integral identity, strict
   `1/2`-contraction (in fact `1/4`-contraction at `α = 2 C`) for all `t > 0`, and exact
   unweighted conversion bound `exp(2 C t^2)`.
-/

namespace ImpurityComplexity

set_option autoImplicit false

open Complex Real Polynomial MeasureTheory

/-! ## Section 1: Counterexample A (Instant failure of uniform sectoriality at `U = 0`, `r = 2`) -/

/-- Semicircle self-energy on `ℝ \ [-2 t₀, 2 t₀]`. -/
noncomputable def Δ0 (t₀ ω : ℝ) : ℝ :=
  (ω - Real.sign ω * Real.sqrt (ω ^ 2 - 4 * t₀ ^ 2)) / 2

/-- First `U = 0` DMFT iterate `Δ₁(ω) = (t_*^2 / t₀^2) * Δ₀(ω)` outside `[-2 t₀, 2 t₀]`. -/
noncomputable def Δ1 (tStar t₀ ω : ℝ) : ℝ :=
  (tStar ^ 2 / t₀ ^ 2) * Δ0 t₀ ω

/-- Isolated real-axis pole location `ω_pole = t_*^2 / √(t_*^2 - t₀^2)`. -/
noncomputable def ωPole (tStar t₀ : ℝ) : ℝ :=
  tStar ^ 2 / Real.sqrt (tStar ^ 2 - t₀ ^ 2)

/-- Outside `[-2 t₀, 2 t₀]`, `Δ₀` satisfies the semicircle quadratic equation
`Δ₀(ω) * (ω - Δ₀(ω)) = t₀^2`. -/
theorem semicircle_quadratic_eq {t₀ ω : ℝ} (ht₀ : 0 < t₀) (hω : 2 * t₀ < |ω|) :
    Δ0 t₀ ω * (ω - Δ0 t₀ ω) = t₀ ^ 2 := by
  have hω_ne : ω ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hω
    linarith
  have hsign_sq : (Real.sign ω) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hω_ne with hneg | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  have hrad : 0 ≤ ω ^ 2 - 4 * t₀ ^ 2 := by
    have h1 : (2 * t₀) ^ 2 < |ω| ^ 2 := sq_lt_sq' (by linarith) hω
    rw [sq_abs] at h1
    linarith
  have hsqrt_sq : (Real.sqrt (ω ^ 2 - 4 * t₀ ^ 2)) ^ 2 = ω ^ 2 - 4 * t₀ ^ 2 :=
    Real.sq_sqrt hrad
  unfold Δ0
  calc
    (ω - Real.sign ω * Real.sqrt (ω ^ 2 - 4 * t₀ ^ 2)) / 2 *
        (ω - (ω - Real.sign ω * Real.sqrt (ω ^ 2 - 4 * t₀ ^ 2)) / 2)
      = (ω ^ 2 - (Real.sign ω) ^ 2 * (Real.sqrt (ω ^ 2 - 4 * t₀ ^ 2)) ^ 2) / 4 := by ring
    _ = (ω ^ 2 - 1 * (ω ^ 2 - 4 * t₀ ^ 2)) / 4 := by rw [hsign_sq, hsqrt_sq]
    _ = t₀ ^ 2 := by ring

/-- For `|ω| > 2 t₀`, `ω - Δ₀(ω) ≠ 0` and `t_*^2 / (ω - Δ₀(ω)) = Δ₁(ω)`. -/
theorem semicircle_denom_ne_zero_and_Δ1_eq {tStar t₀ ω : ℝ} (ht₀ : 0 < t₀) (hω : 2 * t₀ < |ω|) :
    ω - Δ0 t₀ ω ≠ 0 ∧ tStar ^ 2 / (ω - Δ0 t₀ ω) = Δ1 tStar t₀ ω := by
  have hquad := semicircle_quadratic_eq ht₀ hω
  have ht₀_sq : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 ht₀.ne'
  have hden : ω - Δ0 t₀ ω ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hquad
    exact ht₀_sq hquad.symm
  refine ⟨hden, ?_⟩
  unfold Δ1
  rw [div_eq_iff hden]
  calc
    tStar ^ 2 = tStar ^ 2 / t₀ ^ 2 * t₀ ^ 2 := by field_simp
    _ = tStar ^ 2 / t₀ ^ 2 * (Δ0 t₀ ω * (ω - Δ0 t₀ ω)) := by rw [hquad]
    _ = tStar ^ 2 / t₀ ^ 2 * Δ0 t₀ ω * (ω - Δ0 t₀ ω) := by ring

private lemma counterexampleA_params {tStar t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ < tStar / Real.sqrt 2) :
    0 < tStar ∧ 2 * t₀ ^ 2 < tStar ^ 2 ∧ 0 < tStar ^ 2 - t₀ ^ 2 := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have htStar : 0 < tStar := by
    have h1 : 0 < tStar / Real.sqrt 2 := lt_trans ht₀ ht
    exact (div_pos_iff_of_pos_right hsq2).mp h1
  have hmul : t₀ * Real.sqrt 2 < tStar := (lt_div_iff₀ hsq2).mp ht
  have hsq : (t₀ * Real.sqrt 2) ^ 2 < tStar ^ 2 :=
    sq_lt_sq' (by nlinarith) hmul
  have h2 : 2 * t₀ ^ 2 < tStar ^ 2 := by
    have : (t₀ * Real.sqrt 2) ^ 2 = 2 * t₀ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    linarith
  exact ⟨htStar, h2, by nlinarith⟩

/-- Helper: exact evaluation of `√(ω_pole^2 - 4 t₀^2)` for `t₀ < t_* / √2`. -/
private lemma sqrt_ωPole_sq_sub {tStar t₀ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ < tStar / Real.sqrt 2) :
    Real.sqrt ((ωPole tStar t₀) ^ 2 - 4 * t₀ ^ 2) =
      (tStar ^ 2 - 2 * t₀ ^ 2) / Real.sqrt (tStar ^ 2 - t₀ ^ 2) := by
  obtain ⟨_, h2, hdiff⟩ := counterexampleA_params ht₀ ht
  have hrad_pos : 0 < Real.sqrt (tStar ^ 2 - t₀ ^ 2) := Real.sqrt_pos.mpr hdiff
  have hrad_sq : (Real.sqrt (tStar ^ 2 - t₀ ^ 2)) ^ 2 = tStar ^ 2 - t₀ ^ 2 :=
    Real.sq_sqrt hdiff.le
  have hident :
      (ωPole tStar t₀) ^ 2 - 4 * t₀ ^ 2 =
        ((tStar ^ 2 - 2 * t₀ ^ 2) / Real.sqrt (tStar ^ 2 - t₀ ^ 2)) ^ 2 := by
    unfold ωPole
    rw [div_pow, div_pow, hrad_sq]
    field_simp [hdiff.ne']
    ring
  rw [hident, Real.sqrt_sq (div_nonneg (by linarith) hrad_pos.le)]

/-- Counterexample A (pole location and exact zero):
For `0 < t₀ < t_* / √2`, `ω_pole > 2 t₀` and `ω_pole - Δ₁(ω_pole) = 0`. -/
theorem counterexampleA_pole_location_and_zero {tStar t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ < tStar / Real.sqrt 2) :
    2 * t₀ < ωPole tStar t₀ ∧ ωPole tStar t₀ - Δ1 tStar t₀ (ωPole tStar t₀) = 0 := by
  obtain ⟨htStar, h2, hdiff⟩ := counterexampleA_params ht₀ ht
  have hrad_pos : 0 < Real.sqrt (tStar ^ 2 - t₀ ^ 2) := Real.sqrt_pos.mpr hdiff
  have hrad_sq : (Real.sqrt (tStar ^ 2 - t₀ ^ 2)) ^ 2 = tStar ^ 2 - t₀ ^ 2 :=
    Real.sq_sqrt hdiff.le
  have hω_pos : 0 < ωPole tStar t₀ := div_pos (sq_pos_of_pos htStar) hrad_pos
  have hgt : 2 * t₀ < ωPole tStar t₀ := by
    have hsq_gt : (2 * t₀) ^ 2 < (ωPole tStar t₀) ^ 2 := by
      unfold ωPole
      rw [div_pow, hrad_sq, lt_div_iff₀ hdiff]
      nlinarith [sq_pos_of_pos (sub_pos.mpr h2)]
    nlinarith
  refine ⟨hgt, ?_⟩
  have hsign : Real.sign (ωPole tStar t₀) = 1 := Real.sign_of_pos hω_pos
  have hsqrt := sqrt_ωPole_sq_sub ht₀ ht
  have hΔ0 : Δ0 t₀ (ωPole tStar t₀) = t₀ ^ 2 / Real.sqrt (tStar ^ 2 - t₀ ^ 2) := by
    unfold Δ0
    rw [hsign, one_mul, hsqrt]
    unfold ωPole
    ring
  unfold Δ1
  rw [hΔ0]
  unfold ωPole
  field_simp [ht₀.ne', hrad_pos.ne']
  ring

/-- Counterexample A (exact derivative and positive Dirac delta pole weight):
For `0 < t₀ < t_* / √2` with `c₁ := t_*^2 / t₀^2 > 2`,
`deriv (fun ω => ω - Δ₁(ω)) ω_pole = 2 * (c₁ - 1) / (c₁ - 2)`,
and the delta-function weight `W_δ = t_*^2 / deriv(...) = t_*^2 * (c₁ - 2) / (2 * (c₁ - 1)) > 0`. -/
theorem counterexampleA_deriv_and_weight {tStar t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ < tStar / Real.sqrt 2) :
    let c₁ := tStar ^ 2 / t₀ ^ 2
    2 < c₁ ∧
    HasDerivAt (fun ω => ω - Δ1 tStar t₀ ω) (2 * (c₁ - 1) / (c₁ - 2)) (ωPole tStar t₀) ∧
    deriv (fun ω => ω - Δ1 tStar t₀ ω) (ωPole tStar t₀) = 2 * (c₁ - 1) / (c₁ - 2) ∧
    tStar ^ 2 / deriv (fun ω => ω - Δ1 tStar t₀ ω) (ωPole tStar t₀) =
      tStar ^ 2 * (c₁ - 2) / (2 * (c₁ - 1)) ∧
    0 < tStar ^ 2 * (c₁ - 2) / (2 * (c₁ - 1)) := by
  intro c₁
  obtain ⟨htStar, h2, hdiff⟩ := counterexampleA_params ht₀ ht
  have ht₀_sq_pos : 0 < t₀ ^ 2 := sq_pos_of_pos ht₀
  have hc₁ : 2 < c₁ := by
    change 2 < tStar ^ 2 / t₀ ^ 2
    rw [lt_div_iff₀ ht₀_sq_pos]
    linarith
  have hgt : 2 * t₀ < ωPole tStar t₀ := (counterexampleA_pole_location_and_zero ht₀ ht).1
  have hrad_pos : 0 < Real.sqrt (tStar ^ 2 - t₀ ^ 2) := Real.sqrt_pos.mpr hdiff
  have hrad_sq : (Real.sqrt (tStar ^ 2 - t₀ ^ 2)) ^ 2 = tStar ^ 2 - t₀ ^ 2 :=
    Real.sq_sqrt hdiff.le
  have hsqrt := sqrt_ωPole_sq_sub ht₀ ht
  have harg_pos : 0 < (ωPole tStar t₀) ^ 2 - 4 * t₀ ^ 2 := by
    have : (2 * t₀) ^ 2 < (ωPole tStar t₀) ^ 2 := sq_lt_sq' (by linarith) hgt
    linarith
  -- Smooth local surrogate on `(2 * t₀, ∞)` where `Real.sign ω = 1`
  let g : ℝ → ℝ := fun ω => ω - c₁ * ((ω - Real.sqrt (ω ^ 2 - 4 * t₀ ^ 2)) / 2)
  have heq : (fun ω => ω - Δ1 tStar t₀ ω) =ᶠ[nhds (ωPole tStar t₀)] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with ω hω
    have hω_gt : 2 * t₀ < ω := Set.mem_Ioi.mp hω
    have hω_pos : 0 < ω := by linarith
    simp only [g, Δ1, Δ0, c₁, Real.sign_of_pos hω_pos, one_mul]
  have hinner : HasDerivAt (fun ω : ℝ => ω ^ 2 - 4 * t₀ ^ 2) (2 * ωPole tStar t₀) (ωPole tStar t₀) := by
    simpa using ((hasDerivAt_pow 2 (ωPole tStar t₀)).sub_const (4 * t₀ ^ 2))
  have hsqrt_deriv :
      HasDerivAt (fun ω : ℝ => Real.sqrt (ω ^ 2 - 4 * t₀ ^ 2))
        ((2 * ωPole tStar t₀) / (2 * Real.sqrt ((ωPole tStar t₀) ^ 2 - 4 * t₀ ^ 2)))
        (ωPole tStar t₀) :=
    hinner.sqrt harg_pos.ne'
  have hg_deriv :
      HasDerivAt g
        (1 - c₁ * ((1 - (2 * ωPole tStar t₀) /
          (2 * Real.sqrt ((ωPole tStar t₀) ^ 2 - 4 * t₀ ^ 2))) / 2))
        (ωPole tStar t₀) :=
    (hasDerivAt_id (ωPole tStar t₀)).sub
      ((((hasDerivAt_id (ωPole tStar t₀)).sub hsqrt_deriv).div_const 2).const_mul c₁)
  have hval :
      1 - c₁ * ((1 - (2 * ωPole tStar t₀) /
        (2 * Real.sqrt ((ωPole tStar t₀) ^ 2 - 4 * t₀ ^ 2))) / 2) =
        2 * (c₁ - 1) / (c₁ - 2) := by
    rw [hsqrt]
    have hnum_pos : 0 < tStar ^ 2 - 2 * t₀ ^ 2 := by linarith
    have hratio :
        (2 * ωPole tStar t₀) / (2 * ((tStar ^ 2 - 2 * t₀ ^ 2) / Real.sqrt (tStar ^ 2 - t₀ ^ 2))) =
          c₁ / (c₁ - 2) := by
      unfold ωPole
      change (2 * (tStar ^ 2 / Real.sqrt (tStar ^ 2 - t₀ ^ 2))) /
          (2 * ((tStar ^ 2 - 2 * t₀ ^ 2) / Real.sqrt (tStar ^ 2 - t₀ ^ 2))) =
        (tStar ^ 2 / t₀ ^ 2) / (tStar ^ 2 / t₀ ^ 2 - 2)
      field_simp [hrad_pos.ne', hnum_pos.ne', ht₀.ne']
    rw [hratio]
    have hc₁_ne : c₁ - 2 ≠ 0 := by linarith
    field_simp [hc₁_ne]
    ring
  rw [hval] at hg_deriv
  have hf_deriv :
      HasDerivAt (fun ω => ω - Δ1 tStar t₀ ω) (2 * (c₁ - 1) / (c₁ - 2)) (ωPole tStar t₀) :=
    hg_deriv.congr_of_eventuallyEq heq
  have hderiv_eq : deriv (fun ω => ω - Δ1 tStar t₀ ω) (ωPole tStar t₀) = 2 * (c₁ - 1) / (c₁ - 2) :=
    hf_deriv.deriv
  refine ⟨hc₁, hf_deriv, hderiv_eq, ?_, ?_⟩
  · rw [hderiv_eq]
    have hc1 : c₁ - 1 ≠ 0 := by linarith
    have hc2 : c₁ - 2 ≠ 0 := by linarith
    field_simp [hc1, hc2]
  · have hc1_pos : 0 < c₁ - 1 := by linarith
    have hc2_pos : 0 < c₁ - 2 := by linarith
    positivity

/-! ## Section 2: Counterexample B (Chebyshev recurrence & pole pinching at distance `Θ(1/r)`) -/

/-- `U = 0` DMFT continued-fraction iteration `Δ_{r+1}(z) = t_*^2 / (z - Δ_r(z))`. -/
noncomputable def Δ_iter (tStar : ℝ) (Δ₀ : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, z => Δ₀ z
  | r + 1, z => (tStar : ℂ) ^ 2 / (z - Δ_iter tStar Δ₀ r z)

/-- Chebyshev denominator sequence `D_r(θ) = t_* sin((r+1)θ) - sin(rθ) Δ₀(2 t_* cos θ)`. -/
noncomputable def chebyshevDenom (tStar : ℝ) (Δ₀ : ℂ → ℂ) (r : ℕ) (θ : ℂ) : ℂ :=
  (tStar : ℂ) * Complex.sin (((r + 1 : ℕ) : ℂ) * θ) -
    Complex.sin ((r : ℂ) * θ) * Δ₀ (2 * (tStar : ℂ) * Complex.cos θ)

/-- Analytic Lorentzian initial bath `Δ₀(z) = t_*^2 / (z + i γ)`. -/
noncomputable def lorentzianBath (tStar γ : ℝ) (z : ℂ) : ℂ :=
  (tStar : ℂ) ^ 2 / (z + Complex.I * (γ : ℂ))

/-- Scaled Chebyshev polynomials of the second kind:
`chebPoly tStar n` evaluates at `2 t_* cos θ` to `t_*^n * sin((n+1)θ) / sin θ`. -/
noncomputable def chebPoly (tStar : ℝ) : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * chebPoly tStar (n + 1) -
      Polynomial.C ((tStar : ℂ) ^ 2) * chebPoly tStar n

/-- Exact denominator polynomial of the `r`-th Lorentzian iterate:
`q_r(z) = chebPoly tStar (r + 1) + i γ * chebPoly tStar r`. -/
noncomputable def lorentzianDenomPoly (tStar γ : ℝ) (r : ℕ) : Polynomial ℂ :=
  chebPoly tStar (r + 1) + Polynomial.C (Complex.I * (γ : ℂ)) * chebPoly tStar r

/-- Trigonometric product-to-sum recurrence for `Complex.sin`. -/
private lemma two_cos_mul_sin_succ (k : ℕ) (θ : ℂ) :
    2 * Complex.cos θ * Complex.sin (((k + 1 : ℕ) : ℂ) * θ) =
      Complex.sin (((k + 2 : ℕ) : ℂ) * θ) + Complex.sin ((k : ℂ) * θ) := by
  have h1 : (((k + 2 : ℕ) : ℂ) * θ) = (((k + 1 : ℕ) : ℂ) * θ) + θ := by
    push_cast; ring
  have h2 : ((k : ℂ) * θ) = (((k + 1 : ℕ) : ℂ) * θ) - θ := by
    push_cast; ring
  rw [h1, h2, Complex.sin_add, Complex.sin_sub]
  ring

/-- Three-term recurrence for `chebyshevDenom`. -/
theorem chebyshevDenom_recurrence (tStar : ℝ) (Δ₀ : ℂ → ℂ) (r : ℕ) (θ : ℂ) :
    2 * Complex.cos θ * chebyshevDenom tStar Δ₀ (r + 1) θ - chebyshevDenom tStar Δ₀ r θ =
      chebyshevDenom tStar Δ₀ (r + 2) θ := by
  unfold chebyshevDenom
  have h1 := two_cos_mul_sin_succ (r + 1) θ
  have h2 := two_cos_mul_sin_succ r θ
  linear_combination (tStar : ℂ) * h1 - Δ₀ (2 * (tStar : ℂ) * Complex.cos θ) * h2

/-- Evaluation of `chebPoly` at `z = 2 t_* cos θ` recovers `t_*^n * sin((n+1)θ) / sin θ`. -/
theorem chebPoly_eval_cos (tStar : ℝ) (n : ℕ) (θ : ℂ) :
    (chebPoly tStar n).eval (2 * (tStar : ℂ) * Complex.cos θ) * Complex.sin θ =
      (tStar : ℂ) ^ n * Complex.sin (((n + 1 : ℕ) : ℂ) * θ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [chebPoly]
    | 1 =>
      simp only [chebPoly, eval_X, pow_one]
      have h : ((1 + 1 : ℕ) : ℂ) * θ = θ + θ := by push_cast; ring
      rw [h, Complex.sin_add]
      ring
    | m + 2 =>
      simp only [chebPoly, eval_sub, eval_mul, eval_X, eval_C]
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have htri := two_cos_mul_sin_succ (m + 1) θ
      calc
        (2 * (tStar : ℂ) * Complex.cos θ *
            (chebPoly tStar (m + 1)).eval (2 * (tStar : ℂ) * Complex.cos θ) -
            (tStar : ℂ) ^ 2 * (chebPoly tStar m).eval (2 * (tStar : ℂ) * Complex.cos θ)) *
            Complex.sin θ
          = 2 * (tStar : ℂ) * Complex.cos θ *
              ((chebPoly tStar (m + 1)).eval (2 * (tStar : ℂ) * Complex.cos θ) * Complex.sin θ) -
              (tStar : ℂ) ^ 2 *
                ((chebPoly tStar m).eval (2 * (tStar : ℂ) * Complex.cos θ) * Complex.sin θ) := by
            ring
        _ = 2 * (tStar : ℂ) * Complex.cos θ *
              ((tStar : ℂ) ^ (m + 1) * Complex.sin (((m + 2 : ℕ) : ℂ) * θ)) -
              (tStar : ℂ) ^ 2 * ((tStar : ℂ) ^ m * Complex.sin (((m + 1 : ℕ) : ℂ) * θ)) := by
            rw [ih1, ih0]
        _ = (tStar : ℂ) ^ (m + 2) *
              (2 * Complex.cos θ * Complex.sin (((m + 2 : ℕ) : ℂ) * θ) -
                Complex.sin (((m + 1 : ℕ) : ℂ) * θ)) := by ring
        _ = (tStar : ℂ) ^ (m + 2) * Complex.sin (((m + 3 : ℕ) : ℂ) * θ) := by
            linear_combination (tStar : ℂ) ^ (m + 2) * htri

/-- Exact closed-form continued fraction identity for `Δ_iter` in terms of `chebyshevDenom`:
for `t_* ≠ 0` and nonvanishing intermediate denominators `D_0(θ), …, D_r(θ) ≠ 0`,
`z - Δ_iter r z = t_* * D_{r+1}(θ) / D_r(θ)` and
`Δ_iter (r + 1) z = t_* * D_r(θ) / D_{r+1}(θ)` at `z = 2 t_* cos θ`. -/
theorem Δ_iter_chebyshev_closed_form {tStar : ℝ} (htStar : tStar ≠ 0) (Δ₀ : ℂ → ℂ) (θ : ℂ) :
    ∀ r : ℕ, (∀ k ≤ r, chebyshevDenom tStar Δ₀ k θ ≠ 0) →
      2 * (tStar : ℂ) * Complex.cos θ - Δ_iter tStar Δ₀ r (2 * (tStar : ℂ) * Complex.cos θ) =
        (tStar : ℂ) * chebyshevDenom tStar Δ₀ (r + 1) θ / chebyshevDenom tStar Δ₀ r θ ∧
      Δ_iter tStar Δ₀ (r + 1) (2 * (tStar : ℂ) * Complex.cos θ) =
        (tStar : ℂ) * chebyshevDenom tStar Δ₀ r θ / chebyshevDenom tStar Δ₀ (r + 1) θ := by
  have htC : (tStar : ℂ) ≠ 0 := by exact_mod_cast htStar
  intro r
  induction r with
  | zero =>
    intro hne
    have hD0 : chebyshevDenom tStar Δ₀ 0 θ ≠ 0 := hne 0 (le_refl 0)
    have hD0_val : chebyshevDenom tStar Δ₀ 0 θ = (tStar : ℂ) * Complex.sin θ := by
      simp [chebyshevDenom]
    have hsin : Complex.sin θ ≠ 0 := by
      intro h0
      apply hD0
      rw [hD0_val, h0, mul_zero]
    have hstep :
        2 * (tStar : ℂ) * Complex.cos θ - Δ_iter tStar Δ₀ 0 (2 * (tStar : ℂ) * Complex.cos θ) =
          (tStar : ℂ) * chebyshevDenom tStar Δ₀ 1 θ / chebyshevDenom tStar Δ₀ 0 θ := by
      simp only [Δ_iter]
      rw [hD0_val]
      unfold chebyshevDenom
      simp only [Nat.cast_one, one_mul]
      have h2θ : ((1 + 1 : ℕ) : ℂ) * θ = θ + θ := by push_cast; ring
      rw [h2θ, Complex.sin_add]
      field_simp [htC, hsin]
      ring
    refine ⟨hstep, ?_⟩
    simp only [Δ_iter]
    rw [show 2 * (tStar : ℂ) * Complex.cos θ - Δ₀ (2 * (tStar : ℂ) * Complex.cos θ) =
        (tStar : ℂ) * chebyshevDenom tStar Δ₀ 1 θ / chebyshevDenom tStar Δ₀ 0 θ from hstep]
    by_cases hD1 : chebyshevDenom tStar Δ₀ 1 θ = 0
    · simp [hD1]
    · field_simp [htC, hD0, hD1]
  | succ r ih =>
    intro hne
    have hprev := ih (fun k hk => hne k (Nat.le_succ_of_le hk))
    have hDr : chebyshevDenom tStar Δ₀ r θ ≠ 0 := hne r (Nat.le_succ r)
    have hDr1 : chebyshevDenom tStar Δ₀ (r + 1) θ ≠ 0 := hne (r + 1) (le_refl _)
    have hrec := chebyshevDenom_recurrence tStar Δ₀ r θ
    have hstep :
        2 * (tStar : ℂ) * Complex.cos θ -
          Δ_iter tStar Δ₀ (r + 1) (2 * (tStar : ℂ) * Complex.cos θ) =
          (tStar : ℂ) * chebyshevDenom tStar Δ₀ (r + 2) θ /
            chebyshevDenom tStar Δ₀ (r + 1) θ := by
      rw [hprev.2]
      rw [← hrec]
      field_simp [hDr1]
    refine ⟨hstep, ?_⟩
    rw [Δ_iter, hstep]
    by_cases hDr2 : chebyshevDenom tStar Δ₀ (r + 2) θ = 0
    · simp [hDr2]
    · field_simp [htC, hDr1, hDr2]

/-- For the Lorentzian bath `Δ₀(z) = t_*^2 / (z + i γ)`, the Chebyshev denominator simplifies via
product-to-sum to `(t_* / (2 t_* cos θ + i γ)) * (t_* sin((r+2)θ) + i γ sin((r+1)θ))`. -/
theorem lorentzian_chebyshevDenom_eq (tStar γ : ℝ) (r : ℕ) (θ : ℂ)
    (hden : 2 * (tStar : ℂ) * Complex.cos θ + Complex.I * (γ : ℂ) ≠ 0) :
    chebyshevDenom tStar (lorentzianBath tStar γ) r θ =
      (tStar : ℂ) *
        ((tStar : ℂ) * Complex.sin (((r + 2 : ℕ) : ℂ) * θ) +
          Complex.I * (γ : ℂ) * Complex.sin (((r + 1 : ℕ) : ℂ) * θ)) /
        (2 * (tStar : ℂ) * Complex.cos θ + Complex.I * (γ : ℂ)) := by
  unfold chebyshevDenom lorentzianBath
  rw [eq_div_iff hden, sub_mul, mul_assoc (Complex.sin _), div_mul_cancel₀ _ hden]
  have htri := two_cos_mul_sin_succ r θ
  linear_combination (tStar : ℂ) ^ 2 * htri

/-- Exact exponential identity for the Lorentzian pole equation. -/
private lemma lorentzian_sin_eq_exp_sub (tStar γ : ℝ) (r : ℕ) (θ : ℂ) :
    2 * Complex.I * Complex.exp (Complex.I * ((r + 1 : ℕ) : ℂ) * θ) *
      ((tStar : ℂ) * Complex.sin (((r + 2 : ℕ) : ℂ) * θ) +
        Complex.I * (γ : ℂ) * Complex.sin (((r + 1 : ℕ) : ℂ) * θ)) =
      Complex.exp (2 * Complex.I * ((r + 1 : ℕ) : ℂ) * θ) *
          ((tStar : ℂ) * Complex.exp (Complex.I * θ) + Complex.I * (γ : ℂ)) -
        ((tStar : ℂ) * Complex.exp (-Complex.I * θ) + Complex.I * (γ : ℂ)) := by
  rw [Complex.sin, Complex.sin]
  set e1 := Complex.exp (Complex.I * ((r + 1 : ℕ) : ℂ) * θ)
  set a := Complex.exp ((((r + 2 : ℕ) : ℂ) * θ) * Complex.I)
  set a' := Complex.exp (-(((r + 2 : ℕ) : ℂ) * θ) * Complex.I)
  set b := Complex.exp ((((r + 1 : ℕ) : ℂ) * θ) * Complex.I)
  set b' := Complex.exp (-(((r + 1 : ℕ) : ℂ) * θ) * Complex.I)
  have hexp1 : e1 * a =
      Complex.exp (2 * Complex.I * ((r + 1 : ℕ) : ℂ) * θ) * Complex.exp (Complex.I * θ) := by
    simp only [e1, a, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hexp2 : e1 * a' = Complex.exp (-Complex.I * θ) := by
    simp only [e1, a', ← Complex.exp_add]
    congr 1; push_cast; ring
  have hexp3 : e1 * b = Complex.exp (2 * Complex.I * ((r + 1 : ℕ) : ℂ) * θ) := by
    simp only [e1, b, ← Complex.exp_add]
    congr 1; ring
  have hexp4 : e1 * b' = 1 := by
    simp only [e1, b', ← Complex.exp_add]
    have : Complex.I * ((r + 1 : ℕ) : ℂ) * θ + -(((r + 1 : ℕ) : ℂ) * θ) * Complex.I = 0 := by
      ring
    rw [this, Complex.exp_zero]
  have halg :
      2 * Complex.I * e1 *
        ((tStar : ℂ) * ((a' - a) * Complex.I / 2) +
          Complex.I * (γ : ℂ) * ((b' - b) * Complex.I / 2)) =
        (tStar : ℂ) * (e1 * a - e1 * a') + Complex.I * (γ : ℂ) * (e1 * b - e1 * b') := by
    linear_combination
      (tStar : ℂ) * e1 * (a' - a) * Complex.I_sq +
      Complex.I * (γ : ℂ) * e1 * (b' - b) * Complex.I_sq
  rw [halg, hexp1, hexp2, hexp3, hexp4]
  ring

/-- Exact exponential pole equation for the Lorentzian bath:
`t_* sin((r+2)θ) + i γ sin((r+1)θ) = 0 ↔ e^{2 i (r+1) θ} (t_* e^{i θ} + i γ) = t_* e^{-i θ} + i γ`. -/
theorem lorentzian_pole_exp_iff (tStar γ : ℝ) (r : ℕ) (θ : ℂ) :
    (tStar : ℂ) * Complex.sin (((r + 2 : ℕ) : ℂ) * θ) +
      Complex.I * (γ : ℂ) * Complex.sin (((r + 1 : ℕ) : ℂ) * θ) = 0 ↔
    Complex.exp (2 * Complex.I * ((r + 1 : ℕ) : ℂ) * θ) *
        ((tStar : ℂ) * Complex.exp (Complex.I * θ) + Complex.I * (γ : ℂ)) =
      (tStar : ℂ) * Complex.exp (-Complex.I * θ) + Complex.I * (γ : ℂ) := by
  have hfac : 2 * Complex.I * Complex.exp (Complex.I * ((r + 1 : ℕ) : ℂ) * θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.exp_ne_zero _)
  have hid := lorentzian_sin_eq_exp_sub tStar γ r θ
  constructor
  · intro h
    rw [h, mul_zero] at hid
    exact sub_eq_zero.mp hid.symm
  · intro h
    rw [h, sub_self] at hid
    exact (mul_eq_zero.mp hid).resolve_left hfac

/-- Uniform `O(1/r)` bound on `|Im θ|` for every root `θ` of the Lorentzian denominator when
`0 < γ < t_*`. -/
theorem lorentzian_pole_im_theta_bound {tStar γ : ℝ} (hγ : 0 < γ) (hγt : γ < tStar) (r : ℕ)
    {θ : ℂ}
    (hroot : (tStar : ℂ) * Complex.sin (((r + 2 : ℕ) : ℂ) * θ) +
      Complex.I * (γ : ℂ) * Complex.sin (((r + 1 : ℕ) : ℂ) * θ) = 0) :
    |θ.im| ≤ Real.log ((tStar + γ) / (tStar - γ)) / (2 * ((r + 1 : ℕ) : ℝ)) := by
  have hnonneg_bound : ∀ φ : ℂ, 0 ≤ φ.im →
      (tStar : ℂ) * Complex.sin (((r + 2 : ℕ) : ℂ) * φ) +
        Complex.I * (γ : ℂ) * Complex.sin (((r + 1 : ℕ) : ℂ) * φ) = 0 →
      φ.im ≤ Real.log ((tStar + γ) / (tStar - γ)) / (2 * ((r + 1 : ℕ) : ℝ)) := by
    intro φ hφim hφroot
    have hexp := (lorentzian_pole_exp_iff tStar γ r φ).mp hφroot
    have hnorm := congrArg norm hexp
    rw [norm_mul] at hnorm
    have hre1 : (2 * Complex.I * ((r + 1 : ℕ) : ℂ) * φ).re = -2 * ((r + 1 : ℕ) : ℝ) * φ.im := by
      simp [Complex.mul_re]
    have hre2 : (Complex.I * φ).re = -φ.im := by simp
    have hre3 : (-Complex.I * φ).re = φ.im := by simp
    have hnorm_e1 : ‖Complex.exp (2 * Complex.I * ((r + 1 : ℕ) : ℂ) * φ)‖ =
        Real.exp (-2 * ((r + 1 : ℕ) : ℝ) * φ.im) := by
      rw [Complex.norm_exp, hre1]
    have hnorm_e2 : ‖Complex.exp (Complex.I * φ)‖ = Real.exp (-φ.im) := by
      rw [Complex.norm_exp, hre2]
    have hnorm_e3 : ‖Complex.exp (-Complex.I * φ)‖ = Real.exp φ.im := by
      rw [Complex.norm_exp, hre3]
    have ht_pos : 0 < tStar := lt_trans hγ hγt
    have hub : ‖(tStar : ℂ) * Complex.exp (Complex.I * φ) + Complex.I * (γ : ℂ)‖ ≤ tStar + γ := by
      calc
        ‖(tStar : ℂ) * Complex.exp (Complex.I * φ) + Complex.I * (γ : ℂ)‖
          ≤ ‖(tStar : ℂ) * Complex.exp (Complex.I * φ)‖ + ‖Complex.I * (γ : ℂ)‖ :=
            norm_add_le _ _
        _ = tStar * Real.exp (-φ.im) + γ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, one_mul,
              Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg hγ.le, hnorm_e2]
        _ ≤ tStar * 1 + γ := by
            have : Real.exp (-φ.im) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            nlinarith
        _ = tStar + γ := by ring
    have hlb : tStar - γ ≤ ‖(tStar : ℂ) * Complex.exp (-Complex.I * φ) + Complex.I * (γ : ℂ)‖ := by
      have hrev :
          ‖(tStar : ℂ) * Complex.exp (-Complex.I * φ)‖ - ‖Complex.I * (γ : ℂ)‖ ≤
            ‖(tStar : ℂ) * Complex.exp (-Complex.I * φ) + Complex.I * (γ : ℂ)‖ := by
        have := norm_sub_norm_le ((tStar : ℂ) * Complex.exp (-Complex.I * φ))
          (-(Complex.I * (γ : ℂ)))
        simpa [sub_neg_eq_add, norm_neg] using this
      have h1 : ‖(tStar : ℂ) * Complex.exp (-Complex.I * φ)‖ = tStar * Real.exp φ.im := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hnorm_e3]
      have h2 : ‖Complex.I * (γ : ℂ)‖ = γ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le]
      have h3 : 1 ≤ Real.exp φ.im := Real.one_le_exp hφim
      rw [h1, h2] at hrev
      nlinarith
    have hineq : tStar - γ ≤ Real.exp (-2 * ((r + 1 : ℕ) : ℝ) * φ.im) * (tStar + γ) := by
      calc
        tStar - γ ≤ ‖(tStar : ℂ) * Complex.exp (-Complex.I * φ) + Complex.I * (γ : ℂ)‖ := hlb
        _ = Real.exp (-2 * ((r + 1 : ℕ) : ℝ) * φ.im) *
              ‖(tStar : ℂ) * Complex.exp (Complex.I * φ) + Complex.I * (γ : ℂ)‖ := by
            rw [← hnorm, hnorm_e1]
        _ ≤ Real.exp (-2 * ((r + 1 : ℕ) : ℝ) * φ.im) * (tStar + γ) :=
            mul_le_mul_of_nonneg_left hub (Real.exp_pos _).le
    have hExpLe : Real.exp (2 * ((r + 1 : ℕ) : ℝ) * φ.im) ≤ (tStar + γ) / (tStar - γ) := by
      have hsub_pos : 0 < tStar - γ := sub_pos.mpr hγt
      rw [le_div_iff₀ hsub_pos]
      have hmul := mul_le_mul_of_nonneg_left hineq (Real.exp_pos (2 * ((r + 1 : ℕ) : ℝ) * φ.im)).le
      have hcancel :
          Real.exp (2 * ((r + 1 : ℕ) : ℝ) * φ.im) *
              (Real.exp (-2 * ((r + 1 : ℕ) : ℝ) * φ.im) * (tStar + γ)) = tStar + γ := by
        rw [← mul_assoc, ← Real.exp_add]
        have : 2 * ((r + 1 : ℕ) : ℝ) * φ.im + -2 * ((r + 1 : ℕ) : ℝ) * φ.im = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      linarith
    have hlog : 2 * ((r + 1 : ℕ) : ℝ) * φ.im ≤ Real.log ((tStar + γ) / (tStar - γ)) := by
      have hratio_pos : 0 < (tStar + γ) / (tStar - γ) := div_pos (by linarith) (sub_pos.mpr hγt)
      have := Real.log_le_log (Real.exp_pos _) hExpLe
      rwa [Real.log_exp] at this
    have hden_pos : 0 < 2 * ((r + 1 : ℕ) : ℝ) := by positivity
    exact (le_div_iff₀' hden_pos).mpr hlog
  rcases le_total 0 θ.im with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact hnonneg_bound θ hpos hroot
  · rw [abs_of_nonpos hneg]
    have hneg_root :
        (tStar : ℂ) * Complex.sin (((r + 2 : ℕ) : ℂ) * (-θ)) +
          Complex.I * (γ : ℂ) * Complex.sin (((r + 1 : ℕ) : ℂ) * (-θ)) = 0 := by
      simp only [mul_neg, Complex.sin_neg]
      linear_combination -hroot
    have := hnonneg_bound (-θ) (by simp [hneg]) hneg_root
    simpa using this

/-- Link between `lorentzianDenomPoly` and the trigonometric denominator at `z = 2 t_* cos θ`. -/
theorem lorentzianDenomPoly_eval_cos (tStar γ : ℝ) (r : ℕ) (θ : ℂ) :
    (lorentzianDenomPoly tStar γ r).eval (2 * (tStar : ℂ) * Complex.cos θ) * Complex.sin θ =
      (tStar : ℂ) ^ r *
        ((tStar : ℂ) * Complex.sin (((r + 2 : ℕ) : ℂ) * θ) +
          Complex.I * (γ : ℂ) * Complex.sin (((r + 1 : ℕ) : ℂ) * θ)) := by
  unfold lorentzianDenomPoly
  simp only [eval_add, eval_mul, eval_C]
  rw [add_mul, mul_assoc (Complex.I * (γ : ℂ)), chebPoly_eval_cos, chebPoly_eval_cos]
  ring

/-- Three-term recurrence for `lorentzianDenomPoly`. -/
lemma lorentzianDenomPoly_recurrence (tStar γ : ℝ) (r : ℕ) :
    lorentzianDenomPoly tStar γ (r + 2) =
      Polynomial.X * lorentzianDenomPoly tStar γ (r + 1) -
        Polynomial.C ((tStar : ℂ) ^ 2) * lorentzianDenomPoly tStar γ r := by
  unfold lorentzianDenomPoly
  simp only [chebPoly]
  ring

/-- Base evaluation `q_0(z) = z + i γ` and `q_1(z) = z * q_0(z) - t_*^2`. -/
private lemma lorentzianDenomPoly_zero (tStar γ : ℝ) :
    lorentzianDenomPoly tStar γ 0 = Polynomial.X + Polynomial.C (Complex.I * (γ : ℂ)) := by
  simp [lorentzianDenomPoly, chebPoly]

private lemma lorentzianDenomPoly_one (tStar γ : ℝ) :
    lorentzianDenomPoly tStar γ 1 =
      Polynomial.X * lorentzianDenomPoly tStar γ 0 - Polynomial.C ((tStar : ℂ) ^ 2) := by
  simp [lorentzianDenomPoly, chebPoly]
  ring

/-- Exact rational expression for `Δ_iter` with the Lorentzian initial bath in terms of
`lorentzianDenomPoly`. -/
theorem Δ_iter_lorentzian_eq_div (tStar γ : ℝ) (z : ℂ) :
    ∀ r : ℕ, (∀ k ≤ r, (lorentzianDenomPoly tStar γ k).eval z ≠ 0) →
      z - Δ_iter tStar (lorentzianBath tStar γ) r z =
        (lorentzianDenomPoly tStar γ (r + 1)).eval z /
          (lorentzianDenomPoly tStar γ r).eval z ∧
      Δ_iter tStar (lorentzianBath tStar γ) (r + 1) z =
        (tStar : ℂ) ^ 2 * (lorentzianDenomPoly tStar γ r).eval z /
          (lorentzianDenomPoly tStar γ (r + 1)).eval z := by
  intro r
  induction r with
  | zero =>
    intro hne
    have hq0 : (lorentzianDenomPoly tStar γ 0).eval z ≠ 0 := hne 0 (le_refl 0)
    have hq0_eq : (lorentzianDenomPoly tStar γ 0).eval z = z + Complex.I * (γ : ℂ) := by
      simp [lorentzianDenomPoly_zero]
    have hq1_eq : (lorentzianDenomPoly tStar γ 1).eval z =
        z * (lorentzianDenomPoly tStar γ 0).eval z - (tStar : ℂ) ^ 2 := by
      simp [lorentzianDenomPoly_one]
    have hstep :
        z - Δ_iter tStar (lorentzianBath tStar γ) 0 z =
          (lorentzianDenomPoly tStar γ 1).eval z / (lorentzianDenomPoly tStar γ 0).eval z := by
      simp only [Δ_iter, lorentzianBath]
      rw [hq1_eq, ← hq0_eq]
      field_simp [hq0]
    refine ⟨hstep, ?_⟩
    simp only [Δ_iter]
    rw [show z - lorentzianBath tStar γ z =
        (lorentzianDenomPoly tStar γ 1).eval z / (lorentzianDenomPoly tStar γ 0).eval z from hstep]
    by_cases hq1 : (lorentzianDenomPoly tStar γ 1).eval z = 0
    · simp [hq1]
    · field_simp [hq0, hq1]
  | succ r ih =>
    intro hne
    have hprev := ih (fun k hk => hne k (Nat.le_succ_of_le hk))
    have hqr1 : (lorentzianDenomPoly tStar γ (r + 1)).eval z ≠ 0 := hne (r + 1) (le_refl _)
    have hrec : (lorentzianDenomPoly tStar γ (r + 2)).eval z =
        z * (lorentzianDenomPoly tStar γ (r + 1)).eval z -
          (tStar : ℂ) ^ 2 * (lorentzianDenomPoly tStar γ r).eval z := by
      rw [lorentzianDenomPoly_recurrence]
      simp
    have hstep :
        z - Δ_iter tStar (lorentzianBath tStar γ) (r + 1) z =
          (lorentzianDenomPoly tStar γ (r + 2)).eval z /
            (lorentzianDenomPoly tStar γ (r + 1)).eval z := by
      rw [hprev.2, hrec]
      field_simp [hqr1]
    refine ⟨hstep, ?_⟩
    rw [Δ_iter, hstep]
    by_cases hqr2 : (lorentzianDenomPoly tStar γ (r + 2)).eval z = 0
    · simp [hqr2]
    · field_simp [hqr1, hqr2]

/-- Consecutive Lorentzian denominator polynomials have no common roots when `t_* ≠ 0`. -/
lemma lorentzianDenomPoly_coprime_eval {tStar γ : ℝ} (htStar : tStar ≠ 0) (z : ℂ) :
    ∀ r : ℕ, (lorentzianDenomPoly tStar γ (r + 1)).eval z = 0 →
      (lorentzianDenomPoly tStar γ r).eval z ≠ 0 := by
  have htC : (tStar : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast htStar)
  intro r
  induction r with
  | zero =>
    intro h1 h0
    have hq1 : (lorentzianDenomPoly tStar γ 1).eval z =
        z * (lorentzianDenomPoly tStar γ 0).eval z - (tStar : ℂ) ^ 2 := by
      simp [lorentzianDenomPoly_one]
    rw [hq1, h0, mul_zero, zero_sub] at h1
    exact htC (neg_eq_zero.mp h1)
  | succ r ih =>
    intro h2 h1
    have hrec : (lorentzianDenomPoly tStar γ (r + 2)).eval z =
        z * (lorentzianDenomPoly tStar γ (r + 1)).eval z -
          (tStar : ℂ) ^ 2 * (lorentzianDenomPoly tStar γ r).eval z := by
      rw [lorentzianDenomPoly_recurrence]
      simp
    rw [hrec, h1, mul_zero, zero_sub, neg_eq_zero] at h2
    have h0 : (lorentzianDenomPoly tStar γ r).eval z = 0 :=
      (mul_eq_zero.mp h2).resolve_left htC
    exact ih h1 h0

/-- Herglotz property: in the closed upper half-plane `Im z ≥ 0`, every iterate has `Im Δ_r(z) < 0`
and every denominator polynomial `q_r(z)` is nonzero. -/
lemma lorentzian_herglotz_nonvanishing {tStar γ : ℝ} (htStar : 0 < tStar) (hγ : 0 < γ)
    {z : ℂ} (hz : 0 ≤ z.im) :
    ∀ r : ℕ, (lorentzianDenomPoly tStar γ r).eval z ≠ 0 ∧
      (Δ_iter tStar (lorentzianBath tStar γ) r z).im < 0 := by
  have hdiv_im_neg : ∀ w : ℂ, 0 < w.im → ((tStar : ℂ) ^ 2 / w).im < 0 := by
    intro w hw
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_im] at hw
      exact lt_irrefl 0 hw
    have hsq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw_ne
    rw [Complex.div_im]
    have hre : ((tStar : ℂ) ^ 2).re = tStar ^ 2 := by norm_cast
    have him : ((tStar : ℂ) ^ 2).im = 0 := by norm_cast
    rw [hre, him]
    have : 0 * w.re - tStar ^ 2 * w.im < 0 := by nlinarith [sq_pos_of_pos htStar]
    rw [← sub_div]
    exact div_neg_of_neg_of_pos this hsq_pos
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 =>
      have him : 0 < (z + Complex.I * (γ : ℂ)).im := by simp; linarith
      have hne : z + Complex.I * (γ : ℂ) ≠ 0 := by
        intro h0
        rw [h0, Complex.zero_im] at him
        exact lt_irrefl 0 him
      refine ⟨?_, ?_⟩
      · simpa [lorentzianDenomPoly_zero] using hne
      · simpa [Δ_iter, lorentzianBath] using hdiv_im_neg _ him
    | m + 1 =>
      have hall : ∀ k ≤ m, (lorentzianDenomPoly tStar γ k).eval z ≠ 0 :=
        fun k hk => (ih k (Nat.lt_succ_of_le hk)).1
      have hprev_im : (Δ_iter tStar (lorentzianBath tStar γ) m z).im < 0 :=
        (ih m (Nat.lt_succ_self m)).2
      have hsub_im : 0 < (z - Δ_iter tStar (lorentzianBath tStar γ) m z).im := by
        simp only [Complex.sub_im]; linarith
      have hsub_ne : z - Δ_iter tStar (lorentzianBath tStar γ) m z ≠ 0 := by
        intro h0
        rw [h0, Complex.zero_im] at hsub_im
        exact lt_irrefl 0 hsub_im
      have hrat := (Δ_iter_lorentzian_eq_div tStar γ z m hall).1
      have hqm1_ne : (lorentzianDenomPoly tStar γ (m + 1)).eval z ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hrat
        exact hsub_ne hrat
      refine ⟨hqm1_ne, ?_⟩
      simpa [Δ_iter] using hdiv_im_neg _ hsub_im

/-- Degree, monicity, and subleading coefficient of `chebPoly`. -/
private lemma chebPoly_props (tStar : ℝ) :
    ∀ n : ℕ, (chebPoly tStar n).Monic ∧ (chebPoly tStar n).natDegree = n ∧
      (∀ k, n = k + 1 → (chebPoly tStar n).coeff k = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      refine ⟨Polynomial.monic_one, Polynomial.natDegree_one, fun k hk => by omega⟩
    | 1 =>
      refine ⟨Polynomial.monic_X, Polynomial.natDegree_X, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simp [chebPoly]
    | m + 2 =>
      obtain ⟨hm1, hd1, hc1⟩ := ih (m + 1) (by omega)
      obtain ⟨hm0, hd0, _⟩ := ih m (by omega)
      have hX_monic : (Polynomial.X * chebPoly tStar (m + 1)).Monic :=
        Polynomial.monic_X.mul hm1
      have hX_deg : (Polynomial.X * chebPoly tStar (m + 1)).natDegree = m + 2 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm1.ne_zero, Polynomial.natDegree_X, hd1]
        omega
      have hlow_deg : (Polynomial.C ((tStar : ℂ) ^ 2) * chebPoly tStar m).degree <
          (Polynomial.X * chebPoly tStar (m + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree hX_monic.ne_zero, hX_deg]
        calc
          (Polynomial.C ((tStar : ℂ) ^ 2) * chebPoly tStar m).degree
            ≤ (Polynomial.C ((tStar : ℂ) ^ 2)).degree + (chebPoly tStar m).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + (m : WithBot ℕ) := by
              gcongr
              · exact Polynomial.degree_C_le
              · rw [Polynomial.degree_eq_natDegree hm0.ne_zero, hd0]
          _ < ((m + 2 : ℕ) : WithBot ℕ) := by
              rw [zero_add]; exact_mod_cast (by omega : m < m + 2)
      have hmonic : (chebPoly tStar (m + 2)).Monic := by
        simpa [chebPoly] using hX_monic.sub_of_left hlow_deg
      have hdeg : (chebPoly tStar (m + 2)).natDegree = m + 2 := by
        have := Polynomial.degree_sub_eq_left_of_degree_lt hlow_deg
        rw [Polynomial.degree_eq_natDegree hX_monic.ne_zero, hX_deg] at this
        have hdeg' : (chebPoly tStar (m + 2)).degree = ((m + 2 : ℕ) : WithBot ℕ) := by
          simpa [chebPoly] using this
        exact Polynomial.natDegree_eq_of_degree_eq_some hdeg'
      refine ⟨hmonic, hdeg, fun k hk => ?_⟩
      have hkm : k = m + 1 := by omega
      subst hkm
      simp only [chebPoly, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have h1 : (chebPoly tStar (m + 1)).coeff m = 0 := hc1 m rfl
      have h2 : (chebPoly tStar m).coeff (m + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h2, mul_zero, sub_zero]

/-- `lorentzianDenomPoly tStar γ r` is monic of degree `r + 1` with `X^r`-coefficient `i γ`. -/
lemma lorentzianDenomPoly_monic_deg_coeff (tStar γ : ℝ) (r : ℕ) :
    (lorentzianDenomPoly tStar γ r).Monic ∧
    (lorentzianDenomPoly tStar γ r).natDegree = r + 1 ∧
    (lorentzianDenomPoly tStar γ r).coeff r = Complex.I * (γ : ℂ) := by
  obtain ⟨hm1, hd1, hc1⟩ := chebPoly_props tStar (r + 1)
  obtain ⟨hm0, hd0, _⟩ := chebPoly_props tStar r
  have hlow_deg : (Polynomial.C (Complex.I * (γ : ℂ)) * chebPoly tStar r).degree <
      (chebPoly tStar (r + 1)).degree := by
    rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1]
    calc
      (Polynomial.C (Complex.I * (γ : ℂ)) * chebPoly tStar r).degree
        ≤ (Polynomial.C (Complex.I * (γ : ℂ))).degree + (chebPoly tStar r).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (r : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_eq_natDegree hm0.ne_zero, hd0]
      _ < ((r + 1 : ℕ) : WithBot ℕ) := by
          rw [zero_add]; exact_mod_cast Nat.lt_succ_self r
  have hmonic : (lorentzianDenomPoly tStar γ r).Monic := by
    simpa [lorentzianDenomPoly] using hm1.add_of_left hlow_deg
  have hdeg : (lorentzianDenomPoly tStar γ r).natDegree = r + 1 := by
    have := Polynomial.degree_add_eq_left_of_degree_lt hlow_deg
    rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1] at this
    exact Polynomial.natDegree_eq_of_degree_eq_some (by simpa [lorentzianDenomPoly] using this)
  have hcoeff : (lorentzianDenomPoly tStar γ r).coeff r = Complex.I * (γ : ℂ) := by
    simp only [lorentzianDenomPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [hc1 r rfl, zero_add]
    have hlead : (chebPoly tStar r).coeff r = 1 := by
      have := hm0.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd0] at this
    rw [hlead, mul_one]
  exact ⟨hmonic, hdeg, hcoeff⟩

/-- Vieta's formula for a product of monic linear factors `∏_{a ∈ s} (X - a)`:
it is monic of degree `s.card`, and for `s ≠ 0` its subleading coefficient is `-s.sum`. -/
private lemma prod_X_sub_C_vieta (s : Multiset ℂ) :
    (s.map (fun a => Polynomial.X - Polynomial.C a)).prod.Monic ∧
    (s.map (fun a => Polynomial.X - Polynomial.C a)).prod.natDegree = s.card ∧
    (s ≠ 0 → (s.map (fun a => Polynomial.X - Polynomial.C a)).prod.coeff (s.card - 1) = -s.sum) := by
  induction s using Multiset.induction with
  | empty =>
    refine ⟨by simp, by simp, fun h => absurd rfl h⟩
  | cons a t ih =>
    obtain ⟨hm, hd, hc⟩ := ih
    set p := (t.map (fun x => Polynomial.X - Polynomial.C x)).prod
    have hlin_monic : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hlin_deg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
    have hprod : ((a ::ₘ t).map (fun x => Polynomial.X - Polynomial.C x)).prod =
        (Polynomial.X - Polynomial.C a) * p := by
      simp [p]
    have hm' : ((Polynomial.X - Polynomial.C a) * p).Monic := hlin_monic.mul hm
    have hd' : ((Polynomial.X - Polynomial.C a) * p).natDegree = (a ::ₘ t).card := by
      rw [Polynomial.natDegree_mul hlin_monic.ne_zero hm.ne_zero, hlin_deg, hd, Multiset.card_cons]
      omega
    refine ⟨hprod ▸ hm', hprod ▸ hd', fun _ => ?_⟩
    rw [hprod, Multiset.card_cons, Nat.add_sub_cancel, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    have hlead : p.coeff t.card = 1 := by
      have := hm.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd] at this
    rw [hlead, mul_one, Multiset.sum_cons]
    by_cases ht0 : t = 0
    · subst ht0
      simp [p]
    · have ht_pos : 0 < t.card := Multiset.card_pos.mpr ht0
      have hcard_eq : t.card = (t.card - 1) + 1 := by omega
      have hXcoeff : (Polynomial.X * p).coeff t.card = p.coeff (t.card - 1) := by
        conv_lhs => rw [hcard_eq]
        exact Polynomial.coeff_X_mul p (t.card - 1)
      rw [hXcoeff, hc ht0]
      ring

/-- Unconditional pole pinching for ALL `t_* > 0`, `γ > 0`, and `r : ℕ`:
by Vieta's formula (`∑ Im z_j = -γ`) and the Herglotz lower-half-plane property (`Im z_j < 0`),
`lorentzianDenomPoly tStar γ (r + 1)` has a true pole `z` (with `q_r(z) ≠ 0`) satisfying
`0 < -z.im ≤ γ / (r + 2)`. -/
theorem lorentzian_pole_pinching_exists {tStar γ : ℝ} (htStar : 0 < tStar) (hγ : 0 < γ) (r : ℕ) :
    ∃ z : ℂ,
      (lorentzianDenomPoly tStar γ (r + 1)).eval z = 0 ∧
      (lorentzianDenomPoly tStar γ r).eval z ≠ 0 ∧
      z.im < 0 ∧
      |z.im| ≤ γ / ((r + 2 : ℕ) : ℝ) := by
  set q := lorentzianDenomPoly tStar γ (r + 1)
  obtain ⟨hmonic, hdeg, hcoeff⟩ := lorentzianDenomPoly_monic_deg_coeff tStar γ (r + 1)
  have hsplits : q.Splits := IsAlgClosed.splits q
  have hcard : q.roots.card = r + 2 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hdeg]
  have hne_empty : q.roots ≠ 0 := by
    intro h0
    rw [h0] at hcard
    simp at hcard
  have hsum : q.roots.sum = -(Complex.I * (γ : ℂ)) := by
    have hvieta := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      (by rw [hcard, hdeg])
    have hsub := (prod_X_sub_C_vieta q.roots).2.2 hne_empty
    rw [hvieta, hcard, show r + 2 - 1 = r + 1 by omega, hcoeff] at hsub
    linear_combination hsub
  have hsum_im : (q.roots.map Complex.im).sum = -γ := by
    have hmap : (q.roots.map Complex.im).sum = (q.roots.sum).im := by
      induction q.roots using Multiset.induction with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [hmap, hsum]
    simp
  have hroots_neg : ∀ z ∈ q.roots, z.im < 0 := by
    intro z hz
    have heval : q.eval z = 0 := (Polynomial.mem_roots hmonic.ne_zero).mp hz
    by_contra hnot
    push Not at hnot
    exact (lorentzian_herglotz_nonvanishing htStar hγ hnot (r + 1)).1 heval
  -- Pigeonhole on the `r + 2` positive numbers `-z.im` summing to `γ`
  have hex : ∃ z ∈ q.roots, -(γ / ((r + 2 : ℕ) : ℝ)) ≤ z.im := by
    by_contra hall
    push Not at hall
    have hlt_sum : (q.roots.map Complex.im).sum <
        (q.roots.map (fun _ => -(γ / ((r + 2 : ℕ) : ℝ)))).sum := by
      have hlt_aux : ∀ (s : Multiset ℂ), s ≠ 0 →
          (∀ z ∈ s, z.im < -(γ / ((r + 2 : ℕ) : ℝ))) →
          (s.map Complex.im).sum < (s.map (fun _ => -(γ / ((r + 2 : ℕ) : ℝ)))).sum := by
        intro s
        induction s using Multiset.induction with
        | empty => intro h; exact absurd rfl h
        | cons a t ih =>
          intro _ hlt
          by_cases ht0 : t = 0
          · subst ht0
            simpa using hlt a (Multiset.mem_cons_self a 0)
          · simp only [Multiset.map_cons, Multiset.sum_cons]
            exact add_lt_add (hlt a (Multiset.mem_cons_self a t))
              (ih ht0 (fun z hz => hlt z (Multiset.mem_cons_of_mem hz)))
      exact hlt_aux q.roots hne_empty hall
    have hconst : (q.roots.map (fun _ => -(γ / ((r + 2 : ℕ) : ℝ)))).sum = -γ := by
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard]
      have hpos : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hsum_im, hconst] at hlt_sum
    exact lt_irrefl (-γ) hlt_sum
  obtain ⟨z, hz_mem, hz_ge⟩ := hex
  have heval : q.eval z = 0 := (Polynomial.mem_roots hmonic.ne_zero).mp hz_mem
  have him_neg : z.im < 0 := hroots_neg z hz_mem
  refine ⟨z, heval, lorentzianDenomPoly_coprime_eval htStar.ne' z r heval, him_neg, ?_⟩
  rw [abs_of_neg him_neg]
  linarith

/-! ## Section 3: Friedel-pinned Kondo pole stays strictly outside the sectorial wedge -/

/-- For `0 < σ < 1`, `T_K > 0`, and `ω` in the sectorial wedge `|Im ω| ≤ σ |Re ω|`,
`‖ω^2 + T_K^2‖ ≥ √((1 - σ^2) / (1 + σ^2)) * (‖ω‖^2 + T_K^2)`. -/
theorem kondo_wedge_lower_bound {σ T_K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hTK : 0 < T_K)
    {ω : ℂ} (hcone : |ω.im| ≤ σ * |ω.re|) :
    Real.sqrt ((1 - σ ^ 2) / (1 + σ ^ 2)) * (‖ω‖ ^ 2 + T_K ^ 2) ≤
      ‖ω ^ 2 + (T_K : ℂ) ^ 2‖ := by
  have h1s : 0 < 1 - σ ^ 2 := by nlinarith
  have h1p : 0 < 1 + σ ^ 2 := by positivity
  have hcone_sq : ω.im ^ 2 ≤ σ ^ 2 * ω.re ^ 2 := by
    have h1 : |ω.im| ^ 2 ≤ (σ * |ω.re|) ^ 2 :=
      sq_le_sq' (by nlinarith [abs_nonneg ω.im, abs_nonneg ω.re]) hcone
    simpa [mul_pow, sq_abs] using h1
  have hnorm_sq_ω : ‖ω‖ ^ 2 = ω.re ^ 2 + ω.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnorm_sq_sum :
      ‖ω ^ 2 + (T_K : ℂ) ^ 2‖ ^ 2 =
        (ω.re ^ 2 + ω.im ^ 2) ^ 2 + 2 * (ω.re ^ 2 - ω.im ^ 2) * T_K ^ 2 + T_K ^ 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, sq, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hmid : (1 - σ ^ 2) / (1 + σ ^ 2) * (ω.re ^ 2 + ω.im ^ 2) ≤ ω.re ^ 2 - ω.im ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1p]
    nlinarith
  have hfrac_le : (1 - σ ^ 2) / (1 + σ ^ 2) ≤ 1 := by
    rw [div_le_one h1p]
    nlinarith
  have hsq_ineq :
      (1 - σ ^ 2) / (1 + σ ^ 2) * (‖ω‖ ^ 2 + T_K ^ 2) ^ 2 ≤
        ‖ω ^ 2 + (T_K : ℂ) ^ 2‖ ^ 2 := by
    rw [hnorm_sq_ω, hnorm_sq_sum]
    have h1 : (1 - σ ^ 2) / (1 + σ ^ 2) * (ω.re ^ 2 + ω.im ^ 2) ^ 2 ≤ (ω.re ^ 2 + ω.im ^ 2) ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hfrac_le
    have h2 : (1 - σ ^ 2) / (1 + σ ^ 2) * T_K ^ 4 ≤ T_K ^ 4 :=
      mul_le_of_le_one_left (by positivity) hfrac_le
    have h3 :
        (1 - σ ^ 2) / (1 + σ ^ 2) * (2 * (ω.re ^ 2 + ω.im ^ 2) * T_K ^ 2) ≤
          2 * (ω.re ^ 2 - ω.im ^ 2) * T_K ^ 2 := by
      have := mul_le_mul_of_nonneg_right hmid (by positivity : 0 ≤ 2 * T_K ^ 2)
      linarith
    linarith
  have hlhs_nonneg : 0 ≤ Real.sqrt ((1 - σ ^ 2) / (1 + σ ^ 2)) * (‖ω‖ ^ 2 + T_K ^ 2) := by
    positivity
  have hsq_lhs :
      (Real.sqrt ((1 - σ ^ 2) / (1 + σ ^ 2)) * (‖ω‖ ^ 2 + T_K ^ 2)) ^ 2 =
        (1 - σ ^ 2) / (1 + σ ^ 2) * (‖ω‖ ^ 2 + T_K ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg h1s.le h1p.le)]
  rw [← hsq_lhs] at hsq_ineq
  exact le_of_sq_le_sq hsq_ineq (norm_nonneg _)

/-- Uniform Kondo pole bound across the sectorial wedge `|Im ω| ≤ σ |Re ω|`, independent of
`T_K > 0`. -/
theorem kondo_pole_uniform_wedge_bound {σ T_K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hTK : 0 < T_K)
    {ω : ℂ} (hcone : |ω.im| ≤ σ * |ω.re|) :
    ‖((T_K : ℂ) ^ 2) / (ω ^ 2 + (T_K : ℂ) ^ 2)‖ ≤ Real.sqrt ((1 + σ ^ 2) / (1 - σ ^ 2)) := by
  have h1s : 0 < 1 - σ ^ 2 := by nlinarith
  have h1p : 0 < 1 + σ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((1 - σ ^ 2) / (1 + σ ^ 2)) :=
    Real.sqrt_pos.mpr (div_pos h1s h1p)
  have hlb := kondo_wedge_lower_bound hσ0 hσ1 hTK hcone
  have hlb2 : Real.sqrt ((1 - σ ^ 2) / (1 + σ ^ 2)) * T_K ^ 2 ≤ ‖ω ^ 2 + (T_K : ℂ) ^ 2‖ := by
    have : T_K ^ 2 ≤ ‖ω‖ ^ 2 + T_K ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    exact le_trans (mul_le_mul_of_nonneg_left this hsqrt_pos.le) hlb
  have hden_pos : 0 < ‖ω ^ 2 + (T_K : ℂ) ^ 2‖ :=
    lt_of_lt_of_le (mul_pos hsqrt_pos (sq_pos_of_pos hTK)) hlb2
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hTK.le]
  calc
    T_K ^ 2 / ‖ω ^ 2 + (T_K : ℂ) ^ 2‖
      ≤ T_K ^ 2 / (Real.sqrt ((1 - σ ^ 2) / (1 + σ ^ 2)) * T_K ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg T_K) (mul_pos hsqrt_pos (sq_pos_of_pos hTK)) hlb2
    _ = 1 / Real.sqrt ((1 - σ ^ 2) / (1 + σ ^ 2)) := by
        field_simp [hTK.ne', hsqrt_pos.ne']
    _ = Real.sqrt ((1 + σ ^ 2) / (1 - σ ^ 2)) := by
        rw [Real.sqrt_div h1s.le, Real.sqrt_div h1p.le, one_div_div]

/-! ## Section 4: `U = 0` Matsubara `t`-independent contraction for all `β > 0` -/

/-- Semicircle Green's function on the Matsubara axis:
`G_*(t_*, ω_n) = i (ω_n - sign(ω_n) √(ω_n^2 + 4 t_*^2)) / (2 t_*^2)`. -/
noncomputable def G_star (tStar ωn : ℝ) : ℂ :=
  Complex.I * (((ωn - Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) : ℝ)) : ℂ) /
    (2 * (tStar : ℂ) ^ 2)

/-- Fermionic Matsubara frequency `ω_n = (2 n + 1) π / β`. -/
noncomputable def dmftMatsubaraFreq (β : ℝ) (n : ℤ) : ℝ :=
  ((2 * n + 1 : ℤ) : ℝ) * Real.pi / β

/-- Exact lower bound `|ω_n| ≥ π / β` for every fermionic Matsubara frequency. -/
lemma abs_dmftMatsubaraFreq_ge {β : ℝ} (hβ : 0 < β) (n : ℤ) :
    Real.pi / β ≤ |dmftMatsubaraFreq β n| := by
  unfold dmftMatsubaraFreq
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hβ]
  have hodd : (1 : ℝ) ≤ |((2 * n + 1 : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |2 * n + 1| := by
      rcases le_or_gt 0 (2 * n + 1) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    exact_mod_cast h1
  have : 1 * Real.pi / β ≤ |((2 * n + 1 : ℤ) : ℝ)| * Real.pi / β := by
    gcongr
  simpa using this

/-- Fixed-point identity `G_* (i ω_n - t_*^2 G_*) = 1` for any `t_* > 0` and `ω_n ≠ 0`. -/
theorem G_star_fixed_point_of_ne_zero {tStar ωn : ℝ} (htStar : 0 < tStar) (hω : ωn ≠ 0) :
    G_star tStar ωn * (Complex.I * (ωn : ℂ) - (tStar : ℂ) ^ 2 * G_star tStar ωn) = 1 := by
  have hsign_sq : (Real.sign ωn) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  have hrad : 0 ≤ ωn ^ 2 + 4 * tStar ^ 2 := by positivity
  have hsqrt_sq : (Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2)) ^ 2 = ωn ^ 2 + 4 * tStar ^ 2 :=
    Real.sq_sqrt hrad
  have hreal_id :
      (ωn - Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2)) *
        (ωn + Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2)) = -(4 * tStar ^ 2) := by
    calc
      (ωn - Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2)) *
          (ωn + Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2))
        = ωn ^ 2 - (Real.sign ωn) ^ 2 * (Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2)) ^ 2 := by ring
      _ = ωn ^ 2 - 1 * (ωn ^ 2 + 4 * tStar ^ 2) := by rw [hsign_sq, hsqrt_sq]
      _ = -(4 * tStar ^ 2) := by ring
  have hcomplex_id :
      (((ωn - Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) : ℝ)) : ℂ) *
        (((ωn + Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) : ℝ)) : ℂ) =
        -(4 * (tStar : ℂ) ^ 2) := by
    exact_mod_cast hreal_id
  have htC : (tStar : ℂ) ≠ 0 := by exact_mod_cast htStar.ne'
  unfold G_star
  have hsub :
      Complex.I * (ωn : ℂ) -
          (tStar : ℂ) ^ 2 *
            (Complex.I * (((ωn - Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) : ℝ)) : ℂ) /
              (2 * (tStar : ℂ) ^ 2)) =
        Complex.I * (((ωn + Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) : ℝ)) : ℂ) / 2 := by
    push_cast
    field_simp [htC]
    ring
  rw [hsub]
  calc
    Complex.I * (((ωn - Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) : ℝ)) : ℂ) /
          (2 * (tStar : ℂ) ^ 2) *
        (Complex.I * (((ωn + Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) : ℝ)) : ℂ) / 2)
      = (Complex.I ^ 2) *
          ((((ωn - Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) : ℝ)) : ℂ) *
            (((ωn + Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) : ℝ)) : ℂ)) /
          (4 * (tStar : ℂ) ^ 2) := by ring
    _ = (-1) * (-(4 * (tStar : ℂ) ^ 2)) / (4 * (tStar : ℂ) ^ 2) := by
        rw [Complex.I_sq, hcomplex_id]
    _ = 1 := by field_simp [htC]

/-- Fixed-point identity on the fermionic Matsubara axis for all `t_* > 0`, `β > 0`, `n ∈ ℤ`. -/
theorem G_star_matsubara_fixed_point {tStar β : ℝ} (htStar : 0 < tStar) (hβ : 0 < β) (n : ℤ) :
    G_star tStar (dmftMatsubaraFreq β n) *
      (Complex.I * (dmftMatsubaraFreq β n : ℂ) -
        (tStar : ℂ) ^ 2 * G_star tStar (dmftMatsubaraFreq β n)) = 1 := by
  have hne : dmftMatsubaraFreq β n ≠ 0 := by
    have hge := abs_dmftMatsubaraFreq_ge hβ n
    have hpos : 0 < Real.pi / β := div_pos Real.pi_pos hβ
    exact abs_pos.mp (lt_of_lt_of_le hpos hge)
  exact G_star_fixed_point_of_ne_zero htStar hne

/-- `t`-independent Matsubara contraction bound for all `t_* > 0`, `β > 0`, `n ∈ ℤ`:
`t_*^2 * ‖G_*(t_*, ω_n)‖^2 ≤ (√(1 + (π / (2 β t_*))^2) - π / (2 β t_*))^2 < 1`. -/
theorem matsubara_contraction_bound {tStar β : ℝ} (htStar : 0 < tStar) (hβ : 0 < β) (n : ℤ) :
    tStar ^ 2 * ‖G_star tStar (dmftMatsubaraFreq β n)‖ ^ 2 ≤
      (Real.sqrt (1 + (Real.pi / (2 * β * tStar)) ^ 2) - Real.pi / (2 * β * tStar)) ^ 2 ∧
    (Real.sqrt (1 + (Real.pi / (2 * β * tStar)) ^ 2) - Real.pi / (2 * β * tStar)) ^ 2 < 1 := by
  set ωn := dmftMatsubaraFreq β n
  have hω_ge : Real.pi / β ≤ |ωn| := abs_dmftMatsubaraFreq_ge hβ n
  have hω_pos : 0 < |ωn| := lt_of_lt_of_le (div_pos Real.pi_pos hβ) hω_ge
  have hω_ne : ωn ≠ 0 := abs_pos.mp hω_pos
  have hsign_abs : |ωn - Real.sign ωn * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2)| =
      Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) - |ωn| := by
    have hlt : |ωn| < Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) := by
      have : |ωn| ^ 2 < ωn ^ 2 + 4 * tStar ^ 2 := by rw [sq_abs]; nlinarith
      exact (Real.lt_sqrt (abs_nonneg _)).mpr this
    rcases lt_or_gt_of_ne hω_ne with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
      rw [show ωn - (-1) * Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) =
          Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) + ωn by ring]
      rw [abs_of_pos (by linarith [abs_of_neg hneg])]
      ring
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]
      rw [abs_of_neg (by linarith [abs_of_pos hpos])]
      ring
  set x := |ωn| / (2 * tStar)
  set x₀ := Real.pi / (2 * β * tStar)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx_ge : x₀ ≤ x := by
    change Real.pi / (2 * β * tStar) ≤ |ωn| / (2 * tStar)
    have h1 : Real.pi / (2 * β * tStar) = (Real.pi / β) / (2 * tStar) := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right hω_ge (by positivity)
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx_ge
  have hnorm_G : tStar * ‖G_star tStar ωn‖ = Real.sqrt (1 + x ^ 2) - x := by
    unfold G_star
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      hsign_abs, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg htStar.le]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have hsqrt_scale : Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) / (2 * tStar) =
        Real.sqrt (1 + x ^ 2) := by
      have h2t : 0 < 2 * tStar := by positivity
      rw [← Real.sqrt_sq h2t.le, ← Real.sqrt_div (by positivity)]
      congr 1
      change (ωn ^ 2 + 4 * tStar ^ 2) / (2 * tStar) ^ 2 = 1 + (|ωn| / (2 * tStar)) ^ 2
      rw [div_pow, sq_abs]
      field_simp [htStar.ne']
      ring
    calc
      tStar * ((Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) - |ωn|) / (2 * tStar ^ 2))
        = Real.sqrt (ωn ^ 2 + 4 * tStar ^ 2) / (2 * tStar) - |ωn| / (2 * tStar) := by
          field_simp [htStar.ne']
      _ = Real.sqrt (1 + x ^ 2) - x := by rw [hsqrt_scale]
  have hrecip : ∀ y : ℝ, 0 ≤ y →
      Real.sqrt (1 + y ^ 2) - y = 1 / (Real.sqrt (1 + y ^ 2) + y) := by
    intro y hy
    have hpos : 0 < Real.sqrt (1 + y ^ 2) + y := by
      have : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith
    rw [eq_div_iff hpos.ne']
    have hsq : (Real.sqrt (1 + y ^ 2)) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hfx_nonneg : 0 ≤ Real.sqrt (1 + x ^ 2) - x := by
    rw [hrecip x hx_pos.le]
    positivity
  have hfx_le_fx0 : Real.sqrt (1 + x ^ 2) - x ≤ Real.sqrt (1 + x₀ ^ 2) - x₀ := by
    rw [hrecip x hx_pos.le, hrecip x₀ hx₀_pos.le]
    have hden0 : 0 < Real.sqrt (1 + x₀ ^ 2) + x₀ := by
      have : 0 < Real.sqrt (1 + x₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith
    apply one_div_le_one_div_of_le hden0
    have hsq_le : 1 + x₀ ^ 2 ≤ 1 + x ^ 2 := by nlinarith
    linarith [Real.sqrt_le_sqrt hsq_le]
  have hfx0_lt_one : Real.sqrt (1 + x₀ ^ 2) - x₀ < 1 := by
    rw [hrecip x₀ hx₀_pos.le, div_lt_one (by
      have : 0 < Real.sqrt (1 + x₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith)]
    have hge1 : 1 ≤ Real.sqrt (1 + x₀ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hfx0_nonneg : 0 ≤ Real.sqrt (1 + x₀ ^ 2) - x₀ := le_trans hfx_nonneg hfx_le_fx0
  refine ⟨?_, ?_⟩
  · have hsq : tStar ^ 2 * ‖G_star tStar ωn‖ ^ 2 = (Real.sqrt (1 + x ^ 2) - x) ^ 2 := by
      rw [← mul_pow, hnorm_G]
    rw [hsq]
    exact sq_le_sq' (by linarith) hfx_le_fx0
  · nlinarith

/-! ## Section 5: Global `β = 0` quench contraction for all `t > 0` (Gaussian–Bielecki norm) -/

/-- Exact integral identity `∫_0^T u * exp(α u^2) du = (exp(α T^2) - 1) / (2 α)`. -/
theorem integral_u_mul_exp_sq {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∫ u in (0 : ℝ)..T, u * Real.exp (α * u ^ 2) = (Real.exp (α * T ^ 2) - 1) / (2 * α) := by
  let F : ℝ → ℝ := fun u => Real.exp (α * u ^ 2) / (2 * α)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (u * Real.exp (α * u ^ 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => α * x ^ 2) (α * (2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul α
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (α * x ^ 2))
        (Real.exp (α * u ^ 2) * (α * (2 * u))) u := h1.exp
    have h3 : HasDerivAt F ((Real.exp (α * u ^ 2) * (α * (2 * u))) / (2 * α)) u :=
      h2.div_const (2 * α)
    have hsimp : Real.exp (α * u ^ 2) * (α * (2 * u)) / (2 * α) = u * Real.exp (α * u ^ 2) := by
      field_simp [hα.ne']
    rwa [hsimp] at h3
  have hint : IntervalIntegrable (fun u => u * Real.exp (α * u ^ 2)) volume 0 T :=
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, Real.exp_zero]
  ring

/-- Gaussian–Bielecki weighted supremum norm `sup_{T ∈ [0, t]} exp(-α T^2) ‖f(T)‖`. -/
noncomputable def gaussBieleckiNorm {E : Type*} [NormedAddCommGroup E]
    (α t : ℝ) (f : ℝ → E) : ℝ :=
  sSup ((fun T => Real.exp (-α * T ^ 2) * ‖f T‖) '' Set.Icc 0 t)

/-- Unweighted supremum norm `sup_{T ∈ [0, t]} ‖f(T)‖`. -/
noncomputable def supNormOn {E : Type*} [NormedAddCommGroup E]
    (t : ℝ) (f : ℝ → E) : ℝ :=
  sSup ((fun T => ‖f T‖) '' Set.Icc 0 t)

/-- Boundedness predicate on `[0, t]`. -/
def BoundedOnInterval {E : Type*} [NormedAddCommGroup E] (t : ℝ) (f : ℝ → E) : Prop :=
  ∃ B : ℝ, ∀ s ∈ Set.Icc 0 t, ‖f s‖ ≤ B

lemma boundedOnInterval_sub {E : Type*} [NormedAddCommGroup E] {t : ℝ} {f g : ℝ → E}
    (hf : BoundedOnInterval t f) (hg : BoundedOnInterval t g) :
    BoundedOnInterval t (fun s => f s - g s) := by
  obtain ⟨Bf, hBf⟩ := hf
  obtain ⟨Bg, hBg⟩ := hg
  refine ⟨Bf + Bg, fun s hs => ?_⟩
  exact le_trans (norm_sub_le _ _) (add_le_add (hBf s hs) (hBg s hs))

lemma gaussBieleckiNorm_nonneg {E : Type*} [NormedAddCommGroup E]
    {α t : ℝ} (ht : 0 ≤ t) {f : ℝ → E} (hb : BoundedOnInterval t f) (hα : 0 ≤ α) :
    0 ≤ gaussBieleckiNorm α t f := by
  obtain ⟨B, hB⟩ := hb
  have hB0 : 0 ≤ B := le_trans (norm_nonneg (f 0)) (hB 0 ⟨le_refl 0, ht⟩)
  have hbdd : BddAbove ((fun T => Real.exp (-α * T ^ 2) * ‖f T‖) '' Set.Icc 0 t) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    have hexp : Real.exp (-α * T ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg T])
    calc
      Real.exp (-α * T ^ 2) * ‖f T‖ ≤ 1 * B :=
        mul_le_mul hexp (hB T hT) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hmem : Real.exp (-α * (0 : ℝ) ^ 2) * ‖f 0‖ ∈
      (fun T => Real.exp (-α * T ^ 2) * ‖f T‖) '' Set.Icc 0 t :=
    ⟨0, ⟨le_refl 0, ht⟩, rfl⟩
  exact le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (le_csSup hbdd hmem)

/-- Pointwise bound by the Gaussian–Bielecki norm. -/
lemma le_gaussBieleckiNorm {E : Type*} [NormedAddCommGroup E]
    {α t T : ℝ} (hα : 0 ≤ α) (hT : T ∈ Set.Icc 0 t) {f : ℝ → E} (hb : BoundedOnInterval t f) :
    Real.exp (-α * T ^ 2) * ‖f T‖ ≤ gaussBieleckiNorm α t f := by
  obtain ⟨B, hB⟩ := hb
  have hbdd : BddAbove ((fun s => Real.exp (-α * s ^ 2) * ‖f s‖) '' Set.Icc 0 t) := by
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hexp : Real.exp (-α * s ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
    calc
      Real.exp (-α * s ^ 2) * ‖f s‖ ≤ 1 * max B 0 :=
        mul_le_mul hexp (le_trans (hB s hs) (le_max_left B 0)) (norm_nonneg _) zero_le_one
      _ = max B 0 := one_mul _
  exact le_csSup hbdd ⟨T, hT, rfl⟩

/-- Exact equivalence between the Gaussian–Bielecki norm and the unweighted supremum norm on
`[0, t]`: `‖f‖_{α, t} ≤ ‖f‖_{0, t} ≤ exp(α t^2) * ‖f‖_{α, t}`. -/
theorem gaussBieleckiNorm_unweighted_equiv {E : Type*} [NormedAddCommGroup E]
    {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) {f : ℝ → E} (hb : BoundedOnInterval t f) :
    gaussBieleckiNorm α t f ≤ supNormOn t f ∧
    supNormOn t f ≤ Real.exp (α * t ^ 2) * gaussBieleckiNorm α t f := by
  obtain ⟨B, hB⟩ := hb
  have hne : ((fun T => Real.exp (-α * T ^ 2) * ‖f T‖) '' Set.Icc 0 t).Nonempty :=
    ⟨_, 0, ⟨le_refl 0, ht⟩, rfl⟩
  have hne0 : ((fun T => ‖f T‖) '' Set.Icc 0 t).Nonempty :=
    ⟨_, 0, ⟨le_refl 0, ht⟩, rfl⟩
  have hbdd0 : BddAbove ((fun T => ‖f T‖) '' Set.Icc 0 t) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    exact hB T hT
  refine ⟨?_, ?_⟩
  · apply csSup_le hne
    rintro _ ⟨T, hT, rfl⟩
    have hexp : Real.exp (-α * T ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg T])
    calc
      Real.exp (-α * T ^ 2) * ‖f T‖ ≤ 1 * ‖f T‖ :=
        mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ = ‖f T‖ := one_mul _
      _ ≤ supNormOn t f := le_csSup hbdd0 ⟨T, hT, rfl⟩
  · apply csSup_le hne0
    rintro _ ⟨T, hT, rfl⟩
    have hpt := le_gaussBieleckiNorm hα hT ⟨B, hB⟩
    have hT2 : T ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hT.1]) hT.2
    have hexp_le : Real.exp (α * T ^ 2) ≤ Real.exp (α * t ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT2 hα)
    have hcancel : Real.exp (α * T ^ 2) * (Real.exp (-α * T ^ 2) * ‖f T‖) = ‖f T‖ := by
      rw [← mul_assoc, ← Real.exp_add]
      have : α * T ^ 2 + -α * T ^ 2 = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    calc
      ‖f T‖ = Real.exp (α * T ^ 2) * (Real.exp (-α * T ^ 2) * ‖f T‖) := hcancel.symm
      _ ≤ Real.exp (α * T ^ 2) * gaussBieleckiNorm α t f :=
          mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
      _ ≤ Real.exp (α * t ^ 2) * gaussBieleckiNorm α t f :=
          mul_le_mul_of_nonneg_right hexp_le (gaussBieleckiNorm_nonneg ht ⟨B, hB⟩ hα)

/-- General Gaussian–Bielecki contraction theorem for any causal Lipschitz operator `Φ`:
if `‖Φ Δ₁ T - Φ Δ₂ T‖ ≤ C * ∫_0^T u * sup_{s ∈ [0, u]} ‖Δ₁ s - Δ₂ s‖ du` for all `T ∈ [0, t]`,
then `‖Φ Δ₁ - Φ Δ₂‖_{α, t} ≤ (C / (2 α)) * ‖Δ₁ - Δ₂‖_{α, t}`. -/
theorem gaussBielecki_contraction {E : Type*} [NormedAddCommGroup E]
    (Φ : (ℝ → E) → (ℝ → E)) {C α t : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (ht : 0 ≤ t)
    {Δ₁ Δ₂ : ℝ → E} (hb : BoundedOnInterval t (fun s => Δ₁ s - Δ₂ s))
    (hlip : ∀ T ∈ Set.Icc 0 t,
      ‖Φ Δ₁ T - Φ Δ₂ T‖ ≤
        C * ∫ u in (0 : ℝ)..T, u * supNormOn u (fun s => Δ₁ s - Δ₂ s)) :
    gaussBieleckiNorm α t (fun T => Φ Δ₁ T - Φ Δ₂ T) ≤
      (C / (2 * α)) * gaussBieleckiNorm α t (fun T => Δ₁ T - Δ₂ T) := by
  set f : ℝ → E := fun s => Δ₁ s - Δ₂ s
  set M := gaussBieleckiNorm α t f
  have hM_nonneg : 0 ≤ M := gaussBieleckiNorm_nonneg ht hb hα.le
  obtain ⟨B, hB⟩ := hb
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg (f 0)) (hB 0 ⟨le_refl 0, ht⟩)
  -- Helper: `supNormOn u f` is nonnegative, monotone in `u ∈ [0, t]`, and bounded by `exp(α u^2) * M`
  have hsup_bdd : ∀ u ∈ Set.Icc 0 t, BddAbove ((fun s => ‖f s‖) '' Set.Icc 0 u) := by
    intro u hu
    refine ⟨B, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hB s ⟨hs.1, le_trans hs.2 hu.2⟩
  have hsup_nonneg : ∀ u ∈ Set.Icc 0 t, 0 ≤ supNormOn u f := by
    intro u hu
    exact le_trans (norm_nonneg (f 0)) (le_csSup (hsup_bdd u hu) ⟨0, ⟨le_refl 0, hu.1⟩, rfl⟩)
  have hsup_mono : MonotoneOn (fun u => supNormOn u f) (Set.Icc 0 t) := by
    intro u₁ hu₁ u₂ hu₂ hle
    have hne1 : ((fun s => ‖f s‖) '' Set.Icc 0 u₁).Nonempty :=
      ⟨‖f 0‖, 0, ⟨le_refl 0, hu₁.1⟩, rfl⟩
    apply csSup_le_csSup (hsup_bdd u₂ hu₂) hne1
    exact Set.image_mono (Set.Icc_subset_Icc_right hle)
  have hsup_le : ∀ u ∈ Set.Icc 0 t, supNormOn u f ≤ Real.exp (α * u ^ 2) * M := by
    intro u hu
    have hneu : ((fun s => ‖f s‖) '' Set.Icc 0 u).Nonempty :=
      ⟨‖f 0‖, 0, ⟨le_refl 0, hu.1⟩, rfl⟩
    apply csSup_le hneu
    rintro _ ⟨s, hs, rfl⟩
    have hs_in : s ∈ Set.Icc 0 t := ⟨hs.1, le_trans hs.2 hu.2⟩
    have hpt := le_gaussBieleckiNorm hα.le hs_in ⟨B, hB⟩
    have hs2 : s ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith [hs.1, hu.1]) hs.2
    have hexp_le : Real.exp (α * s ^ 2) ≤ Real.exp (α * u ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs2 hα.le)
    have hcancel : Real.exp (α * s ^ 2) * (Real.exp (-α * s ^ 2) * ‖f s‖) = ‖f s‖ := by
      rw [← mul_assoc, ← Real.exp_add]
      have : α * s ^ 2 + -α * s ^ 2 = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    calc
      ‖f s‖ = Real.exp (α * s ^ 2) * (Real.exp (-α * s ^ 2) * ‖f s‖) := hcancel.symm
      _ ≤ Real.exp (α * s ^ 2) * M := mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
      _ ≤ Real.exp (α * u ^ 2) * M := mul_le_mul_of_nonneg_right hexp_le hM_nonneg
  -- Bound `exp(-α T^2) ‖Φ Δ₁ T - Φ Δ₂ T‖` for each `T ∈ [0, t]`
  have hne : ((fun T => Real.exp (-α * T ^ 2) * ‖Φ Δ₁ T - Φ Δ₂ T‖) '' Set.Icc 0 t).Nonempty :=
    ⟨_, 0, ⟨le_refl 0, ht⟩, rfl⟩
  apply csSup_le hne
  rintro _ ⟨T, hT, rfl⟩
  have hmono_prod : MonotoneOn (fun u => u * supNormOn u f) (Set.Icc 0 T) := by
    intro u₁ hu₁ u₂ hu₂ hle
    have hu₁' : u₁ ∈ Set.Icc 0 t := ⟨hu₁.1, le_trans hu₁.2 hT.2⟩
    have hu₂' : u₂ ∈ Set.Icc 0 t := ⟨hu₂.1, le_trans hu₂.2 hT.2⟩
    exact mul_le_mul hle (hsup_mono hu₁' hu₂' hle) (hsup_nonneg u₁ hu₁') hu₂.1
  have hint_lhs : IntervalIntegrable (fun u => u * supNormOn u f) volume 0 T := by
    exact (hmono_prod.mono (by rw [Set.uIcc_of_le hT.1])).intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun u => u * (Real.exp (α * u ^ 2) * M)) volume 0 T :=
    (continuous_id.mul
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
        continuous_const)).intervalIntegrable 0 T
  have hint_mono :
      ∫ u in (0 : ℝ)..T, u * supNormOn u f ≤
        ∫ u in (0 : ℝ)..T, u * (Real.exp (α * u ^ 2) * M) := by
    apply intervalIntegral.integral_mono_on hT.1 hint_lhs hint_rhs
    intro u hu
    exact mul_le_mul_of_nonneg_left (hsup_le u ⟨hu.1, le_trans hu.2 hT.2⟩) hu.1
  have hint_eval :
      ∫ u in (0 : ℝ)..T, u * (Real.exp (α * u ^ 2) * M) =
        M * ((Real.exp (α * T ^ 2) - 1) / (2 * α)) := by
    have hpull : (fun u : ℝ => u * (Real.exp (α * u ^ 2) * M)) =
        fun u => M * (u * Real.exp (α * u ^ 2)) := by
      ext u; ring
    rw [hpull, intervalIntegral.integral_const_mul, integral_u_mul_exp_sq hα T]
  have hpt_bound : ‖Φ Δ₁ T - Φ Δ₂ T‖ ≤ C * M * (Real.exp (α * T ^ 2) / (2 * α)) := by
    calc
      ‖Φ Δ₁ T - Φ Δ₂ T‖
        ≤ C * ∫ u in (0 : ℝ)..T, u * supNormOn u f := hlip T hT
      _ ≤ C * ∫ u in (0 : ℝ)..T, u * (Real.exp (α * u ^ 2) * M) :=
          mul_le_mul_of_nonneg_left hint_mono hC
      _ = C * (M * ((Real.exp (α * T ^ 2) - 1) / (2 * α))) := by rw [hint_eval]
      _ ≤ C * (M * (Real.exp (α * T ^ 2) / (2 * α))) := by
          have : (Real.exp (α * T ^ 2) - 1) / (2 * α) ≤ Real.exp (α * T ^ 2) / (2 * α) := by
            gcongr; linarith
          gcongr
      _ = C * M * (Real.exp (α * T ^ 2) / (2 * α)) := by ring
  have hcancel : Real.exp (-α * T ^ 2) * Real.exp (α * T ^ 2) = 1 := by
    rw [← Real.exp_add]
    have : -α * T ^ 2 + α * T ^ 2 = 0 := by ring
    rw [this, Real.exp_zero]
  calc
    Real.exp (-α * T ^ 2) * ‖Φ Δ₁ T - Φ Δ₂ T‖
      ≤ Real.exp (-α * T ^ 2) * (C * M * (Real.exp (α * T ^ 2) / (2 * α))) :=
        mul_le_mul_of_nonneg_left hpt_bound (Real.exp_pos _).le
    _ = (Real.exp (-α * T ^ 2) * Real.exp (α * T ^ 2)) * (C / (2 * α) * M) := by ring
    _ = (C / (2 * α)) * M := by rw [hcancel, one_mul]

/-- At `α = 2 C` (`C > 0`), `Φ` is a strict `1/2`-contraction (in fact a `1/4`-contraction) in the
Gaussian–Bielecki norm for ALL `t > 0`, with exact unweighted conversion factor `exp(2 C t^2)`. -/
theorem gaussBielecki_half_contraction_and_unweighted {E : Type*} [NormedAddCommGroup E]
    (Φ : (ℝ → E) → (ℝ → E)) {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    {Δ₁ Δ₂ : ℝ → E}
    (hb : BoundedOnInterval t (fun s => Δ₁ s - Δ₂ s))
    (hbΦ : BoundedOnInterval t (fun s => Φ Δ₁ s - Φ Δ₂ s))
    (hlip : ∀ T ∈ Set.Icc 0 t,
      ‖Φ Δ₁ T - Φ Δ₂ T‖ ≤
        C * ∫ u in (0 : ℝ)..T, u * supNormOn u (fun s => Δ₁ s - Δ₂ s)) :
    gaussBieleckiNorm (2 * C) t (fun T => Φ Δ₁ T - Φ Δ₂ T) ≤
      (1 / 2 : ℝ) * gaussBieleckiNorm (2 * C) t (fun T => Δ₁ T - Δ₂ T) ∧
    supNormOn t (fun T => Φ Δ₁ T - Φ Δ₂ T) ≤
      Real.exp (2 * C * t ^ 2) * ((1 / 2 : ℝ) * supNormOn t (fun T => Δ₁ T - Δ₂ T)) := by
  have hα : 0 < 2 * C := by positivity
  have hcon := gaussBielecki_contraction Φ hC.le hα ht.le hb hlip
  have hfactor : C / (2 * (2 * C)) = 1 / 4 := by field_simp [hC.ne']; ring
  rw [hfactor] at hcon
  have hM_nonneg : 0 ≤ gaussBieleckiNorm (2 * C) t (fun T => Δ₁ T - Δ₂ T) :=
    gaussBieleckiNorm_nonneg ht.le hb hα.le
  have hhalf : gaussBieleckiNorm (2 * C) t (fun T => Φ Δ₁ T - Φ Δ₂ T) ≤
      (1 / 2 : ℝ) * gaussBieleckiNorm (2 * C) t (fun T => Δ₁ T - Δ₂ T) := by
    linarith
  obtain ⟨hle1, _⟩ := gaussBieleckiNorm_unweighted_equiv hα.le ht.le hb
  obtain ⟨_, hle2⟩ := gaussBieleckiNorm_unweighted_equiv hα.le ht.le hbΦ
  refine ⟨hhalf, ?_⟩
  calc
    supNormOn t (fun T => Φ Δ₁ T - Φ Δ₂ T)
      ≤ Real.exp (2 * C * t ^ 2) * gaussBieleckiNorm (2 * C) t (fun T => Φ Δ₁ T - Φ Δ₂ T) := hle2
    _ ≤ Real.exp (2 * C * t ^ 2) *
          ((1 / 2 : ℝ) * gaussBieleckiNorm (2 * C) t (fun T => Δ₁ T - Δ₂ T)) :=
        mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
    _ ≤ Real.exp (2 * C * t ^ 2) * ((1 / 2 : ℝ) * supNormOn t (fun T => Δ₁ T - Δ₂ T)) := by
        gcongr

/-- Iterated `r`-step unweighted error decay `exp(2 C t^2) * (1/2)^r` for all `t > 0` and `r : ℕ`. -/
theorem gaussBielecki_iterated_unweighted_bound {E : Type*} [NormedAddCommGroup E]
    (Φ : (ℝ → E) → (ℝ → E)) {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    (hpres : ∀ Δ, BoundedOnInterval t Δ → BoundedOnInterval t (Φ Δ))
    (hlip : ∀ Δ₁ Δ₂, BoundedOnInterval t Δ₁ → BoundedOnInterval t Δ₂ →
      ∀ T ∈ Set.Icc 0 t,
        ‖Φ Δ₁ T - Φ Δ₂ T‖ ≤
          C * ∫ u in (0 : ℝ)..T, u * supNormOn u (fun s => Δ₁ s - Δ₂ s))
    {Δ₁ Δ₂ : ℝ → E} (h₁ : BoundedOnInterval t Δ₁) (h₂ : BoundedOnInterval t Δ₂) (r : ℕ) :
    supNormOn t (fun T => Φ^[r] Δ₁ T - Φ^[r] Δ₂ T) ≤
      Real.exp (2 * C * t ^ 2) * (1 / 2 : ℝ) ^ r * supNormOn t (fun T => Δ₁ T - Δ₂ T) := by
  have hα : 0 < 2 * C := by positivity
  have hiter_bdd : ∀ k : ℕ, BoundedOnInterval t (Φ^[k] Δ₁) ∧ BoundedOnInterval t (Φ^[k] Δ₂) := by
    intro k
    induction k with
    | zero => exact ⟨h₁, h₂⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨hpres _ ih.1, hpres _ ih.2⟩
  have hiter_gb : ∀ k : ℕ,
      gaussBieleckiNorm (2 * C) t (fun T => Φ^[k] Δ₁ T - Φ^[k] Δ₂ T) ≤
        (1 / 2 : ℝ) ^ k * gaussBieleckiNorm (2 * C) t (fun T => Δ₁ T - Δ₂ T) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hk := hiter_bdd k
      have hstep := (gaussBielecki_half_contraction_and_unweighted Φ hC ht
        (boundedOnInterval_sub hk.1 hk.2)
        (boundedOnInterval_sub (hpres _ hk.1) (hpres _ hk.2))
        (hlip _ _ hk.1 hk.2)).1
      calc
        gaussBieleckiNorm (2 * C) t (fun T => Φ (Φ^[k] Δ₁) T - Φ (Φ^[k] Δ₂) T)
          ≤ (1 / 2 : ℝ) * gaussBieleckiNorm (2 * C) t (fun T => Φ^[k] Δ₁ T - Φ^[k] Δ₂ T) := hstep
        _ ≤ (1 / 2 : ℝ) *
              ((1 / 2 : ℝ) ^ k * gaussBieleckiNorm (2 * C) t (fun T => Δ₁ T - Δ₂ T)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * gaussBieleckiNorm (2 * C) t (fun T => Δ₁ T - Δ₂ T) := by
            rw [pow_succ']; ring
  have hr := hiter_bdd r
  obtain ⟨hle1, _⟩ := gaussBieleckiNorm_unweighted_equiv hα.le ht.le (boundedOnInterval_sub h₁ h₂)
  obtain ⟨_, hle2⟩ := gaussBieleckiNorm_unweighted_equiv hα.le ht.le (boundedOnInterval_sub hr.1 hr.2)
  calc
    supNormOn t (fun T => Φ^[r] Δ₁ T - Φ^[r] Δ₂ T)
      ≤ Real.exp (2 * C * t ^ 2) *
          gaussBieleckiNorm (2 * C) t (fun T => Φ^[r] Δ₁ T - Φ^[r] Δ₂ T) := hle2
    _ ≤ Real.exp (2 * C * t ^ 2) *
          ((1 / 2 : ℝ) ^ r * gaussBieleckiNorm (2 * C) t (fun T => Δ₁ T - Δ₂ T)) :=
        mul_le_mul_of_nonneg_left (hiter_gb r) (Real.exp_pos _).le
    _ ≤ Real.exp (2 * C * t ^ 2) *
          ((1 / 2 : ℝ) ^ r * supNormOn t (fun T => Δ₁ T - Δ₂ T)) := by gcongr
    _ = Real.exp (2 * C * t ^ 2) * (1 / 2 : ℝ) ^ r * supNormOn t (fun T => Δ₁ T - Δ₂ T) := by ring

end ImpurityComplexity
