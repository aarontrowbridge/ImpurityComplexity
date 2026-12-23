import ImpurityComplexity.DMFTFullLemma
import ImpurityComplexity.DMFTFullKeldysh
import ImpurityComplexity.DMFTFullBaths
import ImpurityComplexity.BQPHardness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Theorem 8: Lorentzian bath broadening and contour stability

This module proves the hybridization kernel difference bound between a discrete fermionic bath
with energies `ε_p` (`|ε_p| ≥ Δ_min > 0`) and weights `w_p ≥ 0` and its strictly continuous,
real-analytic width-`γ` Lorentzian broadening
`Γ_γ(ω) = ∑_p w_p * γ / ((ω - ε_p)^2 + γ^2)` (normalized by `∫ Γ_γ(ω) dω / π = ∑_p w_p`),
and composes it with Lemma 2 (`Hyb.stability_continuum`, `Hyb.stability_spec`, and multi-channel
`Hyb.stability_channels`) and the BQP readout separation (`bqp_decision_gap`).

Main results:
1. `lorentzian_level_sub_le`: pointwise single-level bound
   `‖∫ (γ/π)/((ω - ε₀)^2 + γ^2) * level Cl q ω dω - level Cl q ε₀‖ ≤ 4 γ (T + 1 / Δ_min)`
   uniformly in `β ≥ 0` whenever `|ε₀| ≥ Δ_min > 0` and `|(Cl.z q.1 - Cl.z q.2).re| ≤ T`
   (plus the gap-free variant `lorentzian_level_sub_le_ungapped` with bound `2 γ (T + Cl.β)`).
2. `lorentzian_kernel_L1_sub_le` & `lorentzian_kernel_L1_sub_le_keldysh`: `L¹(C × C)` kernel bound
   `‖specL1 Cl (lorentzianMeasure ε w γ) - specL1 Cl (discreteMeasure ε w)‖ ≤ 4 L_C^2 W γ (T + 1/Δ_min)`.
3. `lorentzian_correlator_stability_continuum` & `theorem_eight_lorentzian_bath_stability_keldysh`:
   unconditional composition with `Hyb.stability_continuum` giving `Z_lor ≠ 0` and
   `‖C_lor[X] - C_disc[X]‖ ≤ δ / 2 ≤ δ` at `γ = δ / (32 L_C^2 L V^2 (T + 1 / Δ_min))`.
4. `theorem_eight_lorentzian_bqp_decision_gap`: composition with `bqp_decision_gap` preserving
   the `±7/30` YES/NO separation for the continuous Lorentzian bath.
5. `lorentzian_channels_stability`: multi-orbital (`Fin m`) extension with matrix spectral density
   `Γ_γ(ω) = ∑_p V_p V_p† γ / ((ω - ω_p)^2 + γ^2)` composed with `Hyb.stability_channels`.
6. `lorentzian_stability_witness`: concrete nontrivial witness on `keldysh 1 1` (`Fin 2` impurity).
-/

namespace ImpurityComplexity

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal

/-! ### 1. Elementary calculus bounds on the thermal factor `g_{β,τ}(ω) = e^{τω} / (1 + e^{βω})` -/

section ThermalKernel

/-- The elementary exponential bound `u e^{-u} ≤ 1/2` for all `u : ℝ` (using `e ≥ 2`). -/
lemma mul_exp_neg_le_half (u : ℝ) : u * Real.exp (-u) ≤ 1 / 2 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h1 : u ≤ Real.exp (u - 1) := by
    have := Real.add_one_le_exp (u - 1)
    linarith
  have h2 : Real.exp (u - 1) * Real.exp (-u) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_add, show u - 1 + -u = -1 by ring, Real.exp_neg]
  have h3 : u * Real.exp (-u) ≤ (Real.exp 1)⁻¹ := by
    calc u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (Real.exp 1)⁻¹ := h2
  have h4 : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he2
  linarith

/-- The elementary exponential bound `u^2 e^{-u} ≤ 1` for `u ≥ 0`. -/
lemma sq_mul_exp_neg_le_one {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 1 := by
  have h := mul_exp_neg_le_half (u / 2)
  have hnn : 0 ≤ (u / 2) * Real.exp (-(u / 2)) := by positivity
  have hsq : ((u / 2) * Real.exp (-(u / 2))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
  have heq : ((u / 2) * Real.exp (-(u / 2))) ^ 2 = (u ^ 2 * Real.exp (-u)) / 4 := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    have : ((2 : ℕ) : ℝ) * -(u / 2) = -u := by push_cast; ring
    rw [this]; ring
  rw [heq] at hsq
  linarith

/-- The thermal factor `g_{β,τ}(ω) = e^{τω} / (1 + e^{βω})`. -/
def thermalKernel (β τ ω : ℝ) : ℝ :=
  Real.exp (τ * ω) / (1 + Real.exp (β * ω))

/-- First derivative of `thermalKernel β τ` in `ω`. -/
def thermalKernelDeriv1 (β τ ω : ℝ) : ℝ :=
  (τ - β * (Real.exp (β * ω) / (1 + Real.exp (β * ω)))) * thermalKernel β τ ω

/-- Second derivative of `thermalKernel β τ` in `ω`. -/
def thermalKernelDeriv2 (β τ ω : ℝ) : ℝ :=
  ((τ - β * (Real.exp (β * ω) / (1 + Real.exp (β * ω)))) ^ 2 -
    β ^ 2 * (Real.exp (β * ω) / (1 + Real.exp (β * ω))) * (1 / (1 + Real.exp (β * ω)))) *
    thermalKernel β τ ω

lemma thermalKernel_nonneg (β τ ω : ℝ) : 0 ≤ thermalKernel β τ ω := by
  unfold thermalKernel; positivity

lemma thermalKernel_le_one {β τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ β) (ω : ℝ) :
    thermalKernel β τ ω ≤ 1 := by
  unfold thermalKernel
  have hden : 0 < 1 + Real.exp (β * ω) := by positivity
  rw [div_le_one hden]
  rcases le_total 0 ω with hω | hω
  · have h1 : Real.exp (τ * ω) ≤ Real.exp (β * ω) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hτ hω)
    linarith
  · have h1 : Real.exp (τ * ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h0 hω)
    have h2 : 0 < Real.exp (β * ω) := Real.exp_pos _
    linarith

lemma thermalKernel_neg (β τ ω : ℝ) :
    thermalKernel β τ (-ω) = thermalKernel β (β - τ) ω := by
  unfold thermalKernel
  have h1 : 0 < Real.exp (β * ω) := Real.exp_pos _
  have h2 : 0 < 1 + Real.exp (β * (-ω)) := by positivity
  have h3 : 0 < 1 + Real.exp (β * ω) := by positivity
  rw [div_eq_div_iff h2.ne' h3.ne']
  have he1 : Real.exp (τ * -ω) * Real.exp (β * ω) = Real.exp ((β - τ) * ω) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp ((β - τ) * ω) * Real.exp (β * -ω) = Real.exp (τ * -ω) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination he1 - he2

lemma thermalKernelDeriv1_neg (β τ ω : ℝ) :
    thermalKernelDeriv1 β τ (-ω) = -thermalKernelDeriv1 β (β - τ) ω := by
  unfold thermalKernelDeriv1
  rw [thermalKernel_neg]
  have h1 : 0 < 1 + Real.exp (β * (-ω)) := by positivity
  have h2 : 0 < 1 + Real.exp (β * ω) := by positivity
  have hp : Real.exp (β * (-ω)) / (1 + Real.exp (β * (-ω))) =
      1 - Real.exp (β * ω) / (1 + Real.exp (β * ω)) := by
    have he : Real.exp (β * (-ω)) * Real.exp (β * ω) = 1 := by
      rw [← Real.exp_add]; simp [mul_neg]
    rw [eq_sub_iff_add_eq, div_add_div _ _ h1.ne' h2.ne', div_eq_one_iff_eq (mul_pos h1 h2).ne']
    linear_combination he
  rw [hp]; ring

lemma thermalKernelDeriv2_neg (β τ ω : ℝ) :
    thermalKernelDeriv2 β τ (-ω) = thermalKernelDeriv2 β (β - τ) ω := by
  unfold thermalKernelDeriv2
  rw [thermalKernel_neg]
  have h1 : 0 < 1 + Real.exp (β * (-ω)) := by positivity
  have h2 : 0 < 1 + Real.exp (β * ω) := by positivity
  have he : Real.exp (β * (-ω)) * Real.exp (β * ω) = 1 := by
    rw [← Real.exp_add]; simp [mul_neg]
  have hp : Real.exp (β * (-ω)) / (1 + Real.exp (β * (-ω))) =
      1 - Real.exp (β * ω) / (1 + Real.exp (β * ω)) := by
    rw [eq_sub_iff_add_eq, div_add_div _ _ h1.ne' h2.ne', div_eq_one_iff_eq (mul_pos h1 h2).ne']
    linear_combination he
  have hq : 1 / (1 + Real.exp (β * (-ω))) = Real.exp (β * ω) / (1 + Real.exp (β * ω)) := by
    rw [div_eq_div_iff h1.ne' h2.ne']
    linear_combination -he
  have hpq : (1 - Real.exp (β * ω) / (1 + Real.exp (β * ω))) = 1 / (1 + Real.exp (β * ω)) := by
    field_simp [h2.ne']; ring
  rw [hp, hq, hpq]
  have h3 : (τ - β * (1 / (1 + Real.exp (β * ω)))) =
      -((β - τ) - β * (Real.exp (β * ω) / (1 + Real.exp (β * ω)))) := by
    field_simp [h2.ne']; ring
  rw [h3]; ring

lemma hasDerivAt_thermalKernel (β τ ω : ℝ) :
    HasDerivAt (thermalKernel β τ) (thermalKernelDeriv1 β τ ω) ω := by
  have hnum : HasDerivAt (fun x => Real.exp (τ * x)) (Real.exp (τ * ω) * τ) ω := by
    have h1 : HasDerivAt (fun x => τ * x) τ ω := by
      simpa using (hasDerivAt_id ω).const_mul τ
    simpa using h1.exp
  have hden : HasDerivAt (fun x => 1 + Real.exp (β * x)) (Real.exp (β * ω) * β) ω := by
    have h1 : HasDerivAt (fun x => β * x) β ω := by
      simpa using (hasDerivAt_id ω).const_mul β
    simpa only [zero_add] using (h1.exp).const_add (1 : ℝ)
  have hpos : (1 + Real.exp (β * ω)) ≠ 0 := by positivity
  have hq := hnum.div hden hpos
  refine hq.congr_deriv ?_
  unfold thermalKernelDeriv1 thermalKernel
  field_simp [hpos]

lemma hasDerivAt_thermalKernelDeriv1 (β τ ω : ℝ) :
    HasDerivAt (thermalKernelDeriv1 β τ) (thermalKernelDeriv2 β τ ω) ω := by
  have hpos : (1 + Real.exp (β * ω)) ≠ 0 := by positivity
  have hexp : HasDerivAt (fun x => Real.exp (β * x)) (Real.exp (β * ω) * β) ω := by
    have h1 : HasDerivAt (fun x => β * x) β ω := by
      simpa using (hasDerivAt_id ω).const_mul β
    simpa using h1.exp
  have hden : HasDerivAt (fun x => 1 + Real.exp (β * x)) (Real.exp (β * ω) * β) ω :=
    hexp.const_add (1 : ℝ)
  have hp : HasDerivAt (fun x => Real.exp (β * x) / (1 + Real.exp (β * x)))
      ((Real.exp (β * ω) * β * (1 + Real.exp (β * ω)) -
        Real.exp (β * ω) * (Real.exp (β * ω) * β)) / (1 + Real.exp (β * ω)) ^ 2) ω :=
    hexp.div hden hpos
  have hf : HasDerivAt (fun x => τ - β * (Real.exp (β * x) / (1 + Real.exp (β * x))))
      (0 - β * ((Real.exp (β * ω) * β * (1 + Real.exp (β * ω)) -
        Real.exp (β * ω) * (Real.exp (β * ω) * β)) / (1 + Real.exp (β * ω)) ^ 2)) ω :=
    (hasDerivAt_const ω τ).sub (hp.const_mul β)
  have hprod := hf.mul (hasDerivAt_thermalKernel β τ ω)
  refine hprod.congr_deriv ?_
  unfold thermalKernelDeriv2 thermalKernelDeriv1 thermalKernel
  field_simp [hpos]
  ring

lemma continuous_thermalKernelDeriv2 (β τ : ℝ) : Continuous (thermalKernelDeriv2 β τ) := by
  unfold thermalKernelDeriv2 thermalKernel
  have hne : ∀ ω : ℝ, 1 + Real.exp (β * ω) ≠ 0 := fun _ => by positivity
  fun_prop (disch := assumption)

/-- For `ω > 0` and `0 ≤ τ ≤ β`, `|g'_{β,τ}(ω)| ≤ 1 / (2 ω)`. -/
lemma abs_thermalKernelDeriv1_le_inv_pos {β τ ω : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ β) (hω : 0 < ω) :
    |thermalKernelDeriv1 β τ ω| ≤ 1 / (2 * ω) := by
  have hβ : 0 ≤ β := h0.trans hτ
  set s := β - τ
  have hs : 0 ≤ s := sub_nonneg.mpr hτ
  set p := Real.exp (β * ω) / (1 + Real.exp (β * ω))
  set q := 1 / (1 + Real.exp (β * ω))
  have hden : 0 < 1 + Real.exp (β * ω) := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one hden]; linarith
  have hq0 : 0 ≤ q := by positivity
  have hq_exp : q ≤ Real.exp (-(β * ω)) := by
    simp only [q, one_div]
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (by linarith)
  have hg : thermalKernel β τ ω = Real.exp (-(s * ω)) * p := by
    unfold thermalKernel
    have he : Real.exp (τ * ω) = Real.exp (-(s * ω)) * Real.exp (β * ω) := by
      rw [← Real.exp_add]; congr 1; simp only [s]; ring
    rw [he, mul_div_assoc]
  have hcoef : τ - β * p = β * q - s := by
    have hpq : p + q = 1 := by
      simp only [p, q]; field_simp [hden.ne']; ring
    simp only [s]; linear_combination -β * hpq
  have hexp_s : Real.exp (-(s * ω)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hmain : |thermalKernelDeriv1 β τ ω| = |β * q - s| * (Real.exp (-(s * ω)) * p) := by
    rw [thermalKernelDeriv1, hg, hcoef, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hp0)]
  rw [hmain]
  have h1 : β * Real.exp (-(β * ω)) ≤ 1 / (2 * ω) := by
    have hm := mul_exp_neg_le_half (β * ω)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : s * Real.exp (-(s * ω)) ≤ 1 / (2 * ω) := by
    have hm := mul_exp_neg_le_half (s * ω)
    rw [le_div_iff₀ (by positivity)]
    linarith
  rcases le_total s (β * q) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    calc (β * q - s) * (Real.exp (-(s * ω)) * p)
        ≤ (β * q) * (1 * 1) := by
          have hsub : β * q - s ≤ β * q := by linarith
          have hp_le : Real.exp (-(s * ω)) * p ≤ 1 * 1 :=
            mul_le_mul hexp_s hp1 hp0 zero_le_one
          exact mul_le_mul hsub hp_le (by positivity) (by positivity)
      _ = β * q := by ring
      _ ≤ β * Real.exp (-(β * ω)) := mul_le_mul_of_nonneg_left hq_exp hβ
      _ ≤ 1 / (2 * ω) := h1
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    calc (s - β * q) * (Real.exp (-(s * ω)) * p)
        ≤ s * (Real.exp (-(s * ω)) * 1) := by
          have hsub : s - β * q ≤ s := by
            have : 0 ≤ β * q := by positivity
            linarith
          have hp_le : Real.exp (-(s * ω)) * p ≤ Real.exp (-(s * ω)) * 1 :=
            mul_le_mul_of_nonneg_left hp1 (Real.exp_pos _).le
          exact mul_le_mul hsub hp_le (by positivity) hs
      _ = s * Real.exp (-(s * ω)) := by ring
      _ ≤ 1 / (2 * ω) := h2

/-- For `ω ≠ 0` and `0 ≤ τ ≤ β`, `|g'_{β,τ}(ω)| ≤ 1 / (2 |ω|)`. -/
lemma abs_thermalKernelDeriv1_le_inv {β τ ω : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ β) (hω : ω ≠ 0) :
    |thermalKernelDeriv1 β τ ω| ≤ 1 / (2 * |ω|) := by
  rcases lt_or_gt_of_ne hω with hlt | hgt
  · have hneg : 0 < -ω := neg_pos.mpr hlt
    have heq : thermalKernelDeriv1 β τ ω = -thermalKernelDeriv1 β (β - τ) (-ω) := by
      have := thermalKernelDeriv1_neg β τ (-ω)
      simpa using this
    rw [heq, abs_neg, abs_of_neg hlt]
    exact abs_thermalKernelDeriv1_le_inv_pos (sub_nonneg.mpr hτ) (by linarith) hneg
  · rw [abs_of_pos hgt]
    exact abs_thermalKernelDeriv1_le_inv_pos h0 hτ hgt

/-- For `ω > 0` and `0 ≤ τ ≤ β`, `|g''_{β,τ}(ω)| ≤ 1 / ω^2`. -/
lemma abs_thermalKernelDeriv2_le_inv_sq_pos {β τ ω : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ β) (hω : 0 < ω) :
    |thermalKernelDeriv2 β τ ω| ≤ 1 / ω ^ 2 := by
  have hβ : 0 ≤ β := h0.trans hτ
  set s := β - τ
  have hs : 0 ≤ s := sub_nonneg.mpr hτ
  set p := Real.exp (β * ω) / (1 + Real.exp (β * ω))
  set q := 1 / (1 + Real.exp (β * ω))
  have hden : 0 < 1 + Real.exp (β * ω) := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one hden]; linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [div_le_one hden]; linarith [Real.exp_pos (β * ω)]
  have hq_exp : q ≤ Real.exp (-(β * ω)) := by
    simp only [q, one_div]
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (by linarith)
  have hg : thermalKernel β τ ω = Real.exp (-(s * ω)) * p := by
    unfold thermalKernel
    have he : Real.exp (τ * ω) = Real.exp (-(s * ω)) * Real.exp (β * ω) := by
      rw [← Real.exp_add]; congr 1; simp only [s]; ring
    rw [he, mul_div_assoc]
  have hcoef : τ - β * p = β * q - s := by
    have hpq : p + q = 1 := by
      simp only [p, q]; field_simp [hden.ne']; ring
    simp only [s]; linear_combination -β * hpq
  have hexp_s : Real.exp (-(s * ω)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : β ^ 2 * Real.exp (-(β * ω)) ≤ 1 / ω ^ 2 := by
    have hm := sq_mul_exp_neg_le_one (mul_nonneg hβ hω.le)
    rw [le_div_iff₀ (by positivity)]
    calc β ^ 2 * Real.exp (-(β * ω)) * ω ^ 2 = (β * ω) ^ 2 * Real.exp (-(β * ω)) := by ring
      _ ≤ 1 := hm
  have h2 : s ^ 2 * Real.exp (-(s * ω)) ≤ 1 / ω ^ 2 := by
    have hm := sq_mul_exp_neg_le_one (mul_nonneg hs hω.le)
    rw [le_div_iff₀ (by positivity)]
    calc s ^ 2 * Real.exp (-(s * ω)) * ω ^ 2 = (s * ω) ^ 2 * Real.exp (-(s * ω)) := by ring
      _ ≤ 1 := hm
  have hmain : thermalKernelDeriv2 β τ ω =
      ((β * q - s) ^ 2 - β ^ 2 * p * q) * (Real.exp (-(s * ω)) * p) := by
    rw [thermalKernelDeriv2, hg, hcoef]
  rw [hmain, abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hp0)]
  have hbound : |(β * q - s) ^ 2 - β ^ 2 * p * q| ≤ max (β ^ 2 * q) (s ^ 2) := by
    rw [abs_le]
    have hlow : -(β ^ 2 * q) ≤ (β * q - s) ^ 2 - β ^ 2 * p * q := by
      have hbq0 : 0 ≤ β ^ 2 * q := by positivity
      have : β ^ 2 * p * q ≤ β ^ 2 * q := by
        calc β ^ 2 * p * q = p * (β ^ 2 * q) := by ring
          _ ≤ 1 * (β ^ 2 * q) := mul_le_mul_of_nonneg_right hp1 hbq0
          _ = β ^ 2 * q := one_mul _
      nlinarith [sq_nonneg (β * q - s)]
    have hsq_le : (β * q - s) ^ 2 ≤ max (β ^ 2 * q) (s ^ 2) := by
      rcases le_total s (β * q) with hle | hle
      · have h_bq : (β * q - s) ^ 2 ≤ (β * q) ^ 2 := by nlinarith
        have h_q2 : (β * q) ^ 2 ≤ β ^ 2 * q := by
          have : q ^ 2 ≤ q := by nlinarith
          nlinarith [sq_nonneg β]
        exact (h_bq.trans h_q2).trans (le_max_left _ _)
      · have h_s : (β * q - s) ^ 2 ≤ s ^ 2 := by
          have : 0 ≤ β * q := by positivity
          nlinarith
        exact h_s.trans (le_max_right _ _)
    have hup : (β * q - s) ^ 2 - β ^ 2 * p * q ≤ max (β ^ 2 * q) (s ^ 2) := by
      have : 0 ≤ β ^ 2 * p * q := by positivity
      linarith
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans hlow
    · exact hup
  have hterm1 : (β ^ 2 * q) * (Real.exp (-(s * ω)) * p) ≤ 1 / ω ^ 2 := by
    calc (β ^ 2 * q) * (Real.exp (-(s * ω)) * p)
        ≤ (β ^ 2 * q) * (1 * 1) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul hexp_s hp1 hp0 zero_le_one) (by positivity)
      _ = β ^ 2 * q := by ring
      _ ≤ β ^ 2 * Real.exp (-(β * ω)) := mul_le_mul_of_nonneg_left hq_exp (sq_nonneg β)
      _ ≤ 1 / ω ^ 2 := h1
  have hterm2 : s ^ 2 * (Real.exp (-(s * ω)) * p) ≤ 1 / ω ^ 2 := by
    calc s ^ 2 * (Real.exp (-(s * ω)) * p)
        ≤ s ^ 2 * (Real.exp (-(s * ω)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp1 (Real.exp_pos _).le) (sq_nonneg s)
      _ = s ^ 2 * Real.exp (-(s * ω)) := by ring
      _ ≤ 1 / ω ^ 2 := h2
  calc |(β * q - s) ^ 2 - β ^ 2 * p * q| * (Real.exp (-(s * ω)) * p)
      ≤ max (β ^ 2 * q) (s ^ 2) * (Real.exp (-(s * ω)) * p) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
    _ ≤ 1 / ω ^ 2 := by
        rcases max_choice (β ^ 2 * q) (s ^ 2) with h | h <;> rw [h]
        · exact hterm1
        · exact hterm2

/-- For `ω ≠ 0` and `0 ≤ τ ≤ β`, `|g''_{β,τ}(ω)| ≤ 1 / ω^2`. -/
lemma abs_thermalKernelDeriv2_le_inv_sq {β τ ω : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ β) (hω : ω ≠ 0) :
    |thermalKernelDeriv2 β τ ω| ≤ 1 / ω ^ 2 := by
  rcases lt_or_gt_of_ne hω with hlt | hgt
  · have hneg : 0 < -ω := neg_pos.mpr hlt
    have heq : thermalKernelDeriv2 β τ ω = thermalKernelDeriv2 β (β - τ) (-ω) := by
      have := thermalKernelDeriv2_neg β τ (-ω)
      simpa using this
    rw [heq, ← neg_sq ω]
    exact abs_thermalKernelDeriv2_le_inv_sq_pos (sub_nonneg.mpr hτ) (by linarith) hneg
  · exact abs_thermalKernelDeriv2_le_inv_sq_pos h0 hτ hgt

/-- Gap-free first derivative bound: `|g'_{β,τ}(ω)| ≤ β` for all `ω : ℝ`. -/
lemma abs_thermalKernelDeriv1_le_beta {β τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ β) (ω : ℝ) :
    |thermalKernelDeriv1 β τ ω| ≤ β := by
  have hβ : 0 ≤ β := h0.trans hτ
  unfold thermalKernelDeriv1
  set p := Real.exp (β * ω) / (1 + Real.exp (β * ω))
  have hden : 0 < 1 + Real.exp (β * ω) := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [div_le_one hden]; linarith
  have hcoef : |τ - β * p| ≤ β := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul, abs_of_nonneg (thermalKernel_nonneg β τ ω)]
  calc |τ - β * p| * thermalKernel β τ ω ≤ β * 1 :=
        mul_le_mul hcoef (thermalKernel_le_one h0 hτ ω) (thermalKernel_nonneg β τ ω) hβ
    _ = β := mul_one β

/-- Gap-free second derivative bound: `|g''_{β,τ}(ω)| ≤ β^2` for all `ω : ℝ`. -/
lemma abs_thermalKernelDeriv2_le_beta_sq {β τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ β) (ω : ℝ) :
    |thermalKernelDeriv2 β τ ω| ≤ β ^ 2 := by
  unfold thermalKernelDeriv2
  set p := Real.exp (β * ω) / (1 + Real.exp (β * ω))
  set q := 1 / (1 + Real.exp (β * ω))
  have hden : 0 < 1 + Real.exp (β * ω) := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [div_le_one hden]; linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [div_le_one hden]; linarith [Real.exp_pos (β * ω)]
  have hβ : 0 ≤ β := h0.trans hτ
  have hcoef : |(τ - β * p) ^ 2 - β ^ 2 * p * q| ≤ β ^ 2 := by
    rw [abs_le]
    have hsq : (τ - β * p) ^ 2 ≤ β ^ 2 := by
      have hab : |τ - β * p| ≤ β := by rw [abs_le]; constructor <;> nlinarith
      rw [← sq_abs (τ - β * p)]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hpq0 : 0 ≤ β ^ 2 * p * q := by positivity
    have hpq1 : β ^ 2 * p * q ≤ β ^ 2 := by
      have hmul : p * q ≤ 1 := (mul_le_mul hp1 hq1 hq0 zero_le_one).trans_eq (one_mul 1)
      calc β ^ 2 * p * q = β ^ 2 * (p * q) := by ring
        _ ≤ β ^ 2 * 1 := mul_le_mul_of_nonneg_left hmul (sq_nonneg β)
        _ = β ^ 2 := mul_one _
    constructor <;> nlinarith [sq_nonneg (τ - β * p)]
  rw [abs_mul, abs_of_nonneg (thermalKernel_nonneg β τ ω)]
  calc |(τ - β * p) ^ 2 - β ^ 2 * p * q| * thermalKernel β τ ω ≤ β ^ 2 * 1 :=
        mul_le_mul hcoef (thermalKernel_le_one h0 hτ ω) (thermalKernel_nonneg β τ ω) (sq_nonneg β)
    _ = β ^ 2 := mul_one _

end ThermalKernel

/-! ### 2. Lorentzian probability density and general `C²` convolution error bound -/

section LorentzianConvolution

/-- The normalized Lorentzian (Cauchy) probability density `(γ / π) / ((ω - ε₀)^2 + γ^2)`. -/
def lorentzianProbDensity (γ ε₀ ω : ℝ) : ℝ :=
  (γ / Real.pi) / ((ω - ε₀) ^ 2 + γ ^ 2)

lemma lorentzianProbDensity_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (ε₀ ω : ℝ) :
    0 ≤ lorentzianProbDensity γ ε₀ ω := by
  unfold lorentzianProbDensity
  have hπ : 0 ≤ Real.pi := Real.pi_pos.le
  positivity

lemma lorentzianProbDensity_pos {γ : ℝ} (hγ : 0 < γ) (ε₀ ω : ℝ) :
    0 < lorentzianProbDensity γ ε₀ ω := by
  unfold lorentzianProbDensity
  have hπ : 0 < Real.pi := Real.pi_pos
  positivity

lemma lorentzianProbDensity_continuous {γ : ℝ} (hγ : 0 < γ) (ε₀ : ℝ) :
    Continuous (lorentzianProbDensity γ ε₀) := by
  unfold lorentzianProbDensity
  have hne : ∀ ω : ℝ, (ω - ε₀) ^ 2 + γ ^ 2 ≠ 0 := fun _ => by positivity
  fun_prop (disch := assumption)

lemma lorentzianProbDensity_neg (γ x : ℝ) :
    lorentzianProbDensity γ 0 (-x) = lorentzianProbDensity γ 0 x := by
  simp [lorentzianProbDensity]

lemma lorentzianProbDensity_shift (γ ε₀ x : ℝ) :
    lorentzianProbDensity γ ε₀ (ε₀ + x) = lorentzianProbDensity γ 0 x := by
  simp [lorentzianProbDensity]

lemma lorentzianProbDensity_integrable {γ : ℝ} (hγ : 0 < γ) (ε₀ : ℝ) :
    Integrable (lorentzianProbDensity γ ε₀) := by
  have e : lorentzianProbDensity γ 0 = fun y => (Real.pi * γ)⁻¹ * (1 + (y / γ) ^ 2)⁻¹ := by
    funext y
    unfold lorentzianProbDensity
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hγ.ne', hπ]
    ring
  have hi0 : Integrable (lorentzianProbDensity γ 0) := by
    rw [e]
    exact (integrable_inv_one_add_sq.comp_div hγ.ne').const_mul _
  have eshift : lorentzianProbDensity γ ε₀ = fun ω => lorentzianProbDensity γ 0 (ω - ε₀) := by
    funext ω; simp [lorentzianProbDensity]
  rw [eshift]
  exact hi0.comp_sub_right ε₀

lemma lorentzianProbDensity_integral {γ : ℝ} (hγ : 0 < γ) (ε₀ : ℝ) :
    ∫ ω, lorentzianProbDensity γ ε₀ ω = 1 := by
  have eshift : lorentzianProbDensity γ ε₀ = fun ω => lorentzianProbDensity γ 0 (ω - ε₀) := by
    funext ω; simp [lorentzianProbDensity]
  have e : lorentzianProbDensity γ 0 = fun y => (Real.pi * γ)⁻¹ * (1 + (y / γ) ^ 2)⁻¹ := by
    funext y
    unfold lorentzianProbDensity
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hγ.ne', hπ]
    ring
  rw [eshift, integral_sub_right_eq_self (lorentzianProbDensity γ 0) ε₀, e,
    integral_const_mul, Measure.integral_comp_div (fun y => (1 + y ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos hγ, smul_eq_mul]
  field_simp [hγ.ne', Real.pi_ne_zero]

/-- Tail integral bound for the centered Lorentzian:
    `∫_{|x| > R} (γ / π) / (x^2 + γ^2) dx ≤ 2 γ / (π R)`. -/
lemma lorentzian_tail_integral_le {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R) :
    ∫ x in {x : ℝ | R < |x|}, lorentzianProbDensity γ 0 x ≤ 2 * γ / (Real.pi * R) := by
  have hset : {x : ℝ | R < |x|} = Set.Iio (-R) ∪ Set.Ioi R := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-R)) (Set.Ioi R) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iio, Set.mem_Ioi] at hx1 hx2
    linarith
  have hi_all := lorentzianProbDensity_integrable hγ 0
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hi_all.integrableOn hi_all.integrableOn]
  have hsym : ∫ x in Set.Iio (-R), lorentzianProbDensity γ 0 x =
      ∫ x in Set.Ioi R, lorentzianProbDensity γ 0 x := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self]
    congr 1; funext x
    by_cases hx : x ∈ Set.Ioi R
    · have hnx : -x ∈ Set.Iio (-R) := by simp only [Set.mem_Iio, Set.mem_Ioi] at hx ⊢; linarith
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hnx, lorentzianProbDensity_neg]
    · have hnx : -x ∉ Set.Iio (-R) := by simp only [Set.mem_Iio, Set.mem_Ioi] at hx ⊢; linarith
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnx]
  rw [hsym]
  have hrpow_int : IntegrableOn (fun x : ℝ => (γ / Real.pi) * x ^ (-2 : ℝ)) (Set.Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul (γ / Real.pi)
  have hmono : ∫ x in Set.Ioi R, lorentzianProbDensity γ 0 x ≤
      ∫ x in Set.Ioi R, (γ / Real.pi) * x ^ (-2 : ℝ) := by
    refine setIntegral_mono_on hi_all.integrableOn hrpow_int measurableSet_Ioi fun x hx => ?_
    have hxpos : 0 < x := hR.trans hx
    unfold lorentzianProbDensity
    rw [sub_zero, Real.rpow_neg hxpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
    have hπ : 0 < Real.pi := Real.pi_pos
    gcongr
    linarith [sq_pos_of_pos hγ]
  have hval : ∫ x in Set.Ioi R, (γ / Real.pi) * x ^ (-2 : ℝ) = γ / (Real.pi * R) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR]
    have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
    field_simp [hR.ne', Real.pi_ne_zero]
  have h2 : γ / (Real.pi * R) + γ / (Real.pi * R) = 2 * γ / (Real.pi * R) := by ring
  linarith

/-- Second-order Taylor remainder bound for a `C²` complex-valued function on `[ε₀ - R, ε₀ + R]`. -/
lemma norm_taylor_rem_le {f f' f'' : ℝ → ℂ} {ε₀ R M₂ : ℝ} (_hR : 0 < R)
    (hf : ∀ ω, HasDerivAt f (f' ω) ω) (hf' : ∀ ω, HasDerivAt f' (f'' ω) ω)
    (hcont : Continuous f'') (hbdd : ∀ ω ∈ Set.Icc (ε₀ - R) (ε₀ + R), ‖f'' ω‖ ≤ M₂)
    {x : ℝ} (hx : |x| ≤ R) :
    ‖f (ε₀ + x) - f ε₀ - (x : ℂ) * f' ε₀‖ ≤ M₂ * x ^ 2 / 2 := by
  have hpos_case : ∀ (g g' g'' : ℝ → ℂ),
      (∀ t, HasDerivAt g (g' t) t) → (∀ t, HasDerivAt g' (g'' t) t) → Continuous g'' →
      (∀ t ∈ Set.Icc (0 : ℝ) R, ‖g'' t‖ ≤ M₂) →
      ∀ t ∈ Set.Icc (0 : ℝ) R, ‖g t - g 0 - (t : ℂ) * g' 0‖ ≤ M₂ * t ^ 2 / 2 := by
    intro g g' g'' hg hg' hcg'' hbg'' t ht
    have h1 : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖g' s - g' 0‖ ≤ M₂ * s := by
      intro s hs
      have hint : IntervalIntegrable g'' volume 0 s := hcg''.intervalIntegrable 0 s
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg' u) hint
      rw [← hftc]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₂)
        (a := 0) (b := s) (f := g'') (fun u hu => by
          rw [Set.uIoc_of_le hs.1] at hu
          exact hbg'' u ⟨hu.1.le, hu.2.trans (hs.2.trans ht.2)⟩)
      simpa [abs_of_nonneg hs.1, mul_comm] using hle
    have hrem_deriv : ∀ u, HasDerivAt (fun s => g s - g 0 - (s : ℂ) * g' 0) (g' u - g' 0) u := by
      intro u
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * g' 0) (g' 0) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (g' 0)
      exact ((hg u).sub_const (g 0)).sub hlin
    have hcont_rem' : Continuous (fun s => g' s - g' 0) :=
      (continuous_iff_continuousAt.mpr fun u => (hg' u).continuousAt).sub continuous_const
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hrem_deriv u)
      (hcont_rem'.intervalIntegrable 0 t)
    have hzero : g 0 - g 0 - ((0 : ℝ) : ℂ) * g' 0 = 0 := by simp
    rw [hzero, sub_zero] at hftc2
    rw [← hftc2]
    have hmono := intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Filter.Eventually.of_forall fun s hs => h1 s ⟨hs.1.le, hs.2⟩)
      ((continuous_const.mul (continuous_id : Continuous fun s : ℝ => s)).intervalIntegrable
        (μ := volume) 0 t)
    have hcalc : ∫ s in (0 : ℝ)..t, M₂ * s = M₂ * t ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    linarith
  rcases le_total 0 x with hx0 | hx0
  · have hxt : x ∈ Set.Icc 0 R := ⟨hx0, (abs_of_nonneg hx0) ▸ hx⟩
    have hadd : ∀ t, HasDerivAt (fun s : ℝ => ε₀ + s) 1 t := fun t => by
      simpa using (hasDerivAt_id t).const_add ε₀
    have hcomp1 : ∀ t, HasDerivAt (fun s => f (ε₀ + s)) (f' (ε₀ + t)) t := fun t => by
      simpa [Function.comp_def] using (hf (ε₀ + t)).scomp t (hadd t)
    have hcomp2 : ∀ t, HasDerivAt (fun s => f' (ε₀ + s)) (f'' (ε₀ + t)) t := fun t => by
      simpa [Function.comp_def] using (hf' (ε₀ + t)).scomp t (hadd t)
    have hres := hpos_case (fun s => f (ε₀ + s)) (fun s => f' (ε₀ + s)) (fun s => f'' (ε₀ + s))
      hcomp1 hcomp2 (hcont.comp (continuous_const.add continuous_id))
      (fun t ht => hbdd (ε₀ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩) x hxt
    simpa using hres
  · have hxt : -x ∈ Set.Icc 0 R := ⟨neg_nonneg.mpr hx0, (abs_of_nonpos hx0) ▸ hx⟩
    have hsub : ∀ t, HasDerivAt (fun s : ℝ => ε₀ - s) (-1) t := fun t => by
      simpa using (hasDerivAt_id t).const_sub ε₀
    have hcomp1 : ∀ t, HasDerivAt (fun s => f (ε₀ - s)) (-f' (ε₀ - t)) t := fun t => by
      simpa [Function.comp_def] using (hf (ε₀ - t)).scomp t (hsub t)
    have hcomp2 : ∀ t, HasDerivAt (fun s => -f' (ε₀ - s)) (f'' (ε₀ - t)) t := fun t => by
      have h : HasDerivAt (fun s => f' (ε₀ - s)) (-f'' (ε₀ - t)) t := by
        simpa [Function.comp_def] using (hf' (ε₀ - t)).scomp t (hsub t)
      simpa [Pi.neg_def] using h.neg
    have hres := hpos_case (fun s => f (ε₀ - s)) (fun s => -f' (ε₀ - s)) (fun s => f'' (ε₀ - s))
      hcomp1 hcomp2 (hcont.comp (continuous_const.sub continuous_id))
      (fun t ht => hbdd (ε₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (-x) hxt
    simpa [sub_neg_eq_add, neg_sq, mul_neg] using hres

/-- The odd linear term `x ↦ lorentzianProbDensity γ 0 x * (x * c)` integrates to `0` on `[-R, R]`. -/
lemma lorentzian_odd_integral_zero {γ R : ℝ} (hR : 0 < R) (c : ℂ) :
    ∫ x in Set.Icc (-R) R, (lorentzianProbDensity γ 0 x : ℂ) * ((x : ℂ) * c) = 0 := by
  have hIoc : ∫ x in Set.Icc (-R) R, (lorentzianProbDensity γ 0 x : ℂ) * ((x : ℂ) * c) =
      ∫ x in (-R)..R, (lorentzianProbDensity γ 0 x : ℂ) * ((x : ℂ) * c) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  rw [hIoc]
  set I := ∫ x in (-R)..R, (lorentzianProbDensity γ 0 x : ℂ) * ((x : ℂ) * c)
  have hneg : I = -I := by
    have h1 := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => (lorentzianProbDensity γ 0 x : ℂ) * ((x : ℂ) * c)) (a := -R) (b := R)
    simp only [neg_neg, lorentzianProbDensity_neg, Complex.ofReal_neg, neg_mul, mul_neg] at h1
    rw [intervalIntegral.integral_neg] at h1
    exact h1.symm
  have h2 : I + I = 0 := by
    calc I + I = -I + I := by nth_rw 1 [hneg]
      _ = 0 := neg_add_cancel I
  exact (mul_eq_zero.mp (by linear_combination h2 : (2 : ℂ) * I = 0)).resolve_left (by norm_num)

/-- **General `C²` Lorentzian convolution error bound.**
    If `f : ℝ → ℂ` is globally bounded by `M₀` and `C²` with `‖f''(ω)‖ ≤ M₂` on `[ε₀ - R, ε₀ + R]`,
    then for any `γ > 0` and `R > 0`,
    `‖∫ (γ / π) / ((ω - ε₀)^2 + γ^2) f(ω) dω - f(ε₀)‖ ≤ (γ / π) (M₂ R + 4 M₀ / R)`. -/
theorem lorentzian_conv_sub_le {f f' f'' : ℝ → ℂ} {γ ε₀ R M₀ M₂ : ℝ}
    (hγ : 0 < γ) (hR : 0 < R) (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    (hcont_f : Continuous f) (hbd0 : ∀ ω, ‖f ω‖ ≤ M₀)
    (hf : ∀ ω, HasDerivAt f (f' ω) ω) (hf' : ∀ ω, HasDerivAt f' (f'' ω) ω)
    (hcont_f'' : Continuous f'')
    (hbd2 : ∀ ω ∈ Set.Icc (ε₀ - R) (ε₀ + R), ‖f'' ω‖ ≤ M₂) :
    ‖(∫ ω, (lorentzianProbDensity γ ε₀ ω : ℂ) * f ω) - f ε₀‖ ≤
      (γ / Real.pi) * (M₂ * R + 4 * M₀ / R) := by
  have hi_lor := lorentzianProbDensity_integrable hγ 0
  have hi_lor_shift := lorentzianProbDensity_integrable hγ ε₀
  have hi_prod : Integrable (fun ω => (lorentzianProbDensity γ ε₀ ω : ℂ) * f ω) := by
    refine (hi_lor_shift.norm.const_mul M₀).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((Complex.continuous_ofReal.comp (lorentzianProbDensity_continuous hγ ε₀)).mul
        hcont_f).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd0 ω) (norm_nonneg (lorentzianProbDensity γ ε₀ ω))
  have hconst : f ε₀ = ∫ ω, (lorentzianProbDensity γ ε₀ ω : ℂ) * f ε₀ := by
    rw [integral_mul_const]
    have hcast : ∫ ω, (lorentzianProbDensity γ ε₀ ω : ℂ) =
        ((∫ ω, lorentzianProbDensity γ ε₀ ω : ℝ) : ℂ) := integral_ofReal
    rw [hcast, lorentzianProbDensity_integral hγ ε₀, Complex.ofReal_one, one_mul]
  have hsub_eq : (∫ ω, (lorentzianProbDensity γ ε₀ ω : ℂ) * f ω) - f ε₀ =
      ∫ x, (lorentzianProbDensity γ 0 x : ℂ) * (f (ε₀ + x) - f ε₀) := by
    have hi_const : Integrable (fun ω => (lorentzianProbDensity γ ε₀ ω : ℂ) * f ε₀) :=
      (Complex.ofRealCLM.integrable_comp hi_lor_shift).mul_const (f ε₀)
    nth_rw 1 [hconst]
    rw [← integral_sub hi_prod hi_const]
    simp_rw [← mul_sub]
    have hshift := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun ω => (lorentzianProbDensity γ ε₀ ω : ℂ) * (f ω - f ε₀)) ε₀
    rw [← hshift]
    congr 1; funext x; rw [lorentzianProbDensity_shift]
  rw [hsub_eq]
  set g : ℝ → ℂ := fun x => (lorentzianProbDensity γ 0 x : ℂ) * (f (ε₀ + x) - f ε₀)
  have hg_int : Integrable g := by
    refine (hi_lor.norm.const_mul (2 * M₀)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((Complex.continuous_ofReal.comp (lorentzianProbDensity_continuous hγ 0)).mul
        ((hcont_f.comp (continuous_const.add continuous_id)).sub continuous_const)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, mul_comm]
      have h2 : ‖f (ε₀ + x) - f ε₀‖ ≤ 2 * M₀ :=
        (norm_sub_le _ _).trans (by linarith [hbd0 (ε₀ + x), hbd0 ε₀])
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg (lorentzianProbDensity γ 0 x))
  set S₁ : Set ℝ := Set.Icc (-R) R
  set S₂ : Set ℝ := {x : ℝ | R < |x|}
  have hunion : S₁ ∪ S₂ = Set.univ := by
    ext x
    simp only [S₁, S₂, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : |x| ≤ R
    · exact Or.inl (abs_le.mp h)
    · exact Or.inr (lt_of_not_ge h)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [S₁, S₂, Set.mem_Icc, Set.mem_ofPred_eq] at hx1 hx2
    have : |x| ≤ R := abs_le.mpr hx1
    linarith
  have hmeas2 : MeasurableSet S₂ := measurableSet_lt measurable_const measurable_id.norm
  have hsplit : ∫ x, g x = (∫ x in S₁, g x) + (∫ x in S₂, g x) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hmeas2 hg_int.integrableOn hg_int.integrableOn]
  rw [hsplit]
  -- Core integral on `[-R, R]`
  have hcore : ‖∫ x in S₁, g x‖ ≤ (γ / Real.pi) * (M₂ * R) := by
    have hodd_int : IntegrableOn
        (fun x => (lorentzianProbDensity γ 0 x : ℂ) * ((x : ℂ) * f' ε₀)) S₁ := by
      refine ContinuousOn.integrableOn_Icc ?_
      exact ((Complex.continuous_ofReal.comp (lorentzianProbDensity_continuous hγ 0)).mul
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hsub_odd : ∫ x in S₁, g x =
        ∫ x in S₁, (lorentzianProbDensity γ 0 x : ℂ) *
          (f (ε₀ + x) - f ε₀ - (x : ℂ) * f' ε₀) := by
      have h0 := lorentzian_odd_integral_zero (γ := γ) hR (f' ε₀)
      rw [← sub_zero (∫ x in S₁, g x), ← h0, ← integral_sub hg_int.integrableOn hodd_int]
      congr 1; funext x; simp only [g]; ring
    rw [hsub_odd]
    have hpt : ∀ x ∈ S₁,
        ‖(lorentzianProbDensity γ 0 x : ℂ) * (f (ε₀ + x) - f ε₀ - (x : ℂ) * f' ε₀)‖ ≤
          (γ / Real.pi) * (M₂ / 2) := by
      intro x hx
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (lorentzianProbDensity_nonneg hγ.le 0 x)]
      have hrem := norm_taylor_rem_le hR hf hf' hcont_f'' hbd2 (abs_le.mpr hx)
      have hlor_le : lorentzianProbDensity γ 0 x * (M₂ * x ^ 2 / 2) ≤
          (γ / Real.pi) * (M₂ / 2) := by
        unfold lorentzianProbDensity
        have hπ : 0 < Real.pi := Real.pi_pos
        have hden : 0 < x ^ 2 + γ ^ 2 := by positivity
        rw [sub_zero, div_mul_eq_mul_div, div_le_iff₀ hden]
        have hx2 : x ^ 2 ≤ x ^ 2 + γ ^ 2 := by linarith [sq_pos_of_pos hγ]
        have hcoeff : 0 ≤ (γ / Real.pi) * (M₂ / 2) := by positivity
        calc (γ / Real.pi) * (M₂ * x ^ 2 / 2) = ((γ / Real.pi) * (M₂ / 2)) * x ^ 2 := by ring
          _ ≤ ((γ / Real.pi) * (M₂ / 2)) * (x ^ 2 + γ ^ 2) :=
              mul_le_mul_of_nonneg_left hx2 hcoeff
      exact (mul_le_mul_of_nonneg_left hrem (lorentzianProbDensity_nonneg hγ.le 0 x)).trans hlor_le
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S₁)
      (C := (γ / Real.pi) * (M₂ / 2)) (by simp [S₁, Real.volume_Icc]) hpt
    have hvol : volume.real S₁ = 2 * R := by
      simp only [S₁, Measure.real, Real.volume_Icc]
      rw [show R - -R = 2 * R by ring, ENNReal.toReal_ofReal (by linarith)]
    rw [hvol] at hnorm
    have hprod_eq : γ / Real.pi * (M₂ / 2) * (2 * R) = γ / Real.pi * (M₂ * R) := by ring
    linarith
  -- Tail integral on `{|x| > R}`
  have htail : ‖∫ x in S₂, g x‖ ≤ (γ / Real.pi) * (4 * M₀ / R) := by
    have hnorm := norm_integral_le_integral_norm (μ := volume.restrict S₂) (f := g)
    have hmono : ∫ x in S₂, ‖g x‖ ≤ ∫ x in S₂, (2 * M₀) * lorentzianProbDensity γ 0 x := by
      refine setIntegral_mono_on hg_int.norm.integrableOn
        (hi_lor.const_mul (2 * M₀)).integrableOn hmeas2 fun x _ => ?_
      simp only [g, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (lorentzianProbDensity_nonneg hγ.le 0 x)]
      have h2 : ‖f (ε₀ + x) - f ε₀‖ ≤ 2 * M₀ :=
        (norm_sub_le _ _).trans (by linarith [hbd0 (ε₀ + x), hbd0 ε₀])
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (lorentzianProbDensity_nonneg hγ.le 0 x)
    rw [integral_const_mul] at hmono
    have htail_lor := lorentzian_tail_integral_le hγ hR
    have hmul : (2 * M₀) * ∫ x in S₂, lorentzianProbDensity γ 0 x ≤
        (2 * M₀) * (2 * γ / (Real.pi * R)) :=
      mul_le_mul_of_nonneg_left htail_lor (by linarith)
    have heq : (2 * M₀) * (2 * γ / (Real.pi * R)) = (γ / Real.pi) * (4 * M₀ / R) := by ring
    linarith
  exact (norm_add_le _ _).trans (by linarith)

end LorentzianConvolution

/-! ### 3. Pointwise Lorentzian approximation bound for `Hyb.level Cl q` -/

section LevelBound

open Hyb

/-- Rewrite `Hyb.level Cl q ω` as `sgn * exp(-i x ω) * thermalKernel Cl.β τ ω`
    with `‖sgn‖ = 1`, `x = (Cl.z q.1 - Cl.z q.2).re`, and `0 ≤ τ ≤ Cl.β`. -/
lemma level_eq_sgn_exp_thermalKernel (Cl : Closed) (q : ℝ × ℝ) :
    ∃ (sgn : ℂ) (τ : ℝ), ‖sgn‖ = 1 ∧ 0 ≤ τ ∧ τ ≤ Cl.β ∧
      ∀ ω : ℝ, Hyb.level Cl q ω =
        sgn * (Complex.exp (-I * (((Cl.z q.1 - Cl.z q.2).re : ℝ) : ℂ) * (ω : ℂ)) *
          ((thermalKernel Cl.β τ ω : ℝ) : ℂ)) := by
  set x := (Cl.z q.1 - Cl.z q.2).re with hx
  set v := (Cl.z q.1 - Cl.z q.2).im with hv
  have hz : Cl.z q.1 - Cl.z q.2 = (x : ℂ) + (v : ℂ) * I := by
    rw [hx, hv]; exact (Complex.re_add_im _).symm
  have hexp_split : ∀ ω : ℝ,
      Complex.exp (-I * (ω : ℂ) * (Cl.z q.1 - Cl.z q.2)) =
        Complex.exp (-I * (x : ℂ) * (ω : ℂ)) * ((Real.exp (v * ω) : ℝ) : ℂ) := by
    intro ω
    rw [hz, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination -(v : ℂ) * (ω : ℂ) * Complex.I_sq
  have hvd : v = (Cl.z q.1).im - (Cl.z q.2).im := by rw [hv, Complex.sub_im]
  by_cases hq : q.2 ≤ q.1
  · have hv0 : v ≤ 0 := by have := Cl.anti hq; linarith
    have hw := Cl.width q.2 q.1
    refine ⟨1, Cl.β + v, by simp, by linarith, by linarith, fun ω => ?_⟩
    rw [Hyb.level, ite_eq_left hq, hexp_split ω, one_mul]
    have hfermi : ((1 : ℂ) - (fermiOcc Cl.β ω : ℂ)) =
        ((Real.exp (Cl.β * ω) / (1 + Real.exp (Cl.β * ω)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, fermiOcc]
      congr 1
      have hden : (1 + Real.exp (Cl.β * ω)) ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hfermi, mul_assoc, ← Complex.ofReal_mul]
    congr 2
    unfold thermalKernel
    rw [mul_div_assoc', ← Real.exp_add]
    congr 2; ring
  · have hv0 : 0 ≤ v := by have := Cl.anti (le_of_not_ge hq); linarith
    have hw := Cl.width q.1 q.2
    refine ⟨-1, v, by simp, hv0, by linarith, fun ω => ?_⟩
    rw [Hyb.level, ite_eq_right hq, hexp_split ω, zero_sub, mul_neg, neg_one_mul, mul_assoc,
      ← Complex.ofReal_mul]
    rfl

/-- Second derivative formula for `ω ↦ exp(-i x ω) * thermalKernel β τ ω`. -/
lemma hasDerivAt_osc_thermalKernel (β τ x : ℝ) :
    let f : ℝ → ℂ := fun ω =>
      Complex.exp (-I * (x : ℂ) * (ω : ℂ)) * ((thermalKernel β τ ω : ℝ) : ℂ)
    let f' : ℝ → ℂ := fun ω =>
      Complex.exp (-I * (x : ℂ) * (ω : ℂ)) *
        ((-I * (x : ℂ)) * ((thermalKernel β τ ω : ℝ) : ℂ) +
          ((thermalKernelDeriv1 β τ ω : ℝ) : ℂ))
    let f'' : ℝ → ℂ := fun ω =>
      Complex.exp (-I * (x : ℂ) * (ω : ℂ)) *
        (((-((x ^ 2 : ℝ) : ℂ)) * ((thermalKernel β τ ω : ℝ) : ℂ)) +
          (-2 * I * (x : ℂ)) * ((thermalKernelDeriv1 β τ ω : ℝ) : ℂ) +
          ((thermalKernelDeriv2 β τ ω : ℝ) : ℂ))
    (∀ ω, HasDerivAt f (f' ω) ω) ∧ (∀ ω, HasDerivAt f' (f'' ω) ω) ∧ Continuous f'' := by
  intro f f' f''
  have hexp_d : ∀ ω : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (-I * (x : ℂ) * (u : ℂ)))
      (Complex.exp (-I * (x : ℂ) * (ω : ℂ)) * (-I * (x : ℂ))) ω := fun ω => by
    have hlin : HasDerivAt (fun u : ℝ => -I * (x : ℂ) * (u : ℂ)) (-I * (x : ℂ) * 1) ω :=
      (Complex.ofRealCLM.hasDerivAt (x := ω)).const_mul (-I * (x : ℂ))
    simpa using hlin.cexp
  have hg_d : ∀ ω : ℝ, HasDerivAt (fun u : ℝ => ((thermalKernel β τ u : ℝ) : ℂ))
      ((thermalKernelDeriv1 β τ ω : ℝ) : ℂ) ω := fun ω =>
    (hasDerivAt_thermalKernel β τ ω).ofReal_comp
  have hg'_d : ∀ ω : ℝ, HasDerivAt (fun u : ℝ => ((thermalKernelDeriv1 β τ u : ℝ) : ℂ))
      ((thermalKernelDeriv2 β τ ω : ℝ) : ℂ) ω := fun ω =>
    (hasDerivAt_thermalKernelDeriv1 β τ ω).ofReal_comp
  refine ⟨fun ω => ?_, fun ω => ?_, ?_⟩
  · exact ((hexp_d ω).mul (hg_d ω)).congr_deriv (by ring)
  · have hbr : HasDerivAt
        (fun u : ℝ => (-I * (x : ℂ)) * ((thermalKernel β τ u : ℝ) : ℂ) +
          ((thermalKernelDeriv1 β τ u : ℝ) : ℂ))
        ((-I * (x : ℂ)) * ((thermalKernelDeriv1 β τ ω : ℝ) : ℂ) +
          ((thermalKernelDeriv2 β τ ω : ℝ) : ℂ)) ω :=
      ((hg_d ω).const_mul _).add (hg'_d ω)
    refine ((hexp_d ω).mul hbr).congr_deriv ?_
    simp only [f'', Complex.ofReal_pow]
    linear_combination
      Complex.exp (-I * (x : ℂ) * (ω : ℂ)) * (x : ℂ) ^ 2 *
        ((thermalKernel β τ ω : ℝ) : ℂ) * Complex.I_sq
  · have hc0 : Continuous (thermalKernel β τ) := by
      unfold thermalKernel
      have hne : ∀ ω : ℝ, 1 + Real.exp (β * ω) ≠ 0 := fun _ => by positivity
      fun_prop (disch := assumption)
    have hc1 : Continuous (thermalKernelDeriv1 β τ) := by
      unfold thermalKernelDeriv1 thermalKernel
      have hne : ∀ ω : ℝ, 1 + Real.exp (β * ω) ≠ 0 := fun _ => by positivity
      fun_prop (disch := assumption)
    have hc2 : Continuous (thermalKernelDeriv2 β τ) := continuous_thermalKernelDeriv2 β τ
    fun_prop

/-- **Pointwise single-level Lorentzian bound (gapped, `β`-independent):**
    If `|ε₀| ≥ Δ_min > 0` and `|(Cl.z q.1 - Cl.z q.2).re| ≤ T` (`T ≥ 0`), then for every `γ > 0`,
    `‖(∫ ω, (γ / π) / ((ω - ε₀)^2 + γ^2) * level Cl q ω) - level Cl q ε₀‖ ≤ 4 γ (T + 1 / Δ_min)`. -/
theorem lorentzian_level_sub_le (Cl : Closed) (q : ℝ × ℝ) {γ ε₀ Δ_min T : ℝ}
    (hγ : 0 < γ) (hΔ : 0 < Δ_min) (hgap : Δ_min ≤ |ε₀|)
    (hT : 0 ≤ T) (hre : |(Cl.z q.1 - Cl.z q.2).re| ≤ T) :
    ‖(∫ ω, (lorentzianProbDensity γ ε₀ ω : ℂ) * Hyb.level Cl q ω) - Hyb.level Cl q ε₀‖ ≤
      4 * γ * (T + 1 / Δ_min) := by
  obtain ⟨sgn, τ, hsgn, hτ0, hτβ, hlevel⟩ := level_eq_sgn_exp_thermalKernel Cl q
  set x := (Cl.z q.1 - Cl.z q.2).re
  set f : ℝ → ℂ := fun ω =>
    Complex.exp (-I * (x : ℂ) * (ω : ℂ)) * ((thermalKernel Cl.β τ ω : ℝ) : ℂ)
  set f' : ℝ → ℂ := fun ω =>
    Complex.exp (-I * (x : ℂ) * (ω : ℂ)) *
      ((-I * (x : ℂ)) * ((thermalKernel Cl.β τ ω : ℝ) : ℂ) +
        ((thermalKernelDeriv1 Cl.β τ ω : ℝ) : ℂ))
  set f'' : ℝ → ℂ := fun ω =>
    Complex.exp (-I * (x : ℂ) * (ω : ℂ)) *
      (((-((x ^ 2 : ℝ) : ℂ)) * ((thermalKernel Cl.β τ ω : ℝ) : ℂ)) +
        (-2 * I * (x : ℂ)) * ((thermalKernelDeriv1 Cl.β τ ω : ℝ) : ℂ) +
        ((thermalKernelDeriv2 Cl.β τ ω : ℝ) : ℂ))
  obtain ⟨hf, hf', hcf''⟩ := hasDerivAt_osc_thermalKernel Cl.β τ x
  have hnorm_exp : ∀ ω : ℝ, ‖Complex.exp (-I * (x : ℂ) * (ω : ℂ))‖ = 1 := fun ω => by
    have : -I * (x : ℂ) * (ω : ℂ) = ((-(x * ω) : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hbd0 : ∀ ω : ℝ, ‖f ω‖ ≤ 1 := fun ω => by
    rw [norm_mul, hnorm_exp, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (thermalKernel_nonneg _ _ _)]
    exact thermalKernel_le_one hτ0 hτβ ω
  have hcf : Continuous f :=
    continuous_iff_continuousAt.mpr fun ω => (hf ω).continuousAt
  set A : ℝ := T + 2 / Δ_min
  have hA : 0 < A := by positivity
  set R : ℝ := 1 / A
  have hR : 0 < R := by positivity
  have hR_le : R ≤ Δ_min / 2 := by
    rw [div_le_div_iff₀ hA (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 / Δ_min ≤ A := by simp only [A]; linarith
    have : 2 ≤ Δ_min * (2 / Δ_min) := by field_simp [hΔ.ne']; linarith
    nlinarith
  have hbd2 : ∀ ω ∈ Set.Icc (ε₀ - R) (ε₀ + R), ‖f'' ω‖ ≤ A ^ 2 := by
    intro ω hω
    have habs_ω : Δ_min / 2 ≤ |ω| := by
      have hsub : |ω - ε₀| ≤ R := abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
      have htri : |ε₀| - |ω| ≤ |ω - ε₀| := by
        have := abs_sub_abs_le_abs_sub ε₀ ω
        rw [abs_sub_comm] at this
        exact this
      linarith
    have hω_ne : ω ≠ 0 := by
      intro h0; rw [h0, abs_zero] at habs_ω; linarith
    have hd1 : |thermalKernelDeriv1 Cl.β τ ω| ≤ 1 / Δ_min := by
      have h := abs_thermalKernelDeriv1_le_inv hτ0 hτβ hω_ne
      calc |thermalKernelDeriv1 Cl.β τ ω| ≤ 1 / (2 * |ω|) := h
        _ ≤ 1 / (2 * (Δ_min / 2)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = 1 / Δ_min := by ring
    have hd2 : |thermalKernelDeriv2 Cl.β τ ω| ≤ 4 / Δ_min ^ 2 := by
      have h := abs_thermalKernelDeriv2_le_inv_sq hτ0 hτβ hω_ne
      have hsq : (Δ_min / 2) ^ 2 ≤ ω ^ 2 := by
        rw [← sq_abs ω]; exact pow_le_pow_left₀ (by positivity) habs_ω 2
      calc |thermalKernelDeriv2 Cl.β τ ω| ≤ 1 / ω ^ 2 := h
        _ ≤ 1 / (Δ_min / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
        _ = 4 / Δ_min ^ 2 := by ring
    have hg0 : ‖((thermalKernel Cl.β τ ω : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (thermalKernel_nonneg _ _ _)]
      exact thermalKernel_le_one hτ0 hτβ ω
    have h1 : ‖(-((x ^ 2 : ℝ) : ℂ)) * ((thermalKernel Cl.β τ ω : ℝ) : ℂ)‖ ≤ T ^ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
      have hx2 : x ^ 2 ≤ T ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hre 2
      nlinarith [norm_nonneg ((thermalKernel Cl.β τ ω : ℝ) : ℂ)]
    have h2 : ‖(-2 * I * (x : ℂ)) * ((thermalKernelDeriv1 Cl.β τ ω : ℝ) : ℂ)‖ ≤
        2 * T * (1 / Δ_min) := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (by linarith) hd1 (abs_nonneg _) (by positivity)
    have h3 : ‖((thermalKernelDeriv2 Cl.β τ ω : ℝ) : ℂ)‖ ≤ 4 / Δ_min ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hd2
    have hnorm : ‖f'' ω‖ ≤ T ^ 2 + 2 * T * (1 / Δ_min) + 4 / Δ_min ^ 2 := by
      simp only [f'', norm_mul, hnorm_exp, one_mul]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
    have hsqA : T ^ 2 + 2 * T * (1 / Δ_min) + 4 / Δ_min ^ 2 ≤ A ^ 2 := by
      have hAe : A ^ 2 = T ^ 2 + 4 * T * (1 / Δ_min) + 4 / Δ_min ^ 2 := by simp only [A]; ring
      rw [hAe]
      have hnn : 0 ≤ T * (1 / Δ_min) := by positivity
      linarith
    exact hnorm.trans hsqA
  have hconv := lorentzian_conv_sub_le hγ hR zero_le_one (sq_nonneg A) hcf hbd0 hf hf' hcf'' hbd2
  have hfactor : (∫ ω, (lorentzianProbDensity γ ε₀ ω : ℂ) * Hyb.level Cl q ω) - Hyb.level Cl q ε₀ =
      sgn * ((∫ ω, (lorentzianProbDensity γ ε₀ ω : ℂ) * f ω) - f ε₀) := by
    have hfun : (fun ω => (lorentzianProbDensity γ ε₀ ω : ℂ) * Hyb.level Cl q ω) =
        fun ω => sgn * ((lorentzianProbDensity γ ε₀ ω : ℂ) * f ω) := by
      funext ω; rw [hlevel ω]; ring
    rw [hfun, integral_const_mul, hlevel ε₀, mul_sub]
  rw [hfactor, norm_mul, hsgn, one_mul]
  have hval : (γ / Real.pi) * (A ^ 2 * R + 4 * 1 / R) = (5 / Real.pi) * γ * (T + 2 / Δ_min) := by
    simp only [R, A]
    field_simp [hA.ne', Real.pi_ne_zero]
    ring
  rw [hval] at hconv
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h5 : (5 : ℝ) / Real.pi ≤ 5 / 3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hπ3.le
  have hfinal : (5 / Real.pi) * γ * (T + 2 / Δ_min) ≤ 4 * γ * (T + 1 / Δ_min) := by
    have h1 : (5 / Real.pi) * γ * (T + 2 / Δ_min) ≤ (5 / 3) * γ * (T + 2 / Δ_min) := by
      have : 0 ≤ γ * (T + 2 / Δ_min) := by positivity
      nlinarith
    have h2 : (5 / 3) * γ * (T + 2 / Δ_min) ≤ 4 * γ * (T + 1 / Δ_min) := by
      have hT0 : 0 ≤ γ * T := by positivity
      have hD0 : 0 ≤ γ * (1 / Δ_min) := by positivity
      have hdiff : 4 * γ * (T + 1 / Δ_min) - (5 / 3) * γ * (T + 2 / Δ_min) =
          (7 / 3) * (γ * T) + (2 / 3) * (γ * (1 / Δ_min)) := by ring
      linarith
    exact h1.trans h2
  exact hconv.trans hfinal

/-- **Pointwise single-level Lorentzian bound (gap-free, valid for all `ε₀ : ℝ`):**
    If `|(Cl.z q.1 - Cl.z q.2).re| ≤ T` (`T ≥ 0`), then for every `γ > 0` and every `ε₀ : ℝ`,
    `‖(∫ ω, (γ / π) / ((ω - ε₀)^2 + γ^2) * level Cl q ω) - level Cl q ε₀‖ ≤ 2 γ (T + Cl.β)`. -/
theorem lorentzian_level_sub_le_ungapped (Cl : Closed) (q : ℝ × ℝ) {γ ε₀ T : ℝ}
    (hγ : 0 < γ) (hT : 0 ≤ T) (hre : |(Cl.z q.1 - Cl.z q.2).re| ≤ T) :
    ‖(∫ ω, (lorentzianProbDensity γ ε₀ ω : ℂ) * Hyb.level Cl q ω) - Hyb.level Cl q ε₀‖ ≤
      2 * γ * (T + Cl.β) := by
  obtain ⟨sgn, τ, hsgn, hτ0, hτβ, hlevel⟩ := level_eq_sgn_exp_thermalKernel Cl q
  have hβ0 : 0 ≤ Cl.β := hτ0.trans hτβ
  set x := (Cl.z q.1 - Cl.z q.2).re
  set A : ℝ := T + Cl.β
  by_cases hA0 : A = 0
  · have hT0 : T = 0 := by linarith
    have hβ_eq : Cl.β = 0 := by linarith
    have hx0 : x = 0 := abs_nonpos_iff.mp (hT0 ▸ hre)
    have hτ_eq : τ = 0 := by linarith
    have hconst : ∀ ω : ℝ, Hyb.level Cl q ω = Hyb.level Cl q ε₀ := fun ω => by
      rw [hlevel ω, hlevel ε₀]
      simp [hx0, hβ_eq, hτ_eq, thermalKernel]
    simp_rw [hconst]
    rw [integral_mul_const]
    have hcast : ∫ ω, (lorentzianProbDensity γ ε₀ ω : ℂ) =
        ((∫ ω, lorentzianProbDensity γ ε₀ ω : ℝ) : ℂ) := integral_ofReal
    rw [hcast, lorentzianProbDensity_integral hγ ε₀, Complex.ofReal_one, one_mul, sub_self,
      norm_zero]
    positivity
  · have hA : 0 < A := lt_of_le_of_ne (by positivity) (Ne.symm hA0)
    set f : ℝ → ℂ := fun ω =>
      Complex.exp (-I * (x : ℂ) * (ω : ℂ)) * ((thermalKernel Cl.β τ ω : ℝ) : ℂ)
    set f' : ℝ → ℂ := fun ω =>
      Complex.exp (-I * (x : ℂ) * (ω : ℂ)) *
        ((-I * (x : ℂ)) * ((thermalKernel Cl.β τ ω : ℝ) : ℂ) +
          ((thermalKernelDeriv1 Cl.β τ ω : ℝ) : ℂ))
    set f'' : ℝ → ℂ := fun ω =>
      Complex.exp (-I * (x : ℂ) * (ω : ℂ)) *
        (((-((x ^ 2 : ℝ) : ℂ)) * ((thermalKernel Cl.β τ ω : ℝ) : ℂ)) +
          (-2 * I * (x : ℂ)) * ((thermalKernelDeriv1 Cl.β τ ω : ℝ) : ℂ) +
          ((thermalKernelDeriv2 Cl.β τ ω : ℝ) : ℂ))
    obtain ⟨hf, hf', hcf''⟩ := hasDerivAt_osc_thermalKernel Cl.β τ x
    have hnorm_exp : ∀ ω : ℝ, ‖Complex.exp (-I * (x : ℂ) * (ω : ℂ))‖ = 1 := fun ω => by
      have : -I * (x : ℂ) * (ω : ℂ) = ((-(x * ω) : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hbd0 : ∀ ω : ℝ, ‖f ω‖ ≤ 1 := fun ω => by
      rw [norm_mul, hnorm_exp, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (thermalKernel_nonneg _ _ _)]
      exact thermalKernel_le_one hτ0 hτβ ω
    have hcf : Continuous f := continuous_iff_continuousAt.mpr fun ω => (hf ω).continuousAt
    set R : ℝ := 2 / A
    have hR : 0 < R := by positivity
    have hbd2 : ∀ ω ∈ Set.Icc (ε₀ - R) (ε₀ + R), ‖f'' ω‖ ≤ A ^ 2 := by
      intro ω _
      have hd1 := abs_thermalKernelDeriv1_le_beta hτ0 hτβ ω
      have hd2 := abs_thermalKernelDeriv2_le_beta_sq hτ0 hτβ ω
      have hg0 : ‖((thermalKernel Cl.β τ ω : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (thermalKernel_nonneg _ _ _)]
        exact thermalKernel_le_one hτ0 hτβ ω
      have h1 : ‖(-((x ^ 2 : ℝ) : ℂ)) * ((thermalKernel Cl.β τ ω : ℝ) : ℂ)‖ ≤ T ^ 2 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
        have hx2 : x ^ 2 ≤ T ^ 2 := by
          rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hre 2
        nlinarith [norm_nonneg ((thermalKernel Cl.β τ ω : ℝ) : ℂ)]
      have h2 : ‖(-2 * I * (x : ℂ)) * ((thermalKernelDeriv1 Cl.β τ ω : ℝ) : ℂ)‖ ≤
          2 * T * Cl.β := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (by linarith) hd1 (abs_nonneg _) (by positivity)
      have h3 : ‖((thermalKernelDeriv2 Cl.β τ ω : ℝ) : ℂ)‖ ≤ Cl.β ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hd2
      simp only [f'', norm_mul, hnorm_exp, one_mul]
      have htri : ‖(-((x ^ 2 : ℝ) : ℂ)) * ((thermalKernel Cl.β τ ω : ℝ) : ℂ) +
          (-2 * I * (x : ℂ)) * ((thermalKernelDeriv1 Cl.β τ ω : ℝ) : ℂ) +
          ((thermalKernelDeriv2 Cl.β τ ω : ℝ) : ℂ)‖ ≤
          ‖(-((x ^ 2 : ℝ) : ℂ)) * ((thermalKernel Cl.β τ ω : ℝ) : ℂ)‖ +
          ‖(-2 * I * (x : ℂ)) * ((thermalKernelDeriv1 Cl.β τ ω : ℝ) : ℂ)‖ +
          ‖((thermalKernelDeriv2 Cl.β τ ω : ℝ) : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hAe : A ^ 2 = T ^ 2 + 2 * T * Cl.β + Cl.β ^ 2 := by simp only [A]; ring
      linarith
    have hconv := lorentzian_conv_sub_le hγ hR zero_le_one (sq_nonneg A) hcf hbd0 hf hf' hcf'' hbd2
    have hfactor : (∫ ω, (lorentzianProbDensity γ ε₀ ω : ℂ) * Hyb.level Cl q ω) - Hyb.level Cl q ε₀ =
        sgn * ((∫ ω, (lorentzianProbDensity γ ε₀ ω : ℂ) * f ω) - f ε₀) := by
      have hfun : (fun ω => (lorentzianProbDensity γ ε₀ ω : ℂ) * Hyb.level Cl q ω) =
          fun ω => sgn * ((lorentzianProbDensity γ ε₀ ω : ℂ) * f ω) := by
        funext ω; rw [hlevel ω]; ring
      rw [hfun, integral_const_mul, hlevel ε₀, mul_sub]
    rw [hfactor, norm_mul, hsgn, one_mul]
    have hval : (γ / Real.pi) * (A ^ 2 * R + 4 * 1 / R) = (4 / Real.pi) * γ * A := by
      simp only [R]
      field_simp [hA.ne', Real.pi_ne_zero]
      ring
    rw [hval] at hconv
    have h4 : (4 : ℝ) / Real.pi ≤ 2 := by
      have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
      rw [div_le_iff₀ Real.pi_pos]; linarith
    exact hconv.trans (by nlinarith [mul_pos hγ hA])

end LevelBound

/-! ### 4. Spectral density, Lorentzian vs discrete bath measures, and `L¹(C × C)` kernel bound -/

section SpectralMeasures

open Hyb

/-- Width-`γ` Lorentzian-broadened bath spectral density
    `Γ_γ(ω) = ∑_p w_p * γ / ((ω - ε_p)^2 + γ^2)`. -/
def lorentzianSpectralDensity {L : ℕ} (ε w : Fin L → ℝ) (γ ω : ℝ) : ℝ :=
  ∑ p : Fin L, w p * γ / ((ω - ε p) ^ 2 + γ ^ 2)

lemma lorentzianSpectralDensity_div_pi {L : ℕ} (ε w : Fin L → ℝ) (γ ω : ℝ) :
    lorentzianSpectralDensity ε w γ ω / Real.pi =
      ∑ p : Fin L, w p * lorentzianProbDensity γ (ε p) ω := by
  unfold lorentzianSpectralDensity lorentzianProbDensity
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma lorentzianSpectralDensity_nonneg {L : ℕ} {ε w : Fin L → ℝ} {γ : ℝ}
    (hw : ∀ p, 0 ≤ w p) (hγ : 0 ≤ γ) (ω : ℝ) :
    0 ≤ lorentzianSpectralDensity ε w γ ω := by
  unfold lorentzianSpectralDensity
  exact Finset.sum_nonneg fun p _ => by
    have := hw p; positivity

/-- The Lorentzian spectral density is strictly positive everywhere on `ℝ` whenever `γ > 0`,
    all weights are nonnegative, and at least one weight is positive. -/
lemma lorentzianSpectralDensity_pos {L : ℕ} {ε w : Fin L → ℝ} {γ : ℝ}
    (hw : ∀ p, 0 ≤ w p) (hpos : ∃ p, 0 < w p) (hγ : 0 < γ) (ω : ℝ) :
    0 < lorentzianSpectralDensity ε w γ ω := by
  obtain ⟨p₀, hp₀⟩ := hpos
  unfold lorentzianSpectralDensity
  have hsingle : 0 < w p₀ * γ / ((ω - ε p₀) ^ 2 + γ ^ 2) := by positivity
  have hle : w p₀ * γ / ((ω - ε p₀) ^ 2 + γ ^ 2) ≤
      ∑ p : Fin L, w p * γ / ((ω - ε p) ^ 2 + γ ^ 2) :=
    Finset.single_le_sum (f := fun p => w p * γ / ((ω - ε p) ^ 2 + γ ^ 2))
      (fun p _ => by have := hw p; positivity) (Finset.mem_univ p₀)
  linarith

lemma lorentzianSpectralDensity_continuous {L : ℕ} (ε w : Fin L → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Continuous (lorentzianSpectralDensity ε w γ) := by
  unfold lorentzianSpectralDensity
  have hterm : ∀ p : Fin L, Continuous fun ω : ℝ => w p * γ / ((ω - ε p) ^ 2 + γ ^ 2) := by
    intro p
    have hne : ∀ ω : ℝ, (ω - ε p) ^ 2 + γ ^ 2 ≠ 0 := fun _ => by positivity
    fun_prop (disch := assumption)
  classical
  have hgen : ∀ s : Finset (Fin L),
      Continuous fun ω : ℝ => ∑ p ∈ s, w p * γ / ((ω - ε p) ^ 2 + γ ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have : (fun ω : ℝ => ∑ p ∈ insert a s, w p * γ / ((ω - ε p) ^ 2 + γ ^ 2)) =
          fun ω => w a * γ / ((ω - ε a) ^ 2 + γ ^ 2) +
            ∑ p ∈ s, w p * γ / ((ω - ε p) ^ 2 + γ ^ 2) := by
        funext ω; exact Finset.sum_insert ha
      rw [this]
      exact (hterm a).add ih
  exact hgen Finset.univ

/-- The continuous spectral measure `dμ_lor(ω) = (Γ_γ(ω) / π) dω` for `γ > 0` (and `0` for `γ ≤ 0`),
    which is unconditionally a finite measure on `ℝ`. -/
def lorentzianMeasure {L : ℕ} (ε w : Fin L → ℝ) (γ : ℝ) : Measure ℝ :=
  if 0 < γ then
    volume.withDensity fun ω => ENNReal.ofReal (lorentzianSpectralDensity ε w γ ω / Real.pi)
  else 0

lemma lorentzianMeasure_of_pos {L : ℕ} (ε w : Fin L → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    lorentzianMeasure ε w γ =
      volume.withDensity fun ω => ENNReal.ofReal (lorentzianSpectralDensity ε w γ ω / Real.pi) :=
  ite_eq_left hγ

/-- The discrete spectral measure `dμ_disc(ω) = ∑_p w_p δ(ω - ε_p)`. -/
def discreteMeasure {L : ℕ} (ε w : Fin L → ℝ) : Measure ℝ :=
  ∑ p : Fin L, ENNReal.ofReal (w p) • Measure.dirac (ε p)

lemma integrable_lorentzianSpectralDensity_div_pi {L : ℕ} (ε w : Fin L → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun ω => lorentzianSpectralDensity ε w γ ω / Real.pi) := by
  have heq : (fun ω => lorentzianSpectralDensity ε w γ ω / Real.pi) =
      fun ω => ∑ p : Fin L, w p * lorentzianProbDensity γ (ε p) ω :=
    funext (lorentzianSpectralDensity_div_pi ε w γ)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun p _ =>
    (lorentzianProbDensity_integrable hγ (ε p)).const_mul (w p)

lemma integral_lorentzianSpectralDensity_div_pi {L : ℕ} (ε w : Fin L → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∫ ω, lorentzianSpectralDensity ε w γ ω / Real.pi = ∑ p : Fin L, w p := by
  have heq : (fun ω => lorentzianSpectralDensity ε w γ ω / Real.pi) =
      fun ω => ∑ p : Fin L, w p * lorentzianProbDensity γ (ε p) ω :=
    funext (lorentzianSpectralDensity_div_pi ε w γ)
  rw [heq, integral_finsetSum _ fun p _ =>
    (lorentzianProbDensity_integrable hγ (ε p)).const_mul (w p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, lorentzianProbDensity_integral hγ (ε p), mul_one]

/-- `lorentzianMeasure ε w γ` is unconditionally a finite measure on `ℝ`. -/
instance isFiniteMeasure_lorentzianMeasure {L : ℕ} (ε w : Fin L → ℝ) (γ : ℝ) :
    IsFiniteMeasure (lorentzianMeasure ε w γ) := by
  unfold lorentzianMeasure
  split_ifs with hγ
  · refine isFiniteMeasure_withDensity ?_
    have hi : Integrable (fun ω => ∑ p : Fin L, |w p| * lorentzianProbDensity γ (ε p) ω) :=
      integrable_finsetSum Finset.univ fun p _ =>
        (lorentzianProbDensity_integrable hγ (ε p)).const_mul |w p|
    have hle : ∀ ω : ℝ,
        ENNReal.ofReal (lorentzianSpectralDensity ε w γ ω / Real.pi) ≤
          ENNReal.ofReal (∑ p : Fin L, |w p| * lorentzianProbDensity γ (ε p) ω) := fun ω => by
      apply ENNReal.ofReal_le_ofReal
      rw [lorentzianSpectralDensity_div_pi]
      refine Finset.sum_le_sum fun p _ => ?_
      exact mul_le_mul_of_nonneg_right (le_abs_self (w p))
        (lorentzianProbDensity_nonneg hγ.le (ε p) ω)
    have hlint : (∫⁻ ω, ENNReal.ofReal (lorentzianSpectralDensity ε w γ ω / Real.pi)) ≤
        ∫⁻ ω, ENNReal.ofReal (∑ p : Fin L, |w p| * lorentzianProbDensity γ (ε p) ω) :=
      lintegral_mono hle
    have hfin : (∫⁻ ω, ENNReal.ofReal (∑ p : Fin L, |w p| * lorentzianProbDensity γ (ε p) ω)) ≠ ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun ω =>
        Finset.sum_nonneg fun p _ =>
          mul_nonneg (abs_nonneg _) (lorentzianProbDensity_nonneg hγ.le _ _))]
      exact ENNReal.ofReal_ne_top
    exact (lt_of_le_of_lt hlint (lt_top_iff_ne_top.mpr hfin)).ne
  · infer_instance

lemma lorentzianMeasure_real_univ {L : ℕ} {ε w : Fin L → ℝ} {γ : ℝ}
    (hw : ∀ p, 0 ≤ w p) (hγ : 0 < γ) :
    (lorentzianMeasure ε w γ).real Set.univ = ∑ p : Fin L, w p := by
  rw [Measure.real, lorentzianMeasure_of_pos ε w hγ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hi := integrable_lorentzianSpectralDensity_div_pi ε w hγ
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun ω =>
    div_nonneg (lorentzianSpectralDensity_nonneg hw hγ.le ω) Real.pi_pos.le),
    integral_lorentzianSpectralDensity_div_pi ε w hγ,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun p _ => hw p)]

instance isFiniteMeasure_discreteMeasure {L : ℕ} (ε w : Fin L → ℝ) :
    IsFiniteMeasure (discreteMeasure ε w) := by
  unfold discreteMeasure
  refine Finset.sum_induction _ (fun μ : Measure ℝ => IsFiniteMeasure μ)
    (fun _ _ _ _ => inferInstance) inferInstance fun p _ => ?_
  exact ⟨by simp⟩

/-- Integrating any bounded continuous function `g : ℝ → ℂ` against `lorentzianMeasure ε w γ`
    equals the weighted sum of Lorentzian convolutions. -/
lemma integral_lorentzianMeasure {L : ℕ} {ε w : Fin L → ℝ} {γ : ℝ}
    (hw : ∀ p, 0 ≤ w p) (hγ : 0 < γ) {g : ℝ → ℂ} (hcg : Continuous g)
    {C : ℝ} (hbd : ∀ ω, ‖g ω‖ ≤ C) :
    ∫ ω, g ω ∂(lorentzianMeasure ε w γ) =
      ∑ p : Fin L, (w p : ℂ) * ∫ ω, (lorentzianProbDensity γ (ε p) ω : ℂ) * g ω := by
  have hmeas : Measurable fun ω => ENNReal.ofReal (lorentzianSpectralDensity ε w γ ω / Real.pi) :=
    ((lorentzianSpectralDensity_continuous ε w hγ).div_const Real.pi).measurable.ennreal_ofReal
  have hlt : ∀ᵐ ω, ENNReal.ofReal (lorentzianSpectralDensity ε w γ ω / Real.pi) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [lorentzianMeasure_of_pos ε w hγ, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hsmul : ∀ ω,
      (ENNReal.ofReal (lorentzianSpectralDensity ε w γ ω / Real.pi)).toReal • g ω =
        ∑ p : Fin L, (w p : ℂ) * ((lorentzianProbDensity γ (ε p) ω : ℂ) * g ω) := by
    intro ω
    rw [ENNReal.toReal_ofReal (div_nonneg (lorentzianSpectralDensity_nonneg hw hγ.le ω)
      Real.pi_pos.le), lorentzianSpectralDensity_div_pi, Complex.real_smul, Complex.ofReal_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.ofReal_mul, mul_assoc]
  simp_rw [hsmul]
  have hint_p : ∀ p : Fin L, Integrable (fun ω => (lorentzianProbDensity γ (ε p) ω : ℂ) * g ω) := by
    intro p
    refine ((lorentzianProbDensity_integrable hγ (ε p)).norm.const_mul (max C 0)).mono' ?_
      (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((Complex.continuous_ofReal.comp (lorentzianProbDensity_continuous hγ (ε p))).mul
        hcg).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hbd ω).trans (le_max_left C 0))
        (norm_nonneg (lorentzianProbDensity γ (ε p) ω))
  rw [integral_finsetSum _ fun p _ => (hint_p p).const_mul (w p : ℂ)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul]

/-- Integrating any bounded continuous function `g : ℝ → ℂ` against `discreteMeasure ε w`
    equals `∑ p, (w p : ℂ) * g (ε p)`. -/
lemma integral_discreteMeasure {L : ℕ} {ε w : Fin L → ℝ} (hw : ∀ p, 0 ≤ w p)
    {g : ℝ → ℂ} (hcg : Continuous g) {C : ℝ} (hbd : ∀ ω, ‖g ω‖ ≤ C) :
    ∫ ω, g ω ∂(discreteMeasure ε w) = ∑ p : Fin L, (w p : ℂ) * g (ε p) := by
  have hint : ∀ p : Fin L, Integrable g (ENNReal.ofReal (w p) • Measure.dirac (ε p)) := fun p => by
    have : IsFiniteMeasure (ENNReal.ofReal (w p) • Measure.dirac (ε p)) := ⟨by simp⟩
    exact Integrable.of_bound hcg.aestronglyMeasurable C (Filter.Eventually.of_forall hbd)
  rw [discreteMeasure, integral_finsetSum_measure fun p _ => hint p]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, integral_dirac' g (ε p) hcg.stronglyMeasurable,
    ENNReal.toReal_ofReal (hw p), Complex.real_smul]

/-- The hybridization function of `discreteMeasure ε w` lies in `bathL1 Cl (∑ p, w p)`. -/
lemma specL1_discreteMeasure_mem_bathL1 (Cl : Closed) {L : ℕ} {ε w : Fin L → ℝ}
    (hw : ∀ p, 0 ≤ w p) :
    specL1 Cl (discreteMeasure ε w) ∈ bathL1 Cl (∑ p : Fin L, w p) := by
  refine ⟨specBM Cl (discreteMeasure ε w), rfl, L, ε, w, hw, rfl, ?_⟩
  funext s s'
  have h1 : bmEv (CT Cl) (specBM Cl (discreteMeasure ε w)) s s' =
      ∫ ω, Hyb.level Cl (s.1, s'.1) ω ∂(discreteMeasure ε w) := rfl
  rw [h1, integral_discreteMeasure hw (continuous_level Cl _) (norm_level_le Cl _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Hyb.level, mul_assoc]
  rfl

/-- **Hybridization kernel `L¹(C × C)` difference bound (general closed contour, gapped):**
    Let `Cl` be any closed contour with real-time span `|(Cl.z s₁ - Cl.z s₂).re| ≤ T` (`T ≥ 0`),
    and let `(ε, w)` be a discrete bath of `L` modes with `w_p ≥ 0` and `|ε_p| ≥ Δ_min > 0`.
    Then for any Lorentzian width `γ > 0`,
    `‖specL1 Cl (lorentzianMeasure ε w γ) - specL1 Cl (discreteMeasure ε w)‖ ≤ 4 L_C^2 (∑ w_p) γ (T + 1 / Δ_min)`. -/
theorem lorentzian_kernel_L1_sub_le (Cl : Closed) {L : ℕ} {ε w : Fin L → ℝ}
    {γ Δ_min T : ℝ} (hw : ∀ p, 0 ≤ w p) (hγ : 0 < γ) (hΔ : 0 < Δ_min)
    (hgap : ∀ p, Δ_min ≤ |ε p|) (hT : 0 ≤ T)
    (hre : ∀ s₁ s₂ : CT Cl, |(Cl.z s₁.1 - Cl.z s₂.1).re| ≤ T) :
    ‖specL1 Cl (lorentzianMeasure ε w γ) - specL1 Cl (discreteMeasure ε w)‖ ≤
      4 * arcLen Cl ^ 2 * (∑ p : Fin L, w p) * γ * (T + 1 / Δ_min) := by
  rw [specL1, specL1, ← map_sub]
  have hbm_bound : ‖specBM Cl (lorentzianMeasure ε w γ) - specBM Cl (discreteMeasure ε w)‖ ≤
      4 * (∑ p : Fin L, w p) * γ * (T + 1 / Δ_min) := by
    have hnn : 0 ≤ 4 * (∑ p : Fin L, w p) * γ * (T + 1 / Δ_min) := by
      have : 0 ≤ ∑ p : Fin L, w p := Finset.sum_nonneg fun p _ => hw p
      positivity
    refine lp.norm_le_of_forall_le hnn fun q => ?_
    change ‖specFn Cl (lorentzianMeasure ε w γ) id (q.1.1, q.2.1) -
      specFn Cl (discreteMeasure ε w) id (q.1.1, q.2.1)‖ ≤ _
    simp only [specFn, id_eq]
    rw [integral_lorentzianMeasure hw hγ (continuous_level Cl _) (norm_level_le Cl _),
      integral_discreteMeasure hw (continuous_level Cl _) (norm_level_le Cl _),
      ← Finset.sum_sub_distrib]
    calc ‖∑ p : Fin L, ((w p : ℂ) * (∫ ω, (lorentzianProbDensity γ (ε p) ω : ℂ) *
            Hyb.level Cl (q.1.1, q.2.1) ω) - (w p : ℂ) * Hyb.level Cl (q.1.1, q.2.1) (ε p))‖
        ≤ ∑ p : Fin L, ‖(w p : ℂ) * ((∫ ω, (lorentzianProbDensity γ (ε p) ω : ℂ) *
            Hyb.level Cl (q.1.1, q.2.1) ω) - Hyb.level Cl (q.1.1, q.2.1) (ε p))‖ := by
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_sub]
      _ ≤ ∑ p : Fin L, w p * (4 * γ * (T + 1 / Δ_min)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw p)]
          exact mul_le_mul_of_nonneg_left
            (lorentzian_level_sub_le Cl (q.1.1, q.2.1) hγ hΔ (hgap p) hT (hre q.1 q.2)) (hw p)
      _ = (∑ p : Fin L, w p) * (4 * γ * (T + 1 / Δ_min)) := by rw [← Finset.sum_mul]
      _ = 4 * (∑ p : Fin L, w p) * γ * (T + 1 / Δ_min) := by ring
  calc ‖inc Cl (specBM Cl (lorentzianMeasure ε w γ) - specBM Cl (discreteMeasure ε w))‖
      ≤ arcLen Cl ^ 2 *
          ‖specBM Cl (lorentzianMeasure ε w γ) - specBM Cl (discreteMeasure ε w)‖ :=
        norm_inc_le Cl _
    _ ≤ arcLen Cl ^ 2 * (4 * (∑ p : Fin L, w p) * γ * (T + 1 / Δ_min)) :=
        mul_le_mul_of_nonneg_left hbm_bound (sq_nonneg _)
    _ = 4 * arcLen Cl ^ 2 * (∑ p : Fin L, w p) * γ * (T + 1 / Δ_min) := by ring

/-- Real-time span of the one-fold Keldysh contour: `|(kz T β s₁ - kz T β s₂).re| ≤ T`. -/
lemma keldysh_re_sub_le {T β : ℝ} (hT : 0 ≤ T) (s₁ s₂ : ℝ) :
    |(kz T β s₁ - kz T β s₂).re| ≤ T := by
  have hmem : ∀ s : ℝ, 0 ≤ (kz T β s).re ∧ (kz T β s).re ≤ T := fun s => by
    rw [kz_re]
    refine ⟨le_max_left _ _, max_le hT ?_⟩
    rcases le_total s T with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  rw [Complex.sub_re, abs_le]
  have h1 := hmem s₁
  have h2 := hmem s₂
  constructor <;> linarith

/-- **Hybridization kernel `L¹(C × C)` difference bound on the Keldysh contour:**
    Matches Section 7.2 of the paper verbatim:
    `‖Δ_lor - Δ_disc‖₁ ≤ 4 L_C^2 L V^2 γ (T + 1 / Δ_min)` where `L_C = 2T + β`. -/
theorem lorentzian_kernel_L1_sub_le_keldysh {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hpos : 0 < 2 * T + β) {L : ℕ} {ε w : Fin L → ℝ} {γ Δ_min V : ℝ}
    (hw : ∀ p, 0 ≤ w p) (hwV : ∀ p, w p ≤ V ^ 2)
    (hγ : 0 < γ) (hΔ : 0 < Δ_min) (hgap : ∀ p, Δ_min ≤ |ε p|) :
    let Cl := keldysh T β hT hβ hpos
    ‖specL1 Cl (lorentzianMeasure ε w γ) - specL1 Cl (discreteMeasure ε w)‖ ≤
      4 * (2 * T + β) ^ 2 * (L : ℝ) * V ^ 2 * γ * (T + 1 / Δ_min) := by
  intro Cl
  have h1 := lorentzian_kernel_L1_sub_le Cl hw hγ hΔ hgap hT
    (fun s₁ s₂ => keldysh_re_sub_le hT s₁.1 s₂.1)
  rw [arcLen_keldysh] at h1
  have hsum : ∑ p : Fin L, w p ≤ (L : ℝ) * V ^ 2 := by
    calc ∑ p : Fin L, w p ≤ ∑ _p : Fin L, V ^ 2 := Finset.sum_le_sum fun p _ => hwV p
      _ = (L : ℝ) * V ^ 2 := by simp
  have hcoeff : 0 ≤ 4 * (2 * T + β) ^ 2 * γ * (T + 1 / Δ_min) := by positivity
  calc ‖specL1 Cl (lorentzianMeasure ε w γ) - specL1 Cl (discreteMeasure ε w)‖
      ≤ 4 * (2 * T + β) ^ 2 * (∑ p : Fin L, w p) * γ * (T + 1 / Δ_min) := h1
    _ = (∑ p : Fin L, w p) * (4 * (2 * T + β) ^ 2 * γ * (T + 1 / Δ_min)) := by ring
    _ ≤ ((L : ℝ) * V ^ 2) * (4 * (2 * T + β) ^ 2 * γ * (T + 1 / Δ_min)) :=
        mul_le_mul_of_nonneg_right hsum hcoeff
    _ = 4 * (2 * T + β) ^ 2 * (L : ℝ) * V ^ 2 * γ * (T + 1 / Δ_min) := by ring

end SpectralMeasures

/-! ### 5. Composition with Lemma 2 (`stability_continuum`) and Theorem 8 BQP gap -/

section StabilityComposition

open Hyb

/-- **Lorentzian bath stability on any closed contour (composed with `stability_continuum`).**
    If `4 L_C^2 (∑ w_p) γ (T + 1 / Δ_min) ≤ 1 / 4`, then the Lorentzian-broadened bath has
    nonzero partition function `Z_lor ≠ 0`, and every admissible contour correlator `C[X]`
    changes by at most `16 L_C^2 (∑ w_p) γ (T + 1 / Δ_min)`. -/
theorem lorentzian_correlator_stability_continuum {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (Cl : Closed) (I : ImpurityData n) {L : ℕ} {ε w : Fin L → ℝ}
    {γ Δ_min T : ℝ} (hw : ∀ p, 0 ≤ w p) (hγ : 0 < γ) (hΔ : 0 < Δ_min)
    (hgap : ∀ p, Δ_min ≤ |ε p|) (hT : 0 ≤ T)
    (hre : ∀ s₁ s₂ : CT Cl, |(Cl.z s₁.1 - Cl.z s₂.1).re| ≤ T)
    (hguard : 4 * arcLen Cl ^ 2 * (∑ p : Fin L, w p) * γ * (T + 1 / Δ_min) ≤ 1 / 4)
    {X : List (Ins n)} (hX : Adm Cl I X) :
    let Δ_disc := specL1 Cl (discreteMeasure ε w)
    let Δ_lor := specL1 Cl (lorentzianMeasure ε w γ)
    hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_lor) [] ≠ 0 ∧
      ‖hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_disc) X /
        hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_disc) []‖ ≤ 1 ∧
      ‖hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_lor) X /
          hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_lor) [] -
        hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_disc) X /
          hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_disc) []‖ ≤
        16 * arcLen Cl ^ 2 * (∑ p : Fin L, w p) * γ * (T + 1 / Δ_min) := by
  intro Δ_disc Δ_lor
  have hker := lorentzian_kernel_L1_sub_le Cl hw hγ hΔ hgap hT hre
  have hmem : Δ_disc ∈ _root_.closure (⋃ W, bathL1 Cl W) :=
    subset_closure (Set.mem_iUnion.mpr ⟨∑ p, w p, specL1_discreteMeasure_mem_bathL1 Cl (ε := ε) hw⟩)
  have hst := stability_continuum I hmem Δ_lor (hker.trans hguard) hX
  refine ⟨hst.1, hst.2.1, hst.2.2.trans ?_⟩
  linarith

/-- **Theorem 8 (Continuous Lorentzian bath stability on the Keldysh contour):**
    With the inverse-polynomial linewidth
    `γ = δ / (32 L_C^2 L V^2 (T + 1 / Δ_min))` (`L_C = 2T + β`, `0 < δ ≤ 2`),
    the width-`γ` Lorentzian-broadened bath satisfies `‖Δ_lor - Δ_disc‖₁ ≤ δ / 8 ≤ 1 / 4`,
    and Lemma 2 (`stability_continuum`) yields `Z_lor ≠ 0` and
    `‖C_lor[X] - C_disc[X]‖ ≤ δ / 2` (in particular `≤ δ`) for every admissible insertion `X`
    (including the real-time single-particle Green's function `greenIns I.d q.1.1 q.2.1`). -/
theorem theorem_eight_lorentzian_bath_stability_keldysh {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (I : ImpurityData n) {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hpos : 0 < 2 * T + β) {L : ℕ} (hL : 0 < L) {ε w : Fin L → ℝ}
    {Δ_min V δ : ℝ} (hw : ∀ p, 0 ≤ w p) (hwV : ∀ p, w p ≤ V ^ 2)
    (hΔ : 0 < Δ_min) (hgap : ∀ p, Δ_min ≤ |ε p|)
    (hV : 0 < V) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    {X : List (Ins n)} (hX : Adm (keldysh T β hT hβ hpos) I X) :
    let Cl := keldysh T β hT hβ hpos
    let L_C := 2 * T + β
    let γ := δ / (32 * L_C ^ 2 * (L : ℝ) * V ^ 2 * (T + 1 / Δ_min))
    let Δ_disc := specL1 Cl (discreteMeasure ε w)
    let Δ_lor := specL1 Cl (lorentzianMeasure ε w γ)
    0 < γ ∧
      ‖Δ_lor - Δ_disc‖ ≤ δ / 8 ∧
      hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_lor) [] ≠ 0 ∧
      ‖hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_lor) X /
          hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_lor) [] -
        hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_disc) X /
          hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ_disc) []‖ ≤ δ / 2 := by
  intro Cl L_C γ Δ_disc Δ_lor
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hγ : 0 < γ := by positivity
  have hker := lorentzian_kernel_L1_sub_le_keldysh hT hβ hpos hw hwV hγ hΔ hgap
  have hker_arith :
      4 * L_C ^ 2 * (L : ℝ) * V ^ 2 * γ * (T + 1 / Δ_min) = δ / 8 := by
    simp only [γ]
    have hLC_ne : L_C ≠ 0 := hpos.ne'
    have hTD_ne : T + 1 / Δ_min ≠ 0 := (by positivity : 0 < T + 1 / Δ_min).ne'
    field_simp [hLC_ne, hL'.ne', hV.ne', hTD_ne]
    ring
  have hker_le : ‖Δ_lor - Δ_disc‖ ≤ δ / 8 := hker.trans_eq hker_arith
  have hmem : Δ_disc ∈ _root_.closure (⋃ W, bathL1 Cl W) :=
    subset_closure (Set.mem_iUnion.mpr ⟨∑ p, w p, specL1_discreteMeasure_mem_bathL1 Cl (ε := ε) hw⟩)
  have hst := stability_continuum I hmem Δ_lor (hker_le.trans (by linarith)) hX
  have hext := lorentzian_bath_extension_bound hδ0 hpos hL' hV (show 0 < T + 1 / Δ_min by positivity)
  have _ : 4 * (4 * L_C ^ 2 * (L : ℝ) * V ^ 2 * γ * (T + 1 / Δ_min)) ≤ δ := hext
  refine ⟨hγ, hker_le, hst.1, ?_⟩
  have := hst.2.2
  linarith

/-- **Theorem 8 (Continuous Lorentzian bath BQP decision gap):**
    Composing `theorem_eight_lorentzian_bath_stability_keldysh` with `bqp_decision_gap`:
    if the discrete bath correlator `G_disc = C_disc[X]` approximates
    `e^{-i ω₀ t} (-i)^M (1 - 2 p_acc)` to error `δ_disc`, and `δ_disc + δ / 2 ≤ 1 / 10`,
    then at linewidth `γ = δ / (32 L_C^2 L V^2 (T + 1 / Δ_min))` the continuous Lorentzian bath
    correlator `G_lor = C_lor[X]` satisfies `‖G_lor - e^{-i ω₀ t} (-i)^M (1 - 2 p_acc)‖ ≤ 1 / 10`
    and separates YES (`p_acc ≥ 2/3 ⇒ r_lor ≤ -7/30`) from NO (`p_acc ≤ 1/3 ⇒ r_lor ≥ 7/30`). -/
theorem theorem_eight_lorentzian_bqp_decision_gap {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (imp : ImpurityData n) {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hpos : 0 < 2 * T + β) {L : ℕ} (hL : 0 < L) {ε w : Fin L → ℝ}
    {Δ_min V δ δ_disc ω₀ t p_acc : ℝ} {M : ℕ}
    (hw : ∀ p, 0 ≤ w p) (hwV : ∀ p, w p ≤ V ^ 2)
    (hΔ : 0 < Δ_min) (hgap : ∀ p, Δ_min ≤ |ε p|)
    (hV : 0 < V) (hδ0 : 0 < δ) (hbudget : δ_disc + δ / 2 ≤ 1 / 10)
    (hδ_disc0 : 0 ≤ δ_disc)
    {X : List (Ins n)} (hX : Adm (keldysh T β hT hβ hpos) imp X)
    (hdisc :
      let Cl := keldysh T β hT hβ hpos
      let Δ_disc := specL1 Cl (discreteMeasure ε w)
      ‖hyb Cl.toContour (cm Cl) imp.Himp imp.d (ker Cl Δ_disc) X /
          hyb Cl.toContour (cm Cl) imp.Himp imp.d (ker Cl Δ_disc) [] -
        Complex.exp (-(Complex.I * (ω₀ * t))) * (-Complex.I) ^ M *
          ((1 - 2 * p_acc : ℝ) : ℂ)‖ ≤ δ_disc) :
    let Cl := keldysh T β hT hβ hpos
    let L_C := 2 * T + β
    let γ := δ / (32 * L_C ^ 2 * (L : ℝ) * V ^ 2 * (T + 1 / Δ_min))
    let G_lor :=
      hyb Cl.toContour (cm Cl) imp.Himp imp.d (ker Cl (specL1 Cl (lorentzianMeasure ε w γ))) X /
        hyb Cl.toContour (cm Cl) imp.Himp imp.d (ker Cl (specL1 Cl (lorentzianMeasure ε w γ))) []
    let r_lor := (Complex.I ^ M * Complex.exp (Complex.I * (ω₀ * t)) * G_lor).re
    ‖G_lor - Complex.exp (-(Complex.I * (ω₀ * t))) * (-Complex.I) ^ M *
        ((1 - 2 * p_acc : ℝ) : ℂ)‖ ≤ 1 / 10 ∧
      (2 / 3 ≤ p_acc → r_lor ≤ -(7 / 30)) ∧ (p_acc ≤ 1 / 3 → 7 / 30 ≤ r_lor) := by
  intro Cl L_C γ G_lor r_lor
  have hδ2 : δ ≤ 2 := by linarith
  obtain ⟨-, -, -, hstab⟩ := theorem_eight_lorentzian_bath_stability_keldysh imp hT hβ hpos hL
    hw hwV hΔ hgap hV hδ0 hδ2 hX
  set G_disc :=
    hyb Cl.toContour (cm Cl) imp.Himp imp.d (ker Cl (specL1 Cl (discreteMeasure ε w))) X /
      hyb Cl.toContour (cm Cl) imp.Himp imp.d (ker Cl (specL1 Cl (discreteMeasure ε w))) []
  have hread : ‖G_lor - Complex.exp (-(Complex.I * (ω₀ * t))) * (-Complex.I) ^ M *
      ((1 - 2 * p_acc : ℝ) : ℂ)‖ ≤ δ_disc + δ / 2 := by
    have := bqp_green_function_readout (G_β := G_lor) (G_gs := G_disc)
      (ω₀ := ω₀) (t := t) (p_acc := p_acc) (M := M) hstab hdisc
    linarith
  have h10 : ‖G_lor - Complex.exp (-(Complex.I * (ω₀ * t))) * (-Complex.I) ^ M *
      ((1 - 2 * p_acc : ℝ) : ℂ)‖ ≤ 1 / 10 := hread.trans hbudget
  have hgap_res := bqp_decision_gap h10 le_rfl
  exact ⟨h10, hgap_res.1, hgap_res.2⟩

end StabilityComposition

/-! ### 6. Multi-channel (`Fin m`) Lorentzian broadening via `stability_channels` -/

section MultiChannelLorentzian

open Hyb

/-- Multi-channel matrix-valued Lorentzian spectral density
    `(Γ_γ(ω))_{α,α'} = ∑_p V_{α,p} V̄_{α',p} γ / ((ω - ω_p)^2 + γ^2)`. -/
def lorentzianMatrixSpectralDensity {m r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ)
    (γ u : ℝ) (α₁ α₂ : Fin m) : ℂ :=
  ∑ p : Fin r, V α₁ p * conj (V α₂ p) * ((γ / ((u - ω p) ^ 2 + γ ^ 2) : ℝ) : ℂ)

/-- Multi-channel discrete contour hybridization kernel on `Lab m`. -/
def discreteChannelKernel (Cl : Closed) {m r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ)
    (y : Lab m) : ℂ :=
  -(Cl.dz y.1.1 * Cl.dz y.2.1) *
    ∑ p : Fin r, V y.1.2 p * conj (V y.2.2 p) * Hyb.level Cl (y.1.1, y.2.1) (ω p)

/-- Multi-channel width-`γ` Lorentzian-broadened contour hybridization kernel on `Lab m`. -/
def lorentzianChannelKernel (Cl : Closed) {m r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ)
    (γ : ℝ) (y : Lab m) : ℂ :=
  -(Cl.dz y.1.1 * Cl.dz y.2.1) *
    ∑ p : Fin r, V y.1.2 p * conj (V y.2.2 p) *
      ∫ u, (lorentzianProbDensity γ (ω p) u : ℂ) * Hyb.level Cl (y.1.1, y.2.1) u

/-- Single-mode Lorentzian probability measure `(γ/π) / ((u - ε₀)^2 + γ^2) du`. -/
def lorentzianUnitMeasure (γ ε₀ : ℝ) : Measure ℝ :=
  volume.withDensity fun u => ENNReal.ofReal (lorentzianProbDensity γ ε₀ u)

lemma isFiniteMeasure_lorentzianUnitMeasure {γ : ℝ} (hγ : 0 < γ) (ε₀ : ℝ) :
    IsFiniteMeasure (lorentzianUnitMeasure γ ε₀) := by
  unfold lorentzianUnitMeasure
  refine isFiniteMeasure_withDensity ?_
  have hi := lorentzianProbDensity_integrable hγ ε₀
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun u => lorentzianProbDensity_nonneg hγ.le ε₀ u)]
  exact ENNReal.ofReal_ne_top

lemma integral_lorentzianUnitMeasure_level (Cl : Closed) {γ : ℝ} (hγ : 0 < γ) (ε₀ : ℝ)
    (q : ℝ × ℝ) :
    ∫ u, (lorentzianProbDensity γ ε₀ u : ℂ) * Hyb.level Cl q u =
      specFn Cl (lorentzianUnitMeasure γ ε₀) id q := by
  have : IsFiniteMeasure (lorentzianUnitMeasure γ ε₀) :=
    isFiniteMeasure_lorentzianUnitMeasure hγ ε₀
  have hmeas : Measurable fun u => ENNReal.ofReal (lorentzianProbDensity γ ε₀ u) :=
    (lorentzianProbDensity_continuous hγ ε₀).measurable.ennreal_ofReal
  have hlt : ∀ᵐ u, ENNReal.ofReal (lorentzianProbDensity γ ε₀ u) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [specFn, lorentzianUnitMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  congr 1; funext u
  rw [ENNReal.toReal_ofReal (lorentzianProbDensity_nonneg hγ.le ε₀ u), Complex.real_smul, id_eq]

/-- `lorentzianChannelKernel` is integrable on `nu2 Cl m`. -/
lemma integrable_lorentzianChannelKernel (Cl : Closed) {m r : ℕ} (ω : Fin r → ℝ)
    (V : Fin m → Fin r → ℂ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (lorentzianChannelKernel Cl ω V γ) (nu2 Cl m) := by
  have hmeas_one : ∀ p : Fin r,
      Measurable fun y : Lab m =>
        ∫ u, (lorentzianProbDensity γ (ω p) u : ℂ) * Hyb.level Cl (y.1.1, y.2.1) u := by
    intro p
    have : IsFiniteMeasure (lorentzianUnitMeasure γ (ω p)) :=
      isFiniteMeasure_lorentzianUnitMeasure hγ (ω p)
    have hfun : (fun y : Lab m =>
        ∫ u, (lorentzianProbDensity γ (ω p) u : ℂ) * Hyb.level Cl (y.1.1, y.2.1) u) =
        fun y : Lab m => specFn Cl (lorentzianUnitMeasure γ (ω p)) id (y.1.1, y.2.1) :=
      funext fun y => integral_lorentzianUnitMeasure_level Cl hγ (ω p) (y.1.1, y.2.1)
    rw [hfun]
    exact (measurable_specFn Cl (lorentzianUnitMeasure γ (ω p)) measurable_id).comp
      measurable_times
  have hmeas_K : Measurable (lorentzianChannelKernel Cl ω V γ) := by
    unfold lorentzianChannelKernel
    have hdz1 : Measurable fun y : Lab m => Cl.dz y.1.1 :=
      Cl.dz_meas.comp (measurable_fst.comp measurable_fst)
    have hdz2 : Measurable fun y : Lab m => Cl.dz y.2.1 :=
      Cl.dz_meas.comp (measurable_fst.comp measurable_snd)
    refine (hdz1.mul hdz2).neg.mul (Finset.measurable_sum Finset.univ fun p _ => ?_)
    have hV1 : Measurable fun y : Lab m => V y.1.2 p :=
      (measurable_of_finite (fun α : Fin m => V α p)).comp (measurable_snd.comp measurable_fst)
    have hV2 : Measurable fun y : Lab m => conj (V y.2.2 p) :=
      (measurable_of_finite (fun α : Fin m => conj (V α p))).comp (measurable_snd.comp measurable_snd)
    exact (hV1.mul hV2).mul (hmeas_one p)
  set C : ℝ := Cl.M ^ 2 * ∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2
  have hbd : ∀ y : Lab m, ‖lorentzianChannelKernel Cl ω V γ y‖ ≤ C := by
    intro y
    unfold lorentzianChannelKernel
    rw [norm_mul, norm_neg, norm_mul]
    have hM := M_nonneg Cl
    have hdz : ‖Cl.dz y.1.1‖ * ‖Cl.dz y.2.1‖ ≤ Cl.M ^ 2 := by
      rw [sq]; exact mul_le_mul (Cl.dz_le _) (Cl.dz_le _) (norm_nonneg _) hM
    have hsum : ‖∑ p : Fin r, V y.1.2 p * conj (V y.2.2 p) *
        ∫ u, (lorentzianProbDensity γ (ω p) u : ℂ) * Hyb.level Cl (y.1.1, y.2.1) u‖ ≤
        ∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have hint_le : ‖∫ u, (lorentzianProbDensity γ (ω p) u : ℂ) *
          Hyb.level Cl (y.1.1, y.2.1) u‖ ≤ 1 := by
        calc ‖∫ u, (lorentzianProbDensity γ (ω p) u : ℂ) * Hyb.level Cl (y.1.1, y.2.1) u‖
            ≤ ∫ u, ‖(lorentzianProbDensity γ (ω p) u : ℂ) * Hyb.level Cl (y.1.1, y.2.1) u‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u, lorentzianProbDensity γ (ω p) u := by
              have hi_p : Integrable (fun u => ‖(lorentzianProbDensity γ (ω p) u : ℂ) *
                  Hyb.level Cl (y.1.1, y.2.1) u‖) := by
                refine (lorentzianProbDensity_integrable hγ (ω p)).mono' ?_
                  (Filter.Eventually.of_forall fun u => ?_)
                · exact ((Complex.continuous_ofReal.comp
                    (lorentzianProbDensity_continuous hγ (ω p))).mul
                    (continuous_level Cl _)).norm.aestronglyMeasurable
                · rw [norm_norm, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (lorentzianProbDensity_nonneg hγ.le _ _)]
                  exact mul_le_of_le_one_right (lorentzianProbDensity_nonneg hγ.le _ _)
                    (norm_level_le Cl _ _)
              refine integral_mono hi_p (lorentzianProbDensity_integrable hγ (ω p)) fun u => ?_
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (lorentzianProbDensity_nonneg hγ.le _ _)]
              exact mul_le_of_le_one_right (lorentzianProbDensity_nonneg hγ.le _ _)
                (norm_level_le Cl _ _)
          _ = 1 := lorentzianProbDensity_integral hγ (ω p)
      have hV1 : ‖V y.1.2 p‖ ≤ ∑ α : Fin m, ‖V α p‖ :=
        Finset.single_le_sum (f := fun α => ‖V α p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
      have hV2 : ‖V y.2.2 p‖ ≤ ∑ α : Fin m, ‖V α p‖ :=
        Finset.single_le_sum (f := fun α => ‖V α p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
      calc ‖V y.1.2 p‖ * ‖V y.2.2 p‖ *
            ‖∫ u, (lorentzianProbDensity γ (ω p) u : ℂ) * Hyb.level Cl (y.1.1, y.2.1) u‖
          ≤ ‖V y.1.2 p‖ * ‖V y.2.2 p‖ * 1 :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = ‖V y.1.2 p‖ * ‖V y.2.2 p‖ := mul_one _
        _ ≤ (∑ α : Fin m, ‖V α p‖) * (∑ α : Fin m, ‖V α p‖) :=
            mul_le_mul hV1 hV2 (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        _ = (∑ α : Fin m, ‖V α p‖) ^ 2 := (sq _).symm
    exact mul_le_mul hdz hsum (norm_nonneg _) (sq_nonneg _)
  exact Integrable.of_bound hmeas_K.aestronglyMeasurable C (Filter.Eventually.of_forall hbd)

/-- **Multi-channel `L¹` kernel difference bound:**
    `knr (nu2 Cl m) (K_lor - K_disc) ≤ 4 L_C^2 (∑_p (∑_α ‖V_{α,p}‖)^2) γ (T + 1 / Δ_min)`. -/
theorem lorentzian_channel_kernel_knr_le (Cl : Closed) {m r : ℕ} (ω : Fin r → ℝ)
    (V : Fin m → Fin r → ℂ) {γ Δ_min T : ℝ}
    (hγ : 0 < γ) (hΔ : 0 < Δ_min) (hgap : ∀ p, Δ_min ≤ |ω p|)
    (hT : 0 ≤ T) (hre : ∀ s₁ s₂ : CT Cl, |(Cl.z s₁.1 - Cl.z s₂.1).re| ≤ T) :
    knr (nu2 Cl m) (lorentzianChannelKernel Cl ω V γ - discreteChannelKernel Cl ω V) ≤
      4 * arcLen Cl ^ 2 * (∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2) * γ * (T + 1 / Δ_min) := by
  have hi_lor := integrable_lorentzianChannelKernel Cl ω V hγ
  have hmeas_disc : Measurable (discreteChannelKernel Cl ω V) := by
    unfold discreteChannelKernel
    have hdz1 : Measurable fun y : Lab m => Cl.dz y.1.1 :=
      Cl.dz_meas.comp (measurable_fst.comp measurable_fst)
    have hdz2 : Measurable fun y : Lab m => Cl.dz y.2.1 :=
      Cl.dz_meas.comp (measurable_fst.comp measurable_snd)
    refine (hdz1.mul hdz2).neg.mul (Finset.measurable_sum Finset.univ fun p _ => ?_)
    have hV1 : Measurable fun y : Lab m => V y.1.2 p :=
      (measurable_of_finite (fun α : Fin m => V α p)).comp (measurable_snd.comp measurable_fst)
    have hV2 : Measurable fun y : Lab m => conj (V y.2.2 p) :=
      (measurable_of_finite (fun α : Fin m => conj (V α p))).comp (measurable_snd.comp measurable_snd)
    have hlv : Measurable fun y : Lab m => Hyb.level Cl (y.1.1, y.2.1) (ω p) :=
      ((measurable_level Cl).comp (measurable_id.prodMk measurable_const)).comp
        (measurable_times (m := m))
    exact (hV1.mul hV2).mul hlv
  have hi_disc : Integrable (discreteChannelKernel Cl ω V) (nu2 Cl m) := by
    refine Integrable.of_bound hmeas_disc.aestronglyMeasurable
      (Cl.M ^ 2 * ∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2) (Filter.Eventually.of_forall fun y => ?_)
    unfold discreteChannelKernel
    rw [norm_mul, norm_neg, norm_mul]
    have hdz : ‖Cl.dz y.1.1‖ * ‖Cl.dz y.2.1‖ ≤ Cl.M ^ 2 := by
      rw [sq]; exact mul_le_mul (Cl.dz_le _) (Cl.dz_le _) (norm_nonneg _) (M_nonneg Cl)
    have hsum : ‖∑ p : Fin r, V y.1.2 p * conj (V y.2.2 p) * Hyb.level Cl (y.1.1, y.2.1) (ω p)‖ ≤
        ∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have hV1 : ‖V y.1.2 p‖ ≤ ∑ α : Fin m, ‖V α p‖ :=
        Finset.single_le_sum (f := fun α => ‖V α p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
      have hV2 : ‖V y.2.2 p‖ ≤ ∑ α : Fin m, ‖V α p‖ :=
        Finset.single_le_sum (f := fun α => ‖V α p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
      calc ‖V y.1.2 p‖ * ‖V y.2.2 p‖ * ‖Hyb.level Cl (y.1.1, y.2.1) (ω p)‖
          ≤ ‖V y.1.2 p‖ * ‖V y.2.2 p‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_level_le Cl _ _) (by positivity)
        _ = ‖V y.1.2 p‖ * ‖V y.2.2 p‖ := mul_one _
        _ ≤ (∑ α : Fin m, ‖V α p‖) * (∑ α : Fin m, ‖V α p‖) :=
            mul_le_mul hV1 hV2 (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        _ = (∑ α : Fin m, ‖V α p‖) ^ 2 := (sq _).symm
    exact mul_le_mul hdz hsum (norm_nonneg _) (sq_nonneg _)
  set B : ℝ := 4 * γ * (T + 1 / Δ_min)
  set F : (ℝ × ℝ) × (Fin m × Fin m) → ℝ := fun p =>
    (‖Cl.dz p.1.1‖ * ‖Cl.dz p.1.2‖) * (B * ∑ k : Fin r, ‖V p.2.1 k‖ * ‖V p.2.2 k‖)
  have hF_int : Integrable F ((cm2 Cl).prod (Measure.count.prod Measure.count)) := by
    have h1 : Integrable (fun q : ℝ × ℝ => ‖Cl.dz q.1‖ * ‖Cl.dz q.2‖) (cm2 Cl) :=
      (integrable_dz Cl).norm.mul_prod (integrable_dz Cl).norm
    exact h1.mul_prod
      (Integrable.of_finite (f := fun c : Fin m × Fin m => B * ∑ k : Fin r, ‖V c.1 k‖ * ‖V c.2 k‖))
  have hF_nu2 : Integrable (fun y : Lab m => F (sepL y)) (nu2 Cl m) :=
    (sepL_preserving.integrable_comp hF_int.aestronglyMeasurable).mpr hF_int
  have hae : ∀ᵐ y ∂nu2 Cl m,
      ‖(lorentzianChannelKernel Cl ω V γ - discreteChannelKernel Cl ω V) y‖ ≤ F (sepL y) := by
    have hmem : ∀ᵐ y ∂nu2 Cl m, y.1.1 ∈ Set.Icc Cl.a Cl.b ∧ y.2.1 ∈ Set.Icc Cl.a Cl.b :=
      measurePreserving_fst_sepL.ae (ae_mem_Icc Cl)
    filter_upwards [hmem] with y hy
    simp only [Pi.sub_apply, lorentzianChannelKernel, discreteChannelKernel, ← mul_sub,
      ← Finset.sum_sub_distrib, norm_mul, norm_neg, F, sepL]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ p : Fin r, V y.1.2 p * conj (V y.2.2 p) *
            ((∫ u, (lorentzianProbDensity γ (ω p) u : ℂ) * Hyb.level Cl (y.1.1, y.2.1) u) -
              Hyb.level Cl (y.1.1, y.2.1) (ω p))‖
        ≤ ∑ p : Fin r, ‖V y.1.2 p * conj (V y.2.2 p) *
            ((∫ u, (lorentzianProbDensity γ (ω p) u : ℂ) * Hyb.level Cl (y.1.1, y.2.1) u) -
              Hyb.level Cl (y.1.1, y.2.1) (ω p))‖ := norm_sum_le _ _
      _ ≤ ∑ p : Fin r, (‖V y.1.2 p‖ * ‖V y.2.2 p‖) * B := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left
            (lorentzian_level_sub_le Cl (y.1.1, y.2.1) hγ hΔ (hgap p) hT
              (hre ⟨y.1.1, hy.1⟩ ⟨y.2.1, hy.2⟩)) (by positivity)
      _ = B * ∑ p : Fin r, ‖V y.1.2 p‖ * ‖V y.2.2 p‖ := by
          rw [← Finset.sum_mul, mul_comm]
  have hmono : knr (nu2 Cl m) (lorentzianChannelKernel Cl ω V γ - discreteChannelKernel Cl ω V) ≤
      ∫ y, F (sepL y) ∂nu2 Cl m :=
    integral_mono_ae (hi_lor.sub hi_disc).norm hF_nu2 hae
  have heval : ∫ y, F (sepL y) ∂nu2 Cl m =
      4 * arcLen Cl ^ 2 * (∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2) * γ * (T + 1 / Δ_min) := by
    rw [integral_sepL hF_int.aestronglyMeasurable,
      integral_prod_mul (f := fun q : ℝ × ℝ => ‖Cl.dz q.1‖ * ‖Cl.dz q.2‖)
        (g := fun c : Fin m × Fin m => B * ∑ k : Fin r, ‖V c.1 k‖ * ‖V c.2 k‖)]
    have hq : ∫ q : ℝ × ℝ, ‖Cl.dz q.1‖ * ‖Cl.dz q.2‖ ∂cm2 Cl = arcLen Cl ^ 2 := by
      rw [integral_prod_mul (f := fun s => ‖Cl.dz s‖) (g := fun s => ‖Cl.dz s‖), sq]; rfl
    have hc : ∫ c : Fin m × Fin m, B * ∑ k : Fin r, ‖V c.1 k‖ * ‖V c.2 k‖
        ∂(Measure.count.prod Measure.count) =
        B * ∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2 := by
      rw [integral_prod _ Integrable.of_finite]
      simp only [integral_count]
      simp_rw [← Finset.mul_sum]
      congr 1
      calc ∑ α₁ : Fin m, ∑ α₂ : Fin m, ∑ p : Fin r, ‖V α₁ p‖ * ‖V α₂ p‖
          = ∑ α₁ : Fin m, ∑ p : Fin r, ∑ α₂ : Fin m, ‖V α₁ p‖ * ‖V α₂ p‖ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p : Fin r, ∑ α₁ : Fin m, ∑ α₂ : Fin m, ‖V α₁ p‖ * ‖V α₂ p‖ := Finset.sum_comm
        _ = ∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hq, hc]
    simp only [B]; ring
  exact hmono.trans_eq heval

/-- **Multi-channel Lorentzian bath stability (composed with `Hyb.stability_channels`):**
    For an `m`-orbital impurity (`S₀ : Sys (Kicks.none Cl) m`, `S₀.Nil`) coupled to `r` discrete
    modes `(ω, V)` with `|ω_p| ≥ Δ_min > 0`, broadening each peak into a width-`γ` Lorentzian
    with `4 L_C^2 (∑_p (∑_α ‖V_{α,p}‖)^2) γ (T + 1 / Δ_min) ≤ 1 / 4` preserves `Z_lor ≠ 0` and
    changes every admissible correlator `S₀.Phi K X / S₀.Phi K []` by at most
    `16 L_C^2 (∑_p (∑_α ‖V_{α,p}‖)^2) γ (T + 1 / Δ_min)`. -/
theorem lorentzian_channels_stability {Cl : Closed} {m r : ℕ}
    {S₀ : Sys (Kicks.none Cl) m} (hs : S₀.Nil) (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ)
    {γ Δ_min T : ℝ} (hγ : 0 < γ) (hΔ : 0 < Δ_min) (hgap : ∀ p, Δ_min ≤ |ω p|)
    (hT : 0 ≤ T) (hre : ∀ s₁ s₂ : CT Cl, |(Cl.z s₁.1 - Cl.z s₂.1).re| ≤ T)
    (hguard :
      4 * arcLen Cl ^ 2 * (∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2) * γ * (T + 1 / Δ_min) ≤ 1 / 4)
    {X : List (Ins S₀.N)} (hX : Adx S₀ X) :
    let K_disc := discreteChannelKernel Cl ω V
    let K_lor := lorentzianChannelKernel Cl ω V γ
    S₀.Phi K_lor [] ≠ 0 ∧ ‖S₀.Phi K_disc X / S₀.Phi K_disc []‖ ≤ 1 ∧
      ‖S₀.Phi K_lor X / S₀.Phi K_lor [] - S₀.Phi K_disc X / S₀.Phi K_disc []‖ ≤
        16 * arcLen Cl ^ 2 * (∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2) * γ * (T + 1 / Δ_min) := by
  intro K_disc K_lor
  have hknr := lorentzian_channel_kernel_knr_le Cl ω V hγ hΔ hgap hT hre
  have hst := stability_channels hs ω V (K := K_disc) (K' := K_lor) rfl
    (integrable_lorentzianChannelKernel Cl ω V hγ) (hknr.trans hguard) hX
  refine ⟨hst.1, hst.2.1, hst.2.2.trans ?_⟩
  linarith

/-- **Theorem 8 (Multi-channel continuous Lorentzian bath stability on the Keldysh contour):**
    For an `m`-orbital impurity (`S₀ : Sys (Kicks.none (keldysh T β ...)) m`, `S₀.Nil`) coupled to
    `r` discrete modes `(ω, V)` with `|ω_p| ≥ Δ_min > 0` and total coupling weight
    `W_V := ∑_p (∑_α ‖V_{α,p}‖)^2 > 0`, setting
    `γ = δ / (32 L_C^2 W_V (T + 1 / Δ_min))` (`L_C = 2T + β`, `0 < δ ≤ 2`)
    guarantees `S₀.Phi K_lor [] ≠ 0` and `‖C_lor[X] - C_disc[X]‖ ≤ δ / 2` (hence `≤ δ`)
    for every admissible insertion `X`. -/
theorem theorem_eight_lorentzian_channels_keldysh {m r : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hpos : 0 < 2 * T + β) {S₀ : Sys (Kicks.none (keldysh T β hT hβ hpos)) m} (hs : S₀.Nil)
    (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) {Δ_min δ : ℝ}
    (hΔ : 0 < Δ_min) (hgap : ∀ p, Δ_min ≤ |ω p|)
    (hW : 0 < ∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) {X : List (Ins S₀.N)} (hX : Adx S₀ X) :
    let Cl := keldysh T β hT hβ hpos
    let L_C := 2 * T + β
    let W_V := ∑ p : Fin r, (∑ α : Fin m, ‖V α p‖) ^ 2
    let γ := δ / (32 * L_C ^ 2 * W_V * (T + 1 / Δ_min))
    let K_disc := discreteChannelKernel Cl ω V
    let K_lor := lorentzianChannelKernel Cl ω V γ
    0 < γ ∧
      knr (nu2 Cl m) (K_lor - K_disc) ≤ δ / 8 ∧
      S₀.Phi K_lor [] ≠ 0 ∧
      ‖S₀.Phi K_lor X / S₀.Phi K_lor [] - S₀.Phi K_disc X / S₀.Phi K_disc []‖ ≤ δ / 2 := by
  intro Cl L_C W_V γ K_disc K_lor
  have hγ : 0 < γ := by positivity
  have hguard_eq : 4 * arcLen Cl ^ 2 * W_V * γ * (T + 1 / Δ_min) = δ / 8 := by
    rw [arcLen_keldysh]
    simp only [γ, L_C]
    have hLC_ne : 2 * T + β ≠ 0 := hpos.ne'
    have hWV_ne : W_V ≠ 0 := hW.ne'
    have hTD_ne : T + 1 / Δ_min ≠ 0 := (by positivity : 0 < T + 1 / Δ_min).ne'
    field_simp [hLC_ne, hWV_ne, hTD_ne]
    ring
  have hknr := (lorentzian_channel_kernel_knr_le Cl ω V hγ hΔ hgap hT
    (fun s₁ s₂ => keldysh_re_sub_le hT s₁.1 s₂.1)).trans_eq hguard_eq
  have hst := lorentzian_channels_stability hs ω V hγ hΔ hgap hT
    (fun s₁ s₂ => keldysh_re_sub_le hT s₁.1 s₂.1)
    (hguard_eq.trans_le (by linarith)) hX
  refine ⟨hγ, hknr, hst.1, ?_⟩
  have h16 : 16 * arcLen Cl ^ 2 * W_V * γ * (T + 1 / Δ_min) = δ / 2 := by linarith
  exact hst.2.2.trans_eq h16

end MultiChannelLorentzian

/-! ### 7. Nontrivial witness instance -/

section Witness

open Hyb

/-- Concrete single-orbital fermionic impurity on `Fin 2`:
    `H_imp = diag(0, 1)`, `d = !![0, 1; 0, 0]`, `P = diag(1, -1)`. -/
def witnessImpurityData : ImpurityData (Fin 2) where
  Himp := Matrix.diagonal ![0, (1 : ℂ)]
  d := Hyb.low
  P := Matrix.diagonal ![(1 : ℂ), -1]
  hHimp := by
    rw [Matrix.IsHermitian]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  hd_norm := Hyb.norm_low
  hd_sq := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Hyb.low, Matrix.mul_apply, Fin.sum_univ_two]
  hd_car := by
    rw [Hyb.low_mul_lowH, Hyb.lowH_mul_low]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  hP_herm := by
    rw [Matrix.IsHermitian]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  hP_sq := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  hP_Himp := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  hP_d := by
    ext i j
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Hyb.low, Matrix.diagonal]

/-- **Nontrivial witness instance:**
    On the Keldysh contour `keldysh 1 1` (`T = 1, β = 1, L_C = 3`), for the 2-mode bath
    `ε = ![1, -2]` (`Δ_min = 1`), `w = ![1/2, 1/2]` (`V = 1`), target accuracy `δ = 1/10`,
    and the real-time greater Green's function insertion `greenIns d 1 0` at `t = 1`,
    the strictly positive continuous Lorentzian spectral density at `γ = 1 / 11520`
    satisfies `Z_lor ≠ 0`, `‖Δ_lor - Δ_disc‖₁ ≤ 1 / 80`, and `‖G_lor(1) - G_disc(1)‖ ≤ 1 / 20`. -/
theorem lorentzian_stability_witness :
    let Cl := keldysh 1 1 (by norm_num) (by norm_num) (by norm_num)
    let I := witnessImpurityData
    let ε : Fin 2 → ℝ := ![1, -2]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let γ : ℝ := (1 / 10 : ℝ) / (32 * (2 * 1 + 1) ^ 2 * (2 : ℝ) * 1 ^ 2 * (1 + 1 / 1))
    let q₁ : CT Cl := ⟨1, by norm_num [Cl, keldysh], by norm_num [Cl, keldysh]⟩
    let q₂ : CT Cl := ⟨0, by norm_num [Cl, keldysh], by norm_num [Cl, keldysh]⟩
    let X := greenIns I.d q₁.1 q₂.1
    (∀ ω : ℝ, 0 < lorentzianSpectralDensity ε w γ ω) ∧
      ‖specL1 Cl (lorentzianMeasure ε w γ) - specL1 Cl (discreteMeasure ε w)‖ ≤ 1 / 80 ∧
      hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl (specL1 Cl (lorentzianMeasure ε w γ))) [] ≠ 0 ∧
      ‖hyb Cl.toContour (cm Cl) I.Himp I.d
            (ker Cl (specL1 Cl (lorentzianMeasure ε w γ))) X /
          hyb Cl.toContour (cm Cl) I.Himp I.d
            (ker Cl (specL1 Cl (lorentzianMeasure ε w γ))) [] -
        hyb Cl.toContour (cm Cl) I.Himp I.d
            (ker Cl (specL1 Cl (discreteMeasure ε w))) X /
          hyb Cl.toContour (cm Cl) I.Himp I.d
            (ker Cl (specL1 Cl (discreteMeasure ε w))) []‖ ≤ 1 / 20 := by
  intro Cl I ε w γ q₁ q₂ X
  have hw : ∀ p : Fin 2, 0 ≤ w p := fun p => by fin_cases p <;> norm_num [w]
  have hwV : ∀ p : Fin 2, w p ≤ (1 : ℝ) ^ 2 := fun p => by fin_cases p <;> norm_num [w]
  have hgap : ∀ p : Fin 2, (1 : ℝ) ≤ |ε p| := fun p => by fin_cases p <;> norm_num [ε]
  have hγ : 0 < γ := by norm_num [γ]
  have hpos : ∀ ω : ℝ, 0 < lorentzianSpectralDensity ε w γ ω := fun ω =>
    lorentzianSpectralDensity_pos hw ⟨0, by norm_num [w]⟩ hγ ω
  have hst := theorem_eight_lorentzian_bath_stability_keldysh I (T := 1) (β := 1)
    (by norm_num) (by norm_num) (by norm_num) (L := 2) (by norm_num)
    (ε := ε) (w := w) (Δ_min := 1) (V := 1) (δ := 1 / 10)
    hw hwV (by norm_num) hgap (by norm_num) (by norm_num) (by norm_num)
    (adm_green I (q₁, q₂))
  refine ⟨hpos, ?_, hst.2.2.1, ?_⟩
  · have h1 := hst.2.1
    norm_num at h1 ⊢
    exact h1
  · have h2 := hst.2.2.2
    norm_num at h2 ⊢
    exact h2

end Witness

end

end ImpurityComplexity
