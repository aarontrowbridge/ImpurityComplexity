import ImpurityComplexity.ThermalCorrelator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Unconditional Gibbs-state Lipschitz bound (Lemma 14)

For any finite-dimensional Hermitian matrices `H₀, W : Matrix n n ℂ` and `β ≥ 0`, let
`gibbs H β = (Tr e^{-β H})⁻¹ • e^{-β H}`. We prove the unconditional trace-norm Lipschitz bound
(stated in dual form over all contractions `X`, `‖X‖ ≤ 1`):

  `‖((gibbs (H₀ + W) β - gibbs H₀ β) * X).trace‖ ≤ 2 * β * ‖W‖`.

The proof combines:
1. Duhamel's formula for `s ↦ exp (-β (H₀ + s W))`, proved directly via the Fundamental Theorem
   of Calculus on `u ↦ exp (-u H₁) * exp (-(β - u) H₂)`;
2. The Schatten–Hölder bound `thermal_correlator_le` from `ThermalCorrelator.lean`;
3. The mean value theorem on `s ∈ [0, 1]`.
-/

namespace ImpurityComplexity

open Matrix NormedSpace Complex MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator

section GibbsLipschitz

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Partition function `Z(H, β) = Tr(e^{-β H})`. -/
noncomputable def partitionFn (H : Matrix n n ℂ) (β : ℝ) : ℂ :=
  (heat H (β : ℂ)).trace

/-- Gibbs density matrix `ρ_β(H) = Z(H, β)⁻¹ e^{-β H}`. -/
noncomputable def gibbs (H : Matrix n n ℂ) (β : ℝ) : Matrix n n ℂ :=
  (partitionFn H β)⁻¹ • heat H (β : ℂ)

lemma heat_isHermitian (H : Matrix n n ℂ) (hH : H.IsHermitian) (r : ℝ) :
    (heat H (r : ℂ))ᴴ = heat H (r : ℂ) := by
  rw [heat, ← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_neg, hH.eq]
  simp

lemma heat_mul_self_half (H : Matrix n n ℂ) (r : ℝ) :
    heat H (r : ℂ) = heat H ((r / 2 : ℝ) : ℂ) * heat H ((r / 2 : ℝ) : ℂ) := by
  rw [← heat_add]; congr 1; push_cast; ring

lemma re_star_mul_self_nonneg (z : ℂ) : 0 ≤ (star z * z).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma re_star_mul_self_pos {z : ℂ} (hz : z ≠ 0) : 0 < (star z * z).re := by
  have hsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  simp only [Complex.normSq_apply] at hsq
  linarith

lemma partitionFn_re_pos [Nonempty n] (H : Matrix n n ℂ) (hH : H.IsHermitian) (β : ℝ) :
    0 < (partitionFn H β).re := by
  set S := heat H ((β / 2 : ℝ) : ℂ) with hS
  have hSS : heat H (β : ℂ) = S * S := heat_mul_self_half H β
  have hSh : Sᴴ = S := heat_isHermitian H hH (β / 2)
  have hSij : ∀ i j, S i j = star (S j i) := fun i j => by
    conv_lhs => rw [← hSh]
    rw [Matrix.conjTranspose_apply]
  have hSinv : S * heat H ((-(β / 2) : ℝ) : ℂ) = 1 := by
    rw [hS, ← heat_add]; norm_cast; simp [heat_zero]
  have hdiag_nonneg : ∀ i, 0 ≤ ((S * S) i i).re := fun i => by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [hSij i j]
    exact re_star_mul_self_nonneg (S j i)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hdiag_pos : 0 < ((S * S) i₀ i₀).re := by
    have h1 : (S * heat H ((-(β / 2) : ℝ) : ℂ)) i₀ i₀ = 1 := by rw [hSinv]; simp
    have hrow_ne : ∃ j, S j i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hcol : ∀ j, S i₀ j = 0 := fun j => by
        rw [hSij i₀ j, hall j, star_zero]
      rw [Matrix.mul_apply] at h1
      have : ∑ j, S i₀ j * heat H ((-(β / 2) : ℝ) : ℂ) j i₀ = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hcol j, zero_mul]
      rw [this] at h1
      exact zero_ne_one h1
    obtain ⟨j₀, hj₀⟩ := hrow_ne
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_pos' (fun j _ => by rw [hSij i₀ j]; exact re_star_mul_self_nonneg (S j i₀))
      ⟨j₀, Finset.mem_univ _, by rw [hSij i₀ j₀]; exact re_star_mul_self_pos hj₀⟩
  rw [partitionFn, hSS, Matrix.trace, Complex.re_sum]
  exact Finset.sum_pos' (fun i _ => hdiag_nonneg i) ⟨i₀, Finset.mem_univ _, hdiag_pos⟩

lemma partitionFn_im_zero (H : Matrix n n ℂ) (hH : H.IsHermitian) (β : ℝ) :
    (partitionFn H β).im = 0 := by
  have h := heat_isHermitian H hH β
  rw [partitionFn, Matrix.trace, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : heat H (β : ℂ) i i = star (heat H (β : ℂ) i i) := by
    conv_lhs => rw [← h]
    rw [Matrix.conjTranspose_apply]
  have him := congrArg Complex.im hi
  simp only [Complex.star_def, Complex.conj_im] at him
  change (heat H (β : ℂ) i i).im = 0
  linarith

lemma partitionFn_eq_re (H : Matrix n n ℂ) (hH : H.IsHermitian) (β : ℝ) :
    partitionFn H β = ((partitionFn H β).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [partitionFn_im_zero H hH β]

lemma norm_partitionFn [Nonempty n] (H : Matrix n n ℂ) (hH : H.IsHermitian) (β : ℝ) :
    ‖partitionFn H β‖ = (partitionFn H β).re := by
  conv_lhs => rw [partitionFn_eq_re H hH β]
  rw [Complex.norm_real, Real.norm_of_nonneg (partitionFn_re_pos H hH β).le]

/-- Real derivative of `u ↦ e^{-u H}` is `e^{-u H} * (-H)`. -/
lemma hasDerivAt_heat_real (H : Matrix n n ℂ) (u : ℝ) :
    HasDerivAt (fun r : ℝ => heat H (r : ℂ)) (heat H (u : ℂ) * (-H)) u := by
  have h1 : HasDerivAt (fun z : ℂ => heat H z) (heat H (u : ℂ) * (-H)) (u : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) (-H) (u : ℂ)
  have h2 := h1.hasFDerivAt.restrictScalars ℝ
  have h3 := h2.comp_hasDerivAt u Complex.ofRealCLM.hasDerivAt
  exact h3.congr_deriv (by simp)

/-- Finite-difference Duhamel identity:
    `e^{-β H₁} - e^{-β H₂} = ∫ u in 0..β, e^{-u H₁} (H₂ - H₁) e^{-(β - u) H₂}`. -/
lemma duhamel_sub (H₁ H₂ : Matrix n n ℂ) (β : ℝ) :
    heat H₁ (β : ℂ) - heat H₂ (β : ℂ) =
      ∫ u in (0 : ℝ)..β, heat H₁ (u : ℂ) * (H₂ - H₁) * heat H₂ ((β - u : ℝ) : ℂ) := by
  let g : ℝ → Matrix n n ℂ := fun u => heat H₁ (u : ℂ) * heat H₂ ((β - u : ℝ) : ℂ)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) β,
      HasDerivAt g (heat H₁ (u : ℂ) * (H₂ - H₁) * heat H₂ ((β - u : ℝ) : ℂ)) u := by
    intro u _
    have h1 : HasDerivAt (fun r : ℝ => heat H₁ (r : ℂ)) (heat H₁ (u : ℂ) * (-H₁)) u :=
      hasDerivAt_heat_real H₁ u
    have hsub : HasDerivAt (fun r : ℝ => β - r) (-1 : ℝ) u := by
      exact (hasDerivAt_id u).const_sub β
    have h2 : HasDerivAt (fun r : ℝ => heat H₂ ((β - r : ℝ) : ℂ))
        ((-1 : ℝ) • (heat H₂ ((β - u : ℝ) : ℂ) * (-H₂))) u :=
      (hasDerivAt_heat_real H₂ (β - u)).hasFDerivAt.comp_hasDerivAt u hsub
    have h2' : HasDerivAt (fun r : ℝ => heat H₂ ((β - r : ℝ) : ℂ))
        (H₂ * heat H₂ ((β - u : ℝ) : ℂ)) u := by
      convert h2 using 1
      have hcomm : Commute H₂ (heat H₂ ((β - u : ℝ) : ℂ)) := by
        rw [heat]
        exact Commute.exp_right ((Commute.refl H₂).neg_right.smul_right _)
      rw [hcomm.eq]
      simp [mul_neg]
    have hprod := h1.mul h2'
    convert hprod using 1
    noncomm_ring
  have hcont : Continuous (fun u : ℝ => heat H₁ (u : ℂ) * (H₂ - H₁) * heat H₂ ((β - u : ℝ) : ℂ)) := by
    have hc1 : Continuous (fun u : ℝ => heat H₁ (u : ℂ)) :=
      (differentiable_heat H₁).continuous.comp Complex.continuous_ofReal
    have hc2 : Continuous (fun u : ℝ => heat H₂ ((β - u : ℝ) : ℂ)) :=
      (differentiable_heat H₂).continuous.comp
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))
    exact (hc1.mul continuous_const).mul hc2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 β)
  simpa [g, heat_zero] using hint.symm

/-- Duhamel's derivative formula along `H_s = H₀ + s W`. -/
lemma hasDerivAt_heat_linear (H₀ W : Matrix n n ℂ) (β s : ℝ) :
    HasDerivAt (fun r : ℝ => heat (H₀ + (r : ℂ) • W) (β : ℂ))
      (- ∫ u in (0 : ℝ)..β,
        heat (H₀ + (s : ℂ) • W) (u : ℂ) * W * heat (H₀ + (s : ℂ) • W) ((β - u : ℝ) : ℂ)) s := by
  set Hs := H₀ + (s : ℂ) • W with hHs
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : ∀ r : ℝ, r ≠ s →
      slope (fun r : ℝ => heat (H₀ + (r : ℂ) • W) (β : ℂ)) s r =
        - ∫ u in (0 : ℝ)..β,
          heat (H₀ + (r : ℂ) • W) (u : ℂ) * W * heat Hs ((β - u : ℝ) : ℂ) := by
    intro r hr
    rw [slope_def_module]
    have hdiff : Hs - (H₀ + (r : ℂ) • W) = (-((r - s : ℝ) : ℂ)) • W := by
      rw [hHs]; ext i j; simp; ring
    rw [duhamel_sub (H₀ + (r : ℂ) • W) Hs β, hdiff]
    have hpull :
        (∫ u in (0 : ℝ)..β, heat (H₀ + (r : ℂ) • W) (u : ℂ) * ((-((r - s : ℝ) : ℂ)) • W) *
          heat Hs ((β - u : ℝ) : ℂ)) =
        (-(r - s) : ℝ) • (∫ u in (0 : ℝ)..β,
          heat (H₀ + (r : ℂ) • W) (u : ℂ) * W * heat Hs ((β - u : ℝ) : ℂ)) := by
      have hfun : (fun u : ℝ => heat (H₀ + (r : ℂ) • W) (u : ℂ) * ((-((r - s : ℝ) : ℂ)) • W) *
            heat Hs ((β - u : ℝ) : ℂ)) =
          (fun u : ℝ => (-(r - s) : ℝ) • (heat (H₀ + (r : ℂ) • W) (u : ℂ) * W *
            heat Hs ((β - u : ℝ) : ℂ))) := by
        funext u
        simp only [Matrix.mul_smul, Matrix.smul_mul]
        ext i j; simp [Complex.real_smul]
      rw [hfun, intervalIntegral.integral_smul]
    rw [hpull, smul_smul]
    have hne : r - s ≠ 0 := sub_ne_zero.mpr hr
    have hscalar : (r - s)⁻¹ * -(r - s) = -1 := by field_simp
    rw [hscalar, neg_one_smul]
  let F : ℝ → ℝ → Matrix n n ℂ := fun r u =>
    heat (H₀ + (r : ℂ) • W) (u : ℂ) * W * heat Hs ((β - u : ℝ) : ℂ)
  have hcont_joint : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun p : ℝ × ℝ => heat (H₀ + (p.1 : ℂ) • W) (p.2 : ℂ)) := by
      unfold heat
      let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
      exact NormedSpace.exp_continuous.comp
        ((Complex.continuous_ofReal.comp continuous_snd).smul
          (continuous_const.add
            ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const)).neg)
    have h2 : Continuous (fun p : ℝ × ℝ => heat Hs ((β - p.2 : ℝ) : ℂ)) :=
      (differentiable_heat Hs).continuous.comp
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd))
    exact (h1.mul continuous_const).mul h2
  have hcont_int : Continuous (fun r : ℝ => - ∫ u in (0 : ℝ)..β, F r u) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_joint 0 β).neg
  have htend := (hcont_int.continuousAt (x := s)).tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hslope r (Set.mem_compl_singleton_iff.mp hr)).symm

/-- Schatten–Hölder bound for the two-factor thermal integrand:
    `‖Tr(e^{-u H} W e^{-(β-u) H} X)‖ ≤ ‖W‖ * ‖X‖ * Z(H, β)`. -/
lemma norm_trace_duhamel_integrand (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (W X : Matrix n n ℂ) {β u : ℝ} (hu0 : 0 ≤ u) (huβ : u ≤ β) :
    ‖(heat H (u : ℂ) * W * heat H ((β - u : ℝ) : ℂ) * X).trace‖ ≤
      ‖W‖ * ‖X‖ * (partitionFn H β).re := by
  by_cases hW : ‖W‖ = 0
  · rw [norm_eq_zero.mp hW]; simp
  by_cases hX : ‖X‖ = 0
  · rw [norm_eq_zero.mp hX]; simp
  have hWpos : 0 < ‖W‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hW)
  have hXpos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hX)
  let W' : Matrix n n ℂ := ((‖W‖ : ℂ)⁻¹) • W
  let X' : Matrix n n ℂ := ((‖X‖ : ℂ)⁻¹) • X
  have hW' : ‖W'‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hWpos.le,
        inv_mul_cancel₀ hW]
  have hX' : ‖X'‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hXpos.le,
        inv_mul_cancel₀ hX]
  have htc := thermal_correlator_le H hH [(u, W'), (β - u, X')] (by simp)
    (by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hu0, hW'⟩
      · rcases List.mem_singleton.mp hp' with rfl
        exact ⟨sub_nonneg.mpr huβ, hX'⟩)
    (1 : Matrix n n ℂ) (by
      have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
      simp only [conjTranspose_one, mul_one] at h
      nlinarith [norm_nonneg (1 : Matrix n n ℂ)])
  have hsum : ([(u, W'), (β - u, X')].map Prod.fst).sum = β := by simp
  rw [hsum] at htc
  have hword : word H [(u, W'), (β - u, X')] * 1 =
      ((‖W‖ : ℂ)⁻¹ * (‖X‖ : ℂ)⁻¹) • (heat H (u : ℂ) * W * heat H ((β - u : ℝ) : ℂ) * X) := by
    simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, W', X',
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [mul_comm ((‖X‖ : ℂ)⁻¹)]
  rw [hword, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_mul, norm_inv, norm_inv,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hWpos.le,
      Real.norm_of_nonneg hXpos.le] at htc
  have hmul := mul_le_mul_of_nonneg_left htc (mul_nonneg hWpos.le hXpos.le)
  have hcancel : ‖W‖ * ‖X‖ * (‖W‖⁻¹ * ‖X‖⁻¹ *
      ‖(heat H (u : ℂ) * W * heat H ((β - u : ℝ) : ℂ) * X).trace‖) =
      ‖(heat H (u : ℂ) * W * heat H ((β - u : ℝ) : ℂ) * X).trace‖ := by
    field_simp
  show ‖(heat H (u : ℂ) * W * heat H ((β - u : ℝ) : ℂ) * X).trace‖ ≤ ‖W‖ * ‖X‖ * (heat H (β : ℂ)).trace.re
  linarith

set_option maxHeartbeats 400000 in
/-- **Lemma 14 (Unconditional Gibbs-state Lipschitz bound).**
    For any finite-dimensional Hermitian matrices `H₀, W : Matrix n n ℂ`, `β ≥ 0`, and any
    contraction `X` (`‖X‖ ≤ 1`),
    `‖((gibbs (H₀ + W) β - gibbs H₀ β) * X).trace‖ ≤ 2 * β * ‖W‖`. -/
theorem gibbs_lipschitz [Nonempty n] (H₀ W : Matrix n n ℂ)
    (hH₀ : H₀.IsHermitian) (hW : W.IsHermitian) {β : ℝ} (hβ : 0 ≤ β)
    (X : Matrix n n ℂ) (hX : ‖X‖ ≤ 1) :
    ‖((gibbs (H₀ + W) β - gibbs H₀ β) * X).trace‖ ≤ 2 * β * ‖W‖ := by
  let H : ℝ → Matrix n n ℂ := fun s => H₀ + (s : ℂ) • W
  have hH_herm : ∀ s : ℝ, (H s).IsHermitian := fun s => by
    show (H₀ + (s : ℂ) • W)ᴴ = H₀ + (s : ℂ) • W
    rw [conjTranspose_add, conjTranspose_smul, hH₀.eq, hW.eq, Complex.star_def, Complex.conj_ofReal]
  let f : ℝ → ℂ := fun s => (gibbs (H s) β * X).trace
  have hf_eq : f 1 - f 0 = ((gibbs (H₀ + W) β - gibbs H₀ β) * X).trace := by
    simp only [f, H, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero,
      sub_mul, Matrix.trace_sub]
  rw [← hf_eq]
  let τ : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)
  let τX : Matrix n n ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => (M * X).trace
        map_add' := fun A B => by rw [add_mul, Matrix.trace_add]
        map_smul' := fun c A => by simp [Matrix.trace_smul] }
  have hderiv_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ f' : ℂ, HasDerivAt f f' s ∧ ‖f'‖ ≤ 2 * β * ‖W‖ := by
    intro s _
    set Hs := H s with hHs
    have hHs_herm : Hs.IsHermitian := hH_herm s
    set D : Matrix n n ℂ :=
      - ∫ u in (0 : ℝ)..β, heat Hs (u : ℂ) * W * heat Hs ((β - u : ℝ) : ℂ) with hD
    have hD_deriv : HasDerivAt (fun r : ℝ => heat (H r) (β : ℂ)) D s :=
      hasDerivAt_heat_linear H₀ W β s
    have hnum_deriv : HasDerivAt (fun r : ℝ => (heat (H r) (β : ℂ) * X).trace) (D * X).trace s :=
      (τX.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hD_deriv
    have hZ_deriv : HasDerivAt (fun r : ℝ => partitionFn (H r) β) D.trace s :=
      (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hD_deriv
    have hZ_pos : 0 < (partitionFn Hs β).re := partitionFn_re_pos Hs hHs_herm β
    have hZ_ne : partitionFn Hs β ≠ 0 := by
      intro h0; rw [h0] at hZ_pos; simp at hZ_pos
    have hf_fun : f = fun r => (heat (H r) (β : ℂ) * X).trace / partitionFn (H r) β := by
      funext r; simp only [f, gibbs, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
    have hq_deriv := hnum_deriv.div hZ_deriv hZ_ne
    change HasDerivAt (fun r => (heat (H r) (β : ℂ) * X).trace / partitionFn (H r) β) _ s at hq_deriv
    rw [← hf_fun] at hq_deriv
    refine ⟨_, hq_deriv, ?_⟩
    have hcont_int : Continuous (fun u : ℝ => heat Hs (u : ℂ) * W * heat Hs ((β - u : ℝ) : ℂ)) := by
      have hc1 : Continuous (fun u : ℝ => heat Hs (u : ℂ)) :=
        (differentiable_heat Hs).continuous.comp Complex.continuous_ofReal
      have hc2 : Continuous (fun u : ℝ => heat Hs ((β - u : ℝ) : ℂ)) :=
        (differentiable_heat Hs).continuous.comp
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))
      exact (hc1.mul continuous_const).mul hc2
    have hDX : ‖(D * X).trace‖ ≤ β * ‖W‖ * (partitionFn Hs β).re := by
      have hcomm : (D * X).trace =
          - ∫ u in (0 : ℝ)..β, (heat Hs (u : ℂ) * W * heat Hs ((β - u : ℝ) : ℂ) * X).trace := by
        rw [hD, neg_mul, Matrix.trace_neg]
        congr 1
        exact ((τX.restrictScalars ℝ).intervalIntegral_comp_comm
          (hcont_int.intervalIntegrable 0 β)).symm
      rw [hcomm, norm_neg]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := β)
        (C := ‖W‖ * (partitionFn Hs β).re) (fun u hu => by
          rw [Set.uIoc_of_le hβ] at hu
          calc ‖(heat Hs (u : ℂ) * W * heat Hs ((β - u : ℝ) : ℂ) * X).trace‖
              ≤ ‖W‖ * ‖X‖ * (partitionFn Hs β).re :=
                norm_trace_duhamel_integrand Hs hHs_herm W X hu.1.le hu.2
            _ ≤ ‖W‖ * 1 * (partitionFn Hs β).re := by
                gcongr
            _ = ‖W‖ * (partitionFn Hs β).re := by ring)
      calc ‖∫ u in (0 : ℝ)..β, (heat Hs (u : ℂ) * W * heat Hs ((β - u : ℝ) : ℂ) * X).trace‖
          ≤ ‖W‖ * (partitionFn Hs β).re * |β - 0| := hle
        _ = β * ‖W‖ * (partitionFn Hs β).re := by rw [sub_zero, _root_.abs_of_nonneg hβ]; ring
    have hDtr : ‖D.trace‖ ≤ β * ‖W‖ * (partitionFn Hs β).re := by
      have h1_norm : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
        have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
        simp only [conjTranspose_one, mul_one] at h
        nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
      have hcomm : D.trace =
          - ∫ u in (0 : ℝ)..β, (heat Hs (u : ℂ) * W * heat Hs ((β - u : ℝ) : ℂ) * 1).trace := by
        rw [hD, Matrix.trace_neg]
        congr 1
        simp only [mul_one]
        exact ((τ.restrictScalars ℝ).intervalIntegral_comp_comm
          (hcont_int.intervalIntegrable 0 β)).symm
      rw [hcomm, norm_neg]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := β)
        (C := ‖W‖ * (partitionFn Hs β).re) (fun u hu => by
          rw [Set.uIoc_of_le hβ] at hu
          calc ‖(heat Hs (u : ℂ) * W * heat Hs ((β - u : ℝ) : ℂ) * 1).trace‖
              ≤ ‖W‖ * ‖(1 : Matrix n n ℂ)‖ * (partitionFn Hs β).re :=
                norm_trace_duhamel_integrand Hs hHs_herm W 1 hu.1.le hu.2
            _ ≤ ‖W‖ * 1 * (partitionFn Hs β).re := by gcongr
            _ = ‖W‖ * (partitionFn Hs β).re := by ring)
      calc ‖∫ u in (0 : ℝ)..β, (heat Hs (u : ℂ) * W * heat Hs ((β - u : ℝ) : ℂ) * 1).trace‖
          ≤ ‖W‖ * (partitionFn Hs β).re * |β - 0| := hle
        _ = β * ‖W‖ * (partitionFn Hs β).re := by rw [sub_zero, _root_.abs_of_nonneg hβ]; ring
    have hHX : ‖(heat Hs (β : ℂ) * X).trace‖ ≤ (partitionFn Hs β).re := by
      have htc := thermal_correlator_le Hs hHs_herm [(β, X)] (by simp)
        (by intro p hp; rcases List.mem_singleton.mp hp with rfl; exact ⟨hβ, hX⟩)
        (1 : Matrix n n ℂ) (by
          have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
          simp only [conjTranspose_one, mul_one] at h
          nlinarith [norm_nonneg (1 : Matrix n n ℂ)])
      simpa [word, partitionFn] using htc
    have hZ_norm : ‖partitionFn Hs β‖ = (partitionFn Hs β).re := norm_partitionFn Hs hHs_herm β
    set Z := (partitionFn Hs β).re with hZdef
    calc ‖((D * X).trace * partitionFn Hs β - (heat Hs (β : ℂ) * X).trace * D.trace) /
            partitionFn Hs β ^ 2‖
        = ‖(D * X).trace * partitionFn Hs β - (heat Hs (β : ℂ) * X).trace * D.trace‖ / Z ^ 2 := by
          rw [norm_div, norm_pow, hZ_norm]
      _ ≤ (‖(D * X).trace * partitionFn Hs β‖ + ‖(heat Hs (β : ℂ) * X).trace * D.trace‖) / Z ^ 2 := by
          gcongr; exact norm_sub_le _ _
      _ = (‖(D * X).trace‖ * Z + ‖(heat Hs (β : ℂ) * X).trace‖ * ‖D.trace‖) / Z ^ 2 := by
          rw [norm_mul, norm_mul, hZ_norm]
      _ ≤ ((β * ‖W‖ * Z) * Z + Z * (β * ‖W‖ * Z)) / Z ^ 2 := by
          gcongr
      _ = 2 * β * ‖W‖ := by
          have hZne : Z ≠ 0 := hZ_pos.ne'
          field_simp
          ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (s := Set.Icc (0 : ℝ) 1) (C := 2 * β * ‖W‖)
    (f' := fun s => if hs : s ∈ Set.Icc (0 : ℝ) 1 then (hderiv_bound s hs).choose else 0)
    (fun s hs => by simp only [dite_eq_left hs]; exact (hderiv_bound s hs).choose_spec.1.hasDerivWithinAt)
    (fun s hs => by simp only [dite_eq_left hs]; exact (hderiv_bound s hs).choose_spec.2)
    (convex_Icc 0 1) (x := (0 : ℝ)) (y := (1 : ℝ)) (by norm_num) (by norm_num)
  have h10 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
  rw [h10, mul_one] at hmvt
  exact hmvt

end GibbsLipschitz

end ImpurityComplexity
