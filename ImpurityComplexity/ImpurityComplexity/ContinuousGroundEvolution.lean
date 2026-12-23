import ImpurityComplexity.ContinuousGapSpec
import ImpurityComplexity.GappedDiscrete
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The propagator of a semibounded operator

`IsPropagator H U`: `U t` is the evolution `e^{-iHt}`, the isometries that map the domain of `H`
into itself and solve `i ∂ₜ (U t ψ) = H (U t ψ)` there. `SemiBdd.exists_propagator` and
`IsPropagator.unique`: a self-adjoint operator that is bounded below has exactly one, `evolution H`.
`IsPropagator.model_close`: finite models of `H` with precision `κ` evolve in the same way up to
`κ |t| (‖A φ‖ + ‖φ‖)`.
-/

namespace ImpurityComplexity.ContGap

set_option linter.unusedSectionVars false

open ContinuousLinearMap GappedHam Filter Topology
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {H : F →ₗ.[ℂ] F} {b : ℝ}

/-- **The evolution `e^{-iHt}`** of an operator with a domain: isometries `U t` with `U 0 = 1` that
    preserve the domain and solve the Schrödinger equation on it. -/
structure IsPropagator (H : F →ₗ.[ℂ] F) (U : ℝ → F →L[ℂ] F) : Prop where
  zero : U 0 = 1
  norm : ∀ t ψ, ‖U t ψ‖ = ‖ψ‖
  mem : ∀ t, ∀ ψ ∈ H.domain, U t ψ ∈ H.domain
  deriv : ∀ (ψ : H.domain) (t : ℝ),
    HasDerivAt (fun s => U s ψ) (-Complex.I • H ⟨U t ψ, mem t ψ ψ.2⟩) t

/-! ## An energy estimate -/

lemma re_neg_I_smul (x y : F) : (⟪x, -Complex.I • y⟫_ℂ).re = (⟪x, y⟫_ℂ).im := by
  rw [inner_smul_right]; simp

lemma abs_re_neg_I_smul_le (x y : F) : |(⟪x, -Complex.I • y⟫_ℂ).re| ≤ ‖y‖ * ‖x‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (le_of_eq ?_))
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul, mul_comm]

/-- A symmetric operator does not change norms to first order. -/
lemma SemiBdd.im_zero (h : SemiBdd H b) (x : H.domain) : (⟪(x : F), H x⟫_ℂ).im = 0 := by
  have h1 := h.symm x x
  rw [← inner_conj_symm] at h1
  have h2 := congrArg Complex.im h1
  rw [Complex.conj_im] at h2
  linarith

/-- If `|re ⟨z, z'⟩| ≤ ρ ‖z‖`, the norm of `z` changes at most at the rate `ρ`. -/
lemma norm_le_of_deriv {z z' : ℝ → F} {ρ : ℝ} (hρ : 0 ≤ ρ) (hz : ∀ s, HasDerivAt z (z' s) s)
    (h : ∀ s, |(⟪z s, z' s⟫_ℂ).re| ≤ ρ * ‖z s‖) (t : ℝ) : ‖z t‖ ≤ ‖z 0‖ + ρ * |t| := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : ∀ s, 0 < ‖z s‖ ^ 2 + ε ^ 2 := fun s => by positivity
  have h1 : ∀ s, HasDerivAt (fun s => ‖z s‖ ^ 2) (2 * (⟪z s, z' s⟫_ℂ).re) s := fun s => by
    have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hz s).inner ℂ (hz s)))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · show (⟪z s, z' s⟫_ℂ + ⟪z' s, z s⟫_ℂ).re = _
      rw [Complex.add_re, ← inner_conj_symm (z' s), Complex.conj_re]; ring
    · show ‖z s‖ ^ 2 = (⟪z s, z s⟫_ℂ).re
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ∀ s, HasDerivAt (fun s => √(‖z s‖ ^ 2 + ε ^ 2))
      (2 * (⟪z s, z' s⟫_ℂ).re / (2 * √(‖z s‖ ^ 2 + ε ^ 2))) s := fun s =>
    ((h1 s).add_const (ε ^ 2)).sqrt (hpos s).ne'
  have h3 : ∀ s, ‖2 * (⟪z s, z' s⟫_ℂ).re / (2 * √(‖z s‖ ^ 2 + ε ^ 2))‖ ≤ ρ := fun s => by
    have h4 : 0 < √(‖z s‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (hpos s)
    have h5 : ‖z s‖ ≤ √(‖z s‖ ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [mul_div_mul_left _ _ two_ne_zero, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg h4.le,
      div_le_iff₀ h4]
    exact (h s).trans (mul_le_mul_of_nonneg_left h5 hρ)
  have h4 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (fun s _ => (h2 s).hasDerivWithinAt) (fun s _ => h3 s) (Set.mem_univ 0) (Set.mem_univ t)
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h4
  have h5 := (abs_le.mp h4).2
  have h6 : ‖z t‖ ≤ √(‖z t‖ ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h7 : √(‖z 0‖ ^ 2 + ε ^ 2) ≤ ‖z 0‖ + ε := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg (z 0)]
  linarith

/-- **The propagator is unique.** -/
theorem IsPropagator.unique (h : SemiBdd H b) {U V : ℝ → F →L[ℂ] F} (hU : IsPropagator H U)
    (hV : IsPropagator H V) : U = V := by
  funext t
  refine ContinuousLinearMap.ext_on (s := (H.domain : Set F))
    (by rw [Submodule.span_eq]; exact h.isSelfAdjoint.dense_domain) fun ψ hψ => ?_
  have h1 := norm_le_of_deriv (ρ := 0) le_rfl
    (fun s => (hU.deriv ⟨ψ, hψ⟩ s).sub (hV.deriv ⟨ψ, hψ⟩ s)) (fun s => by
      rw [← smul_sub, ← LinearPMap.map_sub, re_neg_I_smul]
      refine le_of_eq ?_
      have h2 := h.im_zero (⟨U s ψ, hU.mem s ψ hψ⟩ - ⟨V s ψ, hV.mem s ψ hψ⟩)
      rw [zero_mul]
      exact abs_eq_zero.mpr h2) t
  have h2 : ‖U t ψ - V t ψ‖ ≤ ‖U 0 ψ - V 0 ψ‖ + 0 * |t| := h1
  rw [hU.zero, hV.zero, sub_self, norm_zero, zero_mul, add_zero] at h2
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

/-- **Finite models evolve like `H`.** -/
theorem IsPropagator.model_close (h : SemiBdd H b) {U : ℝ → F →L[ℂ] F} (hU : IsPropagator H U)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] {A : G →L[ℂ] G}
    {J : G →L[ℂ] F} {κ : ℝ} (hκ : 0 ≤ κ) (hM : IsModel H b κ A J) (t : ℝ) (φ : G) :
    ‖U t (J φ) - J (evol A t φ)‖ ≤ κ * (‖A φ‖ + ‖φ‖) * |t| := by
  have h1 : ∀ s, HasDerivAt (fun s => J (evol A s φ)) (-Complex.I • J (A (evol A s φ))) s :=
    fun s => by
      have h2 := ((J.comp (ContinuousLinearMap.apply ℂ G φ)).restrictScalars
        ℝ).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_evol A s)
      refine h2.congr_deriv ?_
      show J (-Complex.I • A (evol A s φ)) = _
      rw [map_smul]
  have h2 := norm_le_of_deriv (ρ := κ * (‖A φ‖ + ‖φ‖)) (by positivity)
    (fun s => (hU.deriv ⟨J φ, hM.mem φ⟩ s).sub (h1 s)) (fun s => ?_) t
  · refine h2.trans (le_of_eq ?_)
    show ‖U 0 (J φ) - J (evol A 0 φ)‖ + _ = _
    rw [hU.zero, evol_zero]
    show ‖J φ - J φ‖ + _ = _
    rw [sub_self, norm_zero, zero_add]
  · set x : H.domain := ⟨U s (J φ), hU.mem s _ (hM.mem φ)⟩
    set y : H.domain := ⟨J (evol A s φ), hM.mem _⟩
    have e : -Complex.I • H x - -Complex.I • J (A (evol A s φ)) =
        -Complex.I • H (x - y) + -Complex.I • (H y - J (A (evol A s φ))) := by
      rw [LinearPMap.map_sub]; module
    show |(⟪((x - y : H.domain) : F), -Complex.I • H x - -Complex.I • J (A (evol A s φ))⟫_ℂ).re| ≤
      _ * ‖((x - y : H.domain) : F)‖
    rw [e, inner_add_right, Complex.add_re, re_neg_I_smul _ (H (x - y)), h.im_zero, zero_add]
    refine (abs_re_neg_I_smul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (hM.close _).trans (le_of_eq ?_)
    have h3 : A (evol A s φ) = evol A s (A φ) :=
      congrArg (fun X : G →L[ℂ] G => X φ) (evol_comm A s)
    rw [h3, norm_evol_apply hM.sa, norm_evol_apply hM.sa]

/-! ## Existence -/

section existence
variable {R : F →L[ℂ] F}

/-- The resolvent with the shift `b + 1` is nonnegative. -/
lemma IsRes.nonneg (h : SemiBdd H b) (hR : IsRes H (b + 1) R) (y : F) :
    0 ≤ (⟪y, R y⟫_ℂ).re := by
  have h1 := h.lower ⟨R y, hR.mem y⟩
  have h2 := hR.right y
  have h3 : (⟪y, R y⟫_ℂ).re = (⟪R y, H ⟨R y, hR.mem y⟩⟫_ℂ).re + (b + 1) * ‖R y‖ ^ 2 := by
    have h4 : (⟪R y, y⟫_ℂ).re = (⟪R y, H ⟨R y, hR.mem y⟩ + ((b + 1 : ℝ) : ℂ) • R y⟫_ℂ).re := by
      rw [h2]
    rw [← inner_conj_symm, Complex.conj_re, h4, inner_add_right, Complex.add_re,
      re_inner_smul_self]
  rw [h3]
  have h4 : -b * ‖R y‖ ^ 2 ≤ (⟪R y, H ⟨R y, hR.mem y⟩⟫_ℂ).re := h1
  nlinarith [sq_nonneg ‖R y‖]

/-- The bounded approximation `T = (R + ε)⁻¹` of `H + b + 1`. -/
lemma exists_yosida (h : SemiBdd H b) (hR : IsRes H (b + 1) R) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : F →L[ℂ] F, star T = T ∧ T * R = 1 - (ε : ℂ) • T ∧ R * T = 1 - (ε : ℂ) • T ∧
      ∀ y, ε * ‖T y‖ ≤ ‖y‖ := by
  have hlow : ∀ y, ε * ‖y‖ ^ 2 ≤ (⟪y, (R + (ε : ℂ) • (1 : F →L[ℂ] F)) y⟫_ℂ).re := fun y => by
    show _ ≤ (⟪y, R y + (ε : ℂ) • y⟫_ℂ).re
    rw [inner_add_right, Complex.add_re, re_inner_smul_self]
    linarith [hR.nonneg h y]
  have hu : IsUnit (R + (ε : ℂ) • (1 : F →L[ℂ] F)) := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨ε, hε.le⟩) hε
      fun x => ?_
    rw [← inner_conj_symm, Complex.norm_conj]
    refine le_trans ?_ (Complex.re_le_norm _)
    show ‖x‖ ^ 2 * ε ≤ _
    linarith [hlow x]
  obtain ⟨u, hu⟩ := hu
  set T : F →L[ℂ] F := ((u⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F) with hT
  have h1 : T * (R + (ε : ℂ) • 1) = 1 := by rw [← hu]; exact Units.inv_mul u
  have h2 : (R + (ε : ℂ) • 1) * T = 1 := by rw [← hu]; exact Units.mul_inv u
  have hs : star (R + (ε : ℂ) • (1 : F →L[ℂ] F)) = R + (ε : ℂ) • 1 := star_shift hR.sa
  refine ⟨T, ?_, ?_, ?_, fun y => ?_⟩
  · have h3 : star T * (R + (ε : ℂ) • 1) = 1 := by
      have := congrArg star h2
      rwa [star_mul, hs, star_one] at this
    calc star T = star T * ((R + (ε : ℂ) • 1) * T) := by rw [h2, mul_one]
      _ = T := by rw [← mul_assoc, h3, one_mul]
  · rw [mul_add, mul_smul_comm, mul_one] at h1; exact eq_sub_of_add_eq h1
  · rw [add_mul, smul_mul_assoc, one_mul] at h2; exact eq_sub_of_add_eq h2
  · rcases (norm_nonneg (T y)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ h0
      have h3 := hlow (T y)
      rw [show (R + (ε : ℂ) • (1 : F →L[ℂ] F)) (T y) = y from app_mul h2 y] at h3
      have h4 := h3.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (T y) y))
      nlinarith

/-- Uniformly bounded operators that converge on a dense set converge everywhere. -/
lemma cauchy_of_dense {V : ℕ → F →L[ℂ] F} (hV : ∀ n ψ, ‖V n ψ‖ ≤ ‖ψ‖) {S : Set F} (hS : Dense S)
    (h : ∀ ψ ∈ S, CauchySeq fun n => V n ψ) (ψ : F) : CauchySeq fun n => V n ψ := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨φ, hφ, hd⟩ := hS.exists_dist_lt ψ (show 0 < ε / 3 by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (h φ hφ) (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := hN m hm n hn
  rw [dist_eq_norm] at h1 hd ⊢
  have h2 : V m ψ - V n ψ = V m (ψ - φ) + (V m φ - V n φ) - V n (ψ - φ) := by
    rw [map_sub, map_sub]; abel
  rw [h2]
  calc _ ≤ ‖V m (ψ - φ)‖ + ‖V m φ - V n φ‖ + ‖V n (ψ - φ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h3 := (hV m (ψ - φ)).trans_lt hd
        have h4 := (hV n (ψ - φ)).trans_lt hd
        linarith
    _ = ε := by ring

/-- **The propagator exists** for a self-adjoint operator that is bounded below. -/
theorem SemiBdd.exists_propagator (h : SemiBdd H b) : ∃ U, IsPropagator H U := by
  obtain ⟨R, hR, -⟩ := h.exists_res (lt_add_one b)
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose T hTs hTR hRT hTn using fun n => exists_yosida h hR (hε n)
  -- the bounded approximations of `H`
  set K : ℕ → F →L[ℂ] F := fun n => T n + ((-(b + 1) : ℝ) : ℂ) • 1 with hK
  have hKs : ∀ n, star (K n) = K n := fun n => star_shift (hTs n)
  have hTRc : ∀ n, Commute (T n) R := fun n => (hTR n).trans (hRT n).symm
  have hTT : ∀ n m, Commute (T n) (T m) := fun n m => by
    have h1 : Commute (T n) (R + (ε m : ℂ) • 1) :=
      (hTRc n).add_right ((Commute.one_right _).smul_right _)
    have h2 : (R + (ε m : ℂ) • 1) * T m = 1 := by
      rw [add_mul, smul_mul_assoc, one_mul, hRT, sub_add_cancel]
    have h3 : T m * (R + (ε m : ℂ) • 1) = 1 := by
      rw [mul_add, mul_smul_comm, mul_one, hTR, sub_add_cancel]
    show T n * T m = T m * T n
    calc T n * T m = T m * (R + (ε m : ℂ) • 1) * (T n * T m) := by rw [h3, one_mul]
      _ = T m * (T n * (R + (ε m : ℂ) • 1)) * T m := by
          rw [h1.eq]; simp only [mul_assoc]
      _ = T m * T n := by rw [mul_assoc, mul_assoc, h2, mul_one]
  have hone : ∀ (X : F →L[ℂ] F) (a : ℝ), Commute X ((a : ℂ) • 1) := fun X a =>
    (Commute.one_right X).smul_right _
  have hKR : ∀ n, Commute (K n) R := fun n => (hTRc n).add_left (hone R _).symm
  have hKK : ∀ n m, Commute (K n) (K m) := fun n m =>
    ((hTT n m).add_right (hone _ _)).add_left (hone _ _).symm
  have hev : ∀ (X : F →L[ℂ] F) n t, Commute (K n) X → ∀ ψ,
      evol (K n) t (X ψ) = X (evol (K n) t ψ) := fun X n t hX ψ =>
    app_mul (commute_exp (hX.symm.smul_right _)).symm.eq ψ
  -- the approximations converge on the domain
  set v : F → F := fun χ => χ + ((-(b + 1) : ℝ) : ℂ) • R χ with hv
  have hKRχ : ∀ n χ, K n (R χ) = v χ - (ε n : ℂ) • T n χ := fun n χ => by
    have h1 : T n (R χ) = χ - (ε n : ℂ) • T n χ := app_mul (hTR n) χ
    show T n (R χ) + ((-(b + 1) : ℝ) : ℂ) • R χ = _
    rw [h1]; exact sub_add_eq_add_sub _ _ _
  have hεT : ∀ n χ, ‖(ε n : ℂ) • T n χ‖ ≤ ‖χ‖ := fun n χ => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hε n).le]; exact hTn n χ
  have hεTR : ∀ n ξ, ‖(ε n : ℂ) • T n (R ξ)‖ ≤ ε n * (2 * ‖ξ‖) := fun n ξ => by
    have h1 : T n (R ξ) = ξ - (ε n : ℂ) • T n ξ := app_mul (hTR n) ξ
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hε n).le, h1]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (hε n).le
    linarith [hεT n ξ]
  have hdR : Dense (Set.range R) := by
    have h1 : (Set.range R : Set F) = (H.domain : Set F) := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ hR.mem y, fun hx => ⟨_, hR.left ⟨x, hx⟩⟩⟩
    rw [h1]; exact h.isSelfAdjoint.dense_domain
  have hdRR : Dense (Set.range fun ξ => R (R ξ)) := by
    have h0 : DenseRange R := hdR
    have h1 := h0.dense_image R.continuous hdR
    rwa [← Set.range_comp] at h1
  have hεT0 : ∀ χ, Tendsto (fun n => (ε n : ℂ) • T n χ) atTop (𝓝 0) := fun χ => by
    refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
    obtain ⟨_, ⟨ξ, rfl⟩, hd⟩ := hdR.exists_dist_lt χ (show 0 < δ / 2 by positivity)
    have h1 : Tendsto (fun n => ε n * (2 * ‖ξ‖)) atTop (𝓝 (0 * (2 * ‖ξ‖))) := hεlim.mul_const _
    rw [zero_mul] at h1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (h1.eventually_lt_const (show 0 < δ / 2 by positivity))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm] at hd
    rw [dist_zero_right]
    have h2 : (ε n : ℂ) • T n χ = (ε n : ℂ) • T n (χ - R ξ) + (ε n : ℂ) • T n (R ξ) := by
      rw [map_sub, smul_sub, sub_add_cancel]
    rw [h2]
    calc _ ≤ ‖χ - R ξ‖ + ε n * (2 * ‖ξ‖) := norm_add_le_of_le (hεT n _) (hεTR n ξ)
      _ < δ / 2 + δ / 2 := add_lt_add hd (hN n hn)
      _ = δ := add_halves δ
  have hKlim : ∀ χ, Tendsto (fun n => K n (R χ)) atTop (𝓝 (v χ)) := fun χ => by
    have h1 := (hεT0 χ).const_sub (v χ)
    rw [sub_zero] at h1
    exact h1.congr fun n => (hKRχ n χ).symm
  -- the evolutions converge
  have hdiff : ∀ n m t ξ, ‖evol (K n) t (R (R ξ)) - evol (K m) t (R (R ξ))‖ ≤
      (ε n + ε m) * (2 * ‖ξ‖) * |t| := fun n m t ξ => by
    set ψ := R (R ξ) with hψ
    have h1 : ∀ k s, HasDerivAt (fun s => evol (K k) s ψ) (-Complex.I • K k (evol (K k) s ψ)) s :=
      fun k s => ((ContinuousLinearMap.apply ℂ F ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        s (hasDerivAt_evol (K k) s)
    have h2 := norm_le_of_deriv (ρ := (ε n + ε m) * (2 * ‖ξ‖))
      (by have := hε n; have := hε m; positivity) (fun s => (h1 n s).sub (h1 m s)) (fun s => ?_) t
    · refine h2.trans (le_of_eq ?_)
      show ‖evol (K n) 0 ψ - evol (K m) 0 ψ‖ + _ = _
      rw [evol_zero, evol_zero, sub_self, norm_zero, zero_add]
    · set x := evol (K n) s ψ
      set y := evol (K m) s ψ
      have e : -Complex.I • K n x - -Complex.I • K m y =
          -Complex.I • K n (x - y) + -Complex.I • (K n y - K m y) := by
        rw [map_sub]; module
      show |(⟪x - y, -Complex.I • K n x - -Complex.I • K m y⟫_ℂ).re| ≤ _ * ‖x - y‖
      have h3 : (⟪x - y, K n (x - y)⟫_ℂ).im = 0 := by
        have h4 := proj_inner (hKs n) (x - y) (x - y)
        rw [← inner_conj_symm] at h4
        have h5 := congrArg Complex.im h4
        rw [Complex.conj_im] at h5; linarith
      rw [e, inner_add_right, Complex.add_re, re_neg_I_smul _ (K n (x - y)), h3, zero_add]
      refine (abs_re_neg_I_smul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h4 : K n y - K m y = evol (K m) s (K n ψ - K m ψ) := by
        rw [map_sub, hev _ m s (hKK m n), hev _ m s (Commute.refl _)]
      rw [h4, norm_evol_apply (hKs m), hψ, hKRχ, hKRχ, sub_sub_sub_cancel_left, norm_sub_rev]
      refine (norm_sub_le _ _).trans ?_
      linarith [hεTR n ξ, hεTR m ξ]
  have hcau : ∀ t ψ, CauchySeq fun n => evol (K n) t ψ := fun t =>
    cauchy_of_dense (fun n ψ => (norm_evol_apply (hKs n) t ψ).le) hdRR (by
      rintro _ ⟨ξ, rfl⟩
      refine Metric.cauchySeq_iff.mpr fun δ hδ => ?_
      have h1 : Tendsto (fun n => ε n * (4 * ‖ξ‖ * |t|)) atTop (𝓝 (0 * (4 * ‖ξ‖ * |t|))) :=
        hεlim.mul_const _
      rw [zero_mul] at h1
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.eventually_lt_const hδ)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      refine (hdiff m n t ξ).trans_lt ?_
      have := hN m hm
      have := hN n hn
      nlinarith)
  choose W hW using fun t ψ => cauchySeq_tendsto_of_complete (hcau t ψ)
  let U : ℝ → F →L[ℂ] F := fun t => continuousLinearMapOfTendsto (fun n => evol (K n) t)
    (tendsto_pi_nhds.mpr fun ψ => hW t ψ)
  have hU : ∀ t ψ, Tendsto (fun n => evol (K n) t ψ) atTop (𝓝 (U t ψ)) := fun t ψ => hW t ψ
  have hUn : ∀ t ψ, ‖U t ψ‖ = ‖ψ‖ := fun t ψ =>
    tendsto_nhds_unique (hU t ψ).norm (by
      simp only [fun n => norm_evol_apply (hKs n) t ψ]; exact tendsto_const_nhds)
  have hUR : ∀ t χ, U t (R χ) = R (U t χ) := fun t χ => by
    refine tendsto_nhds_unique (hU t (R χ)) ?_
    have h1 := (R.continuous.tendsto _).comp (hU t χ)
    refine h1.congr fun n => ?_
    exact (hev R n t (hKR n) χ).symm
  -- strong continuity
  have hKb : ∀ n χ, ‖K n (R χ)‖ ≤ ‖v χ‖ + ‖χ‖ := fun n χ => by
    rw [hKRχ]; exact (norm_sub_le _ _).trans (add_le_add_right (hεT n χ) _)
  have hder : ∀ n χ s, HasDerivAt (fun s => evol (K n) s (R χ))
      (-Complex.I • evol (K n) s (K n (R χ))) s := fun n χ s => by
    have h1 := ((ContinuousLinearMap.apply ℂ F (R χ)).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_evol (K n) s)
    refine h1.congr_deriv ?_
    rw [hev _ n s (Commute.refl _)]; rfl
  have hLip : ∀ χ s t, ‖U t (R χ) - U s (R χ)‖ ≤ (‖v χ‖ + ‖χ‖) * |t - s| := fun χ s t => by
    refine le_of_tendsto ((hU t (R χ)).sub (hU s (R χ))).norm (.of_forall fun n => ?_)
    have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (C := ‖v χ‖ + ‖χ‖) (fun s _ => (hder n χ s).hasDerivWithinAt) (fun s _ => by
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_evol_apply (hKs n)]
        exact hKb n χ) (Set.mem_univ s) (Set.mem_univ t)
    exact h1
  have hcont : ∀ ψ, Continuous fun s => U s ψ := fun ψ => by
    refine Metric.continuous_iff.mpr fun s δ hδ => ?_
    obtain ⟨_, ⟨χ, rfl⟩, hd⟩ := hdR.exists_dist_lt ψ (show 0 < δ / 3 by positivity)
    set C := ‖v χ‖ + ‖χ‖ + 1 with hC
    have hC0 : 0 < C := by positivity
    refine ⟨δ / (3 * C), by positivity, fun t ht => ?_⟩
    rw [Real.dist_eq, lt_div_iff₀ (by positivity)] at ht
    rw [dist_eq_norm] at hd ⊢
    have h1 : U t ψ - U s ψ = U t (ψ - R χ) + (U t (R χ) - U s (R χ)) - U s (ψ - R χ) := by
      rw [map_sub, map_sub]; abel
    rw [h1]
    have h2 := hLip χ s t
    have h3 : (‖v χ‖ + ‖χ‖) * |t - s| ≤ C * |t - s| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    calc _ ≤ ‖U t (ψ - R χ)‖ + ‖U t (R χ) - U s (R χ)‖ + ‖U s (ψ - R χ)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < δ := by rw [hUn, hUn]; linarith
  -- the integrated equation
  have hint : ∀ χ t, U t (R χ) - R χ = ∫ s in (0 : ℝ)..t, -Complex.I • U s (v χ) := fun χ t => by
    have h1 : ∀ n, evol (K n) t (R χ) - R χ =
        ∫ s in (0 : ℝ)..t, -Complex.I • evol (K n) s (K n (R χ)) := fun n => by
      have hc : Continuous fun s => -Complex.I • evol (K n) s (K n (R χ)) := by
        have h2 : Continuous fun s => evol (K n) s (K n (R χ)) :=
          continuous_iff_continuousAt.mpr fun s =>
            (((ContinuousLinearMap.apply ℂ F (K n (R χ))).restrictScalars
              ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_evol (K n) s)).continuousAt
        exact h2.const_smul _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder n χ s)
        (hc.intervalIntegrable _ _), evol_zero]; rfl
    refine tendsto_nhds_unique ((hU t (R χ)).sub_const (R χ)) ?_
    simp only [h1]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖v χ‖ + ‖χ‖) (.of_forall fun n => ?_) (.of_forall fun n => .of_forall fun s _ => ?_)
      intervalIntegrable_const (.of_forall fun s _ => ?_)
    · have h2 : Continuous fun s => evol (K n) s (K n (R χ)) :=
        continuous_iff_continuousAt.mpr fun s =>
          (((ContinuousLinearMap.apply ℂ F (K n (R χ))).restrictScalars
            ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_evol (K n) s)).continuousAt
      exact (h2.const_smul _).aestronglyMeasurable
    · rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_evol_apply (hKs n)]
      exact hKb n χ
    · refine Tendsto.const_smul ?_ _
      have h2 : Tendsto (fun n => evol (K n) s (K n (R χ) - v χ)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => (norm_evol_apply (hKs n) s _).le) ?_
        have := ((hKlim χ).sub_const (v χ)).norm
        rwa [sub_self, norm_zero] at this
      have h3 := h2.add (hU s (v χ))
      rw [zero_add] at h3
      refine h3.congr fun n => ?_
      rw [map_sub, sub_add_cancel]
  have hdom : ∀ ψ : H.domain, R (H ψ + ((b + 1 : ℝ) : ℂ) • (ψ : F)) = ψ := hR.left
  have hmem : ∀ t, ∀ ψ ∈ H.domain, U t ψ ∈ H.domain := fun t ψ hψ => by
    obtain ⟨χ, rfl⟩ : ∃ χ, R χ = ψ := ⟨_, hdom ⟨ψ, hψ⟩⟩
    rw [hUR]; exact hR.mem _
  refine ⟨U, ⟨?_, hUn, hmem, fun ψ t => ?_⟩⟩
  · ext ψ
    refine tendsto_nhds_unique (hU 0 ψ) ?_
    simp only [evol_zero]; exact tendsto_const_nhds
  · set χ := H ψ + ((b + 1 : ℝ) : ℂ) • (ψ : F) with hχ
    have hψχ : R χ = ψ := hdom ψ
    have hvH : v χ = H ψ := by
      show χ + ((-(b + 1) : ℝ) : ℂ) • R χ = _
      rw [hψχ, hχ]; push_cast; module
    have hUH : H ⟨U t ψ, hmem t ψ ψ.2⟩ = U t (H ψ) := by
      have h1 : (⟨U t ψ, hmem t ψ ψ.2⟩ : H.domain) = ⟨R (U t χ), hR.mem _⟩ :=
        Subtype.ext (by show U t ψ = R (U t χ); rw [← hUR, hψχ])
      rw [h1, eq_sub_of_add_eq (hR.right (U t χ)), ← hUR, hψχ, ← map_smul, ← map_sub, hχ,
        add_sub_cancel_right]
    rw [hUH]
    have hc : Continuous fun s => -Complex.I • U s (H ψ) := (hcont _).const_smul _
    have h1 : (fun s => U s (ψ : F)) =
        fun s => (∫ r in (0 : ℝ)..s, -Complex.I • U r (H ψ)) + (ψ : F) := by
      funext s
      rw [← hvH, ← hint, hψχ, sub_add_cancel]
    rw [h1]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

end existence

/-- The evolution `e^{-iHt}`, for an operator that has one. -/
noncomputable def evolution (H : F →ₗ.[ℂ] F) : ℝ → F →L[ℂ] F :=
  open Classical in if h : ∃ U, IsPropagator H U then h.choose else fun _ => 1

/-- **The evolution of a self-adjoint operator that is bounded below.** -/
theorem SemiBdd.isPropagator (h : SemiBdd H b) : IsPropagator H (evolution H) := by
  rw [evolution, dite_eq_left h.exists_propagator]
  exact h.exists_propagator.choose_spec

/-- The evolution is a group. -/
theorem SemiBdd.evolution_add (h : SemiBdd H b) (s t : ℝ) :
    evolution H (s + t) = evolution H s * evolution H t := by
  have hU := h.isPropagator
  set U := evolution H
  have h1 : ∀ ψ ∈ (H.domain : Set F), U (s + t) ψ = (U s * U t) ψ := fun ψ hψ => by
    have h2 := norm_le_of_deriv (ρ := 0) le_rfl
      (z := fun r => U (r + t) ψ - U r (U t ψ)) (fun r =>
        ((hU.deriv ⟨ψ, hψ⟩ (r + t)).comp_add_const r t).sub
          (hU.deriv ⟨U t ψ, hU.mem t ψ hψ⟩ r)) (fun r => by
      rw [← smul_sub, ← LinearPMap.map_sub, re_neg_I_smul]
      refine le_of_eq ?_
      have h3 := h.im_zero (⟨U (r + t) ψ, hU.mem _ ψ hψ⟩ -
        ⟨U r (U t ψ), hU.mem r _ (hU.mem t ψ hψ)⟩)
      rw [zero_mul]
      exact abs_eq_zero.mpr h3) s
    rw [zero_add, hU.zero, zero_mul, add_zero] at h2
    have h3 : ‖U t ψ - (1 : F →L[ℂ] F) (U t ψ)‖ = 0 := by
      show ‖U t ψ - U t ψ‖ = 0
      rw [sub_self, norm_zero]
    rw [h3] at h2
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  exact ContinuousLinearMap.ext_on (s := (H.domain : Set F))
    (by rw [Submodule.span_eq]; exact h.isSelfAdjoint.dense_domain) h1

end ImpurityComplexity.ContGap
