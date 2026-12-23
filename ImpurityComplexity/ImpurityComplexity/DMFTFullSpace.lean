import ImpurityComplexity.DMFTUnconditional

/-!
# The space `L¹(C × C)` of contour kernels

`arc` is the arc length measure `|dz|` of a closed contour and `arcLen` its total mass `L_C`. The
space `L1C` is `L¹(C × C)` with the double-integral norm `∫∫ |Δ(z, z')| |dz| |dz'|`
(`norm_L1C`). `inc` embeds bounded measurable functions into it, with `‖inc f‖ ≤ L_C² ‖f‖`
(`norm_inc_le`). `ker` is the weighted kernel `-ż(σ) ż(σ') Δ(σ, σ')` that enters the hybridization
functional; its `‖·‖₁` in the parameters is the norm of `Δ` (`knorm_ker`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped ENNReal

variable (Cl : Closed)

/-! ### Arc length -/

/-- Lebesgue measure on pairs of parameters. -/
abbrev cm2 : Measure (ℝ × ℝ) := (cm Cl).prod (cm Cl)

/-- The arc length measure `|dz|` on the parameter interval. -/
def arc : Measure ℝ := (cm Cl).withDensity fun σ => ‖Cl.dz σ‖ₑ

/-- The length `L_C = ∫_C |dz|` of the contour. -/
def arcLen : ℝ := ∫ σ, ‖Cl.dz σ‖ ∂cm Cl

lemma M_nonneg : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le 0)

lemma integrable_dz : Integrable Cl.dz (cm Cl) :=
  Integrable.mono' (integrable_const Cl.M) Cl.dz_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall Cl.dz_le)

lemma arcLen_nonneg : 0 ≤ arcLen Cl := integral_nonneg fun _ => norm_nonneg _

/-- The length is at most `M (b - a)`, the constant of `dmft_unconditional`. -/
lemma arcLen_le : arcLen Cl ≤ Cl.M * (Cl.b - Cl.a) := by
  have hba : 0 ≤ Cl.b - Cl.a := sub_nonneg.mpr Cl.hab.le
  have h := integral_mono (integrable_dz Cl).norm (integrable_const (μ := cm Cl) Cl.M) Cl.dz_le
  refine h.trans_eq ?_
  rw [integral_const, smul_eq_mul, Measure.real, cm, Measure.restrict_apply_univ,
    Real.volume_Ioc, ENNReal.toReal_ofReal hba, mul_comm]

lemma measurable_enorm_dz : Measurable fun σ => ‖Cl.dz σ‖ₑ := Cl.dz_meas.eNorm

instance : IsFiniteMeasure (arc Cl) :=
  isFiniteMeasure_withDensity (integrable_dz Cl).hasFiniteIntegral.ne

lemma arc_real_univ : (arc Cl).real Set.univ = arcLen Cl := by
  rw [Measure.real, arc, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, arcLen,
    integral_norm_eq_lintegral_eNorm (integrable_dz Cl).aestronglyMeasurable]

lemma arc_prod : (arc Cl).prod (arc Cl) =
    (cm2 Cl).withDensity fun q => ‖Cl.dz q.1‖ₑ * ‖Cl.dz q.2‖ₑ :=
  prod_withDensity (measurable_enorm_dz Cl) (measurable_enorm_dz Cl)

lemma weight_meas : Measurable fun q : ℝ × ℝ => ‖Cl.dz q.1‖ₑ * ‖Cl.dz q.2‖ₑ :=
  ((measurable_enorm_dz Cl).comp measurable_fst).mul ((measurable_enorm_dz Cl).comp measurable_snd)

lemma weight_lt_top (q : ℝ × ℝ) : ‖Cl.dz q.1‖ₑ * ‖Cl.dz q.2‖ₑ < ∞ :=
  ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top

lemma weight_toReal (q : ℝ × ℝ) :
    (‖Cl.dz q.1‖ₑ * ‖Cl.dz q.2‖ₑ).toReal = ‖Cl.dz q.1‖ * ‖Cl.dz q.2‖ := by
  rw [ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]

/-- Properties that hold almost everywhere in the parameters hold almost everywhere in arc
    length. -/
lemma ae_arc {p : ℝ × ℝ → Prop} (h : ∀ᵐ q ∂cm2 Cl, p q) : ∀ᵐ q ∂(arc Cl).prod (arc Cl), p q := by
  rw [arc_prod]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-! ### Integrable kernels -/

/-- `L¹(C × C)` with respect to `|dz| |dz'|`. -/
abbrev L1C : Type := Lp ℂ 1 ((arc Cl).prod (arc Cl))

lemma integrable_arc_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ × ℝ → E} :
    Integrable g ((arc Cl).prod (arc Cl)) ↔
      Integrable (fun q => (‖Cl.dz q.1‖ * ‖Cl.dz q.2‖) • g q) (cm2 Cl) := by
  rw [arc_prod, integrable_withDensity_iff_integrable_smul' (weight_meas Cl)
    (Filter.Eventually.of_forall (weight_lt_top Cl))]
  simp only [weight_toReal]

lemma integral_arc (g : ℝ × ℝ → ℝ) : ∫ q, g q ∂(arc Cl).prod (arc Cl) =
    ∫ q, ‖Cl.dz q.1‖ * ‖Cl.dz q.2‖ * g q ∂cm2 Cl := by
  rw [arc_prod, integral_withDensity_eq_integral_toReal_smul (weight_meas Cl)
    (Filter.Eventually.of_forall (weight_lt_top Cl))]
  simp only [weight_toReal, smul_eq_mul]

/-- **The norm of `L1C` is the double contour integral** `∫∫ |Δ(z, z')| |dz| |dz'|`. -/
theorem norm_L1C (Δ : L1C Cl) :
    ‖Δ‖ = ∫ σ, ∫ σ', ‖Δ (σ, σ')‖ * ‖Cl.dz σ'‖ * ‖Cl.dz σ‖ ∂cm Cl ∂cm Cl := by
  have hi' : Integrable (fun q : ℝ × ℝ => ‖Δ q‖ * ‖Cl.dz q.2‖ * ‖Cl.dz q.1‖) (cm2 Cl) := by
    refine ((integrable_arc_iff Cl).mp (L1.integrable_coeFn Δ).norm).congr
      (Filter.Eventually.of_forall fun q => ?_)
    simp only [smul_eq_mul]
    ring
  rw [L1.norm_eq_integral_norm, integral_arc, ← integral_prod _ hi']
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  ring

/-- The weighted kernel `-ż(σ) ż(σ') Δ(σ, σ')`. -/
def ker (Δ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ := -(Cl.dz q.1 * Cl.dz q.2) * Δ q

lemma ker_sub (Δ Δ' : ℝ × ℝ → ℂ) : ker Cl (Δ' - Δ) = ker Cl Δ' - ker Cl Δ := by
  funext q; simp only [ker, Pi.sub_apply]; ring

lemma ker_zero : ker Cl 0 = 0 := by funext q; simp [ker]

lemma measurable_ker {Δ : ℝ × ℝ → ℂ} (h : Measurable Δ) : Measurable (ker Cl Δ) :=
  ((Cl.dz_meas.comp measurable_fst).mul (Cl.dz_meas.comp measurable_snd)).neg.mul h

lemma norm_ker (Δ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    ‖ker Cl Δ q‖ = ‖Cl.dz q.1‖ * ‖Cl.dz q.2‖ * ‖Δ q‖ := by
  rw [ker, norm_mul, norm_neg, norm_mul]

/-- Kernels that agree almost everywhere in arc length have the same weighted kernel. -/
lemma ker_congr {Δ Δ' : ℝ × ℝ → ℂ} (h : Δ =ᵐ[(arc Cl).prod (arc Cl)] Δ') :
    ker Cl Δ =ᵐ[cm2 Cl] ker Cl Δ' := by
  rw [arc_prod, Filter.EventuallyEq, ae_withDensity_iff (weight_meas Cl)] at h
  filter_upwards [h] with q hq
  by_cases h0 : ‖Cl.dz q.1‖ₑ * ‖Cl.dz q.2‖ₑ = 0
  · have h1 : Cl.dz q.1 * Cl.dz q.2 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h <;> simp [eNorm_eq_zero.mp h]
    simp [ker, h1]
  · rw [ker, ker, hq h0]

lemma integrable_ker {Δ : ℝ × ℝ → ℂ} (hm : Measurable Δ)
    (h : Integrable Δ ((arc Cl).prod (arc Cl))) : Integrable (ker Cl Δ) (cm2 Cl) := by
  refine ((integrable_arc_iff Cl).mp h).congr' (measurable_ker Cl hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  rw [norm_ker, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- `‖K‖₁` in the parameters is the integral over arc length. -/
lemma knorm_ker_eq (Δ : ℝ × ℝ → ℂ) :
    knorm (cm Cl) (ker Cl Δ) = ∫ q, ‖Δ q‖ ∂(arc Cl).prod (arc Cl) := by
  rw [integral_arc, knorm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => norm_ker Cl Δ q)

lemma measurable_L1C (Δ : L1C Cl) : Measurable Δ := L1.measurable_coeFn Δ

lemma measurable_kerL (Δ : L1C Cl) : Measurable (ker Cl Δ) :=
  measurable_ker Cl (measurable_L1C Cl Δ)

lemma integrable_kerL (Δ : L1C Cl) : Integrable (ker Cl Δ) (cm2 Cl) :=
  integrable_ker Cl (measurable_L1C Cl Δ) (L1.integrable_coeFn Δ)

/-- **The parameter norm of the weighted kernel is the contour norm.** -/
theorem knorm_ker (Δ : L1C Cl) : knorm (cm Cl) (ker Cl Δ) = ‖Δ‖ := by
  rw [knorm_ker_eq, L1.norm_eq_integral_norm]

theorem knorm_ker_sub (Δ Δ' : L1C Cl) :
    knorm (cm Cl) (ker Cl Δ' - ker Cl Δ) = ‖Δ' - Δ‖ := by
  rw [← ker_sub, knorm_ker_eq, L1.norm_eq_integral_norm]
  exact integral_congr_ae ((Lp.coeFn_sub Δ' Δ).symm.fun_comp norm)

/-! ### Bounded kernels -/

/-- Extension of a function on `[a, b]²` to the plane, constant along the axes. -/
def extB (f : BM (CT Cl)) (q : ℝ × ℝ) : ℂ :=
  f.1 (Set.projIcc Cl.a Cl.b Cl.hab.le q.1, Set.projIcc Cl.a Cl.b Cl.hab.le q.2)

lemma extB_of_mem (f : BM (CT Cl)) (s s' : CT Cl) : extB Cl f (s.1, s'.1) = f.1 (s, s') := by
  simp only [extB, Set.projIcc_val]

lemma measurable_extB (f : BM (CT Cl)) : Measurable (extB Cl f) :=
  f.2.comp ((continuous_projIcc.measurable.comp measurable_fst).prodMk
    (continuous_projIcc.measurable.comp measurable_snd))

lemma norm_extB_le (f : BM (CT Cl)) (q : ℝ × ℝ) : ‖extB Cl f q‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f.1 _

lemma integrable_extB (f : BM (CT Cl)) : Integrable (extB Cl f) ((arc Cl).prod (arc Cl)) :=
  Integrable.mono' (integrable_const ‖f‖) (measurable_extB Cl f).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_extB_le Cl f))

/-- **Bounded functions as elements of `L¹(C × C)`.** -/
def inc : BM (CT Cl) →ₗ[ℝ] L1C Cl where
  toFun f := (integrable_extB Cl f).toL1 (extB Cl f)
  map_add' f g := by
    rw [← Integrable.toL1_add]
    exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Filter.Eventually.of_forall fun _ => rfl)
  map_smul' r f := by
    rw [RingHom.id_apply, ← Integrable.toL1_smul]
    exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Filter.Eventually.of_forall fun _ => rfl)

lemma coe_inc (f : BM (CT Cl)) : inc Cl f =ᵐ[(arc Cl).prod (arc Cl)] extB Cl f :=
  Integrable.coeFn_toL1 (integrable_extB Cl f)

/-- **The embedding costs the area** `L_C²` of `C × C`. -/
theorem norm_inc_le (f : BM (CT Cl)) : ‖inc Cl f‖ ≤ arcLen Cl ^ 2 * ‖f‖ := by
  have h : ‖inc Cl f‖ = ∫ q, ‖extB Cl f q‖ ∂(arc Cl).prod (arc Cl) := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae ((coe_inc Cl f).fun_comp norm)
  rw [h]
  refine (integral_mono (integrable_extB Cl f).norm (integrable_const ‖f‖)
    (norm_extB_le Cl f)).trans_eq ?_
  rw [integral_const, smul_eq_mul, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
    ENNReal.toReal_mul, sq]
  rw [← arc_real_univ]
  rfl

lemma ae_mem_Icc : ∀ᵐ q ∂cm2 Cl, q.1 ∈ Set.Icc Cl.a Cl.b ∧ q.2 ∈ Set.Icc Cl.a Cl.b := by
  have hmem : ∀ᵐ q ∂cm2 Cl, q ∈ Set.Ioc Cl.a Cl.b ×ˢ Set.Ioc Cl.a Cl.b := by
    rw [cm2, cm, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  exact hmem.mono fun q hq => ⟨Set.Ioc_subset_Icc_self hq.1, Set.Ioc_subset_Icc_self hq.2⟩

/-- The weighted kernel of a bounded function is the kernel `kerOf` of `dmft_unconditional`. -/
lemma ker_inc (f : BM (CT Cl)) : ker Cl (inc Cl f) =ᵐ[cm2 Cl] kerOf Cl f := by
  filter_upwards [ker_congr Cl (coe_inc Cl f), ae_mem_Icc Cl] with q hq hm
  rw [hq, ker, kerOf]
  split_ifs
  congr 1
  exact extB_of_mem Cl f ⟨q.1, hm.1⟩ ⟨q.2, hm.2⟩

end

end ImpurityComplexity.Hyb
