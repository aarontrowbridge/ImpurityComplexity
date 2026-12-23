import ImpurityComplexity.DMFTFullBath

/-!
# Continuous baths as limits of discrete ones in `L¹(C × C)`

A finite positive measure `γ` on energies, `dγ = Γ(ω) dω / π` in the paper, defines the
hybridization function `∫ e^{-iω(z - z')} (θ(z, z') - n(ω)) dγ(ω)` (`specBM`, `specL1`), with no
assumption on `γ` besides finite total weight. It is the limit in `L¹(C × C)` of hybridization
functions of discrete baths with the same total weight (`spec_mem_closure`): replace the energy by
simple functions that converge to it. Its kernel is therefore dominated (`dominated_spec`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped ENNReal

variable (Cl : Closed)

/-! ### One level -/

/-- The hybridization function of one level `ω` of weight one,
    `e^{-iω(z - z')} (θ(z, z') - n(ω))`. -/
def level (q : ℝ × ℝ) (ω : ℝ) : ℂ :=
  exp (-I * ω * (Cl.z q.1 - Cl.z q.2)) * ((if q.2 ≤ q.1 then 1 else 0) - (fermiOcc Cl.β ω : ℂ))

lemma fermi_pos (β ω : ℝ) : 0 < fermiOcc β ω := by unfold fermiOcc; positivity

/-- The hybridization function of a level is bounded by one on the contour. -/
lemma norm_level_le (q : ℝ × ℝ) (ω : ℝ) : ‖level Cl q ω‖ ≤ 1 := by
  set v := (Cl.z q.1 - Cl.z q.2).im with hv
  have hexp : ‖exp (-I * ω * (Cl.z q.1 - Cl.z q.2))‖ = Real.exp (ω * v) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [mul_re, neg_re, I_re, I_im, ofReal_re, ofReal_im, mul_im, neg_im, hv]
    ring
  have hE : 0 < 1 + Real.exp (Cl.β * ω) := by positivity
  have hle : ∀ x : ℝ, x ≤ 0 ∨ x ≤ Cl.β * ω → Real.exp x ≤ 1 + Real.exp (Cl.β * ω) := by
    rintro x (h | h)
    · have := Real.exp_le_one_iff.mpr h
      have := Real.exp_pos (Cl.β * ω)
      linarith
    · have := Real.exp_le_exp.mpr h
      linarith
  have hw := Cl.width q.2 q.1
  have hw' := Cl.width q.1 q.2
  have hvd : v = (Cl.z q.1).im - (Cl.z q.2).im := by rw [hv, sub_im]
  rw [level, norm_mul, hexp]
  by_cases h : q.2 ≤ q.1
  · have hv0 : v ≤ 0 := by have := Cl.anti h; simp only at this; linarith
    have e1 : ((1 : ℂ) - (fermiOcc Cl.β ω : ℂ)) =
        ((Real.exp (Cl.β * ω) / (1 + Real.exp (Cl.β * ω)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, fermiOcc]
      congr 1
      field_simp
      ring
    rw [ite_eq_left h, e1, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_div_assoc',
      div_le_one hE, ← Real.exp_add]
    refine hle _ ?_
    rcases le_total 0 ω with h0 | h0
    · exact Or.inr (by nlinarith)
    · exact Or.inl (by nlinarith)
  · have hv0 : 0 ≤ v := by have := Cl.anti (le_of_not_ge h); simp only at this; linarith
    rw [ite_eq_right h, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (fermi_pos _ _).le, fermiOcc, ← div_eq_mul_inv, div_le_one hE]
    refine hle _ ?_
    rcases le_total 0 ω with h0 | h0
    · exact Or.inr (by nlinarith)
    · exact Or.inl (by nlinarith)

lemma continuous_fermi (β : ℝ) : Continuous (fermiOcc β) := by
  have h : Continuous fun ω : ℝ => 1 + Real.exp (β * ω) :=
    continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact h.inv₀ fun ω => (by positivity : (0 : ℝ) < 1 + Real.exp (β * ω)).ne'

lemma continuous_level (q : ℝ × ℝ) : Continuous (level Cl q) := by
  unfold level
  have := continuous_fermi Cl.β
  fun_prop

lemma measurable_level : Measurable fun p : (ℝ × ℝ) × ℝ => level Cl p.1 p.2 := by
  unfold level
  have h1 : Measurable fun p : (ℝ × ℝ) × ℝ => Cl.z p.1.1 :=
    Cl.cont.measurable.comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable fun p : (ℝ × ℝ) × ℝ => Cl.z p.1.2 :=
    Cl.cont.measurable.comp (measurable_snd.comp measurable_fst)
  have h3 : Measurable fun p : (ℝ × ℝ) × ℝ => ((fermiOcc Cl.β p.2 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((continuous_fermi Cl.β).measurable.comp measurable_snd)
  have h4 : Measurable fun p : (ℝ × ℝ) × ℝ => ((p.2 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp measurable_snd
  have h5 : Measurable fun p : (ℝ × ℝ) × ℝ => (if p.1.2 ≤ p.1.1 then (1 : ℂ) else 0) :=
    Measurable.ite (measurableSet_le (measurable_snd.comp measurable_fst)
      (measurable_fst.comp measurable_fst)) measurable_const measurable_const
  exact (((measurable_const.mul h4).mul (h1.sub h2)).cexp).mul (h5.sub h3)

/-! ### The bath with spectral measure `γ` -/

variable (γ : Measure ℝ) [IsFiniteMeasure γ]

/-- The hybridization function at a pair of points when the energy `ω` is replaced by `r ω`. -/
def specFn (r : ℝ → ℝ) (q : ℝ × ℝ) : ℂ := ∫ ω, level Cl q (r ω) ∂γ

lemma norm_specFn_le (r : ℝ → ℝ) (q : ℝ × ℝ) : ‖specFn Cl γ r q‖ ≤ γ.real Set.univ := by
  have h := norm_integral_le_of_norm_le_const (μ := γ) (f := fun ω => level Cl q (r ω)) (C := 1)
    (Eventually.of_forall fun ω => norm_level_le Cl q (r ω))
  rwa [one_mul] at h

lemma measurable_snd_comp {r : ℝ → ℝ} (hr : Measurable r) :
    Measurable fun p : (ℝ × ℝ) × ℝ => (p.1, r p.2) :=
  measurable_fst.prodMk (hr.comp measurable_snd)

lemma measurable_specFn {r : ℝ → ℝ} (hr : Measurable r) : Measurable (specFn Cl γ r) := by
  have h := (measurable_level Cl).comp (measurable_snd_comp hr)
  simp only [Function.comp_def] at h
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- `specFn` on the contour, as a bounded measurable function. -/
def specR {r : ℝ → ℝ} (hr : Measurable r) : BM (CT Cl) :=
  let g : CT Cl × CT Cl → ℂ := fun q => specFn Cl γ r (q.1.1, q.2.1)
  have h1 : Measurable fun q : CT Cl × CT Cl => (q.1.1 : ℝ) :=
    measurable_subtypeVal.comp measurable_fst
  have h2 : Measurable fun q : CT Cl × CT Cl => (q.2.1 : ℝ) :=
    measurable_subtypeVal.comp measurable_snd
  have hmeas : Measurable g := (measurable_specFn Cl γ hr).comp (h1.prodMk h2)
  have hbdd : Memℓp g ∞ := memℓp_infty ⟨γ.real Set.univ, by
    rintro _ ⟨q, rfl⟩; exact norm_specFn_le Cl γ r _⟩
  ⟨⟨g, hbdd⟩, hmeas⟩

/-- **The hybridization function of the bath with spectral measure `γ`**,
    `Δ(z, z') = ∫ e^{-iω(z - z')} (θ(z, z') - n(ω)) dγ(ω)`. -/
def specBM : BM (CT Cl) := specR Cl γ measurable_id

/-- `specBM` as an element of `L¹(C × C)`. -/
def specL1 : L1C Cl := inc Cl (specBM Cl γ)

lemma specBM_apply (s s' : CT Cl) : bmEv (CT Cl) (specBM Cl γ) s s' =
    ∫ ω, exp (-I * ω * (Cl.z s.1 - Cl.z s'.1)) *
      ((if s' ≤ s then 1 else 0) - (fermiOcc Cl.β ω : ℂ)) ∂γ := rfl

/-- The integral of a function of a simple function is a finite sum. -/
lemma integral_simple (r : SimpleFunc ℝ ℝ) (g : ℝ → ℂ) :
    ∫ ω, g (r ω) ∂γ = ∑ y ∈ r.range, (γ.real (r ⁻¹' {y}) : ℂ) * g y := by
  have h : ∀ ω, g (r ω) = ∑ y ∈ r.range, Set.indicator (r ⁻¹' {y}) (fun _ => g y) ω := by
    intro ω
    rw [Finset.sum_eq_single (r ω)]
    · simp
    · intro y _ hy
      exact Set.indicator_of_notMem (by simpa using hy.symm) _
    · intro h; exact absurd (SimpleFunc.mem_range_self r ω) h
  simp_rw [h]
  rw [integral_finsetSum _ fun y _ => (integrable_const _).indicator (r.measurableSet_fiber y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_indicator_const _ (r.measurableSet_fiber y), Complex.real_smul]

/-- With a simple function in place of the energy, the bath is discrete, with the same total
    weight. -/
lemma specR_mem (r : SimpleFunc ℝ ℝ) :
    inc Cl (specR Cl γ r.measurable) ∈ bathL1 Cl (γ.real Set.univ) := by
  set e := r.range.equivFin
  have hs : ∀ g : ℝ → ℂ, ∑ p : Fin r.range.card, (γ.real (r ⁻¹' {(e.symm p).1}) : ℂ) *
      g (e.symm p).1 = ∫ ω, g (r ω) ∂γ := fun g => by
    rw [integral_simple, e.symm.sum_comp fun y : r.range => (γ.real (r ⁻¹' {y.1}) : ℂ) * g y.1]
    exact Finset.sum_coe_sort r.range fun y => (γ.real (r ⁻¹' {y}) : ℂ) * g y
  refine ⟨_, rfl, r.range.card, fun p => (e.symm p).1, fun p => γ.real (r ⁻¹' {(e.symm p).1}),
    fun p => measureReal_nonneg, ?_, ?_⟩
  · have h := hs fun _ => 1
    simp only [mul_one, integral_const, Complex.real_smul] at h
    exact_mod_cast h
  · funext s s'
    have h := hs (level Cl (s.1, s'.1))
    refine h.symm.trans (Finset.sum_congr rfl fun p _ => ?_)
    simp only [level, mul_assoc]
    rfl

/-- **Continuous baths are limits of discrete baths in `L¹(C × C)`.** -/
theorem spec_mem_closure : specL1 Cl γ ∈ closure (bathL1 Cl (γ.real Set.univ)) := by
  set r : ℕ → SimpleFunc ℝ ℝ := (stronglyMeasurable_id (α := ℝ)).approx with hr
  have hlim : ∀ ω, Tendsto (fun j => r j ω) atTop (𝓝 ω) :=
    (stronglyMeasurable_id (α := ℝ)).tendsto_approx
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun j => inc Cl (specR Cl γ (r j).measurable)) ?_
    (Eventually.of_forall fun j => specR_mem Cl γ (r j))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hpt : ∀ q, Tendsto (fun j => specFn Cl γ (r j) q) atTop (𝓝 (specFn Cl γ id q)) := fun q =>
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => ((continuous_level Cl q).measurable.comp (r j).measurable).aestronglyMeasurable)
      (integrable_const _) (fun j => Eventually.of_forall fun ω => norm_level_le Cl q _)
      (Eventually.of_forall fun ω => ((continuous_level Cl q).tendsto _).comp (hlim ω))
  have he : ∀ j, ‖inc Cl (specR Cl γ (r j).measurable) - specL1 Cl γ‖ =
      ∫ q, ‖extB Cl (specR Cl γ (r j).measurable - specBM Cl γ) q‖ ∂(arc Cl).prod (arc Cl) := by
    intro j
    rw [specL1, ← map_sub, L1.norm_eq_integral_norm]
    exact integral_congr_ae ((coe_inc Cl _).fun_comp norm)
  simp only [he]
  have h0 : (0 : ℝ) = ∫ _q, (0 : ℝ) ∂(arc Cl).prod (arc Cl) := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => γ.real Set.univ + γ.real Set.univ)
    (fun j => (measurable_extB Cl _).norm.aestronglyMeasurable) (integrable_const _)
    (fun j => Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => ?_)
  · rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (norm_specFn_le Cl γ _ _) (norm_specFn_le Cl γ _ _))
  · have h := (hpt (Set.projIcc Cl.a Cl.b Cl.hab.le q.1,
      Set.projIcc Cl.a Cl.b Cl.hab.le q.2)).sub_const
      (specFn Cl γ id (Set.projIcc Cl.a Cl.b Cl.hab.le q.1, Set.projIcc Cl.a Cl.b Cl.hab.le q.2))
    rw [sub_self] at h
    have h' := h.norm
    rw [norm_zero] at h'
    exact h'

/-- **The kernel of a continuous bath is dominated.** -/
theorem dominated_spec {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (I : ImpurityData n) :
    (hybFun Cl I).Dominated (ker Cl (specL1 Cl γ)) :=
  closure_minimal (fun _ h => dominated_bath I h) (hybFun Cl I).isClosed_dominated
    (spec_mem_closure Cl γ)

end

end ImpurityComplexity.Hyb
