import ImpurityComplexity.RationalDensityFactor
import ImpurityComplexity.RationalDensitySmooth
import ImpurityComplexity.RationalDensityHolder

/-!
# Quadrature rules for Cauchy kernels

`cauchy_rule`: a rule that serves all admissible factors also serves `η/(z - ω - iη)`, uniformly in
`ω`. So a sum of simple fractions reproduces the Poisson integral of the density
(`frac_im_sub_le`).
-/

namespace ImpurityComplexity.Sectorial

open Complex Finset Metric MeasureTheory Filter Topology Polynomial Rational

variable {Γ : ℂ → ℂ} {S : Finset ℝ} {σ C r a : ℝ}

/-- `η (1 - e^{-iT(z - p)}) / (z - p)` with the singularity removed. -/
noncomputable def cutKer (p : ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  -(p.im : ℂ) * dslope (fun z => exp (-(I * T * (z - p)))) p z

lemma cutKer_eq {p z : ℂ} (h : z ≠ p) (T : ℝ) :
    cutKer p T z = p.im / (z - p) - p.im / (z - p) * exp (-(I * T * (z - p))) := by
  rw [cutKer, dslope_of_ne _ h, slope_def_field]
  simp only [sub_self, mul_zero, neg_zero, exp_zero]
  ring

lemma norm_exp_cut {p z : ℂ} {T : ℝ} (hT : 0 ≤ T) (hz : z.im ≤ 0) :
    ‖exp (-(I * T * (z - p)))‖ ≤ Real.exp (-(T * p.im)) := by
  rw [norm_exp]
  refine Real.exp_le_exp.mpr ?_
  simp only [neg_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, sub_re, sub_im]
  nlinarith

lemma ne_of_im {p z : ℂ} (hp : 0 < p.im) (hz : z.im ≤ 0) : z ≠ p := by
  rintro rfl; linarith

lemma norm_cauchy_le {p z : ℂ} (hp : 0 < p.im) (hz : z.im ≤ 0) : ‖(p.im : ℂ) / (z - p)‖ ≤ 1 := by
  have h1 := abs_im_le_norm (z - p)
  rw [sub_im, abs_of_nonpos (by linarith)] at h1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
  exact div_le_one_of_le₀ (by linarith) (norm_nonneg _)

lemma cutKer_adm {p : ℂ} (hp : 0 < p.im) {T : ℝ} (hT : 0 ≤ T) : Adm (cutKer p T) where
  diff := by
    have h : DifferentiableOn ℂ (dslope (fun z => exp (-(I * T * (z - p)))) p) Set.univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (by fun_prop : Differentiable ℂ fun z => exp (-(I * T * (z - p)))).differentiableOn
    exact (h.const_mul _).mono (Set.subset_univ _)
  bound z _ hz := by
    rw [cutKer_eq (ne_of_im hp hz)]
    have h1 := norm_cauchy_le hp hz
    have h2 := norm_exp_cut (p := p) hT hz
    have h3 : Real.exp (-(T * p.im)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ T * p.im := by positivity
      linarith)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    nlinarith [norm_nonneg ((p.im : ℂ) / (z - p)), norm_nonneg (exp (-(I * T * (z - p))))]

lemma norm_ruleSum_le {l : List (ℂ × ℂ)} {f : ℂ → ℂ} {c : ℝ} (h : ∀ q ∈ l, ‖f q.1‖ ≤ c) :
    ‖ruleSum l (fun z => f z • Γ z)‖ ≤ c * mass Γ l := by
  induction l with
  | nil => simp [ruleSum, mass]
  | cons q l ih =>
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := h q (by simp)
    simp only [ruleSum, mass, List.map_cons, List.sum_cons] at h1 ⊢
    refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ h1
    rw [norm_smul, norm_smul]
    calc ‖q.2‖ * (‖f q.1‖ * ‖Γ q.1‖) ≤ ‖q.2‖ * (c * ‖Γ q.1‖) := by gcongr
      _ = _ := by ring

lemma ruleSum_sub' (l : List (ℂ × ℂ)) (f g : ℂ → ℂ) :
    ruleSum l (fun z => f z - g z) = ruleSum l f - ruleSum l g := by
  induction l with
  | nil => simp [ruleSum]
  | cons q l ih =>
    simp only [ruleSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; simp only [smul_eq_mul]; ring

/-- **Cauchy kernels.** A rule for admissible factors also serves the kernels `η/(z - p)` with a
    pole `p` above the axis. -/
theorem cauchy_rule {l : List (ℂ × ℂ)} {ε : ℝ} (hl : ∀ q ∈ l, q.1.im < 0)
    (hi : Integrable fun x : ℝ => Γ x)
    (h : ∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε)
    {p : ℂ} (hp : 0 < p.im) :
    Integrable (fun x : ℝ => ((p.im : ℂ) / (x - p)) • Γ x) ∧
    ‖(∫ x : ℝ, ((p.im : ℂ) / (x - p)) • Γ x) -
      ruleSum l (fun z => ((p.im : ℂ) / (z - p)) • Γ z)‖ ≤ ε := by
  have hxp : ∀ x : ℝ, (x : ℂ) - p ≠ 0 := fun x => sub_ne_zero.mpr (ne_of_im hp (by simp))
  have hi1 : Integrable (fun x : ℝ => ((p.im : ℂ) / (x - p)) • Γ x) := by
    refine hi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun x => norm_cauchy_le hp (by simp))
    exact (Continuous.div continuous_const (by fun_prop) hxp).aestronglyMeasurable
  refine ⟨hi1, ?_⟩
  have hi2 : ∀ T : ℝ, 0 ≤ T → Integrable (fun x : ℝ => ((p.im : ℂ) / (x - p) *
      exp (-(I * T * (x - p)))) • Γ x) := by
    intro T hT
    refine hi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun x => ?_)
    · exact ((Continuous.div continuous_const (by fun_prop) hxp).mul
        (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul]
      have h1 : Real.exp (-(T * p.im)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : 0 ≤ T * p.im := by positivity
        linarith)
      exact (mul_le_mul (norm_cauchy_le hp (by simp)) ((norm_exp_cut hT (by simp)).trans h1)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have key : ∀ T : ℝ, 0 ≤ T → ‖(∫ x : ℝ, ((p.im : ℂ) / (x - p)) • Γ x) -
      ruleSum l (fun z => ((p.im : ℂ) / (z - p)) • Γ z)‖ ≤
      ε + Real.exp (-(T * p.im)) * ((∫ x : ℝ, ‖Γ x‖) + mass Γ l) := by
    intro T hT
    have h1 := h _ (cutKer_adm hp hT)
    have hb : ∀ z : ℂ, z.im ≤ 0 → ‖(p.im : ℂ) / (z - p) * exp (-(I * T * (z - p)))‖ ≤
        Real.exp (-(T * p.im)) := fun z hz => by
      rw [norm_mul]
      calc _ ≤ 1 * Real.exp (-(T * p.im)) :=
            mul_le_mul (norm_cauchy_le hp hz) (norm_exp_cut hT hz) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have e1 : ∫ x : ℝ, cutKer p T x • Γ x = (∫ x : ℝ, ((p.im : ℂ) / (x - p)) • Γ x) -
        ∫ x : ℝ, ((p.im : ℂ) / (x - p) * exp (-(I * T * (x - p)))) • Γ x := by
      rw [← integral_sub hi1 (hi2 T hT)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show cutKer p T x • Γ x = _
      rw [cutKer_eq (ne_of_im hp (by simp)), sub_smul]
    have e2 : ruleSum l (fun z => cutKer p T z • Γ z) =
        ruleSum l (fun z => ((p.im : ℂ) / (z - p)) • Γ z) -
        ruleSum l (fun z => ((p.im : ℂ) / (z - p) * exp (-(I * T * (z - p)))) • Γ z) := by
      rw [← ruleSum_sub']
      unfold ruleSum
      refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
      beta_reduce
      rw [cutKer_eq (ne_of_im hp (hl q hq).le), sub_smul]
    have h2 : ‖∫ x : ℝ, ((p.im : ℂ) / (x - p) * exp (-(I * T * (x - p)))) • Γ x‖ ≤
        Real.exp (-(T * p.im)) * ∫ x : ℝ, ‖Γ x‖ := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (Eventually.of_forall fun x => ?_)
      rw [norm_smul]; gcongr; exact hb x (by simp)
    have h3 := norm_ruleSum_le (Γ := Γ) (l := l)
      (f := fun z => (p.im : ℂ) / (z - p) * exp (-(I * T * (z - p)))) fun q hq =>
        hb q.1 (hl q hq).le
    rw [e1, e2] at h1
    have e3 : ∀ A B D F : ℂ, A - B = ((A - D) - (B - F)) + (D - F) := fun A B D F => by ring
    rw [e3 _ _ (∫ x : ℝ, ((p.im : ℂ) / (x - p) * exp (-(I * T * (x - p)))) • Γ x)
      (ruleSum l (fun z => ((p.im : ℂ) / (z - p) * exp (-(I * T * (z - p)))) • Γ z))]
    refine (norm_add_le _ _).trans (add_le_add h1 ((norm_sub_le _ _).trans ?_))
    rw [mul_add]; exact add_le_add h2 h3
  have ht : Tendsto (fun T : ℝ => ε + Real.exp (-(T * p.im)) * ((∫ x : ℝ, ‖Γ x‖) + mass Γ l))
      atTop (𝓝 (ε + 0 * ((∫ x : ℝ, ‖Γ x‖) + mass Γ l))) := by
    refine Tendsto.const_add _ (Tendsto.mul_const _ ?_)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hp)
  rw [zero_mul, add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 0] with T hT using key T hT

open Classical in
/-- The simple fractions of a rule: nodes with vanishing density are dropped and the others are
    moved down by `η`. -/
noncomputable def poles (Γ : ℂ → ℂ) (η : ℝ) (l : List (ℂ × ℂ)) : List (ℂ × ℂ) :=
  (l.filter fun q => Γ q.1 ≠ 0).map fun q => (q.1 - η * I, q.2 * Γ q.1)

lemma poles_length (η : ℝ) (l : List (ℂ × ℂ)) : (poles Γ η l).length ≤ l.length := by
  rw [poles, List.length_map]; exact List.length_filter_le _ _

lemma mem_poles {η : ℝ} {l : List (ℂ × ℂ)} {t : ℂ × ℂ} (h : t ∈ poles Γ η l) :
    ∃ q ∈ l, Γ q.1 ≠ 0 ∧ t.1 = q.1 - η * I := by
  classical
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hq
  exact ⟨q, h1, by simpa using h2, rfl⟩

lemma frac_poles (η : ℝ) (l : List (ℂ × ℂ)) (ω : ℝ) :
    (η : ℂ) * frac (poles Γ η l) ω =
      ruleSum l (fun z => ((η : ℂ) / (z - (ω + η * I))) • Γ z) := by
  classical
  induction l with
  | nil => simp [poles, frac, ruleSum]
  | cons q l ih =>
    have e : ruleSum (q :: l) (fun z => ((η : ℂ) / (z - (ω + η * I))) • Γ z) =
        q.2 * ((η : ℂ) / (q.1 - (ω + η * I)) * Γ q.1) +
        ruleSum l (fun z => ((η : ℂ) / (z - (ω + η * I))) • Γ z) := by simp [ruleSum]
    rw [e, ← ih]
    by_cases h : Γ q.1 = 0
    · have : poles Γ η (q :: l) = poles Γ η l := by simp [poles, h]
      rw [this, h]; ring
    · have : poles Γ η (q :: l) = (q.1 - η * I, q.2 * Γ q.1) :: poles Γ η l := by simp [poles, h]
      rw [this]
      have e2 : frac ((q.1 - η * I, q.2 * Γ q.1) :: poles Γ η l) ω =
          q.2 * Γ q.1 / (q.1 - η * I - ω) + frac (poles Γ η l) ω := by simp [frac]
      rw [e2, show q.1 - (ω + η * I) = q.1 - η * I - ω by ring]
      ring

/-- The simple fractions reproduce the Poisson integral, uniformly on the axis. -/
lemma frac_im_sub_le {l : List (ℂ × ℂ)} {ε η : ℝ} (hl : ∀ q ∈ l, q.1.im < 0) (hη : 0 < η)
    {g : ℝ → ℝ} (hg : ∀ x : ℝ, Γ x = g x) (hi : Integrable fun x : ℝ => Γ x)
    (h : ∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε) (ω : ℝ) :
    |(frac (poles Γ η l) ω).im - ∫ x, poi η (x - ω) * g x| ≤ ε / η := by
  have hp : ((ω : ℂ) + η * I).im = η := by simp
  obtain ⟨h1, h2⟩ := cauchy_rule hl hi h (p := (ω : ℂ) + η * I) (by rw [hp]; exact hη)
  rw [hp] at h1 h2
  rw [← frac_poles η] at h2
  have h3 : (∫ x : ℝ, ((η : ℂ) / (x - (ω + η * I))) • Γ x).im =
      η * ∫ x, poi η (x - ω) * g x := by
    have := integral_im h1
    rw [← integral_const_mul]
    refine Eq.trans this.symm (integral_congr_ae (Eventually.of_forall fun x => ?_))
    show (((η : ℂ) / (x - (ω + η * I))) • Γ x).im = η * (poi η (x - ω) * g x)
    rw [hg, smul_eq_mul, im_mul_ofReal, div_im, poi]
    have : normSq ((x : ℂ) - (ω + η * I)) = (x - ω) ^ 2 + η ^ 2 := by
      rw [normSq_apply]; simp; ring
    rw [this]; simp; ring
  have h4 := (abs_im_le_norm _).trans h2
  rw [sub_im, h3, im_ofReal_mul, ← mul_sub, abs_mul, abs_of_pos hη, abs_sub_comm] at h4
  rw [le_div_iff₀ hη]; linarith

end ImpurityComplexity.Sectorial
