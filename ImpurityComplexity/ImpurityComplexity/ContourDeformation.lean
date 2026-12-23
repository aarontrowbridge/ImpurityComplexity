import ImpurityComplexity.SectorialBath
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# From the real axis to the rays

On each component of `ℝ ∖ S` the integrand has a primitive on the convex sector above and below the
component. So the integral over the axis equals the integral over the deformed contour, up to short
vertical edges near the singular points and far out.
-/

namespace ImpurityComplexity.Sectorial

open Complex Finset Metric CircleRule MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {Γ : ℂ → E} {S : Finset ℝ} {σ C r a : ℝ}

/-- A holomorphic function on an open convex set has a primitive. -/
lemma exists_primitive {U : Set ℂ} (hU : Convex ℝ U) (ho : IsOpen U) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f U) : ∃ Φ : ℂ → E, ∀ z ∈ U, HasDerivAt Φ (f z) z := by
  let L : E →L[ℂ] (ℂ →L[ℂ] E) := (ContinuousLinearMap.lsmul ℂ ℂ).flip
  have hL : ∀ v w, L v w = w • v := fun v w => rfl
  have hω : ∀ z ∈ U, HasFDerivAt (𝕜 := ℝ) (fun z => L (f z))
      ((L.restrictScalars ℝ).comp ((fderiv ℂ f z).restrictScalars ℝ)) z := fun z hz =>
    (L.restrictScalars ℝ).hasFDerivAt.comp z
      ((hf.differentiableAt (ho.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ)
  obtain ⟨Φ, hΦ⟩ := hU.exists_forall_hasFDerivAt_of_fderiv_symmetric (𝕜 := ℂ)
    (ω := fun z => L (f z)) ho (fun z hz => (hω z hz).differentiableAt.differentiableWithinAt)
    (fun z hz x y => by
      rw [(hω z hz).fderiv]
      show y • (fderiv ℂ f z) x = x • (fderiv ℂ f z) y
      have h1 : ∀ x : ℂ, (fderiv ℂ f z) x = x • (fderiv ℂ f z) 1 := fun x => by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [h1 x, h1 y, smul_smul, smul_smul, mul_comm])
  refine ⟨Φ, fun z hz => ?_⟩
  have := (hΦ z hz).hasDerivAt
  simpa [hL] using this

/-- Bound of the density at distance `ρ`. -/
noncomputable def maj (C r a ρ : ℝ) : ℝ := if ρ ≤ 1 then C * ρ ^ (r - 1) else C * ρ ^ (-1 - a)

omit [CompleteSpace E] in
lemma IsSectorial.norm_le_maj (G : IsSectorial Γ S σ C r a) {z : ℂ} (h : z ∈ dom S σ) :
    ‖Γ z‖ ≤ maj C r a (dS S z.re) := by
  unfold maj
  split_ifs with h1
  · exact G.near z h h1
  · exact G.far z h (le_of_not_ge h1)

omit [CompleteSpace E] in
lemma IsSectorial.norm_smul_le (G : IsSectorial Γ S σ C r a) {F : ℂ → ℂ} (hF : Adm F) {z : ℂ}
    (h : z ∈ dom S σ) (hz : z.im ≤ 0) : ‖F z • Γ z‖ ≤ 2 * maj C r a (dS S z.re) := by
  rw [norm_smul]
  exact mul_le_mul (hF.bound z (dom_sub G.zero_mem G.σ_pos G.σ_le h).le hz) (G.norm_le_maj h)
    (norm_nonneg _) zero_le_two

/-- A point at height `-y` below the axis. -/
lemma vert_mem (hσ : 0 < σ) {x y ρ : ℝ} (hρ : 0 < ρ) (hd : dS S x = ρ) (hy0 : 0 ≤ y)
    (hy : y ≤ σ / 2 * ρ) : ((x : ℂ) - y * I) ∈ dom S σ := by
  show |((x : ℂ) - y * I).im| < σ * dS S ((x : ℂ) - y * I).re
  have h1 : ((x : ℂ) - y * I).im = -y := by simp
  have h2 : ((x : ℂ) - y * I).re = x := by simp
  rw [h1, h2, hd, abs_neg, abs_of_nonneg hy0]
  have : 0 < σ * ρ := by positivity
  linarith

omit [CompleteSpace E] in
/-- The vertical edge at distance `ρ`. -/
lemma vertical_edge (G : IsSectorial Γ S σ C r a) {F : ℂ → ℂ} (hF : Adm F) {U : Set ℂ}
    {Φ : ℂ → E} (hΦ : ∀ z ∈ U, HasDerivAt Φ (F z • Γ z) z) {s e ρ : ℝ} (hρ : 0 < ρ)
    (hd : dS S (s + e * ρ) = ρ)
    (hU : ∀ y, 0 ≤ y → y ≤ σ / 2 * ρ → (((s + e * ρ : ℝ) : ℂ) - y * I) ∈ U) :
    ‖Φ ((s + e * ρ : ℝ) : ℂ) - Φ (ray s e σ ρ)‖ ≤ σ * ρ * maj C r a ρ := by
  have hσ := G.σ_pos
  let g : ℝ → E := fun y => Φ (((s + e * ρ : ℝ) : ℂ) - y * I)
  have hg : ∀ y ∈ Set.Icc 0 (σ / 2 * ρ), HasDerivWithinAt g
      ((-I) • (F (((s + e * ρ : ℝ) : ℂ) - y * I) • Γ (((s + e * ρ : ℝ) : ℂ) - y * I)))
      (Set.Icc 0 (σ / 2 * ρ)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => ((s + e * ρ : ℝ) : ℂ) - y * I) (-I) y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_sub ((s + e * ρ : ℝ) : ℂ)
    have h2 := hΦ _ (hU y hy.1 hy.2)
    have h3 : HasDerivAt g _ y := HasDerivAt.scomp y h2 h1
    exact h3.hasDerivWithinAt
  have hb : ∀ y ∈ Set.Icc 0 (σ / 2 * ρ),
      ‖(-I) • (F (((s + e * ρ : ℝ) : ℂ) - y * I) • Γ (((s + e * ρ : ℝ) : ℂ) - y * I))‖ ≤
        2 * maj C r a ρ := by
    intro y hy
    rw [norm_smul, norm_neg, norm_I, one_mul]
    have := G.norm_smul_le hF (vert_mem hσ hρ hd hy.1 hy.2) (by simp [hy.1])
    rwa [show (((s + e * ρ : ℝ) : ℂ) - y * I).re = s + e * ρ by simp, hd] at this
  have h0 : (0 : ℝ) ≤ σ / 2 * ρ := by positivity
  have h := (convex_Icc (0 : ℝ) (σ / 2 * ρ)).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    (Set.right_mem_Icc.mpr h0) (Set.left_mem_Icc.mpr h0)
  have e1 : g 0 = Φ ((s + e * ρ : ℝ) : ℂ) := by simp [g]
  have e2 : g (σ / 2 * ρ) = Φ (ray s e σ ρ) := by
    simp only [g]; congr 1
    apply Complex.ext <;> simp [ray, dir]
  rw [e1, e2, zero_sub, norm_neg, Real.norm_of_nonneg h0] at h
  linarith

/-- Rescale the weights of a rule. -/
noncomputable def scale (c : ℂ) (l : List (ℂ × ℂ)) : List (ℂ × ℂ) := l.map fun p => (p.1, c * p.2)

omit [CompleteSpace E] in
lemma ruleSum_scale (c : ℂ) (l : List (ℂ × ℂ)) (f : ℂ → E) :
    ruleSum (scale c l) f = c • ruleSum l f := by
  induction l with
  | nil => simp [scale, ruleSum]
  | cons p l ih =>
    simp only [scale, ruleSum, List.map_cons, List.sum_cons, smul_add, mul_smul] at ih ⊢
    rw [ih]

omit [NormedSpace ℂ E] [CompleteSpace E] in
lemma mass_scale {c : ℂ} (hc : ‖c‖ = 1) (l : List (ℂ × ℂ)) : mass Γ (scale c l) = mass Γ l := by
  simp [mass, scale, Function.comp_def, hc]

lemma GoodNodes.scale {R : ℝ} {l : List (ℂ × ℂ)} (h : GoodNodes S σ R l) (c : ℂ) :
    GoodNodes S σ R (scale c l) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact h q hq

lemma maj_nonneg (hC : 0 ≤ C) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ maj C r a ρ := by
  unfold maj; split_ifs <;> positivity

omit [CompleteSpace E] in
/-- The density is integrable up to a singular point. -/
lemma integrableOn_near (G : IsSectorial Γ S σ C r a) {F : ℂ → ℂ} (hF : Adm F) {s e ℓ : ℝ}
    (hℓ : 0 < ℓ) (hd : ∀ ρ ∈ Set.Icc 0 ℓ, dS S (s + e * ρ) = ρ) :
    IntervalIntegrable (fun ρ : ℝ => F ((s + e * ρ : ℝ) : ℂ) • Γ ((s + e * ρ : ℝ) : ℂ))
      volume 0 ℓ := by
  have hσ := G.σ_pos
  have hdom : ∀ ρ ∈ Set.Ioc 0 ℓ, ((s + e * ρ : ℝ) : ℂ) ∈ dom S σ := fun ρ hρ => by
    simpa using vert_mem (y := 0) hσ hρ.1 (hd ρ ⟨hρ.1.le, hρ.2⟩) le_rfl
      (by have := hρ.1; positivity)
  have hC := G.C_nonneg (hdom ℓ ⟨hℓ, le_rfl⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le]
  have hbd : IntegrableOn (fun ρ : ℝ => 2 * (C * ρ ^ (r - 1) + C)) (Set.Ioc 0 ℓ) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le]
    exact (((intervalIntegral.intervalIntegrable_rpow' (by linarith [G.r_pos])).const_mul C).add
      intervalIntegrable_const).const_mul 2
  refine Integrable.mono' hbd ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact (G.diff_smul hF).continuousOn.comp (by fun_prop) hdom
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun ρ hρ => ?_)
    have h1 := G.norm_smul_le hF (hdom ρ hρ) (by simp)
    rw [ofReal_re, hd ρ ⟨hρ.1.le, hρ.2⟩] at h1
    refine h1.trans ?_
    gcongr
    have h0 : 0 ≤ C * ρ ^ (r - 1) := by have := hρ.1; positivity
    unfold maj
    split_ifs with h2
    · linarith
    · have : ρ ^ (-1 - a) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h2) (by linarith [G.a_pos])
      nlinarith

omit [CompleteSpace E] in
/-- The end of the axis next to a singular point is short. -/
lemma norm_integral_near_le (G : IsSectorial Γ S σ C r a) {F : ℂ → ℂ} (hF : Adm F) {s e h : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hd : ∀ ρ ∈ Set.Icc 0 h, dS S (s + e * ρ) = ρ) :
    ‖∫ ρ in (0 : ℝ)..h, F ((s + e * ρ : ℝ) : ℂ) • Γ ((s + e * ρ : ℝ) : ℂ)‖ ≤
      2 * C / r * h ^ r := by
  have hσ := G.σ_pos
  have hr := G.r_pos
  have hi : IntervalIntegrable (fun ρ : ℝ => 2 * (C * ρ ^ (r - 1))) volume 0 h :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C).const_mul 2
  refine (intervalIntegral.norm_integral_le_of_norm_le hh.le
    (Filter.Eventually.of_forall fun ρ hρ => ?_) hi).trans_eq ?_
  · have hm : ((s + e * ρ : ℝ) : ℂ) ∈ dom S σ := by
      simpa using vert_mem (y := 0) hσ hρ.1 (hd ρ ⟨hρ.1.le, hρ.2⟩) le_rfl
        (by have := hρ.1; positivity)
    have h2 := G.norm_smul_le hF hm (by simp)
    rwa [ofReal_re, hd ρ ⟨hρ.1.le, hρ.2⟩, maj, ite_eq_left (hρ.2.trans h1)] at h2
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hr.ne']
    ring

/-- **Half a component.** The axis from `s` to `s + eℓ` against the ray, up to the vertical edge
    at distance `ℓ`. -/
theorem half_rule (G : IsSectorial Γ S σ C r a) {s e h ℓ : ℝ} (he : e = 1 ∨ e = -1) (hh : 0 < h)
    (h1 : h ≤ 1) (hhl : h ≤ ℓ) (hd : ∀ ρ ∈ Set.Icc 0 ℓ, dS S (s + e * ρ) = ρ) {N : ℕ}
    (hN : N ≠ 0) (J : ℕ) (hJ : ℓ ≤ h * (1 + σ / 48) ^ J) :
    ∃ l : List (ℂ × ℂ), l.length = J * N ∧ GoodNodes S σ (|s| + 2 * ℓ) l ∧ mass Γ l ≤ J * C ∧
      ∀ F, Adm F → ∀ (U : Set ℂ) (Φ : ℂ → E), (∀ z ∈ U, HasDerivAt Φ (F z • Γ z) z) →
        (∀ ρ ∈ Set.Ioc 0 ℓ, ∀ y, 0 ≤ y → y ≤ σ / 2 * ρ → (((s + e * ρ : ℝ) : ℂ) - y * I) ∈ U) →
        ‖(∫ ρ in (0 : ℝ)..ℓ, F ((s + e * ρ : ℝ) : ℂ) • Γ ((s + e * ρ : ℝ) : ℂ)) -
          (e : ℂ) • (Φ ((s + e * ℓ : ℝ) : ℂ) - Φ (ray s e σ ℓ)) -
          ruleSum l (fun z => F z • Γ z)‖ ≤
          2 * C / r * h ^ r + σ * C * h ^ r + J * (C * (1 / 2) ^ N) := by
  have hσ := G.σ_pos
  have he1 : |e| = 1 := by rcases he with rfl | rfl <;> simp
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hec : (e : ℂ) * e = 1 := by exact_mod_cast hee
  have hℓ : 0 < ℓ := hh.trans_le hhl
  obtain ⟨l, a1, a2, a3, a4⟩ := ray_rule G (s := s) he1 hh hhl
    (fun ρ hρ => hd ρ ⟨hh.le.trans hρ.1, hρ.2⟩) hN J hJ
  refine ⟨scale e l, by simp [scale, a1], a2.scale _, ?_, ?_⟩
  · rw [mass_scale]; · exact a3
    · rw [Complex.norm_real, Real.norm_eq_abs, he1]
  intro F hF U Φ hΦ hU
  set f : ℂ → E := fun z => F z • Γ z with hf
  have hUr : ∀ ρ ∈ Set.Ioc 0 ℓ, ray s e σ ρ ∈ U := fun ρ hρ => by
    have := hU ρ hρ (σ / 2 * ρ) (by have := hρ.1; positivity) le_rfl
    convert this using 1
    apply Complex.ext <;> simp [ray, dir]
  have hU0 : ∀ ρ ∈ Set.Ioc 0 ℓ, ((s + e * ρ : ℝ) : ℂ) ∈ U := fun ρ hρ => by
    simpa using hU ρ hρ 0 le_rfl (by have := hρ.1; positivity)
  have hsub : Set.uIcc h ℓ ⊆ Set.Ioc 0 ℓ := by
    rw [Set.uIcc_of_le hhl]; exact fun x hx => ⟨hh.trans_le hx.1, hx.2⟩
  have hdr : ∀ ρ ∈ Set.Ioc 0 ℓ, ((s + e * ρ : ℝ) : ℂ) ∈ dom S σ ∧ ray s e σ ρ ∈ dom S σ := by
    intro ρ hρ
    have hdρ := hd ρ ⟨hρ.1.le, hρ.2⟩
    have h0 : 0 ≤ σ / 2 * ρ := by have := hρ.1; positivity
    constructor
    · simpa using vert_mem (y := 0) hσ hρ.1 hdρ le_rfl h0
    · convert vert_mem hσ hρ.1 hdρ h0 le_rfl using 1
      apply Complex.ext <;> simp [ray, dir]
  have hfc := (G.diff_smul hF).continuousOn
  have hC := G.C_nonneg (hdr ℓ ⟨hℓ, le_rfl⟩).1
  -- the axis
  have i1 : ∫ ρ in h..ℓ, f ((s + e * ρ : ℝ) : ℂ) =
      (e : ℂ) • (Φ ((s + e * ℓ : ℝ) : ℂ) - Φ ((s + e * h : ℝ) : ℂ)) := by
    have hder : ∀ ρ ∈ Set.uIcc h ℓ, HasDerivAt (fun ρ : ℝ => (e : ℂ) • Φ ((s + e * ρ : ℝ) : ℂ))
        (f ((s + e * ρ : ℝ) : ℂ)) ρ := by
      intro ρ hρ
      have h2 : HasDerivAt (fun ρ : ℝ => ((s + e * ρ : ℝ) : ℂ)) (e : ℂ) ρ := by
        have := (((hasDerivAt_id ρ).const_mul e).const_add s).ofReal_comp
        simpa using this
      refine (((hΦ _ (hU0 ρ (hsub hρ))).scomp ρ h2).const_smul (e : ℂ)).congr_deriv ?_
      rw [smul_smul, hec, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder, smul_sub]
    exact (hfc.comp (by fun_prop) fun x hx => (hdr x (hsub hx)).1).intervalIntegrable
  -- the ray
  have i2 : ∫ ρ in h..ℓ, dir e σ • f (ray s e σ ρ) = Φ (ray s e σ ℓ) - Φ (ray s e σ h) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun ρ => Φ (ray s e σ ρ)) (fun ρ hρ => ?_) ?_
    · exact (hΦ _ (hUr ρ (hsub hρ))).scomp ρ (hasDerivAt_ray s e σ ρ)
    · exact (continuousOn_const.smul (hfc.comp (by unfold ray; fun_prop)
        fun x hx => (hdr x (hsub hx)).2)).intervalIntegrable
  have i0 := integrableOn_near G hF hℓ hd
  have i3 := intervalIntegral.integral_add_adjacent_intervals
    (i0.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le hℓ.le]; exact ⟨hh.le, hhl⟩)))
    (i0.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le hℓ.le]; exact ⟨hh.le, hhl⟩)))
  have b1 := norm_integral_near_le G hF hh h1 fun ρ hρ => hd ρ ⟨hρ.1, hρ.2.trans hhl⟩
  have b2 := vertical_edge G hF hΦ hh (hd h ⟨hh.le, hhl⟩) (hU h ⟨hh, hhl⟩)
  have b3 := a4 F hF
  rw [i2] at b3
  have hmaj : σ * h * maj C r a h = σ * C * h ^ r := by
    rw [maj, ite_eq_left h1, show σ * h * (C * h ^ (r - 1)) = σ * C * (h ^ (r - 1) * h) by ring,
      ← Real.rpow_add_one hh.ne', sub_add_cancel]
  rw [hmaj] at b2
  rw [← i3, ruleSum_scale]
  have e3 : ∀ A P Q R T X : E, A + (e : ℂ) • (P - Q) - (e : ℂ) • (P - R) - (e : ℂ) • X =
      A - (e : ℂ) • (Q - T) + (e : ℂ) • ((R - T) - X) := by
    intro A P Q R T X; simp only [smul_sub]; abel
  rw [i1, e3 _ _ _ _ (Φ (ray s e σ h))]
  have hen : ‖(e : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, he1]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 ?_)) ?_)
  · rw [norm_smul, hen, one_mul]; exact b2
  · rw [norm_smul, hen, one_mul]; exact b3

end ImpurityComplexity.Sectorial
