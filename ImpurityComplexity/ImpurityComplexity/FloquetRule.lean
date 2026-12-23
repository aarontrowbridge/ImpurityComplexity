import ImpurityComplexity.AxisRule
import ImpurityComplexity.AnalyticSectorial

/-!
# Periodically driven bands: one quadrature for all times

`rule`: on each component `(x, y)` of `[min S, max S] ∖ S` the contour is moved into one half of
the diamond `|Im k| < σ min(Re k - x, y - Re k)`, the half chosen per component, and covered by
geometric panels with the circle rule. `O(log² (1/ε)/σ)` nodes serve every integrand that is
holomorphic on the diamonds and bounded as in Definition 1 on the chosen halves.
`quadrature` is Proposition 3(c): for a band `ε_k(s) = ε̄_k + ε̃_k(s)` the integrands
`g_u(ε_k(0)) e^{-i(Φ_k(s) - Φ_k(s'))} Γ(k)` qualify at the opening `σ/(1 + 2πσD)`, so
`O((1 + D) log² (1/ε))` nodes suffice, uniformly in `0 ≤ s' ≤ s ≤ t` and `0 ≤ u ≤ β`.
-/

namespace ImpurityComplexity.Floquet

open Complex Finset Metric MeasureTheory Sectorial AnalyticSectorial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Distance to the ends of `(x, y)`. -/
noncomputable def md (x y t : ℝ) : ℝ := min (t - x) (y - t)

/-- The diamond `|Im z| < σ md(Re z)` over `(x, y)`. -/
def dia (x y σ : ℝ) : Set ℂ := {z | |z.im| < σ * (z.re - x) ∧ |z.im| < σ * (y - z.re)}

/-- `f` is holomorphic on the diamond and bounded as in Definition 1 on the half `w Im z ≤ 0`. -/
structure Half (x y σ C r a w : ℝ) (f : ℂ → E) : Prop where
  diff : DifferentiableOn ℂ f (dia x y σ)
  bound : ∀ z ∈ dia x y σ, w * z.im ≤ 0 → ‖f z‖ ≤ maj C r a (md x y z.re)

lemma md_lip (x y t t' : ℝ) : md x y t' - |t - t'| ≤ md x y t := by
  have h1 := neg_abs_le (t - t')
  have h2 := le_abs_self (t - t')
  have h3 := min_le_left (t' - x) (y - t')
  have h4 := min_le_right (t' - x) (y - t')
  unfold md at *
  exact le_min (by linarith) (by linarith)

lemma mem_dia {x y σ : ℝ} (hσ : 0 < σ) {z : ℂ} : z ∈ dia x y σ ↔ |z.im| < σ * md x y z.re := by
  rw [md, mul_min_of_nonneg _ _ hσ.le, lt_min_iff]; rfl

lemma dia_open (x y σ : ℝ) : IsOpen (dia x y σ) := by
  have h1 : IsOpen {z : ℂ | |z.im| < σ * (z.re - x)} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {z : ℂ | |z.im| < σ * (y - z.re)} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

lemma dia_convex (x y σ : ℝ) : Convex ℝ (dia x y σ) := by
  have e : dia x y σ = hp (-σ) 1 (-σ * x) ∩ hp (-σ) (-1) (-σ * x) ∩
      (hp σ 1 (σ * y) ∩ hp σ (-1) (σ * y)) := by
    ext z
    simp only [dia, hp, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [e]
  exact ((hp_convex _ _ _).inter (hp_convex _ _ _)).inter
    ((hp_convex _ _ _).inter (hp_convex _ _ _))

lemma real_mem_dia {x y σ t : ℝ} (hσ : 0 < σ) (h1 : x < t) (h2 : t < y) : (t : ℂ) ∈ dia x y σ := by
  simp only [dia, Set.mem_ofPred_eq, ofReal_im, ofReal_re, abs_zero]
  exact ⟨by nlinarith, by nlinarith⟩

lemma ray_mem_dia {x y σ s e ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hd : md x y (s + e * ρ) = ρ) :
    ray s e σ ρ ∈ dia x y σ := by
  rw [mem_dia hσ, ray_re, ray_im, hd, abs_neg, abs_of_pos (by positivity)]
  nlinarith

/-- The discs of the circle rule lie in the diamond, strictly below the axis. -/
lemma ball_dia {x y σ s e ρ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hρ : 0 < ρ)
    (hd : md x y (s + e * ρ) = ρ) {z : ℂ} (hz : z ∈ closedBall (ray s e σ ρ) (2 * (σ * ρ / 16))) :
    z ∈ dia x y σ ∧ z.im < 0 ∧ 7 / 8 * ρ ≤ md x y z.re := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 := (abs_re_le_norm _).trans hz
  have h2 := (abs_im_le_norm _).trans hz
  rw [sub_re, ray_re] at h1
  rw [sub_im, ray_im] at h2
  have h3 := md_lip x y z.re (s + e * ρ)
  rw [hd] at h3
  have hσρ : 0 < σ * ρ := by positivity
  have hσρ' : σ * ρ ≤ ρ := by nlinarith
  obtain ⟨h4, h5⟩ := abs_le.mp h2
  have h6 : 7 / 8 * ρ ≤ md x y z.re := by linarith
  refine ⟨?_, by linarith, h6⟩
  rw [mem_dia hσ]
  have : σ * (7 / 8 * ρ) ≤ σ * md x y z.re := by gcongr
  rw [abs_lt]; constructor <;> nlinarith

lemma maj_mul_le {C r a ρ : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (ha : 0 < a) (hρ : 0 < ρ) :
    maj C r a ρ * ρ ≤ C := by
  unfold maj
  split_ifs with h1
  · calc C * ρ ^ (r - 1) * ρ = C * ρ ^ r := by
          rw [mul_assoc, ← Real.rpow_add_one hρ.ne']; ring_nf
      _ ≤ C * 1 := by gcongr; exact Real.rpow_le_one hρ.le h1 hr.le
      _ = C := mul_one C
  · calc C * ρ ^ (-1 - a) * ρ = C * ρ ^ (-a) := by
          rw [mul_assoc, ← Real.rpow_add_one hρ.ne']; ring_nf
      _ ≤ C * 1 := by
          gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h1) (by linarith)
      _ = C := mul_one C

lemma maj_mono {C C' r a ρ : ℝ} (h : C ≤ C') (hρ : 0 ≤ ρ) : maj C r a ρ ≤ maj C' r a ρ := by
  unfold maj; split_ifs <;> gcongr

lemma maj_mul (B C r a ρ : ℝ) : maj (B * C) r a ρ = B * maj C r a ρ := by
  unfold maj; split_ifs <;> ring

lemma maj_le_add {C r a ρ : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hρ : 0 < ρ) :
    maj C r a ρ ≤ C * ρ ^ (r - 1) + C := by
  have h0 : 0 ≤ C * ρ ^ (r - 1) := by positivity
  unfold maj
  split_ifs with h2
  · linarith
  · have : ρ ^ (-1 - a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h2) (by linarith)
    nlinarith

variable [CompleteSpace E]

/-- **One panel.** The circle rule on the segment from `ray s e σ ρ` to `ray s e σ ρ'`. -/
lemma seg_panel {x y σ C r a s e ρ ρ' : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C) (hr : 0 < r)
    (ha : 0 < a) (he : |e| = 1) (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ') (hq : ρ' ≤ (1 + σ / 48) * ρ)
    (hd : md x y (s + e * ρ) = ρ) {N : ℕ} (hN : N ≠ 0) :
    ∃ l : List (ℂ × ℂ), l.length = N ∧ (∀ p ∈ l, p.1 ∈ dia x y σ ∧ p.1.im < 0) ∧
      ∀ f : ℂ → E, Half x y σ C r a 1 f → mass f l ≤ σ * C ∧
        ‖seg f (ray s e σ ρ) (ray s e σ ρ') - ruleSum l f‖ ≤ σ * C * (1 / 2) ^ N := by
  have hqc : ‖ray s e σ ρ' - ray s e σ ρ‖ ≤ σ * ρ / 32 := by
    have : ray s e σ ρ' - ray s e σ ρ = dir e σ * ((ρ' - ρ : ℝ) : ℂ) := by
      simp only [ray]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc _ ≤ 3 / 2 * (σ / 48 * ρ) := by
          gcongr
          · exact norm_dir_le he hσ hσ1
          · linarith
      _ = σ * ρ / 32 := by ring
  have hrad : 0 < σ * ρ / 16 := by positivity
  obtain ⟨l, h1, h2, h3⟩ := seg_rule (E := E) hrad (hqc.trans (by linarith)) hN
  have hball := fun z (hz : z ∈ closedBall (ray s e σ ρ) (2 * (σ * ρ / 16))) =>
    ball_dia (x := x) (y := y) hσ hσ1 hρ hd hz
  refine ⟨l, h1, fun p hp => ⟨(hball _ (h2 p hp)).1, (hball _ (h2 p hp)).2.1⟩, fun f hf => ?_⟩
  have hB : ∀ z ∈ closedBall (ray s e σ ρ) (2 * (σ * ρ / 16)), ‖f z‖ ≤ 8 / 7 * C / ρ := by
    intro z hz
    obtain ⟨b1, b2, b3⟩ := hball z hz
    have b4 := hf.bound z b1 (by linarith)
    have hm : 0 < md x y z.re := by linarith
    have b5 : ‖f z‖ * md x y z.re ≤ C :=
      (mul_le_mul_of_nonneg_right b4 hm.le).trans (maj_mul_le hC hr ha hm)
    have b6 : ‖f z‖ * (7 / 8 * ρ) ≤ C :=
      (mul_le_mul_of_nonneg_left b3 (norm_nonneg _)).trans b5
    rw [le_div_iff₀ hρ]; linarith
  obtain ⟨m1, m2⟩ := h3 f _ hB
  have hσC : 0 ≤ σ * C := by positivity
  refine ⟨m1.trans ?_, (m2 (hf.diff.mono fun z hz => (hball z hz).1)).trans ?_⟩
  · calc 2 * ‖ray s e σ ρ' - ray s e σ ρ‖ * (8 / 7 * C / ρ)
        ≤ 2 * (σ * ρ / 32) * (8 / 7 * C / ρ) := by gcongr
      _ = σ * C / 14 := by field_simp; ring
      _ ≤ σ * C := by linarith
  · have h4 : (0 : ℝ) ≤ σ * C * (1 / 2) ^ N := by positivity
    calc 6 * (8 / 7 * C / ρ) * (1 / 2) ^ N * ‖ray s e σ ρ' - ray s e σ ρ‖
        ≤ 6 * (8 / 7 * C / ρ) * (1 / 2) ^ N * (σ * ρ / 32) := by gcongr
      _ = 3 / 14 * (σ * C * (1 / 2) ^ N) := by field_simp; ring
      _ ≤ σ * C * (1 / 2) ^ N := by linarith

/-- Ends of the geometric panels. -/
noncomputable def gp (σ h ℓ : ℝ) (j : ℕ) : ℝ := min (h * (1 + σ / 48) ^ j) ℓ

lemma gp_zero {σ h ℓ : ℝ} (hhl : h ≤ ℓ) : gp σ h ℓ 0 = h := by simp [gp, hhl]

lemma gp_eq {σ h ℓ : ℝ} {J : ℕ} (hJ : ℓ ≤ h * (1 + σ / 48) ^ J) : gp σ h ℓ J = ℓ :=
  min_eq_right hJ

lemma gp_mem {σ h ℓ : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hhl : h ≤ ℓ) (j : ℕ) :
    gp σ h ℓ j ∈ Set.Icc h ℓ :=
  ⟨le_min (le_mul_of_one_le_right hh.le (one_le_pow₀ (by linarith))) hhl, min_le_right _ _⟩

lemma gp_le_succ {σ h ℓ : ℝ} (hσ : 0 < σ) (hh : 0 < h) (j : ℕ) :
    gp σ h ℓ j ≤ gp σ h ℓ (j + 1) :=
  min_le_min_right _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
    hh.le)

lemma gp_succ_le {σ h ℓ : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hhl : h ≤ ℓ) (j : ℕ) :
    gp σ h ℓ (j + 1) ≤ (1 + σ / 48) * gp σ h ℓ j := by
  simp only [gp]
  rcases le_total (h * (1 + σ / 48) ^ j) ℓ with h1 | h1
  · rw [min_eq_left h1]; refine (min_le_left _ _).trans_eq ?_; rw [pow_succ]; ring
  · rw [min_eq_right h1]; refine (min_le_right _ _).trans ?_
    nlinarith [hh.trans_le hhl]

/-- **Geometric panels on a ray.** -/
lemma ray_panels {x y σ C r a s e h ℓ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C) (hr : 0 < r)
    (ha : 0 < a) (he : |e| = 1) (hh : 0 < h) (hhl : h ≤ ℓ)
    (hd : ∀ ρ ∈ Set.Icc h ℓ, md x y (s + e * ρ) = ρ) {N : ℕ} (hN : N ≠ 0) (J : ℕ) :
    ∃ l : List (ℂ × ℂ), l.length = J * N ∧ (∀ p ∈ l, p.1 ∈ dia x y σ ∧ p.1.im < 0) ∧
      ∀ f : ℂ → E, Half x y σ C r a 1 f → mass f l ≤ J * (σ * C) ∧
        ‖(∑ j ∈ range J, seg f (ray s e σ (gp σ h ℓ j)) (ray s e σ (gp σ h ℓ (j + 1)))) -
          ruleSum l f‖ ≤ J * (σ * C * (1 / 2) ^ N) := by
  induction J with
  | zero => exact ⟨[], by simp, by simp, fun f _ => by simp [mass, ruleSum]⟩
  | succ j ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    have hm := gp_mem hσ hh hhl j
    obtain ⟨l', h1', h2', h3'⟩ := seg_panel (x := x) (y := y) (s := s) (E := E) hσ hσ1 hC hr ha he
      (hh.trans_le hm.1) (gp_le_succ hσ hh j) (gp_succ_le hσ hh hhl j) (hd _ hm) hN
    refine ⟨l ++ l', by rw [List.length_append, h1, h1']; ring, fun p hp => ?_, fun f hf => ?_⟩
    · rcases List.mem_append.mp hp with hp | hp
      · exact h2 p hp
      · exact h2' p hp
    obtain ⟨a1, a2⟩ := h3 f hf
    obtain ⟨b1, b2⟩ := h3' f hf
    refine ⟨by rw [mass_append]; push_cast; linarith, ?_⟩
    rw [Finset.sum_range_succ, ruleSum_append]
    have := norm_add_le_of_le a2 b2
    push_cast
    calc _ = _ := by congr 1; abel
      _ ≤ _ := this
      _ = _ := by ring


omit [CompleteSpace E] in
lemma Half.int_near {x y σ C r a w s e ℓ : ℝ} {f : ℂ → E} (hf : Half x y σ C r a w f)
    (hσ : 0 < σ) (hC : 0 ≤ C) (hr : 0 < r) (ha : 0 < a) (hℓ : 0 < ℓ)
    (hd : ∀ ρ ∈ Set.Icc 0 ℓ, md x y (s + e * ρ) = ρ) :
    IntervalIntegrable (fun ρ : ℝ => f ((s + e * ρ : ℝ) : ℂ)) volume 0 ℓ := by
  have hdom : ∀ ρ ∈ Set.Ioc 0 ℓ, ((s + e * ρ : ℝ) : ℂ) ∈ dia x y σ := fun ρ hρ => by
    rw [mem_dia hσ, ofReal_im, ofReal_re, hd ρ ⟨hρ.1.le, hρ.2⟩, abs_zero]
    exact mul_pos hσ hρ.1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le]
  have hbd : IntegrableOn (fun ρ : ℝ => C * ρ ^ (r - 1) + C) (Set.Ioc 0 ℓ) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le]
    exact ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C).add
      intervalIntegrable_const
  refine Integrable.mono' hbd ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact hf.diff.continuousOn.comp (by fun_prop) hdom
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun ρ hρ => ?_)
    have h1 := hf.bound _ (hdom ρ hρ) (by simp)
    rw [ofReal_re, hd ρ ⟨hρ.1.le, hρ.2⟩] at h1
    exact h1.trans (maj_le_add hC ha hρ.1)

omit [CompleteSpace E] in
lemma Half.norm_near {x y σ C r a w s e h : ℝ} {f : ℂ → E} (hf : Half x y σ C r a w f)
    (hσ : 0 < σ) (hr : 0 < r) (hh : 0 < h) (h1 : h ≤ 1)
    (hd : ∀ ρ ∈ Set.Icc 0 h, md x y (s + e * ρ) = ρ) :
    ‖∫ ρ in (0 : ℝ)..h, f ((s + e * ρ : ℝ) : ℂ)‖ ≤ C / r * h ^ r := by
  have hi : IntervalIntegrable (fun ρ : ℝ => C * ρ ^ (r - 1)) volume 0 h :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C
  refine (intervalIntegral.norm_integral_le_of_norm_le hh.le
    (Filter.Eventually.of_forall fun ρ hρ => ?_) hi).trans_eq ?_
  · have hm : ((s + e * ρ : ℝ) : ℂ) ∈ dia x y σ := by
      rw [mem_dia hσ, ofReal_im, ofReal_re, hd ρ ⟨hρ.1.le, hρ.2⟩, abs_zero]
      exact mul_pos hσ hρ.1
    have h2 := hf.bound _ hm (by simp)
    rwa [ofReal_re, hd ρ ⟨hρ.1.le, hρ.2⟩, maj, ite_eq_left (hρ.2.trans h1)] at h2
  · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hr.ne']
    ring

omit [CompleteSpace E] in
/-- The vertical edge at distance `h`. -/
lemma Half.norm_vert {x y σ C r a s e h : ℝ} {f : ℂ → E} (hf : Half x y σ C r a 1 f)
    (hσ : 0 < σ) (hC : 0 ≤ C) (hh : 0 < h) (h1 : h ≤ 1) (hd : md x y (s + e * h) = h) :
    ‖seg f ((s + e * h : ℝ) : ℂ) (ray s e σ h)‖ ≤ σ * C * h ^ r := by
  have hq : ray s e σ h - ((s + e * h : ℝ) : ℂ) = ((-(σ / 2 * h) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [ray_re, ray_im]
  have hσh : 0 < σ * h := mul_pos hσ hh
  have hB : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖f (((s + e * h : ℝ) : ℂ) +
      τ * (ray s e σ h - ((s + e * h : ℝ) : ℂ)))‖ ≤ C * h ^ (r - 1) := by
    intro τ hτ
    set z := ((s + e * h : ℝ) : ℂ) + τ * (ray s e σ h - ((s + e * h : ℝ) : ℂ)) with hz
    have hre : z.re = s + e * h := by rw [hz, hq]; simp
    have him : z.im = -(τ * (σ / 2 * h)) := by rw [hz, hq]; simp
    have hτ0 := hτ.1
    have hτ1 := hτ.2
    have hm : z ∈ dia x y σ := by
      rw [mem_dia hσ, hre, him, hd, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    have h2 := hf.bound z hm (by rw [him]; nlinarith)
    rwa [hre, hd, maj, ite_eq_left h1] at h2
  refine (norm_seg_le hB).trans ?_
  rw [hq, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity)]
  have h3 : 0 ≤ σ * C * h ^ r := by positivity
  calc σ / 2 * h * (C * h ^ (r - 1)) = σ / 2 * C * (h ^ (r - 1) * h) := by ring
    _ = σ / 2 * C * h ^ r := by rw [← Real.rpow_add_one hh.ne', sub_add_cancel]
    _ ≤ σ * C * h ^ r := by linarith

omit [NormedSpace ℂ E] [CompleteSpace E] in
lemma norm6 (a b c d e f : E) :
    ‖a + b + c - d + e - f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have h1 := norm_sub_le (a + b + c - d + e) f
  have h2 := norm_add_le (a + b + c - d) e
  have h3 := norm_sub_le (a + b + c) d
  have h4 := norm_add_le (a + b) c
  have h5 := norm_add_le a b
  linarith

/-- Error of one component. -/
noncomputable def errC (σ C r h : ℝ) (J N : ℕ) : ℝ :=
  C / r * h ^ r + σ * C * h ^ r + J * (σ * C * (1 / 2) ^ N)

/-- **One component, lower half.** -/
theorem comp_low {x y σ C r a h : ℝ} (hxy : x < y) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : 0 < a) (hh : 0 < h) (h1 : h ≤ 1) (hhl : h ≤ (y - x) / 2) {N : ℕ}
    (hN : N ≠ 0) (J : ℕ) (hJ : (y - x) / 2 ≤ h * (1 + σ / 48) ^ J) :
    ∃ l : List (ℂ × ℂ), l.length = 2 * (J * N) ∧ (∀ p ∈ l, p.1 ∈ dia x y σ ∧ p.1.im < 0) ∧
      ∀ f : ℂ → E, Half x y σ C r a 1 f → IntervalIntegrable (fun t : ℝ => f t) volume x y ∧
        mass f l ≤ 2 * (J * (σ * C)) ∧
        ‖(∫ t in x..y, f t) - ruleSum l f‖ ≤ 2 * errC σ C r h J N := by
  set ℓ := (y - x) / 2 with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef]; linarith
  have d1 : ∀ ρ ∈ Set.Icc 0 ℓ, md x y (x + 1 * ρ) = ρ := fun ρ hρ => by
    unfold md; rw [min_eq_left (by linarith [hρ.2])]; ring
  have d2 : ∀ ρ ∈ Set.Icc 0 ℓ, md x y (y + -1 * ρ) = ρ := fun ρ hρ => by
    unfold md; rw [min_eq_right (by linarith [hρ.2])]; ring
  obtain ⟨l1, a1, a2, a3⟩ := ray_panels (E := E) (x := x) (y := y) (s := x) (e := 1) hσ hσ1 hC hr
    ha (by simp) hh hhl (fun ρ hρ => d1 ρ ⟨hh.le.trans hρ.1, hρ.2⟩) hN J
  obtain ⟨l2, b1, b2, b3⟩ := ray_panels (E := E) (x := x) (y := y) (s := y) (e := -1) hσ hσ1 hC
    hr ha (by simp) hh hhl (fun ρ hρ => d2 ρ ⟨hh.le.trans hρ.1, hρ.2⟩) hN J
  refine ⟨l1 ++ scale (-1) l2, ?_, fun p hp => ?_, fun f hf => ?_⟩
  · rw [List.length_append, scale, List.length_map, a1, b1]; ring
  · rcases List.mem_append.mp hp with hp | hp
    · exact a2 p hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact b2 q hq
  obtain ⟨Φ, hΦ⟩ := exists_primitive (dia_convex x y σ) (dia_open x y σ) hf.diff
  have hfc := hf.diff.continuousOn
  have hseg : ∀ p q, p ∈ dia x y σ → q ∈ dia x y σ → seg f p q = Φ q - Φ p :=
    fun p q hp hq => seg_eq (dia_convex x y σ) hfc hΦ hp hq
  have hxh : x + h ≤ y - h := by linarith
  have mxh : ((x + h : ℝ) : ℂ) ∈ dia x y σ := real_mem_dia hσ (by linarith) (by linarith)
  have myh : ((y - h : ℝ) : ℂ) ∈ dia x y σ := real_mem_dia hσ (by linarith) (by linarith)
  have mL : ∀ j, ray x 1 σ (gp σ h ℓ j) ∈ dia x y σ := fun j => by
    have hm := gp_mem hσ hh hhl j
    exact ray_mem_dia hσ (hh.trans_le hm.1) (d1 _ ⟨hh.le.trans hm.1, hm.2⟩)
  have mR : ∀ j, ray y (-1) σ (gp σ h ℓ j) ∈ dia x y σ := fun j => by
    have hm := gp_mem hσ hh hhl j
    exact ray_mem_dia hσ (hh.trans_le hm.1) (d2 _ ⟨hh.le.trans hm.1, hm.2⟩)
  -- integrability
  have i1 := hf.int_near hσ hC hr ha hℓ d1
  have i2 := hf.int_near hσ hC hr ha hℓ d2
  have j1 : IntervalIntegrable (fun t : ℝ => f t) volume x (x + ℓ) := by
    have h2 := i1.comp_add_left (-x)
    simpa [add_comm] using h2
  have j2 : IntervalIntegrable (fun t : ℝ => f t) volume (x + ℓ) y := by
    have h2 := i2.comp_sub_left y
    have h3 : y - ℓ = x + ℓ := by rw [hℓdef]; ring
    have := h2.symm
    simpa [h3] using this
  have j := j1.trans j2
  have k1 : IntervalIntegrable (fun t : ℝ => f t) volume x (x + h) := j.mono_set (by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hxy.le]
    exact Set.Icc_subset_Icc le_rfl (by linarith))
  have k2 : IntervalIntegrable (fun t : ℝ => f t) volume (x + h) (y - h) := j.mono_set (by
    rw [Set.uIcc_of_le hxh, Set.uIcc_of_le hxy.le]
    exact Set.Icc_subset_Icc (by linarith) (by linarith))
  have k3 : IntervalIntegrable (fun t : ℝ => f t) volume (y - h) y := j.mono_set (by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hxy.le]
    exact Set.Icc_subset_Icc (by linarith) le_rfl)
  refine ⟨j, ?_, ?_⟩
  · obtain ⟨m1, _⟩ := a3 f hf
    obtain ⟨m2, _⟩ := b3 f hf
    rw [mass_append, mass_scale (by simp)]; linarith
  -- the pieces of the axis
  have e0 : ∫ t in x..y, f (t : ℂ) = (∫ t in x..(x + h), f (t : ℂ)) +
      (∫ t in (x + h)..(y - h), f (t : ℂ)) + ∫ t in (y - h)..y, f (t : ℂ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals k1 k2,
      intervalIntegral.integral_add_adjacent_intervals (k1.trans k2) k3]
  have e1 : ∫ t in x..(x + h), f (t : ℂ) = ∫ ρ in (0 : ℝ)..h, f ((x + ρ : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => f (t : ℂ)) x, add_zero]
  have e2 : ∫ t in (y - h)..y, f (t : ℂ) = ∫ ρ in (0 : ℝ)..h, f ((y - ρ : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => f (t : ℂ)) y, sub_zero]
  have e3 : ∫ t in (x + h)..(y - h), f (t : ℂ) = Φ ((y - h : ℝ) : ℂ) - Φ ((x + h : ℝ) : ℂ) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Φ (t : ℂ))
      (fun t ht => ?_) k2
    rw [Set.uIcc_of_le hxh] at ht
    have hm := real_mem_dia (x := x) (y := y) (t := t) hσ (by linarith [ht.1]) (by linarith [ht.2])
    exact ((hΦ _ hm).scomp t (hasDerivAt_id t).ofReal_comp).congr_deriv (by simp)
  -- the rays
  have tL : (∑ j ∈ range J, seg f (ray x 1 σ (gp σ h ℓ j)) (ray x 1 σ (gp σ h ℓ (j + 1)))) =
      Φ (ray x 1 σ ℓ) - Φ (ray x 1 σ h) := by
    rw [Finset.sum_congr rfl fun j _ => hseg _ _ (mL j) (mL (j + 1)),
      Finset.sum_range_sub (fun j => Φ (ray x 1 σ (gp σ h ℓ j))), gp_eq hJ, gp_zero hhl]
  have tR : (∑ j ∈ range J, seg f (ray y (-1) σ (gp σ h ℓ j)) (ray y (-1) σ (gp σ h ℓ (j + 1)))) =
      Φ (ray y (-1) σ ℓ) - Φ (ray y (-1) σ h) := by
    rw [Finset.sum_congr rfl fun j _ => hseg _ _ (mR j) (mR (j + 1)),
      Finset.sum_range_sub (fun j => Φ (ray y (-1) σ (gp σ h ℓ j))), gp_eq hJ, gp_zero hhl]
  have hmeet : ray x 1 σ ℓ = ray y (-1) σ ℓ := by
    apply Complex.ext
    · rw [ray_re, ray_re, hℓdef]; ring
    · rw [ray_im, ray_im]
  have hrL : ray x 1 σ h ∈ dia x y σ := by simpa [gp_zero hhl] using mL 0
  have hrR : ray y (-1) σ h ∈ dia x y σ := by simpa [gp_zero hhl] using mR 0
  have vL := hseg _ _ mxh hrL
  have vR := hseg _ _ myh hrR
  obtain ⟨_, c1⟩ := a3 f hf
  obtain ⟨_, c2⟩ := b3 f hf
  rw [tL] at c1
  rw [tR, ← hmeet] at c2
  have n1 := hf.norm_near hσ hr hh h1 (s := x) (e := 1) fun ρ hρ => d1 ρ ⟨hρ.1, hρ.2.trans hhl⟩
  have n2 := hf.norm_near hσ hr hh h1 (s := y) (e := -1) fun ρ hρ => d2 ρ ⟨hρ.1, hρ.2.trans hhl⟩
  have n3 := hf.norm_vert hσ hC hh h1 (d1 h ⟨hh.le, hhl⟩)
  have n4 := hf.norm_vert hσ hC hh h1 (d2 h ⟨hh.le, hhl⟩)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at n1 n2 n3 n4
  rw [vL] at n3
  rw [vR] at n4
  have key : (∫ t in x..y, f (t : ℂ)) - ruleSum (l1 ++ scale (-1) l2) f =
      (∫ ρ in (0 : ℝ)..h, f ((x + ρ : ℝ) : ℂ)) + (∫ ρ in (0 : ℝ)..h, f ((y - ρ : ℝ) : ℂ)) +
      (Φ (ray x 1 σ h) - Φ ((x + h : ℝ) : ℂ)) - (Φ (ray y (-1) σ h) - Φ ((y - h : ℝ) : ℂ)) +
      (Φ (ray x 1 σ ℓ) - Φ (ray x 1 σ h) - ruleSum l1 f) -
      (Φ (ray x 1 σ ℓ) - Φ (ray y (-1) σ h) - ruleSum l2 f) := by
    rw [e0, e1, e2, e3, ruleSum_append, ruleSum_scale]
    simp only [neg_smul, one_smul]
    abel
  rw [key]
  refine (norm6 _ _ _ _ _ _).trans ?_
  unfold errC
  linarith


omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
lemma neg_mem_dia {x y σ : ℝ} {z : ℂ} : -z ∈ dia x y σ ↔ z ∈ dia (-y) (-x) σ := by
  simp only [dia, Set.mem_ofPred_eq, neg_re, neg_im, abs_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
lemma md_neg (x y t : ℝ) : md (-y) (-x) t = md x y (-t) := by
  unfold md; rw [min_comm]; congr 1 <;> ring

omit [CompleteSpace E] in
lemma Half.neg {x y σ C r a : ℝ} {f : ℂ → E} (hf : Half x y σ C r a (-1) f) :
    Half (-y) (-x) σ C r a 1 (fun z => f (-z)) where
  diff := hf.diff.comp differentiable_neg.differentiableOn fun z hz => neg_mem_dia.mpr hz
  bound z hz h0 := by
    have := hf.bound (-z) (neg_mem_dia.mpr hz) (by rw [neg_im]; linarith)
    rwa [neg_re, ← md_neg] at this

/-- **One component, upper half**, by the reflection `k ↦ -k`. -/
theorem comp_up {x y σ C r a h : ℝ} (hxy : x < y) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : 0 < a) (hh : 0 < h) (h1 : h ≤ 1) (hhl : h ≤ (y - x) / 2) {N : ℕ}
    (hN : N ≠ 0) (J : ℕ) (hJ : (y - x) / 2 ≤ h * (1 + σ / 48) ^ J) :
    ∃ l : List (ℂ × ℂ), l.length = 2 * (J * N) ∧ (∀ p ∈ l, p.1 ∈ dia x y σ ∧ 0 < p.1.im) ∧
      ∀ f : ℂ → E, Half x y σ C r a (-1) f → IntervalIntegrable (fun t : ℝ => f t) volume x y ∧
        mass f l ≤ 2 * (J * (σ * C)) ∧
        ‖(∫ t in x..y, f t) - ruleSum l f‖ ≤ 2 * errC σ C r h J N := by
  have e0 : (-x - -y) / 2 = (y - x) / 2 := by ring
  obtain ⟨l, h2, h3, h4⟩ := comp_low (E := E) (x := -y) (y := -x) (neg_lt_neg hxy) hσ hσ1 hC hr ha
    hh h1 (by rw [e0]; exact hhl) hN J (by rw [e0]; exact hJ)
  refine ⟨l.map fun p => (-p.1, p.2), by rw [List.length_map, h2], fun p hp => ?_, fun f hf => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b1, b2⟩ := h3 q hq
    exact ⟨neg_mem_dia.mpr b1, by rw [neg_im]; linarith⟩
  obtain ⟨c1, c2, c3⟩ := h4 _ hf.neg
  have e1 : ruleSum (l.map fun p => (-p.1, p.2)) f = ruleSum l (fun z => f (-z)) := by
    simp [ruleSum, Function.comp_def]
  have e2 : mass f (l.map fun p => (-p.1, p.2)) = mass (fun z => f (-z)) l := by
    simp [mass, Function.comp_def]
  have e3 : ∫ t in (-y)..(-x), f (-(t : ℂ)) = ∫ t in x..y, f (t : ℂ) := by
    have := intervalIntegral.integral_comp_neg (a := -y) (b := -x) (fun t : ℝ => f (t : ℂ))
    simpa only [neg_neg, ofReal_neg] using this
  refine ⟨?_, by rw [e2]; exact c2, by rw [e1, ← e3]; exact c3⟩
  have := c1.comp_sub_left 0
  simpa using this.symm

/-- **One component** on the half `w Im z ≤ 0`, `w = ±1`. -/
theorem comp_side {x y σ C r a h w : ℝ} (hw : w = 1 ∨ w = -1) (hxy : x < y) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hC : 0 ≤ C) (hr : 0 < r) (ha : 0 < a) (hh : 0 < h) (h1 : h ≤ 1)
    (hhl : h ≤ (y - x) / 2) {N : ℕ} (hN : N ≠ 0) (J : ℕ)
    (hJ : (y - x) / 2 ≤ h * (1 + σ / 48) ^ J) :
    ∃ l : List (ℂ × ℂ), l.length = 2 * (J * N) ∧ (∀ p ∈ l, p.1 ∈ dia x y σ ∧ w * p.1.im < 0) ∧
      ∀ f : ℂ → E, Half x y σ C r a w f → IntervalIntegrable (fun t : ℝ => f t) volume x y ∧
        mass f l ≤ 2 * (J * (σ * C)) ∧
        ‖(∫ t in x..y, f t) - ruleSum l f‖ ≤ 2 * errC σ C r h J N := by
  rcases hw with rfl | rfl
  · obtain ⟨l, h2, h3, h4⟩ := comp_low (E := E) hxy hσ hσ1 hC hr ha hh h1 hhl hN J hJ
    exact ⟨l, h2, fun p hp => ⟨(h3 p hp).1, by linarith [(h3 p hp).2]⟩, h4⟩
  · obtain ⟨l, h2, h3, h4⟩ := comp_up (E := E) hxy hσ hσ1 hC hr ha hh h1 hhl hN J hJ
    exact ⟨l, h2, fun p hp => ⟨(h3 p hp).1, by linarith [(h3 p hp).2]⟩, h4⟩

/-- The family: on each component `(x, y)` of `[min S, max S] ∖ S`, holomorphic on the diamond
    and bounded as in Definition 1 on the half `v x Im z ≤ 0`. -/
def Fam (S : Finset ℝ) (σ C r a : ℝ) (v : ℝ → ℝ) (f : ℂ → E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ s ∈ S, s ≤ x ∨ y ≤ s) → Half x y σ C r a (v x) f

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- Each node lies in the diamond of a component, strictly inside its half. -/
def Nodes (S : Finset ℝ) (σ : ℝ) (v : ℝ → ℝ) (l : List (ℂ × ℂ)) : Prop :=
  ∀ p ∈ l, ∃ x ∈ S, ∃ y ∈ S, x < y ∧ (∀ s ∈ S, s ≤ x ∨ y ≤ s) ∧ p.1 ∈ dia x y σ ∧
    v x * p.1.im < 0

/-- **All components.** -/
theorem multi {S : Finset ℝ} (hne : S.Nonempty) {σ C r a h : ℝ} {v : ℝ → ℝ}
    (hv : ∀ x ∈ S, v x = 1 ∨ v x = -1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C) (hr : 0 < r)
    (ha : 0 < a) (hh : 0 < h) (h1 : h ≤ 1) (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → h ≤ (y - x) / 2)
    {N : ℕ} (hN : N ≠ 0) (J : ℕ)
    (hJ : ∀ x ∈ S, ∀ y ∈ S, x < y → (y - x) / 2 ≤ h * (1 + σ / 48) ^ J) :
    ∃ l : List (ℂ × ℂ), l.length ≤ #S * (2 * (J * N)) ∧ Nodes S σ v l ∧
      ∀ f : ℂ → E, Fam S σ C r a v f →
        IntervalIntegrable (fun t : ℝ => f t) volume (S.min' hne) (S.max' hne) ∧
        mass f l ≤ #S * (2 * (J * (σ * C))) ∧
        ‖(∫ t in (S.min' hne)..(S.max' hne), f t) - ruleSum l f‖ ≤
          #S * (2 * errC σ C r h J N) := by
  have e0 : 0 ≤ errC σ C r h J N := by unfold errC; positivity
  have key : ∀ n, ∀ b ∈ S, #(S.filter (· ≤ b)) = n → ∃ l : List (ℂ × ℂ),
      l.length ≤ n * (2 * (J * N)) ∧ Nodes S σ v l ∧ ∀ f : ℂ → E, Fam S σ C r a v f →
        IntervalIntegrable (fun t : ℝ => f t) volume (S.min' hne) b ∧
        mass f l ≤ n * (2 * (J * (σ * C))) ∧
        ‖(∫ t in (S.min' hne)..b, f t) - ruleSum l f‖ ≤ n * (2 * errC σ C r h J N) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b hb hn
      by_cases hp : (S.filter (· < b)).Nonempty
      · set c := (S.filter (· < b)).max' hp with hc
        obtain ⟨hcS, hcb⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hp)
        have hnb : ∀ s ∈ S, s ≤ c ∨ b ≤ s := fun s hs => by
          rcases lt_or_ge s b with h2 | h2
          · exact Or.inl (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hs, h2⟩))
          · exact Or.inr h2
        have hlt : #(S.filter (· ≤ c)) < n := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨b, ?_, ?_⟩)
          · intro x hx
            obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨h2, h3.trans hcb.le⟩
          · exact Finset.mem_filter.mpr ⟨hb, le_rfl⟩
          · simp only [Finset.mem_filter, not_and, not_le]; exact fun _ => hcb
        obtain ⟨l, a1, a2, a3⟩ := ih _ hlt c hcS rfl
        obtain ⟨l', b1, b2, b3⟩ := comp_side (E := E) (hv c hcS) hcb hσ hσ1 hC hr ha hh h1
          (hgap c hcS b hb hcb) hN J (hJ c hcS b hb hcb)
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h2 : #(S.filter (· ≤ c)) ≤ m := by omega
        have h2' : (#(S.filter (· ≤ c)) : ℝ) ≤ m := by exact_mod_cast h2
        refine ⟨l ++ l', ?_, fun p hp => ?_, fun f hf => ?_⟩
        · rw [List.length_append, b1]
          have := Nat.mul_le_mul_right (2 * (J * N)) h2
          rw [add_mul]; omega
        · rcases List.mem_append.mp hp with hp | hp
          · exact a2 p hp
          · exact ⟨c, hcS, b, hb, hcb, hnb, (b2 p hp).1, (b2 p hp).2⟩
        obtain ⟨c1, c2, c3⟩ := a3 f hf
        obtain ⟨d1, d2, d3⟩ := b3 f (hf c hcS b hb hcb hnb)
        refine ⟨c1.trans d1, ?_, ?_⟩
        · rw [mass_append]; push_cast
          have := mul_le_mul_of_nonneg_right h2' (by positivity : (0 : ℝ) ≤ 2 * (J * (σ * C)))
          linarith
        · rw [← intervalIntegral.integral_add_adjacent_intervals c1 d1, ruleSum_append]
          have := mul_le_mul_of_nonneg_right h2' (by positivity : (0 : ℝ) ≤ 2 * errC σ C r h J N)
          have h4 := norm_add_le_of_le c3 d3
          calc _ = _ := by congr 1; abel
            _ ≤ _ := h4
            _ ≤ _ := by push_cast; linarith
      · have hmin : ∀ x ∈ S, b ≤ x := fun x hx => by
          by_contra h2
          exact hp ⟨x, Finset.mem_filter.mpr ⟨hx, not_le.mp h2⟩⟩
        have hbm : S.min' hne = b :=
          le_antisymm (Finset.min'_le _ _ hb) (Finset.le_min' _ _ _ hmin)
        refine ⟨[], by simp, by simp [Nodes], fun f _ => ?_⟩
        rw [hbm]
        refine ⟨IntervalIntegrable.refl, ?_, ?_⟩
        · simp only [mass, List.map_nil, List.sum_nil]; positivity
        · simp only [intervalIntegral.integral_same, ruleSum, List.map_nil, List.sum_nil,
            sub_zero, norm_zero]
          positivity
  have hbS := S.max'_mem hne
  have hf : S.filter (· ≤ S.max' hne) = S := Finset.filter_true_of_mem fun x hx => S.le_max' x hx
  obtain ⟨l, a1, a2, a3⟩ := key _ _ hbS rfl
  rw [hf] at a1 a3
  exact ⟨l, a1, a2, a3⟩


/-- The depth of the cut at the singular points. -/
lemma exists_cut (S : Finset ℝ) {A r : ℝ} (hr : 0 < r) : ∃ h0 : ℝ, 0 < h0 ∧ h0 ≤ 1 ∧
    (∀ x ∈ S, ∀ y ∈ S, x < y → h0 ≤ (y - x) / 2) ∧ A * h0 ^ r ≤ 1 / 4 := by
  have t1 : Filter.Tendsto (fun x : ℝ => A * x ^ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := ((Real.continuous_rpow_const hr.le).tendsto 0).const_mul A
    rw [Real.zero_rpow hr.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t2 : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ u ∈ S, ∀ w ∈ S, u < w → x ≤ (w - u) / 2 := by
    rw [Filter.eventually_all_finset]; intro u _
    rw [Filter.eventually_all_finset]; intro w _
    by_cases huw : u < w
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < (w - u) / 2 by linarith))]
        with x hx _ using le_of_lt hx
    · exact Filter.Eventually.of_forall fun x h => absurd h huw
  have t3 : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), x < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have t4 : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x := self_mem_nhdsWithin
  obtain ⟨x, h1, h2, h3, h4⟩ := ((t1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
    (t2.and (t3.and t4))).exists
  exact ⟨x, h4, h3.le, h2, h1⟩

lemma log_q_ge {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) : σ / 96 ≤ Real.log (1 + σ / 48) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + σ / 48 by positivity)
  have h3 : (1 + σ / 48)⁻¹ ≤ 1 - σ / 96 := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- The number of panels on a ray from `h` to `R`: `J σ ≤ 96 log (R/h) + 1`. -/
lemma exists_panels {σ h R : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hh : 0 < h) (hR : h ≤ R) :
    ∃ J : ℕ, R ≤ h * (1 + σ / 48) ^ J ∧ (J : ℝ) * σ ≤ 96 * Real.log (R / h) + 1 := by
  have hR0 : 0 < R := hh.trans_le hR
  have hlq0 := log_q_ge hσ hσ1
  have hlq1 : 0 < Real.log (1 + σ / 48) := lt_of_lt_of_le (by positivity) hlq0
  have hX0 : 0 ≤ Real.log (R / h) := Real.log_nonneg ((one_le_div hh).mpr hR)
  obtain ⟨X, hX⟩ : ∃ X, X = Real.log (R / h) / Real.log (1 + σ / 48) := ⟨_, rfl⟩
  have hX1 : 0 ≤ X := by rw [hX]; exact div_nonneg hX0 hlq1.le
  refine ⟨⌈X⌉₊, ?_, ?_⟩
  · have h0 : X * Real.log (1 + σ / 48) ≤ ⌈X⌉₊ * Real.log (1 + σ / 48) := by
      gcongr; exact Nat.le_ceil X
    have e : X * Real.log (1 + σ / 48) = Real.log (R / h) := by
      rw [hX, div_mul_cancel₀ _ hlq1.ne']
    have h1 : Real.log (R / h) ≤ ⌈X⌉₊ * Real.log (1 + σ / 48) := e ▸ h0
    have h2 : (1 + σ / 48) ^ ⌈X⌉₊ = Real.exp (⌈X⌉₊ * Real.log (1 + σ / 48)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
    have h3 : R / h ≤ Real.exp (⌈X⌉₊ * Real.log (1 + σ / 48)) := by
      rw [← Real.exp_log (show 0 < R / h by positivity)]; exact Real.exp_le_exp.mpr h1
    rw [h2]
    calc R = h * (R / h) := by field_simp
      _ ≤ _ := by gcongr
  · have h1 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX1
    have h2 : X ≤ Real.log (R / h) / (σ / 96) := by
      rw [hX]; exact div_le_div_of_nonneg_left hX0 (by positivity) hlq0
    have h3 : Real.log (R / h) / (σ / 96) * σ = 96 * Real.log (R / h) := by field_simp
    calc (⌈X⌉₊ : ℝ) * σ ≤ (X + 1) * σ := by gcongr
      _ = X * σ + σ := by ring
      _ ≤ Real.log (R / h) / (σ / 96) * σ + σ := by gcongr
      _ ≤ 96 * Real.log (R / h) + 1 := by rw [h3]; linarith

/-- **Quadrature for the family.** `O(log² (1/ε)/σ)` nodes, mass `O(log (1/ε))`, error `ε`. The
    constant does not depend on the opening `σ` nor on the choice of the halves. -/
theorem rule {S : Finset ℝ} (hne : S.Nonempty) {C r a : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ v : ℝ → ℝ, (∀ x ∈ S, v x = 1 ∨ v x = -1) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ l : List (ℂ × ℂ),
        (l.length : ℝ) ≤ K / σ * Real.log (1 / ε) ^ 2 ∧ Nodes S σ v l ∧
        ∀ f : ℂ → E, Fam S σ C r a v f →
          IntervalIntegrable (fun t : ℝ => f t) volume (S.min' hne) (S.max' hne) ∧
          mass f l ≤ K * Real.log (1 / ε) ∧
          ‖(∫ t in (S.min' hne)..(S.max' hne), f t) - ruleSum l f‖ ≤ ε := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = #S := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast Finset.card_pos.mpr hne
  obtain ⟨h0, hh0, hh1, hgap, hAh⟩ := exists_cut S (A := 2 * m * (C / r + C)) hr
  have hmm := S.min'_le (S.max' hne) (S.max'_mem hne)
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, R0 = (S.max' hne - S.min' hne) / 2 + 1 := ⟨_, rfl⟩
  have hR01 : 1 ≤ R0 := by rw [hR0]; linarith
  have hRS : ∀ x ∈ S, ∀ y ∈ S, (y - x) / 2 ≤ R0 := fun x hx y hy => by
    have := S.min'_le x hx
    have := S.le_max' y hy
    rw [hR0]; linarith
  have hX00 : 0 ≤ Real.log (R0 / h0) := Real.log_nonneg ((one_le_div hh0).mpr (by linarith))
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 96 * Real.log (R0 / h0) + 96 / r + 1 := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 4 * m * C * P := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hT0 : 0 ≤ 4 * D := by positivity
  refine ⟨4 * m * P * (2 * (6 + 4 * (4 * D))) + D + 1, by positivity,
    fun σ hσ hσ1 v hv ε hε hε2 => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (1 / ε) := ⟨_, rfl⟩
  rw [← hL]
  have hL1 : 1 ≤ 2 * L := by
    have h1 : Real.log 2 ≤ L := by
      rw [hL]; exact Real.log_le_log two_pos (by rw [le_div_iff₀ hε]; linarith)
    linarith [Real.log_two_gt_d9]
  have hL0 : 0 < L := by linarith
  have hεL : ε = Real.exp (-L) := by
    rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = h0 * Real.exp (-L / r) := ⟨_, rfl⟩
  have hhp : 0 < h := by rw [hh]; positivity
  have hhh0 : h ≤ h0 := by
    rw [hh]; exact mul_le_of_le_one_right hh0.le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le))
  have ehr : h ^ r = h0 ^ r * ε := by
    rw [hh, Real.mul_rpow hh0.le (Real.exp_pos _).le, ← Real.exp_mul, div_mul_cancel₀ _ hr.ne',
      hεL]
  have hlog : Real.log (R0 / h) = Real.log (R0 / h0) + L / r := by
    rw [hh, div_mul_eq_div_div, Real.log_div (by positivity) (by positivity), Real.log_exp]; ring
  obtain ⟨J, hJq, hJσ'⟩ := exists_panels hσ hσ1 hhp (by linarith : h ≤ R0)
  have hJσ : (J : ℝ) * σ ≤ 2 * P * L := by
    rw [hlog] at hJσ'
    have h5 : 96 * Real.log (R0 / h0) ≤ 96 * Real.log (R0 / h0) * (2 * L) :=
      le_mul_of_one_le_right (by positivity) hL1
    have h6 : 96 / r * L ≤ 96 / r * (2 * L) := by gcongr; linarith
    have h7 : 96 * (Real.log (R0 / h0) + L / r) = 96 * Real.log (R0 / h0) + 96 / r * L := by ring
    rw [hP]; nlinarith
  obtain ⟨N, hN0, hNc, hNe⟩ := AnalyticSectorial.exists_nodes (L := 2 * L) hT0 (by linarith)
  have hNe' : (1 / 2 : ℝ) ^ N ≤ ε * ε * Real.exp (-(4 * D)) := by
    have : Real.exp (-(2 * L)) = ε * ε := by rw [hεL, ← Real.exp_add]; congr 1; ring
    rw [← this]; exact hNe
  obtain ⟨l, a1, a2, a3⟩ := multi (E := E) hne hv hσ hσ1 hC hr ha hhp (hhh0.trans hh1)
    (fun x hx y hy hxy => hhh0.trans (hgap x hx y hy hxy)) hN0 J
    (fun x hx y hy _ => (hRS x hx y hy).trans hJq)
  rw [← hm] at a3
  refine ⟨l, ?_, a2, fun f hf => ?_⟩
  · have h1 : (l.length : ℝ) ≤ m * (2 * (J * N)) := by rw [hm]; exact_mod_cast a1
    have h2 : (J : ℝ) ≤ 2 * P * L / σ := by rw [le_div_iff₀ hσ]; exact hJσ
    have h3 : 0 ≤ D + 1 := by linarith
    calc (l.length : ℝ) ≤ m * (2 * (2 * P * L / σ * ((6 + 4 * (4 * D)) * (2 * L)))) :=
          h1.trans (by gcongr)
      _ = 4 * m * P * (2 * (6 + 4 * (4 * D))) / σ * L ^ 2 := by ring
      _ ≤ (4 * m * P * (2 * (6 + 4 * (4 * D))) + D + 1) / σ * L ^ 2 := by gcongr; linarith
  obtain ⟨b1, b2, b3⟩ := a3 f hf
  refine ⟨b1, b2.trans ?_, b3.trans ?_⟩
  · have h3 : 0 ≤ 4 * m * P * (2 * (6 + 4 * (4 * D))) := by positivity
    calc m * (2 * (J * (σ * C))) = 2 * m * C * (J * σ) := by ring
      _ ≤ 2 * m * C * (2 * P * L) := mul_le_mul_of_nonneg_left hJσ (by positivity)
      _ = D * L := by rw [hD]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL0.le
  · have e1 : m * (2 * errC σ C r h J N) = 2 * m * (C / r * h ^ r + σ * C * h ^ r) +
        2 * m * C * (J * σ) * (1 / 2) ^ N := by unfold errC; ring
    have e2 : 2 * m * (C / r * h ^ r + σ * C * h ^ r) ≤ ε / 4 := by
      have h3 : σ * C * h ^ r ≤ C * h ^ r := by
        have : 0 ≤ C * h ^ r := by positivity
        nlinarith
      calc 2 * m * (C / r * h ^ r + σ * C * h ^ r) ≤ 2 * m * (C / r * h ^ r + C * h ^ r) := by
            gcongr
        _ = 2 * m * (C / r + C) * h0 ^ r * ε := by rw [ehr]; ring
        _ ≤ 1 / 4 * ε := by gcongr
        _ = ε / 4 := by ring
    have e3 : 2 * m * C * (J * σ) * (1 / 2) ^ N ≤ ε / 4 := by
      have h3 : L * ε ≤ 1 := by
        have : L * ε ≤ Real.exp L * ε := by gcongr; linarith [Real.add_one_le_exp L]
        rwa [hεL, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hεL] at this
      have h4 : 4 * D * Real.exp (-(4 * D)) ≤ 1 := by
        have : 4 * D * Real.exp (-(4 * D)) ≤ Real.exp (4 * D) * Real.exp (-(4 * D)) := by
          gcongr; linarith [Real.add_one_le_exp (4 * D)]
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have h5 : 0 ≤ 2 * m * C := by positivity
      calc 2 * m * C * (J * σ) * (1 / 2) ^ N ≤
            2 * m * C * (2 * P * L) * (ε * ε * Real.exp (-(4 * D))) := by
            gcongr
        _ = (4 * D * Real.exp (-(4 * D))) * (L * ε) * (ε / 4) := by rw [hD]; ring
        _ ≤ 1 * 1 * (ε / 4) := by gcongr
        _ = ε / 4 := by ring
    rw [e1]; linarith


/-! ## Periodically driven bands -/

/-- The sectors over `(-π, π)`. -/
def band (S : Finset ℝ) (σ : ℝ) : Set ℂ :=
  {z | z ∈ dom S σ ∧ -Real.pi < z.re ∧ z.re < Real.pi}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
lemma band_open (S : Finset ℝ) (σ : ℝ) : IsOpen (band S σ) :=
  (dom_open S σ).inter ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
lemma dia_band {S : Finset ℝ} (hS : ∀ x ∈ S, |x| ≤ Real.pi) {x y σ σ' : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (hc : ∀ s ∈ S, s ≤ x ∨ y ≤ s) (hσ' : 0 < σ') (hσσ : σ' ≤ σ) {z : ℂ}
    (hz : z ∈ dia x y σ') :
    z ∈ band S σ ∧ dS S z.re = md x y z.re ∧ x < z.re ∧ z.re < y ∧ md x y z.re ≤ Real.pi := by
  obtain ⟨h1, h2⟩ := hz
  have h3 : x < z.re := by
    have := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h1) hσ'.le; linarith
  have h4 : z.re < y := by
    have := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h2) hσ'.le; linarith
  have hd : dS S z.re = md x y z.re := dS_between hx hy hc h3.le h4.le
  have hm : |z.im| < σ' * md x y z.re := (mem_dia hσ').mp ⟨h1, h2⟩
  have hm0 : 0 ≤ md x y z.re := le_min (by linarith) (by linarith)
  have hx' := abs_le.mp (hS x hx)
  have hy' := abs_le.mp (hS y hy)
  refine ⟨⟨?_, by linarith, by linarith⟩, hd, h3, h4, ?_⟩
  · show |z.im| < σ * dS S z.re
    rw [hd]
    calc |z.im| < σ' * md x y z.re := hm
      _ ≤ σ * md x y z.re := by gcongr
  · have := min_le_left (z.re - x) (y - z.re)
    have := min_le_right (z.re - x) (y - z.re)
    unfold md; linarith

/-- The phase `Φ_k(s) = ε̄_k s + ψ_k(s)`. -/
noncomputable def phase (εbar : ℂ → ℂ) (ψ : ℝ → ℂ → ℂ) (s : ℝ) (k : ℂ) : ℂ := εbar k * s + ψ s k

/-- The integrand of the driven family, `g_u(ε_k(0)) e^{-i(Φ_k(s) - Φ_k(s'))} Γ(k)`. -/
noncomputable def kern (Γ : ℂ → E) (ε0 εbar : ℂ → ℂ) (ψ : ℝ → ℂ → ℂ) (β u s s' : ℝ) (k : ℂ) : E :=
  (gu β u (ε0 k) * exp (-I * (phase εbar ψ s k - phase εbar ψ s' k))) • Γ k

/-- **Hypotheses of Proposition 3(c).** On the sectors over `(-π, π) ∖ S`: `Γ` as in
    Definition 1, `ε_k(0)` in the sectors `|Im ω| ≤ |Re ω|`, `Im ε̄_k ≤ 0` on one half of each
    component, and `ψ_k(s)` real on the axis with `|∂_k ψ_k(s)| ≤ D` for `0 ≤ s ≤ t`. -/
structure Band (S : Finset ℝ) (σ C r a : ℝ) (Γ : ℂ → E) (ε0 εbar : ℂ → ℂ) (ψ : ℝ → ℂ → ℂ)
    (t D : ℝ) : Prop where
  diffΓ : DifferentiableOn ℂ Γ (band S σ)
  near : ∀ z ∈ band S σ, dS S z.re ≤ 1 → ‖Γ z‖ ≤ C * dS S z.re ^ (r - 1)
  far : ∀ z ∈ band S σ, 1 ≤ dS S z.re → ‖Γ z‖ ≤ C * dS S z.re ^ (-1 - a)
  diff0 : DifferentiableOn ℂ ε0 (band S σ)
  sect : ∀ z ∈ band S σ, |(ε0 z).im| ≤ |(ε0 z).re|
  diffbar : DifferentiableOn ℂ εbar (band S σ)
  half : ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ s ∈ S, s ≤ x ∨ y ≤ s) → ∃ w : ℝ, (w = 1 ∨ w = -1) ∧
    ∀ z ∈ band S σ, x < z.re → z.re < y → w * z.im ≤ 0 → (εbar z).im ≤ 0
  diffψ : ∀ s ∈ Set.Icc 0 t, DifferentiableOn ℂ (ψ s) (band S σ)
  real : ∀ s ∈ Set.Icc 0 t, ∀ x : ℝ, (x : ℂ) ∈ band S σ → (ψ s x).im = 0
  deriv_le : ∀ s ∈ Set.Icc 0 t, ∀ z ∈ band S σ, ‖deriv (ψ s) z‖ ≤ D

namespace Band

variable {S : Finset ℝ} {σ C r a t D : ℝ} {Γ : ℂ → E} {ε0 εbar : ℂ → ℂ} {ψ : ℝ → ℂ → ℂ}

omit [CompleteSpace E] in
lemma norm_le_maj (B : Band S σ C r a Γ ε0 εbar ψ t D) {z : ℂ} (hz : z ∈ band S σ) :
    ‖Γ z‖ ≤ maj C r a (dS S z.re) := by
  unfold maj
  split_ifs with h1
  · exact B.near z hz h1
  · exact B.far z hz (le_of_not_ge h1)

omit [CompleteSpace E] in
/-- `|Im ψ_k(s)| ≤ D |Im k|`, since `ψ_k(s)` is real for real `k`. -/
lemma im_ψ (B : Band S σ C r a Γ ε0 εbar ψ t D) {s : ℝ} (hs : s ∈ Set.Icc 0 t) {z : ℂ}
    (hz : z ∈ band S σ) : |(ψ s z).im| ≤ D * |z.im| := by
  have hseg : segment ℝ (z.re : ℂ) z ⊆ band S σ := by
    intro w hw
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hw
    have hre : (p • (z.re : ℂ) + q • z).re = z.re := by
      simp only [add_re, smul_re, ofReal_re, smul_eq_mul]; rw [← add_mul, hpq, one_mul]
    have him : (p • (z.re : ℂ) + q • z).im = q * z.im := by
      simp only [add_im, smul_im, ofReal_im, smul_eq_mul, mul_zero, zero_add]
    obtain ⟨h1, h2, h3⟩ := hz
    refine ⟨?_, by rw [hre]; exact h2, by rw [hre]; exact h3⟩
    show |(p • (z.re : ℂ) + q • z).im| < σ * dS S (p • (z.re : ℂ) + q • z).re
    rw [hre, him, abs_mul, abs_of_nonneg hq]
    calc q * |z.im| ≤ |z.im| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      _ < σ * dS S z.re := h1
  have hd : ∀ w ∈ segment ℝ (z.re : ℂ) z, DifferentiableAt ℂ (ψ s) w := fun w hw =>
    (B.diffψ s hs).differentiableAt ((band_open S σ).mem_nhds (hseg hw))
  have h1 := (convex_segment _ _).norm_image_sub_le_of_norm_deriv_le hd
    (fun w hw => B.deriv_le s hs w (hseg hw)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have h2 : (ψ s (z.re : ℂ)).im = 0 := B.real s hs z.re (hseg (left_mem_segment ℝ _ _))
  have h3 : z - (z.re : ℂ) = (z.im : ℂ) * I := by apply Complex.ext <;> simp
  rw [h3, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
  calc |(ψ s z).im| = |(ψ s z - ψ s (z.re : ℂ)).im| := by rw [sub_im, h2, sub_zero]
    _ ≤ ‖ψ s z - ψ s (z.re : ℂ)‖ := abs_im_le_norm _
    _ ≤ D * |z.im| := h1

omit [CompleteSpace E] in
lemma diff_kern (B : Band S σ C r a Γ ε0 εbar ψ t D) {β u s s' : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β)
    (hs : s ∈ Set.Icc 0 t) (hs' : s' ∈ Set.Icc 0 t) :
    DifferentiableOn ℂ (kern Γ ε0 εbar ψ β u s s') (band S σ) := by
  intro z hz
  have hn := (band_open S σ).mem_nhds hz
  have d1 := B.diff0.differentiableAt hn
  have d2 := B.diffbar.differentiableAt hn
  have d3 := (B.diffψ s hs).differentiableAt hn
  have d4 := (B.diffψ s' hs').differentiableAt hn
  have d5 := B.diffΓ.differentiableAt hn
  have h0 := one_add_exp_ne (hu.trans huβ) (B.sect z hz)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold kern gu phase
  fun_prop (disch := assumption)

omit [CompleteSpace E] in
/-- The integrand is bounded by `6 ‖Γ‖` on the good half, uniformly in `s' ≤ s` and `u`. -/
lemma norm_kern_le (B : Band S σ C r a Γ ε0 εbar ψ t D) {β u s s' : ℝ} (hu : 0 ≤ u)
    (huβ : u ≤ β) (hs' : 0 ≤ s') (hss : s' ≤ s) (hst : s ≤ t) {z : ℂ} (hz : z ∈ band S σ)
    (hD : D * |z.im| ≤ 1 / 2) (hbar : (εbar z).im ≤ 0) :
    ‖kern Γ ε0 εbar ψ β u s s' z‖ ≤ 6 * ‖Γ z‖ := by
  have h1 := norm_gu_le hu huβ (B.sect z hz)
  have a1 := B.im_ψ ⟨hs'.trans hss, hst⟩ hz
  have a2 := B.im_ψ ⟨hs', hss.trans hst⟩ hz
  have h2 : ‖exp (-I * (phase εbar ψ s z - phase εbar ψ s' z))‖ ≤ Real.exp 1 := by
    rw [norm_exp, Real.exp_le_exp]
    have e : (-I * (phase εbar ψ s z - phase εbar ψ s' z)).re =
        (εbar z).im * (s - s') + (ψ s z).im - (ψ s' z).im := by
      simp [phase]; ring
    rw [e]
    have : (εbar z).im * (s - s') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbar (by linarith)
    linarith [le_abs_self (ψ s z).im, neg_abs_le (ψ s' z).im]
  have h3 := Real.exp_one_lt_d9
  rw [kern, norm_smul, norm_mul]
  calc ‖gu β u (ε0 z)‖ * ‖exp (-I * (phase εbar ψ s z - phase εbar ψ s' z))‖ * ‖Γ z‖
      ≤ 2 * Real.exp 1 * ‖Γ z‖ := by gcongr
    _ ≤ 6 * ‖Γ z‖ := by gcongr; linarith

end Band

/-- **Proposition 3(c), quadrature.** For a periodically driven band, one rule with
    `O((1 + D) log² (1/ε))` complex momenta approximates the driven family `J(s, s', u)` to `ε`
    for all `0 ≤ s' ≤ s ≤ t` and `0 ≤ u ≤ β`. The constant depends only on `S, σ, C, r, a`;
    it does not depend on `t`, `β` or `D`. The weights have mass `O(log (1/ε))`. -/
theorem quadrature {S : Finset ℝ} (hπ : Real.pi ∈ S) (hπ' : -Real.pi ∈ S)
    (hS : ∀ x ∈ S, |x| ≤ Real.pi) {σ C r a : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : ℂ → E) (ε0 εbar : ℂ → ℂ) (ψ : ℝ → ℂ → ℂ) (t D : ℝ), 0 ≤ D →
      Band S σ C r a Γ ε0 εbar ψ t D → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ l : List (ℂ × ℂ),
        (l.length : ℝ) ≤ K * (1 + D) * Real.log (1 / ε) ^ 2 ∧ (∀ p ∈ l, p.1 ∈ band S σ) ∧
        mass Γ l ≤ K * Real.log (1 / ε) ∧
        ∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s' → s' ≤ s → s ≤ t →
          IntervalIntegrable (fun k : ℝ => kern Γ ε0 εbar ψ β u s s' k) volume (-Real.pi)
            Real.pi ∧
          ‖(∫ k in (-Real.pi)..Real.pi, kern Γ ε0 εbar ψ β u s s' k) -
            ruleSum l (kern Γ ε0 εbar ψ β u s s')‖ ≤ ε := by
  have hne : S.Nonempty := ⟨_, hπ⟩
  have hmin : S.min' hne = -Real.pi :=
    le_antisymm (S.min'_le _ hπ') (S.le_min' hne _ fun x hx => (abs_le.mp (hS x hx)).1)
  have hmax : S.max' hne = Real.pi :=
    le_antisymm (S.max'_le hne _ fun x hx => (abs_le.mp (hS x hx)).2) (S.le_max' _ hπ)
  obtain ⟨K0, hK0, hrule⟩ := rule (E := E) hne (C := 6 * C) (by positivity) hr ha
  refine ⟨K0 * (1 / σ + 2 * Real.pi + 1), by positivity,
    fun Γ ε0 εbar ψ t D hD B ε hε hε2 => ?_⟩
  have hpi := Real.pi_pos
  -- the opening of the half sectors
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = σ / (1 + 2 * Real.pi * σ * D) := ⟨_, rfl⟩
  have hden : 0 < 1 + 2 * Real.pi * σ * D := by positivity
  have hσ'0 : 0 < σ' := by rw [hσ']; positivity
  have hσ'σ : σ' ≤ σ := by
    rw [hσ', div_le_iff₀ hden]
    have : 0 ≤ σ * (2 * Real.pi * σ * D) := by positivity
    nlinarith
  have hσ'D : σ' * Real.pi * D ≤ 1 / 2 := by
    rw [hσ', div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
  have hinv : 1 / σ' ≤ (1 / σ + 2 * Real.pi + 1) * (1 + D) := by
    have e : 1 / σ' = 1 / σ + 2 * Real.pi * D := by rw [hσ']; field_simp
    rw [e]
    have : 0 ≤ 1 / σ * D := by positivity
    nlinarith
  -- the halves
  obtain ⟨v, hv1, hv2⟩ : ∃ v : ℝ → ℝ, (∀ x, v x = 1 ∨ v x = -1) ∧ ∀ x ∈ S, ∀ y ∈ S, x < y →
      (∀ s ∈ S, s ≤ x ∨ y ≤ s) → ∀ z ∈ band S σ, x < z.re → z.re < y → v x * z.im ≤ 0 →
        (εbar z).im ≤ 0 := by
    have : ∀ x : ℝ, ∃ w : ℝ, (w = 1 ∨ w = -1) ∧ ∀ y ∈ S, x ∈ S → x < y →
        (∀ s ∈ S, s ≤ x ∨ y ≤ s) → ∀ z ∈ band S σ, x < z.re → z.re < y → w * z.im ≤ 0 →
          (εbar z).im ≤ 0 := by
      intro x
      by_cases h : ∃ y ∈ S, x ∈ S ∧ x < y ∧ ∀ s ∈ S, s ≤ x ∨ y ≤ s
      · obtain ⟨y, hy, hx, hxy, hc⟩ := h
        obtain ⟨w, hw, hw2⟩ := B.half x hx y hy hxy hc
        refine ⟨w, hw, fun y' hy' _ hxy' hc' => ?_⟩
        have : y' = y := le_antisymm ((hc' y hy).resolve_left (not_le.mpr hxy))
          ((hc y' hy').resolve_left (not_le.mpr hxy'))
        subst this
        exact hw2
      · exact ⟨1, Or.inl rfl, fun y hy hx hxy hc => absurd ⟨y, hy, hx, hxy, hc⟩ h⟩
    choose v hv using this
    exact ⟨v, fun x => (hv x).1, fun x hx y hy hxy hc => (hv x).2 y hy hx hxy hc⟩
  obtain ⟨l, hlen, hnodes, hfam⟩ := hrule σ' hσ'0 (hσ'σ.trans hσ1) v (fun x _ => hv1 x) ε hε hε2
  rw [hmin, hmax] at hfam
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hΓ : Fam S σ' (6 * C) r a v Γ := fun x hx y hy hxy hc => by
    refine ⟨B.diffΓ.mono fun z hz => (dia_band hS hx hy hc hσ'0 hσ'σ hz).1, fun z hz _ => ?_⟩
    obtain ⟨b1, b2, b3, b4, -⟩ := dia_band hS hx hy hc hσ'0 hσ'σ hz
    refine (B.norm_le_maj b1).trans ?_
    rw [b2]
    exact maj_mono (by linarith) (le_min (by linarith) (by linarith))
  refine ⟨l, ?_, fun p hp => ?_, ?_, fun β u s s' hu huβ hs' hss hst => ?_⟩
  · calc (l.length : ℝ) ≤ K0 / σ' * Real.log (1 / ε) ^ 2 := hlen
      _ = K0 * (1 / σ') * Real.log (1 / ε) ^ 2 := by ring
      _ ≤ K0 * ((1 / σ + 2 * Real.pi + 1) * (1 + D)) * Real.log (1 / ε) ^ 2 := by gcongr
      _ = _ := by ring
  · obtain ⟨x, hx, y, hy, _, hc, hpd, _⟩ := hnodes p hp
    exact (dia_band hS hx hy hc hσ'0 hσ'σ hpd).1
  · refine (hfam Γ hΓ).2.1.trans ?_
    have : K0 * Real.log (1 / ε) * 1 ≤ K0 * Real.log (1 / ε) * (1 / σ + 2 * Real.pi + 1) :=
      mul_le_mul_of_nonneg_left (by have : 0 < 1 / σ := by positivity
                                    linarith) (by positivity)
    linarith
  have hfk : Fam S σ' (6 * C) r a v (kern Γ ε0 εbar ψ β u s s') := fun x hx y hy hxy hc => by
    refine ⟨(B.diff_kern hu huβ ⟨hs'.trans hss, hst⟩ ⟨hs', hss.trans hst⟩).mono
      fun z hz => (dia_band hS hx hy hc hσ'0 hσ'σ hz).1, fun z hz hw => ?_⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := dia_band hS hx hy hc hσ'0 hσ'σ hz
    have hm := (mem_dia hσ'0).mp hz
    have hD' : D * |z.im| ≤ 1 / 2 := by
      calc D * |z.im| ≤ D * (σ' * md x y z.re) := by gcongr
        _ ≤ D * (σ' * Real.pi) := by gcongr
        _ ≤ 1 / 2 := by linarith
    refine (B.norm_kern_le hu huβ hs' hss hst b1 hD' (hv2 x hx y hy hxy hc z b1 b3 b4 hw)).trans ?_
    rw [maj_mul, ← b2]
    gcongr
    exact B.norm_le_maj b1
  obtain ⟨c1, -, c3⟩ := hfam _ hfk
  exact ⟨c1, c3⟩

end ImpurityComplexity.Floquet
