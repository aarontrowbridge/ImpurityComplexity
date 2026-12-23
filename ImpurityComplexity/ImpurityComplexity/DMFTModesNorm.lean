import ImpurityComplexity.DMFTModesDef

/-!
# The class of the kernel of modes in `L¹(C × C)` and its norm

`modeL z w` is the class of the kernel of the modes in `L¹(C × C)`, and `norm_modeL` computes its
norm: `‖modeL z w‖ = NJ T β (modeJ z w β)`. The proof splits the square of the parameters into the
pairs of legs and substitutes the physical and imaginary times (`square_eq`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate Sectorial Set
open scoped ENNReal

/-! ## Integrals of functions with several pieces -/

/-- `F` is integrable on `[a, b]` with integral `v`. -/
def HasI (F : ℝ → ℝ) (a b v : ℝ) : Prop :=
  IntervalIntegrable F volume a b ∧ ∫ y in a..b, F y = v

lemma HasI.add {F : ℝ → ℝ} {a b c v w : ℝ} (h : HasI F a b v) (h' : HasI F b c w) :
    HasI F a c (v + w) :=
  ⟨h.1.trans h'.1, by
    rw [← intervalIntegral.integral_add_adjacent_intervals h.1 h'.1, h.2, h'.2]⟩

lemma HasI.piece {F g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : Continuous g)
    (h : ∀ y ∈ Ioo a b, F y = g y) : HasI F a b (∫ y in a..b, g y) := by
  have hae : ∀ᵐ y ∂volume.restrict (Ioc a b), F y = g y := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall h)
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (hg.intervalIntegrable a b)).congr (hae.mono fun _ h => h.symm)
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae hae

lemma HasI.val {F : ℝ → ℝ} {a b v w : ℝ} (h : HasI F a b v) (e : v = w) : HasI F a b w := e ▸ h

/-! ## The three legs -/

variable {T β : ℝ}

lemma kz_leg_re {y : ℝ} (hy : 0 ≤ y) : (kz T β (2 * T + y)).re = 0 := by
  rw [kz_re, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

lemma kz_leg_im {y : ℝ} (hy : 0 ≤ y) (hyβ : y ≤ β) : (kz T β (2 * T + y)).im = -y := by
  rw [kz_im, max_eq_right (by linarith), min_eq_right (by linarith)]; ring

section square
variable {j : ℝ → ℝ → ℝ} (hj : Continuous fun p : ℝ × ℝ => j p.1 p.2) (hT : 0 ≤ T) (hβ : 0 ≤ β)

/-- The function on pairs of parameters. -/
def sqF (j : ℝ → ℝ → ℝ) (T β σ σ' : ℝ) : ℝ := j (pS T β (σ, σ')) (pU T β (σ, σ'))

include hj in
lemma cont1 (c : ℝ) : Continuous fun v => j v c := hj.comp (continuous_id.prodMk continuous_const)
include hj in
lemma cont2 (s : ℝ) : Continuous fun u => j s u := hj.comp (continuous_const.prodMk continuous_id)

include hj hT in
/-- The four pieces of the two real legs. -/
lemma fold_pieces {F : ℝ → ℝ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ T) (c₁ c₂ c₃ c₄ : ℝ)
    (e1 : ∀ y ∈ Ioo 0 x, F y = j (x - y) c₁) (e2 : ∀ y ∈ Ioo x T, F y = j (y - x) c₂)
    (e3 : ∀ y ∈ Ioo T (2 * T - x), F y = j (2 * T - x - y) c₃)
    (e4 : ∀ y ∈ Ioo (2 * T - x) (2 * T), F y = j (y - (2 * T - x)) c₄) :
    HasI F 0 (2 * T) ((∫ v in (0 : ℝ)..x, j v c₁) + (∫ v in (0 : ℝ)..T - x, j v c₂) +
      (∫ v in (0 : ℝ)..T - x, j v c₃) + ∫ v in (0 : ℝ)..x, j v c₄) := by
  have p1 := HasI.piece h0 ((cont1 hj c₁).comp (continuous_const.sub continuous_id)) e1
  have p2 := HasI.piece h1 ((cont1 hj c₂).comp (continuous_id.sub continuous_const)) e2
  have p3 := HasI.piece (by linarith)
    ((cont1 hj c₃).comp (continuous_const.sub continuous_id)) e3
  have p4 := HasI.piece (by linarith)
    ((cont1 hj c₄).comp (continuous_id.sub continuous_const)) e4
  refine (((p1.val ?_).add (p2.val ?_)).add (p3.val ?_)).add (p4.val ?_)
  · have := intervalIntegral.integral_comp_sub_left (a := 0) (b := x) (fun v => j v c₁) x
    simpa using this
  · have := intervalIntegral.integral_comp_sub_right (a := x) (b := T) (fun v => j v c₂) x
    simpa using this
  · have := intervalIntegral.integral_comp_sub_left (a := T) (b := 2 * T - x)
      (fun v => j v c₃) (2 * T - x)
    refine this.trans ?_
    congr 1 <;> ring
  · have := intervalIntegral.integral_comp_sub_right (a := 2 * T - x) (b := 2 * T)
      (fun v => j v c₄) (2 * T - x)
    refine this.trans ?_
    congr 1 <;> ring

/-- `kz` at a real point. -/
lemma re_im_fwd (hβ : 0 ≤ β) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ T) :
    (kz T β y).re = y ∧ (kz T β y).im = 0 := by
  rw [kz_fwd hβ h0 h1]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
lemma re_im_bwd (hβ : 0 ≤ β) {y : ℝ} (h0 : T ≤ y) (h1 : y ≤ 2 * T) :
    (kz T β y).re = 2 * T - y ∧ (kz T β y).im = 0 := by
  have := kz_bwd hβ (T := T) (s := 2 * T - y) (by linarith) (by linarith)
  rw [sub_sub_cancel] at this
  rw [this]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩

lemma sqF_eq {σ σ' a b c d s u : ℝ} (h1 : (kz T β σ).re = a ∧ (kz T β σ).im = b)
    (h2 : (kz T β σ').re = c ∧ (kz T β σ').im = d) (hs : |a - c| = s)
    (hu : (if σ' ≤ σ then β else 0) + (b - d) = u) : sqF j T β σ σ' = j s u := by
  simp only [sqF, pS, pU, h1.1, h1.2, h2.1, h2.2, hs, hu]

include hj hT hβ in
/-- The integral over the second point, first point on the forward leg. -/
lemma row_fwd {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ T) : HasI (sqF j T β x) 0 (2 * T + β)
    ((∫ v in (0 : ℝ)..x, j v β) + (∫ v in (0 : ℝ)..T - x, j v 0) +
      (∫ v in (0 : ℝ)..T - x, j v 0) + (∫ v in (0 : ℝ)..x, j v 0) +
      ∫ u in (0 : ℝ)..β, j x u) := by
  have hx := re_im_fwd hβ h0 h1
  refine (fold_pieces hj hT h0 h1 β 0 0 0 ?_ ?_ ?_ ?_).add ?_
  · intro y hy
    exact sqF_eq hx (re_im_fwd hβ hy.1.le (hy.2.le.trans h1)) (abs_of_pos (by linarith [hy.2]))
      (by rw [ite_eq_left hy.2.le]; ring)
  · intro y hy
    exact sqF_eq hx (re_im_fwd hβ (h0.trans hy.1.le) hy.2.le)
      (by rw [abs_of_neg (by linarith [hy.1])]; ring)
      (by rw [ite_eq_right (not_le.mpr hy.1)]; ring)
  · intro y hy
    exact sqF_eq hx (re_im_bwd hβ hy.1.le (by linarith [hy.2]))
      (by rw [abs_of_neg (by linarith [hy.2])]; ring)
      (by rw [ite_eq_right (not_le.mpr (by linarith [hy.1]))]; ring)
  · intro y hy
    exact sqF_eq hx (re_im_bwd hβ (by linarith [hy.1]) hy.2.le)
      (by rw [abs_of_pos (by linarith [hy.1])]; ring)
      (by rw [ite_eq_right (not_le.mpr (by linarith [hy.1]))]; ring)
  · have := HasI.piece (F := sqF j T β x) (g := fun y => j x (y - 2 * T))
      (by linarith : 2 * T ≤ 2 * T + β) ((cont2 hj x).comp (continuous_id.sub continuous_const))
      fun y hy => by
        have e : y = 2 * T + (y - 2 * T) := by ring
        have h2 := kz_leg_re (T := T) (β := β) (y := y - 2 * T) (by linarith [hy.1])
        have h3 := kz_leg_im (T := T) (β := β) (y := y - 2 * T) (by linarith [hy.1])
          (by linarith [hy.2])
        rw [← e] at h2 h3
        exact sqF_eq hx ⟨h2, h3⟩ (by rw [sub_zero, abs_of_nonneg h0])
          (by rw [ite_eq_right (not_le.mpr (by linarith [hy.1]))]; ring)
    refine this.val ?_
    simp

include hj hT hβ in
/-- The integral over the second point, first point on the backward leg. -/
lemma row_bwd {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ T) : HasI (sqF j T β (2 * T - x)) 0 (2 * T + β)
    ((∫ v in (0 : ℝ)..x, j v β) + (∫ v in (0 : ℝ)..T - x, j v β) +
      (∫ v in (0 : ℝ)..T - x, j v β) + (∫ v in (0 : ℝ)..x, j v 0) +
      ∫ u in (0 : ℝ)..β, j x u) := by
  have hx : (kz T β (2 * T - x)).re = x ∧ (kz T β (2 * T - x)).im = 0 := by
    have := re_im_bwd hβ (T := T) (y := 2 * T - x) (by linarith) (by linarith)
    rwa [sub_sub_cancel] at this
  refine (fold_pieces hj hT h0 h1 β β β 0 ?_ ?_ ?_ ?_).add ?_
  · intro y hy
    exact sqF_eq hx (re_im_fwd hβ hy.1.le (hy.2.le.trans h1)) (abs_of_pos (by linarith [hy.2]))
      (by rw [ite_eq_left (by linarith [hy.2])]; ring)
  · intro y hy
    exact sqF_eq hx (re_im_fwd hβ (h0.trans hy.1.le) hy.2.le)
      (by rw [abs_of_neg (by linarith [hy.1])]; ring)
      (by rw [ite_eq_left (by linarith [hy.2])]; ring)
  · intro y hy
    exact sqF_eq hx (re_im_bwd hβ hy.1.le (by linarith [hy.2]))
      (by rw [abs_of_neg (by linarith [hy.2])]; ring)
      (by rw [ite_eq_left hy.2.le]; ring)
  · intro y hy
    exact sqF_eq hx (re_im_bwd hβ (by linarith [hy.1]) hy.2.le)
      (by rw [abs_of_pos (by linarith [hy.1])]; ring)
      (by rw [ite_eq_right (not_le.mpr hy.1)]; ring)
  · have := HasI.piece (F := sqF j T β (2 * T - x)) (g := fun y => j x (y - 2 * T))
      (by linarith : 2 * T ≤ 2 * T + β) ((cont2 hj x).comp (continuous_id.sub continuous_const))
      fun y hy => by
        have e : y = 2 * T + (y - 2 * T) := by ring
        have h2 := kz_leg_re (T := T) (β := β) (y := y - 2 * T) (by linarith [hy.1])
        have h3 := kz_leg_im (T := T) (β := β) (y := y - 2 * T) (by linarith [hy.1])
          (by linarith [hy.2])
        rw [← e] at h2 h3
        exact sqF_eq hx ⟨h2, h3⟩ (by rw [sub_zero, abs_of_nonneg h0])
          (by rw [ite_eq_right (not_le.mpr (by linarith [hy.1]))]; ring)
    refine this.val ?_
    simp

include hj hT hβ in
/-- The integral over the second point, first point on the imaginary leg. -/
lemma row_leg {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ β) : HasI (sqF j T β (2 * T + y)) 0 (2 * T + β)
    ((∫ v in (0 : ℝ)..T, j v (β - y)) + (∫ v in (0 : ℝ)..T, j v (β - y)) +
      ((∫ u in (0 : ℝ)..y, j 0 (β - u)) + ∫ u in (0 : ℝ)..β - y, j 0 u)) := by
  have hx : (kz T β (2 * T + y)).re = 0 ∧ (kz T β (2 * T + y)).im = -y :=
    ⟨kz_leg_re h0, kz_leg_im h0 h1⟩
  have hleg : ∀ t, 2 * T ≤ t → t ≤ 2 * T + β →
      (kz T β t).re = 0 ∧ (kz T β t).im = -(t - 2 * T) := fun t ht ht' => by
    have e : t = 2 * T + (t - 2 * T) := by ring
    have h2 := kz_leg_re (T := T) (β := β) (y := t - 2 * T) (by linarith)
    have h3 := kz_leg_im (T := T) (β := β) (y := t - 2 * T) (by linarith) (by linarith)
    rw [← e] at h2 h3
    exact ⟨h2, h3⟩
  have p1 := HasI.piece (F := sqF j T β (2 * T + y)) hT (cont1 hj (β - y)) fun t ht =>
    sqF_eq hx (re_im_fwd hβ ht.1.le ht.2.le) (by rw [zero_sub, abs_neg, abs_of_pos ht.1])
      (by rw [ite_eq_left (by linarith [ht.2])]; ring)
  have p2 := HasI.piece (F := sqF j T β (2 * T + y)) (by linarith : T ≤ 2 * T)
    ((cont1 hj (β - y)).comp (continuous_const.sub continuous_id)) fun t ht =>
    (sqF_eq hx (re_im_bwd hβ ht.1.le ht.2.le)
      (by rw [zero_sub, abs_neg, abs_of_pos (by linarith [ht.2])])
      (by rw [ite_eq_left (by linarith [ht.2])]; ring) : _ = j (2 * T - t) (β - y))
  have p3 := HasI.piece (F := sqF j T β (2 * T + y)) (by linarith : 2 * T ≤ 2 * T + y)
    ((cont2 hj 0).comp ((continuous_const (y := β)).sub
      ((continuous_const (y := 2 * T + y)).sub continuous_id))) fun t ht =>
    (sqF_eq hx (hleg t ht.1.le (by linarith [ht.2])) (by simp)
      (by rw [ite_eq_left ht.2.le]; ring) : _ = j 0 (β - (2 * T + y - t)))
  have p4 := HasI.piece (F := sqF j T β (2 * T + y)) (by linarith : 2 * T + y ≤ 2 * T + β)
    ((cont2 hj 0).comp (continuous_id.sub (continuous_const (y := 2 * T + y)))) fun t ht =>
    (sqF_eq hx (hleg t (by linarith [ht.1]) ht.2.le) (by simp)
      (by rw [ite_eq_right (not_le.mpr ht.1)]; ring) : _ = j 0 (t - (2 * T + y)))
  refine ((p1.add (p2.val ?_)).add ((p3.val ?_).add (p4.val ?_)))
  · have := intervalIntegral.integral_comp_sub_left (a := T) (b := 2 * T)
      (fun v => j v (β - y)) (2 * T)
    refine this.trans ?_
    congr 1 <;> ring
  · have := intervalIntegral.integral_comp_sub_left (a := 2 * T) (b := 2 * T + y)
      (fun u => j 0 (β - u)) (2 * T + y)
    refine this.trans ?_
    congr 1 <;> ring
  · have := intervalIntegral.integral_comp_sub_right (a := 2 * T + y) (b := 2 * T + β)
      (fun u => j 0 u) (2 * T + y)
    refine this.trans ?_
    congr 1 <;> ring

include hj hT hβ in
/-- **The square of the parameters in pieces.** -/
theorem square_eq : (∫ σ in (0 : ℝ)..2 * T + β, ∫ σ' in (0 : ℝ)..2 * T + β, sqF j T β σ σ') =
    4 * (∫ x in (0 : ℝ)..T, ((∫ v in (0 : ℝ)..x, (j v β + j v 0)) + ∫ u in (0 : ℝ)..β, j x u)) +
      ∫ y in (0 : ℝ)..β, ∫ u in (0 : ℝ)..y, (j 0 (β - u) + j 0 u) := by
  set A : ℝ → ℝ := fun x => ∫ v in (0 : ℝ)..x, j v β with hA
  set B : ℝ → ℝ := fun x => ∫ v in (0 : ℝ)..x, j v 0 with hB
  set C : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..β, j x u with hC
  set E : ℝ → ℝ := fun y => ∫ v in (0 : ℝ)..T, j v (β - y) with hE
  set F : ℝ → ℝ := fun y => ∫ u in (0 : ℝ)..y, j 0 (β - u) with hF
  set G : ℝ → ℝ := fun y => ∫ u in (0 : ℝ)..y, j 0 u with hG
  have prim : ∀ {g : ℝ → ℝ}, Continuous g → Continuous fun x => ∫ v in (0 : ℝ)..x, g v :=
    fun hg => intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
  have cA : Continuous A := prim (cont1 hj β)
  have cB : Continuous B := prim (cont1 hj 0)
  have cC : Continuous C :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj 0 β
  have cE : Continuous E :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y v => j v (β - y))
      (hj.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst))) 0 T
  have cF : Continuous F := prim ((cont2 hj 0).comp (continuous_const.sub continuous_id))
  have cG : Continuous G := prim (cont2 hj 0)
  have cr : ∀ c : ℝ, Continuous fun x : ℝ => c - x := fun c => continuous_const.sub continuous_id
  have ii : ∀ {g : ℝ → ℝ}, Continuous g → ∀ a b, IntervalIntegrable g volume a b :=
    fun hg a b => hg.intervalIntegrable a b
  have refl : ∀ (g : ℝ → ℝ) (c : ℝ), (∫ x in (0 : ℝ)..c, g (c - x)) = ∫ x in (0 : ℝ)..c, g x := by
    intro g c
    simp
  -- the three rows
  set R₁ : ℝ → ℝ := fun x => A x + B (T - x) + B (T - x) + B x + C x with hR₁
  set R₂ : ℝ → ℝ := fun x => A x + A (T - x) + A (T - x) + B x + C x with hR₂
  set R₃ : ℝ → ℝ := fun y => E y + E y + (F y + G (β - y)) with hR₃
  have c1 : Continuous R₁ := (((cA.add (cB.comp (cr T))).add (cB.comp (cr T))).add cB).add cC
  have c2 : Continuous R₂ := (((cA.add (cA.comp (cr T))).add (cA.comp (cr T))).add cB).add cC
  have c3 : Continuous R₃ := (cE.add cE).add (cF.add (cG.comp (cr β)))
  have q1 := HasI.piece (F := fun σ => ∫ σ' in (0 : ℝ)..2 * T + β, sqF j T β σ σ') hT c1
    fun σ hσ => (row_fwd hj hT hβ hσ.1.le hσ.2.le).2
  have q2 := HasI.piece (F := fun σ => ∫ σ' in (0 : ℝ)..2 * T + β, sqF j T β σ σ')
    (by linarith : T ≤ 2 * T) (c2.comp (cr (2 * T))) fun σ hσ => by
      have := (row_bwd hj hT hβ (x := 2 * T - σ) (by linarith [hσ.2]) (by linarith [hσ.1])).2
      rwa [sub_sub_cancel] at this
  have q3 := HasI.piece (F := fun σ => ∫ σ' in (0 : ℝ)..2 * T + β, sqF j T β σ σ')
    (by linarith : 2 * T ≤ 2 * T + β) (c3.comp (continuous_id.sub (continuous_const (y := 2 * T))))
    fun σ hσ => by
      have := (row_leg hj hT hβ (y := σ - 2 * T) (by linarith [hσ.1]) (by linarith [hσ.2])).2
      rwa [add_sub_cancel] at this
  rw [((q1.add q2).add q3).2]
  have s2 : (∫ y in T..2 * T, (R₂ ∘ fun x => 2 * T - x) y) = ∫ x in (0 : ℝ)..T, R₂ x := by
    have := intervalIntegral.integral_comp_sub_left (a := T) (b := 2 * T) R₂ (2 * T)
    refine this.trans ?_
    congr 1 <;> ring
  have s3 : (∫ y in 2 * T..2 * T + β, (R₃ ∘ (id - fun _ => 2 * T)) y) =
      ∫ x in (0 : ℝ)..β, R₃ x := by
    have := intervalIntegral.integral_comp_sub_right (a := 2 * T) (b := 2 * T + β) R₃ (2 * T)
    refine this.trans ?_
    congr 1 <;> ring
  have s1 : (∫ x in (0 : ℝ)..T, R₁ x) = (∫ x in (0 : ℝ)..T, A x) + 3 * (∫ x in (0 : ℝ)..T, B x) +
      ∫ x in (0 : ℝ)..T, C x := by
    have hb := ii (cB.comp (cr T)) 0 T
    have hb' : (∫ x in (0 : ℝ)..T, (B ∘ fun x => T - x) x) = ∫ x in (0 : ℝ)..T, B x := refl B T
    have : ∀ x, R₁ x = A x + 2 * (B ∘ fun x => T - x) x + B x + C x := fun x => by
      simp only [hR₁, Function.comp]; ring
    simp only [this]
    rw [intervalIntegral.integral_add ((((ii cA 0 T).add (hb.const_mul 2))).add (ii cB 0 T))
      (ii cC 0 T), intervalIntegral.integral_add ((ii cA 0 T).add (hb.const_mul 2)) (ii cB 0 T),
      intervalIntegral.integral_add (ii cA 0 T) (hb.const_mul 2),
      intervalIntegral.integral_const_mul, hb']
    ring
  have s2' : (∫ x in (0 : ℝ)..T, R₂ x) = 3 * (∫ x in (0 : ℝ)..T, A x) + (∫ x in (0 : ℝ)..T, B x) +
      ∫ x in (0 : ℝ)..T, C x := by
    have hb := ii (cA.comp (cr T)) 0 T
    have hb' : (∫ x in (0 : ℝ)..T, (A ∘ fun x => T - x) x) = ∫ x in (0 : ℝ)..T, A x := refl A T
    have : ∀ x, R₂ x = A x + 2 * (A ∘ fun x => T - x) x + B x + C x := fun x => by
      simp only [hR₂, Function.comp]; ring
    simp only [this]
    rw [intervalIntegral.integral_add ((((ii cA 0 T).add (hb.const_mul 2))).add (ii cB 0 T))
      (ii cC 0 T), intervalIntegral.integral_add ((ii cA 0 T).add (hb.const_mul 2)) (ii cB 0 T),
      intervalIntegral.integral_add (ii cA 0 T) (hb.const_mul 2),
      intervalIntegral.integral_const_mul, hb']
    ring
  have hEC : (∫ y in (0 : ℝ)..β, E y) = ∫ x in (0 : ℝ)..T, C x := by
    have h1 : (∫ y in (0 : ℝ)..β, E y) = ∫ y in (0 : ℝ)..β, ∫ v in (0 : ℝ)..T, j v y :=
      refl (fun y => ∫ v in (0 : ℝ)..T, j v y) β
    rw [h1]
    refine intervalIntegral_intervalIntegral_swap (F := fun y v => j v y) ?_
    have : Continuous (Function.uncurry fun y v => j v y) :=
      hj.comp (continuous_snd.prodMk continuous_fst)
    exact (this.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have s3' : (∫ x in (0 : ℝ)..β, R₃ x) = 2 * (∫ x in (0 : ℝ)..T, C x) +
      ((∫ y in (0 : ℝ)..β, F y) + ∫ y in (0 : ℝ)..β, G y) := by
    have hb := ii (cG.comp (cr β)) 0 β
    have hb' : (∫ x in (0 : ℝ)..β, (G ∘ fun x => β - x) x) = ∫ x in (0 : ℝ)..β, G x := refl G β
    have : ∀ x, R₃ x = 2 * E x + (F x + (G ∘ fun x => β - x) x) := fun x => by
      simp only [hR₃, Function.comp]; ring
    simp only [this]
    rw [intervalIntegral.integral_add ((ii cE 0 β).const_mul 2) ((ii cF 0 β).add hb),
      intervalIntegral.integral_add (ii cF 0 β) hb, intervalIntegral.integral_const_mul, hb', hEC]
  rw [s2, s3, s1, s2', s3']
  have t1 : (∫ x in (0 : ℝ)..T, ((∫ v in (0 : ℝ)..x, (j v β + j v 0)) + ∫ u in (0 : ℝ)..β, j x u)) =
      (∫ x in (0 : ℝ)..T, A x) + (∫ x in (0 : ℝ)..T, B x) + ∫ x in (0 : ℝ)..T, C x := by
    have : ∀ x, (∫ v in (0 : ℝ)..x, (j v β + j v 0)) + (∫ u in (0 : ℝ)..β, j x u) =
        A x + B x + C x := fun x => by
      rw [intervalIntegral.integral_add (ii (cont1 hj β) 0 x) (ii (cont1 hj 0) 0 x)]
    simp only [this]
    rw [intervalIntegral.integral_add ((ii cA 0 T).add (ii cB 0 T)) (ii cC 0 T),
      intervalIntegral.integral_add (ii cA 0 T) (ii cB 0 T)]
  have t2 : (∫ y in (0 : ℝ)..β, ∫ u in (0 : ℝ)..y, (j 0 (β - u) + j 0 u)) =
      (∫ y in (0 : ℝ)..β, F y) + ∫ y in (0 : ℝ)..β, G y := by
    have : ∀ y, (∫ u in (0 : ℝ)..y, (j 0 (β - u) + j 0 u)) = F y + G y := fun y =>
      intervalIntegral.integral_add
        (ii ((cont2 hj 0).comp (continuous_const.sub continuous_id)) 0 y) (ii (cont2 hj 0) 0 y)
    simp only [this]
    exact intervalIntegral.integral_add (ii cF 0 β) (ii cG 0 β)
  rw [t1, t2]
  ring

end square

/-! ## The class of the kernel -/

lemma cont_modeJ {M : ℕ} (z w : Fin M → ℂ) (β : ℝ) :
    Continuous fun p : ℝ × ℝ => modeJ z w β p.1 p.2 := by
  unfold modeJ gu
  fun_prop

lemma cont_kz (T β : ℝ) : Continuous (kz T β) := by unfold kz; fun_prop

lemma norm_modeF {M : ℕ} (T β : ℝ) (z w : Fin M → ℂ) (q : ℝ × ℝ) :
    ‖modeF T β z w q‖ = ‖modeJ z w β (pS T β q) (pU T β q)‖ := by
  have h : ‖pσ q‖ = 1 := by unfold pσ; split_ifs <;> simp
  rw [modeF, norm_mul, h, one_mul]
  split_ifs
  · rfl
  · exact Complex.norm_conj _

lemma measurable_pS (T β : ℝ) : Measurable (pS T β) := by
  have h := (cont_kz T β).measurable
  exact continuous_abs.measurable.comp ((Complex.measurable_re.comp (h.comp measurable_fst)).sub
    (Complex.measurable_re.comp (h.comp measurable_snd)))

lemma measurable_pU (T β : ℝ) : Measurable (pU T β) := by
  have h := (cont_kz T β).measurable
  exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
    measurable_const).add ((Complex.measurable_im.comp (h.comp measurable_fst)).sub
      (Complex.measurable_im.comp (h.comp measurable_snd)))

lemma measurable_re_kz (T β : ℝ) : Measurable fun s => (kz T β s).re :=
  Complex.measurable_re.comp (cont_kz T β).measurable

lemma measurableSet_later (T β : ℝ) : MeasurableSet {q | Later T β q} := by
  have h := measurable_re_kz T β
  have h1 : Measurable fun q : ℝ × ℝ => (kz T β q.1).re := h.comp measurable_fst
  have h2 : Measurable fun q : ℝ × ℝ => (kz T β q.2).re := h.comp measurable_snd
  have h3 : MeasurableSet {q : ℝ × ℝ | (kz T β q.2).re < (kz T β q.1).re} := measurableSet_lt h2 h1
  have h4 : MeasurableSet {q : ℝ × ℝ | (kz T β q.2).re ≤ (kz T β q.1).re} := measurableSet_le h2 h1
  have h4' : MeasurableSet {q : ℝ × ℝ | (kz T β q.1).re ≤ (kz T β q.2).re} :=
    measurableSet_le h1 h2
  have h5 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} := measurableSet_le measurable_snd measurable_fst
  have e : {q | Later T β q} = {q : ℝ × ℝ | (kz T β q.2).re < (kz T β q.1).re} ∪
      (({q : ℝ × ℝ | (kz T β q.2).re ≤ (kz T β q.1).re} ∩
        {q : ℝ × ℝ | (kz T β q.1).re ≤ (kz T β q.2).re}) ∩ {q : ℝ × ℝ | q.2 ≤ q.1}) := by
    ext q
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Later, le_antisymm_iff]
  rw [e]
  exact h3.union ((h4.inter h4').inter h5)

lemma measurable_pσ : Measurable pσ :=
  Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
    measurable_const

lemma measurable_at {f : ℝ × ℝ → ℂ} (hf : Continuous f) (T β : ℝ) :
    Measurable fun q => f (pS T β q, pU T β q) :=
  hf.measurable.comp ((measurable_pS T β).prodMk (measurable_pU T β))

lemma measurable_modeF {M : ℕ} (T β : ℝ) (z w : Fin M → ℂ) : Measurable (modeF T β z w) := by
  classical
  have hJ := measurable_at (cont_modeJ z w β) T β
  have hJ' := measurable_at (Complex.continuous_conj.comp (cont_modeJ z w β)) T β
  have h : Measurable fun q => if Later T β q then modeJ z w β (pS T β q) (pU T β q) else
      conj (modeJ z w β (pS T β q) (pU T β q)) := Measurable.ite (measurableSet_later T β) hJ hJ'
  refine (congrArg Measurable (funext fun q => ?_)).mp (measurable_pσ.mul h)
  simp only [modeF, Pi.mul_apply]

lemma modeF_bdd {M : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β) (z w : Fin M → ℂ) :
    ∃ C, ∀ q, ‖modeF T β z w q‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_Icc (a := -β) (b := 2 * β))).exists_bound_of_continuousOn
      (cont_modeJ z w β).continuousOn
  have hr : ∀ s, 0 ≤ (kz T β s).re ∧ (kz T β s).re ≤ T := fun s => by
    rw [kz_re]
    refine ⟨le_max_left _ _, max_le hT ?_⟩
    rcases le_total s T with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hi : ∀ s, -β ≤ (kz T β s).im ∧ (kz T β s).im ≤ 0 := fun s => by
    rw [kz_im]
    exact ⟨neg_le_neg (min_le_left _ _), neg_nonpos.mpr (le_min hβ (le_max_left _ _))⟩
  refine ⟨C, fun q => ?_⟩
  rw [norm_modeF]
  refine hC (pS T β q, pU T β q) ⟨⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · linarith [(hr q.1).1, (hr q.2).2]
  · linarith [(hr q.1).2, (hr q.2).1]
  · show -β ≤ pU T β q
    unfold pU; split_ifs <;> linarith [(hi q.1).1, (hi q.2).2]
  · show pU T β q ≤ 2 * β
    unfold pU; split_ifs <;> linarith [(hi q.1).2, (hi q.2).1]

variable {M : ℕ} (hT : 0 < T) (hβ : 0 ≤ β) (z w : Fin M → ℂ)

/-- The function of the modes as a bounded measurable function on `C × C`. -/
def modeB : BM (CT (kel hT hβ)) :=
  ⟨⟨fun q => modeF T β z w (q.1.1, q.2.1), memℓp_infty (by
      obtain ⟨C, hC⟩ := modeF_bdd hT.le hβ z w
      exact ⟨C, by rintro _ ⟨q, rfl⟩; exact hC _⟩)⟩,
    (measurable_modeF T β z w).comp ((measurable_subtypeVal.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd))⟩

/-- **The class of the kernel of the modes in `L¹(C × C)`.** -/
def modeL : L1C (kel hT hβ) := inc (kel hT hβ) (modeB hT hβ z w)

/-- The weighted kernel of the class is `modeK`. -/
theorem ker_modeL : ker (kel hT hβ) (modeL hT hβ z w) =ᵐ[cm2 (kel hT hβ)] modeK hT hβ z w := by
  filter_upwards [ker_inc (kel hT hβ) (modeB hT hβ z w), ae_mem_Icc (kel hT hβ)] with q hq hm
  refine hq.trans ?_
  rw [kerOf, dite_eq_left hm]
  rfl

/-- The norm of a bounded function in `L¹(C × C)` as an iterated integral. -/
lemma norm_inc_kel (f : BM (CT (kel hT hβ))) {g : ℝ → ℝ → ℝ}
    (hg : ∀ s s' : CT (kel hT hβ), ‖f.1 (s, s')‖ = g s.1 s'.1) :
    ‖inc (kel hT hβ) f‖ = ∫ σ in (0 : ℝ)..2 * T + β, ∫ σ' in (0 : ℝ)..2 * T + β, g σ σ' := by
  have h1 : ‖inc (kel hT hβ) f‖ =
      ∫ q, ‖extB (kel hT hβ) f q‖ ∂(arc (kel hT hβ)).prod (arc (kel hT hβ)) := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae ((coe_inc (kel hT hβ) f).fun_comp norm)
  have hn : ∀ s, ‖(kel hT hβ).dz s‖ = 1 := norm_kdz T
  have h2 : ∀ᵐ q ∂cm2 (kel hT hβ), ‖extB (kel hT hβ) f q‖ = g q.1 q.2 := by
    filter_upwards [ae_mem_Icc (kel hT hβ)] with q hm
    exact (congrArg norm (extB_of_mem (kel hT hβ) f ⟨q.1, hm.1⟩ ⟨q.2, hm.2⟩)).trans
      (hg ⟨q.1, hm.1⟩ ⟨q.2, hm.2⟩)
  have hi : Integrable (fun q : ℝ × ℝ => g q.1 q.2) (cm2 (kel hT hβ)) := by
    have h3 := (integrable_arc_iff (kel hT hβ)).mp (integrable_extB (kel hT hβ) f).norm
    simp only [hn, one_mul, one_smul] at h3
    exact h3.congr h2
  have hab : (0 : ℝ) ≤ 2 * T + β := by linarith
  have e : ∀ F : ℝ → ℝ, ∫ s, F s ∂cm (kel hT hβ) = ∫ s in (0 : ℝ)..2 * T + β, F s := fun F =>
    (intervalIntegral.integral_of_le hab).symm
  rw [h1, integral_arc]
  simp only [hn, one_mul]
  rw [integral_congr_ae h2, integral_prod _ hi, e]
  exact intervalIntegral.integral_congr fun s _ => e _

/-- **The norm of the kernel of modes** in terms of `J(s, u) = ∑ w_k g_u(z_k) e^{-i z_k s}`. -/
theorem norm_modeL : ‖modeL hT hβ z w‖ = NJ T β (modeJ z w β) := by
  have h1 := norm_inc_kel hT hβ (modeB hT hβ z w)
    (g := sqF (fun s u => ‖modeJ z w β s u‖) T β) fun s s' => norm_modeF T β z w (s.1, s'.1)
  exact h1.trans (square_eq (j := fun s u => ‖modeJ z w β s u‖) (cont_modeJ z w β).norm hT.le hβ)

end

end ImpurityComplexity.Hyb
