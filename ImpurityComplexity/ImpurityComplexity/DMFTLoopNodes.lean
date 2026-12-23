import ImpurityComplexity.DMFTLoopGrid
import ImpurityComplexity.DMFTModesDef

/-!
# A grid of pairs of contour points

`NJ_grid`: for a function `f(s, u)` that is Hölder continuous on `[0, T] × [0, β]`, the norm `NJ` on
the contour is at most `(2T + β)²` times a weighted mean, or root mean square, of its values at `n²`
pairs of contour points plus the variation in a cell. The weights are the shares of the cells in the
area `(2T + β)²` of `C × C`, so the grid costs no constant, and the first point of each pair is
later in physical time, where the kernel of modes is complex linear in their weights.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology

/-! ### The norm as a positive linear functional -/

/-- The integrals of `NJ` for a real function. -/
def NR (T β : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  4 * (∫ x in (0 : ℝ)..T, ((∫ v in (0 : ℝ)..x, (F v β + F v 0)) + ∫ u in (0 : ℝ)..β, F x u)) +
  ∫ y in (0 : ℝ)..β, ∫ u in (0 : ℝ)..y, (F 0 (β - u) + F 0 u)

lemma NJ_eq (T β : ℝ) (f : ℝ → ℝ → ℂ) : NJ T β f = NR T β fun s u => ‖f s u‖ := rfl

/-- Bounded measurable functions. -/
def Bdm (F : ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun q : ℝ × ℝ => F q.1 q.2) ∧ ∃ C, ∀ s u, |F s u| ≤ C

lemma ii_of_bdd {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (a b : ℝ) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => hC x)

namespace Bdm

variable {F G : ℝ → ℝ → ℝ} (hF : Bdm F) (hG : Bdm G) {T β : ℝ}

include hF in
lemma left (b x y : ℝ) : IntervalIntegrable (fun v => F v b) volume x y := by
  obtain ⟨C, hC⟩ := hF.2
  exact ii_of_bdd (hF.1.comp (measurable_id.prodMk measurable_const)) (fun v => hC v b) x y

include hF in
lemma right (s x y : ℝ) : IntervalIntegrable (fun u => F s u) volume x y := by
  obtain ⟨C, hC⟩ := hF.2
  exact ii_of_bdd (hF.1.comp (measurable_const.prodMk measurable_id)) (fun u => hC s u) x y

include hF in
lemma refl (s b x y : ℝ) : IntervalIntegrable (fun u => F s (b - u)) volume x y := by
  obtain ⟨C, hC⟩ := hF.2
  exact ii_of_bdd (hF.1.comp (measurable_const.prodMk (measurable_const.sub measurable_id)))
    (fun u => hC s (b - u)) x y

include hF in
lemma out1 : IntervalIntegrable (fun x => ∫ v in (0 : ℝ)..x, (F v β + F v 0)) volume 0 T :=
  (intervalIntegral.continuous_primitive
    (fun x y => (hF.left β x y).add (hF.left 0 x y)) 0).intervalIntegrable 0 T

include hF in
lemma out2 : IntervalIntegrable (fun x => ∫ u in (0 : ℝ)..β, F x u) volume 0 T := by
  obtain ⟨C, hC⟩ := hF.2
  refine ii_of_bdd (C := C * |β - 0|) ?_ (fun x => by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hC x u) 0 T
  have h := fun s : Set ℝ => (hF.1.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict s)).measurable
  simp only [intervalIntegral]
  exact (h (Set.Ioc 0 β)).sub (h (Set.Ioc β 0))

include hF in
lemma out3 : IntervalIntegrable (fun y => ∫ u in (0 : ℝ)..y, (F 0 (β - u) + F 0 u)) volume 0 β :=
  (intervalIntegral.continuous_primitive
    (fun x y => (hF.refl 0 β x y).add (hF.right 0 x y)) 0).intervalIntegrable 0 β

include hF hG in
lemma add : Bdm fun s u => F s u + G s u := by
  obtain ⟨C, hC⟩ := hF.2
  obtain ⟨D, hD⟩ := hG.2
  exact ⟨hF.1.add hG.1, C + D, fun s u => (abs_add_le _ _).trans (add_le_add (hC s u) (hD s u))⟩

include hF in
lemma mul (c : ℝ) : Bdm fun s u => c * F s u := by
  obtain ⟨C, hC⟩ := hF.2
  exact ⟨hF.1.const_mul c, |c| * C, fun s u => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC s u) (abs_nonneg c)⟩

lemma const (c : ℝ) : Bdm fun _ _ => c := ⟨measurable_const, |c|, fun _ _ => le_rfl⟩

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℝ} (hF : ∀ j, Bdm (F j)) :
    Bdm fun x u => ∑ j ∈ s, F j x u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a).add ih

end Bdm

lemma NR_add {F G : ℝ → ℝ → ℝ} (hF : Bdm F) (hG : Bdm G) (T β : ℝ) :
    NR T β (fun s u => F s u + G s u) = NR T β F + NR T β G := by
  have e1 : ∀ x, (∫ v in (0 : ℝ)..x, (F v β + G v β + (F v 0 + G v 0))) =
      (∫ v in (0 : ℝ)..x, (F v β + F v 0)) + ∫ v in (0 : ℝ)..x, (G v β + G v 0) := fun x => by
    rw [← intervalIntegral.integral_add ((hF.left β 0 x).add (hF.left 0 0 x))
      ((hG.left β 0 x).add (hG.left 0 0 x))]
    exact intervalIntegral.integral_congr fun v _ => by ring
  have e2 : ∀ x, (∫ u in (0 : ℝ)..β, (F x u + G x u)) =
      (∫ u in (0 : ℝ)..β, F x u) + ∫ u in (0 : ℝ)..β, G x u := fun x =>
    intervalIntegral.integral_add (hF.right x 0 β) (hG.right x 0 β)
  have e3 : ∀ y, (∫ u in (0 : ℝ)..y, (F 0 (β - u) + G 0 (β - u) + (F 0 u + G 0 u))) =
      (∫ u in (0 : ℝ)..y, (F 0 (β - u) + F 0 u)) + ∫ u in (0 : ℝ)..y, (G 0 (β - u) + G 0 u) :=
    fun y => by
    rw [← intervalIntegral.integral_add ((hF.refl 0 β 0 y).add (hF.right 0 0 y))
      ((hG.refl 0 β 0 y).add (hG.right 0 0 y))]
    exact intervalIntegral.integral_congr fun v _ => by ring
  simp only [NR, e1, e2, e3]
  rw [intervalIntegral.integral_add hF.out3 hG.out3,
    intervalIntegral.integral_add (hF.out1.add hG.out1) (hF.out2.add hG.out2),
    intervalIntegral.integral_add hF.out1 hG.out1, intervalIntegral.integral_add hF.out2 hG.out2,
    intervalIntegral.integral_add hF.out1 hF.out2, intervalIntegral.integral_add hG.out1 hG.out2]
  ring

lemma NR_mul (T β c : ℝ) (F : ℝ → ℝ → ℝ) : NR T β (fun s u => c * F s u) = c * NR T β F := by
  simp only [NR, ← mul_add, intervalIntegral.integral_const_mul]
  ring

lemma NR_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℝ} (hF : ∀ j, Bdm (F j)) (T β : ℝ) :
    NR T β (fun x u => ∑ j ∈ s, F j x u) = ∑ j ∈ s, NR T β (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NR]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [NR_add (hF a) (Bdm.sum s hF), ih]

/-- The area of `C × C`. -/
lemma NR_one (T β : ℝ) : NR T β (fun _ _ => 1) = (2 * T + β) ^ 2 := by
  have e : ∀ x : ℝ, (∫ _v in (0 : ℝ)..x, ((1 : ℝ) + 1)) = 2 * x := fun x => by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have e2 : (∫ _v in (0 : ℝ)..β, (1 : ℝ)) = β := by simp
  simp only [NR, e, e2]
  have hi : IntervalIntegrable (fun x : ℝ => 2 * x) volume 0 T :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma int_mono {a : ℝ} (ha : 0 ≤ a) {f g : ℝ → ℝ} (hf : ∀ x ∈ Set.Ioc 0 a, 0 ≤ f x)
    (hg : IntervalIntegrable g volume 0 a) (h : ∀ x ∈ Set.Ioc 0 a, f x ≤ g x) :
    ∫ x in (0 : ℝ)..a, f x ≤ ∫ x in (0 : ℝ)..a, g x := by
  rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
  exact integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hf))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hg)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall h))

lemma int_nonneg {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Ioc 0 a, 0 ≤ f x) :
    0 ≤ ∫ x in (0 : ℝ)..a, f x := by
  rw [intervalIntegral.integral_of_le ha]
  exact setIntegral_nonneg measurableSet_Ioc hf

/-- The functional is monotone; the smaller function only has to be nonnegative. -/
lemma NR_mono {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β) {F G : ℝ → ℝ → ℝ} (h0 : ∀ s u, 0 ≤ F s u)
    (hG : Bdm G) (h : ∀ s ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 β, F s u ≤ G s u) :
    NR T β F ≤ NR T β G := by
  have hβ' : β ∈ Set.Icc 0 β := ⟨hβ, le_rfl⟩
  have h0' : (0 : ℝ) ∈ Set.Icc 0 β := ⟨le_rfl, hβ⟩
  have hT0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  refine add_le_add (mul_le_mul_of_nonneg_left (int_mono hT (fun x hx => ?_)
    (hG.out1.add hG.out2) fun x hx => add_le_add ?_ ?_) (by norm_num))
    (int_mono hβ (fun y hy => ?_) hG.out3 fun y hy => ?_)
  · exact add_nonneg (int_nonneg hx.1.le fun v _ => add_nonneg (h0 _ _) (h0 _ _))
      (int_nonneg hβ fun u _ => h0 _ _)
  · refine int_mono hx.1.le (fun v _ => add_nonneg (h0 _ _) (h0 _ _))
      ((hG.left β 0 x).add (hG.left 0 0 x)) fun v hv => ?_
    have hv' : v ∈ Set.Icc 0 T := ⟨hv.1.le, hv.2.trans hx.2⟩
    exact add_le_add (h v hv' β hβ') (h v hv' 0 h0')
  · exact int_mono hβ (fun u _ => h0 _ _) (hG.right x 0 β) fun u hu =>
      h x ⟨hx.1.le, hx.2⟩ u ⟨hu.1.le, hu.2⟩
  · exact int_nonneg hy.1.le fun v _ => add_nonneg (h0 _ _) (h0 _ _)
  · refine int_mono hy.1.le (fun v _ => add_nonneg (h0 _ _) (h0 _ _))
      ((hG.refl 0 β 0 y).add (hG.right 0 0 y)) fun v hv => ?_
    have hv2 := hv.2.trans hy.2
    exact add_le_add (h 0 hT0 (β - v) ⟨by linarith, by linarith [hv.1]⟩)
      (h 0 hT0 v ⟨hv.1.le, hv2⟩)

/-! ### The cells -/

/-- The cell of `s ∈ [0, a]` among `n` cells of length `a/n`. -/
def cellIx {n : ℕ} (hn : 0 < n) (a s : ℝ) : Fin n := ⟨min ⌊s * n / a⌋₊ (n - 1), by omega⟩

lemma measurable_cellIx {n : ℕ} (hn : 0 < n) (a : ℝ) : Measurable (cellIx hn a) :=
  (measurable_from_top (f := fun k : ℕ => (⟨min k (n - 1), by omega⟩ : Fin n))).comp
    (Nat.measurable_floor.comp ((measurable_id.mul_const _).div_const _))

lemma cellIx_dist {n : ℕ} (hn : 0 < n) {a s : ℝ} (hs : s ∈ Set.Icc 0 a) :
    |s - (cellIx hn a s : ℕ) * a / n| ≤ a / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases (hs.1.trans hs.2).eq_or_lt with h | h
  · have : s = 0 := le_antisymm (h ▸ hs.2) hs.1
    simp [this, ← h]
  · set y := s * n / a with hy
    have hy0 : 0 ≤ y := div_nonneg (mul_nonneg hs.1 hn0.le) h.le
    have hyn : y ≤ n := by
      rw [hy, div_le_iff₀ h, mul_comm]; exact mul_le_mul_of_nonneg_left hs.2 hn0.le
    have h1 : |y - ((min ⌊y⌋₊ (n - 1) : ℕ) : ℝ)| ≤ 1 := by
      have a1 := Nat.floor_le hy0
      have a2 := Nat.lt_floor_add_one y
      rw [abs_le]
      rcases le_total ⌊y⌋₊ (n - 1) with h' | h'
      · rw [min_eq_left h']; constructor <;> linarith
      · rw [min_eq_right h', Nat.cast_sub hn, Nat.cast_one]
        have h2 : ((n - 1 : ℕ) : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h'
        rw [Nat.cast_sub hn, Nat.cast_one] at h2
        constructor <;> linarith
    have e : s - (cellIx hn a s : ℕ) * a / n = (y - ((min ⌊y⌋₊ (n - 1) : ℕ) : ℝ)) * (a / n) := by
      have : s = y * (a / n) := by rw [hy]; field_simp
      calc _ = y * (a / n) - ((min ⌊y⌋₊ (n - 1) : ℕ) : ℝ) * a / n := by
            rw [← this]; rfl
        _ = _ := by ring
    rw [e, abs_mul, abs_of_pos (div_pos h hn0)]
    exact mul_le_of_le_one_left (div_pos h hn0).le h1

/-! ### Points of the contour -/

/-- Every `(s, u) ∈ [0, T] × [0, β]` belongs to a pair of points of the contour whose first point is
    later in physical time. -/
lemma exists_later {T β s u : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) (hs : s ∈ Set.Icc 0 T)
    (hu : u ∈ Set.Icc 0 β) : ∃ p : ℝ × ℝ, p.1 ∈ Set.Icc 0 (2 * T + β) ∧
      p.2 ∈ Set.Icc 0 (2 * T + β) ∧ Later T β p ∧ pS T β p = s ∧ pU T β p = u := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hu0, hu1⟩ := hu
  have leg : ∀ v ∈ Set.Icc 0 β, (kz T β (2 * T + v)).re = 0 ∧ (kz T β (2 * T + v)).im = -v :=
    fun v hv => by
    have hv0 := hv.1
    have hv1 := hv.2
    constructor
    · rw [kz_re, max_eq_left ((min_le_right _ _).trans (by linarith))]
    · rw [kz_im, add_sub_cancel_left, max_eq_right hv0, min_eq_right hv1]
  rcases hs0.eq_or_lt with h | h
  · subst h
    have h1 := leg (β - u) ⟨by linarith, by linarith⟩
    have h2 := leg 0 ⟨le_rfl, hβ⟩
    rw [add_zero] at h2
    have e : 2 * T ≤ 2 * T + (β - u) := by linarith
    refine ⟨(2 * T + (β - u), 2 * T), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      Or.inr ⟨by rw [h1.1, h2.1], e⟩, ?_, ?_⟩
    · simp [pS, h1.1, h2.1]
    · simp only [pU, h1.2, h2.2]
      rw [ite_eq_left e]; ring
  · have h1 : kz T β s = s := kz_fwd hβ hs0 hs1
    have h2 := leg u ⟨hu0, hu1⟩
    refine ⟨(s, 2 * T + u), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      Or.inl (by simp only [h1, h2.1, Complex.ofReal_re]; exact h), ?_, ?_⟩
    · simp [pS, h1, h2.1, abs_of_pos h]
    · simp only [pU, h1, h2.2, Complex.ofReal_im]
      rw [ite_eq_right (by linarith)]; ring

/-- **The grid for the norm on the contour.** For `n ≥ 1` there are `n²` pairs `p j` of points of
    the contour, the first point later in physical time, and weights `v j ≥ 0` with sum `1`, such
    that for every function `f(s, u)` that is Hölder continuous on `[0, T] × [0, β]` with constant
    `H` and exponent `κ`, `NJ f` is at most `(2T + β)²` times the weighted mean, and hence the
    weighted root mean square, of its values at the pairs plus `2 H h^κ`, `h = (2T + β)/n`. -/
theorem NJ_grid {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n) :
    ∃ (p : Fin n × Fin n → ℝ × ℝ) (v : Fin n × Fin n → ℝ),
      (∀ j, (p j).1 ∈ Set.Icc 0 (2 * T + β) ∧ (p j).2 ∈ Set.Icc 0 (2 * T + β) ∧ Later T β (p j) ∧
        pS T β (p j) ∈ Set.Icc 0 T ∧ pU T β (p j) ∈ Set.Icc 0 β) ∧
      (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 ∧
      ∀ (f : ℝ → ℝ → ℂ) (H κ : ℝ), 0 ≤ H → 0 < κ →
        (∀ s ∈ Set.Icc 0 T, ∀ s' ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 β, ∀ u' ∈ Set.Icc 0 β,
          ‖f s u - f s' u'‖ ≤ H * (|s - s'| ^ κ + |u - u'| ^ κ)) →
        NJ T β f ≤ (2 * T + β) ^ 2 * (∑ j, v j * ‖f (pS T β (p j)) (pU T β (p j))‖ +
            2 * H * ((2 * T + β) / n) ^ κ) ∧
        NJ T β f ≤ (2 * T + β) ^ 2 * (√(∑ j, v j * ‖f (pS T β (p j)) (pU T β (p j))‖ ^ 2) +
            2 * H * ((2 * T + β) / n) ^ κ) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : 0 < (2 * T + β) ^ 2 := by positivity
  have hnode : ∀ {a : ℝ}, 0 ≤ a → ∀ i : Fin n, ((i : ℕ) : ℝ) * a / n ∈ Set.Icc 0 a := by
    intro a ha i
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn0, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast i.2.le) ha
  choose p hp1 hp2 hp3 hp4 hp5 using fun j : Fin n × Fin n =>
    exists_later hT hβ (hnode hT.le j.1) (hnode hβ j.2)
  let ind : Fin n × Fin n → ℝ → ℝ → ℝ := fun j s u =>
    if (cellIx hn T s, cellIx hn β u) = j then 1 else 0
  have hind : ∀ j, Bdm (ind j) := fun j => by
    refine ⟨Measurable.ite ?_ measurable_const measurable_const, 1, fun s u => ?_⟩
    · exact (((measurable_cellIx hn T).comp measurable_fst).prodMk
        ((measurable_cellIx hn β).comp measurable_snd)) (measurableSet_singleton j)
    · simp only [ind]; split_ifs <;> simp
  have hind1 : ∀ (c : Fin n × Fin n → ℝ) (s u : ℝ),
      ∑ j, c j * ind j s u = c (cellIx hn T s, cellIx hn β u) := fun c s u => by
    simp [ind]
  have hv0 : ∀ j, 0 ≤ NR T β (ind j) := fun j => by
    have h1 := NR_mono hT.le hβ (F := fun _ _ => 0) (fun _ _ => le_rfl) (hind j)
      (fun s _ u _ => by simp only [ind]; split_ifs <;> simp)
    have h2 : NR T β (fun _ _ => (0 : ℝ)) = 0 := by simp [NR]
    rwa [h2] at h1
  have hsum : ∑ j, NR T β (ind j) = (2 * T + β) ^ 2 := by
    rw [← NR_sum Finset.univ hind, ← NR_one]
    congr 1
    funext s u
    have := hind1 (fun _ => 1) s u
    simpa using this
  refine ⟨p, fun j => NR T β (ind j) / (2 * T + β) ^ 2, fun j => ⟨hp1 j, hp2 j, hp3 j, ?_, ?_⟩,
    fun j => div_nonneg (hv0 j) hA.le, by rw [← Finset.sum_div, hsum, div_self hA.ne'],
    fun f H κ hH hκ hf => ?_⟩
  · rw [hp4]; exact hnode hT.le j.1
  · rw [hp5]; exact hnode hβ j.2
  set ω := 2 * H * ((2 * T + β) / n) ^ κ with hω
  set c : Fin n × Fin n → ℝ := fun j => ‖f (pS T β (p j)) (pU T β (p j))‖ with hc
  have key : NJ T β f ≤ (2 * T + β) ^ 2 *
      (∑ j, NR T β (ind j) / (2 * T + β) ^ 2 * c j + ω) := by
    have hG : Bdm fun s u => ω * 1 + ∑ j, c j * ind j s u :=
      ((Bdm.const 1).mul ω).add (Bdm.sum _ fun j => (hind j).mul (c j))
    rw [NJ_eq]
    refine (NR_mono hT.le hβ (fun _ _ => norm_nonneg _) hG fun s hs u hu => ?_).trans_eq ?_
    · rw [hind1 c]
      set j := (cellIx hn T s, cellIx hn β u) with hj
      have h1 := hf s hs _ (hnode hT.le j.1) u hu _ (hnode hβ j.2)
      have h2 : |s - ((j.1 : ℕ) : ℝ) * T / n| ^ κ ≤ ((2 * T + β) / n) ^ κ :=
        Real.rpow_le_rpow (abs_nonneg _) ((cellIx_dist hn hs).trans (by gcongr; linarith)) hκ.le
      have h3 : |u - ((j.2 : ℕ) : ℝ) * β / n| ^ κ ≤ ((2 * T + β) / n) ^ κ :=
        Real.rpow_le_rpow (abs_nonneg _) ((cellIx_dist hn hu).trans (by gcongr; linarith)) hκ.le
      have h4 : H * (|s - ((j.1 : ℕ) : ℝ) * T / n| ^ κ +
          |u - ((j.2 : ℕ) : ℝ) * β / n| ^ κ) ≤ ω := by
        rw [hω]
        calc _ ≤ H * (((2 * T + β) / n) ^ κ + ((2 * T + β) / n) ^ κ) := by gcongr
          _ = _ := by ring
      have h5 : c j = ‖f (((j.1 : ℕ) : ℝ) * T / n) (((j.2 : ℕ) : ℝ) * β / n)‖ := by
        simp only [hc]; rw [hp4, hp5]
      have h6 := norm_add_le (f s u - f (((j.1 : ℕ) : ℝ) * T / n) (((j.2 : ℕ) : ℝ) * β / n))
        (f (((j.1 : ℕ) : ℝ) * T / n) (((j.2 : ℕ) : ℝ) * β / n))
      rw [sub_add_cancel] at h6
      rw [h5]
      linarith
    · rw [NR_add ((Bdm.const 1).mul ω) (Bdm.sum _ fun j => (hind j).mul (c j)),
        NR_sum _ fun j => (hind j).mul (c j), NR_mul, NR_one]
      simp only [NR_mul]
      rw [mul_add, Finset.mul_sum, add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by field_simp
      · ring
  refine ⟨key, key.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ ω) hA.le)⟩
  exact sum_le_rms (fun j => div_nonneg (hv0 j) hA.le)
    (by rw [← Finset.sum_div, hsum, div_self hA.ne'])

end

end ImpurityComplexity.Hyb
