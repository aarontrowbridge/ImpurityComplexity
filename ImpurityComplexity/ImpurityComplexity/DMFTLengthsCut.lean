import ImpurityComplexity.DMFTMultiStab

/-!
# Excursions of the contour without insertions

A contour may run forward and back along the same real times, `z(2c - s) = z(s)` for
`s ∈ (c - r, c + r)`. If the kernel changes sign when a point of a pair is moved to the opposite
branch, as the exact kernel does because `dz` changes sign, then such an excursion contributes
nothing to the hybridization functional unless an external insertion stands on it (`cut_term`): in
every configuration with points on the excursion the point closest to its tip can be moved to the
other branch. This is the cancellation `u(s)† u(s) = 1` in the expansion around `K = 0`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ### Moving insertions along the contour -/

section retime
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The insertion moved to the parameter `h t`. -/
def rt (h : ℝ → ℝ) (x : Ins n) : Ins n := ⟨h x.t, x.op, x.odd⟩

lemma rt_le {h : ℝ → ℝ} {x y : Ins n} (h1 : x.t < y.t → h x.t < h y.t)
    (h2 : y.t < x.t → h y.t < h x.t) : (rt h x).le (rt h y) ↔ x.le y := by
  have hr : ∀ x : Ins n, (rt h x).rank = x.rank := fun _ => rfl
  rcases lt_trichotomy x.t y.t with h3 | h3 | h3
  · have h4 : h x.t < h y.t := h1 h3
    simp only [Ins.le, rt, h4.not_gt, h3.not_gt, h4.ne', h3.ne', false_and, or_false]
  · have h4 : h x.t = h y.t := by rw [h3]
    simp only [Ins.le, hr]
    simp only [rt, h3, lt_irrefl, true_and, false_or]
  · have h4 : h y.t < h x.t := h2 h3
    simp only [Ins.le, rt, h4, h3, true_or]

lemma inv_rt {h : ℝ → ℝ} : ∀ L : List (Ins n), (∀ x ∈ L, ∀ y ∈ L, x.t < y.t → h x.t < h y.t) →
    inv (L.map (rt h)) = inv L
  | [], _ => rfl
  | x :: L, hm => by
    rw [List.map_cons, inv, inv, inv_rt L fun a ha b hb =>
      hm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb), List.countP_map]
    congr 1
    refine List.countP_congr fun y hy => ?_
    have h1 := rt_le (hm x List.mem_cons_self y (List.mem_cons_of_mem _ hy))
      (hm y (List.mem_cons_of_mem _ hy) x List.mem_cons_self)
    have h2 : decide ((rt h x).le (rt h y)) = decide (x.le y) := decide_eq_decide.mpr h1
    show (x.odd && y.odd && !decide ((rt h x).le (rt h y))) = true ↔ _
    rw [h2]

/-- **The correlators depend only on the order and on the complex times of the insertions.** -/
lemma tctr_rt {C C' : Contour} (hβ : C'.β = C.β) {w w' : ℝ → Matrix n n ℂ} {H : Matrix n n ℂ}
    {h : ℝ → ℝ} {L : List (Ins n)} (hm : ∀ x ∈ L, ∀ y ∈ L, x.t < y.t → h x.t < h y.t)
    (hz : ∀ x ∈ L, C'.z (h x.t) = C.z x.t ∧ w' (h x.t) = w x.t) :
    tctr C' w' H (L.map (rt h)) = tctr C w H L := by
  have h1 : tsort (L.map (rt h)) = (tsort L).map (rt h) :=
    (List.map_insertionSort Ins.le Ins.le (rt h) L fun a ha b hb =>
      (rt_le (hm a ha b hb) (hm b hb a ha)).symm).symm
  have h2 : prodH C' H (((tsort L).map (rt h)).map (tw w')) = prodH C H ((tsort L).map (tw w)) := by
    rw [prodH, prodH, List.map_map, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
    obtain ⟨e1, e2⟩ := hz y (mem_tsort.1 hy)
    show heis H (C'.z (h y.t)) ((w' (h y.t))ᴴ * y.op * w' (h y.t)) = _
    rw [e1, e2]; rfl
  rw [tctr, tctr, h1, inv_rt L hm, h2, hβ]

end retime

/-! ### The reflection of an excursion -/

section reflection
variable {c r : ℝ}

/-- The point on the opposite branch of the excursion `(c - r, c + r)`. -/
def mirr (c r s : ℝ) : ℝ := if s ∈ Set.Ioo (c - r) (c + r) then 2 * c - s else s

lemma mirr_in {s : ℝ} (h : s ∈ Set.Ioo (c - r) (c + r)) : mirr c r s = 2 * c - s := ite_eq_left h
lemma mirr_out {s : ℝ} (h : s ∉ Set.Ioo (c - r) (c + r)) : mirr c r s = s := ite_eq_right h

lemma mirr_mem {s : ℝ} : mirr c r s ∈ Set.Ioo (c - r) (c + r) ↔ s ∈ Set.Ioo (c - r) (c + r) := by
  by_cases h : s ∈ Set.Ioo (c - r) (c + r)
  · rw [mirr_in h]
    exact ⟨fun _ => h, fun _ => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  · rw [mirr_out h]

lemma mirr_abs (s : ℝ) : |mirr c r s - c| = |s - c| := by
  by_cases h : s ∈ Set.Ioo (c - r) (c + r)
  · rw [mirr_in h, abs_sub_comm s c]; congr 1; ring
  · rw [mirr_out h]

lemma measurable_mirr : Measurable (mirr c r) :=
  Measurable.ite measurableSet_Ioo (measurable_const.sub measurable_id) measurable_id

lemma in_abs {s : ℝ} : s ∈ Set.Ioo (c - r) (c + r) ↔ |s - c| < r := by
  rw [abs_lt, Set.mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- The reflection preserves the length. -/
lemma mirr_preserving : MeasurePreserving (mirr c r) volume volume := by
  refine ⟨measurable_mirr, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply measurable_mirr hB]
  have hI : MeasurableSet (Set.Ioo (c - r) (c + r)) := measurableSet_Ioo
  have h1 := Measure.measurePreserving_sub_left volume (2 * c)
  have e1 : mirr c r ⁻¹' B ∩ Set.Ioo (c - r) (c + r) =
      (fun s => 2 * c - s) ⁻¹' (B ∩ Set.Ioo (c - r) (c + r)) := by
    ext s
    constructor
    · rintro ⟨h2, h3⟩
      have h2' : mirr c r s ∈ B := h2
      rw [mirr_in h3] at h2'
      exact ⟨h2', by linarith [h3.2], by linarith [h3.1]⟩
    · rintro ⟨h2, h3⟩
      have h4 : s ∈ Set.Ioo (c - r) (c + r) := ⟨by linarith [h3.2], by linarith [h3.1]⟩
      exact ⟨by show mirr c r s ∈ B; rw [mirr_in h4]; exact h2, h4⟩
  have e2 : mirr c r ⁻¹' B \ Set.Ioo (c - r) (c + r) = B \ Set.Ioo (c - r) (c + r) := by
    ext s
    constructor
    · rintro ⟨h2, h3⟩
      have h2' : mirr c r s ∈ B := h2
      rw [mirr_out h3] at h2'
      exact ⟨h2', h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨by show mirr c r s ∈ B; rw [mirr_out h3]; exact h2, h3⟩
  rw [← measure_inter_add_sdiff (mirr c r ⁻¹' B) hI, ← measure_inter_add_sdiff B hI, e1, e2,
    h1.measure_preimage (hB.inter hI).nullMeasurableSet]

variable {Cl : Closed} {m : ℕ}

lemma mirr_cm (hI : Set.Ioo (c - r) (c + r) ⊆ Set.Ioc Cl.a Cl.b) :
    MeasurePreserving (mirr c r) (cm Cl) (cm Cl) := by
  have h := (mirr_preserving (c := c) (r := r)).restrict_preimage
    (measurableSet_Ioc (a := Cl.a) (b := Cl.b))
  have e : mirr c r ⁻¹' Set.Ioc Cl.a Cl.b = Set.Ioc Cl.a Cl.b := by
    ext s
    show mirr c r s ∈ Set.Ioc Cl.a Cl.b ↔ _
    by_cases h : s ∈ Set.Ioo (c - r) (c + r)
    · exact ⟨fun _ => hI h, fun _ => hI (mirr_mem.mpr h)⟩
    · rw [mirr_out h]
  rwa [e] at h

/-- One of the two points of a label moved to the opposite branch: the second one if `b`. -/
def flb (c r : ℝ) (b : Bool) (y : Lab m) : Lab m := match b with
  | false => ((mirr c r y.1.1, y.1.2), y.2)
  | true => (y.1, (mirr c r y.2.1, y.2.2))

lemma flb_preserving (hI : Set.Ioo (c - r) (c + r) ⊆ Set.Ioc Cl.a Cl.b) (b : Bool) :
    MeasurePreserving (flb (m := m) c r b) (nu2 Cl m) (nu2 Cl m) := by
  have h1 : MeasurePreserving (Prod.map (mirr c r) id) (nu1 Cl m) (nu1 Cl m) :=
    (mirr_cm hI).prod (MeasurePreserving.id _)
  cases b
  · exact h1.prod (MeasurePreserving.id _)
  · exact (MeasurePreserving.id _).prod h1

/-! ### Configurations of labels -/

variable {k : ℕ}

/-- The points of `k` labels. -/
def pt (p : Fin k → Lab m) (i : Fin k × Bool) : ℝ := match i.2 with
  | false => (p i.1).1.1
  | true => (p i.1).2.1

/-- One point moved to the opposite branch. -/
def fl (c r : ℝ) (i : Fin k × Bool) (p : Fin k → Lab m) : Fin k → Lab m := fun j =>
  if j = i.1 then flb c r i.2 (p j) else p j

lemma measurable_pt (i : Fin k × Bool) : Measurable fun p : Fin k → Lab m => pt p i := by
  obtain ⟨j, b⟩ := i
  cases b
  · exact (measurable_fst.comp measurable_fst).comp (measurable_pi_apply j)
  · exact (measurable_fst.comp measurable_snd).comp (measurable_pi_apply j)

lemma pt_fl (i i' : Fin k × Bool) (p : Fin k → Lab m) :
    pt (fl c r i p) i' = if i' = i then mirr c r (pt p i) else pt p i' := by
  obtain ⟨j, b⟩ := i
  obtain ⟨j', b'⟩ := i'
  by_cases hj : j' = j
  · subst hj
    cases b <;> cases b' <;> simp [pt, fl, flb]
  · have h1 : ((j', b') : Fin k × Bool) ≠ (j, b) := fun h => hj (Prod.ext_iff.mp h).1
    rw [ite_eq_right h1]
    simp [pt, fl, hj]

lemma fl_preserving (hI : Set.Ioo (c - r) (c + r) ⊆ Set.Ioc Cl.a Cl.b) (i : Fin k × Bool) :
    MeasurePreserving (fl (m := m) c r i) (pnu (nu2 Cl m) k) (pnu (nu2 Cl m) k) := by
  have h := measurePreserving_pi (fun _ : Fin k => nu2 Cl m) (fun _ => nu2 Cl m)
    (f := fun j y => if j = i.1 then flb c r i.2 y else y) fun j => by
      by_cases hj : j = i.1
      · simp only [hj, ite_true]; exact flb_preserving hI _
      · simp only [hj, ite_false]; exact MeasurePreserving.id _
  exact h

/-- Almost all configurations have distinct points. -/
lemma ae_pt : ∀ᵐ p ∂pnu (nu2 Cl m) k, ∀ i i' : Fin k × Bool, i ≠ i' → pt p i ≠ pt p i' := by
  filter_upwards [ae_labels (Cl := Cl) (m := m) ∅ k] with p ⟨h1, h2⟩
  have hm : ∀ i : Fin k × Bool, pt p i ∈ tms (p i.1) := by
    rintro ⟨j, b⟩; cases b <;> simp [pt, tms]
  rintro ⟨j, b⟩ ⟨j', b'⟩ hne he
  by_cases hj : j = j'
  · subst hj
    have h3 := (h1 j).2.2.1
    cases b <;> cases b'
    · exact hne rfl
    · exact h3 he
    · exact h3 he.symm
    · exact hne rfl
  · exact Finset.disjoint_left.mp (h2 j j' hj) (hm (j, b)) (he ▸ hm (j', b'))

/-- Almost all configurations have distinct distances from the tip on the excursion. -/
lemma ae_dist (hI : Set.Ioo (c - r) (c + r) ⊆ Set.Ioc Cl.a Cl.b) :
    ∀ᵐ p ∂pnu (nu2 Cl m) k, ∀ i i' : Fin k × Bool, i ≠ i' → pt p i ∈ Set.Ioo (c - r) (c + r) →
      |pt p i - c| ≠ |pt p i' - c| := by
  have h1 : ∀ᵐ p ∂pnu (nu2 Cl m) k, ∀ i₀ i i' : Fin k × Bool, i ≠ i' →
      pt (fl c r i₀ p) i ≠ pt (fl c r i₀ p) i' :=
    ae_all_iff.mpr fun i₀ => (fl_preserving hI i₀).quasiMeasurePreserving.ae ae_pt
  filter_upwards [ae_pt (Cl := Cl) (m := m) (k := k), h1] with p a1 a2 i i' hne hin he
  rcases abs_eq_abs.mp he with h | h
  · exact a1 i i' hne (by linarith)
  · refine a2 i i i' hne ?_
    rw [pt_fl, pt_fl, ite_eq_left rfl, ite_eq_right hne.symm, mirr_in hin]
    linarith

end reflection

/-! ### The cancellation -/

section cut
variable {n : Type*} [Fintype n] [DecidableEq n] {Cl : Closed} {m k : ℕ} {c r : ℝ}

/-- The labels with both points off the excursion. -/
def offS (m : ℕ) (c r : ℝ) : Set (Lab m) :=
  ((Set.Ioo (c - r) (c + r))ᶜ ×ˢ Set.univ) ×ˢ ((Set.Ioo (c - r) (c + r))ᶜ ×ˢ Set.univ)

lemma measurableSet_offS : MeasurableSet (offS m c r) :=
  (measurableSet_Ioo.compl.prod MeasurableSet.univ).prod
    (measurableSet_Ioo.compl.prod MeasurableSet.univ)

lemma mem_offS {y : Lab m} : y ∈ offS m c r ↔ y.1.1 ∉ Set.Ioo (c - r) (c + r) ∧
    y.2.1 ∉ Set.Ioo (c - r) (c + r) := by simp [offS]

lemma mem_pi_offS {p : Fin k → Lab m} : p ∈ Set.pi Set.univ (fun _ => offS m c r) ↔
    ∀ i, pt p i ∉ Set.Ioo (c - r) (c + r) := by
  simp only [Set.mem_pi, Set.mem_univ, true_imp_iff, mem_offS]
  constructor
  · rintro h ⟨j, b⟩
    cases b
    · exact (h j).1
    · exact (h j).2
  · exact fun h j => ⟨h (j, false), h (j, true)⟩

/-- The configurations in which the point `i` is on the excursion and closest to its tip. -/
def tipS (m k : ℕ) (c r : ℝ) (i : Fin k × Bool) : Set (Fin k → Lab m) :=
  {p | pt p i ∈ Set.Ioo (c - r) (c + r) ∧ ∀ i', i' ≠ i → |pt p i - c| < |pt p i' - c|}

lemma measurableSet_tipS (i : Fin k × Bool) : MeasurableSet (tipS m k c r i) := by
  have h : ∀ i' : Fin k × Bool, Measurable fun p : Fin k → Lab m => |pt p i' - c| := fun i' =>
    continuous_abs.measurable.comp ((measurable_pt i').sub measurable_const)
  have e : tipS m k c r i = (fun p => pt p i) ⁻¹' Set.Ioo (c - r) (c + r) ∩
      ⋂ i' : Fin k × Bool, {p | i' ≠ i → |pt p i - c| < |pt p i' - c|} := by
    ext p; simp [tipS]
  rw [e]
  refine (measurable_pt i measurableSet_Ioo).inter (MeasurableSet.iInter fun i' => ?_)
  by_cases hi : i' = i
  · simp [hi]
  · simpa [hi] using measurableSet_lt (h i) (h i')

lemma tipS_fl (i : Fin k × Bool) (p : Fin k → Lab m) :
    fl c r i p ∈ tipS m k c r i ↔ p ∈ tipS m k c r i := by
  simp only [tipS, Set.mem_ofPred_eq, pt_fl, ite_true, mirr_mem, mirr_abs]
  refine and_congr_right fun _ => forall_congr' fun i' => imp_congr_right fun hi => ?_
  rw [ite_eq_right hi]

variable {w : ℝ → Matrix n n ℂ} {H : Matrix n n ℂ} {A B : Fin m → Matrix n n ℂ} {b : ℝ}

/-- The insertions of a configuration after moving the point `i`. -/
lemma bl_fl {i : Fin k × Bool} {p : Fin k → Lab m} (hp : p ∈ tipS m k c r i) :
    bl (gblk A B) (fl c r i p) =
      (bl (gblk A B) p).map (rt fun s => if s = pt p i then 2 * c - pt p i else s) := by
  have hne : ∀ i', i' ≠ i → pt p i' ≠ pt p i := fun i' hi he => by
    have := hp.2 i' hi; rw [he] at this; exact lt_irrefl _ this
  have h1 : ∀ j, gblk A B (fl c r i p j) =
      (gblk A B (p j)).map (rt fun s => if s = pt p i then 2 * c - pt p i else s) := by
    intro j
    have e1 : (fl c r i p j).1.1 = if (p j).1.1 = pt p i then 2 * c - pt p i else (p j).1.1 := by
      have h := pt_fl (c := c) (r := r) i (j, false) p
      have h' : pt (fl c r i p) (j, false) = (fl c r i p j).1.1 := rfl
      rw [← h', h]
      by_cases hi : ((j, false) : Fin k × Bool) = i
      · rw [ite_eq_left hi, mirr_in hp.1, ite_eq_left (by rw [← hi]; rfl)]
      · rw [ite_eq_right hi, ite_eq_right (show ¬ (p j).1.1 = pt p i from hne _ hi)]; rfl
    have e2 : (fl c r i p j).2.1 = if (p j).2.1 = pt p i then 2 * c - pt p i else (p j).2.1 := by
      have h := pt_fl (c := c) (r := r) i (j, true) p
      have h' : pt (fl c r i p) (j, true) = (fl c r i p j).2.1 := rfl
      rw [← h', h]
      by_cases hi : ((j, true) : Fin k × Bool) = i
      · rw [ite_eq_left hi, mirr_in hp.1, ite_eq_left (by rw [← hi]; rfl)]
      · rw [ite_eq_right hi, ite_eq_right (show ¬ (p j).2.1 = pt p i from hne _ hi)]; rfl
    have e3 : (fl c r i p j).1.2 = (p j).1.2 ∧ (fl c r i p j).2.2 = (p j).2.2 := by
      unfold fl; split_ifs
      · obtain ⟨i1, i2⟩ := i; cases i2 <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    simp only [gblk, List.map_cons, List.map_nil, rt, e1, e2, e3.1, e3.2]
  unfold bl
  rw [List.map_flatMap, List.ofFn_eq_map, List.ofFn_eq_map, List.flatMap_map, List.flatMap_map]
  exact congrArg List.flatten (List.map_congr_left fun j _ => h1 j)

/-- Moving the point closest to the tip does not change the correlators. -/
lemma tctr_fl (hz : ∀ s ∈ Set.Ioo (c - r) (c + r), Cl.z (2 * c - s) = Cl.z s ∧ w (2 * c - s) = w s)
    {X : List (Ins n)} (hX : ∀ x ∈ X, x.t ∉ Set.Ioo (c - r) (c + r)) {i : Fin k × Bool}
    {p : Fin k → Lab m} (hp : p ∈ tipS m k c r i) :
    tctr Cl.toContour w H (X ++ bl (gblk A B) (fl c r i p)) =
      tctr Cl.toContour w H (X ++ bl (gblk A B) p) := by
  set s := pt p i with hs
  set h : ℝ → ℝ := fun q => if q = s then 2 * c - s else q with hh
  have hin := hp.1
  have hr := in_abs.mp hin
  -- all other points are further from the tip
  have hfar : ∀ x ∈ X ++ bl (gblk A B) p, x.t = s ∨ |s - c| < |x.t - c| := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · right
      have := hX x hx
      rw [in_abs, not_lt] at this
      exact hr.trans_le this
    · simp only [bl, gblk, List.mem_flatMap, List.mem_ofFn, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      obtain ⟨y, ⟨j, rfl⟩, rfl | rfl⟩ := hx
      · by_cases hi : ((j, false) : Fin k × Bool) = i
        · left; rw [hs, ← hi]; rfl
        · exact Or.inr (hp.2 _ hi)
      · by_cases hi : ((j, true) : Fin k × Bool) = i
        · left; rw [hs, ← hi]; rfl
        · exact Or.inr (hp.2 _ hi)
  have hXh : X = X.map (rt h) := by
    conv_lhs => rw [← List.map_id X]
    refine List.map_congr_left fun x hx => ?_
    have : x.t ≠ s := fun he => hX x hx (he ▸ hin)
    simp [rt, hh, this]
  have e : X ++ bl (gblk A B) (fl c r i p) = (X ++ bl (gblk A B) p).map (rt h) := by
    rw [List.map_append, ← hXh, bl_fl hp]
  rw [e]
  refine tctr_rt rfl (fun x hx y hy hxy => ?_) fun x hx => ?_
  · simp only [hh]
    rcases hfar x hx with h1 | h1 <;> rcases hfar y hy with h2 | h2
    · rw [h1, h2] at hxy; exact absurd hxy (lt_irrefl _)
    · have hne : y.t ≠ s := fun he => by rw [he] at h2; exact lt_irrefl _ h2
      rw [ite_eq_left h1, ite_eq_right hne]
      rw [h1] at hxy
      rcases lt_abs.mp h2 with h3 | h3
      · have := neg_abs_le (s - c); linarith
      · have := le_abs_self (s - c); have := neg_abs_le (s - c); linarith
    · have hne : x.t ≠ s := fun he => by rw [he] at h1; exact lt_irrefl _ h1
      rw [ite_eq_right hne, ite_eq_left h2]
      rw [h2] at hxy
      rcases lt_abs.mp h1 with h3 | h3
      · have := le_abs_self (s - c); have := neg_abs_le (s - c); linarith
      · have := le_abs_self (s - c); linarith
    · have hn1 : x.t ≠ s := fun he => by rw [he] at h1; exact lt_irrefl _ h1
      have hn2 : y.t ≠ s := fun he => by rw [he] at h2; exact lt_irrefl _ h2
      rw [ite_eq_right hn1, ite_eq_right hn2]; exact hxy
  · simp only [hh]
    by_cases h1 : x.t = s
    · rw [ite_eq_left h1, h1]; exact hz s hin
    · rw [ite_eq_right h1]; exact ⟨rfl, rfl⟩

/-- **A kernel that changes sign between the branches** of the excursion when a point of a label is
    moved past no other point of the label. -/
structure FlipK (Cl : Closed) (c r : ℝ) (K : Lab m → ℂ) : Prop where
  fst : ∀ᵐ y ∂nu2 Cl m, y.1.1 ∈ Set.Ioo (c - r) (c + r) → |y.1.1 - c| < |y.2.1 - c| →
    K (flb c r false y) = -K y
  snd : ∀ᵐ y ∂nu2 Cl m, y.2.1 ∈ Set.Ioo (c - r) (c + r) → |y.2.1 - c| < |y.1.1 - c| →
    K (flb c r true y) = -K y

/-- **An excursion without external insertions contributes nothing**: in every term of the
    functional the integral over all configurations is the integral over those without points on
    the excursion. -/
theorem cut_term (hb : Base (tctr Cl.toContour w H) (gblk A B) (nu2 Cl m) b)
    (hI : Set.Ioo (c - r) (c + r) ⊆ Set.Ioc Cl.a Cl.b)
    (hz : ∀ s ∈ Set.Ioo (c - r) (c + r), Cl.z (2 * c - s) = Cl.z s ∧ w (2 * c - s) = w s)
    {K : Lab m → ℂ} (hK : Integrable K (nu2 Cl m)) (hf : FlipK Cl c r K) {X : List (Ins n)}
    (hX1 : ∀ x ∈ X, ‖x.op‖ ≤ 1) (hX : ∀ x ∈ X, x.t ∉ Set.Ioo (c - r) (c + r)) :
    ∫ p, (∏ j, K (p j)) * tctr Cl.toContour w H (X ++ bl (gblk A B) p) ∂pnu (nu2 Cl m) k =
      ∫ p in Set.pi Set.univ fun _ => offS m c r,
        (∏ j, K (p j)) * tctr Cl.toContour w H (X ++ bl (gblk A B) p) ∂pnu (nu2 Cl m) k := by
  classical
  set F : (Fin k → Lab m) → ℂ := fun p =>
    (∏ j, K (p j)) * tctr Cl.toContour w H (X ++ bl (gblk A B) p) with hF
  have hFi : Integrable F (pnu (nu2 Cl m) k) := integrable_prod_c hb hX1 fun _ => hK
  have hO : MeasurableSet (Set.pi Set.univ fun _ : Fin k => offS m c r) :=
    MeasurableSet.univ_pi fun _ => measurableSet_offS
  -- the excursion cancels point by point
  have hzero : ∀ i : Fin k × Bool, ∫ p, (tipS m k c r i).indicator F p ∂pnu (nu2 Cl m) k = 0 := by
    intro i
    have hmp := fl_preserving (Cl := Cl) (m := m) hI i
    have hfl : ∀ᵐ p ∂pnu (nu2 Cl m) k, (tipS m k c r i).indicator F (fl c r i p) =
        -(tipS m k c r i).indicator F p := by
      have h1 : ∀ᵐ p ∂pnu (nu2 Cl m) k, ∀ j : Fin k,
          ((p j).1.1 ∈ Set.Ioo (c - r) (c + r) → |(p j).1.1 - c| < |(p j).2.1 - c| →
            K (flb c r false (p j)) = -K (p j)) ∧
          ((p j).2.1 ∈ Set.Ioo (c - r) (c + r) → |(p j).2.1 - c| < |(p j).1.1 - c| →
            K (flb c r true (p j)) = -K (p j)) := ae_all_iff.mpr fun j =>
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => nu2 Cl m) j).ae (hf.fst.and hf.snd)
      filter_upwards [h1] with p hp1
      by_cases hp : p ∈ tipS m k c r i
      · rw [Set.indicator_of_mem ((tipS_fl i p).mpr hp), Set.indicator_of_mem hp]
        have hKi : K (fl c r i p i.1) = -K (p i.1) := by
          have e : fl c r i p i.1 = flb c r i.2 (p i.1) := ite_eq_left rfl
          rw [e]
          obtain ⟨j, b'⟩ := i
          cases b'
          · exact (hp1 j).1 hp.1 (hp.2 (j, true) (by simp))
          · exact (hp1 j).2 hp.1 (hp.2 (j, false) (by simp))
        have hKo : ∀ j ∈ Finset.univ.erase i.1, K (fl c r i p j) = K (p j) := fun j hj => by
          have : fl c r i p j = p j := ite_eq_right (Finset.ne_of_mem_erase hj)
          rw [this]
        simp only [hF]
        rw [tctr_fl hz hX hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i.1), hKi,
          Finset.prod_congr rfl hKo, ← Finset.mul_prod_erase _ (fun j => K (p j))
            (Finset.mem_univ i.1)]
        ring
      · rw [Set.indicator_of_notMem (fun h => hp ((tipS_fl i p).mp h)),
          Set.indicator_of_notMem hp, neg_zero]
    have hG : AEStronglyMeasurable ((tipS m k c r i).indicator F) (pnu (nu2 Cl m) k) :=
      hFi.aestronglyMeasurable.indicator (measurableSet_tipS i)
    have h2 : ∫ p, (tipS m k c r i).indicator F (fl c r i p) ∂pnu (nu2 Cl m) k =
        ∫ p, (tipS m k c r i).indicator F p ∂pnu (nu2 Cl m) k := by
      have h3 := integral_map (μ := pnu (nu2 Cl m) k) hmp.measurable.aemeasurable
        (f := (tipS m k c r i).indicator F) (by rw [hmp.map_eq]; exact hG)
      rw [hmp.map_eq] at h3
      exact h3.symm
    rw [integral_congr_ae hfl, integral_neg] at h2
    exact self_eq_neg.mp h2.symm
  -- almost every configuration is off the excursion or has a closest point
  have hsplit : ∀ᵐ p ∂pnu (nu2 Cl m) k, F p =
      (Set.pi Set.univ fun _ : Fin k => offS m c r).indicator F p +
        ∑ i, (tipS m k c r i).indicator F p := by
    filter_upwards [ae_dist (Cl := Cl) (m := m) (k := k) hI] with p hp
    by_cases h : p ∈ Set.pi Set.univ fun _ : Fin k => offS m c r
    · rw [Set.indicator_of_mem h, Finset.sum_eq_zero, add_zero]
      intro i _
      exact Set.indicator_of_notMem (fun h' : p ∈ tipS m k c r i => mem_pi_offS.mp h i h'.1) _
    · rw [Set.indicator_of_notMem h, zero_add]
      rw [mem_pi_offS] at h
      push Not at h
      obtain ⟨i₀, h0⟩ := h
      obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => |pt p i - c|)
        ⟨i₀, Finset.mem_univ _⟩
      have hin : pt p i ∈ Set.Ioo (c - r) (c + r) :=
        in_abs.mpr ((hi i₀ (Finset.mem_univ _)).trans_lt (in_abs.mp h0))
      have hmem : p ∈ tipS m k c r i := ⟨hin, fun i' hne =>
        lt_of_le_of_ne (hi i' (Finset.mem_univ _)) (hp i i' hne.symm hin)⟩
      rw [Finset.sum_eq_single i, Set.indicator_of_mem hmem]
      · intro i' _ hne
        refine Set.indicator_of_notMem (fun h' : p ∈ tipS m k c r i' => ?_) _
        exact lt_asymm (hmem.2 i' hne) (h'.2 i hne.symm)
      · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [integral_congr_ae hsplit, integral_add (hFi.indicator hO)
    (integrable_finsetSum _ fun i _ => hFi.indicator (measurableSet_tipS i)),
    integral_finsetSum _ fun i _ => hFi.indicator (measurableSet_tipS i),
    Finset.sum_eq_zero fun i _ => hzero i, add_zero, integral_indicator hO]

end cut

end

end ImpurityComplexity.Hyb
