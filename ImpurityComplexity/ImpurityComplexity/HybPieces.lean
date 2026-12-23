import ImpurityComplexity.HybShift

/-!
# Contour-ordered traces with one moving insertion

A closed contour runs from complex time `0` at the parameter `a` to `-iβ` at `b`. An insertion at a
point that differs from all other insertion points sits between two blocks of the ordered list
(`ctr_insert`). The pieces of `[a, b]` between consecutive insertion points (`brk`, `split_eq`)
carry smooth branches, and `telescope` integrates a common derivative of branches glued at the
break points.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A closed contour on `[a, b]`: it starts at complex time `0`, ends at `-iβ`, and has a bounded
    measurable derivative `dz` off a countable set `S`. -/
structure Closed extends Contour where
  a : ℝ
  b : ℝ
  hab : a < b
  za : z a = 0
  zb : z b = -(I * β)
  dz : ℝ → ℂ
  S : Set ℝ
  hS : S.Countable
  hdz : ∀ σ ∈ Set.Ioo a b \ S, HasDerivAt z (dz σ) σ
  dz_meas : Measurable dz
  M : ℝ
  dz_le : ∀ σ, ‖dz σ‖ ≤ M

/-! ### Piecewise fundamental theorem of calculus -/

/-- **Telescoping.** Branches `F j` on the pieces `[t (j+1), t j]`, glued at the break points, with
    the common derivative `g` off a countable set. -/
lemma telescope {g : ℝ → ℂ} {F : ℕ → ℝ → ℂ} {t : ℕ → ℝ} {S : Set ℝ} (hS : S.Countable) :
    ∀ k : ℕ, (∀ j ≤ k, t (j + 1) ≤ t j) →
      (∀ j ≤ k, ContinuousOn (F j) (Set.Icc (t (j + 1)) (t j))) →
      (∀ j ≤ k, ∀ σ ∈ Set.Ioo (t (j + 1)) (t j) \ S, HasDerivAt (F j) (g σ) σ) →
      (∀ j ≤ k, IntervalIntegrable g volume (t (j + 1)) (t j)) →
      (∀ j < k, F j (t (j + 1)) = F (j + 1) (t (j + 1))) →
      ∫ σ in t (k + 1)..t 0, g σ = F 0 (t 0) - F k (t (k + 1)) ∧
        IntervalIntegrable g volume (t (k + 1)) (t 0)
  | 0, ht, hc, hd, hi, _ =>
    ⟨integral_eq_of_hasDerivAt_off_countable_of_le _ _ (ht 0 le_rfl) hS (hc 0 le_rfl)
      (hd 0 le_rfl) (hi 0 le_rfl), hi 0 le_rfl⟩
  | k + 1, ht, hc, hd, hi, hg => by
    obtain ⟨ih, hint⟩ := telescope hS k (fun j hj => ht j (by omega)) (fun j hj => hc j (by omega))
      (fun j hj => hd j (by omega)) (fun j hj => hi j (by omega)) (fun j hj => hg j (by omega))
    have h1 := integral_eq_of_hasDerivAt_off_countable_of_le _ _ (ht (k + 1) le_rfl) hS
      (hc (k + 1) le_rfl) (hd (k + 1) le_rfl) (hi (k + 1) le_rfl)
    refine ⟨?_, (hi (k + 1) le_rfl).trans hint⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (k + 1) le_rfl) hint, h1, ih,
      hg k (by omega)]
    ring

/-! ### One insertion into a sorted list -/

/-- The number of leading elements of `s` later than `σ`. -/
def split (σ : ℝ) (s : List (Ins n)) : ℕ := (s.takeWhile fun y => decide (σ < y.t)).length

lemma split_cons (σ : ℝ) (y : Ins n) (s : List (Ins n)) :
    split σ (y :: s) = if σ < y.t then split σ s + 1 else 0 := by
  by_cases h : σ < y.t <;> simp [split, h]

lemma orderedInsert_split (x : Ins n) : ∀ s : List (Ins n), (∀ y ∈ s, y.t ≠ x.t) →
    s.orderedInsert Ins.le x = s.take (split x.t s) ++ x :: s.drop (split x.t s)
  | [], _ => rfl
  | y :: s, h => by
    have hy0 := h y (by simp)
    rw [split_cons]
    by_cases hy : x.t < y.t
    · have hn : ¬ x.le y := by
        rintro (h' | ⟨h', -⟩)
        · exact lt_asymm h' hy
        · exact hy0 h'
      rw [ite_eq_left hy, List.orderedInsert_cons, ite_eq_right hn, List.take_succ_cons,
        List.drop_succ_cons, orderedInsert_split x s fun w hw => h w (by simp [hw])]
      rfl
    · have hle : x.le y := Or.inl (lt_of_le_of_ne (not_lt.mp hy) hy0)
      rw [ite_eq_right hy, List.orderedInsert_cons, ite_eq_left hle]
      rfl

lemma lt_of_mem_take_split {σ : ℝ} : ∀ {s : List (Ins n)} {y : Ins n},
    y ∈ s.take (split σ s) → σ < y.t
  | [], _, h => by simp at h
  | w :: s, y, h => by
    rw [split_cons] at h
    by_cases hw : σ < w.t
    · rw [ite_eq_left hw, List.take_succ_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact hw
      · exact lt_of_mem_take_split h
    · rw [ite_eq_right hw] at h
      simp at h

lemma le_of_mem_drop_split {σ : ℝ} : ∀ {s : List (Ins n)}, Sorted s → ∀ {y : Ins n},
    y ∈ s.drop (split σ s) → y.t ≤ σ
  | [], _, _, h => by simp at h
  | w :: s, hs, y, h => by
    rw [split_cons] at h
    have hs' := List.pairwise_cons.mp hs
    by_cases hw : σ < w.t
    · rw [ite_eq_left hw, List.drop_succ_cons] at h
      exact le_of_mem_drop_split hs'.2 h
    · rw [ite_eq_right hw, List.drop_zero, List.mem_cons] at h
      rcases h with rfl | h
      · exact not_lt.mp hw
      · exact (hs'.1 y h).trans (not_lt.mp hw)

lemma inv_append_one (x : Ins n) : ∀ M : List (Ins n),
    inv (M ++ [x]) = inv M + M.countP (fun y => y.odd && x.odd && !decide (y.le x))
  | [] => by simp [inv]
  | y :: M => by
    simp only [List.cons_append, inv, List.countP_append, inv_append_one x M, List.countP_cons,
      List.countP_nil]
    omega

/-- The product of the operators of `l` at their complex times. -/
def prodH (C : Contour) (H : Matrix n n ℂ) (l : List (Ins n)) : Matrix n n ℂ :=
  (l.map fun y => heis H (C.z y.t) y.op).prod

lemma prodH_append (C : Contour) (H : Matrix n n ℂ) (l l' : List (Ins n)) :
    prodH C H (l ++ l') = prodH C H l * prodH C H l' := by
  simp [prodH]

lemma prodH_cons (C : Contour) (H : Matrix n n ℂ) (y : Ins n) (l : List (Ins n)) :
    prodH C H (y :: l) = heis H (C.z y.t) y.op * prodH C H l := by
  simp [prodH]

/-- The number of odd insertions. -/
def nodd (l : List (Ins n)) : ℕ := l.countP fun y => y.odd

/-- **One insertion.** An insertion `x` at a point that differs from all points of `M` stands
    after the `split` elements of the ordered list that are later than it. -/
theorem ctr_insert (C : Contour) (H : Matrix n n ℂ) (M : List (Ins n)) (x : Ins n)
    (hx : ∀ y ∈ M, y.t ≠ x.t) :
    ctr C H (M ++ [x]) = (-1) ^ (inv M + if x.odd then
        nodd ((tsort M).drop (split x.t (tsort M))) else 0) *
      (heat H C.β * prodH C H ((tsort M).take (split x.t (tsort M))) *
        heis H (C.z x.t) x.op * prodH C H ((tsort M).drop (split x.t (tsort M)))).trace := by
  set s := tsort M
  have hs : ∀ y ∈ s, y.t ≠ x.t := fun y hy => hx y (mem_tsort.1 hy)
  have ht : tsort (M ++ [x]) = s.take (split x.t s) ++ x :: s.drop (split x.t s) := by
    rw [tsort_perm (List.perm_append_comm (l₁ := M) (l₂ := [x])), List.singleton_append, tsort,
      List.insertionSort_cons]
    exact orderedInsert_split x s hs
  have hcount : M.countP (fun y => y.odd && x.odd && !decide (y.le x)) =
      if x.odd then nodd (s.drop (split x.t s)) else 0 := by
    rw [← (List.perm_insertionSort Ins.le M).countP_eq]
    change s.countP _ = _
    conv_lhs => rw [← List.take_append_drop (split x.t s) s, List.countP_append]
    have h1 : (s.take (split x.t s)).countP (fun y => y.odd && x.odd && !decide (y.le x)) = 0 := by
      rw [List.countP_eq_zero]
      intro y hy
      have : y.le x := Or.inl (lt_of_mem_take_split hy)
      simp [this]
    have h2 : (s.drop (split x.t s)).countP (fun y => y.odd && x.odd && !decide (y.le x)) =
        (s.drop (split x.t s)).countP (fun y => y.odd && x.odd) := by
      refine List.countP_congr fun y hy => ?_
      have hlt : y.t < x.t := lt_of_le_of_ne (le_of_mem_drop_split (sorted_tsort M) hy)
        (hs y (List.mem_of_mem_drop hy))
      have : ¬ y.le x := by
        rintro (h | ⟨h, -⟩)
        · exact lt_asymm h hlt
        · exact hlt.ne' h
      simp [this]
    rw [h1, h2, zero_add]
    cases x.odd <;> simp [nodd]
  rw [ctr, ht, inv_append_one, hcount]
  congr 1
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [prodH, prodH]
  simp only [mul_assoc]

/-! ### The pieces of the contour -/

/-- The break points of the pieces of `[a, b]`: `b`, the points of `s` in order, `a`. -/
def brk (a b : ℝ) (s : List (Ins n)) : ℕ → ℝ
  | 0 => b
  | j + 1 => (s[j]?.map Ins.t).getD a

lemma brk_succ {a b : ℝ} {s : List (Ins n)} {j : ℕ} (h : j < s.length) :
    brk a b s (j + 1) = s[j].t := by
  simp [brk, List.getElem?_eq_getElem h]

lemma brk_length (a b : ℝ) (s : List (Ins n)) : brk a b s (s.length + 1) = a := by
  simp [brk]

lemma brk_anti {a b : ℝ} (hab : a ≤ b) {s : List (Ins n)} (hs : Sorted s)
    (hin : ∀ y ∈ s, a ≤ y.t ∧ y.t ≤ b) {j : ℕ} (hj : j ≤ s.length) :
    brk a b s (j + 1) ≤ brk a b s j := by
  rcases j with _ | j
  · rcases Nat.eq_zero_or_pos s.length with h | h
    · rw [show (0 : ℕ) + 1 = s.length + 1 by omega, brk_length]; exact hab
    · rw [brk_succ h]; exact (hin _ (List.getElem_mem h)).2
  · rw [brk_succ (by omega : j < s.length)]
    rcases Nat.lt_or_ge (j + 1) s.length with h | h
    · rw [brk_succ h]
      exact (List.pairwise_iff_getElem.mp hs) j (j + 1) (by omega) h (by omega)
    · rw [show j + 1 + 1 = s.length + 1 by omega, brk_length]
      exact (hin _ (List.getElem_mem _)).1

lemma split_eq_of {σ : ℝ} : ∀ {s : List (Ins n)} {j : ℕ} (hj : j ≤ s.length),
    (∀ i (hi : i < j), σ < (s[i]'(by omega)).t) → (∀ h : j < s.length, ¬ σ < s[j].t) →
    split σ s = j
  | [], j, hj, _, _ => by
    simp only [List.length_nil, Nat.le_zero] at hj
    subst hj
    rfl
  | y :: s, 0, _, _, h2 => by
    have h := h2 (by simp)
    simp only [List.getElem_cons_zero] at h
    rw [split_cons, ite_eq_right h]
  | y :: s, j + 1, hj, h1, h2 => by
    have h := h1 0 (by omega)
    simp only [List.getElem_cons_zero] at h
    rw [split_cons, ite_eq_left h]
    congr 1
    exact split_eq_of (by simpa using hj) (fun i hi => h1 (i + 1) (by omega))
      (fun h => h2 (by simpa using h))

/-- On the open `j`-th piece, `j` elements of the sorted list are later. -/
lemma split_eq {a b : ℝ} {s : List (Ins n)} (hs : Sorted s) {j : ℕ} (hj : j ≤ s.length) {σ : ℝ}
    (h1 : brk a b s (j + 1) < σ) (h2 : σ < brk a b s j) : split σ s = j := by
  refine split_eq_of hj (fun i hi => ?_) (fun h => ?_)
  · rcases j with _ | j
    · omega
    · rw [brk_succ (by omega : j < s.length)] at h2
      refine lt_of_lt_of_le h2 ?_
      rcases Nat.lt_or_ge i j with h | h
      · exact (List.pairwise_iff_getElem.mp hs) i j _ _ h
      · obtain rfl : i = j := by omega
        exact le_rfl
  · rw [brk_succ h] at h1
    exact not_lt.mpr h1.le

lemma split_le (σ : ℝ) (s : List (Ins n)) : split σ s ≤ s.length :=
  (List.takeWhile_sublist _).length_le

lemma measurable_split (s : List (Ins n)) : Measurable fun σ : ℝ => split σ s := by
  induction s with
  | nil => simp [split]
  | cons y s ih =>
    simp only [split_cons]
    exact Measurable.ite measurableSet_Iio (ih.add_const 1) measurable_const

end

end ImpurityComplexity.Hyb
