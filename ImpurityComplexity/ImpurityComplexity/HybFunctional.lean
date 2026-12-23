import ImpurityComplexity.DMFTContinuous
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The hybridization functional in continuous time

A contour is a map `z` from real parameters to complex times whose imaginary part decreases by at
most `β`. `ctr` is the contour-ordered thermal trace `Tr (e^{-βH} T_C[A₁(t₁) ⋯ A_k(t_k)])` with the
fermionic sign. It is bounded by `Tr e^{-βH}` for contractions (`norm_ctr_le`, from
`thermal_correlator_le`), measurable in the times (`measurable_ctr`), and unchanged when pairs `d†d`
are permuted (`ctr_perm_pairs`). `hyb` is `N_K[X] = ∑ₙ (1/n!) ∫ ∏ K(σ_j, σ'_j) ⟨T_C X ∏ d†d⟩`,
defined for every integrable kernel, with `|N_K[X]| ≤ Tr e^{-βH} e^{‖K‖₁}` (`norm_hyb_le`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Contour ordering -/

/-- An operator inserted at the contour parameter `t`; `odd` marks fermionic operators. -/
@[ext] structure Ins (n : Type*) where
  t : ℝ
  op : Matrix n n ℂ
  odd : Bool

/-- A fixed injection of the operator data into a linear order, used to break ties. -/
def Ins.rank (x : Ins n) := embeddingToCardinal (x.op, x.odd)

/-- `x` stands to the left of `y` in the contour order: it is later, or at the same point and not
    after `y` in the fixed order of the operator data. -/
def Ins.le (x y : Ins n) : Prop := y.t < x.t ∨ (y.t = x.t ∧ x.rank ≤ y.rank)

instance : DecidableRel (@Ins.le n) := Classical.decRel _

/-- Contour ordering: later points to the left. -/
def tsort (l : List (Ins n)) : List (Ins n) := l.insertionSort Ins.le

/-- Number of pairs of odd insertions that contour ordering exchanges. -/
def inv : List (Ins n) → ℕ
  | [] => 0
  | x :: s => s.countP (fun y => x.odd && y.odd && !decide (x.le y)) + inv s

/-- A contour: complex times `z t`, with imaginary parts that decrease by at most `β`. -/
structure Contour where
  β : ℝ
  z : ℝ → ℂ
  anti : Antitone fun t => (z t).im
  width : ∀ t t', (z t).im - (z t').im ≤ β
  cont : Continuous z

variable (C : Contour)

/-- The contour-ordered thermal trace `Tr (e^{-βH} T_C[A₁(t₁) ⋯ A_k(t_k)])`, with the sign of the
    permutation of the odd insertions. -/
noncomputable def ctr (H : Matrix n n ℂ) (l : List (Ins n)) : ℂ :=
  (-1) ^ inv l * (heat H C.β * ((tsort l).map fun x => heis H (C.z x.t) x.op).prod).trace

/-! ### The bound by the partition function -/

/-- Slices of the contour between consecutive insertions, starting at the complex time `ζ`. -/
noncomputable def slices (H : Matrix n n ℂ) (z : ℝ → ℂ) : ℂ → List (Ins n) →
    List (ℝ × Matrix n n ℂ)
  | _, [] => []
  | ζ, x :: s => ((I * (ζ - z x.t)).re, heat H (I * ((I * (ζ - z x.t)).im : ℝ)) * x.op) ::
      slices H z (z x.t) s

/-- The complex time of the last insertion. -/
def zlast (z : ℝ → ℂ) : ℂ → List (Ins n) → ℂ
  | ζ, [] => ζ
  | _, x :: s => zlast z (z x.t) s

lemma heat_re_im (H : Matrix n n ℂ) (w : ℂ) :
    heat H w = heat H (w.re : ℂ) * heat H (I * (w.im : ℂ)) := by
  rw [← heat_add]; congr 1; rw [mul_comm]; exact (re_add_im w).symm

lemma heat_mul_prod_heis (H : Matrix n n ℂ) (z : ℝ → ℂ) :
    ∀ (s : List (Ins n)) (ζ : ℂ), heat H (I * ζ) * (s.map fun x => heis H (z x.t) x.op).prod =
      word H (slices H z ζ s) * heat H (I * zlast z ζ s)
  | [], ζ => by simp [slices, zlast, word]
  | x :: s, ζ => by
    have ih := heat_mul_prod_heis H z s (z x.t)
    simp only [List.map_cons, List.prod_cons, slices, zlast, word] at ih ⊢
    have e : heat H (I * ζ) * heat H (-(I * z x.t)) = heat H (I * (ζ - z x.t)) := by
      rw [← heat_add]; congr 1; ring
    rw [heat_re_im H (I * (ζ - z x.t))] at e
    rw [heis]
    simp only [mul_assoc]
    rw [← ih, ← mul_assoc (heat H (I * ζ)), e, mul_assoc]

lemma sum_slices (H : Matrix n n ℂ) (z : ℝ → ℂ) :
    ∀ (s : List (Ins n)) (ζ : ℂ),
      ((slices H z ζ s).map Prod.fst).sum = (I * (ζ - zlast z ζ s)).re
  | [], ζ => by simp [slices, zlast]
  | x :: s, ζ => by
    simp only [slices, zlast, List.map_cons, List.sum_cons, sum_slices H z s (z x.t)]
    simp only [mul_re, I_re, I_im, sub_re, sub_im, zero_mul, one_mul, zero_sub]
    ring

lemma zlast_cons (z : ℝ → ℂ) (ζ : ℂ) (x : Ins n) (s : List (Ins n)) :
    zlast z ζ (x :: s) = zlast z (z x.t) s := rfl

lemma zlast_mem (z : ℝ → ℂ) : ∀ (s : List (Ins n)) (ζ : ℂ), s ≠ [] → ∃ x ∈ s, zlast z ζ s = z x.t
  | [], _, h => (h rfl).elim
  | [x], ζ, _ => ⟨x, by simp, rfl⟩
  | x :: y :: s, ζ, _ => by
    obtain ⟨w, hw, e⟩ := zlast_mem z (y :: s) (z x.t) (by simp)
    exact ⟨w, List.mem_cons_of_mem _ hw, e⟩

lemma zlast_indep (z : ℝ → ℂ) : ∀ (s : List (Ins n)) (ζ ζ' : ℂ), s ≠ [] →
    zlast z ζ s = zlast z ζ' s
  | [], _, _, h => (h rfl).elim
  | _ :: _, _, _, _ => rfl

/-- A sorted list: the times do not increase. -/
def Sorted (s : List (Ins n)) : Prop := s.Pairwise fun x y => y.t ≤ x.t

lemma slices_nonneg {H : Matrix n n ℂ} (hH : H.IsHermitian) (C : Contour) :
    ∀ (s : List (Ins n)) (ζ : ℂ), Sorted s → (∀ x ∈ s, ζ.im ≤ (C.z x.t).im) →
      (∀ x ∈ s, ‖x.op‖ ≤ 1) → ∀ p ∈ slices H C.z ζ s, 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1
  | [], _, _, _, _ => by simp [slices]
  | x :: s, ζ, hs, hζ, hop => by
    intro p hp
    simp only [slices, List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨?_, ?_⟩
      · have := hζ x (by simp)
        simp only [mul_re, I_re, I_im, sub_im, zero_mul, one_mul, zero_sub]
        linarith
      · refine (norm_mul_le _ _).trans (mul_le_one_real ?_ (norm_nonneg _) (hop x (by simp)))
        rw [mul_comm]
        exact heat_unitary hH _
    · have hs' := List.pairwise_cons.mp hs
      refine slices_nonneg hH C s (C.z x.t) hs'.2 (fun y hy => ?_)
        (fun y hy => hop y (List.mem_cons_of_mem _ hy)) p hp
      exact C.anti (hs'.1 y hy)

lemma beta_nonneg : 0 ≤ C.β := by simpa using C.width 0 0

/-- **Contour-ordered correlators of contractions are bounded by the partition function**, for a
    list sorted along the contour. -/
lemma norm_trace_sorted_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (s : List (Ins n))
    (hs : Sorted s) (hop : ∀ x ∈ s, ‖x.op‖ ≤ 1) :
    ‖(heat H C.β * (s.map fun x => heis H (C.z x.t) x.op).prod).trace‖ ≤ (heat H C.β).trace.re := by
  rcases eq_or_ne s [] with rfl | hne
  · simpa [word] using thermal_correlator_le H hH [(C.β, 1)] (by simp)
      (by simpa using ⟨beta_nonneg C, norm_one_matrix_le (n := n)⟩) 1 norm_one_matrix_le
  set w := zlast C.z 0 s
  set ζ := w - I * C.β
  have hw : zlast C.z ζ s = w := zlast_indep C.z s ζ 0 hne
  have key := heat_mul_prod_heis H C.z s ζ
  rw [hw] at key
  have e : (heat H C.β * (s.map fun x => heis H (C.z x.t) x.op).prod).trace =
      (word H (slices H C.z ζ s) * 1).trace := by
    have h1 : heat H C.β = heat H (C.β - I * ζ) * heat H (I * ζ) := by
      rw [← heat_add]; congr 1; ring
    rw [h1, mul_assoc, key, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← heat_add, mul_one]
    have h2 : I * w + (C.β - I * ζ) = 0 := by
      simp only [ζ]; ring_nf; rw [I_sq]; ring
    rw [h2, heat_zero, one_mul]
  rw [e]
  obtain ⟨x0, hx0, ex0⟩ := zlast_mem C.z s 0 hne
  have hsum : ((slices H C.z ζ s).map Prod.fst).sum = C.β := by
    rw [sum_slices, hw]
    simp only [ζ, sub_sub_cancel_left, mul_neg, ← mul_assoc, I_mul_I, neg_mul, one_mul, neg_neg]
    simp
  have h := thermal_correlator_le H hH (slices H C.z ζ s)
    (by cases s with
      | nil => exact (hne rfl).elim
      | cons x s => simp [slices])
    (slices_nonneg hH C s ζ hs (fun x hx => ?_) hop) 1 norm_one_matrix_le
  · rwa [hsum] at h
  · have h1 := C.width (x0.t) x.t
    simp only [ζ, sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
    rw [show w = C.z x0.t from ex0]
    linarith

lemma Ins.t_le {x y : Ins n} (h : x.le y) : y.t ≤ x.t := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

lemma Ins.le_refl (x : Ins n) : x.le x := Or.inr ⟨rfl, le_rfl⟩

lemma Ins.le_total (x y : Ins n) : x.le y ∨ y.le x := by
  rcases lt_trichotomy y.t x.t with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases _root_.le_total x.rank y.rank with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

lemma Ins.le_trans {x y w : Ins n} (h1 : x.le y) (h2 : y.le w) : x.le w := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h2.trans h1, h1'.trans h2'⟩

lemma Ins.eq_of_le {x y : Ins n} (h1 : x.le y) (h2 : y.le x) : x = y := by
  have ht : x.t = y.t := le_antisymm (Ins.t_le h2) (Ins.t_le h1)
  have r1 : x.rank ≤ y.rank := by
    rcases h1 with h | h
    · exact absurd ht (ne_of_gt h)
    · exact h.2
  have r2 : y.rank ≤ x.rank := by
    rcases h2 with h | h
    · exact absurd ht (ne_of_lt h)
    · exact h.2
  have e := embeddingToCardinal.injective (le_antisymm r1 r2)
  simp only [Prod.mk.injEq] at e
  exact Ins.ext ht e.1 e.2

instance : Std.Total (@Ins.le n) := ⟨Ins.le_total⟩
instance : IsTrans (Ins n) Ins.le := ⟨fun _ _ _ => Ins.le_trans⟩

lemma pairwise_tsort (l : List (Ins n)) : (tsort l).Pairwise Ins.le :=
  List.pairwise_insertionSort _ l

lemma sorted_tsort (l : List (Ins n)) : Sorted (tsort l) :=
  (pairwise_tsort l).imp Ins.t_le

/-- Contour ordering depends only on the multiset of insertions. -/
lemma tsort_perm {l l' : List (Ins n)} (h : l.Perm l') : tsort l = tsort l' :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Ins.eq_of_le h1 h2) (pairwise_tsort l)
    (pairwise_tsort l') (((List.perm_insertionSort _ l).trans h).trans
      (List.perm_insertionSort _ l').symm)

lemma mem_tsort {l : List (Ins n)} {x : Ins n} : x ∈ tsort l ↔ x ∈ l := List.mem_insertionSort _

/-- **Contour-ordered correlators of contractions are bounded by the partition function.** -/
theorem norm_ctr_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (l : List (Ins n))
    (hl : ∀ x ∈ l, ‖x.op‖ ≤ 1) : ‖ctr C H l‖ ≤ (heat H C.β).trace.re := by
  rw [ctr, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_trace_sorted_le C hH _ (sorted_tsort l) fun x hx => hl x (mem_tsort.1 hx)

/-! ### Measurability in the times -/

/-- `inv` through an index list. -/
def invB {ι : Type*} (q : ι → ι → Bool) : List ι → ℕ
  | [] => 0
  | i :: s => s.countP (fun j => q i j) + invB q s

lemma inv_map {ι : Type*} (g : ι → Ins n) : ∀ l : List ι,
    inv (l.map g) = invB (fun i j => (g i).odd && (g j).odd && !decide ((g i).le (g j))) l
  | [] => rfl
  | i :: s => by
    simp only [List.map_cons, inv, invB, inv_map g s, List.countP_map]
    rfl

lemma insertionSort_congr {α : Type*} {r r' : α → α → Prop} [DecidableRel r] [DecidableRel r']
    (h : ∀ a b, r a b ↔ r' a b) (l : List α) : l.insertionSort r = l.insertionSort r' := by
  have e : r = r' := funext₂ fun a b => propext (h a b)
  subst e
  congr

lemma tsort_map {ι : Type*} (g : ι → Ins n) (l : List ι) :
    tsort (l.map g) = (l.insertionSort fun i j => (g i).le (g j)).map g :=
  (List.map_insertionSort _ Ins.le g l fun _ _ _ _ => Iff.rfl).symm

lemma ctr_map {ι : Type*} (H : Matrix n n ℂ) (g : ι → Ins n) (l : List ι) :
    ctr C H (l.map g) =
      (-1) ^ invB (fun i j => (g i).odd && (g j).odd && !decide ((g i).le (g j))) l *
      (heat H C.β * ((l.insertionSort fun i j => (g i).le (g j)).map
        fun i => heis H (C.z (g i).t) (g i).op).prod).trace := by
  rw [ctr, tsort_map, inv_map, List.map_map]
  rfl

lemma continuous_heis (H : Matrix n n ℂ) (A : Matrix n n ℂ) : Continuous fun w => heis H w A := by
  have h := (differentiable_heat H).continuous
  unfold heis
  exact ((h.comp (continuous_const.mul continuous_id).neg).mul continuous_const).mul
    (h.comp (continuous_const.mul continuous_id))

lemma continuous_trace : Continuous fun M : Matrix n n ℂ => M.trace :=
  (Matrix.traceLinearMap n ℂ ℂ).continuous_of_finiteDimensional

lemma measurable_bool {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Bool}
    (h : MeasurableSet {ω | f ω = true}) : Measurable f := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · have : f ⁻¹' {false} = {ω | f ω = true}ᶜ := by ext; simp
    rw [this]; exact h.compl
  · exact h

/-- **The contour-ordered trace is measurable in the times.** The list `T` gives each insertion
    with a time that depends measurably on a parameter. -/
theorem measurable_ctr {Ω : Type*} [MeasurableSpace Ω] (H : Matrix n n ℂ)
    (T : List ((Ω → ℝ) × Matrix n n ℂ × Bool)) (hT : ∀ e ∈ T, Measurable e.1) :
    Measurable fun ω => ctr C H (T.map fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n)) := by
  set k := T.length
  have hτ : ∀ i : Fin k, Measurable (T.get i).1 := fun i => hT _ (List.get_mem _ _)
  let F : (Fin k → Fin k → Bool) × (Fin k → Fin k → Bool) → Ω → ℂ := fun pq ω =>
    (-1) ^ invB pq.2 (List.finRange k) * (heat H C.β *
      (((List.finRange k).insertionSort fun i j => pq.1 i j = true).map
        fun i => heis H (C.z ((T.get i).1 ω)) (T.get i).2.1).prod).trace
  let g : Ω → Fin k → Ins n := fun ω i => ⟨(T.get i).1 ω, (T.get i).2.1, (T.get i).2.2⟩
  let P : Ω → Fin k → Fin k → Bool := fun ω i j => decide ((g ω i).le (g ω j))
  let Q : Ω → Fin k → Fin k → Bool := fun ω i j =>
    (g ω i).odd && (g ω j).odd && !decide ((g ω i).le (g ω j))
  have e2 : ∀ ω, ctr C H (T.map fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n)) = F (P ω, Q ω) ω := by
    intro ω
    have e1 : T.map (fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n)) = (List.finRange k).map (g ω) := by
      conv_lhs => rw [← List.map_get_finRange T]
      rw [List.map_map]
      rfl
    rw [e1, ctr_map, insertionSort_congr (r' := fun i j => P ω i j = true)
      (fun a b => by simp only [P, decide_eq_true_eq])]
  have hle : ∀ i j, MeasurableSet {ω | (g ω i).le (g ω j)} := by
    intro i j
    simp only [Ins.le, Set.ofPred_or, Set.ofPred_and]
    exact (measurableSet_lt (hτ j) (hτ i)).union
      ((measurableSet_eq_fun (hτ j) (hτ i)).inter (MeasurableSet.const
        (embeddingToCardinal ((T.get i).2.1, (T.get i).2.2) ≤
          embeddingToCardinal ((T.get j).2.1, (T.get j).2.2))))
  have hPQ : Measurable fun ω => (P ω, Q ω) := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_)
      (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_)
    · refine measurable_bool ?_
      simpa [P] using hle i j
    · refine measurable_bool ?_
      simp only [Q, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [Set.ofPred_and, Set.ofPred_and]
      exact ((MeasurableSet.const ((T.get i).2.2 = true)).inter
        (MeasurableSet.const ((T.get j).2.2 = true))).inter (hle i j).compl
  have hF : ∀ pq, Measurable (F pq) := by
    intro pq
    have hz : Measurable fun ω => fun i => C.z ((T.get i).1 ω) :=
      measurable_pi_iff.mpr fun i => C.cont.measurable.comp (hτ i)
    have hc : Continuous fun w : Fin k → ℂ => (-1 : ℂ) ^ invB pq.2 (List.finRange k) *
        (heat H C.β * (((List.finRange k).insertionSort fun i j => pq.1 i j = true).map
          fun i => heis H (w i) (T.get i).2.1).prod).trace :=
      continuous_const.mul (continuous_trace.comp (continuous_const.mul
        (continuous_list_prod _ fun i _ => (continuous_heis H _).comp (continuous_apply i))))
    exact hc.measurable.comp hz
  have hU : Measurable fun x : Ω × ((Fin k → Fin k → Bool) × (Fin k → Fin k → Bool)) =>
      F x.2 x.1 := measurable_from_prod_countable_left fun pq => hF pq
  have hfun : (fun ω => ctr C H (T.map fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n))) =
      (fun x : Ω × ((Fin k → Fin k → Bool) × (Fin k → Fin k → Bool)) => F x.2 x.1) ∘
        (fun ω => (ω, (P ω, Q ω))) := funext e2
  rw [hfun]
  exact hU.comp (measurable_id.prodMk hPQ)

/-! ### Exchanging insertions -/

lemma heis_mul_heis (H : Matrix n n ℂ) (w : ℂ) (A B : Matrix n n ℂ) :
    heis H w A * heis H w B = heis H w (A * B) := by
  simp only [heis, mul_assoc]
  rw [← mul_assoc (heat H (I * w)) (heat H (-(I * w))), ← heat_add, add_neg_cancel, heat_zero,
    one_mul]

lemma orderedInsert_twice {α : Type*} (r : α → α → Prop) [DecidableRel r] (a : α) (ha : r a a) :
    ∀ L : List α, ∃ L₁ L₂, (L.orderedInsert r a).orderedInsert r a = L₁ ++ a :: a :: L₂
  | [] => ⟨[], [], by simp [ha]⟩
  | b :: L => by
    by_cases h : r a b
    · exact ⟨[], b :: L, by simp [h, ha]⟩
    · obtain ⟨L₁, L₂, e⟩ := orderedInsert_twice r a ha L
      exact ⟨b :: L₁, L₂, by simp [h, e]⟩

/-- A contour-ordered trace with the same nilpotent insertion twice vanishes. -/
lemma ctr_eq_zero_of_dup (H : Matrix n n ℂ) {l l' : List (Ins n)} {x : Ins n}
    (hl : l.Perm (x :: x :: l')) (hx : x.op * x.op = 0) : ctr C H l = 0 := by
  obtain ⟨L₁, L₂, e⟩ := orderedInsert_twice Ins.le x (Ins.le_refl x) (tsort l')
  have ht : tsort l = L₁ ++ x :: x :: L₂ := by
    rw [tsort_perm hl, tsort, List.insertionSort_cons, List.insertionSort_cons]
    exact e
  have h0 : ∀ Q : Matrix n n ℂ, heis H (C.z x.t) x.op * (heis H (C.z x.t) x.op * Q) = 0 := by
    intro Q
    rw [← mul_assoc, heis_mul_heis, hx]
    simp [heis]
  rw [ctr, ht]
  simp [List.prod_append, h0]

lemma ctr_zero_two (H : Matrix n n ℂ) (A M N : List (Ins n)) {x : Ins n}
    (hx : x.op * x.op = 0) : ctr C H (A ++ x :: (M ++ x :: N)) = 0 := by
  refine ctr_eq_zero_of_dup C H (l' := A ++ M ++ N) ?_ hx
  refine List.perm_middle.trans (List.Perm.cons x ?_)
  rw [← List.append_assoc]
  exact List.perm_middle

/-- `1` if the pair `x, y` of odd insertions is exchanged by contour ordering. -/
def cpair (x y : Ins n) : ℕ := if (x.odd && y.odd && !decide (x.le y)) = true then 1 else 0

lemma inv_swap (A B : List (Ins n)) (x y : Ins n) :
    inv (A ++ x :: y :: B) + cpair y x = inv (A ++ y :: x :: B) + cpair x y := by
  induction A with
  | nil =>
    simp only [List.nil_append, inv, List.countP_cons, cpair]
    omega
  | cons a A ih =>
    simp only [List.cons_append, inv]
    have : (A ++ x :: y :: B).countP (fun w => a.odd && w.odd && !decide (a.le w)) =
        (A ++ y :: x :: B).countP (fun w => a.odd && w.odd && !decide (a.le w)) :=
      List.Perm.countP_eq _ (List.Perm.append_left A (List.Perm.swap y x B))
    omega

lemma cpair_add {x y : Ins n} (hxy : x ≠ y) (hx : x.odd) (hy : y.odd) :
    cpair x y + cpair y x = 1 := by
  rcases Ins.le_total x y with h | h
  · have h' : ¬ y.le x := fun h' => hxy (Ins.eq_of_le h h')
    simp [cpair, hx, hy, h, h']
  · have h' : ¬ x.le y := fun h' => hxy (Ins.eq_of_le h' h)
    simp [cpair, hx, hy, h, h']

/-- Exchanging two different odd insertions flips the sign. -/
lemma ctr_swap (H : Matrix n n ℂ) (A B : List (Ins n)) {x y : Ins n} (hxy : x ≠ y) (hx : x.odd)
    (hy : y.odd) : ctr C H (A ++ x :: y :: B) = -ctr C H (A ++ y :: x :: B) := by
  have ht : tsort (A ++ x :: y :: B) = tsort (A ++ y :: x :: B) :=
    tsort_perm (List.Perm.append_left A (List.Perm.swap y x B))
  have h1 := inv_swap A B x y
  have h2 := cpair_add hxy hx hy
  have h3 : inv (A ++ x :: y :: B) = inv (A ++ y :: x :: B) + 1 ∨
      inv (A ++ y :: x :: B) = inv (A ++ x :: y :: B) + 1 := by
    unfold cpair at h1 h2
    split_ifs at h1 h2 <;> omega
  rw [ctr, ctr, ht]
  rcases h3 with h3 | h3 <;> rw [h3, pow_succ] <;> ring

/-- Exchanging two blocks of two odd nilpotent insertions leaves the trace unchanged. -/
lemma ctr_swap_blocks (H : Matrix n n ℂ) (A B : List (Ins n)) {x₁ x₂ y₁ y₂ : Ins n}
    (ho : x₁.odd ∧ x₂.odd ∧ y₁.odd ∧ y₂.odd)
    (hn : x₁.op * x₁.op = 0 ∧ x₂.op * x₂.op = 0) :
    ctr C H (A ++ x₁ :: x₂ :: y₁ :: y₂ :: B) = ctr C H (A ++ y₁ :: y₂ :: x₁ :: x₂ :: B) := by
  obtain ⟨o₁, o₂, o₃, o₄⟩ := ho
  by_cases e₁ : x₁ = y₁
  · subst e₁
    rw [show A ++ x₁ :: x₂ :: x₁ :: y₂ :: B = A ++ x₁ :: ([x₂] ++ x₁ :: (y₂ :: B)) by simp,
      show A ++ x₁ :: y₂ :: x₁ :: x₂ :: B = A ++ x₁ :: ([y₂] ++ x₁ :: (x₂ :: B)) by simp,
      ctr_zero_two C H _ _ _ hn.1, ctr_zero_two C H _ _ _ hn.1]
  by_cases e₂ : x₁ = y₂
  · subst e₂
    rw [show A ++ x₁ :: x₂ :: y₁ :: x₁ :: B = A ++ x₁ :: ([x₂, y₁] ++ x₁ :: B) by simp,
      show A ++ y₁ :: x₁ :: x₁ :: x₂ :: B = (A ++ [y₁]) ++ x₁ :: ([] ++ x₁ :: (x₂ :: B)) by simp,
      ctr_zero_two C H _ _ _ hn.1, ctr_zero_two C H _ _ _ hn.1]
  by_cases e₃ : x₂ = y₁
  · subst e₃
    rw [show A ++ x₁ :: x₂ :: x₂ :: y₂ :: B = (A ++ [x₁]) ++ x₂ :: ([] ++ x₂ :: (y₂ :: B)) by simp,
      show A ++ x₂ :: y₂ :: x₁ :: x₂ :: B = A ++ x₂ :: ([y₂, x₁] ++ x₂ :: B) by simp,
      ctr_zero_two C H _ _ _ hn.2, ctr_zero_two C H _ _ _ hn.2]
  by_cases e₄ : x₂ = y₂
  · subst e₄
    rw [show A ++ x₁ :: x₂ :: y₁ :: x₂ :: B = (A ++ [x₁]) ++ x₂ :: ([y₁] ++ x₂ :: B) by simp,
      show A ++ y₁ :: x₂ :: x₁ :: x₂ :: B = (A ++ [y₁]) ++ x₂ :: ([x₁] ++ x₂ :: B) by simp,
      ctr_zero_two C H _ _ _ hn.2, ctr_zero_two C H _ _ _ hn.2]
  calc ctr C H (A ++ x₁ :: x₂ :: y₁ :: y₂ :: B)
      = ctr C H ((A ++ [x₁]) ++ x₂ :: y₁ :: (y₂ :: B)) := by simp
    _ = -ctr C H ((A ++ [x₁]) ++ y₁ :: x₂ :: (y₂ :: B)) := ctr_swap C H _ _ e₃ o₂ o₃
    _ = -ctr C H (A ++ x₁ :: y₁ :: (x₂ :: y₂ :: B)) := by simp
    _ = ctr C H (A ++ y₁ :: x₁ :: (x₂ :: y₂ :: B)) := by rw [ctr_swap C H _ _ e₁ o₁ o₃, neg_neg]
    _ = ctr C H ((A ++ [y₁, x₁]) ++ x₂ :: y₂ :: B) := by simp
    _ = -ctr C H ((A ++ [y₁, x₁]) ++ y₂ :: x₂ :: B) := ctr_swap C H _ _ e₄ o₂ o₄
    _ = -ctr C H ((A ++ [y₁]) ++ x₁ :: y₂ :: (x₂ :: B)) := by simp
    _ = ctr C H ((A ++ [y₁]) ++ y₂ :: x₁ :: (x₂ :: B)) := by
      rw [ctr_swap C H _ _ e₂ o₁ o₄, neg_neg]
    _ = ctr C H (A ++ y₁ :: y₂ :: x₁ :: x₂ :: B) := by simp

/-- The insertions `d†(σ) d(σ')` of a pair of contour points `q = (σ, σ')`. -/
def pblock (d : Matrix n n ℂ) (q : ℝ × ℝ) : List (Ins n) := [⟨q.1, dᴴ, true⟩, ⟨q.2, d, true⟩]

/-- **Pairs commute under contour ordering**: permuting the pairs `d†d` does not change the
    contour-ordered trace, for a nilpotent `d`. -/
theorem ctr_perm_pairs (H : Matrix n n ℂ) {d : Matrix n n ℂ} (hd : d * d = 0)
    {L L' : List (ℝ × ℝ)} (h : L.Perm L') :
    ∀ X : List (Ins n),
      ctr C H (X ++ L.flatMap (pblock d)) = ctr C H (X ++ L'.flatMap (pblock d)) := by
  have hd' : dᴴ * dᴴ = 0 := by rw [← conjTranspose_mul, hd, conjTranspose_zero]
  induction h with
  | nil => intro X; rfl
  | cons q _ ih =>
    intro X
    simpa [List.flatMap_cons, pblock] using ih (X ++ pblock d q)
  | swap q q' l =>
    intro X
    simpa [List.flatMap_cons, pblock] using
      ctr_swap_blocks C H X (l.flatMap (pblock d)) (x₁ := ⟨q'.1, dᴴ, true⟩)
        (x₂ := ⟨q'.2, d, true⟩) (y₁ := ⟨q.1, dᴴ, true⟩) (y₂ := ⟨q.2, d, true⟩)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨hd', hd⟩
  | trans _ _ ih₁ ih₂ => intro X; exact (ih₁ X).trans (ih₂ X)

/-! ### The functional -/

/-- The insertions `d†(σ_j) d(σ'_j)` of the pairs `p j = (σ_j, σ'_j)`. -/
def pairs (d : Matrix n n ℂ) {m : ℕ} (p : Fin m → ℝ × ℝ) : List (Ins n) :=
  (List.ofFn p).flatMap (pblock d)

/-- The template of `X ++ pairs d p`, with times as functions of `p`. -/
def template (d : Matrix n n ℂ) (X : List (Ins n)) (m : ℕ) :
    List (((Fin m → ℝ × ℝ) → ℝ) × Matrix n n ℂ × Bool) :=
  X.map (fun x => (fun _ => x.t, x.op, x.odd)) ++
    (List.finRange m).flatMap fun j => [(fun p => (p j).1, dᴴ, true), (fun p => (p j).2, d, true)]

lemma template_map (d : Matrix n n ℂ) (X : List (Ins n)) {m : ℕ} (p : Fin m → ℝ × ℝ) :
    (template d X m).map (fun e => (⟨e.1 p, e.2.1, e.2.2⟩ : Ins n)) = X ++ pairs d p := by
  simp only [template, List.map_append, List.map_map, pairs, pblock, List.ofFn_eq_map,
    List.flatMap_map, List.map_flatMap]
  congr 1
  conv_rhs => rw [← List.map_id X]
  rfl

lemma measurable_ctr_pairs (H d : Matrix n n ℂ) (X : List (Ins n)) (m : ℕ) :
    Measurable fun p : Fin m → ℝ × ℝ => ctr C H (X ++ pairs d p) := by
  have h := measurable_ctr C H (template d X m) (by
    intro e he
    simp only [template, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨x, -, rfl⟩ | ⟨j, rfl | rfl⟩
    · exact measurable_const
    · exact measurable_fst.comp (measurable_pi_apply j)
    · exact measurable_snd.comp (measurable_pi_apply j))
  simpa only [template_map] using h

lemma norm_ctr_pairs_le {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {X : List (Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) {m : ℕ} (p : Fin m → ℝ × ℝ) :
    ‖ctr C H (X ++ pairs d p)‖ ≤ (heat H C.β).trace.re := by
  refine norm_ctr_le C hH _ fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · exact hX x hx
  · simp only [pairs, pblock, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨q, -, rfl | rfl⟩ := hx
    · rwa [Matrix.l2_opNorm_conjTranspose]
    · exact hd

variable (μ : Measure ℝ)

/-- `m` pairs of contour points. -/
abbrev pm (m : ℕ) : Measure (Fin m → ℝ × ℝ) := Measure.pi fun _ => μ.prod μ

/-- The norm `‖K‖₁ = ∫∫ |K|`. -/
def knorm (K : ℝ × ℝ → ℂ) : ℝ := ∫ q, ‖K q‖ ∂μ.prod μ

/-- The `m`-th term `(1/m!) ∫ ∏ K(p_j) ⟨T_C X ∏ d†d⟩`. -/
def term (H d : Matrix n n ℂ) (K : ℝ × ℝ → ℂ) (X : List (Ins n)) (m : ℕ) : ℂ :=
  (m.factorial : ℂ)⁻¹ * ∫ p, (∏ j, K (p j)) * ctr C H (X ++ pairs d p) ∂pm μ m

/-- **The hybridization functional** `N_K[X] = ∑ₙ (1/n!) ∫ ∏ K(σ_j, σ'_j) ⟨T_C X ∏ d†(σ_j) d(σ'_j)⟩`
    of the impurity with Hamiltonian `H`, for any kernel `K`. -/
def hyb (H d : Matrix n n ℂ) (K : ℝ × ℝ → ℂ) (X : List (Ins n)) : ℂ := ∑' m, term C μ H d K X m

variable [IsFiniteMeasure μ] {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
  {K : ℝ × ℝ → ℂ} (hK : Integrable K (μ.prod μ)) {X : List (Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)

lemma knorm_nonneg (K : ℝ × ℝ → ℂ) : 0 ≤ knorm μ K := integral_nonneg fun _ => norm_nonneg _

lemma integral_prod_norm (K : ℝ × ℝ → ℂ) (m : ℕ) :
    ∫ p, ∏ j, ‖K (p j)‖ ∂pm μ m = knorm μ K ^ m := by
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ q => ‖K q‖), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rfl

include hK in
lemma integrable_prod_norm (m : ℕ) : Integrable (fun p => ∏ j, ‖K (p j)‖) (pm μ m) :=
  Integrable.fintype_prod (f := fun _ q => ‖K q‖) fun _ => hK.norm

include hH hd hK hX in
lemma integrable_term (m : ℕ) :
    Integrable (fun p => (∏ j, K (p j)) * ctr C H (X ++ pairs d p)) (pm μ m) := by
  refine Integrable.mono' ((integrable_prod_norm μ hK m).const_mul (heat H C.β).trace.re)
    (((Integrable.fintype_prod (f := fun _ q => K q) fun _ => hK).aestronglyMeasurable).mul
      (measurable_ctr_pairs C H d X m).aestronglyMeasurable) (Filter.Eventually.of_forall
        fun p => ?_)
  rw [norm_mul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_ctr_pairs_le C hH hd hX p)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

include hH hd hK hX in
lemma norm_term_le (m : ℕ) :
    ‖term C μ H d K X m‖ ≤ (heat H C.β).trace.re * (knorm μ K ^ m / m.factorial) := by
  rw [term, norm_mul, norm_inv, Complex.norm_natCast]
  have h : ‖∫ p, (∏ j, K (p j)) * ctr C H (X ++ pairs d p) ∂pm μ m‖ ≤
      (heat H C.β).trace.re * knorm μ K ^ m := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_prod_norm, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((integrable_prod_norm μ hK m).const_mul _) (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [norm_mul, norm_prod, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_ctr_pairs_le C hH hd hX p)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc (m.factorial : ℝ)⁻¹ * ‖∫ p, (∏ j, K (p j)) * ctr C H (X ++ pairs d p) ∂pm μ m‖
      ≤ (m.factorial : ℝ)⁻¹ * ((heat H C.β).trace.re * knorm μ K ^ m) := by gcongr
    _ = _ := by ring

lemma hasSum_exp (x : ℝ) : HasSum (fun m : ℕ => x ^ m / m.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

include hH hd hK hX in
lemma summable_term : Summable (term C μ H d K X) :=
  Summable.of_norm_bounded ((hasSum_exp (knorm μ K)).summable.mul_left _)
    (norm_term_le C μ hH hd hK hX)

include hH hd hK hX in
/-- **The functional is entire** (eq:entire): `|N_K[X]| ≤ Tr e^{-βH} e^{‖K‖₁}` for every integrable
    kernel, physical or not. -/
theorem norm_hyb_le : ‖hyb C μ H d K X‖ ≤ (heat H C.β).trace.re * Real.exp (knorm μ K) := by
  exact tsum_of_norm_bounded ((hasSum_exp (knorm μ K)).mul_left _) (norm_term_le C μ hH hd hK hX)

end

end ImpurityComplexity.Hyb
