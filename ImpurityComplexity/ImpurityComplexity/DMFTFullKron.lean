import ImpurityComplexity.DMFTFullPair
import Batteries.Tactic.OpenPrivate

/-!
# Contour-ordered traces of two decoupled fermionic systems

For insertions at distinct points the contour order is the order in time (`tsort_eq`), and the trace
of a product of operators `A ⊗ C` in the thermal state of `H ⊗ 1 + 1 ⊗ H'` factorizes (`utr_kron`).
In a fermionic product the odd operators `C` of the second system carry the parity `P` of the first.
`string_pair` removes these strings from a pair `A P ⊗ C`, `P D ⊗ C'`: the ordered trace of the
product is the product of the ordered traces, with the signs of both (`ctr_two`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Kronecker Matrix.Norms.L2Operator

open private heat_kron_sum from ImpurityComplexity.DMFTUnconditional

variable {n b : Type*} [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]

/-! ### Ordering lists with distinct times -/

/-- The insertions stand at distinct points. -/
def Dis (l : List (Ins n)) : Prop := l.Pairwise fun x y => x.t ≠ y.t

/-- The points decrease strictly along the list. -/
def SSorted (l : List (Ins n)) : Prop := l.Pairwise fun x y => y.t < x.t

lemma Dis.perm {l l' : List (Ins n)} (h : Dis l) (hp : l.Perm l') : Dis l' :=
  hp.pairwise h fun h => h.symm

lemma SSorted.dis {l : List (Ins n)} (h : SSorted l) : Dis l := h.imp fun h => h.ne'

lemma tsort_eq {l s : List (Ins n)} (hp : l.Perm s) (hs : SSorted s) : tsort l = s := by
  rw [tsort_perm hp]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Ins.eq_of_le h1 h2) (pairwise_tsort s)
    (hs.imp fun h => Or.inl h) (List.perm_insertionSort _ s)

lemma tsort_perm' (l : List (Ins n)) : l.Perm (tsort l) := (List.perm_insertionSort _ l).symm

lemma Dis.sorted {l : List (Ins n)} (h : Dis l) : SSorted (tsort l) := by
  have h1 := sorted_tsort l
  have h2 : Dis (tsort l) := h.perm (tsort_perm' l)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2.symm

/-- The contour-ordered trace without the sign. -/
def utr (C : Contour) (H : Matrix n n ℂ) (l : List (Ins n)) : ℂ :=
  (heat H C.β * prodH C H (tsort l)).trace

lemma ctr_eq_utr (C : Contour) (H : Matrix n n ℂ) (l : List (Ins n)) :
    ctr C H l = (-1) ^ inv l * utr C H l := rfl

lemma utr_perm (C : Contour) (H : Matrix n n ℂ) {l l' : List (Ins n)} (h : l.Perm l') :
    utr C H l = utr C H l' := by rw [utr, utr, tsort_perm h]

lemma heis_one (H : Matrix n n ℂ) (z : ℂ) : heis H z 1 = 1 := by
  rw [heis, Matrix.mul_one, ← heat_add, neg_add_cancel, heat_zero]

/-- An insertion of the identity can be removed. -/
lemma utr_one (C : Contour) (H : Matrix n n ℂ) (l : List (Ins n)) (t : ℝ) (o : Bool)
    (h : ∀ y ∈ l, y.t ≠ t) : utr C H (l ++ [⟨t, 1, o⟩]) = utr C H l := by
  rw [utr, tsort_insert l ⟨t, 1, o⟩ h, prodH_append, prodH_cons, heis_one, Matrix.one_mul,
    ← prodH_append, List.take_append_drop, utr]

/-- Splitting an ordered list at a point `σ` that is none of its points. -/
lemma exists_split (σ : ℝ) {s : List (Ins n)} (hs : SSorted s) (hσ : ∀ y ∈ s, y.t ≠ σ) :
    ∃ s₁ s₂, s = s₁ ++ s₂ ∧ (∀ y ∈ s₁, σ < y.t) ∧ ∀ y ∈ s₂, y.t < σ :=
  ⟨_, _, (List.take_append_drop (split σ s) s).symm, fun _ hy => lt_of_mem_take_split hy,
    fun y hy => lt_of_le_of_ne (le_of_mem_drop_split (hs.imp fun h => h.le) hy)
      (hσ y (List.mem_of_mem_drop hy))⟩

/-! ### Two systems -/

/-- An insertion `A ⊗ C` in a product of two systems. -/
structure DI (n b : Type*) where
  t : ℝ
  A : Matrix n n ℂ
  C : Matrix b b ℂ
  odd : Bool

/-- The first factor. -/
def DI.fst (x : DI n b) : Ins n := ⟨x.t, x.A, x.odd⟩
/-- The second factor. -/
def DI.snd (x : DI n b) : Ins b := ⟨x.t, x.C, x.odd⟩
/-- The product. -/
def DI.kr (x : DI n b) : Ins (n × b) := ⟨x.t, x.A ⊗ₖ x.C, x.odd⟩

lemma exists_sorted (L : List (DI n b)) (h : L.Pairwise fun x y => x.t ≠ y.t) :
    ∃ s, L.Perm s ∧ s.Pairwise fun x y => y.t < x.t := by
  classical
  let r : DI n b → DI n b → Prop := fun x y => y.t ≤ x.t
  have : Std.Total r := ⟨fun x y => _root_.le_total y.t x.t⟩
  have : IsTrans (DI n b) r := ⟨fun _ _ _ h1 h2 => _root_.le_trans h2 h1⟩
  have hp : L.Perm (L.insertionSort r) := (List.perm_insertionSort r L).symm
  exact ⟨_, hp, ((List.pairwise_insertionSort r L).and (hp.pairwise h fun h => h.symm)).imp
    fun h => lt_of_le_of_ne h.1 h.2.symm⟩

lemma heis_kron (H : Matrix n n ℂ) (H' : Matrix b b ℂ) (z : ℂ) (A : Matrix n n ℂ)
    (B : Matrix b b ℂ) :
    heis (H ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix n n ℂ) ⊗ₖ H') z (A ⊗ₖ B) =
      heis H z A ⊗ₖ heis H' z B := by
  simp only [heis, heat_kron_sum, ← mul_kronecker_mul]

/-- **The trace of a decoupled system factorizes** for insertions at distinct points. -/
lemma utr_kron (C : Contour) (H : Matrix n n ℂ) (H' : Matrix b b ℂ) (L : List (DI n b))
    (h : L.Pairwise fun x y => x.t ≠ y.t) :
    utr C (H ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix n n ℂ) ⊗ₖ H') (L.map DI.kr) =
      utr C H (L.map DI.fst) * utr C H' (L.map DI.snd) := by
  obtain ⟨s, hp, hs⟩ := exists_sorted L h
  have h1 : tsort (L.map DI.kr) = s.map DI.kr := tsort_eq (hp.map _) (List.pairwise_map.mpr hs)
  have h2 : tsort (L.map DI.fst) = s.map DI.fst := tsort_eq (hp.map _) (List.pairwise_map.mpr hs)
  have h3 : tsort (L.map DI.snd) = s.map DI.snd := tsort_eq (hp.map _) (List.pairwise_map.mpr hs)
  have hprod : ∀ s : List (DI n b),
      prodH C (H ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix n n ℂ) ⊗ₖ H') (s.map DI.kr) =
        prodH C H (s.map DI.fst) ⊗ₖ prodH C H' (s.map DI.snd) := by
    intro s
    induction s with
    | nil => simp [prodH]
    | cons x s ih =>
      simp only [List.map_cons, prodH_cons, ih]
      rw [show (DI.kr x).op = x.A ⊗ₖ x.C from rfl, show (DI.kr x).t = x.t from rfl, heis_kron,
        ← mul_kronecker_mul]
      rfl
  rw [utr, utr, utr, h1, h2, h3, hprod, heat_kron_sum, ← mul_kronecker_mul, trace_kronecker]

lemma inv_map_congr {α : Type*} {m : Type*} [Fintype m] [DecidableEq m] (f : α → Ins n)
    (g : α → Ins m) (ht : ∀ x, (f x).t = (g x).t) (ho : ∀ x, (f x).odd = (g x).odd) :
    ∀ L : List α, Dis (L.map f) → inv (L.map f) = inv (L.map g)
  | [], _ => rfl
  | x :: L, h => by
    rw [Dis, List.map_cons, List.pairwise_cons] at h
    simp only [List.map_cons, inv, List.countP_map, inv_map_congr f g ht ho L h.2]
    congr 1
    refine List.countP_congr fun y hy => ?_
    have hne : (f x).t ≠ (f y).t := h.1 _ (List.mem_map_of_mem hy)
    have h1 : (f x).le (f y) ↔ (g x).le (g y) := by
      simp only [Ins.le, ← ht, hne.symm, false_and, or_false]
    simp only [Function.comp_apply, h1, ho]

/-! ### Parity strings -/

variable {P H : Matrix n n ℂ}

/-- The insertion has a definite parity. -/
def Graded (P : Matrix n n ℂ) (y : Ins n) : Prop :=
  P * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * P)

lemma commute_heat (hPH : P * H = H * P) (w : ℂ) : P * heat H w = heat H w * P := by
  have h : Commute P (w • -H) := (Commute.neg_right hPH).smul_right w
  exact h.exp_right.eq

lemma P_heis (hPH : P * H = H * P) (z : ℂ) {A : Matrix n n ℂ} {c : ℂ}
    (h : P * A = c • (A * P)) : P * heis H z A = c • (heis H z A * P) := by
  simp only [heis]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, commute_heat hPH, Matrix.mul_assoc _ P, h]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, commute_heat hPH]

/-- The parity passes through a product of graded insertions with the sign of its odd ones. -/
lemma P_prodH (C : Contour) (hPH : P * H = H * P) : ∀ l : List (Ins n), (∀ y ∈ l, Graded P y) →
    P * prodH C H l = ((-1 : ℂ) ^ nodd l) • (prodH C H l * P)
  | [], _ => by simp [prodH, nodd]
  | y :: l, h => by
    have h1 := P_heis hPH (C.z y.t) (h y (by simp))
    have h2 := P_prodH C hPH l fun w hw => h w (by simp [hw])
    rw [prodH_cons, ← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_assoc, h2, nodd_cons,
      Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    cases y.odd <;> simp [pow_succ]

lemma heis_mul_P (hPH : P * H = H * P) (z : ℂ) (A : Matrix n n ℂ) :
    heis H z (A * P) = heis H z A * P := by
  simp only [heis, Matrix.mul_assoc, commute_heat hPH]

lemma heis_P_mul (hPH : P * H = H * P) (z : ℂ) (A : Matrix n n ℂ) :
    heis H z (P * A) = P * heis H z A := by
  simp only [heis, ← Matrix.mul_assoc, commute_heat hPH]

lemma countP_later (s : List (Ins n)) (x : Ins n) (hx : x.odd = true) :
    ((∀ y ∈ s, x.t < y.t) → s.countP (fun y => y.odd && x.odd && !decide (y.le x)) = 0) ∧
      ((∀ y ∈ s, y.t < x.t) → s.countP (fun y => y.odd && x.odd && !decide (y.le x)) = nodd s) := by
  constructor
  · intro h
    rw [List.countP_eq_zero]
    intro y hy
    have : y.le x := Or.inl (h y hy)
    simp [this]
  · intro h
    refine List.countP_congr fun y hy => ?_
    have : ¬ y.le x := by
      rintro (h' | ⟨h', -⟩)
      · exact lt_asymm h' (h y hy)
      · exact (h y hy).ne' h'
    simp [this, hx]

/-- **Removing a pair of parity strings.** For graded insertions `Z` and odd `A`, `D` at distinct
    points, the pair `A P`, `P D` of even insertions gives the ordered trace of the odd pair `A`,
    `D`, up to the sign of the order of the two. -/
theorem string_pair (C : Contour) (hPP : P * P = 1) (hPH : P * H = H * P) {A D : Matrix n n ℂ}
    (hA : P * A = -(A * P)) (hD : P * D = -(D * P)) {Z : List (Ins n)} (hZ : ∀ y ∈ Z, Graded P y)
    (hd : Dis Z) {τ τ' : ℝ} (hτ : ∀ y ∈ Z, y.t ≠ τ) (hτ' : ∀ y ∈ Z, y.t ≠ τ') (hne : τ ≠ τ') :
    (-1) ^ inv Z * utr C H (Z ++ [⟨τ, A * P, false⟩, ⟨τ', P * D, false⟩]) =
      (if τ < τ' then -1 else 1) * ctr C H (Z ++ [⟨τ, A, true⟩, ⟨τ', D, true⟩]) := by
  have hp := tsort_perm' Z
  have hs := hd.sorted
  set s := tsort Z with hsd
  have hgs : ∀ y ∈ s, Graded P y := fun y hy => hZ y (hp.mem_iff.mpr hy)
  have hA' : ∀ z, P * heis H z A = -(heis H z A * P) := fun z => by
    have h := P_heis hPH z (c := -1) (by rw [neg_one_smul]; exact hA)
    rwa [neg_one_smul] at h
  have hD' : ∀ z, P * heis H z D = -(heis H z D * P) := fun z => by
    have h := P_heis hPH z (c := -1) (by rw [neg_one_smul]; exact hD)
    rwa [neg_one_smul] at h
  -- the sign of the odd pair
  have hinv : inv (Z ++ [⟨τ, A, true⟩, ⟨τ', D, true⟩]) = inv Z +
      s.countP (fun y => y.odd && true && !decide (y.le ⟨τ, A, true⟩)) +
      (s.countP (fun y => y.odd && true && !decide (y.le ⟨τ', D, true⟩)) +
        if τ < τ' then 1 else 0) := by
    rw [show Z ++ [⟨τ, A, true⟩, ⟨τ', D, true⟩] =
      (Z ++ [(⟨τ, A, true⟩ : Ins n)]) ++ [(⟨τ', D, true⟩ : Ins n)] by simp, inv_append_one,
      inv_append_one, List.countP_append, hp.countP_eq, hp.countP_eq]
    congr 2
    have hle : (⟨τ, A, true⟩ : Ins n).le ⟨τ', D, true⟩ ↔ ¬ τ < τ' := by
      simp only [Ins.le, hne.symm, false_and, or_false, not_lt]
      exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h hne.symm⟩
    by_cases h : τ < τ' <;> simp [hle, h]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- `τ < τ'`: the operator `D` stands to the left
    obtain ⟨s₁, r, e1, h1, h2⟩ := exists_split τ' hs fun y hy => hτ' y (hp.mem_iff.mpr hy)
    have hr : SSorted r := (List.pairwise_append.mp (e1 ▸ hs)).2.1
    obtain ⟨s₂, s₃, e2, h3, h4⟩ := exists_split τ hr fun y hy =>
      hτ y (hp.mem_iff.mpr (by rw [e1]; exact List.mem_append_right _ hy))
    subst e2
    have hs' := hs
    rw [e1, SSorted, List.pairwise_append, List.pairwise_append] at hs'
    obtain ⟨g1, ⟨g2, g3, g23⟩, g12⟩ := hs'
    have key : ∀ (a d : Matrix n n ℂ) (o : Bool),
        tsort (Z ++ [⟨τ, a, o⟩, ⟨τ', d, o⟩]) =
          s₁ ++ (⟨τ', d, o⟩ :: s₂ ++ ⟨τ, a, o⟩ :: s₃) := by
      intro a d o
      have : DecidableEq (Ins n) := Classical.decEq _
      refine tsort_eq ?_ ?_
      · refine (hp.append_right _).trans ?_
        rw [e1, List.perm_iff_count]
        intro w
        simp only [List.count_append, List.count_cons, List.count_nil]
        omega
      · rw [SSorted, List.pairwise_append]
        refine ⟨g1, ?_, ?_⟩
        · rw [List.cons_append, List.pairwise_cons, List.pairwise_append, List.pairwise_cons]
          refine ⟨?_, g2, ⟨h4, g3⟩, ?_⟩
          · intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact h2 y (List.mem_append_left _ hy)
            · rcases List.mem_cons.mp hy with rfl | hy
              · exact hlt
              · exact h2 y (List.mem_append_right _ hy)
          · intro x hx y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact h3 x hx
            · exact g23 x hx y hy
        · intro x hx y hy
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | hy | rfl | hy
          · exact h1 x hx
          · exact g12 x hx y (List.mem_append_left _ hy)
          · exact hlt.trans (h1 x hx)
          · exact g12 x hx y (List.mem_append_right _ hy)
    have hc1 : s.countP (fun y => y.odd && true && !decide (y.le ⟨τ, A, true⟩)) = nodd s₃ := by
      rw [e1, List.countP_append, List.countP_append, (countP_later s₁ ⟨τ, A, true⟩ rfl).1
        fun y hy => hlt.trans (h1 y hy), (countP_later s₂ ⟨τ, A, true⟩ rfl).1 h3,
        (countP_later s₃ ⟨τ, A, true⟩ rfl).2 h4]
      simp
    have hc2 : s.countP (fun y => y.odd && true && !decide (y.le ⟨τ', D, true⟩)) =
        nodd s₂ + nodd s₃ := by
      rw [e1, List.countP_append, (countP_later s₁ ⟨τ', D, true⟩ rfl).1 h1,
        (countP_later (s₂ ++ s₃) ⟨τ', D, true⟩ rfl).2 h2, nodd_append, zero_add]
    have hP2 := P_prodH C hPH s₂ fun y hy => hgs y (by rw [e1]; simp [hy])
    have hu : utr C H (Z ++ [⟨τ, A * P, false⟩, ⟨τ', P * D, false⟩]) =
        (-1) ^ nodd s₂ * utr C H (Z ++ [⟨τ, A, true⟩, ⟨τ', D, true⟩]) := by
      rw [utr, utr, key, key]
      simp only [prodH_append, List.cons_append, prodH_cons, heis_mul_P hPH, heis_P_mul hPH]
      have e : P * heis H (C.z τ') D * (prodH C H s₂ * (heis H (C.z τ) A * P * prodH C H s₃)) =
          ((-1 : ℂ) ^ nodd s₂) •
            (heis H (C.z τ') D * (prodH C H s₂ * (heis H (C.z τ) A * prodH C H s₃))) := by
        rw [hD', Matrix.neg_mul, Matrix.mul_assoc _ P, ← Matrix.mul_assoc P, hP2, Matrix.smul_mul,
          Matrix.mul_assoc _ P, ← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hA', Matrix.neg_mul,
          Matrix.neg_mul, Matrix.mul_assoc _ P P, hPP, Matrix.mul_one]
        simp only [Matrix.mul_neg, Matrix.mul_smul, smul_neg, neg_neg]
      rw [e, Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [hu, ctr_eq_utr, hinv, hc1, hc2]
    simp only [hlt, ite_true]
    have e3 : ((-1 : ℂ)) ^ (nodd s₃ + nodd s₃) = 1 := by
      rw [← two_mul, pow_mul]; simp
    calc _ = (-1 : ℂ) ^ inv Z * (-1) ^ nodd s₂ *
          utr C H (Z ++ [⟨τ, A, true⟩, ⟨τ', D, true⟩]) := by ring
      _ = (-1 : ℂ) ^ inv Z * (-1) ^ nodd s₂ * ((-1) ^ (nodd s₃ + nodd s₃)) *
          utr C H (Z ++ [⟨τ, A, true⟩, ⟨τ', D, true⟩]) := by rw [e3, mul_one]
      _ = _ := by ring
  · -- `τ' < τ`: the operator `A` stands to the left
    obtain ⟨s₁, r, e1, h1, h2⟩ := exists_split τ hs fun y hy => hτ y (hp.mem_iff.mpr hy)
    have hr : SSorted r := (List.pairwise_append.mp (e1 ▸ hs)).2.1
    obtain ⟨s₂, s₃, e2, h3, h4⟩ := exists_split τ' hr fun y hy =>
      hτ' y (hp.mem_iff.mpr (by rw [e1]; exact List.mem_append_right _ hy))
    subst e2
    have hs' := hs
    rw [e1, SSorted, List.pairwise_append, List.pairwise_append] at hs'
    obtain ⟨g1, ⟨g2, g3, g23⟩, g12⟩ := hs'
    have key : ∀ (a d : Matrix n n ℂ) (o : Bool),
        tsort (Z ++ [⟨τ, a, o⟩, ⟨τ', d, o⟩]) =
          s₁ ++ (⟨τ, a, o⟩ :: s₂ ++ ⟨τ', d, o⟩ :: s₃) := by
      intro a d o
      have : DecidableEq (Ins n) := Classical.decEq _
      refine tsort_eq ?_ ?_
      · refine (hp.append_right _).trans ?_
        rw [e1, List.perm_iff_count]
        intro w
        simp only [List.count_append, List.count_cons, List.count_nil]
        omega
      · rw [SSorted, List.pairwise_append]
        refine ⟨g1, ?_, ?_⟩
        · rw [List.cons_append, List.pairwise_cons, List.pairwise_append, List.pairwise_cons]
          refine ⟨?_, g2, ⟨h4, g3⟩, ?_⟩
          · intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact h2 y (List.mem_append_left _ hy)
            · rcases List.mem_cons.mp hy with rfl | hy
              · exact hlt
              · exact h2 y (List.mem_append_right _ hy)
          · intro x hx y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact h3 x hx
            · exact g23 x hx y hy
        · intro x hx y hy
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | hy | rfl | hy
          · exact h1 x hx
          · exact g12 x hx y (List.mem_append_left _ hy)
          · exact hlt.trans (h1 x hx)
          · exact g12 x hx y (List.mem_append_right _ hy)
    have hc1 : s.countP (fun y => y.odd && true && !decide (y.le ⟨τ, A, true⟩)) =
        nodd s₂ + nodd s₃ := by
      rw [e1, List.countP_append, (countP_later s₁ ⟨τ, A, true⟩ rfl).1 h1,
        (countP_later (s₂ ++ s₃) ⟨τ, A, true⟩ rfl).2 h2, nodd_append, zero_add]
    have hc2 : s.countP (fun y => y.odd && true && !decide (y.le ⟨τ', D, true⟩)) = nodd s₃ := by
      rw [e1, List.countP_append, List.countP_append, (countP_later s₁ ⟨τ', D, true⟩ rfl).1
        fun y hy => hlt.trans (h1 y hy), (countP_later s₂ ⟨τ', D, true⟩ rfl).1 h3,
        (countP_later s₃ ⟨τ', D, true⟩ rfl).2 h4]
      simp
    have hP2 := P_prodH C hPH s₂ fun y hy => hgs y (by rw [e1]; simp [hy])
    have hu : utr C H (Z ++ [⟨τ, A * P, false⟩, ⟨τ', P * D, false⟩]) =
        (-1) ^ nodd s₂ * utr C H (Z ++ [⟨τ, A, true⟩, ⟨τ', D, true⟩]) := by
      rw [utr, utr, key, key]
      simp only [prodH_append, List.cons_append, prodH_cons, heis_mul_P hPH, heis_P_mul hPH]
      have e : heis H (C.z τ) A * P * (prodH C H s₂ * (P * heis H (C.z τ') D * prodH C H s₃)) =
          ((-1 : ℂ) ^ nodd s₂) •
            (heis H (C.z τ) A * (prodH C H s₂ * (heis H (C.z τ') D * prodH C H s₃))) := by
        rw [Matrix.mul_assoc _ P, ← Matrix.mul_assoc P, hP2, Matrix.smul_mul,
          Matrix.mul_assoc _ P, ← Matrix.mul_assoc P, ← Matrix.mul_assoc P P, hPP, Matrix.one_mul,
          Matrix.mul_smul]
      rw [e, Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [hu, ctr_eq_utr, hinv, hc1, hc2]
    simp only [not_lt.mpr hlt.le, ite_false]
    have e3 : ((-1 : ℂ)) ^ (nodd s₃ + nodd s₃) = 1 := by
      rw [← two_mul, pow_mul]; simp
    calc _ = (-1 : ℂ) ^ inv Z * (-1) ^ nodd s₂ *
          utr C H (Z ++ [⟨τ, A, true⟩, ⟨τ', D, true⟩]) := by ring
      _ = (-1 : ℂ) ^ inv Z * (-1) ^ nodd s₂ * ((-1) ^ (nodd s₃ + nodd s₃)) *
          utr C H (Z ++ [⟨τ, A, true⟩, ⟨τ', D, true⟩]) := by rw [e3, mul_one]
      _ = _ := by ring

end

end ImpurityComplexity.Hyb
