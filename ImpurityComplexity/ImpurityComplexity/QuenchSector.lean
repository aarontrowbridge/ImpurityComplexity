import ImpurityComplexity.QuenchCounter

/-!
# The auxiliary modes of an impurity with a counter stay in a small sector

Let `k`, `k'` be the counters of the two sides of a density matrix and `f`, `g` the numbers of
occupied modes of the two types. A coupling that lowers a counter empties a mode of its side; one that
raises a counter fills a mode of its side or empties one of the other side. So `f ≤ k` and `g ≤ k'` are
preserved, and `(k - f) - (k' - g)` does not change. `qaux_eq_qsec`: the auxiliary correlator is
computed by the matrices restricted to these configurations.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Thermofield Exchange ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {i : Type*} [Fintype i] [DecidableEq i] {n K : ℕ} {P : Matrix i i ℂ}
variable {J : Type*} [Fintype J] [LinearOrder J]

/-! ## Occupied modes of the two types -/

/-- The occupied modes of the first type. -/
def lf (T : Finset (Lex (J ⊕ J))) : Finset J := Finset.univ.filter fun j => toLex (.inl j) ∈ T
/-- The occupied modes of the second type. -/
def rt (T : Finset (Lex (J ⊕ J))) : Finset J := Finset.univ.filter fun j => toLex (.inr j) ∈ T

lemma lf_empty : lf (∅ : Finset (Lex (J ⊕ J))) = ∅ := by simp [lf]
lemma rt_empty : rt (∅ : Finset (Lex (J ⊕ J))) = ∅ := by simp [rt]

lemma jw_inl {j : J} {S T : Finset (Lex (J ⊕ J))} (h : jw (toLex (.inl j)) S T ≠ 0) :
    (lf T).card = (lf S).card + 1 ∧ (rt T).card = (rt S).card := by
  rw [jw] at h
  split_ifs at h with h1
  · obtain ⟨h1, h2⟩ := h1
    have e1 : lf T = insert j (lf S) := by ext x; simp [lf, h2]
    have e2 : rt T = rt S := by ext x; simp [rt, h2]
    rw [e1, e2, Finset.card_insert_of_notMem (by simpa [lf] using h1)]
    exact ⟨rfl, rfl⟩
  · exact absurd rfl h

lemma jw_inr {j : J} {S T : Finset (Lex (J ⊕ J))} (h : jw (toLex (.inr j)) S T ≠ 0) :
    (lf T).card = (lf S).card ∧ (rt T).card = (rt S).card + 1 := by
  rw [jw] at h
  split_ifs at h with h1
  · obtain ⟨h1, h2⟩ := h1
    have e1 : lf T = lf S := by ext x; simp [lf, h2]
    have e2 : rt T = insert j (rt S) := by ext x; simp [rt, h2]
    rw [e1, e2, Finset.card_insert_of_notMem (by simpa [rt] using h1)]
    exact ⟨rfl, rfl⟩
  · exact absurd rfl h

/-! ## The sector -/

/-- At most `k` modes of the first and `k'` of the second type are occupied, and the difference of
    the numbers of quanta that are not in modes satisfies `R`. -/
def Inv (R : ℤ → Prop) (a : QIx (i × Fin K) J) : Prop :=
  (lf a.2).card ≤ a.1.1.2.val ∧ (rt a.2).card ≤ a.1.2.2.val ∧
    R ((a.1.1.2.val - (lf a.2).card : ℤ) - (a.1.2.2.val - (rt a.2).card))

instance (R : ℤ → Prop) [DecidablePred R] : DecidablePred (Inv (i := i) (J := J) (K := K) R) :=
  fun a => by unfold Inv; infer_instance

/-- The configurations of the sector. With `R = (· = 0)` these are the ones reached from counter
    zero, with `R = (· = s)` the ones reached from counters that differ by `s`. -/
abbrev Sec (R : ℤ → Prop) (i J : Type*) [Fintype J] [LinearOrder J] (K : ℕ) :=
  {a : QIx (i × Fin K) J // Inv R a}

variable (R : ℤ → Prop) [DecidablePred R]

/-- Restriction to the sector. -/
def sec (M : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ) :
    Matrix (Sec R i J K) (Sec R i J K) ℂ := M.submatrix Subtype.val Subtype.val

/-- The inclusion of the sector. -/
def inc (i J : Type*) [Fintype i] [DecidableEq i] [Fintype J] [LinearOrder J] (K : ℕ) :
    Matrix (QIx (i × Fin K) J) (Sec R i J K) ℂ := fun a b => if a = b.1 then 1 else 0

variable {R}

lemma mul_inc {c : Type*} (M : Matrix c (QIx (i × Fin K) J) ℂ) (r : c) (b : Sec R i J K) :
    (M * inc R i J K) r b = M r b.1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b.1 (fun a _ h => by simp [inc, h]) (by simp)]
  simp [inc]

lemma inc_mul {c : Type*} (M : Matrix (Sec R i J K) c ℂ) (a : QIx (i × Fin K) J) (r : c) :
    (inc R i J K * M) a r = if h : Inv R a then M ⟨a, h⟩ r else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a, h⟩ : Sec R i J K)]
    · simp [inc]
    · rintro b _ hb
      have : ¬ a = b.1 := fun h' => hb (Subtype.ext h'.symm)
      simp [inc, this]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    have : ¬ a = b.1 := fun h' => h (h' ▸ b.2)
    simp [inc, this]

lemma inc_iso : (inc R i J K)ᴴ * inc R i J K = 1 := by
  ext a b
  rw [mul_inc, conjTranspose_apply, inc, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · have : ¬ b.1 = a.1 := fun h' => h (Subtype.ext h'.symm)
    simp [h, this]

/-- `M` maps the sector into itself. -/
def Keeps (R : ℤ → Prop) (M : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ) : Prop :=
  ∀ a b, M a b ≠ 0 → Inv R b → Inv R a

lemma Keeps.inc {M : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ} (h : Keeps R M) :
    M * inc R i J K = inc R i J K * sec R M := by
  ext a b
  rw [mul_inc, inc_mul]
  split_ifs with ha
  · rfl
  · by_contra hne; exact ha (h a b.1 hne b.2)

/-! ## Nonzero matrix elements -/

section entries
variable {a b c : Type*} [Fintype b]

lemma mul_ne {M : Matrix a b ℂ} {N : Matrix b c ℂ} {x : a} {z : c} (h : (M * N) x z ≠ 0) :
    ∃ y, M x y ≠ 0 ∧ N y z ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, left_ne_zero_of_mul hy, right_ne_zero_of_mul hy⟩

lemma add_ne {M N : Matrix a c ℂ} {x : a} {z : c} (h : (M + N) x z ≠ 0) : M x z ≠ 0 ∨ N x z ≠ 0 := by
  by_contra h'
  rw [not_or, not_not, not_not] at h'
  exact h (by rw [Matrix.add_apply, h'.1, h'.2, add_zero])

lemma sum_ne {ι : Type*} {s : Finset ι} {M : ι → Matrix a c ℂ} {x : a} {z : c}
    (h : (∑ k ∈ s, M k) x z ≠ 0) : ∃ k, M k x z ≠ 0 := by
  rw [Matrix.sum_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, hk⟩

lemma smul_ne {M : Matrix a c ℂ} {t : ℂ} {x : a} {z : c} (h : (t • M) x z ≠ 0) :
    t ≠ 0 ∧ M x z ≠ 0 := by
  rw [Matrix.smul_apply, smul_eq_mul] at h
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

lemma one_ne [DecidableEq a] {x y : a} (h : (1 : Matrix a a ℂ) x y ≠ 0) : x = y := by
  by_contra h'; exact h (one_apply_ne h')
end entries

/-- The counters of the two sides do not change. -/
def Same (p q : (i × Fin K) × (i × Fin K)) : Prop := p.1.2 = q.1.2 ∧ p.2.2 = q.2.2

lemma kron1_ne {X : Matrix i i ℂ} {x y : i × Fin K} (h : (X ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ)) x y ≠ 0) :
    x.2 = y.2 := one_ne (right_ne_zero_of_mul h)

lemma sl_ne {X : Matrix (i × Fin K) (i × Fin K) ℂ} {p q : (i × Fin K) × (i × Fin K)}
    (h : sl X p q ≠ 0) : X p.1 q.1 ≠ 0 ∧ p.2 = q.2 :=
  ⟨left_ne_zero_of_mul h, one_ne (right_ne_zero_of_mul h)⟩
lemma sr_ne {X : Matrix (i × Fin K) (i × Fin K) ℂ} {p q : (i × Fin K) × (i × Fin K)}
    (h : sr X p q ≠ 0) : p.1 = q.1 ∧ X q.2 p.2 ≠ 0 :=
  ⟨one_ne (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

lemma sp_ne {p q : (i × Fin K) × (i × Fin K)} (h : sp (cP P K) p q ≠ 0) : Same p q := by
  have h1 : cP P K p.1 q.1 ≠ 0 := left_ne_zero_of_mul h
  have h2 : cP P K q.2 p.2 ≠ 0 := right_ne_zero_of_mul h
  exact ⟨kron1_ne h1, (kron1_ne h2).symm⟩

lemma ao_ne {A : Matrix i i ℂ} {left o : Bool} {p q : (i × Fin K) × (i × Fin K)}
    (h : ao (cP P K) (A ⊗ₖ 1) left o p q ≠ 0) : Same p q := by
  unfold ao eop at h
  split_ifs at h
  · obtain ⟨h1, h2⟩ := sl_ne h
    exact ⟨kron1_ne h1, by rw [h2]⟩
  · obtain ⟨y, h1, h2⟩ := mul_ne h
    obtain ⟨h3, h4⟩ := sr_ne h2
    have h5 := sp_ne h1
    exact ⟨h5.1.trans (by rw [h3]), h5.2.trans (kron1_ne h4).symm⟩
  · obtain ⟨h1, h2⟩ := sr_ne h
    exact ⟨by rw [h1], (kron1_ne h2).symm⟩

/-- An odd operator from the left acts on the first index, from the right on the second one. -/
lemma ao_odd_ne {X : Matrix (i × Fin K) (i × Fin K) ℂ} {left : Bool}
    {p q : (i × Fin K) × (i × Fin K)} (h : ao (cP P K) X left true p q ≠ 0) :
    if left then (∃ x y, X x y ≠ 0 ∧ x.2 = p.1.2 ∧ y.2 = q.1.2) ∧ p.2.2 = q.2.2
      else (∃ x y, X x y ≠ 0 ∧ x.2 = q.2.2 ∧ y.2 = p.2.2) ∧ p.1.2 = q.1.2 := by
  unfold ao eop at h
  cases left
  · obtain ⟨y, h1, h2⟩ := mul_ne h
    obtain ⟨h3, h4⟩ := sr_ne h2
    have h5 := sp_ne h1
    exact ⟨⟨_, _, h4, rfl, h5.2.symm⟩, h5.1.trans (by rw [h3])⟩
  · obtain ⟨h1, h2⟩ := sl_ne h
    exact ⟨⟨_, _, h1, rfl, rfl⟩, by rw [h2]⟩

lemma up_ne {O : Matrix i i ℂ} {x y : i × Fin K} (h : (O ⊗ₖ up K) x y ≠ 0) :
    x.2.val = y.2.val + 1 := by
  have h1 : up K x.2 y.2 ≠ 0 := right_ne_zero_of_mul h
  by_contra h2; exact h1 (by rw [up, ite_eq_right h2])

lemma opk_ne {O : Fin n → Matrix i i ℂ} {q : Fin 4 × Fin n} {x y : i × Fin K}
    (h : opk (fun c => O c ⊗ₖ up K) q x y ≠ 0) :
    if dag q.1 then y.2.val = x.2.val + 1 else x.2.val = y.2.val + 1 := by
  unfold opk at h
  cases hd : dag q.1
  · rw [hd] at h; exact up_ne h
  · rw [hd] at h
    refine up_ne (O := O q.2) fun h0 => h ?_
    show star ((O q.2 ⊗ₖ up K) y x) = 0
    rw [h0, star_zero]

section modes
variable {a b : QIx (i × Fin K) J}

lemma ext_ne {X : Matrix ((i × Fin K) × (i × Fin K)) ((i × Fin K) × (i × Fin K)) ℂ}
    (h : ext (Lex (J ⊕ J)) X a b ≠ 0) : X a.1 b.1 ≠ 0 ∧ a.2 = b.2 :=
  ⟨left_ne_zero_of_mul h, one_ne (right_ne_zero_of_mul h)⟩

lemma ef_ne {m : Lex (J ⊕ J)} (h : ef (sp (cP P K)) m a b ≠ 0) : Same a.1 b.1 ∧ jw m a.2 b.2 ≠ 0 :=
  ⟨sp_ne (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

lemma efd_ne {m : Lex (J ⊕ J)} (h : efd (sp (cP P K)) m a b ≠ 0) :
    Same a.1 b.1 ∧ jw m b.2 a.2 ≠ 0 := by
  refine ⟨sp_ne (left_ne_zero_of_mul h), fun h0 => right_ne_zero_of_mul h ?_⟩
  rw [conjTranspose_apply, h0, star_zero]
end modes

/-! ## The generator keeps the sector -/

variable (G' : Fam J n)

/-- The modes that a coupling empties. -/
lemma fv_ne {t : Bool} {c : Fin n} {m : Lex (J ⊕ J)} (h : G'.fv t c 1 0 0 m ≠ 0) :
    ∃ j, m = toLex (if t then .inl j else .inr j) := by
  rcases hm : ofLex m with j | j
  · cases t
    · exact absurd (by unfold Fam.fv; rw [hm]; rfl) h
    · exact ⟨j, by rw [ite_eq_left rfl, ← hm]; rfl⟩
  · cases t
    · exact ⟨j, by rw [ite_eq_right (by simp), ← hm]; rfl⟩
    · exact absurd (by unfold Fam.fv; rw [hm]; rfl) h

/-- The modes that a coupling fills: only the raising ones do. -/
lemma y0_ne {k : Fin 4} {c : Fin n} {m : Lex (J ⊕ J)} (h : y0 G' k c m ≠ 0) :
    (k = 1 ∧ ∃ j, m = toLex (.inl j)) ∨ (k = 2 ∧ ∃ j, m = toLex (.inr j)) := by
  rcases hm : ofLex m with j | j
  · refine .inl ⟨?_, j, by rw [← hm]; rfl⟩
    unfold y0 at h; rw [hm] at h
    fin_cases k <;> simp_all
  · refine .inr ⟨?_, j, by rw [← hm]; rfl⟩
    unfold y0 at h; rw [hm] at h
    fin_cases k <;> simp_all

lemma keeps_same {M : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ}
    (h : ∀ a b, M a b ≠ 0 → Same a.1 b.1 ∧ a.2 = b.2) : Keeps R M := by
  intro a b hab hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := h a b hab
  unfold Inv; rw [h1, h2, h3]; exact hb

lemma keeps_ao (A : Matrix i i ℂ) (left o : Bool) :
    Keeps (J := J) R (ext _ (ao (cP P K) (A ⊗ₖ 1) left o)) :=
  keeps_same fun _ _ h => ⟨ao_ne (ext_ne h).1, (ext_ne h).2⟩

lemma keeps_coupling (O : Fin n → Matrix i i ℂ) (q : Fin 4 × Fin n) :
    Keeps R (ext _ (co true q.1 • ao (cP P K) (opk (fun c => O c ⊗ₖ up K) q) (lft q.1) true) *
      (∑ k, G'.fv (Fam.ty q.1) q.2 1 0 0 k • ef (sp (cP P K)) k +
        ∑ k, y0 G' q.1 q.2 k • efd (sp (cP P K)) k)) := by
  intro a b hab hb
  obtain ⟨d, h1, h2⟩ := mul_ne hab
  obtain ⟨h1, h3⟩ := ext_ne h1
  have h4 := ao_odd_ne (smul_ne h1).2
  obtain ⟨g1, g2, g3⟩ := hb
  unfold Inv
  rw [h3]
  -- the change of the modes
  have hm : Same d.1 b.1 ∧
      (((∃ j, jw (toLex (if Fam.ty q.1 then .inl j else .inr j)) d.2 b.2 ≠ 0)) ∨
        (q.1 = 1 ∧ ∃ j, jw (toLex (.inl j)) b.2 d.2 ≠ 0) ∨
        (q.1 = 2 ∧ ∃ j, jw (toLex (.inr j)) b.2 d.2 ≠ 0)) := by
    rcases add_ne h2 with h | h
    · obtain ⟨m, h⟩ := sum_ne h
      obtain ⟨j, hj⟩ := fv_ne G' (smul_ne h).1
      obtain ⟨h5, h6⟩ := ef_ne (smul_ne h).2
      exact ⟨h5, .inl ⟨j, hj ▸ h6⟩⟩
    · obtain ⟨m, h⟩ := sum_ne h
      obtain ⟨h5, h6⟩ := efd_ne (smul_ne h).2
      rcases y0_ne G' (smul_ne h).1 with ⟨h7, j, hj⟩ | ⟨h7, j, hj⟩
      · exact ⟨h5, .inr (.inl ⟨h7, j, hj ▸ h6⟩)⟩
      · exact ⟨h5, .inr (.inr ⟨h7, j, hj ▸ h6⟩)⟩
  obtain ⟨⟨s1, s2⟩, hm⟩ := hm
  replace s1 := congrArg Fin.val s1
  replace s2 := congrArg Fin.val s2
  -- the change of the counters
  obtain ⟨k, c⟩ := q
  fin_cases k
  all_goals
    obtain ⟨⟨x, y, h5, h6, h7⟩, h8⟩ := h4
    have h9 := opk_ne h5
    rw [h6, h7] at h9
    replace h8 := congrArg Fin.val h8
    simp only [dag, Fam.ty, ite_true, ite_false, Bool.false_eq_true] at h9 hm
  · rcases hm with ⟨j, hj⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨e1, e2⟩ := jw_inl hj
      refine ⟨by omega, by omega, ?_⟩
      convert g3 using 1; omega
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rcases hm with ⟨j, hj⟩ | ⟨-, j, hj⟩ | ⟨h, -⟩
    · obtain ⟨e1, e2⟩ := jw_inr hj
      refine ⟨by omega, by omega, ?_⟩
      convert g3 using 1; omega
    · obtain ⟨e1, e2⟩ := jw_inl hj
      refine ⟨by omega, by omega, ?_⟩
      convert g3 using 1; omega
    · exact absurd h (by decide)
  · rcases hm with ⟨j, hj⟩ | ⟨h, -⟩ | ⟨-, j, hj⟩
    · obtain ⟨e1, e2⟩ := jw_inl hj
      refine ⟨by omega, by omega, ?_⟩
      convert g3 using 1; omega
    · exact absurd h (by decide)
    · obtain ⟨e1, e2⟩ := jw_inr hj
      refine ⟨by omega, by omega, ?_⟩
      convert g3 using 1; omega
  · rcases hm with ⟨j, hj⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨e1, e2⟩ := jw_inr hj
      refine ⟨by omega, by omega, ?_⟩
      convert g3 using 1; omega
    · exact absurd h (by decide)
    · exact absurd h (by decide)

lemma keeps_gen (h : Matrix i i ℂ) (O : Fin n → Matrix i i ℂ) (on : Bool) :
    Keeps R (qauxGen G' (cP P K) (h ⊗ₖ 1) (fun c => O c ⊗ₖ up K) on) := by
  intro a b hab hb
  rcases add_ne hab with hab | hab
  · rcases add_ne hab with hab | hab
    · rw [lgen_ao (P := cP P K), ext_add, ext_smul, ext_smul] at hab
      rcases add_ne hab with hab | hab
      · exact keeps_ao h _ _ a b (smul_ne hab).2 hb
      · exact keeps_ao h _ _ a b (smul_ne hab).2 hb
    · refine keeps_same (R := R) (M := ∑ k, z0 G' on k • (efd (sp (cP P K)) k * ef (sp (cP P K)) k))
        (fun a b h => ?_) a b hab hb
      obtain ⟨m, h⟩ := sum_ne h
      obtain ⟨d, h1, h2⟩ := mul_ne (smul_ne h).2
      obtain ⟨h3, h4⟩ := efd_ne h1
      obtain ⟨h5, h6⟩ := ef_ne h2
      refine ⟨⟨h3.1.trans h5.1, h3.2.trans h5.2⟩, ?_⟩
      have e : ∀ {S T : Finset (Lex (J ⊕ J))}, jw m S T ≠ 0 → T = insert m S := by
        intro S T h
        by_contra h'; exact h (by rw [jw, ite_eq_right fun h => h' h.2])
      rw [e h4, e h6]
  · obtain ⟨c, hab⟩ := sum_ne hab
    exact keeps_coupling G' O (dec c) a b hab hb

/-! ## The correlator on the sector -/

variable (R)

/-- The generator on the sector. -/
noncomputable def secGen (P : Matrix i i ℂ) (K : ℕ) (h : Matrix i i ℂ) (O : Fin n → Matrix i i ℂ)
    (on : Bool) : Matrix (Sec R i J K) (Sec R i J K) ℂ :=
  sec R (qauxGen G' (cP P K) (h ⊗ₖ 1) (fun c => O c ⊗ₖ up K) on)

/-- An external operator on the sector. -/
def secAct (J : Type*) [Fintype J] [LinearOrder J] (P : Matrix i i ℂ) (K : ℕ) (A : Matrix i i ℂ)
    (left o : Bool) : Matrix (Sec R i J K) (Sec R i J K) ℂ :=
  sec R (ext _ (ao (cP P K) (A ⊗ₖ 1) left o))

/-- Evolution along the contour on the sector. -/
noncomputable def secProd (K : ℕ) (l : List (QStep P n)) : Matrix (Sec R i J K) (Sec R i J K) ℂ :=
  l.foldr (fun s Y => secAct R J P K s.A s.left s.o *
    exp ((s.t : ℂ) • secGen R G' P K s.h s.O s.on) * Y) 1

/-- A density matrix of impurity and counter with empty modes, on the sector. -/
def secVac (J : Type*) [Fintype J] [LinearOrder J] (σ : Matrix (i × Fin K) (i × Fin K) ℂ) :
    Sec R i J K → ℂ := fun a => vac _ (vc σ) a.1

/-- **The auxiliary correlator on the sector.** -/
noncomputable def qsec (σ : Matrix (i × Fin K) (i × Fin K) ℂ) (l : List (QStep P n)) : ℂ :=
  fn (secVac R J 1) (secVac R J σ) (secProd R G' K l)

variable {R}

lemma secProd_inc (l : List (QStep P n)) :
    qauxProd G' (l.map (cstep K)) * inc R i J K = inc R i J K * secProd R G' K l := by
  induction l with
  | nil => exact (Matrix.one_mul _).trans (Matrix.mul_one _).symm
  | cons s l ih =>
    have h1 : exp ((s.t : ℂ) • qauxGen G' (cP P K) (cstep K s).h (cstep K s).O (cstep K s).on) *
        inc R i J K = inc R i J K * exp ((s.t : ℂ) • secGen R G' P K s.h s.O s.on) := by
      refine exp_intertwine ?_
      rw [Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg _ (keeps_gen G' s.h s.O s.on).inc
    have h2 : ext _ (ao (cP P K) (cstep K s).A (cstep K s).left (cstep K s).o) * inc R i J K =
        inc R i J K * secAct R J P K s.A s.left s.o := (keeps_ao s.A s.left s.o).inc
    show ext _ (ao (cP P K) (cstep K s).A (cstep K s).left (cstep K s).o) *
      exp ((s.t : ℂ) • qauxGen G' (cP P K) (cstep K s).h (cstep K s).O (cstep K s).on) *
        qauxProd G' (l.map (cstep K)) * _ = _ * (secAct R J P K s.A s.left s.o *
          exp ((s.t : ℂ) • secGen R G' P K s.h s.O s.on) * secProd R G' K l)
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, Matrix.mul_assoc _ (exp _), h1, ← Matrix.mul_assoc,
      h2]
    simp only [Matrix.mul_assoc]

lemma inc_secVac {σ : Matrix (i × Fin K) (i × Fin K) ℂ}
    (hσ : ∀ x y, σ x y ≠ 0 → R ((x.2.val : ℤ) - y.2.val)) :
    inc R i J K *ᵥ secVac R J σ = vac _ (vc σ) := by
  funext a
  have h := inc_mul (R := R) (Matrix.of fun b (_ : Unit) => secVac R J σ b) a ()
  refine h.trans ?_
  split_ifs with ha
  · rfl
  · by_contra hne
    refine ha ?_
    unfold vac at hne
    split_ifs at hne with h2
    · unfold Inv
      rw [h2, lf_empty, rt_empty]
      refine ⟨by simp, by simp, ?_⟩
      simpa using hσ a.1.1 a.1.2 (Ne.symm hne)
    · exact (hne rfl).elim

lemma secVac_inc (r : (i × Fin K) × (i × Fin K) → ℂ) :
    vac (Lex (J ⊕ J)) r ᵥ* inc R i J K = fun a => vac _ r a.1 := by
  funext b
  exact mul_inc (Matrix.of fun (_ : Unit) a => vac (Lex (J ⊕ J)) r a) () b

/-- **The auxiliary evolution stays in the sector.** The initial matrix may have any counters whose
    difference satisfies `R`. -/
theorem qaux_eq_qsec {σ : Matrix (i × Fin K) (i × Fin K) ℂ}
    (hσ : ∀ x y, σ x y ≠ 0 → R ((x.2.val : ℤ) - y.2.val)) (l : List (QStep P n)) :
    qaux G' σ (l.map (cstep K)) = qsec R G' σ l := by
  rw [qaux, qsec, fn_apply, fn_apply, ← inc_secVac (R := R) (J := J) hσ, mulVec_mulVec, secProd_inc,
    ← mulVec_mulVec, dotProduct_mulVec, secVac_inc]
  rfl

/-- Started from counter zero the two sides have the same number of quanta outside the modes. -/
theorem qaux_zero_eq_qsec (σ : Matrix i i ℂ) (l : List (QStep P n)) :
    qaux G' (σ ⊗ₖ zeroK K) (l.map (cstep K)) = qsec (· = 0) G' (σ ⊗ₖ zeroK K) l := by
  refine qaux_eq_qsec G' (fun x y h => ?_) l
  have h1 : zeroK K x.2 y.2 ≠ 0 := right_ne_zero_of_mul h
  unfold zeroK at h1
  split_ifs at h1 with h2
  · rw [h2.1, h2.2]; rfl
  · exact absurd rfl h1

end ImpurityComplexity.Quench
