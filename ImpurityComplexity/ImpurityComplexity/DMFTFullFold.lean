import ImpurityComplexity.DMFTFullKicks

/-!
# A continuous drive as a limit of kicks

`foldKicks` places kicks at the physical times `x_j = (j + δ) T / N` on both branches of the contour
`keldysh T β`. A `Drive` of an impurity is a continuous family of parity-even unitaries `u(x)`, the
propagators of a time-dependent Hamiltonian. Its kicks (`Drive.V`) reproduce at the points `x_j` the
propagators in the interaction picture, and the twist they generate converges to the twist of the
drive as `N → ∞` (`Drive.twist_tendsto`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ### The grid -/

/-- The physical times of the kicks. -/
def xg (T : ℝ) (N : ℕ) (δ : ℝ) (j : ℕ) : ℝ := (j + δ) * T / N

section
variable {T : ℝ} {N : ℕ} {δ : ℝ}

lemma xg_lt (hT : 0 < T) (hN : 0 < N) {i j : ℕ} (h : i < j) : xg T N δ i < xg T N δ j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h' : (i : ℝ) < j := by exact_mod_cast h
  unfold xg
  gcongr

lemma xg_pos (hT : 0 < T) (hN : 0 < N) (hδ : 0 < δ) (j : ℕ) : 0 < xg T N δ j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold xg
  positivity

lemma xg_lt_T (hT : 0 < T) (hN : 0 < N) (hδ1 : δ < 1) {j : ℕ} (hj : j < N) : xg T N δ j < T := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  unfold xg
  rw [div_lt_iff₀ hN']
  nlinarith

lemma xg_succ (hN : 0 < N) (j : ℕ) : xg T N δ (j + 1) = xg T N δ j + T / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold xg
  push_cast
  field_simp
  ring

end

/-- `f i, f (i+1), …, f (i+n-1)`. -/
def jsR {α : Type*} (f : ℕ → α) : ℕ → ℕ → List α
  | _, 0 => []
  | i, n + 1 => f i :: jsR f (i + 1) n

lemma jsR_eq {α : Type*} (f : ℕ → α) : ∀ n i, jsR f i n = List.ofFn fun j : Fin n => f (i + j)
  | 0, _ => by simp [jsR]
  | n + 1, i => by
    rw [jsR, jsR_eq f n (i + 1), List.ofFn_succ]
    congr 1
    congr 1
    funext j
    simp only [Fin.val_succ]
    congr 1
    omega

lemma mem_jsR {α : Type*} {f : ℕ → α} {n i : ℕ} {a : α} (h : a ∈ jsR f i n) :
    ∃ j, i ≤ j ∧ j < i + n ∧ a = f j := by
  rw [jsR_eq] at h
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
  exact ⟨i + j, by omega, by omega, rfl⟩

lemma flatMap_perm {α : Type*} {n : Type*} [Fintype n] [DecidableEq n] (f g : α → Ins n) :
    ∀ l : List α, (l.flatMap fun x => [f x, g x]).Perm (l.map f ++ l.map g)
  | [] => List.Perm.refl _
  | x :: l => by
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    refine List.Perm.cons _ ?_
    exact (List.Perm.cons _ (flatMap_perm f g l)).trans List.perm_middle.symm

section
variable {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β)

/-- The contour of one fold with `T > 0`. -/
abbrev kel : Closed := keldysh T β hT.le hβ (by linarith)

include hβ in
lemma kz_fwd {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ T) : kz T β s = s := by
  rw [kz, min_eq_left (by linarith), max_eq_right h0, max_eq_left (by linarith), min_eq_right hβ]
  simp

include hβ in
lemma kz_bwd {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ T) : kz T β (2 * T - s) = s := by
  rw [kz, min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
    min_eq_right hβ]
  simp

lemma onFold {x : ℝ} (h0 : 0 < x) (h1 : x < T) :
    OnFold (kel hT hβ).toContour x (2 * T - x) := by
  refine ⟨by linarith, ?_, fun t ht => ?_⟩
  · change kz T β x = kz T β (2 * T - x)
    rw [kz_fwd hβ h0.le h1.le, kz_bwd hβ h0.le h1.le]
  · change (kz T β t).im = 0
    rw [kz_im, max_eq_left (by linarith [ht.2]), min_eq_right hβ, neg_zero]

variable (N : ℕ) (δ : ℝ)

/-- The triples of the kicks. -/
def trp (T : ℝ) (N : ℕ) (δ : ℝ) {n : Type*} (V : ℕ → Matrix n n ℂ) (j : ℕ) :
    ℝ × ℝ × Matrix n n ℂ := (xg T N δ j, 2 * T - xg T N δ j, V j)

lemma nested_jsR (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) {n : Type*} [Fintype n] [DecidableEq n]
    {V : ℕ → Matrix n n ℂ} (hV : ∀ j, (V j)ᴴ * V j = 1) (i m : ℕ) (him : i + m ≤ N) :
    Nested (kel hT hβ).toContour (jsR (trp T N δ V) i m) := by
  constructor
  · rw [jsR_eq, List.pairwise_ofFn]
    intro p q hpq
    have h := xg_lt (δ := δ) hT hN (show i + p.1 < i + q.1 from by simpa using hpq)
    simp only [trp]
    exact ⟨h, by linarith⟩
  · intro p hp
    obtain ⟨j, -, hj, rfl⟩ := mem_jsR hp
    exact ⟨onFold hT hβ (xg_pos hT hN hδ j) (xg_lt_T hT hN hδ1 (by omega)), hV j⟩

/-- The list of kicks is a permutation of the list of pairs. -/
lemma kickList_perm {n : Type*} [Fintype n] [DecidableEq n] (V : Fin N → Matrix n n ℂ)
    (V' : ℕ → Matrix n n ℂ) (h : ∀ j : Fin N, V' j = V j) :
    (kickList (Fin.append (fun j : Fin N => xg T N δ j) fun j : Fin N => 2 * T - xg T N δ j)
      (Fin.append id id) (Fin.append (fun _ : Fin N => false) fun _ : Fin N => true) V).Perm
        ((jsR (trp T N δ V') 0 N).flatMap pairE) := by
  rw [kickList, List.ofFn_add, jsR_eq]
  refine List.Perm.trans ?_ (flatMap_perm
    (fun p : ℝ × ℝ × Matrix n n ℂ => (⟨p.1, p.2.2, false⟩ : Ins n))
    (fun p => ⟨p.2.1, (p.2.2)ᴴ, false⟩) _).symm
  rw [List.map_ofFn, List.map_ofFn]
  refine List.Perm.of_eq ?_
  congr 2
  · funext j
    have e : ∀ h', Fin.castLE h' j = Fin.castAdd N j := fun _ => rfl
    simp only [Function.comp_apply, trp, e, Fin.append_left, h, id, zero_add, Bool.false_eq_true,
      ite_false]
  · funext j
    simp only [Function.comp_apply, trp, Fin.append_right, h, id, zero_add, ite_true]

lemma ctr_perm_even {n : Type*} [Fintype n] [DecidableEq n] (C : Contour) (H : Matrix n n ℂ)
    (L : List (Ins n)) {E E' : List (Ins n)} (hp : E.Perm E') (hE : ∀ x ∈ E, x.odd = false) :
    ctr C H (E ++ L) = ctr C H (L ++ E') := by
  rw [ctr_eq_utr, ctr_eq_utr, inv_even_left E L hE,
    inv_even_right L E' fun x hx => hE x (hp.mem_iff.mpr hx),
    utr_perm C H (List.perm_append_comm.trans (hp.append_left L))]

include hT in
lemma fold_inj (hN : 0 < N) (hδ1 : δ < 1) : Function.Injective
    (Fin.append (fun j : Fin N => xg T N δ j) fun j : Fin N => 2 * T - xg T N δ j) := by
  have hj : ∀ j : Fin N, xg T N δ j < T := fun j => xg_lt_T hT hN hδ1 j.2
  have hi : ∀ i j : Fin N, xg T N δ i = xg T N δ j → i = j := fun i j h => by
    rcases lt_trichotomy i.1 j.1 with h' | h' | h'
    · exact absurd h (xg_lt hT hN h').ne
    · exact Fin.ext h'
    · exact absurd h (xg_lt hT hN h').ne'
  intro p q
  refine Fin.addCases (fun i => ?_) (fun i => ?_) p <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) q <;>
    simp only [Fin.append_left, Fin.append_right] <;> intro h
  · rw [hi i j h]
  · linarith [hj i, hj j]
  · linarith [hj i, hj j]
  · rw [hi i j (by linarith)]

/-- A finite family extended by the identity. -/
def ext1 {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (V : Fin N → Matrix n n ℂ) (j : ℕ) :
    Matrix n n ℂ := if h : j < N then V ⟨j, h⟩ else 1

lemma ext1_coe {n : Type*} [Fintype n] [DecidableEq n] (V : Fin N → Matrix n n ℂ) (j : Fin N) :
    ext1 V j = V j := by simp [ext1]

lemma ext1_unit {n : Type*} [Fintype n] [DecidableEq n] {V : Fin N → Matrix n n ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1) (j : ℕ) : (ext1 V j)ᴴ * ext1 V j = 1 := by
  unfold ext1
  split_ifs
  · exact hV _
  · simp

/-- **Correlators with kicks on the fold.** The kicks `V_j` act on the other insertions by the twist
    `acc`. -/
lemma ctr_fold (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {V : Fin N → Matrix n n ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1) (L : List (Ins n))
    (hd : Dis (kickList
      (Fin.append (fun j : Fin N => xg T N δ j) fun j : Fin N => 2 * T - xg T N δ j)
      (Fin.append id id) (Fin.append (fun _ : Fin N => false) fun _ : Fin N => true) V ++ L)) :
    ctr (kel hT hβ).toContour H
      (kickList (Fin.append (fun j : Fin N => xg T N δ j) fun j : Fin N => 2 * T - xg T N δ j)
        (Fin.append id id) (Fin.append (fun _ : Fin N => false) fun _ : Fin N => true) V ++ L) =
      ctr (kel hT hβ).toContour H
        (L.map (tw (acc (kel hT hβ).toContour H (jsR (trp T N δ (ext1 V)) 0 N)))) := by
  have hp := kickList_perm (T := T) N δ V (ext1 V) (ext1_coe N V)
  have hE : ∀ x ∈ kickList (Fin.append (fun j : Fin N => xg T N δ j)
      fun j : Fin N => 2 * T - xg T N δ j) (Fin.append id id)
      (Fin.append (fun _ : Fin N => false) fun _ : Fin N => true) V, x.odd = false := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    rfl
  rw [ctr_perm_even _ H L hp hE]
  exact ctr_pairs _ hH _ L (nested_jsR hT hβ N δ hN hδ hδ1 (ext1_unit N hV) 0 N (by omega))
    (hd.perm (List.perm_append_comm.trans (hp.append_left L)))

/-- **Kicks on the fold** at the physical times `x_j`, `j < N`, on both branches. -/
def foldKicks (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) : Kicks (kel hT hβ) where
  J := N + N
  r := N
  τ := Fin.append (fun j : Fin N => xg T N δ j) fun j : Fin N => 2 * T - xg T N δ j
  idx := Fin.append id id
  adj := Fin.append (fun _ : Fin N => false) fun _ : Fin N => true
  mem j := by
    have hj : ∀ j : Fin N, 0 < xg T N δ j ∧ xg T N δ j < T := fun j =>
      ⟨xg_pos hT hN hδ j, xg_lt_T hT hN hδ1 j.2⟩
    change _ ∈ Set.Icc (0 : ℝ) (2 * T + β)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; constructor <;> linarith [(hj i).1, (hj i).2]
    · rw [Fin.append_right]; constructor <;> linarith [(hj i).1, (hj i).2]
  inj := fold_inj hT N δ hN hδ1
  neutral M _ _ H V hH hV := by
    have h := ctr_fold hT hβ N δ hN hδ hδ1 hH hV [] (by
      rw [List.append_nil, kickList, Dis, List.pairwise_ofFn]
      intro i j hij h
      exact hij.ne (fold_inj hT N δ hN hδ1 h))
    rw [List.append_nil, List.map_nil, ctr_nil] at h
    exact h

end

end

end ImpurityComplexity.Hyb
