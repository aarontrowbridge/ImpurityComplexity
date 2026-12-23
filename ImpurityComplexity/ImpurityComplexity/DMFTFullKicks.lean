import ImpurityComplexity.DMFTFullTwist
import ImpurityComplexity.DMFTFullKeldysh

/-!
# Kicks on the folded contour

A unitary `V` at `a` and its adjoint at `b` with `z(a) = z(b)` real act on the insertions between
`a` and `b` by conjugation (`ctr_pair`). Nested pairs compose (`ctr_pairs`); in particular they
cancel if nothing stands between them. `foldKicks` places `N` such pairs on the fold of the contour
`keldysh T β` at the physical times `x_j`, and `cor_fold` evaluates the correlators of a system with
these kicks as those of a driven system whose twist is piecewise constant in the interaction
picture.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Calculus of `heis` -/

lemma heis_heis (H : Matrix n n ℂ) (z z' : ℂ) (A : Matrix n n ℂ) :
    heis H z (heis H z' A) = heis H (z + z') A := by
  simp only [heis]
  have e1 : heat H (-(I * z)) * (heat H (-(I * z')) * A * heat H (I * z')) * heat H (I * z) =
      (heat H (-(I * z)) * heat H (-(I * z'))) * A * (heat H (I * z') * heat H (I * z)) := by
    simp only [Matrix.mul_assoc]
  rw [e1, ← heat_add, ← heat_add]
  congr 3 <;> ring

lemma heis_star {H : Matrix n n ℂ} (hH : H.IsHermitian) (x : ℝ) (A : Matrix n n ℂ) :
    (heis H x A)ᴴ = heis H x Aᴴ := by
  have e1 : star (I * (x : ℂ)) = -(I * x) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have e2 : star (-(I * (x : ℂ))) = I * x := by rw [star_neg, e1, neg_neg]
  rw [heis, heis, conjTranspose_mul, conjTranspose_mul, heat_conj hH, heat_conj hH, e1, e2,
    Matrix.mul_assoc]

lemma heis_zero (H : Matrix n n ℂ) (A : Matrix n n ℂ) : heis H 0 A = A := by
  simp [heis, heat_zero]

lemma heis_unit {H : Matrix n n ℂ} (hH : H.IsHermitian) (x : ℝ) {V : Matrix n n ℂ}
    (hV : Vᴴ * V = 1) : (heis H x V)ᴴ * heis H x V = 1 := by
  rw [heis_star hH, heis_mul_heis, hV, heis_one]

lemma unit_comm {V : Matrix n n ℂ} (hV : Vᴴ * V = 1) : V * Vᴴ = 1 := mul_eq_one_comm.mp hV

/-! ### One pair of kicks -/

lemma inv_even_right (l : List (Ins n)) : ∀ E : List (Ins n), (∀ x ∈ E, x.odd = false) →
    inv (l ++ E) = inv l := by
  intro E
  induction E using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton E x ih =>
    intro h
    rw [← List.append_assoc, inv_even_last _ _ (h x (by simp)), ih fun y hy => h y (by simp [hy])]

/-- The conjugation by a pair of kicks `V` at `a`, `V†` at `b`. -/
def cj (C : Contour) (H : Matrix n n ℂ) (a b : ℝ) (V : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  if a < t ∧ t < b then heis H (C.z a - C.z t) V else 1

/-- The kicks of a pair. -/
def pairE (p : ℝ × ℝ × Matrix n n ℂ) : List (Ins n) :=
  [⟨p.1, p.2.2, false⟩, ⟨p.2.1, (p.2.2)ᴴ, false⟩]

/-- On the fold: `a < b` have the same real time, and times in between are real. -/
def OnFold (C : Contour) (a b : ℝ) : Prop :=
  a < b ∧ C.z a = C.z b ∧ ∀ t ∈ Set.Icc a b, (C.z t).im = 0

/-- **A pair of kicks conjugates the insertions between them.** -/
lemma ctr_pair (C : Contour) {H : Matrix n n ℂ} (hH : H.IsHermitian) {a b : ℝ} (hab : OnFold C a b)
    {V : Matrix n n ℂ} (hV : Vᴴ * V = 1) {M : List (Ins n)} (hd : Dis (M ++ pairE (a, b, V))) :
    ctr C H (M ++ pairE (a, b, V)) = ctr C H (M.map (tw (cj C H a b V))) := by
  obtain ⟨hlt, hzz, him⟩ := hab
  have hd' := hd
  rw [Dis, List.pairwise_append] at hd'
  obtain ⟨hM, -, hx⟩ := hd'
  have ha : ∀ y ∈ M, y.t ≠ a := fun y hy => hx y hy ⟨a, V, false⟩ (by simp [pairE])
  have hb : ∀ y ∈ M, y.t ≠ b := fun y hy => hx y hy ⟨b, Vᴴ, false⟩ (by simp [pairE])
  have hp := tsort_perm' M
  have hs : SSorted (tsort M) := Dis.sorted hM
  set s := tsort M with hsd
  obtain ⟨s₁, r, e1, h1, h2⟩ := exists_split b hs fun y hy => hb y (hp.mem_iff.mpr hy)
  have hr : SSorted r := (List.pairwise_append.mp (e1 ▸ hs)).2.1
  obtain ⟨s₂, s₃, e2, h3, h4⟩ := exists_split a hr fun y hy =>
    ha y (hp.mem_iff.mpr (by rw [e1]; exact List.mem_append_right _ hy))
  subst e2
  have hs' := hs
  rw [e1, SSorted, List.pairwise_append, List.pairwise_append] at hs'
  obtain ⟨g1, ⟨g2, g3, g23⟩, g12⟩ := hs'
  have key : tsort (M ++ pairE (a, b, V)) =
      s₁ ++ (⟨b, Vᴴ, false⟩ :: s₂ ++ ⟨a, V, false⟩ :: s₃) := by
    have : DecidableEq (Ins n) := Classical.decEq _
    refine tsort_eq ?_ ?_
    · refine (hp.append_right _).trans ?_
      rw [e1, List.perm_iff_count, pairE]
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
  have key2 : tsort (M.map (tw (cj C H a b V))) = s.map (tw (cj C H a b V)) :=
    tsort_eq (hp.map _) (List.pairwise_map.mpr hs)
  -- outside `(a, b)` nothing changes
  have hout : ∀ y : Ins n, ¬ (a < y.t ∧ y.t < b) → tw (cj C H a b V) y = y := fun y hy => by
    simp [tw, cj, hy]
  have m1 : s₁.map (tw (cj C H a b V)) = s₁ := by
    conv_rhs => rw [← List.map_id s₁]
    exact List.map_congr_left fun y hy => hout y fun h => absurd h.2 (not_lt.mpr (h1 y hy).le)
  have m3 : s₃.map (tw (cj C H a b V)) = s₃ := by
    conv_rhs => rw [← List.map_id s₃]
    exact List.map_congr_left fun y hy => hout y fun h => absurd h.1 (not_lt.mpr (h4 y hy).le)
  have hVV := unit_comm hV
  have hreal : ∀ t ∈ Set.Icc a b, C.z t = ((C.z t).re : ℂ) := fun t ht =>
    Complex.ext rfl (by simp [him t ht])
  -- in between the operators are conjugated by `V` at `a`
  have hin : ∀ y : Ins n, a < y.t ∧ y.t < b → heis H (C.z y.t) (tw (cj C H a b V) y).op =
      heis H (C.z a) Vᴴ * heis H (C.z y.t) y.op * heis H (C.z a) V := by
    intro y hy
    have hw : cj C H a b V y.t = heis H (C.z a - C.z y.t) V := by simp [cj, hy]
    have hrd : C.z a - C.z y.t = (((C.z a).re - (C.z y.t).re : ℝ) : ℂ) := by
      rw [hreal a ⟨le_rfl, hlt.le⟩, hreal y.t ⟨hy.1.le, hy.2.le⟩]; push_cast; simp
    have hwH : (cj C H a b V y.t)ᴴ = heis H (C.z a - C.z y.t) Vᴴ := by
      rw [hw, hrd, heis_star hH]
    simp only [tw]
    rw [← heis_mul_heis, ← heis_mul_heis, hwH, hw, heis_heis, heis_heis, add_sub_cancel]
  have m2 : ∀ l : List (Ins n), (∀ y ∈ l, a < y.t ∧ y.t < b) →
      prodH C H (l.map (tw (cj C H a b V))) =
        heis H (C.z a) Vᴴ * prodH C H l * heis H (C.z a) V := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, prodH, List.prod_nil, Matrix.mul_one]
      rw [heis_mul_heis, hV, heis_one]
    | cons y l ih =>
      intro h
      rw [List.map_cons, prodH_cons, prodH_cons, ih fun w hw => h w (by simp [hw]),
        show (tw (cj C H a b V) y).t = y.t from rfl, hin y (h y (by simp))]
      calc _ = heis H (C.z a) Vᴴ * heis H (C.z y.t) y.op *
            (heis H (C.z a) V * heis H (C.z a) Vᴴ) * prodH C H l * heis H (C.z a) V := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [heis_mul_heis, hVV, heis_one]
            simp only [Matrix.mul_assoc, Matrix.mul_one]
  have hinv : inv (M.map (tw (cj C H a b V))) = inv M := by
    have h := inv_map_congr (tw (cj C H a b V)) (id : Ins n → Ins n) (fun _ => rfl) (fun _ => rfl) M
      (List.pairwise_map.mpr hM)
    rwa [List.map_id] at h
  rw [ctr_eq_utr, ctr_eq_utr, inv_even_right M _ (by simp [pairE]), hinv, utr, utr, key, key2, e1]
  simp only [List.map_append, m1, m3, prodH_append, List.cons_append, prodH_cons]
  rw [m2 s₂ fun y hy => ⟨h3 y hy, h2 y (List.mem_append_left _ hy)⟩, hzz]
  simp only [Matrix.mul_assoc]

/-! ### Nested pairs -/

/-- The twist of nested pairs of kicks, outermost first. -/
def acc (C : Contour) (H : Matrix n n ℂ) : List (ℝ × ℝ × Matrix n n ℂ) → ℝ → Matrix n n ℂ
  | [], _ => 1
  | p :: js, t => acc C H js t * cj C H p.1 p.2.1 p.2.2 t

/-- Pairs of kicks nested on the fold, with unitaries. -/
def Nested (C : Contour) (js : List (ℝ × ℝ × Matrix n n ℂ)) : Prop :=
  (js.Pairwise fun p q => p.1 < q.1 ∧ q.2.1 < p.2.1) ∧
    ∀ p ∈ js, OnFold C p.1 p.2.1 ∧ (p.2.2)ᴴ * p.2.2 = 1

lemma acc_out (C : Contour) (H : Matrix n n ℂ) {t : ℝ} : ∀ js : List (ℝ × ℝ × Matrix n n ℂ),
    (∀ p ∈ js, ¬ (p.1 < t ∧ t < p.2.1)) → acc C H js t = 1
  | [], _ => rfl
  | p :: js, h => by
    rw [acc, acc_out C H js fun q hq => h q (by simp [hq]), cj, ite_eq_right (h p (by simp)),
      Matrix.one_mul]

/-- **Nested pairs of kicks** act by the product of their conjugations. -/
theorem ctr_pairs (C : Contour) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∀ (js : List (ℝ × ℝ × Matrix n n ℂ)) (L : List (Ins n)), Nested C js →
      Dis (L ++ js.flatMap pairE) →
      ctr C H (L ++ js.flatMap pairE) = ctr C H (L.map (tw (acc C H js)))
  | [], L, _, _ => by
    have : L.map (tw (acc C H [])) = L := by
      conv_rhs => rw [← List.map_id L]
      exact List.map_congr_left fun y _ => by simp [tw, acc]
    rw [this]; simp
  | p :: js, L, hn, hd => by
    have hn1 := List.pairwise_cons.mp hn.1
    have hn' : Nested C js := ⟨hn1.2, fun q hq => hn.2 q (by simp [hq])⟩
    have e : L ++ (p :: js).flatMap pairE = (L ++ pairE p) ++ js.flatMap pairE := by
      rw [List.flatMap_cons, List.append_assoc]
    rw [e] at hd ⊢
    rw [ctr_pairs C hH js (L ++ pairE p) hn' hd, List.map_append]
    -- the pair stands outside the inner pairs
    have hpp : (pairE p).map (tw (acc C H js)) = pairE p := by
      have h1 : acc C H js p.1 = 1 := acc_out C H js fun q hq h =>
        absurd h.1 (not_lt.mpr (hn1.1 q hq).1.le)
      have h2 : acc C H js p.2.1 = 1 := acc_out C H js fun q hq h =>
        absurd h.2 (not_lt.mpr (hn1.1 q hq).2.le)
      simp [pairE, tw, h1, h2]
    rw [hpp]
    obtain ⟨a, b, V⟩ := p
    have hd2 : Dis (L.map (tw (acc C H js)) ++ pairE (a, b, V)) := by
      have h := (List.pairwise_append.mp hd).1
      rw [List.pairwise_append] at h
      rw [Dis, List.pairwise_append]
      refine ⟨List.pairwise_map.mpr h.1, h.2.1, fun x hx y hy => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact h.2.2 w hw y hy
    obtain ⟨h1, h2⟩ := hn.2 (a, b, V) (by simp)
    rw [ctr_pair C hH h1 h2 hd2, List.map_map]
    congr 1
    refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp_apply, tw, acc, conjTranspose_mul, Matrix.mul_assoc]

end

end ImpurityComplexity.Hyb
