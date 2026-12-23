import ImpurityComplexity.DMFTFullCopies

/-!
# The second order of the coupling to a copy

`ctr_cH_BB` evaluates two insertions of the coupling: the operators of the copy `A` contribute its
Green's function and those of `S` a pair `a†a`. `ddctr_eq` integrates this over the contour, and
`couple_step` is the resulting change of the correlators of `S` when it is coupled to `A`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Kronecker Matrix.Norms.L2Operator

namespace Sys

variable {Cl : Closed} {k : Kicks Cl} {m : ℕ} (S A : Sys k m)

/-- The points `τ`, `τ'` are new and distinct. -/
def New (X : List (Ins S.N)) (τ τ' : ℝ) : Prop :=
  (∀ x ∈ S.E ++ X, x.t ≠ τ) ∧ (∀ x ∈ S.E ++ X, x.t ≠ τ') ∧ τ ≠ τ'

/-- Two insertions `B ⊗ D`, `B' ⊗ D'`. -/
lemma ctr_cH_two (X : List (Ins S.N)) {τ τ' : ℝ} (hd : Dis (S.E ++ X)) (hn : New S X τ τ')
    (B B' : Matrix S.N S.N ℂ) (D D' : Matrix A.N A.N ℂ) :
    ctr Cl.toContour (cH S A) (cE S A ++ X.map (up S A) ++ [⟨τ, B ⊗ₖ D, false⟩] ++
        [⟨τ', B' ⊗ₖ D', false⟩]) =
      (-1) ^ inv X * (utr Cl.toContour S.H (S.E ++ X ++ [⟨τ, B, false⟩, ⟨τ', B', false⟩]) *
        utr Cl.toContour A.H (A.E ++ [⟨τ, D, false⟩, ⟨τ', D', false⟩])) := by
  have h := ctr_cH S A X [⟨τ, B, D, false⟩, ⟨τ', B', D', false⟩] (by simp) (by
    rw [Dis, List.pairwise_append]
    refine ⟨hd, by simpa [DI.fst] using hn.2.2, fun x hx y hy => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hn.1 x hx
    · exact hn.2.1 x hx)
  rw [List.append_assoc]
  exact h

/-- The product of the correlators of the two systems for a label. -/
def F2s (X : List (Ins S.N)) (y : Lab m) : ℂ :=
  S.cor (X ++ S.blk y) * A.cor (gblk A.a (fun α => (A.a α)ᴴ) y)

lemma A_new {X : List (Ins S.N)} {τ τ' : ℝ} (hn : New S X τ τ') :
    (∀ x ∈ A.E, x.t ≠ τ) ∧ ∀ x ∈ A.E, x.t ≠ τ' :=
  ⟨E_time S A fun x hx => hn.1 x (List.mem_append_left _ hx),
    E_time S A fun x hx => hn.2.1 x (List.mem_append_left _ hx)⟩

/-- The correlator of the copy, with its sign. -/
lemma cor_A {τ τ' : ℝ} (hne : τ ≠ τ') (h1 : ∀ x ∈ A.E, x.t ≠ τ) (h2 : ∀ x ∈ A.E, x.t ≠ τ')
    (D D' : Matrix A.N A.N ℂ) :
    A.cor [⟨τ, D, true⟩, ⟨τ', D', true⟩] = (if τ < τ' then -1 else 1) *
      utr Cl.toContour A.H (A.E ++ [⟨τ, D, false⟩, ⟨τ', D', false⟩]) := by
  have hf := utr_flag Cl.toContour A.H
    (A.E.map (fun x => (x.t, x.op, x.odd, x.odd)) ++ [(τ, D, true, false), (τ', D', true, false)])
    (by
      rw [List.pairwise_append]
      refine ⟨List.pairwise_map.mpr A.E_dis, by simpa using hne, fun x hx y hy => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact h1 w hw
      · exact h2 w hw)
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil] at hf
  have e : ∀ l : List (Ins A.N), l.map ((fun x : ℝ × Matrix A.N A.N ℂ × Bool × Bool =>
      (⟨x.1, x.2.1, x.2.2.1⟩ : Ins A.N)) ∘ fun x => (x.t, x.op, x.odd, x.odd)) = l :=
    fun l => List.map_id l
  have e' : ∀ l : List (Ins A.N), l.map ((fun x : ℝ × Matrix A.N A.N ℂ × Bool × Bool =>
      (⟨x.1, x.2.1, x.2.2.2⟩ : Ins A.N)) ∘ fun x => (x.t, x.op, x.odd, x.odd)) = l :=
    fun l => List.map_id l
  rw [e, e'] at hf
  rw [cor, ctr_eq_utr, inv_even_left A.E _ A.E_even, hf]
  congr 1
  have hle : (⟨τ, D, true⟩ : Ins A.N).le ⟨τ', D', true⟩ ↔ ¬ τ < τ' := by
    simp only [Ins.le, hne.symm, false_and, or_false, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h hne.symm⟩
  by_cases h : τ < τ' <;> simp [inv, hle, h]

/-- The insertion `a_α† b_α` before `b_α'† a_α'` in the list. -/
lemma ctr_B12 (X : List (Ins S.N)) (hX : ∀ x ∈ X, Graded S.P x) {τ τ' : ℝ} (hd : Dis (S.E ++ X))
    (hn : New S X τ τ') (α α' : Fin m) :
    ctr Cl.toContour (cH S A) (cE S A ++ X.map (up S A) ++ [⟨τ, cB1 S A α, false⟩] ++
        [⟨τ', cB2 S A α', false⟩]) = F2s S A X ((τ, α), (τ', α')) := by
  obtain ⟨a1, a2⟩ := A_new S A hn
  have hg : ∀ y ∈ S.E ++ X, Graded S.P y := fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact S.E_graded y hy
    · exact hX y hy
  have hs := string_pair Cl.toContour S.P_sq S.PH (S.PaH α) (S.Pa α') hg hd hn.1 hn.2.1 hn.2.2
  rw [inv_even_left S.E X S.E_even] at hs
  rw [cB1, cB2, ctr_cH_two S A X hd hn, ← mul_assoc, hs, F2s]
  have hA := cor_A A hn.2.2 a1 a2 (A.a α) (A.a α')ᴴ
  have hsq : (if τ < τ' then (-1 : ℂ) else 1) * (if τ < τ' then -1 else 1) = 1 := by
    split_ifs <;> norm_num
  have hB : utr Cl.toContour A.H (A.E ++ [⟨τ, A.a α, false⟩, ⟨τ', (A.a α')ᴴ, false⟩]) =
      (if τ < τ' then -1 else 1) * A.cor [⟨τ, A.a α, true⟩, ⟨τ', (A.a α')ᴴ, true⟩] := by
    rw [hA, ← mul_assoc, hsq, one_mul]
  have hC : S.cor (X ++ S.blk ((τ, α), (τ', α'))) = ctr Cl.toContour S.H
      (S.E ++ X ++ [⟨τ, (S.a α)ᴴ, true⟩, ⟨τ', S.a α', true⟩]) := by
    rw [cor, ← List.append_assoc]; rfl
  rw [hB, hC]
  change _ = _ * A.cor [⟨τ, A.a α, true⟩, ⟨τ', (A.a α')ᴴ, true⟩]
  linear_combination (ctr Cl.toContour S.H (S.E ++ X ++ [⟨τ, (S.a α)ᴴ, true⟩,
    ⟨τ', S.a α', true⟩]) * A.cor [⟨τ, A.a α, true⟩, ⟨τ', (A.a α')ᴴ, true⟩]) * hsq

lemma New.symm {X : List (Ins S.N)} {τ τ' : ℝ} (h : New S X τ τ') : New S X τ' τ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma ctr_even_swap {N : Type*} [Fintype N] [DecidableEq N] (H : Matrix N N ℂ) (L : List (Ins N))
    (t : ℝ) (B : Matrix N N ℂ) (t' : ℝ) (B' : Matrix N N ℂ) :
    ctr Cl.toContour H (L ++ [⟨t, B, false⟩] ++ [⟨t', B', false⟩]) =
      ctr Cl.toContour H (L ++ [⟨t', B', false⟩] ++ [⟨t, B, false⟩]) := by
  rw [ctr_eq_utr, ctr_eq_utr, inv_even_last _ ⟨t', B', false⟩ rfl,
    inv_even_last _ ⟨t, B, false⟩ rfl,
    inv_even_last _ ⟨t, B, false⟩ rfl, inv_even_last _ ⟨t', B', false⟩ rfl, utr_perm]
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.swap _ _ _)

/-- A bilinear function at a sum of two families whose diagonal values vanish. -/
lemma bilin_sum {V : Type*} (G : V → V → ℂ) (c : ℂ) (B : V) (b₁ b₂ : Fin m → V)
    (F : Fin m → Fin m → ℂ) (F' : Fin m → Fin m → ℂ)
    (l2 : ∀ X, G X B = c * ∑ α, (G X (b₁ α) + G X (b₂ α)))
    (l1 : ∀ X, G B X = c * ∑ α, (G (b₁ α) X + G (b₂ α) X))
    (h11 : ∀ α α', G (b₁ α) (b₁ α') = 0) (h22 : ∀ α α', G (b₂ α) (b₂ α') = 0)
    (h12 : ∀ α α', G (b₁ α) (b₂ α') = F α α') (h21 : ∀ α α', G (b₂ α) (b₁ α') = F' α α') :
    G B B = c ^ 2 * ∑ α, ∑ α', (F α α' + F' α α') := by
  rw [l2]
  simp only [l1, h11, h22, h12, h21, zero_add, add_zero]
  rw [Finset.sum_comm, sq, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α' _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun α _ => add_comm _ _

section
variable {N : Type*} [Fintype N] [DecidableEq N] (H : Matrix N N ℂ) (L : List (Ins N)) (τ τ' : ℝ)
  (c : ℂ) (b₁ b₂ : Fin m → Matrix N N ℂ)

/-- Linearity of the ordered trace in the last insertion. -/
lemma ctr_lin_last (hs : ∀ y ∈ L, y.t ≠ τ) :
    ctr Cl.toContour H (L ++ [⟨τ, c • ∑ α, (b₁ α + b₂ α), false⟩]) =
      c * ∑ α, (ctr Cl.toContour H (L ++ [⟨τ, b₁ α, false⟩]) +
        ctr Cl.toContour H (L ++ [⟨τ, b₂ α, false⟩])) := by
  rw [ctr_smul_last _ _ _ _ _ _ _ hs, ctr_sum_last _ _ _ _ _ _ _ hs]
  exact congrArg (c * ·) (Finset.sum_congr rfl fun α _ => ctr_add_last _ _ _ _ _ _ _ hs)

/-- Linearity in the insertion before the last, for even insertions. -/
lemma ctr_lin_before (B : Matrix N N ℂ) (hs : ∀ y ∈ L ++ [(⟨τ', B, false⟩ : Ins N)], y.t ≠ τ) :
    ctr Cl.toContour H (L ++ [⟨τ, c • ∑ α, (b₁ α + b₂ α), false⟩] ++ [⟨τ', B, false⟩]) =
      c * ∑ α, (ctr Cl.toContour H (L ++ [⟨τ, b₁ α, false⟩] ++ [⟨τ', B, false⟩]) +
        ctr Cl.toContour H (L ++ [⟨τ, b₂ α, false⟩] ++ [⟨τ', B, false⟩])) := by
  rw [ctr_even_swap H L τ _ τ' B, ctr_lin_last H _ τ c b₁ b₂ hs]
  refine congrArg (c * ·) (Finset.sum_congr rfl fun α _ => ?_)
  rw [ctr_even_swap H L τ' B τ (b₁ α), ctr_even_swap H L τ' B τ (b₂ α)]

lemma snoc_ne {B : Matrix N N ℂ} (h : ∀ y ∈ L, y.t ≠ τ) (hne : τ' ≠ τ) :
    ∀ y ∈ L ++ [(⟨τ', B, false⟩ : Ins N)], y.t ≠ τ := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · rw [List.mem_singleton] at hy; subst hy; exact hne

end

lemma up_ne (X : List (Ins S.N)) {σ : ℝ} (hσ : ∀ x ∈ S.E ++ X, x.t ≠ σ) :
    ∀ y ∈ cE S A ++ X.map (up S A), y.t ≠ σ := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact cE_time S A (fun x hx => hσ x (List.mem_append_left _ hx)) y hy
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hσ x (List.mem_append_right _ hx)

/-- The trace with two even insertions, as a function of the two operators. -/
def gBB (X : List (Ins S.N)) (τ τ' : ℝ) (B B' : Matrix (S.N × A.N) (S.N × A.N) ℂ) : ℂ :=
  ctr Cl.toContour (cH S A) (cE S A ++ X.map (up S A) ++ [⟨τ, B, false⟩] ++ [⟨τ', B', false⟩])

section
variable {X : List (Ins S.N)} {τ τ' : ℝ}

lemma gBB_right (hn : New S X τ τ') (B : Matrix (S.N × A.N) (S.N × A.N) ℂ) :
    gBB S A X τ τ' B (cB S A) = (((2 * m : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ α, (gBB S A X τ τ' B (cB1 S A α) + gBB S A X τ τ' B (cB2 S A α)) := by
  rw [cB]
  exact ctr_lin_last (cH S A) _ τ' _ (cB1 S A) (cB2 S A)
    (snoc_ne _ τ' τ (up_ne S A X hn.2.1) hn.2.2)

lemma gBB_left (hn : New S X τ τ') (B : Matrix (S.N × A.N) (S.N × A.N) ℂ) :
    gBB S A X τ τ' (cB S A) B = (((2 * m : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ α, (gBB S A X τ τ' (cB1 S A α) B + gBB S A X τ τ' (cB2 S A α) B) := by
  rw [cB]
  exact ctr_lin_before (cH S A) _ τ τ' _ (cB1 S A) (cB2 S A) B
    (snoc_ne _ τ τ' (up_ne S A X hn.1) hn.2.2.symm)

lemma gBB_11 (hA : NoAnom A) (hd : Dis (S.E ++ X)) (hn : New S X τ τ') (α α' : Fin m) :
    gBB S A X τ τ' (cB1 S A α) (cB1 S A α') = 0 := by
  obtain ⟨a1, a2⟩ := A_new S A hn
  have h := ctr_cH_two S A X hd hn ((S.a α)ᴴ * S.P) ((S.a α')ᴴ * S.P) (A.a α) (A.a α')
  rw [(hA α α' τ τ' hn.2.2 a1 a2).1, mul_zero, mul_zero] at h
  exact h

lemma gBB_22 (hA : NoAnom A) (hd : Dis (S.E ++ X)) (hn : New S X τ τ') (α α' : Fin m) :
    gBB S A X τ τ' (cB2 S A α) (cB2 S A α') = 0 := by
  obtain ⟨a1, a2⟩ := A_new S A hn
  have h := ctr_cH_two S A X hd hn (S.P * S.a α) (S.P * S.a α') (A.a α)ᴴ (A.a α')ᴴ
  rw [(hA α α' τ τ' hn.2.2 a1 a2).2, mul_zero, mul_zero] at h
  exact h

lemma gBB_21 (hX : ∀ x ∈ X, Graded S.P x) (hd : Dis (S.E ++ X)) (hn : New S X τ τ')
    (α α' : Fin m) :
    gBB S A X τ τ' (cB2 S A α) (cB1 S A α') = F2s S A X ((τ', α'), (τ, α)) :=
  (ctr_even_swap (cH S A) _ τ (cB2 S A α) τ' (cB1 S A α')).trans
    (ctr_B12 S A X hX hd (New.symm S hn) α' α)

/-- **Two insertions of the coupling.** -/
lemma ctr_cH_BB (hA : NoAnom A) (hX : ∀ x ∈ X, Graded S.P x) (hd : Dis (S.E ++ X))
    (hn : New S X τ τ') :
    gBB S A X τ τ' (cB S A) (cB S A) = (((2 * m : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 * ∑ α, ∑ α',
      (F2s S A X ((τ, α), (τ', α')) + F2s S A X ((τ', α'), (τ, α))) :=
  bilin_sum (gBB S A X τ τ') _ (cB S A) (cB1 S A) (cB2 S A) _ _ (gBB_right S A hn)
    (gBB_left S A hn) (gBB_11 S A hA hd hn) (gBB_22 S A hA hd hn) (ctr_B12 S A X hX hd hn)
    (gBB_21 S A hX hd hn)

end

end Sys

end

end ImpurityComplexity.Hyb
