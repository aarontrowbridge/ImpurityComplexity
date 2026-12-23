import ImpurityComplexity.ModesZeroBetaBounds

/-!
# Operators on the imaginary leg

Theorem 1 is about operators on the real-time folds. A DMFT iteration also needs the Green's
function at points of the imaginary leg. Here the preparation of the thermal state is a list `I` of
pieces of imaginary time, each followed by an impurity operator (`ILeg`); the pieces add up to `β`.
`auxValI` is the value of the auxiliary model with these operators, and `aux_near_leg` bounds its
distance from the trace `Tr (C(l) A_1 e^{-t_1 H} A_2 e^{-t_2 H} ⋯)` of a discrete bath, as
`folds_sharp` does without operators on the leg.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory Arith Set
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} {β : ℝ}

/-- A piece of imaginary time `t`, then an impurity operator `A` of parity `o`. -/
structure ILeg (m : ℕ) where
  t : ℝ
  A : IOp m
  o : Bool
  t_nonneg : 0 ≤ t
  A_par : pp m * A = sg o • (A * pp m)

/-- A piece of imaginary time as a segment of the contour. -/
def ILeg.step (P : ℕ) (h : IOp m) (H : pp m * h = h * pp m) (i : ILeg m) : FStep m P where
  h := h
  lam := fun _ => 1
  t := i.t
  A := i.A
  left := true
  o := i.o
  h_even := H
  lam_le := by simp
  t_nonneg := i.t_nonneg
  A_par := i.A_par
  fold := 0

/-- The imaginary leg without operators. -/
def ILeg.idle (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) : ILeg m := ⟨β, 1, false, hβ, by simp [sg]⟩

section aux
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- Evolution of the auxiliary model along the imaginary leg `I` and the steps `l`, both latest
    first. -/
noncomputable def auxProdI (β : ℝ) (h₀ : IOp m) (I : List (ILeg m)) (l : List (FStep m P)) :
    Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ :=
  l.foldr (fun s Y => ext _ (dr (sp (pp m)) s.o s.fold (eo s.A s.left s.o)) *
      exp ((s.t : ℂ) • auxGenF G' P β true s.h s.lam) * Y)
    (I.foldr (fun i Y => ext _ (dr (sp (pp m)) i.o (0 : Fin (P + 1)) (eo i.A true i.o)) *
      exp ((i.t : ℂ) • auxGenF G' P β false h₀ fun _ => 1) * Y) 1)

/-- **The unnormalized auxiliary value** with operators on the imaginary leg. -/
noncomputable def auxValI (β : ℝ) (h₀ : IOp m) (I : List (ILeg m)) (l : List (FStep m P)) : ℂ :=
  fn (vac _ (rr (Finset (Fin m)) (P + 1))) (vac _ (gg (1 : IOp m) fun _ => 1))
    (auxProdI G' β h₀ I l)

lemma auxValI_idle (h₀ : IOp m) (hβ : 0 ≤ β) (l : List (FStep m P)) :
    auxValI G' β h₀ [ILeg.idle m hβ] l = auxValF G' β h₀ l := rfl

end aux

/-! ## The exact value -/

section exact
variable (D : DiscreteModel m L)

/-- `A_1 e^{-t_1 H} A_2 e^{-t_2 H} ⋯` for impurity and bath. -/
noncomputable def Wleg (h₀ : IOp m) (I : List (ILeg m)) : Matrix (Occ m L) (Occ m L) ℂ :=
  I.foldr (fun i Y => imp i.A * (heat (HW D h₀ fun _ => 1) i.t * Y)) 1

lemma Wleg_idle (h₀ : IOp m) (hβ : 0 ≤ β) :
    Wleg D h₀ [ILeg.idle m hβ] = heat (HW D h₀ fun _ => 1) β := by
  have : (imp (1 : IOp m) : Matrix (Occ m L) (Occ m L) ℂ) = 1 := one_kronecker_one
  show imp 1 * (heat _ (β : ℂ) * 1) = _
  rw [this, Matrix.one_mul, Matrix.mul_one]

variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- The contour with operators on the imaginary leg. -/
noncomputable def contourI (I : List (ILeg m)) (l : List (FStep m P)) (h : IOp m)
    (H : pp m * h = h * pp m) : List (Piece' (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))) :=
  l.map (pieceF D β G' true) ++ I.map fun i => pieceF D β G' false (i.step P h H)

lemma slide_any {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℂ) (o : Bool)
    (X Z : Matrix n n ℂ) :
    dr (sp Q) o (0 : Fin (P + 1)) (sl X) *ᵥ gg Z (fun _ => 1) = gg (X * Z) fun _ => 1 := by
  have e2 : sl X = sl X * sr (1 : Matrix n n ℂ) := by rw [sr_one, mul_one]
  rw [e2, dr_gg]
  congr 1
  · by_cases h : Fin.last P = 0 <;> simp [lf, h]
  · funext i
    by_cases h : i.castSucc = 0 <;> simp [lf, h]

/-- The state after the imaginary leg. -/
lemma leg_state (h : IOp m) (H : pp m * h = h * pp m) (I : List (ILeg m)) :
    ∃ U, bareC ((contourI (P := P) (β := β) D G' I [] h H).map segA) = ext _ U ∧
      U *ᵥ (setupF D β P).c = gg (Wleg D h I * (((Zb D β : ℂ))⁻¹ •
        hb D (β - (I.map fun i => i.t).sum))) fun _ => 1 := by
  induction I with
  | nil =>
    refine ⟨1, ext_one.symm, ?_⟩
    rw [one_mulVec]
    refine (congrArg (fun Y => gg Y fun _ : Fin P => (1 : Matrix (Occ m L) (Occ m L) ℂ))
      (ρb_eq D β)).trans ?_
    simp [Wleg]
  | cons i I ih =>
    obtain ⟨U, h1, h2⟩ := ih
    refine ⟨dr (SQ m L) i.o (0 : Fin (P + 1)) (Eop L i.A true i.o) *
      exp ((i.t : ℂ) • pgen (pieceF D β G' false (i.step P h H))) * U, ?_, ?_⟩
    · show ext _ _ * exp ((i.t : ℂ) • ext _ _) *
        bareC ((contourI (P := P) (β := β) D G' I [] h H).map segA) = _
      rw [h1]; exact ext_e3 _ _ _ _
    · rw [← mulVec_mulVec, h2, ← mulVec_mulVec, exp_pieceF_imag]
      refine (slide_any (PP m L) i.o (imp i.A) _).trans ?_
      congr 1
      have e : ((β : ℂ) - (((i :: I).map fun i => i.t).sum : ℝ)) =
          ((β : ℂ) - ((I.map fun i => i.t).sum : ℝ)) + -(i.t : ℂ) := by
        rw [List.map_cons, List.sum_cons]; push_cast; ring
      have e2 : Wleg D h (i :: I) = imp i.A * (heat (HW D h fun _ => 1) i.t * Wleg D h I) := rfl
      rw [e, ← hb_add, e2]
      simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
      rfl

/-- The contour without added modes on the ring. -/
lemma bare_stateI (h : IOp m) (H : pp m * h = h * pp m) (I : List (ILeg m))
    (l : List (FStep m P)) :
    ∃ U, bareC ((contourI (P := P) (β := β) D G' I l h H).map segA) = ext _ U ∧
      U *ᵥ (setupF D β P).c = sgnF l • (Pr (Mk D l) *ᵥ gg (Wleg D h I * (((Zb D β : ℂ))⁻¹ •
        hb D (β - (I.map fun i => i.t).sum))) fun _ => 1) := by
  induction l with
  | nil =>
    obtain ⟨U, h1, h2⟩ := leg_state (P := P) (β := β) D G' h H I
    refine ⟨U, h1, ?_⟩
    have : Mk D ([] : List (FStep m P)) = fun _ => 1 := by
      funext k; simp [Mk, cov, fwd, bwd, Pe, sl_one, sr_one]
    rw [h2, this, Pr_one, one_mulVec, sgnF, one_smul]
  | cons s l ih =>
    obtain ⟨U, h1, h2⟩ := ih
    refine ⟨dr (SQ m L) s.o s.fold (Eop L s.A s.left s.o) *
      exp ((s.t : ℂ) • pgen (pieceF D β G' true s)) * U, ?_, ?_⟩
    · show ext _ _ * exp ((s.t : ℂ) • ext _ _) *
        bareC ((contourI (P := P) (β := β) D G' I l h H).map segA) = _
      rw [h1]; exact ext_e3 _ _ _ _
    · have e : dr (SQ m L) s.o s.fold (Eop L s.A s.left s.o) *
          (exp ((s.t : ℂ) • pgen (pieceF D β G' true s)) * Pr (Mk D l)) =
          (if s.o then sg (cov l s.fold) else 1) • Pr (Mk D (s :: l)) := by
        have e1 : (if s.o then sg (cov l s.fold) else 1) = ∏ k : Fin (P + 1),
            if k = s.fold then (if s.o then sg (cov l s.fold) else 1) else 1 := by simp
        rw [exp_pieceF_real, dr, Pr_mul, Pr_mul, e1, ← Pr_smul]
        congr 1; funext k
        exact Mk_cons D s l k
      rw [← Matrix.mul_assoc] at e
      rw [← mulVec_mulVec, h2, mulVec_smul, mulVec_mulVec, e,
        smul_mulVec, smul_smul, sgnF, mul_comm]

/-- **The contour without added modes is the contour-ordered trace**, with operators on the
    imaginary leg. -/
theorem contourI_value (h : IOp m) (H : pp m * h = h * pp m) (I : List (ILeg m))
    (hI : (I.map fun i => i.t).sum = β) (l : List (FStep m P)) :
    (MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ
      (bareC ((contourI (P := P) (β := β) D G' I l h H).map segA)) =
        sgnF l * (Cw D l * (((Zb D β : ℂ))⁻¹ • Wleg D h I)).trace := by
  obtain ⟨U, h1, h2⟩ := bare_stateI (P := P) (β := β) D G' h H I l
  rw [h1]
  refine (fn_vac_ext _ _ _).trans ?_
  rw [fn_apply, h2, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [hI, sub_self, hb_zero, Matrix.mul_smul, Matrix.mul_one]
  set Y := ((Zb D β : ℂ))⁻¹ • Wleg D h I
  have e : Pr (Mk D l) *ᵥ gg Y (fun _ => 1) = gg (Pe m L (cov l 0) * fwd D l 0 *
      Y * (bwd D l (Fin.last P) * Pe m L (cov l (Fin.last P))))
      fun k => Pe m L (cov l k.succ) * fwd D l k.succ * 1 *
        (bwd D l k.castSucc * Pe m L (cov l k.castSucc)) := Pr_gg _ _ _ _
  rw [e]
  refine (rr_gg _ _ _).trans ?_
  simp only [Matrix.mul_one]
  have r := oP_regroup P (fun k => Pe m L (cov l k) * fwd D l k)
    fun k => bwd D l k * Pe m L (cov l k)
  have r2 : (fun k => bwd D l k * Pe m L (cov l k) * (Pe m L (cov l k) * fwd D l k)) =
      fun k => bwd D l k * fwd D l k := by
    funext k
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Pe m L _), Pe_sq, Matrix.one_mul]
  rw [r2] at r
  rw [Cw, r]
  exact trace_cycle4 _ _ _ _

/-! ## The bound on the system -/

/-- Words of a piece of the imaginary leg. -/
lemma piece_leg (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) (i : ILeg m) {t τ : ℝ}
    {Y : Matrix (Occ m L) (Occ m L) ℂ} (hY : ImSt D (HW D h₀ fun _ => 1) β τ Y)
    {U : Big (Fin (P + 1) → Occ m L × Occ m L) (TwoF P L) (Lex (Fin (P + 1) × Lex (J ⊕ J)))}
    (h : Piece (segA (pieceF D β G' false (i.step P h₀ H))) t U) : ∃ V, U = ext _ V ∧
      ∃ Y', V *ᵥ gg Y (fun _ => 1) = gg Y' (fun _ => 1) ∧
        ImSt D (HW D h₀ fun _ => 1) β (τ + t) Y' := by
  induction h with
  | nil => exact ⟨1, ext_one.symm, Y, by rw [one_mulVec], by rwa [add_zero]⟩
  | @prop t u U hu _ ih =>
    obtain ⟨V, rfl, Y', h1, h2⟩ := ih
    refine ⟨exp ((u : ℂ) • pgen (pieceF D β G' false (i.step P h₀ H))) * V, ?_,
      heat (HW D h₀ fun _ => 1) u * Y' * hb D (-u), ?_, ?_⟩
    · show exp ((u : ℂ) • ext _ _) * _ = _
      exact ext_e2 _ _ _
    · rw [← mulVec_mulVec, h1, exp_pieceF_imag]; rfl
    · rw [← add_assoc]; exact h2.evolve hu
  | @ins t U c _ ih =>
    obtain ⟨V, rfl, Y', h1, h2⟩ := ih
    set q := dec (decF c).2 with hq
    set a : ℂ := clF (fun _ : Fin m => (1 : ℂ)) false (decF c).1 q with ha
    have hco : ‖a‖ ≤ 1 := norm_clF (by simp) false _ _
    have hd := norm_impdd (L := L) q.2 (dag q.1)
    refine ⟨(pieceF D β G' false (i.step P h₀ H)).D c * V, ?_, (a • imp (dd q.2 (dag q.1))) * Y',
      ?_, h2.left (norm_smul_contr hco hd)⟩
    · show ext _ _ * _ = _
      rw [← ext_mul]
    · rw [← mulVec_mulVec, h1]
      show (a • dr (SQ m L) true (decF c).1 (Eop L _ (lft q.1) true)) *ᵥ _ = _
      by_cases hl : (decF c).1 = 0 ∧ lft q.1 = true
      · rw [hl.1, hl.2, smul_mulVec, Matrix.smul_mul, gg_smul]
        congr 1
        exact slide_zero _ _
      · have h0 : a = 0 := by
          have h3 : act (P := P) (m := m) false c = false := by
            simp only [act, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            rcases not_and_or.mp hl with h | h
            · exact Or.inl h
            · exact Or.inr (by simpa using h)
          exact clF_off _ h3
        rw [h0, zero_smul, zero_smul, zero_mulVec, Matrix.zero_mul, gg_zero]

/-- States after the imaginary leg. -/
lemma leg_words {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (I : List (ILeg m))
    (hA : ∀ i ∈ I, ‖i.A‖ ≤ 1) :
    ∀ Y, SysWord ((contourI (P := P) (β := β) D G' I [] h₀ H).map segA) Y → ∃ V, Y = ext _ V ∧
      ∃ Z, V *ᵥ (setupF D β P).c = gg Z (fun _ => 1) ∧
        ImSt D (HW D h₀ fun _ => 1) β (I.map fun i => i.t).sum Z := by
  induction I with
  | nil =>
    intro Y hY
    cases hY
    refine ⟨1, ext_one.symm, _, ?_, 1, [], norm_one_matrix_le, by simp, by simp, rfl⟩
    rw [one_mulVec]
    refine (congrArg (fun Y => gg Y fun _ : Fin P => (1 : Matrix (Occ m L) (Occ m L) ℂ))
      (ρb_eq D β)).trans ?_
    simp [word]
  | cons i I ih =>
    intro Y hY
    cases hY with
    | @cons _ _ U Y' hU hY' =>
      obtain ⟨V', rfl, Z, h1, h2⟩ := ih (fun i hi => hA i (List.mem_cons_of_mem _ hi)) Y' hY'
      obtain ⟨V, rfl, Z', h3, h4⟩ := piece_leg D G' h₀ H i h2 hU
      refine ⟨dr (SQ m L) i.o (0 : Fin (P + 1)) (Eop L i.A true i.o) * V * V', ?_,
        imp i.A * Z', ?_, ?_⟩
      · show ext _ _ * _ * _ = _
        rw [← ext_mul, ← ext_mul]; rfl
      · rw [← mulVec_mulVec, h1, ← mulVec_mulVec, h3]
        exact slide_any (PP m L) i.o (imp i.A) _
      · rw [List.map_cons, List.sum_cons, add_comm]
        exact h4.left ((norm_imp_le _).trans (hA i List.mem_cons_self))

/-- **Every word of the system is bounded by the partition function**, with operators on the
    imaginary leg. -/
theorem sys_boundI {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    (I : List (ILeg m)) (hI : (I.map fun i => i.t).sum = β) (hA : ∀ i ∈ I, ‖i.A‖ ≤ 1)
    (l : List (FStep m P)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) :
    ∀ Y, SysWord ((contourI (P := P) (β := β) D G' I l h₀ H).map segA) Y →
      ‖(MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ Y‖ ≤
        (Zb D β)⁻¹ * (heat (HW D h₀ fun _ => 1) β).trace.re := by
  have key : ∀ Y, SysWord ((contourI (P := P) (β := β) D G' I l h₀ H).map segA) Y →
      ∃ V, Y = ext _ V ∧ RF D (HW D h₀ fun _ => 1) β (V *ᵥ (setupF D β P).c) := by
    induction l with
    | nil =>
      intro Y hY
      obtain ⟨V, rfl, Z, h1, h2⟩ := leg_words (P := P) D G' H I hA Y hY
      rw [hI] at h2
      exact ⟨V, rfl, 1, Z, fun _ => 1, by simp, h2.done, fun _ => norm_one_matrix_le,
        by rw [h1, one_smul]⟩
    | cons s l ih =>
      intro Y hY
      cases hY with
      | @cons _ _ U Y' hU hY' =>
        obtain ⟨V', rfl, h2⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) Y' hY'
        obtain ⟨V, rfl, h3⟩ := piece_realF D G' (H₀ := HW D h₀ fun _ => 1)
          (hl s List.mem_cons_self).1 hU
        refine ⟨dr (SQ m L) s.o s.fold (Eop L s.A s.left s.o) * V * V', ?_, ?_⟩
        · show ext _ _ * _ * _ = _
          rw [← ext_mul, ← ext_mul]; rfl
        · rw [← mulVec_mulVec, ← mulVec_mulVec]
          exact (h3 _ h2).op (hl s List.mem_cons_self).2 _ _ _ _
  intro Y hY
  obtain ⟨V, rfl, h1⟩ := key Y hY
  have e : (MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ (ext _ V) =
      rr (Occ m L) (P + 1) ⬝ᵥ (V *ᵥ (setupF D β P).c) := by
    refine (fn_vac_ext _ _ _).trans ?_
    rw [fn_apply]; rfl
  rw [e]
  exact h1.trace_le_of_nonneg (herm_HW D hh _)

end exact

end ImpurityComplexity.Folds
