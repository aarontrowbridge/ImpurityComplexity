import ImpurityComplexity.FoldsKernel

/-!
# The system contour with several folds is a contour-ordered trace

`Cw D l` is the contour word: fold by fold, the forward branch and then the backward branch, with
each external operator at its place. `contourF_value`: the contour without added modes is the trace
of this word in the thermal state, up to the sign `sgnF l` of the permutation that brings the odd
operators from physical-time order into contour order. `sys_boundF` bounds every word by the
partition function.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Thermofield Exchange
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} (D : DiscreteModel m L) {β : ℝ}
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-! ## The contour word -/

/-- Forward propagator of a step. -/
noncomputable def uf (s : Step m) : Matrix (Occ m L) (Occ m L) ℂ :=
  exp ((-(Complex.I * s.t)) • HW D s.h s.lam)
/-- Backward propagator of a step. -/
noncomputable def ub (s : Step m) : Matrix (Occ m L) (Occ m L) ℂ :=
  exp ((Complex.I * s.t) • HW D s.h s.lam)

/-- The forward branch of fold `k`, latest operators to the left. -/
noncomputable def fwd : List (FStep m P) → Fin (P + 1) → Matrix (Occ m L) (Occ m L) ℂ
  | [], _ => 1
  | s :: l, k => (if s.fold = k ∧ s.left = true then imp s.A else 1) * (uf D s.toStep * fwd l k)
/-- The backward branch of fold `k`, latest operators to the right. -/
noncomputable def bwd : List (FStep m P) → Fin (P + 1) → Matrix (Occ m L) (Occ m L) ℂ
  | [], _ => 1
  | s :: l, k => (bwd l k * ub D s.toStep) * (if s.fold = k ∧ s.left = false then imp s.A else 1)

/-- **The contour word** `B_P A_P ⋯ B_1 A_1 B_0 A_0`. -/
noncomputable def Cw (l : List (FStep m P)) : Matrix (Occ m L) (Occ m L) ℂ :=
  oP (P + 1) fun k => bwd D l k * fwd D l k

lemma oP_one {n : Type*} [Fintype n] [DecidableEq n] : ∀ k : ℕ,
    oP k (fun _ => (1 : Matrix n n ℂ)) = 1
  | 0 => rfl
  | k + 1 => by simp [oP, oP_one k]

lemma Cw_nil : Cw D ([] : List (FStep m P)) = 1 := by
  have : (fun k => bwd D ([] : List (FStep m P)) k * fwd D [] k) = fun _ => 1 := by
    funext k; simp [fwd, bwd]
  rw [Cw, this, oP_one]

/-- Parity of the odd operators of `l` that come later on the contour than the forward branch of
    fold `k` at a later time. -/
def cov : List (FStep m P) → Fin (P + 1) → Bool
  | [], _ => false
  | s :: l, k => xor (cov l k) (s.o && (decide (k < s.fold) || (decide (k = s.fold) && !s.left)))

/-- Sign of the permutation of the odd operators from physical-time order to contour order. -/
def sgnF : List (FStep m P) → ℂ
  | [] => 1
  | s :: l => (if s.o then sg (cov l s.fold) else 1) * sgnF l

lemma sgnF_sq (l : List (FStep m P)) : sgnF l * sgnF l = 1 := by
  induction l with
  | nil => simp [sgnF]
  | cons s l ih =>
    have h := sg_sq (cov l s.fold)
    rw [sgnF]
    split_ifs
    · linear_combination sgnF l * sgnF l * h + ih
    · linear_combination ih

lemma norm_sgnF (l : List (FStep m P)) : ‖sgnF l‖ = 1 := by
  have h := congrArg norm (sgnF_sq l)
  rw [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (sgnF l)]

/-! ## Parity -/

lemma PP_Hbath : PP m L * D.Hbath = D.Hbath * PP m L := by
  rw [Hbath_diag, PP, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [parity, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext S; ring

lemma PP_B (α : Fin m) : PP m L * D.B α = -(D.B α * PP m L) := by
  rw [B, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]
  congr 1
  exact (bathOf D).odd p

lemma PP_BH (α : Fin m) : PP m L * (D.B α)ᴴ = -((D.B α)ᴴ * PP m L) := by
  rw [BH_eq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]
  congr 1
  exact (bathOf D).oddH p

lemma odd_mul {n : Type*} [Fintype n] {Q X Y : Matrix n n ℂ} (hX : Q * X = -(X * Q))
    (hY : Q * Y = -(Y * Q)) : Q * (X * Y) = X * Y * Q := by
  rw [← Matrix.mul_assoc, hX, Matrix.neg_mul, Matrix.mul_assoc, hY, Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc]

lemma PP_HW {h : IOp m} (H : pp m * h = h * pp m) (lam : Fin m → ℂ) :
    PP m L * HW D h lam = HW D h lam * PP m L := by
  have h1 : PP m L * imp h = imp h * PP m L := of_sg (PP_imp (even_sg H))
  have h2 : PP m L * HD D lam = HD D lam * PP m L := by
    rw [HD, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    have e1 : PP m L * ((d α)ᴴ * D.B α) = (d α)ᴴ * D.B α * PP m L := by
      have h3 : PP m L * (d α)ᴴ = -((d α)ᴴ * PP m L) := by rw [dH_eq]; exact PP_dd α true
      exact odd_mul h3 (PP_B D α)
    have e2 : PP m L * ((D.B α)ᴴ * d α) = (D.B α)ᴴ * d α * PP m L :=
      odd_mul (PP_BH D α) (PP_dd α false)
    rw [e1, e2]
  rw [HW, mul_add, mul_add, add_mul, add_mul, h1, h2, PP_Hbath]

lemma PP_expH {h : IOp m} (H : pp m * h = h * pp m) (lam : Fin m → ℂ) (z : ℂ) :
    PP m L * exp (z • HW D h lam) = exp (z • HW D h lam) * PP m L := by
  have h1 : Commute (PP m L) (HW D h lam) := PP_HW D H lam
  exact (h1.smul_right z).exp_right

/-- `P` or `1`. -/
def Pe (m L : ℕ) (b : Bool) : Matrix (Occ m L) (Occ m L) ℂ := if b then PP m L else 1

lemma Pe_sq (b : Bool) : Pe m L b * Pe m L b = 1 := by cases b <;> simp [Pe, PP_sq]
lemma PP_Pe (b : Bool) : PP m L * Pe m L b = Pe m L (!b) := by cases b <;> simp [Pe, PP_sq]
lemma Pe_PP (b : Bool) : Pe m L b * PP m L = Pe m L (!b) := by cases b <;> simp [Pe, PP_sq]
lemma Pe_comm {X : Matrix (Occ m L) (Occ m L) ℂ} (h : PP m L * X = X * PP m L) (b : Bool) :
    Pe m L b * X = X * Pe m L b := by cases b <;> simp [Pe, h]
lemma Pe_imp {A : IOp m} {o : Bool} (hA : pp m * A = sg o • (A * pp m)) (b : Bool) :
    imp A * Pe m L b = (if o then sg b else 1) • (Pe m L b * imp A) := by
  have h := PP_imp (L := L) hA
  cases b
  · cases o <;> simp [Pe, sg]
  · cases o
    · have : PP m L * imp A = imp A * PP m L := of_sg h
      simp [Pe, this]
    · have : PP m L * imp A = -(imp A * PP m L) := by simpa [sg] using h
      simp [Pe, sg, this]

/-! ## External operators as two factors -/

/-- Left factor of an external operator. -/
def aE (s : Step m) : Matrix (Occ m L) (Occ m L) ℂ :=
  if s.left then imp s.A else if s.o then PP m L else 1
/-- Right factor of an external operator. -/
def bE (s : Step m) : Matrix (Occ m L) (Occ m L) ℂ :=
  if s.left then 1 else if s.o then imp s.A * PP m L else imp s.A

lemma Eop_two (s : Step m) : Eop L s.A s.left s.o = sl (aE s) * sr (bE s) := by
  unfold Eop eop aE bE
  split_ifs
  · rw [sr_one, mul_one]
  · rw [tw, sp_eq, mul_assoc, sr_mul]
  · rw [sl_one, one_mul]

lemma two_mul_two {n : Type*} [Fintype n] [DecidableEq n] (a b a' b' : Matrix n n ℂ) :
    (sl a * sr b) * (sl a' * sr b') = sl (a * a') * sr (b' * b) := by
  rw [mul_assoc, ← mul_assoc (sr b), sl_sr, mul_assoc, sr_mul, ← mul_assoc, sl_mul]

/-- The operator of the branches at fold `k`. -/
noncomputable def Mk (l : List (FStep m P)) (k : Fin (P + 1)) :
    Matrix (Occ m L × Occ m L) (Occ m L × Occ m L) ℂ :=
  sl (Pe m L (cov l k) * fwd D l k) * sr (bwd D l k * Pe m L (cov l k))

/-- One step extends the branches. -/
lemma Mk_cons (s : FStep m P) (l : List (FStep m P)) (k : Fin (P + 1)) :
    dc (SQ m L) s.o s.fold (Eop L s.A s.left s.o) k * (sl (uf D s.toStep) * sr (ub D s.toStep) *
      Mk D l k) = (if k = s.fold then (if s.o then sg (cov l s.fold) else 1) else 1) •
        Mk D (s :: l) k := by
  have h1 : ∀ b, uf D s.toStep * Pe m L b = Pe m L b * uf D s.toStep := fun b =>
    (Pe_comm (PP_expH D s.h_even _ _) b).symm
  have h2 : ∀ b, Pe m L b * ub D s.toStep = ub D s.toStep * Pe m L b := fun b =>
    Pe_comm (PP_expH D s.h_even _ _) b
  rw [Eop_two, dc_lf, Mk, two_mul_two, two_mul_two, Mk, fwd, bwd]
  set b := cov l k with hb
  set X := fwd D l k
  set Y := bwd D l k
  set u := uf D s.toStep
  set w := ub D s.toStep
  have e1 : u * (Pe m L b * X) = Pe m L b * (u * X) := by
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have e2 : Y * Pe m L b * w = Y * w * Pe m L b := by
    rw [Matrix.mul_assoc, h2, Matrix.mul_assoc]
  rw [e1, e2]
  by_cases hk : k = s.fold
  · subst hk
    have hc : cov (s :: l) s.fold = xor b (s.o && !s.left) := by simp [cov, hb]
    rw [hc]
    simp only [lf, ite_true, true_and]
    cases hl : s.left
    · cases ho : s.o
      · simp only [aE, bE, hl, ho, Bool.false_eq_true, ite_false, ite_true, Bool.false_and,
          Bool.xor_false, one_smul, Matrix.one_mul]
        have hA := s.A_par
        rw [ho] at hA
        have := Pe_imp (L := L) hA b
        simp only [Bool.false_eq_true, ite_false, one_smul] at this
        rw [Matrix.mul_assoc (Y * w), ← this, ← Matrix.mul_assoc (Y * w)]
      · simp only [aE, bE, hl, ho, Bool.false_eq_true, ite_false, ite_true, Bool.not_false,
          Bool.and_self, Bool.xor_true, Matrix.one_mul]
        have hA := s.A_par
        rw [ho] at hA
        have := Pe_imp (L := L) hA b
        simp only [ite_true] at this
        have hs := sg_sq b
        have h3 : Pe m L b * imp s.A = sg b • (imp s.A * Pe m L b) := by
          rw [this, smul_smul, hs, one_smul]
        have h4 : Y * w * Pe m L b * (imp s.A * PP m L) = sg b • (Y * w * imp s.A * Pe m L !b) := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc (Y * w), h3, Matrix.mul_smul, Matrix.smul_mul,
            ← Pe_PP]
          simp only [Matrix.mul_assoc]
        rw [h4, ← Matrix.mul_assoc, PP_Pe, sr_smul, mul_smul_comm]
    · simp only [aE, bE, hl, ite_true, Bool.not_true, Bool.and_false, Bool.xor_false,
        Bool.true_eq_false, ite_false, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Pe_imp s.A_par, Matrix.smul_mul, sl_smul, smul_mul_assoc,
        Matrix.mul_assoc]
  · have hk' : ¬ s.fold = k := fun h => hk h.symm
    have hc : cov (s :: l) k = xor b (s.o && decide (k < s.fold)) := by simp [cov, hb, hk]
    rw [hc]
    simp only [lf, hk, hk', ite_false, false_and, Matrix.one_mul, Matrix.mul_one, one_smul]
    by_cases h3 : k < s.fold
    · cases ho : s.o
      · simp
      · simp only [h3, and_self, ite_true, decide_true, Bool.and_self, Bool.xor_true]
        rw [← Matrix.mul_assoc, PP_Pe, Matrix.mul_assoc, Pe_PP]
    · cases ho : s.o <;> simp [h3]

/-! ## Evolution -/

lemma exp_piece_real (s : Step m) (t : ℝ) :
    exp ((t : ℂ) • pgen (piece D β G' true s)) = sl (exp ((-(Complex.I * t)) • HW D s.h s.lam)) *
      sr (exp ((Complex.I * t) • HW D s.h s.lam)) := by
  refine op_ext fun Y => ?_
  rw [evol_real, ← mulVec_mulVec, sr_vc, sl_vc, Matrix.mul_assoc]

lemma exp_pieceF_real (s : FStep m P) (t : ℝ) :
    exp ((t : ℂ) • pgen (pieceF D β G' true s)) =
      Pr fun _ => sl (exp ((-(Complex.I * t)) • HW D s.h s.lam)) *
        sr (exp ((Complex.I * t) • HW D s.h s.lam)) := by
  rw [pgenF_real, Finset.smul_sum]
  simp only [← dr_smul]
  rw [exp_sum_dr]
  simp only [exp_piece_real]

lemma exp_pieceF_imag (s : FStep m P) (t : ℝ) (Y : Matrix (Occ m L) (Occ m L) ℂ) :
    exp ((t : ℂ) • pgen (pieceF D β G' false s)) *ᵥ gg Y (fun _ => 1) =
      gg (heat (HW D s.h s.lam) t * Y * hb D (-t)) fun _ => 1 := by
  have h : exp ((t : ℂ) • pgen (pieceF D β G' false s)) * Gl P =
      Gl P * exp ((t : ℂ) • pgen (piece D β G' false s.toStep)) :=
    exp_intertwine (by rw [Matrix.smul_mul, pgenF_imag, Matrix.mul_smul])
  rw [← Gl_vc, mulVec_mulVec, h, ← mulVec_mulVec, evol_imag, Gl_vc]

lemma dr_one_imp (k : Fin (P + 1)) :
    dr (SQ m L) false k (Eop L (1 : IOp m) true false) = 1 := by
  have : Eop L (1 : IOp m) true false = (1 : Matrix (Occ m L × Occ m L) _ ℂ) := by
    show sl (imp 1) = 1
    rw [imp, one_kronecker_one, sl_one]
  rw [this, dr_one]

lemma prepF_value (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) :
    (dr (SQ m L) false (0 : Fin (P + 1)) (Eop L (1 : IOp m) true false) *
      exp ((β : ℂ) • pgen (pieceF D β G' false (prepF h H hβ)))) *ᵥ (setupF D β P).c =
        gg (thermal D β h) fun _ => 1 := by
  rw [dr_one_imp, Matrix.one_mul]
  refine (exp_pieceF_imag D G' _ _ _).trans ?_
  congr 1
  rw [ρb_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hb_add, add_neg_cancel, hb_zero,
    Matrix.mul_one]; rfl

/-- The contour without added modes on the ring. -/
lemma bare_stateF (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) (l : List (FStep m P)) :
    ∃ U, bareC ((contourF D G' l h H hβ).map segA) = ext _ U ∧
      U *ᵥ (setupF D β P).c = sgnF l • (Pr (Mk D l) *ᵥ gg (thermal D β h) fun _ => 1) := by
  induction l with
  | nil =>
    refine ⟨dr (SQ m L) false (0 : Fin (P + 1)) (Eop L (1 : IOp m) true false) *
      exp ((β : ℂ) • pgen (pieceF D β G' false (prepF h H hβ))), ext_e1 _ _ _, ?_⟩
    have : Mk D ([] : List (FStep m P)) = fun _ => 1 := by
      funext k; simp [Mk, cov, fwd, bwd, Pe, sl_one, sr_one]
    rw [prepF_value, this, Pr_one, one_mulVec, sgnF, one_smul]
  | cons s l ih =>
    obtain ⟨U, h1, h2⟩ := ih
    refine ⟨dr (SQ m L) s.o s.fold (Eop L s.A s.left s.o) *
      exp ((s.t : ℂ) • pgen (pieceF D β G' true s)) * U, ?_, ?_⟩
    · show ext _ _ * exp ((s.t : ℂ) • ext _ _) * bareC ((contourF D G' l h H hβ).map segA) = _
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

lemma trace_cycle4 {n : Type*} [Fintype n] (A O F ρ : Matrix n n ℂ) :
    (O * (F * ρ * A)).trace = (A * O * F * ρ).trace := by
  have h : A * O * F * ρ = A * (O * (F * ρ)) := by simp only [Matrix.mul_assoc]
  rw [h, trace_mul_comm A]; simp only [Matrix.mul_assoc]

/-- **The contour without added modes is a contour-ordered correlator of the thermal state.** -/
theorem contourF_value (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) (l : List (FStep m P)) :
    (MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ
      (bareC ((contourF D G' l h H hβ).map segA)) = sgnF l * (Cw D l * thermal D β h).trace := by
  obtain ⟨U, h1, h2⟩ := bare_stateF D G' h H hβ l
  rw [h1]
  refine (fn_vac_ext _ _ _).trans ?_
  rw [fn_apply, h2, dotProduct_smul, smul_eq_mul]
  congr 1
  have e : Pr (Mk D l) *ᵥ gg (thermal D β h) (fun _ => 1) = gg (Pe m L (cov l 0) * fwd D l 0 *
      thermal D β h * (bwd D l (Fin.last P) * Pe m L (cov l (Fin.last P))))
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

/-- States during the evolution. -/
def RF (H₀ : Matrix (Occ m L) (Occ m L) ℂ) (β : ℝ)
    (Ψ : (Fin (P + 1) → Occ m L × Occ m L) → ℂ) : Prop :=
  ∃ (z : ℂ) (Y : Matrix (Occ m L) (Occ m L) ℂ) (R : Fin P → Matrix (Occ m L) (Occ m L) ℂ),
    ‖z‖ ≤ 1 ∧ ReSt D H₀ β Y ∧ (∀ k, ‖R k‖ ≤ 1) ∧ Ψ = z • gg Y R

variable {D} {H₀ : Matrix (Occ m L) (Occ m L) ℂ}

lemma RF.trace_le (hH : H₀.IsHermitian) (hβ : 0 < β) {Ψ : (Fin (P + 1) → Occ m L × Occ m L) → ℂ}
    (h : RF D H₀ β Ψ) : ‖rr (Occ m L) (P + 1) ⬝ᵥ Ψ‖ ≤ (Zb D β)⁻¹ * (heat H₀ β).trace.re := by
  obtain ⟨z, Y, R, hz, hY, hR, rfl⟩ := h
  rw [dotProduct_smul, norm_smul, rr_gg]
  have h1 := (hY.sandwich (norm_oP R hR) norm_one_matrix_le).trace_le hH hβ
  rw [Matrix.mul_one] at h1
  exact (mul_le_mul hz h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le

lemma RF.pr {Ψ : (Fin (P + 1) → Occ m L × Occ m L) → ℂ} (h : RF D H₀ β Ψ)
    {A B : Fin (P + 1) → Matrix (Occ m L) (Occ m L) ℂ} (hA : ∀ k, ‖A k‖ ≤ 1) (hB : ∀ k, ‖B k‖ ≤ 1) :
    RF D H₀ β (Pr (fun k => sl (A k) * sr (B k)) *ᵥ Ψ) := by
  obtain ⟨z, Y, R, hz, hY, hR, rfl⟩ := h
  exact ⟨z, _, _, hz, hY.sandwich (hA 0) (hB _), fun k => mul_contr (mul_contr (hA _) (hR k)) (hB _),
    by rw [mulVec_smul, Pr_gg]⟩

lemma RF.smul {Ψ : (Fin (P + 1) → Occ m L × Occ m L) → ℂ} (h : RF D H₀ β Ψ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    RF D H₀ β (c • Ψ) := by
  obtain ⟨z, Y, R, hz, hY, hR, rfl⟩ := h
  refine ⟨c * z, Y, R, ?_, hY, hR, by rw [smul_smul]⟩
  rw [norm_mul]
  exact (mul_le_mul hc hz (norm_nonneg _) zero_le_one).trans (one_mul 1).le

lemma norm_lf {X : Matrix (Occ m L) (Occ m L) ℂ} (hX : ‖X‖ ≤ 1) (o : Bool) (k j : Fin (P + 1)) :
    ‖lf (PP m L) X o k j‖ ≤ 1 := by
  unfold lf; split_ifs
  · exact hX
  · exact norm_PP
  · exact norm_one_matrix_le

lemma RF.op {Ψ : (Fin (P + 1) → Occ m L × Occ m L) → ℂ} (h : RF D H₀ β Ψ) {A : IOp m}
    (hA : ‖A‖ ≤ 1) (left o o' : Bool) (k : Fin (P + 1)) :
    RF D H₀ β (dr (SQ m L) o' k (Eop L A left o) *ᵥ Ψ) := by
  have hA' : ‖(imp A : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := (norm_imp_le _).trans hA
  have key : ∀ a b : Matrix (Occ m L) (Occ m L) ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      RF D H₀ β (dr (SQ m L) o' k (sl a * sr b) *ᵥ Ψ) := by
    intro a b ha hb
    rw [dr, dc_lf]
    exact h.pr (norm_lf ha _ _) (norm_lf hb _ _)
  unfold Eop eop
  split_ifs
  · have := key (imp A) 1 hA' norm_one_matrix_le
    rwa [sr_one, mul_one] at this
  · have := key (PP m L) (imp A * PP m L) norm_PP (mul_contr hA' norm_PP)
    rwa [← sr_mul, ← mul_assoc, ← sp_eq] at this
  · have := key 1 (imp A) norm_one_matrix_le hA'
    rwa [sl_one, one_mul] at this

variable (D)

/-- Words of a real segment preserve the class of states. -/
lemma piece_realF {s : FStep m P} (hs : s.h.IsHermitian) {t : ℝ}
    {U : Big (Fin (P + 1) → Occ m L × Occ m L) (TwoF P L) (Lex (Fin (P + 1) × Lex (J ⊕ J)))}
    (h : Piece (segA (pieceF D β G' true s)) t U) : ∃ V, U = ext _ V ∧
      ∀ Ψ, RF D H₀ β Ψ → RF D H₀ β (V *ᵥ Ψ) := by
  induction h with
  | nil => exact ⟨1, ext_one.symm, fun Ψ hΨ => by rwa [one_mulVec]⟩
  | @prop t τ U _ _ ih =>
    obtain ⟨V, rfl, hV⟩ := ih
    refine ⟨exp ((τ : ℂ) • pgen (pieceF D β G' true s)) * V, ?_, fun Ψ hΨ => ?_⟩
    · show exp ((τ : ℂ) • ext _ _) * _ = _
      exact ext_e2 _ _ _
    · rw [← mulVec_mulVec, exp_pieceF_real]
      have := norm_unit (herm_HW D hs s.lam) (-τ)
      push_cast at this
      rw [mul_neg] at this
      exact (hV Ψ hΨ).pr (fun _ => this) fun _ => norm_unit (herm_HW D hs _) τ
  | @ins t U c _ ih =>
    obtain ⟨V, rfl, hV⟩ := ih
    refine ⟨(pieceF D β G' true s).D c * V, ?_, fun Ψ hΨ => ?_⟩
    · show ext _ _ * _ = _
      rw [← ext_mul]
    · rw [← mulVec_mulVec]
      show RF D H₀ β ((clF s.lam true (decF c).1 _ • dr (SQ m L) true (decF c).1 _) *ᵥ _)
      rw [smul_mulVec]
      exact ((hV Ψ hΨ).op (norm_dd _ _) _ _ _ _).smul (norm_clF s.lam_le _ _ _)

/-- Words of the preparation. -/
lemma piece_imagF (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) (hβ : 0 ≤ β) {t : ℝ}
    {U : Big (Fin (P + 1) → Occ m L × Occ m L) (TwoF P L) (Lex (Fin (P + 1) × Lex (J ⊕ J)))}
    (h : Piece (segA (pieceF D β G' false (prepF h₀ H hβ))) t U) : ∃ V, U = ext _ V ∧
      ∃ Y, V *ᵥ (setupF D β P).c = gg Y (fun _ => 1) ∧ ImSt D (HW D h₀ fun _ => 1) β t Y := by
  induction h with
  | nil =>
    refine ⟨1, ext_one.symm, _, ?_, 1, [], norm_one_matrix_le, by simp, by simp, rfl⟩
    rw [one_mulVec]
    refine (congrArg (fun Y => gg Y fun _ : Fin P => (1 : Matrix (Occ m L) (Occ m L) ℂ))
      (ρb_eq D β)).trans ?_
    simp [word]
  | @prop t τ U hτ _ ih =>
    obtain ⟨V, rfl, Y, h1, h2⟩ := ih
    refine ⟨exp ((τ : ℂ) • pgen (pieceF D β G' false (prepF h₀ H hβ))) * V, ?_, _, ?_, h2.evolve hτ⟩
    · show exp ((τ : ℂ) • ext _ _) * _ = _
      exact ext_e2 _ _ _
    · rw [← mulVec_mulVec, h1, exp_pieceF_imag]; rfl
  | @ins t U c _ ih =>
    obtain ⟨V, rfl, Y, h1, h2⟩ := ih
    set q := dec (decF c).2 with hq
    set a : ℂ := clF (fun _ : Fin m => (1 : ℂ)) false (decF c).1 q with ha
    have hco : ‖a‖ ≤ 1 := norm_clF (by simp) false _ _
    have hd := norm_impdd (L := L) q.2 (dag q.1)
    refine ⟨(pieceF D β G' false (prepF h₀ H hβ)).D c * V, ?_, (a • imp (dd q.2 (dag q.1))) * Y, ?_,
      h2.left (norm_smul_contr hco hd)⟩
    · show ext _ _ * _ = _
      rw [← ext_mul]
    · rw [← mulVec_mulVec, h1]
      show (a • dr (SQ m L) true (decF c).1 (Eop L _ (lft q.1) true)) *ᵥ _ = _
      by_cases hl : (decF c).1 = 0 ∧ lft q.1 = true
      · rw [hl.1, hl.2, smul_mulVec, Matrix.smul_mul, gg_smul]
        congr 1
        exact slide_zero _ _
      · have h0 : a = 0 := by
          rw [ha, clF]
          by_cases hf : (decF c).1 = 0
          · have hl' : ¬ lft q.1 = true := fun h => hl ⟨hf, h⟩
            have : cl (fun _ : Fin m => (1 : ℂ)) false q = 0 := by
              rw [cl]
              generalize q.1 = k at hl'
              fin_cases k <;> simp [lft, co] at hl' ⊢
            rw [this, mul_zero]
          · simp [hf]
        rw [h0, zero_smul, zero_smul, zero_mulVec, Matrix.zero_mul, gg_zero]

/-- **Every word of the system is bounded by the partition function.** -/
theorem sys_boundF {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 < β)
    (l : List (FStep m P)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) :
    ∀ Y, SysWord ((contourF D G' l h₀ H hβ.le).map segA) Y →
      ‖(MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ Y‖ ≤
        (Zb D β)⁻¹ * (heat (HW D h₀ fun _ => 1) β).trace.re := by
  have key : ∀ Y, SysWord ((contourF D G' l h₀ H hβ.le).map segA) Y → ∃ V, Y = ext _ V ∧
      RF D (HW D h₀ fun _ => 1) β (V *ᵥ (setupF D β P).c) := by
    induction l with
    | nil =>
      intro Y hY
      cases hY with
      | @cons _ _ U Y' hU hY' =>
        cases hY'
        obtain ⟨V, rfl, Z, h1, h2⟩ := piece_imagF D G' h₀ H hβ.le hU
        refine ⟨dr (SQ m L) false (0 : Fin (P + 1)) (Eop L (1 : IOp m) true false) * V,
          ext_m1 _ _, ?_⟩
        rw [dr_one_imp, Matrix.one_mul, h1]
        exact ⟨1, Z, fun _ => 1, by simp, h2.done, fun _ => norm_one_matrix_le, (one_smul _ _).symm⟩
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
  exact h1.trace_le (herm_HW D hh _) hβ

end ImpurityComplexity.Folds
