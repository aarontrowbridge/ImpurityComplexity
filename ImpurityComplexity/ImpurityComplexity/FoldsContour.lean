import ImpurityComplexity.FoldsSetup

/-!
# The contour of the impurity model on several folds

All folds evolve together in physical time. `pgenF_real`: the generator is the sum of the one-fold
generators `-i[H, ·]`; `pgenF_imag`: the thermal state is prepared on the first fold.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace Thermofield Exchange DiscreteModel ComplexConjugate Sectorial
open scoped Kronecker Matrix.Norms.L2Operator

variable {m L : ℕ} (D : DiscreteModel m L) (β : ℝ) {P : ℕ}
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- A segment on all folds, followed by an operator on one of them. -/
structure FStep (m P : ℕ) extends Step m where
  fold : Fin (P + 1)

/-! ## External operators and modes -/

section ops
variable {A : IOp m} {o : Bool} (hA : pp m * A = sg o • (A * pp m)) (left : Bool)
include hA

lemma f1_E (j k : Fin (P + 1)) (a : Two L) :
    f1 D β j a * dr (SQ m L) o k (Eop L A left o) =
      sg o • (dr (SQ m L) o k (Eop L A left o) * f1 D β j a) :=
  dr_swap SQ_sq j k true o
    (((setup D β).F_odd a).trans smul_neg_one'.symm)
    (Q_Eop D β hA left) (F_Eop D β hA a left)

lemma fd1_E (j k : Fin (P + 1)) (a : Two L) :
    fd1 D β j a * dr (SQ m L) o k (Eop L A left o) =
      sg o • (dr (SQ m L) o k (Eop L A left o) * fd1 D β j a) := by
  refine dr_swap SQ_sq j k true o
    (((setup D β).Fd_odd a).trans smul_neg_one'.symm) (Q_Eop D β hA left) ?_
  show _ = sg o • _
  rw [Eop_Fd D β hA a left, smul_smul, sg_sq, one_smul]

lemma E_fd1 (j k : Fin (P + 1)) (a : Two L) :
    dr (SQ m L) o k (Eop L A left o) * fd1 D β j a =
      sg o • (fd1 D β j a * dr (SQ m L) o k (Eop L A left o)) := by
  rw [fd1_E D β hA left, smul_smul, sg_sq, one_smul]

lemma FF_E (j k : Fin (P + 1)) (a : Two L) :
    FF D β j a * dr (SQ m L) o k (Eop L A left o) =
      sg o • (dr (SQ m L) o k (Eop L A left o) * FF D β j a) := by
  rw [FF, add_mul, mul_add, f1_E D β hA left, smul_add, Finset.sum_mul, Finset.mul_sum,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, fd1_E D β hA left, smul_comm]

lemma Q_E (k : Fin (P + 1)) : Pr (fun _ => SQ m L) * dr (SQ m L) o k (Eop L A left o) =
    sg o • (dr (SQ m L) o k (Eop L A left o) * Pr fun _ => SQ m L) :=
  Q_dr o k SQ_sq (sp_eop PP_isParity (PP_imp hA) left)

lemma q_E (k : Fin (P + 1)) : Pr (fun _ => sp (pp m)) * dr (sp (pp m)) o k (eo A left o) =
    sg o • (dr (sp (pp m)) o k (eo A left o) * Pr fun _ => sp (pp m)) :=
  Q_dr o k (sp_sq pp_isParity) (sp_eop pp_isParity hA left)

end ops

/-- The impurity part of the generator: on all folds in real time, on the first in imaginary time. -/
noncomputable def LF {κ : Type*} [Fintype κ] [DecidableEq κ] (P : ℕ) (Q : Matrix κ κ ℂ) (re : Bool)
    (X : Matrix κ κ ℂ) : Matrix (Fin (P + 1) → κ) (Fin (P + 1) → κ) ℂ :=
  ∑ j, (if re = true ∨ j = 0 then (1 : ℂ) else 0) • dr Q false j X

lemma LF_comm {κ : Type*} [Fintype κ] [DecidableEq κ] {Q : Matrix κ κ ℂ} (re : Bool)
    {X : Matrix κ κ ℂ} {V : Matrix (Fin (P + 1) → κ) (Fin (P + 1) → κ) ℂ}
    (h : ∀ j, V * dr Q false j X = dr Q false j X * V) : V * LF P Q re X = LF P Q re X * V := by
  rw [LF, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc, h]

lemma dr_lgen (re : Bool) (h : IOp m) (j : Fin (P + 1)) :
    dr (SQ m L) false j (lgen re (imp h : Matrix (Occ m L) (Occ m L) ℂ)) =
      (if re then -Complex.I else -1) • dr (SQ m L) false j (Eop L h true false) +
        (if re then Complex.I else 0) • dr (SQ m L) false j (Eop L h false false) := by
  rw [lgen_Eop, dr_add, dr_smul, dr_smul]

lemma comm_lgen {h : IOp m} {V : Matrix (Fin (P + 1) → Occ m L × Occ m L) _ ℂ}
    (H : ∀ j left, V * dr (SQ m L) false j (Eop L h left false) =
      dr (SQ m L) false j (Eop L h left false) * V) (re : Bool) :
    V * LF P (SQ m L) re (lgen re (imp h)) = LF P (SQ m L) re (lgen re (imp h)) * V := by
  refine LF_comm re fun j => ?_
  rw [dr_lgen, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, H, H]

lemma of_sg {E : Type*} [AddCommGroup E] [Module ℂ E] {x y : E} (h : x = sg false • y) : x = y := by
  rw [h]; simp [sg]

lemma q_lgen {h : IOp m} (H : pp m * h = h * pp m) (re : Bool) :
    Pr (fun _ => sp (pp m)) * LF P (sp (pp m)) re (lgen re h) =
      LF P (sp (pp m)) re (lgen re h) * Pr fun _ => sp (pp m) := by
  refine LF_comm re fun j => ?_
  have h1 : ∀ left, Pr (fun _ => sp (pp m)) * dr (sp (pp m)) false j (eop (pp m) h left false) =
      dr (sp (pp m)) false j (eop (pp m) h left false) * Pr fun _ => sp (pp m) :=
    fun left => of_sg (q_E (even_sg H) left j)
  rw [lgen_eop (pp m), dr_add, dr_smul, dr_smul, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, h1, h1]

/-! ## Amplitudes -/

section amplitudes
variable {I : Type*} [Fintype I] (G : Fam I m)

/-- The right-hand version of a coupling. -/
def rt (k : Fin 4) : Fin 4 := match k with | 0 => 2 | 1 => 3 | 2 => 2 | 3 => 3
/-- The left-hand version of a coupling. -/
def lt (k : Fin 4) : Fin 4 := match k with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1

/-- How a mode of fold `j` sees a coupling on fold `k`: earlier folds of the contour count as the
    right, later ones as the left action. -/
def kk (j k : Fin (P + 1)) (q : Fin 4) : Fin 4 := if j < k then rt q else if k < j then lt q else q

/-- Evolved amplitude emitted on fold `k`. -/
noncomputable def fx (k : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ) (s τ : ℝ) :
    Lex (Fin (P + 1) × Lex (I ⊕ I)) → ℂ :=
  fun v => if (ofLex v).1 = k then G.fv t α σ s τ (ofLex v).2 else 0

/-- Amplitude absorbed on fold `k`. -/
noncomputable def fy (β : ℝ) (re : Bool) (k : Fin (P + 1)) (q : Fin 4) (α : Fin m) :
    Lex (Fin (P + 1) × Lex (I ⊕ I)) → ℂ :=
  fun v => G.y β re (kk (ofLex v).1 k q) α (ofLex v).2

/-- Energies on all folds. -/
noncomputable def fz (P : ℕ) (re : Bool) : Lex (Fin (P + 1) × Lex (I ⊕ I)) → ℂ :=
  fun v => G.z re (ofLex v).2

lemma sum_lex {κ E : Type*} [Fintype κ] [AddCommMonoid E] (f : Lex (Fin (P + 1) × κ) → E) :
    ∑ v, f v = ∑ j, ∑ a, f (toLex (j, a)) :=
  Fintype.sum_prod_type (fun v : Fin (P + 1) × κ => f (toLex v))

lemma pair_fold (re t : Bool) (α α' : Fin m) (σ : ℂ) (s τ : ℝ) (j k : Fin (P + 1)) (q : Fin 4) :
    ∑ v, fx G j t α σ s τ v * fy G β re k q α' v =
      ∑ a, G.fv t α σ s τ a * G.y β re (kk j k q) α' a := by
  rw [sum_lex, Finset.sum_eq_single j]
  · simp [fx, fy]
  · intro i _ hi; simp [fx, hi]
  · simp

end amplitudes

/-! ## Segments -/

/-- The coupling labelled by `c`: fold and one-fold coupling. -/
def decF (c : Fin ((P + 1) * (4 * m))) : Fin (P + 1) × Fin (4 * m) := finProdFinEquiv.symm c

/-- Prefactor of a coupling. -/
noncomputable def clF (lam : Fin m → ℂ) (re : Bool) (k : Fin (P + 1)) (q : Fin 4 × Fin m) : ℂ :=
  (if re = true ∨ k = 0 then 1 else 0) * cl lam re q

lemma norm_clF {lam : Fin m → ℂ} (h : ∀ α, ‖lam α‖ ≤ 1) (re : Bool) (k : Fin (P + 1))
    (q : Fin 4 × Fin m) : ‖clF lam re k q‖ ≤ 1 := by
  rw [clF]; split_ifs
  · rw [one_mul]; exact norm_cl h _ _
  · simp

lemma SQ_conj : (SQ m L)ᴴ = SQ m L := by
  rw [SQ, sp, conjTranspose_kronecker, PP_conj]
  congr 1
  ext i j; exact congrFun (congrFun PP_conj j) i

/-- A segment of the contour. -/
noncomputable def pieceF (re : Bool) (s : FStep m P) :
    Piece' (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J))) where
  L := LF P (SQ m L) re (lgen re (imp s.h))
  l := LF P (sp (pp m)) re (lgen re s.h)
  z := fz (physFam D) P re
  z' := fz G' P re
  C := (P + 1) * (4 * m)
  D c := clF s.lam re (decF c).1 (dec (decF c).2) • dr (SQ m L) true (decF c).1
    (Eop L (dd (dec (decF c).2).2 (dag (dec (decF c).2).1)) (lft (dec (decF c).2).1) true)
  d c := clF s.lam re (decF c).1 (dec (decF c).2) • dr (sp (pp m)) true (decF c).1
    (eo (dd (dec (decF c).2).2 (dag (dec (decF c).2).1)) (lft (dec (decF c).2).1) true)
  x c := fx (physFam D) (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1 0 0
  y c := fy (physFam D) β re (decF c).1 (dec (decF c).2).1 (dec (decF c).2).2
  x' c := fx G' (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1 0 0
  y' c := fy G' β re (decF c).1 (dec (decF c).2).1 (dec (decF c).2).2
  t := s.t
  X := dr (SQ m L) s.o s.fold (Eop L s.A s.left s.o)
  e := dr (sp (pp m)) s.o s.fold (eo s.A s.left s.o)
  σ := sg s.o
  t_nonneg := s.t_nonneg
  σ_sq := sg_sq _
  L_J := by
    show LF P _ re _ * JF D β P = JF D β P * LF P _ re _
    rw [LF, LF, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dr_lgen, lgen_eop (pp m), dr_add, dr_smul, dr_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, dr_JF D β (even_sg s.h_even), dr_JF D β (even_sg s.h_even)]
    rfl
  D_J c := by
    show _ * JF D β P = JF D β P * _
    rw [Matrix.smul_mul, Matrix.mul_smul, dr_JF D β (dd_odd _ _)]
  X_J := dr_JF D β s.A_par _ _
  F_L k := comm_lgen (fun j left => of_sg (FF_E D β (even_sg s.h_even) left (ofLex k).1 j (ofLex k).2)) re
  L_Fd k := (comm_lgen (fun j left => of_sg (fd1_E D β (even_sg s.h_even) left (ofLex k).1 j (ofLex k).2)) re).symm
  Q_L := comm_lgen (fun j left => of_sg (Q_E (even_sg s.h_even) left j)) re
  F_D c k := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]
    congr 1
    exact (FF_E D β (dd_odd _ _) _ _ _ _).trans smul_neg_one'
  D_Fd c k := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]
    congr 1
    exact (E_fd1 D β (dd_odd _ _) _ _ _ _).trans smul_neg_one'
  Q_D c := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]
    congr 1
    exact (Q_E (dd_odd _ _) _ _).trans smul_neg_one'
  F_X k := FF_E D β s.A_par _ _ _ _
  X_Fd k := E_fd1 D β s.A_par _ _ _ _
  Q_X := Q_E s.A_par _ _
  q_l := q_lgen s.h_even re
  q_d c := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]
    congr 1
    exact (q_E (dd_odd _ _) _ _).trans smul_neg_one'
  q_e := q_E s.A_par _ _
  norm_D c := by
    rw [norm_smul]
    refine (mul_le_mul (norm_clF s.lam_le _ _ _) ?_ (norm_nonneg _) zero_le_one).trans (one_mul 1).le
    exact (norm_dr_le _ _ SQ_sq SQ_conj _).trans (norm_Eop_dd _ _ _)

end ImpurityComplexity.Folds
