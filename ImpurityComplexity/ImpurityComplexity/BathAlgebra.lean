import ImpurityComplexity.BathSetup

/-!
# Impurity operators on density matrices

How left and right multiplication by impurity operators passes the thermofield modes, the parity and
the embedding `Y ↦ Y ⊗ ρ_b`.
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords Thermofield Sectorial DiscreteModel
open scoped Kronecker Matrix.Norms.L2Operator

/-- Impurity operators. -/
abbrev IOp (m : ℕ) := Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ

/-- Parity of the impurity. -/
abbrev pp (m : ℕ) : IOp m := parity (Fin m)

lemma pp_isParity {m : ℕ} : IsParity (pp m) := ⟨parity_sq⟩

/-- The sign of a parity. -/
def sg (odd : Bool) : ℂ := if odd then -1 else 1

lemma sg_sq (o : Bool) : sg o * sg o = 1 := by cases o <;> simp [sg]
lemma norm_sg (o : Bool) : ‖sg o‖ = 1 := by cases o <;> simp [sg]

/-- Multiplication by `A` from the left, or from the right with the parity twist if `A` is odd. -/
def eop {n : Type*} [Fintype n] [DecidableEq n] (P A : Matrix n n ℂ) (left odd : Bool) :
    Matrix (n × n) (n × n) ℂ :=
  if left then sl A else if odd then tw P A else sr A

section general
variable {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (hP : IsParity P)

lemma smul_neg_one' {A : Matrix n n ℂ} : (-1 : ℂ) • A = -A := by simp

include hP in
lemma sp_eop {A : Matrix n n ℂ} {o : Bool} (h : P * A = sg o • (A * P)) (left : Bool) :
    sp P * eop P A left o = sg o • (eop P A left o * sp P) := by
  cases o
  · have h : P * A = A * P := by simpa [sg] using h
    cases left
    · simpa [eop, sg] using sp_sr_even hP h
    · simpa [eop, sg] using sp_sl_even hP h
  · have h : P * A = -(A * P) := by simpa [sg] using h
    cases left
    · simpa [eop, sg] using sp_tw hP h
    · simpa [eop, sg] using sp_sl_odd hP h

lemma sl_cmb (X : Matrix n n ℂ) : sl X = cmb P 1 0 X := by simp [cmb]
lemma tw_cmb (X : Matrix n n ℂ) : tw P X = cmb P 0 1 X := by simp [cmb]

include hP in
lemma cmb_eop (a b : ℂ) {A c : Matrix n n ℂ} {o : Bool} (h : P * A = sg o • (A * P))
    (hc : P * c = -(c * P)) (h' : c * A = sg o • (A * c)) (left : Bool) :
    cmb P a b c * eop P A left o = sg o • (eop P A left o * cmb P a b c) := by
  cases o
  · have h : P * A = A * P := by simpa [sg] using h
    have h' : c * A = A * c := by simpa [sg] using h'
    have e1 : sl c * sl A = sl A * sl c := by rw [sl_mul, sl_mul, h']
    have e2 : tw P c * sl A = sl A * tw P c := by
      rw [tw, mul_assoc, sl_sr, ← mul_assoc, sp_sl_even hP h, mul_assoc]
    have e3 : sl c * sr A = sr A * sl c := (sl_sr c A).symm
    have e4 : tw P c * sr A = sr A * tw P c := by
      rw [tw, mul_assoc, sr_mul, ← h', ← sr_mul, ← mul_assoc, sp_sr_even hP h, mul_assoc]
    cases left
    · simp [eop, sg, cmb, add_mul, mul_add, e3, e4]
    · simp [eop, sg, cmb, add_mul, mul_add, e1, e2]
  · have h : P * A = -(A * P) := by simpa [sg] using h
    have h' : c * A + A * c = (0 : ℂ) • 1 := by
      have : c * A = -(A * c) := by simpa [sg] using h'
      rw [this]; simp
    have key : ∀ a' b', cmb P a b c * cmb P a' b' A = -(cmb P a' b' A * cmb P a b c) := by
      intro a' b'
      have := cmb_anti hP a b a' b' 0 hc h h'
      rw [mul_zero, zero_smul] at this
      exact eq_neg_of_add_eq_zero_left this
    cases left
    · have := key 0 1
      rw [← tw_cmb] at this
      simpa [eop, sg] using this
    · have := key 1 0
      rw [← sl_cmb] at this
      simpa [eop, sg] using this

end general

variable {m L : ℕ} (D : DiscreteModel m L) (β : ℝ)

lemma imp_mul (X Y : IOp m) : (imp (X * Y) : Matrix (Occ m L) (Occ m L) ℂ) = imp X * imp Y := by
  rw [imp, imp, imp, ← mul_kronecker_mul, Matrix.one_mul]

lemma imp_conj (X : IOp m) : (imp X : Matrix (Occ m L) (Occ m L) ℂ)ᴴ = imp Xᴴ := by
  rw [imp, imp, conjTranspose_kronecker, conjTranspose_one]

lemma imp_T (X : IOp m) : (imp X : Matrix (Occ m L) (Occ m L) ℂ)ᵀ = imp Xᵀ := by
  rw [imp, imp, ← kroneckerMap_transpose, transpose_one]

lemma norm_imp_le (X : IOp m) : ‖(imp X : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ ‖X‖ :=
  norm_ext_le (κ := Fin L) X

variable {A : IOp m} {o : Bool} (hA : pp m * A = sg o • (A * pp m))

include hA in
lemma PP_imp : PP m L * imp A = sg o • (imp A * PP m L) := by
  rw [PP, imp, ← mul_kronecker_mul, ← mul_kronecker_mul, hA, smul_kronecker, Matrix.mul_one,
    Matrix.one_mul]

include hA in
lemma bath_imp (X : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :
    (pp m ⊗ₖ X) * imp A = sg o • (imp A * (pp m ⊗ₖ X)) := by
  rw [imp, ← mul_kronecker_mul, ← mul_kronecker_mul, hA, smul_kronecker, Matrix.mul_one,
    Matrix.one_mul]

/-- External operators on the full system. -/
def Eop (L : ℕ) (A : IOp m) (left o : Bool) := eop (PP m L) (imp A) left o
/-- External operators on the impurity. -/
def eo (A : IOp m) (left o : Bool) := eop (pp m) A left o

include hA in
lemma F_Eop (k : Two L) (left : Bool) :
    (setup D β).F k * Eop L A left o = sg o • (Eop L A left o * (setup D β).F k) := by
  show (bathOf D).F β (ofLex k) * _ = _ • (_ * (bathOf D).F β (ofLex k))
  rcases ofLex k with p | p
  · exact cmb_eop PP_isParity _ _ (PP_imp hA) ((bathOf D).odd p) (bath_imp hA _) left
  · refine cmb_eop PP_isParity _ _ (PP_imp hA) ((bathOf D).oddH p) ?_ left
    show (D.c p)ᴴ * _ = _ • (_ * (D.c p)ᴴ)
    rw [cH_eq]; exact bath_imp hA _

include hA in
lemma Eop_Fd (k : Two L) (left : Bool) :
    Eop L A left o * (setup D β).Fd k = sg o • ((setup D β).Fd k * Eop L A left o) := by
  have h : (setup D β).Fd k * Eop L A left o = sg o • (Eop L A left o * (setup D β).Fd k) := by
    show (bathOf D).Fd (ofLex k) * _ = _ • (_ * (bathOf D).Fd (ofLex k))
    rcases ofLex k with p | p
    · refine cmb_eop PP_isParity _ _ (PP_imp hA) ((bathOf D).oddH p) ?_ left
      show (D.c p)ᴴ * _ = _ • (_ * (D.c p)ᴴ)
      rw [cH_eq]; exact bath_imp hA _
    · exact cmb_eop PP_isParity _ _ (PP_imp hA) ((bathOf D).odd p) (bath_imp hA _) left
  rw [h, smul_smul, sg_sq, one_smul]

include hA in
lemma Q_Eop (left : Bool) :
    (setup D β).Q * Eop L A left o = sg o • (Eop L A left o * (setup D β).Q) :=
  sp_eop PP_isParity (PP_imp hA) left

include hA in
lemma q_eo (left : Bool) :
    (setup D β).q * eo A left o = sg o • (eo A left o * (setup D β).q) :=
  sp_eop pp_isParity hA left

lemma sl_J (X : IOp m) : sl (imp X) * Jb D β = Jb D β * sl X := by
  refine op_ext fun Y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, Jb_vc, sl_vc, sl_vc, Jb_vc, imp, ← mul_kronecker_mul,
    Matrix.one_mul]

lemma sr_J (X : IOp m) : sr (imp X) * Jb D β = Jb D β * sr X := by
  refine op_ext fun Y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, Jb_vc, sr_vc, sr_vc, Jb_vc, imp, ← mul_kronecker_mul,
    Matrix.mul_one]

lemma tw_J (X : IOp m) : tw (PP m L) (imp X) * Jb D β = Jb D β * tw (pp m) X := by
  rw [tw, Matrix.mul_assoc, sr_J, ← Matrix.mul_assoc]
  have : sp (PP m L) * Jb D β = Jb D β * sp (pp m) := (setup D β).Q_J
  rw [this, Matrix.mul_assoc]; rfl

lemma Eop_J (A : IOp m) (left o : Bool) : Eop L A left o * Jb D β = Jb D β * eo A left o := by
  unfold Eop eo eop
  split_ifs
  · exact sl_J D β A
  · exact tw_J D β A
  · exact sr_J D β A

/-! ## Norms -/

lemma norm_jw_le {κ : Type*} [Fintype κ] [LinearOrder κ] (p : κ) : ‖jw p‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (jw p)
  rw [jw_number, Matrix.l2_opNorm_diagonal] at h
  have h2 : ‖fun S : Finset κ => if p ∈ S then (1 : ℂ) else 0‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun S => ?_
    split_ifs <;> simp
  rw [h] at h2
  nlinarith [norm_nonneg (jw p)]

lemma jw_T {κ : Type*} [Fintype κ] [LinearOrder κ] (p : κ) : (jw p)ᵀ = (jw p)ᴴ := by
  ext S T
  rw [transpose_apply, conjTranspose_apply, jw]
  split_ifs
  · exact (star_sgn _ _).symm
  · simp

lemma norm_sp_le {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Matrix κ κ ℂ} (hP : IsParity P)
    (h : Pᴴ = P) : ‖sp P‖ ≤ 1 := by
  refine norm_le_one_of_unitary ?_
  have : (sp P)ᴴ = sp P := by
    rw [sp, conjTranspose_kronecker, h]
    congr 1
    ext i j; exact congrFun (congrFun h j) i
  rw [this, sp_sq hP]

lemma PP_conj : (PP m L)ᴴ = PP m L := by
  rw [PP, conjTranspose_kronecker, parity_conj, parity_conj]

/-- `d` or `d†`. -/
def dd (α : Fin m) (dag : Bool) : IOp m := if dag then (jw α)ᴴ else jw α

lemma dd_odd (α : Fin m) (b : Bool) : pp m * dd α b = sg true • (dd α b * pp m) := by
  cases b
  · simp [dd, sg, jw_parity]
  · simp [dd, sg, jwH_parity]

lemma norm_dd (α : Fin m) (b : Bool) : ‖dd α b‖ ≤ 1 := by
  cases b
  · exact norm_jw_le α
  · show ‖(jw α)ᴴ‖ ≤ 1
    rw [Matrix.l2_opNorm_conjTranspose]; exact norm_jw_le α

lemma dd_T (α : Fin m) (b : Bool) : (dd α b)ᵀ = dd α (!b) := by
  cases b
  · exact jw_T α
  · show ((jw α)ᴴ)ᵀ = jw α
    rw [← jw_T, transpose_transpose]

lemma norm_Eop_dd (α : Fin m) (b left : Bool) : ‖Eop L (dd α b) left true‖ ≤ 1 := by
  cases left
  · show ‖sp (PP m L) * sr (imp (dd α b))‖ ≤ 1
    refine (norm_mul_le _ _).trans ?_
    have h1 := norm_sp_le PP_isParity (PP_conj (m := m) (L := L))
    have h2 : ‖sr (imp (dd α b) : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := by
      refine (norm_sr_le _).trans ?_
      rw [imp_T, dd_T]
      exact (norm_imp_le _).trans (norm_dd α _)
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  · exact (norm_sl_le _).trans ((norm_imp_le _).trans (norm_dd α b))

end ImpurityComplexity.Exchange
