import ImpurityComplexity.BathAlgebra

/-!
# An impurity and a bath that starts empty

The impurity is any finite system with a parity `P`; the bath consists of `L` quasi-particle modes
and starts in its vacuum. `qsetup` is the corresponding `Setup` of `Exchange`: the thermofield modes
at zero temperature are `b` from the left and `b†` from the right.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Thermofield Exchange ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

variable {i : Type*} [Fintype i] [DecidableEq i] {L : ℕ}

/-- A Hermitian parity. -/
structure Par (P : Matrix i i ℂ) : Prop where
  sq : P * P = 1
  herm : Pᴴ = P

/-- States of impurity and bath. -/
abbrev St (i : Type*) (L : ℕ) := i × Finset (Fin L)

/-- Total parity. -/
def TP (P : Matrix i i ℂ) (L : ℕ) : Matrix (St i L) (St i L) ℂ := P ⊗ₖ parity (Fin L)

variable {P : Matrix i i ℂ} (hP : Par P)

lemma efd_eq (hP : Par P) (p : Fin L) : (ef P p)ᴴ = efd P p := by
  rw [ef, efd, conjTranspose_kronecker, hP.herm]

include hP

lemma TP_sq : TP P L * TP P L = 1 := by
  rw [TP, ← mul_kronecker_mul, hP.sq, parity_sq, one_kronecker_one]
lemma TP_isParity : IsParity (TP P L) := ⟨TP_sq hP⟩
lemma TP_herm : (TP P L)ᴴ = TP P L := by rw [TP, conjTranspose_kronecker, hP.herm, parity_conj]

lemma TP_ef (p : Fin L) : TP P L * ef P p = -(ef P p * TP P L) := by
  rw [TP, ef, ← mul_kronecker_mul, ← mul_kronecker_mul, jw_parity, kron_neg', neg_neg]
lemma TP_efd (p : Fin L) : TP P L * (ef P p)ᴴ = -((ef P p)ᴴ * TP P L) := by
  rw [efd_eq hP, TP, efd, ← mul_kronecker_mul, ← mul_kronecker_mul, jwH_parity, kron_neg', neg_neg]

/-- The bath modes with energies `e`. -/
noncomputable def qbath (e : Fin L → ℝ) : Bath (TP P L) (Fin L) where
  c := ef P
  ε := e
  odd := TP_ef hP
  oddH := TP_efd hP
  cc := ef_ef hP.sq
  car p q := by rw [efd_eq hP]; exact ef_car hP.sq p q

omit hP

/-- The bath vacuum. -/
def vacB (L : ℕ) : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ := Matrix.single ∅ ∅ 1

lemma vacB_H : (vacB L)ᴴ = vacB L := by simp [vacB]

lemma jw_vacB (p : Fin L) : jw p * vacB L = 0 := by
  ext S T
  rw [jw_mul]
  split_ifs
  · rfl
  · have : ¬ (∅ = insert p S ∧ ∅ = T) := fun h =>
      (Finset.insert_nonempty p S).ne_empty h.1.symm
    rw [vacB, Matrix.single_apply, ite_eq_right this, mul_zero]; rfl

lemma vacB_jwH (p : Fin L) : vacB L * (jw p)ᴴ = 0 := by
  have := congrArg conjTranspose (jw_vacB p)
  rwa [conjTranspose_mul, vacB_H, conjTranspose_zero] at this

lemma parity_vacB : parity (Fin L) * vacB L * parity (Fin L) = vacB L := by
  ext S T
  rw [parity, mul_diagonal, diagonal_mul, vacB]
  by_cases h : ∅ = S ∧ ∅ = T
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [Matrix.single_apply, ite_eq_right h]; simp

lemma trace_vacB : (vacB L).trace = 1 := by simp [vacB]

/-- `Y ↦ Y ⊗ |vacuum⟩⟨vacuum|`. -/
def Jq (i : Type*) [DecidableEq i] (L : ℕ) : Matrix (St i L × St i L) (i × i) ℂ :=
  fun p q => (1 : Matrix i i ℂ) p.1.1 q.1 * (1 : Matrix i i ℂ) p.2.1 q.2 * vacB L p.1.2 p.2.2

lemma Jq_vc (Y : Matrix i i ℂ) : Jq i L *ᵥ vc Y = vc (Y ⊗ₖ vacB L) := by
  funext ⟨⟨a, s⟩, ⟨b, t⟩⟩
  have h : (Jq i L *ᵥ vc Y) ((a, s), (b, t)) = ∑ q : i × i,
    (1 : Matrix i i ℂ) a q.1 * (1 : Matrix i i ℂ) b q.2 * vacB L s t * Y q.1 q.2 := rfl
  rw [h, Fintype.sum_prod_type, Finset.sum_eq_single a (fun k _ hk => by simp [hk.symm]) (by simp),
    Finset.sum_eq_single b (fun k _ hk => by simp [hk.symm]) (by simp)]
  show _ = Y a b * vacB L s t
  simp [mul_comm]

/-- `b` from the left and `b†` from the right. -/
def Fq (P : Matrix i i ℂ) : Fin L ⊕ Fin L → Matrix (St i L × St i L) (St i L × St i L) ℂ :=
  Sum.elim (fun p => cmb (TP P L) 1 0 (ef P p)) fun p => cmb (TP P L) 0 1 (ef P p)ᴴ
/-- Their creators: `b† · - · b†` and `b · - · b`. -/
def Fdq (P : Matrix i i ℂ) : Fin L ⊕ Fin L → Matrix (St i L × St i L) (St i L × St i L) ℂ :=
  Sum.elim (fun p => cmb (TP P L) 1 (-1) (ef P p)ᴴ) fun p => cmb (TP P L) 1 (-1) (ef P p)

include hP

lemma bcc (p q : Fin L) : ef P p * ef P q + ef P q * ef P p = (0 : ℂ) • 1 := by
  rw [ef_ef hP.sq, zero_smul]
lemma bccH (p q : Fin L) : (ef P p)ᴴ * (ef P q)ᴴ + (ef P q)ᴴ * (ef P p)ᴴ = (0 : ℂ) • 1 := by
  rw [efd_eq hP, efd_eq hP, efd_efd hP.sq, zero_smul]
lemma bcar (p q : Fin L) : ef P p * (ef P q)ᴴ + (ef P q)ᴴ * ef P p =
    (if p = q then 1 else 0 : ℂ) • 1 := by
  rw [efd_eq hP, ef_car hP.sq]; split_ifs <;> simp
lemma bcar' (p q : Fin L) : (ef P p)ᴴ * ef P q + ef P q * (ef P p)ᴴ =
    (if p = q then 1 else 0 : ℂ) • 1 := by
  rw [add_comm, bcar hP]; simp only [eq_comm]

lemma Fq_car (m m' : Fin L ⊕ Fin L) :
    Fq P m * Fdq P m' + Fdq P m' * Fq P m = if m = m' then 1 else 0 := by
  have hT := TP_isParity (L := L) hP
  rcases m with p | p <;> rcases m' with q | q
  · refine (cmb_anti hT 1 0 1 (-1) _ (TP_ef hP p) (TP_efd hP q) (bcar hP p q)).trans ?_
    by_cases h : p = q <;> simp [h]
  · refine (cmb_anti hT 1 0 1 (-1) _ (TP_ef hP p) (TP_ef hP q) (bcc hP p q)).trans ?_
    simp
  · refine (cmb_anti hT 0 1 1 (-1) _ (TP_efd hP p) (TP_efd hP q) (bccH hP p q)).trans ?_
    simp
  · refine (cmb_anti hT 0 1 1 (-1) _ (TP_efd hP p) (TP_ef hP q) (bcar' hP p q)).trans ?_
    by_cases h : p = q <;> simp [h]

lemma Fq_Fq (m m' : Fin L ⊕ Fin L) : Fq P m * Fq P m' + Fq P m' * Fq P m = 0 := by
  have hT := TP_isParity (L := L) hP
  rcases m with p | p <;> rcases m' with q | q
  · refine (cmb_anti hT 1 0 1 0 _ (TP_ef hP p) (TP_ef hP q) (bcc hP p q)).trans ?_; simp
  · refine (cmb_anti hT 1 0 0 1 _ (TP_ef hP p) (TP_efd hP q) (bcar hP p q)).trans ?_; simp
  · refine (cmb_anti hT 0 1 1 0 _ (TP_efd hP p) (TP_ef hP q) (bcar' hP p q)).trans ?_; simp
  · refine (cmb_anti hT 0 1 0 1 _ (TP_efd hP p) (TP_efd hP q) (bccH hP p q)).trans ?_; simp

lemma Fdq_Fdq (m m' : Fin L ⊕ Fin L) : Fdq P m * Fdq P m' + Fdq P m' * Fdq P m = 0 := by
  have hT := TP_isParity (L := L) hP
  rcases m with p | p <;> rcases m' with q | q
  · refine (cmb_anti hT 1 (-1) 1 (-1) _ (TP_efd hP p) (TP_efd hP q) (bccH hP p q)).trans ?_; simp
  · refine (cmb_anti hT 1 (-1) 1 (-1) _ (TP_efd hP p) (TP_ef hP q) (bcar' hP p q)).trans ?_; simp
  · refine (cmb_anti hT 1 (-1) 1 (-1) _ (TP_ef hP p) (TP_efd hP q) (bcar hP p q)).trans ?_; simp
  · refine (cmb_anti hT 1 (-1) 1 (-1) _ (TP_ef hP p) (TP_ef hP q) (bcc hP p q)).trans ?_; simp

lemma Fq_odd (m : Fin L ⊕ Fin L) : sp (TP P L) * Fq P m = -(Fq P m * sp (TP P L)) := by
  rcases m with p | p
  · exact sp_cmb (TP_isParity hP) _ _ (TP_ef hP p)
  · exact sp_cmb (TP_isParity hP) _ _ (TP_efd hP p)

lemma Fdq_odd (m : Fin L ⊕ Fin L) : sp (TP P L) * Fdq P m = -(Fdq P m * sp (TP P L)) := by
  rcases m with p | p
  · exact sp_cmb (TP_isParity hP) _ _ (TP_efd hP p)
  · exact sp_cmb (TP_isParity hP) _ _ (TP_ef hP p)

lemma trace_cmb (X Y : Matrix (St i L) (St i L) ℂ) :
    vc 1 ⬝ᵥ (cmb (TP P L) 1 (-1) X *ᵥ vc Y) = 0 := by
  rw [cmb, add_mulVec, smul_mulVec, smul_mulVec, sl_vc, tw_vc, dotProduct_add,
    dotProduct_smul, dotProduct_smul, trace_vc, trace_vc, trace_mul_comm (TP P L * _),
    ← Matrix.mul_assoc, TP_sq hP, Matrix.one_mul, trace_mul_comm Y]
  simp

/-- The system of impurity and bath, starting from `σ ⊗ |vacuum⟩⟨vacuum|`. -/
noncomputable def qsetup (L : ℕ) (σ : Matrix i i ℂ) : Setup (St i L × St i L) (i × i) (Two L) where
  Q := sp (TP P L)
  Q_sq := sp_sq (TP_isParity hP)
  F k := Fq P (ofLex k)
  Fd k := Fdq P (ofLex k)
  F_car k k' := by rw [Fq_car hP]; simp
  F_F k k' := Fq_Fq hP _ _
  Fd_Fd k k' := Fdq_Fdq hP _ _
  F_odd k := Fq_odd hP _
  Fd_odd k := Fdq_odd hP _
  r := vc 1
  c := vc (σ ⊗ₖ vacB L)
  r_Fd k := by
    refine vecMul_eq_zero fun Y => ?_
    rcases ofLex k with p | p <;> exact trace_cmb hP _ _
  F_c k := by
    rcases ofLex k with p | p
    · show cmb (TP P L) 1 0 (ef P p) *ᵥ _ = 0
      rw [← sl_cmb, sl_vc, ef, ← mul_kronecker_mul, jw_vacB, kronecker_zero]; rfl
    · show cmb (TP P L) 0 1 (ef P p)ᴴ *ᵥ _ = 0
      rw [← tw_cmb, tw_vc, efd_eq hP, efd, ← mul_kronecker_mul, vacB_jwH, kronecker_zero,
        Matrix.mul_zero, Matrix.zero_mul]; rfl
  J := Jq i L
  q := sp P
  q_sq := sp_sq ⟨hP.sq⟩
  Q_J := by
    refine op_ext fun Y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, Jq_vc, sp_vc, sp_vc, Jq_vc, TP, ← mul_kronecker_mul,
      ← mul_kronecker_mul, parity_vacB]
  c₀ := vc σ
  c_eq := (Jq_vc σ).symm

omit hP

/-! ## Impurity operators -/

/-- Operators of definite parity. -/
def HasPar (P A : Matrix i i ℂ) (o : Bool) : Prop := P * A = sg o • (A * P)

lemma sg_star (o : Bool) : star (sg o) = sg o := by cases o <;> simp [sg]

lemma HasPar.H (hP : Par P) {A : Matrix i i ℂ} {o : Bool} (h : HasPar P A o) : HasPar P Aᴴ o := by
  have := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_smul, conjTranspose_mul, hP.herm, sg_star] at this
  rw [HasPar, this, smul_smul, sg_sq, one_smul]

variable {A : Matrix i i ℂ} {o : Bool} (hA : HasPar P A o)

/-- An impurity operator on the full system, from the left or from the right. -/
def Aop (P : Matrix i i ℂ) (L : ℕ) (A : Matrix i i ℂ) (left o : Bool) :
    Matrix (St i L × St i L) (St i L × St i L) ℂ := eop (TP P L) (ext (Fin L) A) left o
/-- The same on the impurity. -/
def ao (P A : Matrix i i ℂ) (left o : Bool) : Matrix (i × i) (i × i) ℂ := eop P A left o

include hA

lemma TP_ext : TP P L * ext (Fin L) A = sg o • (ext (Fin L) A * TP P L) := by
  rw [TP, ext, ← mul_kronecker_mul, ← mul_kronecker_mul, hA, smul_kronecker, Matrix.mul_one,
    Matrix.one_mul]

lemma b_ext (p : Fin L) : ef P p * ext (Fin L) A = sg o • (ext (Fin L) A * ef P p) := ef_ext hA p

include hP

lemma bH_ext (p : Fin L) : (ef P p)ᴴ * ext (Fin L) A = sg o • (ext (Fin L) A * (ef P p)ᴴ) := by
  have h : A * P = sg o • (P * A) := by rw [hA, smul_smul, sg_sq, one_smul]
  rw [efd_eq hP, ext_efd h p, smul_smul, sg_sq, one_smul]

variable (σ : Matrix i i ℂ)

lemma F_Aop (k : Two L) (left : Bool) : (qsetup hP L σ).F k * Aop P L A left o =
    sg o • (Aop P L A left o * (qsetup hP L σ).F k) := by
  show Fq P (ofLex k) * _ = _ • (_ * Fq P (ofLex k))
  rcases ofLex k with p | p
  · exact cmb_eop (TP_isParity hP) _ _ (TP_ext hA) (TP_ef hP p) (b_ext hA p) left
  · exact cmb_eop (TP_isParity hP) _ _ (TP_ext hA) (TP_efd hP p) (bH_ext hP hA p) left

lemma Aop_Fd (k : Two L) (left : Bool) : Aop P L A left o * (qsetup hP L σ).Fd k =
    sg o • ((qsetup hP L σ).Fd k * Aop P L A left o) := by
  have h : (qsetup hP L σ).Fd k * Aop P L A left o =
      sg o • (Aop P L A left o * (qsetup hP L σ).Fd k) := by
    show Fdq P (ofLex k) * _ = _ • (_ * Fdq P (ofLex k))
    rcases ofLex k with p | p
    · exact cmb_eop (TP_isParity hP) _ _ (TP_ext hA) (TP_efd hP p) (bH_ext hP hA p) left
    · exact cmb_eop (TP_isParity hP) _ _ (TP_ext hA) (TP_ef hP p) (b_ext hA p) left
  rw [h, smul_smul, sg_sq, one_smul]

lemma Q_Aop (left : Bool) : (qsetup hP L σ).Q * Aop P L A left o =
    sg o • (Aop P L A left o * (qsetup hP L σ).Q) := sp_eop (TP_isParity hP) (TP_ext hA) left

lemma q_ao (left : Bool) : (qsetup hP L σ).q * ao P A left o =
    sg o • (ao P A left o * (qsetup hP L σ).q) := sp_eop ⟨hP.sq⟩ hA left

omit hA hP

lemma ext_kron (X Y : Matrix i i ℂ) (W : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :
    ext (Fin L) X * (Y ⊗ₖ W) = (X * Y) ⊗ₖ W := by
  rw [ext, ← mul_kronecker_mul, Matrix.one_mul]
lemma kron_ext (X Y : Matrix i i ℂ) (W : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :
    (Y ⊗ₖ W) * ext (Fin L) X = (Y * X) ⊗ₖ W := by
  rw [ext, ← mul_kronecker_mul, Matrix.mul_one]

include hP in
lemma Aop_J (A : Matrix i i ℂ) (left o : Bool) : Aop P L A left o * Jq i L = Jq i L * ao P A left o := by
  have h1 : sr (ext (Fin L) A) * Jq i L = Jq i L * sr A := op_ext fun Y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, Jq_vc, sr_vc, sr_vc, Jq_vc, kron_ext]
  unfold Aop ao eop
  split_ifs
  · exact op_ext fun Y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, Jq_vc, sl_vc, sl_vc, Jq_vc, ext_kron]
  · have h2 : sp (TP P L) * Jq i L = Jq i L * sp P := (qsetup hP L 1).Q_J
    rw [tw, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]; rfl
  · exact h1

include hP in
lemma norm_TP : ‖TP P L‖ ≤ 1 := norm_le_one_of_unitary (by rw [TP_herm hP, TP_sq hP])

lemma ext_H (X : Matrix i i ℂ) : (ext (Fin L) X)ᴴ = ext (Fin L) Xᴴ := by
  rw [ext, ext, conjTranspose_kronecker, conjTranspose_one]
lemma ext_T (X : Matrix i i ℂ) : (ext (Fin L) X)ᵀ = ext (Fin L) Xᵀ := by
  rw [ext, ext, ← kroneckerMap_transpose, transpose_one]

lemma norm_T {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : ‖Xᵀ‖ ≤ ‖X‖ := by
  have h : ∀ X : Matrix n n ℂ, ‖X.map star‖ ≤ ‖X‖ := by
    intro X
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have h1 := l2_opNorm_mulVec X (WithLp.toLp 2 fun j => star (v j))
    have h2 : ‖(WithLp.toLp 2 fun j => star (v j) : EuclideanSpace ℂ n)‖ = ‖v‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp
    rw [h2] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [← norm_star (((_ : EuclideanSpace ℂ n) : n → ℂ) k)]
    congr 1
    simp [mulVec, dotProduct, toEuclideanLin]
  have e : Xᵀ = Xᴴ.map star := by ext a b; simp
  rw [e]; exact (h _).trans (l2_opNorm_conjTranspose X).le

include hP in
lemma norm_Aop (hA1 : ‖A‖ ≤ 1) (left o : Bool) : ‖Aop P L A left o‖ ≤ 1 := by
  have hr : ‖sr (ext (Fin L) A)‖ ≤ 1 :=
    (norm_sr_le _).trans ((norm_T _).trans ((norm_ext_le A).trans hA1))
  unfold Aop eop
  split_ifs
  · exact (norm_sl_le _).trans ((norm_ext_le A).trans hA1)
  · refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul (norm_sp_le (TP_isParity hP) (TP_herm hP)) hr (norm_nonneg _)
      zero_le_one).trans (one_mul 1).le
  · exact hr

end ImpurityComplexity.Quench
