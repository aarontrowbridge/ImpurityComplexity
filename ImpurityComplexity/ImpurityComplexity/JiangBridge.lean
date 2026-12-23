import ImpurityComplexity.JiangKrylov
import ImpurityComplexity.JiangDepthModel

/-! # The bandwise Krylov form as a depth model

The Krylov form of a number-conserving impurity model (`JiangKrylov`) satisfies the hypotheses
`DepthModel` of the compression lemma (`JiangDepthModel`). The residual bath is the set of modes
of Krylov depth at least one, written in quasi-particle form; the enlarged impurity, the dark modes
and the normal-ordering constant form the part `Kop`. The main results are `hamStd_split`
(Eq. (3.15) of Jiang et al.), `KrylovForm.depthModel`, `depthModel_ham`, `depthModel_kappa` and
`exists_depthModel`.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Exchange
open scoped InnerProductSpace ComplexConjugate Kronecker Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ}

section Modes

/-- A model whose bath has the signs `s`. -/
def sgnModel (s : Fin L → Bool) : DiscreteModel m L := ⟨0, fun p => if s p then 1 else -1, 0⟩

lemma cs_eq_c (s : Fin L → Bool) (k : Fin L) : cs s k = (sgnModel (m := m) s).c k := by
  simp only [cs, DiscreteModel.c, DiscreteModel.c₀, sgnModel]
  by_cases h : s k <;> simp [h, show ¬ (1 : ℝ) < 0 by norm_num]

lemma cs_anti (s : Fin L → Bool) (k l : Fin L) :
    cs (m := m) s k * cs s l = -(cs s l * cs s k) := by
  rw [cs_eq_c, cs_eq_c]; exact c_anti _ k l

lemma cs_car (s : Fin L → Bool) (k l : Fin L) :
    (cs (m := m) s k)ᴴ * cs s l + cs s l * (cs s k)ᴴ = if k = l then 1 else 0 := by
  rw [cs_eq_c, cs_eq_c]; exact c_car _ k l

lemma cs_carH {s : Fin L → Bool} {k l : Fin L} (h : k ≠ l) :
    cs (m := m) s l * (cs s k)ᴴ = -((cs s k)ᴴ * cs s l) := by
  have := cs_car (m := m) s k l
  rw [if_neg h] at this
  exact eq_neg_of_add_eq_zero_right this

lemma imp_neg (X : IOp m) : (imp (-X) : Op m L) = -imp X := by rw [imp, imp, neg_kron]

lemma cs_d (s : Fin L → Bool) (k : Fin L) (α : Fin m) :
    cs s k * d α = -(d α * cs (m := m) s k) := by
  rw [cs_eq_c, d, c_imp, parHom_imp, parity_jw, imp_neg, Matrix.neg_mul]

lemma csH_d (s : Fin L → Bool) (k : Fin L) (α : Fin m) :
    (cs s k)ᴴ * d α = -(d α * (cs (m := m) s k)ᴴ) := by
  rw [cs_eq_c, d, cH_imp, parHom_imp, parity_jw, imp_neg, Matrix.neg_mul]

lemma cs_imp {X : IOp m} (hX : parity (Fin m) * X = X * parity (Fin m)) (s : Fin L → Bool)
    (k : Fin L) : cs s k * imp X = imp X * cs (m := m) s k := by
  rw [cs_eq_c, c_imp, parHom_imp, hX, Matrix.mul_assoc, parity_sq, Matrix.mul_one]

lemma csH_imp {X : IOp m} (hX : parity (Fin m) * X = X * parity (Fin m)) (s : Fin L → Bool)
    (k : Fin L) : (cs s k)ᴴ * imp X = imp X * (cs (m := m) s k)ᴴ := by
  rw [cs_eq_c, cH_imp, parHom_imp, hX, Matrix.mul_assoc, parity_sq, Matrix.mul_one]

lemma cs_true (s : Fin L → Bool) (k : Fin L) :
    cs (m := m) (fun _ => true) k = if s k then cs s k else (cs s k)ᴴ := by
  unfold cs
  by_cases h : s k <;> simp [h, conjTranspose_kronecker, parity_conj]

/-- `X` anticommutes with `Z`. -/
def Anti (X Z : Op m L) : Prop := X * Z = -(Z * X)

lemma Anti.mul_comm {X Y Z : Op m L} (hX : Anti X Z) (hY : Anti Y Z) : Commute (X * Y) Z := by
  unfold Commute SemiconjBy
  rw [Matrix.mul_assoc, hY, Matrix.mul_neg, ← Matrix.mul_assoc, hX, Matrix.neg_mul, neg_neg,
    Matrix.mul_assoc]

lemma Anti.conj {X Z : Op m L} (h : Anti X Zᴴ) : Anti Xᴴ Z := by
  have := congrArg conjTranspose h
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_neg] at this
  unfold Anti
  rw [this, neg_neg]

lemma Anti.smul {X Z : Op m L} (h : Anti X Z) (c : ℂ) : Anti (c • X) Z := by
  unfold Anti at *
  rw [Matrix.smul_mul, h, Matrix.mul_smul, smul_neg]

lemma Anti.neg {X Z : Op m L} (h : Anti X Z) : Anti (-X) Z := by
  unfold Anti at *
  rw [Matrix.neg_mul, h, Matrix.mul_neg]

lemma Anti.sum {ι : Type*} (t : Finset ι) {X : ι → Op m L} {Z : Op m L}
    (h : ∀ i ∈ t, Anti (X i) Z) : Anti (∑ i ∈ t, X i) Z := by
  unfold Anti at *
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl h

lemma Anti.zero (Z : Op m L) : Anti 0 Z := by simp [Anti]

lemma Anti.symm {X Z : Op m L} (h : Anti X Z) : Anti Z X := by
  unfold Anti at *
  rw [h, neg_neg]

end Modes

/-- The quasi-particle annihilator of mode `k` in the standard frame. -/
noncomputable def qa (k : Fin L) : Op m L := cs (fun _ => true) k

lemma Anti.conj' {X Z : Op m L} (h : Anti X Z) : Anti Xᴴ Zᴴ :=
  Anti.conj (by rwa [conjTranspose_conjTranspose])

lemma qa_d (k : Fin L) (α : Fin m) : Anti (d α) (qa (m := m) k) :=
  Anti.symm (cs_d _ k α)

lemma qaH_d (k : Fin L) (α : Fin m) : Anti (d α) (qa (m := m) k)ᴴ :=
  Anti.symm (csH_d _ k α)

namespace KrylovForm

variable {D : DiscreteModel m L} {ω : ℝ} (K : KrylovForm D ω)

/-- The residual bath: the modes of depth at least one. -/
def resid : Finset (Fin L) := Finset.univ.filter (1 ≤ K.depth ·)

/-- The modes kept with the impurity: depth zero, that is the enlarged impurity and the dark
    modes. -/
def nonres : Finset (Fin L) := Finset.univ.filter (K.depth · = 0)

/-- The standard mode `k` of the rotated model. -/
noncomputable abbrev sc (k : Fin L) : Op m L := cs K.sgn k

lemma qa_eq (k : Fin L) : qa (m := m) k = if K.sgn k then K.sc k else (K.sc k)ᴴ := cs_true _ k

lemma ne_of_mem {i k : Fin L} (hi : i ∈ K.resid) (hk : k ∈ K.nonres) : k ≠ i := by
  rintro rfl
  simp only [resid, nonres, Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
  omega

lemma sc_qa {k i : Fin L} (h : k ≠ i) : Anti (K.sc (m := m) k) (qa i) := by
  unfold Anti
  rw [K.qa_eq i]
  split_ifs
  · exact cs_anti _ k i
  · exact cs_carH h.symm

lemma sc_qaH {k i : Fin L} (h : k ≠ i) : Anti (K.sc (m := m) k) (qa i)ᴴ := by
  unfold Anti
  rw [K.qa_eq i]
  split_ifs
  · exact cs_carH h.symm
  · rw [conjTranspose_conjTranspose]; exact cs_anti _ k i

lemma scH_qa {k i : Fin L} (h : k ≠ i) : Anti (K.sc (m := m) k)ᴴ (qa i) := (K.sc_qaH h).conj

lemma scH_qaH {k i : Fin L} (h : k ≠ i) : Anti (K.sc (m := m) k)ᴴ (qa i)ᴴ := (K.sc_qa h).conj'

/-- The coupling of a residual mode to the modes kept with the impurity. -/
noncomputable def Xop (i : Fin L) : Op m L :=
  if K.sgn i then ∑ k ∈ K.nonres, bathMat D K.u i k • K.sc k
  else -∑ k ∈ K.nonres, bathMat D K.u k i • (K.sc k)ᴴ

/-- The hybridization operator `Σ_k V_αk c_k` in the standard modes. -/
noncomputable def Wop (α : Fin m) : Op m L := ∑ k, hybMat D K.u α k • K.sc k

/-- The constant from normal ordering the hole-like residual modes. -/
noncomputable def cst : ℂ :=
  ∑ j ∈ K.resid.filter (fun j => K.sgn j = false), bathMat D K.u j j

/-- The enlarged-impurity part: impurity, hybridization, the bath on the modes of depth zero, and
    the constant. -/
noncomputable def Kop : Op m L :=
  imp D.Himp + ∑ α, ((d α)ᴴ * K.Wop α + (K.Wop α)ᴴ * d α) +
    ∑ j ∈ K.nonres, ∑ k ∈ K.nonres, bathMat D K.u j k • ((K.sc j)ᴴ * K.sc k) + K.cst • 1

/-- The residual bath term `Σ_{ij} Q_ij a_i† a_j`. -/
noncomputable def bathR : Op m L :=
  ∑ i ∈ K.resid, ∑ j ∈ K.resid, K.qmat i j • ((qa i)ᴴ * qa j)

/-- The coupling of the residual bath to the enlarged impurity. -/
noncomputable def hybR : Op m L := ∑ i ∈ K.resid, ((qa i)ᴴ * K.Xop i + (K.Xop i)ᴴ * qa i)

lemma sum_split {M : Type*} [AddCommMonoid M] (F : Fin L → M) :
    ∑ k, F k = ∑ k ∈ K.resid, F k + ∑ k ∈ K.nonres, F k := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (1 ≤ K.depth ·)]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
  omega

lemma qmat_sgn {j k : Fin L} (h : K.sgn j ≠ K.sgn k) : K.qmat j k = 0 := by
  unfold qmat
  split_ifs
  · exact K.bathMat_sgn h
  · rw [K.bathMat_sgn (Ne.symm h), neg_zero]

lemma pair (j k : Fin L) :
    bathMat D K.u j k • ((K.sc (m := m) j)ᴴ * K.sc k) =
      (if K.sgn j then K.qmat j k • ((qa j)ᴴ * qa k) else K.qmat k j • ((qa k)ᴴ * qa j)) +
        (if j = k ∧ K.sgn j = false then bathMat D K.u j j • (1 : Op m L) else 0) := by
  rw [K.qa_eq j, K.qa_eq k]
  by_cases hj : K.sgn j <;> by_cases hk : K.sgn k
  · simp [hj, hk, qmat]
  · have h0 := K.bathMat_sgn (j := j) (k := k) (by simp [hj, hk])
    have h1 : j ≠ k := fun h => by subst h; simp_all
    simp [hj, hk, qmat, h0, h1]
  · have h0 := K.bathMat_sgn (j := k) (k := j) (by simp [hj, hk])
    have h0' := K.bathMat_sgn (j := j) (k := k) (by simp [hj, hk])
    have h1 : j ≠ k := fun h => by subst h; simp_all
    simp [hj, hk, qmat, h0, h0', h1]
  · have hc := cs_car (m := m) K.sgn j k
    simp only [hj, hk, qmat, if_false, conjTranspose_conjTranspose, Bool.false_eq_true]
    have e : (K.sc (m := m) j)ᴴ * K.sc k = (if j = k then 1 else 0) - K.sc k * (K.sc j)ᴴ :=
      eq_sub_of_add_eq hc
    rw [e]
    by_cases hjk : j = k
    · subst hjk; simp [smul_sub, sub_eq_add_neg, add_comm]
    · simp [hjk, smul_sub, sub_eq_add_neg]

lemma bathR_eq : ∑ j ∈ K.resid, ∑ k ∈ K.resid,
    (if K.sgn j then K.qmat j k • ((qa (m := m) j)ᴴ * qa k) else K.qmat k j • ((qa k)ᴴ * qa j)) =
      K.bathR := by
  have e : ∀ j k, (if K.sgn j then K.qmat j k • ((qa (m := m) j)ᴴ * qa k)
      else K.qmat k j • ((qa k)ᴴ * qa j)) =
      (if K.sgn j then K.qmat j k • ((qa (m := m) j)ᴴ * qa k) else 0) +
        (if K.sgn j then 0 else K.qmat k j • ((qa k)ᴴ * qa j)) := fun j k => by
    split_ifs <;> simp
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm
      (f := fun j k => if K.sgn j then 0 else K.qmat k j • ((qa (m := m) k)ᴴ * qa j)),
    ← Finset.sum_add_distrib, bathR]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : K.sgn j = K.sgn k
  · rw [← h]; split_ifs <;> simp
  · rw [K.qmat_sgn h]; split_ifs <;> simp

lemma cst_eq : ∑ j ∈ K.resid, ∑ k ∈ K.resid,
    (if j = k ∧ K.sgn j = false then bathMat D K.u j j • (1 : Op m L) else 0) = K.cst • 1 := by
  rw [cst, Finset.sum_smul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hP : K.sgn j = false
  · simp only [hP, and_true, if_true]
    rw [Finset.sum_ite_eq, if_pos hj]
  · simp [hP]

lemma cross (i : Fin L) (hi : i ∈ K.resid) :
    (qa (m := m) i)ᴴ * K.Xop i + (K.Xop i)ᴴ * qa i =
      ∑ k ∈ K.nonres, (bathMat D K.u i k • ((K.sc i)ᴴ * K.sc k) +
        bathMat D K.u k i • ((K.sc k)ᴴ * K.sc i)) := by
  rw [Finset.sum_add_distrib, K.qa_eq i, Xop]
  have hst : ∀ k, star (bathMat D K.u i k) = bathMat D K.u k i := fun k => bathMat_star _ k i
  have hst' : ∀ k, star (bathMat D K.u k i) = bathMat D K.u i k := fun k => bathMat_star _ i k
  by_cases hs : K.sgn i
  · simp only [hs, if_true, conjTranspose_sum, conjTranspose_smul, hst, Finset.mul_sum,
      Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  · simp only [hs, Bool.false_eq_true, if_false, conjTranspose_conjTranspose, conjTranspose_neg,
      conjTranspose_sum, conjTranspose_smul, hst', Finset.mul_sum, Finset.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, ← Finset.sum_neg_distrib]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [cs_carH (K.ne_of_mem hi hk).symm, smul_neg, neg_neg]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [cs_carH (K.ne_of_mem hi hk), smul_neg, neg_neg]

/-- **The Hamiltonian in bandwise Krylov form**, Eq. (3.15) of Jiang et al.: the rotated model is
    the enlarged-impurity part, the residual bath and their coupling. -/
theorem hamStd_split :
    hamStd D.Himp (hybMat D K.u) (bathMat D K.u) K.sgn = K.Kop (m := m) + K.bathR + K.hybR := by
  set f : Fin L → Fin L → Op m L := fun j k => bathMat D K.u j k • ((K.sc j)ᴴ * K.sc k)
  have h1 : ∑ j, ∑ k, f j k = ∑ j ∈ K.nonres, ∑ k ∈ K.nonres, f j k +
      ∑ j ∈ K.resid, ∑ k ∈ K.resid, f j k +
        ∑ i ∈ K.resid, ∑ k ∈ K.nonres, (f i k + f k i) := by
    simp only [Finset.sum_add_distrib]
    rw [K.sum_split]
    simp only [K.sum_split (f _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (s := K.nonres) (t := K.resid)]
    abel
  have h2 : ∑ j ∈ K.resid, ∑ k ∈ K.resid, f j k = K.bathR + K.cst • 1 := by
    simp only [f, K.pair, Finset.sum_add_distrib, K.bathR_eq, K.cst_eq]
  have h3 : ∑ i ∈ K.resid, ∑ k ∈ K.nonres, (f i k + f k i) = K.hybR :=
    Finset.sum_congr rfl fun i hi => (K.cross i hi).symm
  have e : hamStd D.Himp (hybMat D K.u) (bathMat D K.u) K.sgn =
      imp D.Himp + ∑ α, ((d α)ᴴ * K.Wop α + (K.Wop α)ᴴ * d α) + ∑ j, ∑ k, f j k := rfl
  rw [e, h1, h2, h3, Kop]
  abel

lemma Kop_herm (hH : D.Himp.IsHermitian) : (K.Kop (m := m)).IsHermitian := by
  unfold Kop
  refine ((IsHermitian.add ?_ ?_).add ?_).add ?_
  · unfold IsHermitian; rw [imp_conj, hH.eq]
  · unfold IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, add_comm]
  · unfold IsHermitian
    simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_conjTranspose]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [bathMat_star]
  · unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_one, cst, star_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => bathMat_star _ j j

lemma hyb_res {α : Fin m} {i : Fin L} (hi : i ∈ K.resid) : hybMat D K.u α i = 0 := by
  by_contra h
  have h0 : K.depth i = 0 := by simp [depth, K.hyb α i h]
  simp only [resid, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega

lemma Wop_anti {α : Fin m} {i : Fin L} (hi : i ∈ K.resid) :
    Anti (K.Wop α) (qa i) ∧ Anti (K.Wop α) (qa i)ᴴ := by
  constructor <;> refine Anti.sum _ fun k _ => ?_ <;> by_cases hk : k = i
  · rw [hk, K.hyb_res hi, zero_smul]; exact Anti.zero _
  · exact (K.sc_qa hk).smul _
  · rw [hk, K.hyb_res hi, zero_smul]; exact Anti.zero _
  · exact (K.sc_qaH hk).smul _

lemma Kop_comm (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)) {i : Fin L}
    (hi : i ∈ K.resid) : Commute (K.Kop (m := m)) (qa i) := by
  unfold Kop
  refine ((Commute.add_left ?_ ?_).add_left ?_).add_left ?_
  · exact (cs_imp hpar _ i).symm
  · refine Commute.sum_left _ _ _ fun α _ => Commute.add_left ?_ ?_
    · exact Anti.mul_comm (qaH_d i α).conj (K.Wop_anti hi).1
    · exact Anti.mul_comm (K.Wop_anti hi).2.conj (qa_d i α)
  · refine Commute.sum_left _ _ _ fun j hj => Commute.sum_left _ _ _ fun k hk => ?_
    exact (Anti.mul_comm (K.scH_qa (K.ne_of_mem hi hj)) (K.sc_qa (K.ne_of_mem hi hk))).smul_left _
  · exact (Commute.one_left _).smul_left _

lemma Xop_anti {i j : Fin L} (hj : j ∈ K.resid) :
    Anti (K.Xop (m := m) i) (qa j) ∧ Anti (K.Xop (m := m) i) (qa j)ᴴ := by
  unfold Xop
  split_ifs
  · exact ⟨Anti.sum _ fun k hk => (K.sc_qa (K.ne_of_mem hj hk)).smul _,
      Anti.sum _ fun k hk => (K.sc_qaH (K.ne_of_mem hj hk)).smul _⟩
  · exact ⟨(Anti.sum _ fun k hk => (K.scH_qa (K.ne_of_mem hj hk)).smul _).neg,
      (Anti.sum _ fun k hk => (K.scH_qaH (K.ne_of_mem hj hk)).smul _).neg⟩

lemma Xop_depth {i : Fin L} (hi : i ∈ K.resid) (h : K.depth i ≠ 1) : K.Xop (m := m) i = 0 := by
  have h2 : 2 ≤ K.depth i := by
    simp only [resid, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  have hz : ∀ k ∈ K.nonres, bathMat D K.u i k = 0 ∧ bathMat D K.u k i = 0 := fun k hk => by
    simp only [nonres, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have h1 := K.depth_one h2 hk
    refine ⟨h1, ?_⟩
    rw [← bathMat_star, h1, star_zero]
  unfold Xop
  split_ifs
  · exact Finset.sum_eq_zero fun k hk => by rw [(hz k hk).1, zero_smul]
  · rw [Finset.sum_eq_zero fun k hk => by rw [(hz k hk).2, zero_smul], neg_zero]

lemma B_car (q : Fin L → ℂ) :
    (∑ k, q k • K.sc (m := m) k)ᴴ * (∑ k, q k • K.sc k) +
      (∑ k, q k • K.sc k) * (∑ k, q k • K.sc k)ᴴ = ((∑ k, ‖q k‖ ^ 2 : ℝ) : ℂ) • 1 := by
  simp only [conjTranspose_sum, conjTranspose_smul, Finset.sum_mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have e : ∀ k j, (q j * star (q k)) • ((K.sc (m := m) k)ᴴ * K.sc j) +
      (star (q k) * q j) • (K.sc j * (K.sc k)ᴴ) =
      (star (q k) * q j) • (if k = j then 1 else 0) := fun k j => by
    rw [mul_comm (q j), ← smul_add, cs_car]
  simp only [← Finset.sum_add_distrib, e, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Complex.star_def, RCLike.conj_mul]
  norm_cast

lemma Xop_le (i : Fin L) :
    (((∑ k ∈ K.nonres, ‖bathMat D K.u i k‖ ^ 2 : ℝ) : ℂ) • (1 : Op m L) -
      (K.Xop i)ᴴ * K.Xop i).PosSemidef := by
  set q : Fin L → ℂ := fun k => if k ∈ K.nonres then bathMat D K.u i k else 0
  set B : Op m L := ∑ k, q k • K.sc k
  have hq : ∑ k ∈ K.nonres, ‖bathMat D K.u i k‖ ^ 2 = ∑ k, ‖q k‖ ^ 2 := by
    rw [← Finset.univ_inter K.nonres, ← Finset.sum_ite_mem]
    exact Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ K.nonres <;> simp [q, hk]
  have hB : B = ∑ k ∈ K.nonres, bathMat D K.u i k • K.sc k := by
    rw [← Finset.univ_inter K.nonres, ← Finset.sum_ite_mem]
    exact Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ K.nonres <;> simp [q, hk]
  have hBH : Bᴴ = ∑ k ∈ K.nonres, bathMat D K.u k i • (K.sc k)ᴴ := by
    rw [hB, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [conjTranspose_smul, bathMat_star]
  have hc := K.B_car (m := m) q
  rw [hq]
  unfold Xop
  split_ifs
  · rw [← hB, ← hc, add_sub_cancel_left]
    exact posSemidef_self_mul_conjTranspose B
  · rw [← hBH, conjTranspose_neg, conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, ← hc, add_sub_cancel_right]
    exact posSemidef_conjTranspose_mul_self B

/-- The residual modes as a type. -/
abbrev Res := {k : Fin L // 1 ≤ K.depth k}

/-- Extension by zero from the residual modes. -/
noncomputable def ext (v : K.Res → ℂ) : Fin L → ℂ :=
  fun k => if h : 1 ≤ K.depth k then v ⟨k, h⟩ else 0

lemma ext_val (v : K.Res → ℂ) (i : K.Res) : K.ext v i.1 = v i := by simp [ext, i.2]

lemma ext_zero (v : K.Res → ℂ) {k : Fin L} (h : ¬ 1 ≤ K.depth k) : K.ext v k = 0 := by
  simp [ext, h]

lemma sum_res {M : Type*} [AddCommMonoid M] (F : Fin L → M) (hF : ∀ k, ¬ 1 ≤ K.depth k → F k = 0) :
    ∑ i : K.Res, F i.1 = ∑ k, F k := by
  rw [← Finset.sum_subtype (Finset.univ.filter (1 ≤ K.depth ·)) (by simp) F,
    Finset.sum_filter_of_ne fun k _ hk => by by_contra h; exact hk (hF k h)]

lemma sum_res' {M : Type*} [AddCommMonoid M] (F : Fin L → M) :
    ∑ i : K.Res, F i.1 = ∑ i ∈ K.resid, F i :=
  (Finset.sum_subtype K.resid (by simp [resid]) F).symm

lemma norm_ext (v : K.Res → ℂ) : ∑ i, ‖v i‖ ^ 2 = ∑ k, ‖K.ext v k‖ ^ 2 := by
  rw [← K.sum_res _ fun k h => by rw [K.ext_zero v h, norm_zero, sq, mul_zero]]
  simp only [ext_val]

lemma form_ext (P : Matrix (Fin L) (Fin L) ℂ) (y v : K.Res → ℂ) :
    star y ⬝ᵥ (P.submatrix Subtype.val Subtype.val *ᵥ v) = star (K.ext y) ⬝ᵥ (P *ᵥ K.ext v) := by
  simp only [dotProduct, mulVec, Pi.star_apply, submatrix_apply]
  rw [← K.sum_res _ fun k h => by rw [K.ext_zero y h, star_zero, zero_mul]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K.ext_val, ← K.sum_res _ fun k h => by rw [K.ext_zero v h, mul_zero]]
  simp only [ext_val]

/-- The level of a mode, `0` for the soft modes. -/
def lev (k : Fin L) : ℕ := ((K.band k).2).getD 0

lemma band_res {k : Fin L} (hk : 1 ≤ K.depth k) : (K.band k).2 = some (K.lev k) := by
  cases h : (K.band k).2 with
  | none =>
    rcases K.soft k h with h1 | h1 <;> simp [depth, h1] at hk
  | some l => simp [lev, h]

lemma lev_le (hω : 0 < ω) {J : ℝ} (hJ : ∀ p, |D.ε p| ≤ J) (i : K.Res) : K.lev i ≤ nlev ω J :=
  K.level_le_nlev hω hJ (K.band_res i.2)

lemma qmat_band {j k : Fin L} (h : K.band j ≠ K.band k) : K.qmat j k = 0 := by
  unfold qmat
  split_ifs
  · exact K.bathMat_eq_zero h
  · rw [K.bathMat_eq_zero (Ne.symm h), neg_zero]

lemma E_norm {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J) :
    ‖K.qmat.submatrix (Subtype.val : K.Res → Fin L) (Subtype.val : K.Res → Fin L)‖ ≤ J := by
  set E := K.qmat.submatrix (Subtype.val : K.Res → Fin L) (Subtype.val : K.Res → Fin L)
  have key : ∀ x : K.Res → ℂ, ‖(WithLp.toLp 2 (E *ᵥ x) : EuclideanSpace ℂ K.Res)‖ ≤
      J * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ K.Res)‖ := by
    intro x
    set y := E *ᵥ x
    have h1 := K.form_qmat_le_J hJ0 hJ (K.ext y) (K.ext x)
    rw [← K.form_ext, ← K.norm_ext, ← K.norm_ext] at h1
    have hn : ∀ z : K.Res → ℂ, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ K.Res)‖ =
        √(∑ i, ‖z i‖ ^ 2) := fun z => by rw [EuclideanSpace.norm_eq]
    have hyy : (star y ⬝ᵥ y).re = ‖(WithLp.toLp 2 y : EuclideanSpace ℂ K.Res)‖ ^ 2 := by
      rw [hn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, RCLike.conj_mul]
      norm_cast
    rw [← hn, ← hn] at h1
    have h2 : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ K.Res)‖ ^ 2 ≤
        J * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ K.Res)‖ *
          ‖(WithLp.toLp 2 x : EuclideanSpace ℂ K.Res)‖ := by
      rw [← hyy]; exact (Complex.re_le_norm _).trans h1
    rcases (norm_nonneg (WithLp.toLp 2 y : EuclideanSpace ℂ K.Res)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ hJ0 fun v => ?_
  simpa [toEuclideanLin, toLpLin_apply] using key (WithLp.ofLp v)

lemma sum_res₂ (G : Fin L → Fin L → ℂ)
    (hG : ∀ k l, (¬ 1 ≤ K.depth k ∨ ¬ 1 ≤ K.depth l) → G k l = 0) :
    ∑ i : K.Res, ∑ j : K.Res, G i j = ∑ k, ∑ l, G k l := by
  rw [← K.sum_res (fun k => ∑ l, G k l)
    (fun k hk => Finset.sum_eq_zero fun l _ => hG k l (Or.inl hk))]
  exact Finset.sum_congr rfl fun i _ => K.sum_res (G i.1) (fun l hl => hG i.1 l (Or.inr hl))

lemma pos_res (hω : 0 < ω) (h : ℕ → ℝ) (hh : ∀ d, |h (d + 1) - h d| ≤ 1) (ℓ : ℕ)
    (v : K.Res → ℂ) (hv : ∀ i : K.Res, K.lev i ≠ ℓ → v i = 0) :
    2 ^ ℓ * ω / 2 * ∑ i, ‖v i‖ ^ 2 ≤
      (∑ i : K.Res, ∑ j : K.Res, star (v i) * ((Real.exp (h (K.depth i) / 4) *
        Real.exp (-(h (K.depth j) / 4)) : ℝ) * K.qmat i j) * v j).re := by
  have hx : ∀ k, (K.band k).2 ≠ some ℓ → K.ext v k = 0 := fun k hk => by
    by_cases h1 : 1 ≤ K.depth k
    · rw [K.ext_val v ⟨k, h1⟩]
      exact hv _ fun h2 => hk (by rw [K.band_res h1, ← h2])
    · exact K.ext_zero v h1
  have hpos := K.pos hω ℓ hh (t := -(1 / 4)) (by rw [abs_neg, abs_of_pos (by norm_num)]) hx
  rw [← K.norm_ext] at hpos
  refine hpos.trans (le_of_eq (congrArg Complex.re ?_))
  set G : Fin L → Fin L → ℂ := fun k l => star (K.ext v k) *
    ((Real.exp (-(1 / 4) * (h (K.depth l) - h (K.depth k))) : ℂ) * K.qmat k l * K.ext v l)
  have e1 : star (K.ext v) ⬝ᵥ
      ((wexp K.depth h (-(-(1 / 4))) * K.qmat * wexp K.depth h (-(1 / 4))) *ᵥ K.ext v) =
        ∑ k, ∑ l, G k l := by
    simp only [dotProduct, mulVec, wexp_mul_apply, Pi.star_apply, Finset.mul_sum, G]
  rw [e1, ← K.sum_res₂ G fun k l hkl => by
    rcases hkl with hk | hl
    · simp [G, K.ext_zero v hk]
    · simp [G, K.ext_zero v hl]]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [G, K.ext_val]
  have : Real.exp (h (K.depth i) / 4) * Real.exp (-(h (K.depth j) / 4)) =
      Real.exp (-(1 / 4) * (h (K.depth j) - h (K.depth i))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

lemma xi_eq (ℓ : ℕ) : ∑ i ∈ Finset.univ.filter (fun i : K.Res => K.lev i = ℓ),
    ∑ k ∈ K.nonres, ‖bathMat D K.u i k‖ ^ 2 = K.xi ℓ := by
  rw [Finset.sum_filter, xi, Finset.sum_filter]
  rw [← K.sum_res (fun k => if (K.band k).2 = some ℓ ∧ 1 ≤ K.depth k then
    ∑ j ∈ Finset.univ.filter (fun j => K.depth j = 0), ‖bathMat D K.u k j‖ ^ 2 else 0)
    (fun k hk => if_neg fun h => hk h.2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [K.band_res i.2, Option.some_inj, i.2, and_true]
  rfl

/-- The residual-bath modes occupied in a basis state. -/
def occ (x : Occ m L) : Finset K.Res := Finset.univ.filter fun i => i.1 ∈ x.2

lemma num (i : K.Res) :
    (qa (m := m) i.1)ᴴ * qa i.1 = diagonal fun x => if i ∈ K.occ x then 1 else 0 := by
  rw [qa, cs, conjTranspose_kronecker, parity_conj, ← mul_kronecker_mul, parity_sq]
  simp only [if_true]
  rw [jw_number]
  ext ⟨S, T⟩ ⟨S', T'⟩
  simp only [kroneckerMap_apply, one_apply, diagonal_apply, occ, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  by_cases h1 : S = S' <;> by_cases h2 : T = T'
  · subst h1 h2; simp
  all_goals simp [h1, h2]

lemma fiber (R : Finset K.Res) :
    (Finset.univ.filter (K.occ (m := m) · = R)).card ≤ 2 ^ (m + K.nonres.card) := by
  rw [pow_add]
  have hT : ((Finset.univ : Finset (Finset (Fin m))) ×ˢ K.nonres.powerset).card =
      2 ^ m * 2 ^ K.nonres.card := by
    rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  rw [← hT]
  refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2 ∩ K.nonres)) (fun x _ => ?_) ?_
  · simp [Finset.mem_product, Finset.mem_powerset, Finset.inter_subset_right]
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hx hy
    simp only [Prod.mk.injEq] at hxy
    refine Prod.ext hxy.1 (Finset.ext fun k => ?_)
    by_cases hk : k ∈ K.nonres
    · have := congrArg (k ∈ ·) hxy.2
      simpa [hk] using this
    · have hk' : 1 ≤ K.depth k := by
        simp only [nonres, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        omega
      have e1 : (⟨k, hk'⟩ : K.Res) ∈ K.occ x ↔ (⟨k, hk'⟩ : K.Res) ∈ K.occ y := by rw [hx, hy]
      simpa [occ] using e1

lemma mem_resid (i : K.Res) : i.1 ∈ K.resid := by simpa [resid] using i.2

lemma real_smul_one (r : ℝ) : r • (1 : Op m L) = (r : ℂ) • 1 := by
  ext a b; simp [Matrix.smul_apply]

/-- **The Krylov form as a depth model.** For `0 < ω`, bath energies bounded by `J`, and an
    impurity Hamiltonian that is Hermitian and even, the residual bath of the Krylov form (the modes
    of depth at least one) with the quasi-particle bath matrix, the enlarged-impurity part `Kop` and
    the couplings `Xop` satisfy the hypotheses `DepthModel` of the compression lemma, with
    `L = ⌈log₂ (J / ω)⌉` levels. -/
noncomputable def depthModel (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J)
    (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)) :
    DepthModel (Occ m L) K.Res where
  L := nlev ω J
  band i := ⟨K.lev i, Nat.lt_succ_of_le (K.lev_le hω hJ i)⟩
  depth i := K.depth i
  one_le_depth i := i.2
  a i := qa i.1
  anti i j := cs_anti _ _ _
  car i j := by rw [qa, qa, cs_car]; simp [Subtype.ext_iff]
  ω := ω
  ω_pos := hω
  J := J
  E := K.qmat.submatrix Subtype.val Subtype.val
  E_herm := K.qmat_herm.submatrix _
  E_band i j h := K.qmat_band fun hb => h (Fin.ext (by
    have := congrArg Prod.snd hb
    rw [K.band_res i.2, K.band_res j.2] at this
    exact Option.some_inj.mp this))
  E_norm := K.E_norm hJ0 hJ
  pos h _ hh ℓ v hv := K.pos_res hω h hh ℓ v fun i hi => hv i fun h => hi (congrArg Fin.val h)
  K := K.Kop
  K_herm := K.Kop_herm hH
  K_comm i := K.Kop_comm hpar (K.mem_resid i)
  X i := K.Xop i
  X_anti i j := (K.Xop_anti (K.mem_resid j)).1
  X_antiH i j := (K.Xop_anti (K.mem_resid j)).2
  X_depth i h := K.Xop_depth (K.mem_resid i) h
  ξ ℓ := ∑ i ∈ Finset.univ.filter (fun i : K.Res => K.lev i = ℓ),
    ∑ k ∈ K.nonres, ‖bathMat D K.u i k‖ ^ 2
  X_le ℓ := by
    have hF : Finset.univ.filter (fun i : K.Res =>
        (⟨K.lev i, Nat.lt_succ_of_le (K.lev_le hω hJ i)⟩ : Fin (nlev ω J + 1)) = ℓ) =
        Finset.univ.filter (fun i : K.Res => K.lev i = ℓ) :=
      Finset.filter_congr fun i _ => Fin.ext_iff
    rw [hF, real_smul_one, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact posSemidef_sum _ fun i _ => K.Xop_le i.1

variable (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J) (hH : D.Himp.IsHermitian)
  (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))

/-- The depth model is the rotated Hamiltonian. -/
theorem depthModel_H :
    (K.depthModel hω hJ0 hJ hH hpar).H = hamStd D.Himp (hybMat D K.u) (bathMat D K.u) K.sgn := by
  rw [K.hamStd_split]
  have hb : (K.depthModel hω hJ0 hJ hH hpar).bathH = K.bathR := by
    show ∑ i : K.Res, ∑ j : K.Res, K.qmat i.1 j.1 • ((qa (m := m) i.1)ᴴ * qa j.1) = _
    rw [K.sum_res' (fun i => ∑ j : K.Res, K.qmat i j.1 • ((qa (m := m) i)ᴴ * qa j.1))]
    exact Finset.sum_congr rfl fun i _ =>
      K.sum_res' (fun j => K.qmat i j • ((qa (m := m) i)ᴴ * qa j))
  have hy : (K.depthModel hω hJ0 hJ hH hpar).hybH = K.hybR :=
    K.sum_res' (fun i => (qa (m := m) i)ᴴ * K.Xop i + (K.Xop i)ᴴ * qa i)
  rw [DepthModel.H, hb, hy]
  rfl

/-- **The depth model is the Hamiltonian** up to the Fock unitary of the Krylov form. -/
theorem depthModel_ham :
    K.U * (K.depthModel hω hJ0 hJ hH hpar).H * K.Uᴴ = D.Ham := by
  rw [K.depthModel_H, K.ham]

/-- **Eq. (3.17) for the depth model.** `κ ≤ 8 m (L + 1)`. -/
theorem depthModel_kappa :
    (K.depthModel hω hJ0 hJ hH hpar).κ ≤ 8 * m * ((nlev ω J : ℝ) + 1) := by
  have e : (K.depthModel hω hJ0 hJ hH hpar).κ =
      ∑ ℓ ∈ Finset.range (nlev ω J + 1), K.xi ℓ / (2 ^ ℓ * ω) ^ 2 := by
    rw [DepthModel.κ, ← Fin.sum_univ_eq_sum_range (fun ℓ => K.xi ℓ / (2 ^ ℓ * ω) ^ 2)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [DepthModel.ωl, ← K.xi_eq]
    rfl
  rw [e]
  exact K.kappa_le hω _

/-- The Fock basis of the depth model: the enlarged impurity and the dark modes give
    `c = m + #{depth 0}`. -/
noncomputable def depthFrame : (K.depthModel hω hJ0 hJ hH hpar).Frame where
  occ := K.occ
  num i := K.num i
  c := m + K.nonres.card
  fiber := K.fiber

end KrylovForm

/-- **Bridge to the compression lemma.** Every discrete impurity model with bath energies in
    `[-J, J]` and an even Hermitian impurity Hamiltonian has, for every `ω > 0`, a Krylov form
    whose residual bath is a `DepthModel` with `⌈log₂ (J / ω)⌉ + 1` levels and
    `κ ≤ 8 m (L + 1)`, with a Fock frame with `c = m + #{depth 0}`, and with Hamiltonian unitarily
    equivalent to the model's. -/
theorem exists_depthModel (D : DiscreteModel m L) {ω J : ℝ} (hω : 0 < ω) (hJ0 : 0 ≤ J)
    (hJ : ∀ p, |D.ε p| ≤ J) (hH : D.Himp.IsHermitian)
    (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)) :
    ∃ (K : KrylovForm D ω) (M : DepthModel (Occ m L) K.Res) (Φ : M.Frame),
      K.U * M.H * K.Uᴴ = D.Ham ∧ M.L = nlev ω J ∧ M.ω = ω ∧ M.J = J ∧
        M.κ ≤ 8 * m * ((nlev ω J : ℝ) + 1) ∧ Φ.c = m + K.nonres.card := by
  obtain ⟨K⟩ := exists_krylovForm D ω
  exact ⟨K, K.depthModel hω hJ0 hJ hH hpar, K.depthFrame hω hJ0 hJ hH hpar,
    K.depthModel_ham hω hJ0 hJ hH hpar, rfl, rfl, rfl, K.depthModel_kappa hω hJ0 hJ hH hpar, rfl⟩

end ImpurityComplexity.Jiang
