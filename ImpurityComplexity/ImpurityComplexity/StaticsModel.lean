import ImpurityComplexity.BathAlgebra
import ImpurityComplexity.ImpurityCommutator

/-!
# The discrete impurity model as an `ImpurityModel`

For a parity-even impurity Hamiltonian, the discrete model of `FockModel` has the structure
`ImpurityModel`: bath modes `a x = ∑_p x_p c_p` with the canonical anticommutation relations,
impurity operators `X ⊗ 1`, the parity of the impurity, and the one-particle bath Hamiltonian
`diag ε` (`toModel`). Its Hamiltonian is `Ham` (`toModel_H`), and the hybridization vectors have
norms `√(vsq α)`.
-/

namespace ImpurityComplexity.DiscreteModel

set_option linter.unusedSectionVars false

open Matrix Exchange
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

variable {m L : ℕ} (D : DiscreteModel m L)

/-- Operators on the Fock space of the impurity and the bath. -/
abbrev Op (m L : ℕ) := Matrix (Occ m L) (Occ m L) ℂ

/-! ## Bath modes -/

lemma c_conj (p : Fin L) : (D.c p)ᴴ = parity (Fin m) ⊗ₖ (D.c₀ p)ᴴ := by
  rw [c, conjTranspose_kronecker, parity_conj]

lemma c_anti (p q : Fin L) : D.c p * D.c q = -(D.c q * D.c p) := by
  rw [c, c, ← mul_kronecker_mul, ← mul_kronecker_mul, parity_sq]
  rcases eq_or_ne p q with rfl | h
  · rw [c₀_sq, kronecker_zero, neg_zero]
  · rw [D.c₀_anticomm p q h]; ext; simp

lemma c_car (p q : Fin L) :
    (D.c p)ᴴ * D.c q + D.c q * (D.c p)ᴴ = if p = q then (1 : Op m L) else 0 := by
  rw [c_conj, c, ← mul_kronecker_mul, ← mul_kronecker_mul, parity_sq, ← kronecker_add, add_comm,
    D.c₀_car q p]
  by_cases h : p = q
  · rw [ite_eq_left h.symm, ite_eq_left h, one_kronecker_one]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, kronecker_zero]

/-- The bath mode `a x = ∑_p x_p c_p`. -/
noncomputable def ann : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] Op m L where
  toFun x := ∑ p, x p • D.c p
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

lemma ann_apply (x : EuclideanSpace ℂ (Fin L)) : D.ann x = ∑ p, x p • D.c p := rfl

lemma star_ann (x : EuclideanSpace ℂ (Fin L)) : star (D.ann x) = ∑ p, conj (x p) • (D.c p)ᴴ := by
  rw [ann_apply, star_eq_conjTranspose, conjTranspose_sum]
  simp [conjTranspose_smul]

lemma ann_car (x y : EuclideanSpace ℂ (Fin L)) : D.ann x * D.ann y = -(D.ann y * D.ann x) := by
  simp only [ann_apply, Finset.sum_mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, c_anti, smul_neg, mul_comm]

lemma ann_car_star (x y : EuclideanSpace ℂ (Fin L)) :
    star (D.ann x) * D.ann y + D.ann y * star (D.ann x) = (inner ℂ x y : ℂ) • (1 : Op m L) := by
  rw [star_ann, ann_apply, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun q p => y q • D.c q * (conj (x p) • (D.c p)ᴴ)),
    ← Finset.sum_add_distrib]
  have h : ∀ p q, conj (x p) • (D.c p)ᴴ * y q • D.c q + y q • D.c q * conj (x p) • (D.c p)ᴴ =
      if p = q then (conj (x p) * y q) • (1 : Op m L) else 0 := by
    intro p q
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (y q), ← smul_add, c_car]
    split_ifs <;> simp
  simp_rw [← Finset.sum_add_distrib, h, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_smul]
  congr 1
  rw [PiLp.inner_apply]
  simp [mul_comm]

/-! ## Impurity operators and the parity -/

/-- The impurity operators `X ⊗ 1`. -/
def impAlg (m L : ℕ) : Subalgebra ℂ (Op m L) where
  carrier := {Y | ∃ X : IOp m, Y = imp X}
  mul_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨X', rfl⟩
    exact ⟨X * X', (imp_mul X X').symm⟩
  add_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨X', rfl⟩
    exact ⟨X + X', by rw [imp, imp, imp, add_kronecker]⟩
  algebraMap_mem' r := ⟨algebraMap ℂ (IOp m) r, by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, imp, smul_kronecker,
      one_kronecker_one]⟩

/-- The parity of the impurity on the full space. -/
def Pimp (m L : ℕ) : Op m L := parity (Fin m) ⊗ₖ (1 : Matrix (Finset (Fin L)) _ ℂ)

lemma Pimp_sq : Pimp m L * Pimp m L = 1 := by
  rw [Pimp, ← mul_kronecker_mul, parity_sq, Matrix.one_mul, one_kronecker_one]

lemma Pimp_conj : (Pimp m L)ᴴ = Pimp m L := by
  rw [Pimp, conjTranspose_kronecker, parity_conj, conjTranspose_one]

/-- Conjugation by the parity of the impurity. -/
def parHom (m L : ℕ) : Op m L →ₐ[ℂ] Op m L where
  toFun Y := Pimp m L * Y * Pimp m L
  map_one' := by rw [Matrix.mul_one, Pimp_sq]
  map_mul' X Y := by
    rw [show Pimp m L * X * Pimp m L * (Pimp m L * Y * Pimp m L) =
      Pimp m L * X * (Pimp m L * Pimp m L) * Y * Pimp m L by noncomm_ring, Pimp_sq, Matrix.mul_one,
      Matrix.mul_assoc (Pimp m L) X Y]
  map_zero' := by simp
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Pimp_sq]

lemma parHom_apply (Y : Op m L) : parHom m L Y = Pimp m L * Y * Pimp m L := rfl

lemma parHom_imp (X : IOp m) : parHom m L (imp X) = imp (parity (Fin m) * X * parity (Fin m)) := by
  rw [parHom_apply, Pimp, imp, imp, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.one_mul]

lemma norm_Pimp_le : ‖Pimp m L‖ ≤ 1 := norm_le_one_of_unitary (by rw [Pimp_conj, Pimp_sq])

lemma c_imp (p : Fin L) (X : IOp m) : D.c p * imp X = parHom m L (imp X) * D.c p := by
  rw [parHom_imp, c, imp, imp, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, parity_sq, Matrix.mul_one]

lemma cH_imp (p : Fin L) (X : IOp m) : (D.c p)ᴴ * imp X = parHom m L (imp X) * (D.c p)ᴴ := by
  rw [parHom_imp, c_conj, imp, imp, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, parity_sq, Matrix.mul_one]

lemma parity_jw (α : Fin m) : parity (Fin m) * jw α * parity (Fin m) = -jw α := by
  rw [Matrix.mul_assoc, jw_parity, Matrix.mul_neg, ← Matrix.mul_assoc, parity_sq, Matrix.one_mul]

lemma parity_jwH (α : Fin m) : parity (Fin m) * (jw α)ᴴ * parity (Fin m) = -(jw α)ᴴ := by
  have h := congrArg conjTranspose (parity_jw α)
  rwa [conjTranspose_mul, conjTranspose_mul, parity_conj, conjTranspose_neg,
    ← Matrix.mul_assoc] at h

/-! ## The bath Hamiltonian -/

/-- The one-particle bath Hamiltonian `diag ε`. -/
noncomputable def hOne : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin L) where
  toFun x := WithLp.toLp 2 fun p => (D.ε p : ℂ) * x p
  map_add' x y := PiLp.ext fun p => by simp [mul_add]
  map_smul' c x := PiLp.ext fun p => by simp; ring

lemma hOne_apply (x : EuclideanSpace ℂ (Fin L)) (p : Fin L) : D.hOne x p = D.ε p * x p := by
  simp [hOne]

lemma Hbath_c (p : Fin L) : D.Hbath * D.c p - D.c p * D.Hbath = -((D.ε p : ℂ) • D.c p) := by
  have h : ∀ q, (D.c q)ᴴ * D.c q * D.c p - D.c p * ((D.c q)ᴴ * D.c q) =
      if q = p then -D.c p else 0 := by
    intro q
    have h1 := D.c_car q p
    have h2 := D.c_anti q p
    have e : D.c p * (D.c q)ᴴ = (if q = p then 1 else 0) - (D.c q)ᴴ * D.c p := by
      rw [← h1]; abel
    calc (D.c q)ᴴ * D.c q * D.c p - D.c p * ((D.c q)ᴴ * D.c q)
        = (D.c q)ᴴ * (D.c q * D.c p) - D.c p * (D.c q)ᴴ * D.c q := by noncomm_ring
      _ = _ := by
        rw [h2, e]
        split_ifs with hq
        · subst hq; noncomm_ring
        · noncomm_ring
  rw [Hbath, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, smul_neg]

lemma Hbath_conj : D.Hbath ᴴ = D.Hbath := by
  rw [Hbath, conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp

lemma Hbath_imp (X : IOp m) : D.Hbath * imp X = imp X * D.Hbath := by
  rw [Hbath_eq, imp, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one]

/-! ## The model -/

/-- The hybridization vector of channel `α`. -/
def hybV (α : Fin m) : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 (D.V α)

lemma ann_hybV (α : Fin m) : D.ann (D.hybV α) = D.B α := by
  simp [ann_apply, hybV, B]

lemma norm_hybV (α : Fin m) : ‖D.hybV α‖ = √(D.vsq α) := by
  simp [EuclideanSpace.norm_eq, hybV, vsq]

/-- **The discrete model as an `ImpurityModel`**, for an impurity Hamiltonian that commutes with the
    parity. -/
noncomputable def toModel (hev : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)) :
    ImpurityModel (Op m L) (EuclideanSpace ℂ (Fin L)) (Fin m) where
  a := D.ann
  car := D.ann_car
  car_star := D.ann_car_star
  imp := impAlg m L
  par := parHom m L
  par_mem := by
    rintro _ ⟨X, rfl⟩
    exact ⟨_, parHom_imp X⟩
  par_norm O := by
    rw [parHom_apply]
    calc ‖Pimp m L * O * Pimp m L‖ ≤ 1 * ‖O‖ * 1 := by
          refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) norm_Pimp_le
            (norm_nonneg _) (by positivity))
          exact mul_le_mul norm_Pimp_le le_rfl (norm_nonneg _) zero_le_one
      _ = ‖O‖ := by ring
  graded x O := by
    rintro ⟨X, rfl⟩
    rw [ann_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, c_imp]
  graded_star x O := by
    rintro ⟨X, rfl⟩
    rw [star_ann, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, cH_imp]
  d := d
  d_mem α := ⟨jw α, rfl⟩
  d_star_mem α := ⟨(jw α)ᴴ, by rw [star_eq_conjTranspose, d, imp_conj]⟩
  d_norm α := (norm_imp_le (jw α)).trans (norm_jw_le α)
  d_odd α := by
    rw [d, parHom_imp, parity_jw, imp, imp, neg_kron]
  d_star_odd α := by
    rw [star_eq_conjTranspose, d, imp_conj, parHom_imp, parity_jwH, imp, imp, neg_kron]
  Himp := imp D.Himp
  Himp_mem := ⟨D.Himp, rfl⟩
  Himp_even := by
    rw [parHom_imp, hev, Matrix.mul_assoc, parity_sq, Matrix.mul_one]
  hyb := D.hybV
  K := D.Hbath
  h := D.hOne
  K_imp := by
    rintro _ ⟨X, rfl⟩
    exact D.Hbath_imp X
  K_a x := by
    rw [ann_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ann_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Hbath_c, hOne_apply, smul_neg, smul_smul,
      mul_comm]
  K_a_star x := by
    have h : D.Hbath * D.ann x - D.ann x * D.Hbath = -D.ann (D.hOne x) := by
      rw [ann_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ann_apply,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Hbath_c, hOne_apply, smul_neg, smul_smul,
        mul_comm]
    have h2 := congrArg star h
    rw [star_sub, star_mul, star_mul, star_neg, star_eq_conjTranspose D.Hbath, Hbath_conj] at h2
    rw [← neg_sub, h2, neg_neg]

variable {D}
variable {hev : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)}

lemma toModel_H : (D.toModel hev).H = D.Ham := by
  simp only [ImpurityModel.H, ImpurityModel.coupling, toModel, Ham, Hhyb, ann_hybV,
    star_eq_conjTranspose]

lemma toModel_v : ∑ α, ‖(D.toModel hev).hyb α‖ = D.v := by
  simp only [toModel, norm_hybV, v]

lemma toModel_hE {E : ℝ} (hE : ∀ p, |D.ε p| ≤ E) (x : EuclideanSpace ℂ (Fin L)) :
    ‖(D.toModel hev).h x‖ ≤ E * ‖x‖ := by
  have hE0 : ∀ p, 0 ≤ E := fun p => (abs_nonneg _).trans (hE p)
  show ‖D.hOne x‖ ≤ E * ‖x‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  rcases isEmpty_or_nonempty (Fin L) with hL | ⟨⟨p₀⟩⟩
  · simp
  have hE0' := hE0 p₀
  rw [← Real.sqrt_sq hE0', ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
  rw [show (D.hOne x).ofLp p = D.hOne x p from rfl, hOne_apply, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact hE p

lemma toModel_hHi {Λi : ℝ} (h : ‖D.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : IOp m)‖ ≤ Λi / 2) :
    ‖(D.toModel hev).Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : Op m L)‖ ≤ Λi / 2 := by
  have e : (D.toModel hev).Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : Op m L) =
      imp (D.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : IOp m)) := by
    show imp D.Himp - _ = _
    rw [imp, imp, sub_eq_add_neg D.Himp, add_kronecker, neg_kron, smul_kronecker, one_kronecker_one,
      ← sub_eq_add_neg]
  rw [e]
  exact (norm_imp_le _).trans h

end ImpurityComplexity.DiscreteModel
