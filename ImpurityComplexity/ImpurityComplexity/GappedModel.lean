import ImpurityComplexity.FockModel

/-!
# The discrete model has the gapped structure

`DiscreteModel.gapped` builds the `GappedHam` of a discrete impurity model with levels
`Δ ≤ |ε p| ≤ W`, `DiscreteModel.cutoff` the projection onto at least `K` excitations, and
`truncationOf` the space with fewer than `K` excitations.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix GappedHam
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

section Forms

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrices as operators on `ℂⁿ`. -/
noncomputable abbrev op (X : Matrix n n ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  toEuclideanCLM (𝕜 := ℂ) (n := n) X

lemma op_star (X : Matrix n n ℂ) : star (op X) = op Xᴴ := (map_star _ X).symm

lemma form_nonneg {X : Matrix n n ℂ} (h : X.PosSemidef) (ψ : EuclideanSpace ℂ n) :
    0 ≤ (⟪ψ, op X ψ⟫_ℂ).re := by
  have h1 := h.re_dotProduct_nonneg (WithLp.ofLp ψ)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact h1

lemma form_diag (f : n → ℝ) (ψ : EuclideanSpace ℂ n) :
    (⟪ψ, op (diagonal fun x => (f x : ℂ)) ψ⟫_ℂ).re = ∑ x, f x * ‖ψ x‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ofLp_toEuclideanCLM, mulVec_diagonal, Pi.star_apply, mul_assoc, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]

end Forms

namespace DiscreteModel

variable {m L : ℕ} (D : DiscreteModel m L)

/-- Number of bath excitations. -/
def num (m L : ℕ) : Matrix (Occ m L) (Occ m L) ℂ :=
  (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) ⊗ₖ diagonal fun S => (S.card : ℂ)

/-- `Y` adds one excitation. -/
def Raises (Y : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) : Prop :=
  Y * diagonal (fun S => (S.card : ℂ) + 1) = diagonal (fun S => (S.card : ℂ)) * Y

lemma raises_jw (p : Fin L) : Raises (jw p)ᴴ :=
  (jw_diag p _ 1 fun S hS => by rw [Finset.card_insert_of_notMem hS]; push_cast; rfl).symm

lemma Raises.sum {f : Fin L → ℂ} {Y : Fin L → Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ}
    (h : ∀ p, Raises (Y p)) : Raises (∑ p, f p • Y p) := by
  rw [Raises, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [smul_mul_assoc, mul_smul_comm, h p]

/-- Raising parts of `B_α` and `B_α†`. -/
noncomputable def r₁ (α : Fin m) : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ :=
  ∑ p, D.V α p • if 0 < D.ε p then 0 else (jw p)ᴴ

/-- Raising part of `B_α†`. -/
noncomputable def r₂ (α : Fin m) : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ :=
  ∑ p, star (D.V α p) • if 0 < D.ε p then (jw p)ᴴ else 0

lemma raises_r₁ (α : Fin m) : Raises (D.r₁ α) := Raises.sum fun p => by
  split_ifs
  · simp [Raises]
  · exact raises_jw p

lemma raises_r₂ (α : Fin m) : Raises (D.r₂ α) := Raises.sum fun p => by
  split_ifs
  · exact raises_jw p
  · simp [Raises]

lemma B₀_split (α : Fin m) : D.B₀ α = D.r₁ α + (D.r₂ α)ᴴ := by
  rw [B₀, r₁, r₂, conjTranspose_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_smul, star_star, ← smul_add, c₀]
  congr 1
  split_ifs <;> simp

/-- The part of the hybridization that adds an excitation. -/
noncomputable def Vr : Matrix (Occ m L) (Occ m L) ℂ :=
  ∑ α, (((jw α)ᴴ * parity (Fin m)) ⊗ₖ D.r₁ α + (parity (Fin m) * jw α) ⊗ₖ D.r₂ α)

lemma Vr_raise : D.Vr * (num m L + 1) = num m L * D.Vr := by
  have h1 : num m L + 1 = (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) ⊗ₖ
      diagonal fun S => (S.card : ℂ) + 1 := by
    rw [num, ← one_kronecker_one, ← kronecker_add]
    congr 1; ext S T; by_cases h : S = T
    · subst h; simp
    · simp [h]
  rw [h1, Vr, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [num, add_mul, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, mul_one, mul_one, one_mul, one_mul, D.raises_r₁ α, D.raises_r₂ α]

lemma Vr_add : D.Vr + D.Vrᴴ = D.Hhyb := by
  rw [Vr, conjTranspose_sum, ← Finset.sum_add_distrib, Hhyb]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [B_eq, d, imp, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, conjTranspose_add,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_mul, conjTranspose_mul,
    parity_conj, conjTranspose_conjTranspose, B₀_split, conjTranspose_add,
    conjTranspose_conjTranspose, kronecker_add, kronecker_add]
  abel

lemma num_diag : num m L = diagonal fun x : Occ m L => ((x.2.card : ℝ) : ℂ) := by
  rw [num, ← diagonal_one, diagonal_kronecker_diagonal]; simp

/-- Energy of the quasi-particles. -/
noncomputable def Eb : Matrix (Occ m L) (Occ m L) ℂ := diagonal fun x => ((D.en x.2 : ℝ) : ℂ)

lemma Ham_eq : D.Ham = imp D.Himp + D.Eb + (D.Vr + D.Vrᴴ) + (D.eb : ℂ) • 1 := by
  rw [Ham, Hbath_eq, Vr_add, Eb, ← diagonal_one, diagonal_kronecker_diagonal]
  simp only [one_mul]
  abel

/-- Bounds on the parameters of the model. -/
structure Bounds (D : DiscreteModel m L) (Δ W Λ v : ℝ) : Prop where
  Δ_pos : 0 < Δ
  Δ_le : Δ ≤ W
  v_pos : 0 < v
  gap : ∀ p, Δ ≤ |D.ε p|
  band : ∀ p, |D.ε p| ≤ W
  imp_nonneg : D.Himp.PosSemidef
  imp_le : ((Λ : ℂ) • 1 - D.Himp).PosSemidef
  hyb : D.v ≤ v

variable {D} {Δ W Λ v : ℝ}

/-- The gapped structure of the discrete model. -/
noncomputable def gapped (h : D.Bounds Δ W Λ v) : GappedHam (EuclideanSpace ℂ (Occ m L)) where
  N := op (num m L)
  Hb := op D.Eb
  Hi := op (imp D.Himp)
  V := op D.Vr
  N_sa := by
    rw [op_star, num_diag, diagonal_conjTranspose]; congr 2
  Hb_sa := by
    rw [op_star, Eb, diagonal_conjTranspose]; congr 2
  Hi_sa := by
    rw [op_star, imp, conjTranspose_kronecker, conjTranspose_one, h.imp_nonneg.1.eq]
  comm_b := by
    show op _ * op _ = op _ * op _
    rw [← map_mul, ← map_mul, num_diag, Eb, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2; ext x; ring
  comm_i := by
    show op _ * op _ = op _ * op _
    rw [← map_mul, ← map_mul, num, imp, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  raise := by
    rw [← map_one (toEuclideanCLM (𝕜 := ℂ) (n := Occ m L)), ← map_add, ← map_mul, ← map_mul,
      Vr_raise]
  Δ := Δ
  W := W
  Λ := Λ
  v := v
  Δ_pos := h.Δ_pos
  Δ_le := h.Δ_le
  gap := fun ψ => by
    rw [num_diag, Eb, form_diag, form_diag, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [en, mul_comm, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun p _ => h.gap p
  band := fun ψ => by
    rw [num_diag, Eb, form_diag, form_diag, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [en, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p _ => h.band p
  imp_nonneg := form_nonneg (h.imp_nonneg.kronecker PosSemidef.one)
  imp_le := fun ψ => by
    have h1 := form_nonneg (h.imp_le.kronecker (PosSemidef.one (n := Finset (Fin L)))) ψ
    have e : ((Λ : ℂ) • (1 : Matrix (Finset (Fin m)) _ ℂ) - D.Himp) ⊗ₖ
        (1 : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) = (Λ : ℂ) • 1 - imp D.Himp := by
      rw [imp, ← one_kronecker_one, ← smul_kronecker]; ext; simp [sub_mul]
    rw [e, op, map_sub, map_smul, map_one] at h1
    replace h1 : 0 ≤ (⟪ψ, (Λ : ℂ) • ψ - op (imp D.Himp) ψ⟫_ℂ).re := h1
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re,
      Complex.re_ofReal_mul] at h1
    have e3 : (((‖ψ‖ : ℂ)) ^ 2).re = ‖ψ‖ ^ 2 := by norm_cast
    simp only [Complex.coe_algebraMap] at h1
    rw [e3] at h1; linarith
  hyb := by
    rw [op_star, ← map_add, Vr_add]
    exact D.norm_Hhyb_le.trans h.hyb

lemma gapped_H (h : D.Bounds Δ W Λ v) : op D.Ham = (gapped h).H + (D.eb : ℂ) • 1 := by
  rw [Ham_eq, GappedHam.H]
  simp only [gapped, op_star]
  rw [op, map_add, map_add, map_add, map_add, map_smul, map_one]

/-- The projection onto at least `K` excitations. -/
noncomputable def cutoff (h : D.Bounds Δ W Λ v) (K : ℕ) : (gapped h).Cutoff where
  K := K
  P := op (diagonal fun x => ((if K ≤ x.2.card then 1 else 0 : ℝ) : ℂ))
  sa := by rw [op_star, diagonal_conjTranspose]; congr 2
  idem := by
    rw [← map_mul, diagonal_mul_diagonal]; congr 2; ext x; split_ifs <;> simp
  comm := by
    show op _ * op _ = op _ * op _
    rw [← map_mul, ← map_mul, num_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2; ext x; ring
  comm_b := by
    show op _ * op _ = op _ * op _
    rw [← map_mul, ← map_mul, Eb, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2; ext x; ring
  comm_i := by
    have e : (diagonal fun x : Occ m L => ((if K ≤ x.2.card then 1 else 0 : ℝ) : ℂ)) =
        (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) ⊗ₖ
          diagonal fun S => ((if K ≤ S.card then 1 else 0 : ℝ) : ℂ) := by
      rw [← diagonal_one, diagonal_kronecker_diagonal]; simp
    show op _ * op _ = op _ * op _
    rw [← map_mul, ← map_mul, e, imp, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  ge := fun ψ => by
    show _ ≤ (⟪_, op (num m L) _⟫_ℂ).re
    rw [num_diag, form_diag, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [ofLp_toEuclideanCLM, mulVec_diagonal]
    by_cases hx : K ≤ x.2.card
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast hx
    · simp [hx]

end DiscreteModel

open DiscreteModel

/-- An impurity operator acts on the impurity index only. -/
lemma op_imp_apply {m L : ℕ} (X : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ)
    (ψ : EuclideanSpace ℂ (Occ m L)) (S : Finset (Fin m)) (T : Finset (Fin L)) :
    op (imp X) ψ (S, T) = op X (WithLp.toLp 2 fun S' => ψ (S', T)) S := by
  rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM, mulVec, mulVec, dotProduct, dotProduct,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S' _ => ?_
  rw [Finset.sum_eq_single T]
  · simp [imp]
  · intro T' _ hT; simp [imp, hT.symm]
  · simp

lemma norm_op_imp_le {m L : ℕ} (X : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) :
    ‖op (imp X : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  have h := (op X).le_opNorm (WithLp.toLp 2 fun S' => ψ (S', T))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simp only [op_imp_apply]
  exact h2

/-- A state without excitations that `H_imp` annihilates has energy zero. -/
lemma GappedHam.energy_vacuum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M : GappedHam E) {φ : E} (hN : M.N φ = 0) (hb : M.Hb φ = 0)
    (hi : M.Hi φ = 0) : (⟪φ, M.H φ⟫_ℂ).re = 0 := by
  have h1 : ⟪φ, M.V φ⟫_ℂ = 0 := by
    have h2 : M.V (M.N φ + φ) = M.N (M.V φ) := congrArg (fun X : E →L[ℂ] E => X φ) M.raise
    rw [hN, zero_add] at h2
    rw [h2, ← proj_inner M.N_sa, hN, inner_zero_left]
  have h3 : ⟪φ, star M.V φ⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, h1, map_zero]
  have e : M.H φ = M.Hi φ + M.Hb φ + (M.V φ + star M.V φ) := rfl
  rw [e, hi, hb, inner_add_right, inner_add_right, inner_add_right, h1, h3]; simp

/-- The product of a zero mode of `H_imp` with the bath vacuum. -/
lemma DiscreteModel.exists_vacuum {m L : ℕ} {D : DiscreteModel m L} {Δ W Λ v : ℝ}
    (h : D.Bounds Δ W Λ v) {χ : EuclideanSpace ℂ (Finset (Fin m))} (hχ : ‖χ‖ = 1)
    (hχ0 : op D.Himp χ = 0) :
    ∃ φ : EuclideanSpace ℂ (Occ m L), ‖φ‖ = 1 ∧ (⟪φ, (gapped h).H φ⟫_ℂ).re = 0 := by
  let φ : EuclideanSpace ℂ (Occ m L) := WithLp.toLp 2 fun x => if x.2 = ∅ then χ x.1 else 0
  have ha : ∀ S T, φ (S, T) = if T = ∅ then χ S else 0 := fun _ _ => rfl
  refine ⟨φ, ?_, GappedHam.energy_vacuum _ ?_ ?_ ?_⟩
  · have h1 : ‖φ‖ ^ 2 = ‖χ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_eq_single ∅]
      · rw [ha, ite_eq_left rfl]
      · intro T _ hT; rw [ha, ite_eq_right hT]; simp
      · simp
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1).trans hχ
  · show op (num m L) φ = 0
    ext ⟨S, T⟩
    rw [num_diag, ofLp_toEuclideanCLM, mulVec_diagonal]
    show _ * φ (S, T) = 0
    rw [ha]; split_ifs with hT
    · subst hT; simp
    · simp
  · show op D.Eb φ = 0
    ext ⟨S, T⟩
    rw [Eb, ofLp_toEuclideanCLM, mulVec_diagonal]
    show _ * φ (S, T) = 0
    rw [ha]; split_ifs with hT
    · subst hT; simp [en]
    · simp
  · show op (imp D.Himp) φ = 0
    ext ⟨S, T⟩
    rw [op_imp_apply]
    by_cases hT : T = ∅
    · have : (WithLp.toLp 2 fun S' => φ (S', T)) = χ := by ext S'; simp [ha, hT]
      rw [this, hχ0]; rfl
    · have : (WithLp.toLp 2 fun S' => φ (S', T)) = (0 : EuclideanSpace ℂ (Finset (Fin m))) := by
        ext S'; simp [ha, hT]
      rw [this, map_zero]; rfl

end ImpurityComplexity
