import ImpurityComplexity.JiangCompress
import ImpurityComplexity.DynamicsFromStatics

/-! # Partial compression with dark modes

Section 6.2 of Jiang et al. A depth model on the bright space, a Hermitian `H_dark` on the dark
space and a coupling `V_res` commuting with the residual-bath modes form a `Split`. Absorbing
`1 ⊗ H_dark + V_res` into the enlarged impurity (`Split.model`, as in Corollary 6.4), the Gibbs
state of `H = H_bright ⊗ 1 + 1 ⊗ H_dark + V_res` compresses onto `𝕊 × (dark basis)` with
`|𝕊| ≤ e^{8T+3χ}` independent of the dark modes (`split_compression`).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix NormedSpace DepthModel
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

section Tensor

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- `X ↦ X ⊗ 1`. -/
noncomputable def tensL : Matrix n n ℂ →+* Matrix (n × p) (n × p) ℂ where
  toFun X := X ⊗ₖ 1
  map_one' := one_kronecker_one
  map_mul' X Y := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := zero_kronecker _
  map_add' X Y := add_kronecker X Y 1

lemma tensL_apply (X : Matrix n n ℂ) : (tensL X : Matrix (n × p) (n × p) ℂ) = X ⊗ₖ 1 := rfl

lemma tensL_smul (c : ℂ) (X : Matrix n n ℂ) :
    (tensL (c • X) : Matrix (n × p) (n × p) ℂ) = c • tensL X := smul_kronecker c X 1

lemma tensL_conj (X : Matrix n n ℂ) :
    (tensL Xᴴ : Matrix (n × p) (n × p) ℂ) = (tensL X)ᴴ := by
  rw [tensL_apply, tensL_apply, conjTranspose_kronecker, conjTranspose_one]

lemma kron_one_conj (X : Matrix n n ℂ) : (X ⊗ₖ (1 : Matrix p p ℂ))ᴴ = Xᴴ ⊗ₖ 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one]

lemma one_kron_conj (Y : Matrix p p ℂ) : ((1 : Matrix n n ℂ) ⊗ₖ Y)ᴴ = 1 ⊗ₖ Yᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one]

lemma kron_one_mul (X Y : Matrix n n ℂ) :
    (X ⊗ₖ (1 : Matrix p p ℂ)) * (Y ⊗ₖ 1) = (X * Y) ⊗ₖ 1 := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

lemma kron_one_comm (X : Matrix n n ℂ) (Y : Matrix p p ℂ) :
    (X ⊗ₖ 1) * ((1 : Matrix n n ℂ) ⊗ₖ Y) = (1 ⊗ₖ Y) * (X ⊗ₖ (1 : Matrix p p ℂ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

lemma isHermitian_kron_one {X : Matrix n n ℂ} (h : X.IsHermitian) :
    (X ⊗ₖ (1 : Matrix p p ℂ)).IsHermitian := by
  unfold IsHermitian; rw [kron_one_conj, h.eq]

lemma isHermitian_one_kron {Y : Matrix p p ℂ} (h : Y.IsHermitian) :
    ((1 : Matrix n n ℂ) ⊗ₖ Y).IsHermitian := by
  unfold IsHermitian; rw [one_kron_conj, h.eq]

end Tensor

/-! ## The compressed Gibbs state is a Gibbs state -/

section Pheat

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_submatrix_equiv {m : Type*} [Fintype m] (X : Matrix n n ℂ) (g : m ≃ n) :
    (X.submatrix g g).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, submatrix_apply]
  exact Equiv.sum_comp g (fun x => X x x)

lemma heat_submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix n n ℂ)
    (g : m ≃ n) (z : ℂ) : heat (X.submatrix g g) z = (heat X z).submatrix g g := by
  have hc : Continuous (reindexAlgEquiv ℂ ℂ g.symm) := by
    show Continuous fun Y : Matrix n n ℂ => Y.submatrix g g
    exact continuous_id.matrix_submatrix _ _
  have e : (z • -(X.submatrix g g)) = reindexAlgEquiv ℂ ℂ g.symm (z • -X) := by
    simp [coe_reindexAlgEquiv, reindex_apply, submatrix_smul, submatrix_neg]
  rw [heat, heat, e, ← map_exp_of_mem_ball (𝕂 := ℂ) _ hc _ (by simp [expSeries_radius_eq_top])]
  rfl

/-- Thermal averages do not depend on the order of the basis. -/
lemma thermalAvg_submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m] (H O : Matrix n n ℂ)
    (g : m ≃ n) (β : ℝ) : thermalAvg (H.submatrix g g) β (O.submatrix g g) = thermalAvg H β O := by
  rw [thermalAvg, thermalAvg, heat_submatrix_equiv, submatrix_mul_equiv,
    trace_submatrix_equiv, trace_submatrix_equiv]

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Block-diagonal matrices. -/
noncomputable def blk : Matrix a a ℂ × Matrix b b ℂ →+* Matrix (a ⊕ b) (a ⊕ b) ℂ where
  toFun X := fromBlocks X.1 0 0 X.2
  map_one' := by simp [fromBlocks_one]
  map_mul' X Y := by simp [fromBlocks_multiply]
  map_zero' := by simp
  map_add' X Y := by simp [fromBlocks_add]

lemma exp_fromBlocks_zero (B : Matrix a a ℂ) :
    exp (fromBlocks B 0 0 (0 : Matrix b b ℂ)) = fromBlocks (exp B) 0 0 1 := by
  have hc : Continuous (blk (a := a) (b := b)) := by
    show Continuous fun X : Matrix a a ℂ × Matrix b b ℂ => fromBlocks X.1 0 0 X.2
    fun_prop
  have h0 := map_exp_of_mem_ball (𝕂 := ℂ) (blk (a := a) (b := b)) hc (B, 0)
    (by simp [expSeries_radius_eq_top])
  have h1 := map_exp_of_mem_ball (𝕂 := ℂ) (RingHom.fst (Matrix a a ℂ) (Matrix b b ℂ))
    continuous_fst (B, 0) (by simp [expSeries_radius_eq_top])
  have h2 := map_exp_of_mem_ball (𝕂 := ℂ) (RingHom.snd (Matrix a a ℂ) (Matrix b b ℂ))
    continuous_snd (B, 0) (by simp [expSeries_radius_eq_top])
  simp only [RingHom.coe_fst, RingHom.coe_snd] at h1 h2
  simp only [blk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h0
  rw [← h0, h1, h2, exp_zero]

variable (p : n → Prop) [DecidablePred p]

lemma cproj_sandwich (H : Matrix n n ℂ) :
    cproj p * H * cproj p = (fromBlocks (H.submatrix (Subtype.val : {x // p x} → n) Subtype.val)
      0 0 (0 : Matrix {x // ¬p x} {x // ¬p x} ℂ)).submatrix (Equiv.sumCompl p).symm
        (Equiv.sumCompl p).symm := by
  ext x y
  simp only [cproj, diagonal_mul, mul_diagonal, submatrix_apply]
  by_cases hx : p x <;> by_cases hy : p y
  · simp [Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCompl_symm_apply_of_pos hy, hx, hy]
  · simp [Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCompl_symm_apply_of_neg hy, hx, hy]
  · simp [Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCompl_symm_apply_of_pos hy, hx, hy]
  · simp [Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCompl_symm_apply_of_neg hy, hx, hy]

/-- **The compressed Gibbs operator is a Gibbs operator.** `P e^{-βPHP} P` is `e^{-β H_𝕊}` for the
    submatrix `H_𝕊` on the basis states in `𝕊`, extended by zero. -/
lemma pheat_eq (H : Matrix n n ℂ) (β : ℝ) :
    pheat H β (cproj p) = (fromBlocks (heat (H.submatrix (Subtype.val : {x // p x} → n)
      Subtype.val) β) 0 0 (0 : Matrix {x // ¬p x} {x // ¬p x} ℂ)).submatrix
        (Equiv.sumCompl p).symm (Equiv.sumCompl p).symm := by
  set e := Equiv.sumCompl p
  set Hs := H.submatrix (Subtype.val : {x // p x} → n) Subtype.val
  have hP : cproj p = (fromBlocks (1 : Matrix {x // p x} {x // p x} ℂ) 0 0
      (0 : Matrix {x // ¬p x} {x // ¬p x} ℂ)).submatrix e.symm e.symm := by
    ext x y
    simp only [cproj, diagonal_apply, submatrix_apply]
    by_cases hx : p x <;> by_cases hy : p y
    · by_cases hxy : x = y
      · subst hxy; simp [e, Equiv.sumCompl_symm_apply_of_pos hx, hx]
      · have : (⟨x, hx⟩ : {x // p x}) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
        simp [e, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCompl_symm_apply_of_pos hy, hxy,
          one_apply_ne this]
    · have : x ≠ y := fun h => hy (h ▸ hx)
      simp [e, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCompl_symm_apply_of_neg hy, this]
    · have : x ≠ y := fun h => hx (h ▸ hy)
      simp [e, Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCompl_symm_apply_of_pos hy, this]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCompl_symm_apply_of_neg hy, hx]
  have hh : heat (cproj p * H * cproj p) β =
      (fromBlocks (heat Hs β) 0 0 (1 : Matrix {x // ¬p x} {x // ¬p x} ℂ)).submatrix e.symm
        e.symm := by
    rw [cproj_sandwich, heat_submatrix_equiv, heat]
    congr 1
    rw [fromBlocks_neg, fromBlocks_smul]
    simp only [neg_zero, smul_zero]
    rw [exp_fromBlocks_zero]
    rfl
  rw [pheat, hh, hP, submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_multiply,
    fromBlocks_multiply]
  simp

/-- **Traces against the compressed Gibbs operator** are traces on `𝕊`. -/
lemma trace_mul_pheat (O H : Matrix n n ℂ) (β : ℝ) :
    (O * pheat H β (cproj p)).trace = (O.submatrix (Subtype.val : {x // p x} → n)
      (Subtype.val : {x // p x} → n) * heat (H.submatrix (Subtype.val : {x // p x} → n)
        (Subtype.val : {x // p x} → n)) β).trace := by
  set e := Equiv.sumCompl p
  have hO : O = (O.submatrix e e).submatrix e.symm e.symm := by simp
  rw [pheat_eq]
  nth_rewrite 1 [hO]
  rw [submatrix_mul_equiv, trace_submatrix_equiv, ← fromBlocks_toBlocks (O.submatrix e e),
    fromBlocks_multiply, trace_fromBlocks]
  simp only [Matrix.mul_zero, add_zero, trace_zero]
  rfl

lemma trace_pheat (H : Matrix n n ℂ) (β : ℝ) :
    (pheat H β (cproj p)).trace = (heat (H.submatrix (Subtype.val : {x // p x} → n)
      Subtype.val) β).trace := by
  have := trace_mul_pheat p 1 H β
  have h1 : (1 : Matrix n n ℂ).submatrix (Subtype.val : {x // p x} → n) Subtype.val = 1 :=
    submatrix_one_embedding (Function.Embedding.subtype p)
  rwa [Matrix.one_mul, h1, Matrix.one_mul] at this

end Pheat

/-! ## Bright and dark parts -/

variable {n p ι : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype ι]
  [DecidableEq ι] [LinearOrder ι]

/-- **Bright and dark parts** (Section 6.2 of Jiang et al.): a depth model with a Fock frame on
    the bright Fock space `n`, a Hermitian `H_dark` on the dark Fock space `p` and a Hermitian
    coupling `V_res` on `n × p` that commutes with the residual-bath modes `a_i ⊗ 1`. -/
structure Split (n p ι : Type*) [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] where
  M : DepthModel n ι
  Φ : M.Frame
  Hd : Matrix p p ℂ
  Hd_herm : Hd.IsHermitian
  Vr : Matrix (n × p) (n × p) ℂ
  Vr_herm : Vr.IsHermitian
  Vr_comm : ∀ i, Vr * (M.a i ⊗ₖ 1) = (M.a i ⊗ₖ 1) * Vr

namespace Split

variable (S : Split n p ι)

/-- `H = H_bright ⊗ 1 + 1 ⊗ H_dark + V_res`. -/
noncomputable def H : Matrix (n × p) (n × p) ℂ := S.M.H ⊗ₖ 1 + 1 ⊗ₖ S.Hd + S.Vr

/-- **The split Hamiltonian as a depth model** on bright ⊗ dark: the residual bath `a_i ⊗ 1` and
    the enlarged impurity `K ⊗ 1 + 1 ⊗ H_dark + V_res`. -/
noncomputable def model : DepthModel (n × p) ι where
  L := S.M.L
  band := S.M.band
  depth := S.M.depth
  one_le_depth := S.M.one_le_depth
  a i := S.M.a i ⊗ₖ 1
  anti i j := by
    simp only [← tensL_apply]
    rw [← map_mul, ← map_mul, S.M.anti, map_neg]
  car i j := by
    simp only [← tensL_apply, ← tensL_conj]
    rw [← map_mul, ← map_mul, ← map_add, S.M.car]
    split_ifs <;> simp
  ω := S.M.ω
  ω_pos := S.M.ω_pos
  J := S.M.J
  E := S.M.E
  E_herm := S.M.E_herm
  E_band := S.M.E_band
  E_norm := S.M.E_norm
  pos := S.M.pos
  K := S.M.K ⊗ₖ 1 + 1 ⊗ₖ S.Hd + S.Vr
  K_herm := ((isHermitian_kron_one S.M.K_herm).add (isHermitian_one_kron S.Hd_herm)).add S.Vr_herm
  K_comm i := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, kron_one_mul,
      kron_one_mul, S.M.K_comm i, kron_one_comm, S.Vr_comm i]
  X i := S.M.X i ⊗ₖ 1
  X_anti i j := by
    simp only [← tensL_apply]
    rw [← map_mul, ← map_mul, S.M.X_anti, map_neg]
  X_antiH i j := by
    simp only [← tensL_apply, ← tensL_conj]
    rw [← map_mul, ← map_mul, S.M.X_antiH, map_neg]
  X_depth i h := by rw [S.M.X_depth i h, zero_kronecker]
  ξ := S.M.ξ
  X_le ℓ := by
    have e : S.M.ξ ℓ • (1 : Matrix (n × p) (n × p) ℂ) -
        ∑ i ∈ Finset.univ.filter (S.M.band · = ℓ), (S.M.X i ⊗ₖ 1)ᴴ * (S.M.X i ⊗ₖ 1) =
        (S.M.ξ ℓ • (1 : Matrix n n ℂ) -
          ∑ i ∈ Finset.univ.filter (S.M.band · = ℓ), (S.M.X i)ᴴ * S.M.X i) ⊗ₖ
            (1 : Matrix p p ℂ) := by
      simp only [← tensL_apply, ← tensL_conj]
      rw [map_sub, map_sum]
      simp only [map_mul]
      congr 1
      rw [tensL_apply, smul_kronecker, one_kronecker_one]
    rw [e]
    exact (S.M.X_le ℓ).kronecker PosSemidef.one

lemma model_H : S.model.H = S.H := by
  have hb : S.model.bathH = S.M.bathH ⊗ₖ 1 := by
    simp only [DepthModel.bathH, model, ← tensL_apply, ← tensL_conj]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tensL_smul, map_mul]
  have hy : S.model.hybH = S.M.hybH ⊗ₖ 1 := by
    simp only [DepthModel.hybH, model, ← tensL_apply, ← tensL_conj]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_mul, map_mul]
  rw [DepthModel.H, hb, hy, H, DepthModel.H, add_kronecker, add_kronecker]
  show S.M.K ⊗ₖ 1 + 1 ⊗ₖ S.Hd + S.Vr + _ + _ = _
  abel

/-- The Fock frame of the split model: the bright occupation numbers; `c` grows by the number of
    dark basis states. -/
noncomputable def frame : S.model.Frame where
  occ z := S.Φ.occ z.1
  num i := by
    show (S.M.a i ⊗ₖ (1 : Matrix p p ℂ))ᴴ * (S.M.a i ⊗ₖ 1) = _
    rw [kron_one_conj, kron_one_mul, S.Φ.num, ← diagonal_one, diagonal_kronecker_diagonal]
    congr 1; funext z; simp
  c := S.Φ.c + Fintype.card p
  fiber R := by
    have e : Finset.univ.filter (fun z : n × p => S.Φ.occ z.1 = R) =
        (Finset.univ.filter (S.Φ.occ · = R)) ×ˢ Finset.univ := by
      ext z; simp
    rw [e, Finset.card_product, Finset.card_univ, pow_add]
    exact Nat.mul_le_mul (S.Φ.fiber R) Nat.lt_two_pow_self.le

lemma frame_D (h : ℕ → ℝ) (z : n × p) : S.frame.D h z = S.Φ.D h z.1 := rfl

lemma frame_proj (h : ℕ → ℝ) (T : ℝ) :
    S.frame.proj h T = cproj fun z : n × p => S.Φ.D h z.1 ≤ T := rfl

lemma model_κ : S.model.κ = S.M.κ := rfl

lemma model_η (h : ℕ → ℝ) (β : ℝ) : S.model.η h β = S.M.η h β := rfl

/-- The bright basis states of capped depth at most `T`: the set `𝕊`. -/
abbrev Cut (τ T : ℝ) := {x : n // S.Φ.D (hcap τ) x ≤ T}

/-- The basis states of `𝕊 × (dark basis)`. -/
def inc (τ T : ℝ) : S.Cut τ T × p → n × p := fun z => (z.1.1, z.2)

/-- The compressed Hamiltonian `P_𝕊 H P_𝕊` on `𝕊 × (dark basis)`. -/
noncomputable def Hc (τ T : ℝ) : Matrix (S.Cut τ T × p) (S.Cut τ T × p) ℂ :=
  S.H.submatrix (S.inc τ T) (S.inc τ T)

/-- **The compressed Hamiltonian** is `H_𝕊 ⊗ 1 + 1 ⊗ H_dark + V_𝕊` with `H_𝕊`, `V_𝕊` the
    submatrices of `H_bright` and `V_res` (Eq. (6.38) of Jiang et al.). -/
lemma Hc_eq (τ T : ℝ) : S.Hc τ T = S.M.H.submatrix Subtype.val Subtype.val ⊗ₖ 1 +
    1 ⊗ₖ S.Hd + S.Vr.submatrix (S.inc τ T) (S.inc τ T) := by
  ext z w
  simp only [Hc, H, inc, submatrix_apply, Matrix.add_apply, kroneckerMap_apply]
  by_cases h : z.1 = w.1
  · rw [h, one_apply_eq, one_apply_eq]
  · rw [one_apply_ne h, one_apply_ne fun e => h (Subtype.ext e)]

/-- **Partial compression** (Section 6.2 of Jiang et al., Corollary 6.4 extended to the dark
    modes). For the hypotheses of `thermal_compression` on the bright depth model, the set `𝕊` of
    bright basis states of capped depth at most `T` is nonempty with `|𝕊| ≤ e^{8T+3χ}`,
    independently of the dark modes, and the Gibbs state of the compressed Hamiltonian
    `P_𝕊 H P_𝕊` on `𝕊 × (dark basis)` has partition function within `δ Z` and expectation values
    within `δ ‖O‖` of those of `H = H_bright ⊗ 1 + 1 ⊗ H_dark + V_res`. -/
theorem split_compression [Nonempty n] [Nonempty p] {β τ δ Θ T χ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hΘ : (Fintype.card ι : ℝ) ^ 2 * S.M.J ≤ Θ)
    (hT : 4 * Real.log (2 / (δ / (4 * (1 + β * Θ))) ^ 4) + 2 * Real.log (Real.exp (8 * S.M.κ) *
      (1 + 4 * S.M.η (hcap τ) β * Real.exp (S.M.η (hcap τ) β) / (Real.exp 1 * β * S.M.ω))) ≤ T)
    (hn : (Fintype.card ι : ℝ) * Real.exp (-(8 * τ)) ≤ 1) (hχ : 1 ≤ χ)
    (hχ1 : (S.Φ.c : ℝ) + (Finset.univ.filter (S.M.depth · = 1)).card ≤ χ)
    (hχd : ∀ d, ((Finset.univ.filter (S.M.depth · = d)).card : ℝ) ≤ χ) :
    (Fintype.card (S.Cut τ T) : ℝ) ≤ Real.exp (8 * T + 3 * χ) ∧ Nonempty (S.Cut τ T) ∧
      |(heat S.H β).trace.re - (heat (S.Hc τ T) β).trace.re| ≤ δ * (heat S.H β).trace.re ∧
      ∀ O : Matrix (n × p) (n × p) ℂ, ‖thermalAvg S.H β O -
        thermalAvg (S.Hc τ T) β (O.submatrix (S.inc τ T) (S.inc τ T))‖ ≤ δ * ‖O‖ := by
  set P : n × p → Prop := fun z => S.Φ.D (hcap τ) z.1 ≤ T with hPdef
  have hΘ' : ‖S.model.bathH‖ ≤ Θ := (S.frame.norm_bathH_le).trans hΘ
  have hχ1' : (S.frame.c : ℝ) + (Finset.univ.filter (S.model.depth · = 1)).card ≤
      χ + Fintype.card p := by
    show ((S.Φ.c + Fintype.card p : ℕ) : ℝ) +
      ((Finset.univ.filter (S.M.depth · = 1)).card : ℝ) ≤ _
    push_cast; linarith
  have hχd' : ∀ d, ((Finset.univ.filter (S.model.depth · = d)).card : ℝ) ≤ χ + Fintype.card p :=
    fun d => (hχd d).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  obtain ⟨-, htail, hZ, hO⟩ := S.model.thermal_compression S.frame hβ hτ hδ0 hδ1 hΘ' hT hn
    (hχ.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) hχ1' hχd'
  rw [model_H, frame_proj] at htail hZ hO
  set g : S.Cut τ T × p ≃ {z : n × p // P z} := Equiv.prodSubtypeFstEquivSubtypeProd.symm
  have hg : ∀ X : Matrix (n × p) (n × p) ℂ,
      (X.submatrix (Subtype.val : {z // P z} → n × p) Subtype.val).submatrix g g =
        X.submatrix (S.inc τ T) (S.inc τ T) := fun X => by
    rw [submatrix_submatrix]; rfl
  have hZs : (pheat S.H β (cproj P)).trace = (heat (S.Hc τ T) β).trace := by
    rw [trace_pheat, ← trace_submatrix_equiv _ g, ← heat_submatrix_equiv, hg]; rfl
  have hOs : ∀ O : Matrix (n × p) (n × p) ℂ, (O * pheat S.H β (cproj P)).trace =
      (O.submatrix (S.inc τ T) (S.inc τ T) * heat (S.Hc τ T) β).trace := fun O => by
    rw [trace_mul_pheat, ← trace_submatrix_equiv _ g, ← submatrix_mul_equiv _ _ _ g,
      ← heat_submatrix_equiv, hg, hg]; rfl
  refine ⟨?_, ?_, ?_, fun O => ?_⟩
  · rw [Fintype.card_subtype]
    exact S.Φ.card_le (hcap τ) hτ hn (fun d _ => le_rfl) hχ hχ1 hχd
  · by_contra h
    rw [not_nonempty_iff] at h
    have h0 : cproj P = 0 := by
      ext z w
      simp only [cproj, diagonal_apply, Matrix.zero_apply]
      have : ¬P z := fun hz => h.false ⟨z.1, hz⟩
      simp [this]
    rw [h0, sub_zero, Matrix.one_mul, trace_gibbs (S.model_H ▸ S.model.H_herm)] at htail
    norm_num at htail
    linarith
  · rwa [← hZs]
  · have hZ0 := (partition_pos (S.model_H ▸ S.model.H_herm) hβ.le).1
    have e1 : thermalAvg S.H β O = (O * gibbs S.H β).trace := by
      rw [thermalAvg, gibbs, Matrix.mul_smul, trace_smul, trace_mul_comm, smul_eq_mul,
        div_eq_inv_mul]
    have e2 : thermalAvg (S.Hc τ T) β (O.submatrix (S.inc τ T) (S.inc τ T)) =
        (O * (((pheat S.H β (cproj P)).trace)⁻¹ • pheat S.H β (cproj P))).trace := by
      rw [Matrix.mul_smul, trace_smul, hOs, hZs, thermalAvg, trace_mul_comm, smul_eq_mul,
        div_eq_inv_mul]
    rw [e1, e2, ← trace_sub, ← Matrix.mul_sub]
    exact hO O

end Split

end ImpurityComplexity.Jiang
