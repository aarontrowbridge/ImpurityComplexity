import ImpurityComplexity.JiangThermal

/-!
# Compression of the thermal state

Appendix B.5 and Corollary 6.4 of Jiang et al. Restricting `H` to the range of a coordinate
projector `P` that carries most of the Gibbs weight changes the Gibbs state and the partition
function by little (`projected_gibbs`, Lemma B.3). With the support bound of Theorem 4.1 this
compresses the Gibbs state of a Hamiltonian in the bandwise Krylov form onto the basis states of
small capped depth (`thermal_compression`, Corollary 6.4).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix Finset DepthModel
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma heat_conj {W : Matrix n n ℂ} (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) (d : n → ℝ) (z : ℂ) :
    heat (W * diagonal (fun j => (d j : ℂ)) * Wᴴ) z =
      W * diagonal (fun j => Complex.exp (-z * d j)) * Wᴴ := by
  have hinv : W⁻¹ = Wᴴ := Matrix.inv_eq_right_inv h2
  have he : z • -(W * diagonal (fun j => (d j : ℂ)) * Wᴴ) =
      W * diagonal (fun j => -z * d j) * W⁻¹ := by
    have hd : (diagonal fun j => -z * (d j : ℂ)) = (-z) • diagonal fun j => (d j : ℂ) := by
      rw [← diagonal_smul]; rfl
    rw [hinv, hd, Matrix.mul_smul, Matrix.smul_mul, smul_neg, neg_smul]
  rw [heat, he, Matrix.exp_conj _ _ ⟨⟨W, Wᴴ, h2, h1⟩, rfl⟩, Matrix.exp_diagonal, hinv]
  congr 3
  funext j
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- `Tr (V f V† W g W†) = Σ_{a j} f_a g_j |(V† W)_{a j}|²`. -/
lemma trace_two (V W : Matrix n n ℂ) (f g : n → ℝ) :
    (V * diagonal (fun a => (f a : ℂ)) * Vᴴ * (W * diagonal (fun j => (g j : ℂ)) * Wᴴ)).trace =
      ((∑ a, ∑ j, f a * g j * Complex.normSq ((Vᴴ * W) a j) : ℝ) : ℂ) := by
  have e : V * diagonal (fun a => (f a : ℂ)) * Vᴴ * (W * diagonal (fun j => (g j : ℂ)) * Wᴴ) =
      V * (diagonal (fun a => (f a : ℂ)) * (Vᴴ * W) * diagonal (fun j => (g j : ℂ)) * Wᴴ) := by
    simp only [Matrix.mul_assoc]
  have e2 : diagonal (fun a => (f a : ℂ)) * (Vᴴ * W) * diagonal (fun j => (g j : ℂ)) * Wᴴ * V =
      diagonal (fun a => (f a : ℂ)) * (Vᴴ * W) * diagonal (fun j => (g j : ℂ)) * (Vᴴ * W)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, trace_mul_comm, e2]
  set G := Vᴴ * W
  have e3 : diagonal (fun a => (f a : ℂ)) * G * diagonal (fun j => (g j : ℂ)) =
      Matrix.of fun a j => (f a : ℂ) * G a j * g j := by
    ext a j; simp only [mul_diagonal, diagonal_mul, Matrix.of_apply]
  rw [e3]
  simp only [trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply,
    Complex.star_def]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]; ring

lemma norm_vec_mul_le (S X Y : Matrix n n ℂ) : ‖vec S (X * Y)‖ ≤ ‖X‖ * ‖vec S Y‖ := by
  set c : n → n → ℂ := fun j k => (Y * S) k j
  have hc : ∀ j, ‖WithLp.toLp 2 (X *ᵥ c j)‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖WithLp.toLp 2 (c j)‖ ^ 2 := by
    intro j
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec X (c j)) 2
  have e1 : ‖vec S (X * Y)‖ ^ 2 = ∑ j, ‖WithLp.toLp 2 (X *ᵥ c j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [DepthModel.vec, c, mulVec, dotProduct, Matrix.mul_apply]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have e2 : ‖vec S Y‖ ^ 2 = ∑ j, ‖WithLp.toLp 2 (c j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [DepthModel.vec, c]
  have key : ‖vec S (X * Y)‖ ^ 2 ≤ (‖X‖ * ‖vec S Y‖) ^ 2 := by
    rw [e1, mul_pow, e2, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hc j
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp key

lemma norm_vec_one_sq (X : Matrix n n ℂ) : ‖vec 1 X‖ ^ 2 = (Xᴴ * X).trace.re := by
  rw [norm_vec_sq]; simp

lemma norm_vec_conjTranspose (X : Matrix n n ℂ) : ‖vec 1 Xᴴ‖ = ‖vec 1 X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_vec_one_sq, norm_vec_one_sq, conjTranspose_conjTranspose, trace_mul_comm]

lemma inner_vec_one (X Y : Matrix n n ℂ) : inner ℂ (vec 1 X) (vec 1 Y) = (Xᴴ * Y).trace := by
  rw [inner_vec]; simp

/-- `|Tr (O (R² - S²))| ≤ 2 ‖O‖ ‖R - S‖_F` for `R`, `S` of unit Frobenius norm, `S` Hermitian. -/
lemma trace_sq_sub_le {R S : Matrix n n ℂ} (hS : Sᴴ = S) (hR1 : ‖vec 1 R‖ = 1)
    (hS1 : ‖vec 1 S‖ = 1) (O : Matrix n n ℂ) :
    ‖(O * (R * R - S * S)).trace‖ ≤ 2 * ‖O‖ * ‖vec 1 (R - S)‖ := by
  have e : (O * (R * R - S * S)).trace = (O * R * (R - S)).trace + (S * O * (R - S)).trace := by
    rw [← trace_add]
    have : (S * O * (R - S)).trace = (O * (R - S) * S).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm]
    rw [trace_add, this, ← trace_add]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h1 : ‖(O * R * (R - S)).trace‖ ≤ ‖O‖ * ‖vec 1 (R - S)‖ := by
    have : (O * R * (R - S)).trace = inner ℂ (vec 1 (O * R)ᴴ) (vec 1 (R - S)) := by
      rw [inner_vec_one, conjTranspose_conjTranspose]
    rw [this]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_vec_conjTranspose]
    have := norm_vec_mul_le 1 O R
    rw [hR1, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have h2 : ‖(S * O * (R - S)).trace‖ ≤ ‖O‖ * ‖vec 1 (R - S)‖ := by
    have : (S * O * (R - S)).trace = inner ℂ (vec 1 (S * O)ᴴ) (vec 1 (R - S)) := by
      rw [inner_vec_one, conjTranspose_conjTranspose]
    rw [this]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [conjTranspose_mul, hS]
    have := norm_vec_mul_le 1 Oᴴ S
    rw [hS1, mul_one, l2_opNorm_conjTranspose] at this
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- `|Tr (O W diag(c) W†)| ≤ ‖O‖ Σ_j |c_j|` for unitary `W`. -/
lemma trace_conj_le {W : Matrix n n ℂ} (h1 : Wᴴ * W = 1) (c : n → ℝ)
    (O : Matrix n n ℂ) :
    ‖(O * (W * diagonal (fun j => (c j : ℂ)) * Wᴴ)).trace‖ ≤ ‖O‖ * ∑ j, |c j| := by
  have e : (O * (W * diagonal (fun j => (c j : ℂ)) * Wᴴ)).trace =
      ∑ j, (Wᴴ * O * W) j j * c j := by
    have : O * (W * diagonal (fun j => (c j : ℂ)) * Wᴴ) =
        (O * W * diagonal (fun j => (c j : ℂ))) * Wᴴ := by simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm, ← Matrix.mul_assoc]
    simp only [trace, Matrix.diag, mul_diagonal, Matrix.mul_assoc]
  have hW : ‖Wᴴ * O * W‖ ≤ ‖O‖ := by
    have hw := norm_le_one_of_unitary h1
    have hw' : ‖Wᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hw
    calc ‖Wᴴ * O * W‖ ≤ ‖Wᴴ‖ * ‖O‖ * ‖W‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
            (norm_nonneg _))
      _ ≤ 1 * ‖O‖ * 1 := by gcongr
      _ = ‖O‖ := by ring
  rw [e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((norm_apply_le_l2_opNorm _ j j).trans hW) (abs_nonneg _)

section Block

variable (p : n → Prop) [DecidablePred p]

/-- The block-diagonal part `P H P + (1 - P) H (1 - P)` for the coordinate projector onto `p`. -/
def blockDiag (H : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun x y => if (p x ↔ p y) then H x y else 0

/-- An eigenbasis of the block-diagonal part adapted to the blocks. -/
lemma adapted {H : Matrix n n ℂ} (hH : H.IsHermitian) : ∃ (W : Matrix n n ℂ) (μ : n → ℝ),
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ blockDiag p H = W * diagonal (fun j => (μ j : ℂ)) * Wᴴ ∧
      ∀ x j, ¬(p x ↔ p j) → W x j = 0 := by
  set e : {x // p x} ⊕ {x // ¬p x} ≃ n := Equiv.sumCompl p
  have h1 : (H.submatrix (Subtype.val : {x // p x} → n) Subtype.val).IsHermitian :=
    hH.submatrix _
  have h2 : (H.submatrix (Subtype.val : {x // ¬p x} → n) Subtype.val).IsHermitian :=
    hH.submatrix _
  obtain ⟨U1, a1, b1, s1, -⟩ := spectral h1
  obtain ⟨U2, a2, b2, s2, -⟩ := spectral h2
  set B := fromBlocks U1 0 0 U2
  set d : {x // p x} ⊕ {x // ¬p x} → ℝ := Sum.elim h1.eigenvalues h2.eigenvalues
  have hBB : Bᴴ * B = 1 := by
    simp only [B, fromBlocks_conjTranspose, fromBlocks_multiply, a1, a2, conjTranspose_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_one]
  have hBB' : B * Bᴴ = 1 := by
    simp only [B, fromBlocks_conjTranspose, fromBlocks_multiply, b1, b2, conjTranspose_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_one]
  refine ⟨B.submatrix e.symm e.symm, fun j => d (e.symm j), ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hBB, submatrix_one_equiv]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hBB', submatrix_one_equiv]
  · have hd : (diagonal fun j => ((d (e.symm j)) : ℂ)) =
        (diagonal fun k => (d k : ℂ)).submatrix e.symm e.symm := by
      rw [submatrix_diagonal_equiv]; rfl
    rw [hd, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    have hB : B * diagonal (fun k => (d k : ℂ)) * Bᴴ =
        fromBlocks (H.submatrix Subtype.val Subtype.val) 0 0
          (H.submatrix Subtype.val Subtype.val) := by
      have : (diagonal fun k => (d k : ℂ)) = fromBlocks
          (diagonal fun i => (h1.eigenvalues i : ℂ)) 0 0
          (diagonal fun i => (h2.eigenvalues i : ℂ)) := by
        rw [fromBlocks_diagonal]; congr 1; funext k; cases k <;> rfl
      rw [this]
      simp only [B, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [← s1, ← s2]
    rw [hB]
    ext x y
    simp only [blockDiag, Matrix.of_apply, submatrix_apply]
    by_cases hx : p x <;> by_cases hy : p y
    · simp [e, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCompl_symm_apply_of_pos hy, hx, hy]
    · simp [e, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCompl_symm_apply_of_neg hy, hx, hy]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCompl_symm_apply_of_pos hy, hx, hy]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCompl_symm_apply_of_neg hy, hx, hy]
  · intro x j hxj
    simp only [submatrix_apply]
    by_cases hx : p x
    · have hj : ¬p j := fun hj => hxj ⟨fun _ => hj, fun _ => hx⟩
      simp [B, e, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCompl_symm_apply_of_neg hj]
    · have hj : p j := by by_contra hj; exact hxj ⟨fun h => absurd h hx, fun h => absurd h hj⟩
      simp [B, e, Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCompl_symm_apply_of_pos hj]

end Block

lemma col_sum {G : Matrix n n ℂ} (hG : Gᴴ * G = 1) (j : n) : ∑ a, Complex.normSq (G a j) = 1 := by
  have h := congrFun (congrFun hG j) j
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, one_apply_eq] at h
  have : ((∑ a, Complex.normSq (G a j) : ℝ) : ℂ) = 1 := by
    push_cast; rw [← h]
    exact Finset.sum_congr rfl fun a _ => Complex.normSq_eq_conj_mul_self
  exact_mod_cast this

lemma row_sum {G : Matrix n n ℂ} (hG : G * Gᴴ = 1) (a : n) : ∑ j, Complex.normSq (G a j) = 1 := by
  have h := congrFun (congrFun hG a) a
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, one_apply_eq] at h
  have : ((∑ j, Complex.normSq (G a j) : ℝ) : ℂ) = 1 := by
    push_cast; rw [← h]
    exact Finset.sum_congr rfl fun j _ => (Complex.mul_conj _).symm
  exact_mod_cast this

/-- **Peierls' inequality**: diagonal entries `μ_j = Σ_a |G_aj|² λ_a` in a rotated basis satisfy
    `Σ_j e^{-βμ_j} ≤ Σ_a e^{-βλ_a}`. -/
lemma peierls {G : Matrix n n ℂ} (hG1 : Gᴴ * G = 1) (hG2 : G * Gᴴ = 1) (lam μ : n → ℝ)
    (hμ : ∀ j, μ j = ∑ a, Complex.normSq (G a j) * lam a) (β : ℝ) :
    ∑ j, Real.exp (-(β * μ j)) ≤ ∑ a, Real.exp (-(β * lam a)) := by
  have hj : ∀ j, Real.exp (-(β * μ j)) ≤
      ∑ a, Complex.normSq (G a j) * Real.exp (-(β * lam a)) := by
    intro j
    have J := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun a => Complex.normSq (G a j))
      (p := fun a => -(β * lam a)) (fun a _ => Complex.normSq_nonneg _) (col_sum hG1 j)
      (fun a _ => Set.mem_univ _)
    simp only [smul_eq_mul] at J
    refine le_trans (le_of_eq ?_) J
    congr 1
    rw [hμ, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, row_sum hG2 a, one_mul]

/-- The coordinate projector onto the basis states satisfying `p`. -/
def cproj (p : n → Prop) [DecidablePred p] : Matrix n n ℂ :=
  diagonal fun x => if p x then 1 else 0

/-- `P e^{-β P H P} P`. -/
noncomputable def pheat (H : Matrix n n ℂ) (β : ℝ) (P : Matrix n n ℂ) : Matrix n n ℂ :=
  P * heat (P * H * P) β * P

lemma norm_diag_le (v : n → ℂ) {r : ℝ} (hr : 0 ≤ r) (hv : ∀ x, ‖v x‖ ≤ r) :
    ‖(diagonal v : Matrix n n ℂ)‖ ≤ r := by
  rw [l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hr).mpr hv

/-- The cross term: `|Tr (ρ P H (1 - P))| ≤ ‖P H (1 - P)‖ √(Tr ((1 - P) ρ))` for a state
    `ρ = R R†`. -/
lemma cross_le {R : Matrix n n ℂ} (hR : ((R * Rᴴ).trace.re) = 1) (p : n → Prop) [DecidablePred p]
    (X : Matrix n n ℂ) (hX : X = cproj p * X * (1 - cproj p)) :
    ‖(R * Rᴴ * X).trace‖ ≤ ‖X‖ * √(((1 - cproj p) * (R * Rᴴ)).trace.re) := by
  set P := cproj p
  have hPP : Pᴴ = P := by
    simp only [P, cproj, diagonal_conjTranspose]; congr 1; funext x; by_cases h : p x <;> simp [h]
  have hP2 : P * P = P := by
    simp only [P, cproj, diagonal_mul_diagonal]; congr 1; funext x; by_cases h : p x <;> simp [h]
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2]; simp
  have hQH : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPP]
  have e : (R * Rᴴ * X).trace = inner ℂ (DepthModel.vec R P) (DepthModel.vec R (X * (1 - P))) := by
    have hX' : P * (X * (1 - P)) = X := by
      calc P * (X * (1 - P)) = P * ((P * X * (1 - P)) * (1 - P)) := by rw [← hX]
        _ = (P * P) * X * ((1 - P) * (1 - P)) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hP2, hQ2, ← hX]
    rw [inner_vec, hPP, hX']
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 : ‖DepthModel.vec R P‖ ≤ 1 := by
    have := norm_vec_mul_le R P 1
    rw [Matrix.mul_one] at this
    refine this.trans ?_
    have hn : ‖DepthModel.vec R 1‖ = 1 := by
      have := norm_vec_sq R 1
      simp only [conjTranspose_one, Matrix.mul_one] at this
      rw [hR] at this
      nlinarith [norm_nonneg (DepthModel.vec R 1)]
    rw [hn, mul_one]
    exact norm_diag_le _ zero_le_one fun x => by split_ifs <;> simp
  have h2 : ‖DepthModel.vec R (X * (1 - P))‖ ≤ ‖X‖ * √(((1 - P) * (R * Rᴴ)).trace.re) := by
    refine (norm_vec_mul_le R X (1 - P)).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_)
      (norm_nonneg _))
    rw [← Real.sqrt_sq (norm_nonneg _), norm_vec_sq, hQH, hQ2, trace_mul_comm]
  calc ‖DepthModel.vec R P‖ * ‖DepthModel.vec R (X * (1 - P))‖
      ≤ 1 * (‖X‖ * √(((1 - P) * (R * Rᴴ)).trace.re)) :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma cproj_herm (p : n → Prop) [DecidablePred p] : (cproj p)ᴴ = cproj p := by
  simp only [cproj, diagonal_conjTranspose]; congr 1; funext x; by_cases h : p x <;> simp [h]

lemma cproj_sq (p : n → Prop) [DecidablePred p] : cproj p * cproj p = cproj p := by
  simp only [cproj, diagonal_mul_diagonal]; congr 1; funext x; by_cases h : p x <;> simp [h]

lemma qrt_bound {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : 0 ≤ x) :
    2 * x * √δ + δ + √2 * √x * √(√δ) ≤ 4 * (1 + x) * √(√δ) := by
  set q := √(√δ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = √δ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = δ := by rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2, Real.sq_sqrt hδ0.le]
  have hq1 : q ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 < q ^ 4 := one_lt_pow₀ h (by norm_num)
    linarith
  have hs : √2 * √x ≤ 1 + x / 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (1 - x / 2)]⟩
  rw [← hq2, ← hq4]
  have h1 : q ^ 2 ≤ q := by nlinarith
  have h2 : q ^ 4 ≤ q := by nlinarith [pow_le_one₀ hq0 hq1 (n := 3)]
  nlinarith [mul_le_mul_of_nonneg_right hs hq0]

lemma sqrt_sqrt_eq {δ : ℝ} (hδ : 0 ≤ δ) : √(√δ) = δ ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hδ]; norm_num

lemma conj_mul_conj {U : Matrix n n ℂ} (h : Uᴴ * U = 1) (f g : n → ℝ) :
    U * diagonal (fun j => (f j : ℂ)) * Uᴴ * (U * diagonal (fun j => (g j : ℂ)) * Uᴴ) =
      U * diagonal (fun j => ((f j * g j : ℝ) : ℂ)) * Uᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, h, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  push_cast; rfl

lemma conj_herm (U : Matrix n n ℂ) (f : n → ℝ) :
    (U * diagonal (fun j => (f j : ℂ)) * Uᴴ)ᴴ = U * diagonal (fun j => (f j : ℂ)) * Uᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    ← Matrix.mul_assoc]
  congr 3

lemma one_sub_cproj (p : n → Prop) [DecidablePred p] :
    1 - cproj p = diagonal fun x => if p x then (0 : ℂ) else 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; by_cases h : p x <;> simp [cproj, h]
  · simp [cproj, hxy]

/-- Jensen's inequality for the overlap `Σ √(r_a s_j) |G_aj|²` of two spectral measures. -/
lemma overlap_jensen {G : Matrix n n ℂ} (hG2 : G * Gᴴ = 1) (u v : n → ℝ)
    (hu : ∑ a, Real.exp (u a) = 1) :
    Real.exp (∑ a, ∑ j, Real.exp (u a) * Complex.normSq (G a j) * ((v j - u a) / 2)) ≤
      ∑ a, ∑ j, Real.exp (u a / 2) * Real.exp (v j / 2) * Complex.normSq (G a j) := by
  have hw : ∑ q ∈ (Finset.univ : Finset (n × n)),
      Real.exp (u q.1) * Complex.normSq (G q.1 q.2) = 1 := by
    rw [← Finset.univ_product_univ, Finset.sum_product, ← hu]
    refine Finset.sum_congr rfl fun a _ => ?_
    show ∑ j, Real.exp (u a) * Complex.normSq (G a j) = Real.exp (u a)
    rw [← Finset.mul_sum, row_sum hG2 a, mul_one]
  have J := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (n × n)))
    (w := fun q => Real.exp (u q.1) * Complex.normSq (G q.1 q.2))
    (p := fun q => (v q.2 - u q.1) / 2)
    (fun q _ => mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)) hw
    (fun q _ => Set.mem_univ _)
  simp only [smul_eq_mul] at J
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product] at J
  refine J.trans (le_of_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_))
  have e : Real.exp (u a) * Real.exp ((v j - u a) / 2) =
      Real.exp (u a / 2) * Real.exp (v j / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination Complex.normSq (G a j) * e

/-- **Lemma B.3 (thermal state of the projected Hamiltonian).** Let `P` be the coordinate
    projector onto `p`, with `Tr ((1 - P) ρ) ≤ δ < 1` for the Gibbs state `ρ` of `H`, and
    `θ ≥ ‖P H (1 - P)‖`. Then `Z_P = Tr (P e^{-βPHP} P)` satisfies
    `|Z - Z_P| ≤ 4(1 + βθ) δ^{1/4} Z`, and `σ_P = P e^{-βPHP} P / Z_P` satisfies
    `|Tr (O (ρ - σ_P))| ≤ (2δ + 4√2 √(βθ) δ^{1/4}) ‖O‖` for every `O`. -/
theorem projected_gibbs [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {β δ θ : ℝ}
    (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1) (p : n → Prop) [DecidablePred p]
    (htail : ((1 - cproj p) * gibbs H β).trace.re ≤ δ)
    (hθ : ‖cproj p * H * (1 - cproj p)‖ ≤ θ) :
    |(heat H β).trace.re - (pheat H β (cproj p)).trace.re| ≤
        4 * (1 + β * θ) * δ ^ (1 / 4 : ℝ) * (heat H β).trace.re ∧
      ∀ O : Matrix n n ℂ, ‖(O * (gibbs H β -
        ((pheat H β (cproj p)).trace)⁻¹ • pheat H β (cproj p))).trace‖ ≤
          (2 * δ + 4 * √2 * √(β * θ) * δ ^ (1 / 4 : ℝ)) * ‖O‖ := by
  set P := cproj p with hPdef
  obtain ⟨V, hV1, hV2, hHs, hz⟩ := spectral hH
  set lam := hH.eigenvalues
  obtain ⟨W, μ, hW1, hW2, hHb, hsupp⟩ := adapted p hH
  set G := Vᴴ * W with hGdef
  have hG1 : Gᴴ * G = 1 := by
    simp only [G, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V, hV2, Matrix.one_mul, hW1]
  have hG2 : G * Gᴴ = 1 := by
    simp only [G, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W, hW2, Matrix.one_mul, hV1]
  -- the adapted eigenvalues are diagonal entries of `H` in the rotated basis
  have hμ : ∀ j, μ j = ∑ a, Complex.normSq (G a j) * lam a := by
    intro j
    have h1 : (Wᴴ * blockDiag p H * W) j j = μ j := by
      have : Wᴴ * (W * diagonal (fun j => (μ j : ℂ)) * Wᴴ) * W =
          diagonal (fun j => (μ j : ℂ)) := by
        simp only [Matrix.mul_assoc]
        rw [hW1, Matrix.mul_one, ← Matrix.mul_assoc, hW1, Matrix.one_mul]
      rw [hHb, this, diagonal_apply_eq]
    have h2 : (Wᴴ * blockDiag p H * W) j j = (Wᴴ * H * W) j j := by
      simp only [Matrix.mul_apply, blockDiag, Matrix.of_apply, conjTranspose_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : (p y ↔ p j)
      · congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : (p x ↔ p j)
        · have hxy : (p y ↔ p x) := by tauto
          simp only [hxy, ite_true]
        · rw [hsupp x j hx]; simp
      · rw [hsupp y j hy, mul_zero, mul_zero]
    have h3 : (Wᴴ * H * W) j j = ((∑ a, Complex.normSq (G a j) * lam a : ℝ) : ℂ) := by
      have e : Wᴴ * H * W = Gᴴ * diagonal (fun a => (lam a : ℂ)) * G := by
        rw [hHs]; simp only [G, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      have e2 : Gᴴ * diagonal (fun a => (lam a : ℂ)) =
          Matrix.of fun j a => star (G a j) * lam a := by
        ext j a; simp only [mul_diagonal, conjTranspose_apply, Matrix.of_apply]
      rw [e, e2]
      simp only [Matrix.mul_apply, Matrix.of_apply, Complex.star_def]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]; ring
    have := h1.symm.trans (h2.trans h3)
    exact_mod_cast this
  set Z := ∑ a, Real.exp (-(β * lam a)) with hZdef
  set Zb := ∑ j, Real.exp (-(β * μ j)) with hZbdef
  set ZP := ∑ j, if p j then Real.exp (-(β * μ j)) else 0 with hZPdef
  have hZpos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZbpos : 0 < Zb := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZbZ : Zb ≤ Z := peierls hG1 hG2 lam μ hμ β
  have hZPZb : ZP ≤ Zb := Finset.sum_le_sum fun j _ => by
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hheat : (heat H β).trace.re = Z := by
    rw [hz, trace_conj hV1, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show -(β : ℂ) * (lam a : ℂ) = ((-(β * lam a) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  -- the projector in the adapted basis
  set D1 : Matrix n n ℂ := diagonal fun j => if p j then 1 else 0 with hD1
  have hPW : P * W = W * D1 := by
    ext x j
    simp only [P, cproj, D1, diagonal_mul, mul_diagonal]
    by_cases hx : p x <;> by_cases hj : p j
    · simp [hx, hj]
    · simp [hx, hj, hsupp x j (by tauto)]
    · simp [hx, hj, hsupp x j (by tauto)]
    · simp [hx, hj]
  have hD1H : D1ᴴ = D1 := by
    simp only [D1, diagonal_conjTranspose]; congr 1; funext x; by_cases h : p x <;> simp [h]
  have hWP : Wᴴ * P = D1 * Wᴴ := by
    have := congrArg conjTranspose hPW
    simp only [conjTranspose_mul, hD1H] at this
    rw [← this, hPdef, cproj_herm]
  have hconj : ∀ f : n → ℂ, P * (W * diagonal f * Wᴴ) * P =
      W * diagonal (fun j => if p j then f j else 0) * Wᴴ := by
    intro f
    calc P * (W * diagonal f * Wᴴ) * P = (P * W) * diagonal f * (Wᴴ * P) := by
          simp only [Matrix.mul_assoc]
      _ = W * (D1 * diagonal f * D1) * Wᴴ := by rw [hPW, hWP]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hD1, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 3; funext j; by_cases h : p j <;> simp [h]
  have hPHP : P * H * P = W * diagonal (fun j => ((if p j then μ j else 0 : ℝ) : ℂ)) * Wᴴ := by
    have e1 : P * H * P = P * blockDiag p H * P := by
      ext x y
      simp only [P, cproj, diagonal_mul, mul_diagonal, blockDiag, Matrix.of_apply]
      by_cases hx : p x <;> by_cases hy : p y <;> simp [hx, hy]
    rw [e1, hHb, hconj]
    congr 3; funext j; by_cases h : p j <;> simp [h]
  have hpheat : pheat H β P =
      W * diagonal (fun j => ((if p j then Real.exp (-(β * μ j)) else 0 : ℝ) : ℂ)) * Wᴴ := by
    rw [pheat, hPHP, heat_conj hW1 hW2, hconj]
    congr 3; funext j
    by_cases h : p j
    · simp only [h, ite_true]; push_cast; ring_nf
    · simp [h]
  have hZP : (pheat H β P).trace = (ZP : ℂ) := by
    rw [hpheat, trace_conj hW1, trace_diagonal, hZPdef, Complex.ofReal_sum]
  have hP2 : P * P = P := cproj_sq p
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2]; simp
  have hPZ : 0 < ZP := by
    obtain ⟨x, hx⟩ : ∃ x, p x := by
      by_contra hne
      have h0 : P = 0 := by
        have hn : ∀ x, ¬p x := fun x hx => hne ⟨x, hx⟩
        ext x y; simp [P, cproj, hn]
      rw [h0, sub_zero, Matrix.one_mul, trace_gibbs hH, Complex.one_re] at htail
      linarith
    refine lt_of_lt_of_le (Real.exp_pos (-(β * μ x))) ?_
    have := Finset.single_le_sum (f := fun j => if p j then Real.exp (-(β * μ j)) else 0)
      (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ x)
    simp only [hx, ite_true] at this
    exact this
  -- the Gibbs states as squares
  have hheatV : heat H β = V * diagonal (fun a => ((Real.exp (-(β * lam a)) : ℝ) : ℂ)) * Vᴴ := by
    rw [hz]; congr 3; funext a; push_cast; ring_nf
  have htrZ : (heat H β).trace = (Z : ℂ) := by
    rw [hheatV, trace_conj hV1, trace_diagonal, hZdef, Complex.ofReal_sum]
  set u : n → ℝ := fun a => -(β * lam a) - Real.log Z with hudef
  set v : n → ℝ := fun j => -(β * μ j) - Real.log Zb with hvdef
  have hu : ∀ a, Real.exp (u a) = Real.exp (-(β * lam a)) / Z := fun a => by
    show Real.exp (-(β * lam a) - Real.log Z) = _
    rw [Real.exp_sub, Real.exp_log hZpos]
  have hv : ∀ j, Real.exp (v j) = Real.exp (-(β * μ j)) / Zb := fun j => by
    show Real.exp (-(β * μ j) - Real.log Zb) = _
    rw [Real.exp_sub, Real.exp_log hZbpos]
  have hsu : ∑ a, Real.exp (u a) = 1 := by
    simp only [hu]; rw [← Finset.sum_div]; exact div_self hZpos.ne'
  have hsv : ∑ j, Real.exp (v j) = 1 := by
    simp only [hv]; rw [← Finset.sum_div]; exact div_self hZbpos.ne'
  have hgibbs : gibbs H β = V * diagonal (fun a => ((Real.exp (u a) : ℝ) : ℂ)) * Vᴴ := by
    have e : (fun a => ((Real.exp (u a) : ℝ) : ℂ)) =
        (Z : ℂ)⁻¹ • fun a => ((Real.exp (-(β * lam a)) : ℝ) : ℂ) := by
      funext a; rw [hu, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [gibbs, htrZ, hheatV, e, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  set ρb : Matrix n n ℂ := W * diagonal (fun j => ((Real.exp (v j) : ℝ) : ℂ)) * Wᴴ with hρb
  have htrb : ρb.trace = 1 := by
    rw [hρb, trace_conj hW1, trace_diagonal, ← Complex.ofReal_sum, hsv, Complex.ofReal_one]
  set Rm : Matrix n n ℂ := V * diagonal (fun a => ((Real.exp (u a / 2) : ℝ) : ℂ)) * Vᴴ
    with hRm
  set Sm : Matrix n n ℂ := W * diagonal (fun j => ((Real.exp (v j / 2) : ℝ) : ℂ)) * Wᴴ
    with hSm
  have hhalf : ∀ t : ℝ, Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := fun t => by
    rw [← Real.exp_add, add_halves]
  have hRR : Rm * Rm = gibbs H β := by
    rw [hRm, conj_mul_conj hV1, hgibbs]; simp only [hhalf]
  have hSS : Sm * Sm = ρb := by
    rw [hSm, conj_mul_conj hW1, hρb]; simp only [hhalf]
  have hRH : Rmᴴ = Rm := conj_herm V _
  have hSH : Smᴴ = Sm := conj_herm W _
  have hρH : (gibbs H β)ᴴ = gibbs H β := by rw [← hRR, conjTranspose_mul, hRH]
  have hR1 : ‖DepthModel.vec 1 Rm‖ = 1 := by
    have h := norm_vec_one_sq Rm
    rw [hRH, hRR, trace_gibbs hH, Complex.one_re] at h
    nlinarith [norm_nonneg (DepthModel.vec 1 Rm)]
  have hS1 : ‖DepthModel.vec 1 Sm‖ = 1 := by
    have h := norm_vec_one_sq Sm
    rw [hSH, hSS, htrb, Complex.one_re] at h
    nlinarith [norm_nonneg (DepthModel.vec 1 Sm)]
  set A := ∑ a, ∑ j, Real.exp (u a / 2) * Real.exp (v j / 2) * Complex.normSq (G a j) with hAdef
  have hA : (Rm * Sm).trace = (A : ℂ) := by
    rw [hRm, hSm, trace_two, ← hGdef]
  set d := ‖DepthModel.vec 1 (Rm - Sm)‖ with hddef
  have hd2 : d ^ 2 = 2 - 2 * A := by
    have e : (Rm - Sm) * (Rm - Sm) = Rm * Rm - Rm * Sm - Sm * Rm + Sm * Sm := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hddef, norm_vec_one_sq, conjTranspose_sub, hRH, hSH, e, trace_add, trace_sub, trace_sub,
      trace_mul_comm Sm Rm, hRR, hSS, trace_gibbs hH, htrb, hA]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]; ring
  -- the energy shift `E = Tr ρ (H_bd - H)` and Jensen
  set E := (gibbs H β * blockDiag p H).trace.re - (gibbs H β * H).trace.re with hEdef
  have hEb : (gibbs H β * blockDiag p H).trace.re =
      ∑ a, ∑ j, Real.exp (u a) * Complex.normSq (G a j) * μ j := by
    rw [hgibbs, hHb, trace_two, ← hGdef, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  have hE0 : (gibbs H β * H).trace.re = ∑ a, Real.exp (u a) * lam a := by
    rw [hgibbs]
    conv_lhs => rw [hHs]
    rw [conj_mul_conj hV1, trace_conj hV1, trace_diagonal, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  have hrow : ∀ a, ∑ j, Real.exp (u a) * Complex.normSq (G a j) * lam a =
      Real.exp (u a) * lam a := by
    intro a
    calc ∑ j, Real.exp (u a) * Complex.normSq (G a j) * lam a =
        Real.exp (u a) * lam a * ∑ j, Complex.normSq (G a j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [row_sum hG2 a, mul_one]
  have hexp : ∑ a, ∑ j, Real.exp (u a) * Complex.normSq (G a j) * ((v j - u a) / 2) =
      (-(β * E) + (Real.log Z - Real.log Zb)) / 2 := by
    have e1 : ∀ a j, Real.exp (u a) * Complex.normSq (G a j) * ((v j - u a) / 2) =
        (-(β * (Real.exp (u a) * Complex.normSq (G a j) * μ j)) +
          β * (Real.exp (u a) * Complex.normSq (G a j) * lam a) +
          (Real.log Z - Real.log Zb) * (Real.exp (u a) * Complex.normSq (G a j))) / 2 := by
      intro a j; simp only [hudef, hvdef]; ring
    simp only [e1, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hrow, row_sum hG2, mul_one, hsu]
    rw [hEdef, hEb, hE0]; ring
  have hJ : Real.exp ((-(β * E) + (Real.log Z - Real.log Zb)) / 2) ≤ A := by
    rw [← hexp]; exact overlap_jensen hG2 u v hsu
  have hd0 : 0 ≤ d := norm_nonneg _
  have hA1 : A ≤ 1 := by nlinarith [sq_nonneg d]
  have hlog : Real.log Zb ≤ Real.log Z := Real.log_le_log hZbpos hZbZ
  have hX0 : Real.log Z - Real.log Zb ≤ β * E := by
    have h1 := Real.exp_le_one_iff.mp (hJ.trans hA1)
    linarith
  have hd2E : d ^ 2 ≤ β * E := by
    have h1 : Real.exp (-(β * E) / 2) ≤ A :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) hJ
    have h2 := Real.add_one_le_exp (-(β * E) / 2)
    linarith
  have hZbZ' : Z - Zb ≤ β * E * Z := by
    have h2 : Real.exp (-(β * E)) ≤ Zb / Z := by
      rw [← Real.exp_log (div_pos hZbpos hZpos), Real.log_div hZbpos.ne' hZpos.ne']
      exact Real.exp_le_exp.mpr (by linarith)
    have h3 := Real.add_one_le_exp (-(β * E))
    have h4 : 1 - β * E ≤ Zb / Z := by linarith
    rw [le_div_iff₀ hZpos] at h4
    linarith
  -- the cross term `P H (1 - P)`
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hθ
  set X := P * H * (1 - P) with hXdef
  have hQ : 1 - P = diagonal fun x => if p x then (0 : ℂ) else 1 := by
    rw [hPdef]; exact one_sub_cproj p
  have hQH : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPdef, cproj_herm]
  have hXH : Xᴴ = (1 - P) * H * P := by
    rw [hXdef, conjTranspose_mul, conjTranspose_mul, hQH, hH.eq, hPdef, cproj_herm,
      Matrix.mul_assoc]
  have hblock : blockDiag p H - H = -(X + Xᴴ) := by
    rw [hXH, hXdef, hQ, hPdef]
    ext x y
    simp only [blockDiag, cproj, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.of_apply, diagonal_mul, mul_diagonal]
    by_cases hx : p x <;> by_cases hy : p y <;> simp [hx, hy]
  have hcross : ‖(gibbs H β * X).trace‖ ≤ θ * √δ := by
    have hX : X = cproj p * X * (1 - cproj p) := by
      rw [← hPdef, hXdef]
      calc P * H * (1 - P) = (P * P) * H * ((1 - P) * (1 - P)) := by rw [hP2, hQ2]
        _ = P * (P * H * (1 - P)) * (1 - P) := by simp only [Matrix.mul_assoc]
    have h := cross_le (R := Rm) (by rw [hRH, hRR, trace_gibbs hH, Complex.one_re]) p X hX
    rw [hRH, hRR] at h
    exact h.trans (mul_le_mul hθ (Real.sqrt_le_sqrt htail) (Real.sqrt_nonneg _) hθ0)
  have hE : E ≤ 2 * θ * √δ := by
    have e : E = -((gibbs H β * X).trace + (gibbs H β * Xᴴ).trace).re := by
      rw [hEdef, ← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub, hblock, Matrix.mul_neg,
        trace_neg, Matrix.mul_add, trace_add, Complex.neg_re]
    have h2 : ‖(gibbs H β * Xᴴ).trace‖ = ‖(gibbs H β * X).trace‖ := by
      have : gibbs H β * Xᴴ = (X * gibbs H β)ᴴ := by
        rw [conjTranspose_mul X (gibbs H β), hρH]
      rw [this, trace_conjTranspose, norm_star, trace_mul_comm]
    have h3 := Complex.abs_re_le_norm ((gibbs H β * X).trace + (gibbs H β * Xᴴ).trace)
    have h4 := norm_add_le (gibbs H β * X).trace (gibbs H β * Xᴴ).trace
    have h5 := (abs_le.mp h3).1
    rw [e]
    linarith
  have hdE : d ≤ √2 * √(β * θ) * √(√δ) := by
    have h1 : d ≤ √(β * E) := by
      have := Real.abs_le_sqrt hd2E
      rwa [abs_of_nonneg hd0] at this
    have h2 : β * E ≤ 2 * (β * θ) * √δ := by
      have h := mul_le_mul_of_nonneg_left hE hβ.le
      linarith
    refine h1.trans ((Real.sqrt_le_sqrt h2).trans (le_of_eq ?_))
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  -- from `ρ` to `ρ_bd`, and the weight of `ρ_bd` outside `P`
  have hO1 : ∀ O : Matrix n n ℂ, ‖(O * (gibbs H β - ρb)).trace‖ ≤ 2 * ‖O‖ * d := by
    intro O; rw [← hRR, ← hSS]; exact trace_sq_sub_le hSH hR1 hS1 O
  have hPb : (P * ρb).trace = ((ZP / Zb : ℝ) : ℂ) := by
    have : (P * ρb).trace = (P * ρb * P).trace := by
      rw [trace_mul_comm (P * ρb) P, ← Matrix.mul_assoc P P ρb, hP2]
    rw [this, hρb, hconj, trace_conj hW1, trace_diagonal, hZPdef, Finset.sum_div,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : p j <;> simp [h, hv]
  have hQb : 1 - ZP / Zb ≤ δ + d := by
    set O : Matrix n n ℂ := (1 - P) - (1 / 2 : ℂ) • (1 : Matrix n n ℂ) with hOdef
    have hOd : O = diagonal fun x => if p x then (-1 / 2 : ℂ) else 1 / 2 := by
      rw [hOdef, hQ]; ext x y
      by_cases hxy : x = y
      · subst hxy; by_cases h : p x <;> simp [h] <;> norm_num
      · simp [hxy]
    have hOn : ‖O‖ ≤ 1 / 2 := by
      rw [hOd]; refine norm_diag_le _ (by norm_num) fun x => ?_
      by_cases h : p x <;> simp [h]
    have e : (O * (gibbs H β - ρb)).trace =
        ((1 - P) * gibbs H β).trace - ((1 - P) * ρb).trace := by
      rw [hOdef, Matrix.sub_mul, trace_sub, Matrix.smul_mul, Matrix.one_mul, trace_smul,
        trace_sub, trace_gibbs hH, htrb, sub_self, smul_zero, sub_zero, Matrix.mul_sub, trace_sub]
    have key := hO1 O
    rw [e] at key
    have hQρb : ((1 - P) * ρb).trace.re = 1 - ZP / Zb := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, htrb, hPb, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re]
    have h3 := (abs_le.mp ((Complex.abs_re_le_norm _).trans key)).1
    rw [Complex.sub_re, hQρb] at h3
    have h4 := mul_le_mul_of_nonneg_right hOn hd0
    linarith
  have hQb' : Zb - ZP ≤ Zb * (δ + d) := by
    have h1 := mul_le_mul_of_nonneg_left hQb hZbpos.le
    have h2 : Zb * (ZP / Zb) = ZP := mul_div_cancel₀ ZP hZbpos.ne'
    linarith
  have hb := qrt_bound hδ0 hδ1 (mul_nonneg hβ.le hθ0)
  have hβE : β * E ≤ 2 * (β * θ) * √δ := by
    have h := mul_le_mul_of_nonneg_left hE hβ.le
    linarith
  refine ⟨?_, ?_⟩
  · rw [hheat, show (pheat H β P).trace.re = ZP by rw [hZP, Complex.ofReal_re],
      abs_of_nonneg (by linarith), ← sqrt_sqrt_eq hδ0.le]
    have h1 : Zb * (δ + d) ≤ Z * (δ + d) := mul_le_mul_of_nonneg_right hZbZ (by positivity)
    have h2 : Z * (β * E + δ + d) ≤ Z * (2 * (β * θ) * √δ + δ + √2 * √(β * θ) * √(√δ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hZpos.le
    have h3 := mul_le_mul_of_nonneg_left hb hZpos.le
    linarith
  · intro O
    rw [hZP, hpheat]
    have hσ : (ZP : ℂ)⁻¹ • (W * diagonal (fun j =>
        ((if p j then Real.exp (-(β * μ j)) else 0 : ℝ) : ℂ)) * Wᴴ) =
        W * diagonal (fun j => ((if p j then Real.exp (-(β * μ j)) / ZP else 0 : ℝ) : ℂ)) * Wᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 3; funext j
      by_cases h : p j
      · simp only [h, ite_true, Pi.smul_apply, smul_eq_mul]; push_cast; ring
      · simp [h]
    have hc : ρb - W * diagonal (fun j =>
        ((if p j then Real.exp (-(β * μ j)) / ZP else 0 : ℝ) : ℂ)) * Wᴴ =
        W * diagonal (fun j => ((Real.exp (v j) -
          (if p j then Real.exp (-(β * μ j)) / ZP else 0) : ℝ) : ℂ)) * Wᴴ := by
      rw [hρb, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      congr 3; funext j; push_cast; ring
    rw [hσ, show gibbs H β - W * diagonal (fun j =>
        ((if p j then Real.exp (-(β * μ j)) / ZP else 0 : ℝ) : ℂ)) * Wᴴ =
        (gibbs H β - ρb) + (ρb - W * diagonal (fun j =>
        ((if p j then Real.exp (-(β * μ j)) / ZP else 0 : ℝ) : ℂ)) * Wᴴ) by abel,
      Matrix.mul_add, trace_add, hc]
    have hcj : ∀ j, |Real.exp (v j) - (if p j then Real.exp (-(β * μ j)) / ZP else 0)| =
        (if p j then Real.exp (-(β * μ j)) else 0) * (1 / ZP - 1 / Zb) +
          (if p j then 0 else Real.exp (-(β * μ j))) / Zb := by
      intro j
      rw [hv]
      by_cases h : p j
      · simp only [h, ite_true, zero_div, add_zero]
        have : Real.exp (-(β * μ j)) / Zb ≤ Real.exp (-(β * μ j)) / ZP :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hPZ hZPZb
        rw [abs_of_nonpos (by linarith)]
        ring
      · simp only [h, ite_false, sub_zero, zero_mul, zero_add]
        exact abs_of_nonneg (div_nonneg (Real.exp_pos _).le hZbpos.le)
    have hcomp : ∑ j, (if p j then 0 else Real.exp (-(β * μ j))) = Zb - ZP := by
      rw [hZbdef, hZPdef, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hsum : ∑ j, |Real.exp (v j) - (if p j then Real.exp (-(β * μ j)) / ZP else 0)| =
        2 * (1 - ZP / Zb) := by
      rw [Finset.sum_congr rfl fun j _ => hcj j, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_div, hcomp, ← hZPdef]
      field_simp
      ring
    have h1 := hO1 O
    have h2 := trace_conj_le hW1 (fun j => Real.exp (v j) -
      (if p j then Real.exp (-(β * μ j)) / ZP else 0)) O
    rw [hsum] at h2
    have h3 := norm_add_le (O * (gibbs H β - ρb)).trace (O * (W * diagonal (fun j =>
      ((Real.exp (v j) - (if p j then Real.exp (-(β * μ j)) / ZP else 0) : ℝ) : ℂ)) * Wᴴ)).trace
    have hO0 := norm_nonneg O
    have h4 : ‖O‖ * (2 * (1 - ZP / Zb)) ≤ ‖O‖ * (2 * (δ + d)) :=
      mul_le_mul_of_nonneg_left (by linarith) hO0
    have h5 : ‖O‖ * d ≤ ‖O‖ * (√2 * √(β * θ) * √(√δ)) := mul_le_mul_of_nonneg_left hdE hO0
    rw [← sqrt_sqrt_eq hδ0.le]
    linarith

namespace DepthModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {M : DepthModel n ι}

lemma comm_mul {P A B : Matrix n n ℂ} (hA : P * A = A * P) (hB : P * B = B * P) :
    P * (A * B) = A * B * P := by
  rw [← Matrix.mul_assoc P A B, hA, Matrix.mul_assoc A P B, hB, ← Matrix.mul_assoc A B P]

lemma K_num (i : ι) : M.K * M.num i = M.num i * M.K := by
  have h1 : M.K * (M.a i)ᴴ = (M.a i)ᴴ * M.K := by
    have := congrArg conjTranspose (M.K_comm i)
    rw [conjTranspose_mul, conjTranspose_mul, M.K_herm.eq] at this
    exact this.symm
  rw [DepthModel.num, ← Matrix.mul_assoc M.K, h1, Matrix.mul_assoc (M.a i)ᴴ M.K, M.K_comm i,
    ← Matrix.mul_assoc]

lemma X_num (i j : ι) : M.X i * M.num j = M.num j * M.X i := by
  rw [DepthModel.num, ← Matrix.mul_assoc (M.X i), M.X_antiH, Matrix.neg_mul,
    Matrix.mul_assoc (M.a j)ᴴ (M.X i) (M.a j), M.X_anti, Matrix.mul_neg, neg_neg,
    ← Matrix.mul_assoc]

lemma num_herm (j : ι) : (M.num j)ᴴ = M.num j := by
  rw [DepthModel.num, conjTranspose_mul, conjTranspose_conjTranspose]

lemma XH_num (i j : ι) : (M.X i)ᴴ * M.num j = M.num j * (M.X i)ᴴ := by
  have := congrArg conjTranspose (M.X_num i j)
  rwa [conjTranspose_mul, conjTranspose_mul, num_herm, eq_comm] at this

namespace Frame

variable (Φ : M.Frame) (h : ℕ → ℝ)

lemma proj_herm (T : ℝ) : (Φ.proj h T)ᴴ = Φ.proj h T := by
  rw [Frame.proj, diagonal_conjTranspose]; congr 1; funext x
  by_cases hx : Φ.D h x ≤ T <;> simp [hx]

lemma proj_sq (T : ℝ) : Φ.proj h T * Φ.proj h T = Φ.proj h T := by
  rw [Frame.proj, diagonal_mul_diagonal]; congr 1; funext x
  by_cases hx : Φ.D h x ≤ T <;> simp [hx]

lemma proj_comm {Y : Matrix n n ℂ} (T : ℝ) (hY : ∀ x y, Y x y ≠ 0 → Φ.D h x = Φ.D h y) :
    Φ.proj h T * Y = Y * Φ.proj h T := by
  ext x y
  simp only [Frame.proj, diagonal_mul, mul_diagonal]
  by_cases hxy : Y x y = 0
  · simp [hxy]
  · rw [hY x y hxy]; exact mul_comm _ _

lemma occ_eq_of_comm {Y : Matrix n n ℂ} (hY : ∀ i, M.num i * Y = Y * M.num i) {x y : n}
    (hxy : Y x y ≠ 0) : Φ.occ x = Φ.occ y := by
  ext i
  have e := congrFun (congrFun (hY i) x) y
  rw [DepthModel.num, Φ.num, diagonal_mul, mul_diagonal] at e
  clear hY
  by_cases h1 : i ∈ Φ.occ x <;> by_cases h2 : i ∈ Φ.occ y <;> simp_all

lemma proj_of_num {Y : Matrix n n ℂ} (hY : ∀ i, M.num i * Y = Y * M.num i) (T : ℝ) :
    Φ.proj h T * Y = Y * Φ.proj h T :=
  Φ.proj_comm h T fun _ _ hxy => by rw [Frame.D, Frame.D, Φ.occ_eq_of_comm hY hxy]

/-- `a_i` moves a basis state with `i` occupied to the one with `i` empty. -/
lemma a_supp (i : ι) {x y : n} (hxy : M.a i x y ≠ 0) :
    i ∉ Φ.occ x ∧ Φ.occ y = insert i (Φ.occ x) := by
  have h0 : M.a i * M.a i = 0 := by
    ext x y
    have := congrFun (congrFun (M.anti i i) x) y
    simp only [Matrix.neg_apply] at this
    simp only [Matrix.zero_apply]
    linear_combination this / 2
  have hni : M.num i * M.a i = 0 := by
    rw [DepthModel.num, Matrix.mul_assoc, h0, Matrix.mul_zero]
  have hin : M.a i * M.num i = M.a i := by
    have hc : (M.a i)ᴴ * M.a i + M.a i * (M.a i)ᴴ = 1 := by simpa using M.car i i
    have e : M.a i * (M.a i)ᴴ = 1 - (M.a i)ᴴ * M.a i := eq_sub_of_add_eq' hc
    rw [DepthModel.num, ← Matrix.mul_assoc, e, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc (M.a i)ᴴ, h0, Matrix.mul_zero, sub_zero]
  have hnj : ∀ j, j ≠ i → M.num j * M.a i = M.a i * M.num j := by
    intro j hji
    have hc : (M.a j)ᴴ * M.a i + M.a i * (M.a j)ᴴ = 0 := by simpa [hji] using M.car j i
    have h1 : (M.a j)ᴴ * M.a i = -(M.a i * (M.a j)ᴴ) := eq_neg_of_add_eq_zero_left hc
    rw [DepthModel.num, Matrix.mul_assoc (M.a j)ᴴ (M.a j) (M.a i), M.anti j i,
      Matrix.mul_neg, ← Matrix.mul_assoc (M.a j)ᴴ (M.a i) (M.a j), h1, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]
  have e1 := congrFun (congrFun hni x) y
  rw [DepthModel.num, Φ.num, diagonal_mul, Matrix.zero_apply] at e1
  have e2 := congrFun (congrFun hin x) y
  rw [DepthModel.num, Φ.num, mul_diagonal] at e2
  have hx : i ∉ Φ.occ x := by
    intro hx; simp only [hx, ite_true, one_mul] at e1; exact hxy e1
  have hy : i ∈ Φ.occ y := by
    by_contra hy; simp only [hy, ite_false, mul_zero] at e2; exact hxy e2.symm
  refine ⟨hx, ?_⟩
  ext j
  by_cases hji : j = i
  · subst hji; simp [hy]
  · have e3 := congrFun (congrFun (hnj j hji) x) y
    rw [DepthModel.num, Φ.num, diagonal_mul, mul_diagonal] at e3
    rw [Finset.mem_insert, or_iff_right hji]
    clear hnj hni hin e1 e2
    by_cases h1 : j ∈ Φ.occ x <;> by_cases h2 : j ∈ Φ.occ y <;> simp_all

lemma proj_a (hh1 : h 1 = 0) (T : ℝ) (i : ι) (hi : M.depth i = 1) :
    Φ.proj h T * M.a i = M.a i * Φ.proj h T :=
  Φ.proj_comm h T fun _ _ hxy => by
    obtain ⟨hx, hy⟩ := Φ.a_supp i hxy
    rw [Frame.D, Frame.D, hy, M.hI_insert h hx, hi, hh1, add_zero]

lemma proj_aH (hh1 : h 1 = 0) (T : ℝ) (i : ι) (hi : M.depth i = 1) :
    Φ.proj h T * (M.a i)ᴴ = (M.a i)ᴴ * Φ.proj h T := by
  have := congrArg conjTranspose (Φ.proj_a h hh1 T i hi)
  rwa [conjTranspose_mul, conjTranspose_mul, Φ.proj_herm, eq_comm] at this

lemma proj_hybH (hh1 : h 1 = 0) (T : ℝ) : Φ.proj h T * M.hybH = M.hybH * Φ.proj h T := by
  rw [hybH, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : M.depth i = 1
  · rw [Matrix.mul_add, Matrix.add_mul,
      comm_mul (Φ.proj_aH h hh1 T i hi) (Φ.proj_of_num h (fun j => (M.X_num i j).symm) T),
      comm_mul (Φ.proj_of_num h (fun j => (M.XH_num i j).symm) T) (Φ.proj_a h hh1 T i hi)]
  · rw [M.X_depth i hi]; simp

/-- Only the quadratic bath term connects `𝕊` to its complement: `P_𝕊` commutes with `K` and
    with the hybridization when `h_1 = 0`. -/
lemma proj_H (hh1 : h 1 = 0) (T : ℝ) :
    Φ.proj h T * M.H * (1 - Φ.proj h T) = Φ.proj h T * M.bathH * (1 - Φ.proj h T) := by
  have hK : Φ.proj h T * M.K = M.K * Φ.proj h T :=
    Φ.proj_of_num h (fun i => (K_num i).symm) T
  have h0 : Φ.proj h T * (1 - Φ.proj h T) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Φ.proj_sq, sub_self]
  rw [DepthModel.H, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hK,
    Φ.proj_hybH h hh1 T, Matrix.mul_assoc M.K, h0, Matrix.mul_assoc M.hybH, h0, Matrix.mul_zero,
    Matrix.mul_zero, zero_add, add_zero]

lemma norm_cross_le (T : ℝ) (Y : Matrix n n ℂ) :
    ‖Φ.proj h T * Y * (1 - Φ.proj h T)‖ ≤ ‖Y‖ := by
  have h1 : ‖Φ.proj h T‖ ≤ 1 := by
    rw [Frame.proj]; exact norm_diag_le _ zero_le_one fun x => by split_ifs <;> simp
  have h2 : ‖1 - Φ.proj h T‖ ≤ 1 := by
    rw [show 1 - Φ.proj h T = diagonal fun x => if Φ.D h x ≤ T then (0 : ℂ) else 1 from
      one_sub_cproj (fun x => Φ.D h x ≤ T)]
    exact norm_diag_le _ zero_le_one fun x => by split_ifs <;> simp
  calc ‖Φ.proj h T * Y * (1 - Φ.proj h T)‖ ≤ ‖Φ.proj h T‖ * ‖Y‖ * ‖1 - Φ.proj h T‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
          (norm_nonneg _))
    _ ≤ 1 * ‖Y‖ * 1 := by gcongr
    _ = ‖Y‖ := by ring

include Φ in
lemma norm_a_le (i : ι) : ‖M.a i‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (M.a i)
  rw [Φ.num] at h
  have h1 : ‖(diagonal fun x => if i ∈ Φ.occ x then (1 : ℂ) else 0)‖ ≤ 1 :=
    norm_diag_le _ zero_le_one fun x => by split_ifs <;> simp
  rw [h] at h1
  nlinarith [norm_nonneg (M.a i)]

include Φ in
/-- A crude bound on the quadratic bath term, `‖Σ E_ij a_i† a_j‖ ≤ |β|² J`. -/
lemma norm_bathH_le : ‖M.bathH‖ ≤ (Fintype.card ι : ℝ) ^ 2 * M.J := by
  have hE : ∀ i j, ‖M.E i j • ((M.a i)ᴴ * M.a j)‖ ≤ M.J := by
    intro i j
    have h1 : ‖(M.a i)ᴴ * M.a j‖ ≤ 1 := by
      refine (l2_opNorm_mul _ _).trans ?_
      rw [l2_opNorm_conjTranspose]
      nlinarith [Φ.norm_a_le i, Φ.norm_a_le j, norm_nonneg (M.a i), norm_nonneg (M.a j)]
    have h2 : ‖M.E i j‖ ≤ M.J := (norm_apply_le_l2_opNorm _ i j).trans M.E_norm
    refine (norm_smul_le _ _).trans ?_
    nlinarith [norm_nonneg (M.E i j), norm_nonneg ((M.a i)ᴴ * M.a j)]
  calc ‖M.bathH‖ ≤ ∑ i, ∑ j, ‖M.E i j • ((M.a i)ᴴ * M.a j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, M.J :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hE i j
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
        ring

end Frame

/-- **Corollary 6.4 (compression of the thermal state).** Let `Θ ≥ ‖Σ E_ij a_i† a_j‖`
    (e.g. `Θ = |β|² J`, `Frame.norm_bathH_le`), `0 < δ < 1`, `q = (δ / (4(1 + βΘ)))⁴`, and
    `T ≥ 4 log(2/q) + 2 log(e^{8κ}(1 + 4ηe^η/(eβω)))` for the capped depth `h_d = min(d - 1, τ)`.
    Then `𝕊 = {x : D(x) ≤ T}` has at most `e^{8T + 3χ}` elements, `Tr((1 - P_𝕊) ρ) ≤ δ`,
    `|Z - Z_𝕊| ≤ δ Z` and `|Tr(O(ρ - σ_𝕊))| ≤ δ ‖O‖` with `σ_𝕊 = P_𝕊 e^{-βP_𝕊HP_𝕊} P_𝕊 / Z_𝕊`. -/
theorem thermal_compression [Nonempty n] (Φ : M.Frame) {β τ δ Θ T χ : ℝ} (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hΘ : ‖M.bathH‖ ≤ Θ)
    (hT : 4 * Real.log (2 / (δ / (4 * (1 + β * Θ))) ^ 4) + 2 * Real.log (Real.exp (8 * M.κ) *
      (1 + 4 * M.η (hcap τ) β * Real.exp (M.η (hcap τ) β) / (Real.exp 1 * β * M.ω))) ≤ T)
    (hn : (Fintype.card ι : ℝ) * Real.exp (-(8 * τ)) ≤ 1) (hχ : 1 ≤ χ)
    (hχ1 : (Φ.c : ℝ) + (Finset.univ.filter (M.depth · = 1)).card ≤ χ)
    (hχd : ∀ d, ((Finset.univ.filter (M.depth · = d)).card : ℝ) ≤ χ) :
    ((Finset.univ.filter fun x => Φ.D (hcap τ) x ≤ T).card : ℝ) ≤ Real.exp (8 * T + 3 * χ) ∧
      ((1 - Φ.proj (hcap τ) T) * gibbs M.H β).trace.re ≤ δ ∧
      |(heat M.H β).trace.re - (pheat M.H β (Φ.proj (hcap τ) T)).trace.re| ≤
        δ * (heat M.H β).trace.re ∧
      ∀ O : Matrix n n ℂ, ‖(O * (gibbs M.H β - ((pheat M.H β (Φ.proj (hcap τ) T)).trace)⁻¹ •
        pheat M.H β (Φ.proj (hcap τ) T))).trace‖ ≤ δ * ‖O‖ := by
  set r := δ / (4 * (1 + β * Θ)) with hr
  have hΘ0 : 0 ≤ Θ := (norm_nonneg _).trans hΘ
  have hx0 : 0 ≤ β * Θ := mul_nonneg hβ.le hΘ0
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ δ / 4 := div_le_div_of_nonneg_left hδ0.le (by norm_num) (by linarith)
  have hr3 : r ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hr0.le (by linarith) 3
  have hr4 : r ^ 4 ≤ δ / 256 := by
    have : r ^ 4 = r * r ^ 3 := by ring
    rw [this]
    have := mul_le_mul hr1 hr3 (by positivity) (by linarith)
    linarith
  have hq0 : 0 < r ^ 4 := by positivity
  have hq1 : r ^ 4 < 1 := by linarith
  have hsupp := M.thermal_support Φ hβ hτ hq0 hT
  have htail : ((1 - Φ.proj (hcap τ) T) * gibbs M.H β).trace.re ≤ r ^ 4 := by
    refine hsupp.trans ?_
    nlinarith
  have hθ : ‖Φ.proj (hcap τ) T * M.H * (1 - Φ.proj (hcap τ) T)‖ ≤ Θ := by
    rw [Φ.proj_H (hcap τ) (hcap_one hτ) T]
    exact (Φ.norm_cross_le (hcap τ) T _).trans hΘ
  obtain ⟨hZ, hO⟩ := projected_gibbs M.H_herm hβ hq0 hq1 (fun x => Φ.D (hcap τ) x ≤ T)
    htail hθ
  have hq4 : (r ^ 4) ^ (1 / 4 : ℝ) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hb1 : 0 < 1 + β * Θ := by linarith
  have hrr : 4 * (1 + β * Θ) * r = δ := by rw [hr]; field_simp
  refine ⟨Φ.card_le (hcap τ) hτ hn (fun d _ => le_rfl) hχ hχ1 hχd, htail.trans (by linarith),
    ?_, ?_⟩
  · refine hZ.trans (le_of_eq ?_)
    rw [hq4, hrr]
  · intro O
    refine (hO O).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hq4]
    have hs : √(β * Θ) ≤ (1 + β * Θ) / 2 := by
      have h1 := Real.sq_sqrt hx0
      nlinarith [sq_nonneg (√(β * Θ) - 1), Real.sqrt_nonneg (β * Θ)]
    have h2 : √2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h3 : 4 * √2 * √(β * Θ) * r ≤ √2 / 2 * δ := by
      rw [← hrr]
      have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 4 * √2 * r)
      nlinarith
    nlinarith [Real.sqrt_nonneg 2]

end DepthModel

end ImpurityComplexity.Jiang
