import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Rank-1 Lyapunov-to-CPTP Lindblad Realization

if `Q = Q†` solves the continuous-time Lyapunov equation `(-i A) Q + Q (-i A)† = -2 b b†`,
then under the similarity transform `A_tilde = Q^(-1/2) A Q^(1/2)`, the anti-Hermitian part
`2 Γ⁻ = i (A_tilde - A_tilde†)` equals the rank-1 positive-semidefinite matrix `(ℓ⁻)† ℓ⁻`
with `ℓ⁻ = √2 b† Q^(-1/2)`.
-/

namespace ImpurityComplexity

open Matrix

/-- Core Lyapunov-to-rank-1 dissipator identity in finite-dimensional matrix algebra. -/
theorem lyapunov_to_rank1_dissipator
    {n : Type*} [Fintype n] [DecidableEq n]
    (A Q QinvSqrt : Matrix n n ℂ)
    (b : n → ℂ)
    (hQ : Qᴴ = Q)
    (hQ_herm : QinvSqrtᴴ = QinvSqrt)
    (hLyap : (-Complex.I • A) * Q + Q * (-Complex.I • A)ᴴ = -(2 : ℂ) • vecMulVec b (star b)) :
    let A_tilde := QinvSqrt * A * (Q * QinvSqrt)
    Complex.I • (A_tilde - A_tildeᴴ) =
      (2 : ℂ) • (QinvSqrt * vecMulVec b (star b) * QinvSqrt) := by
  intro A_tilde
  have h1 : Complex.I • (A * Q - Q * Aᴴ) = (2 : ℂ) • vecMulVec b (star b) := by
    have hconj : (-Complex.I • A)ᴴ = Complex.I • Aᴴ := by
      simp [Matrix.conjTranspose_smul]
    rw [hconj] at hLyap
    have h := congrArg Neg.neg hLyap
    rw [neg_smul (2 : ℂ), neg_neg] at h
    rw [← h]
    simp only [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    abel
  have hconjA : A_tildeᴴ = QinvSqrt * (Q * Aᴴ) * QinvSqrt := by
    simp only [A_tilde, Matrix.conjTranspose_mul, hQ, hQ_herm, Matrix.mul_assoc]
  calc
    Complex.I • (A_tilde - A_tildeᴴ)
        = QinvSqrt * (Complex.I • (A * Q - Q * Aᴴ)) * QinvSqrt := by
          rw [hconjA]
          simp only [A_tilde, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
    _ = (2 : ℂ) • (QinvSqrt * vecMulVec b (star b) * QinvSqrt) := by
          rw [h1]
          simp [Matrix.mul_smul, Matrix.smul_mul]

/-- The right-hand side above is `(ℓ⁻)† ℓ⁻` for the single row `ℓ⁻ = √2 b† Q^(-1/2)`. -/
theorem dissipator_eq_rank1 {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℂ) (b : n → ℂ) (hR : Rᴴ = R) :
    let l : Matrix (Fin 1) n ℂ := ((Real.sqrt 2 : ℝ) : ℂ) • (Matrix.replicateRow (Fin 1) (star b) * R)
    (2 : ℂ) • (R * vecMulVec b (star b) * R) = lᴴ * l := by
  intro l
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs : star (((Real.sqrt 2 : ℝ) : ℂ)) = ((Real.sqrt 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  simp only [l, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hR, hs,
    Matrix.conjTranspose_replicateRow, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2]
  rw [Matrix.vecMulVec_eq (Fin 1)]
  simp only [Matrix.mul_assoc]
  rfl

open scoped ComplexOrder in
/-- Hence the dissipator is positive semidefinite. -/
theorem dissipator_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℂ) (b : n → ℂ) (hR : Rᴴ = R) :
    ((2 : ℂ) • (R * vecMulVec b (star b) * R)).PosSemidef := by
  rw [dissipator_eq_rank1 R b hR]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Spectral-density recovery: with `S = Q^(1/2)`, `g = S c` and `A_tilde = S⁻¹ A S`, the
    transfer function `g† (ω - A_tilde)⁻¹ S⁻¹ b` equals `c† (ω - A)⁻¹ b`. -/
theorem transfer_function_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℂ) (b c : n → ℂ) (w : ℂ) (hS : Sᴴ = S) (hdet : IsUnit S.det) :
    star (S *ᵥ c) ⬝ᵥ ((w • (1 : Matrix n n ℂ) - S⁻¹ * A * S)⁻¹ *ᵥ (S⁻¹ *ᵥ b)) =
      star c ⬝ᵥ ((w • (1 : Matrix n n ℂ) - A)⁻¹ *ᵥ b) := by
  have h1 : w • (1 : Matrix n n ℂ) - S⁻¹ * A * S = S⁻¹ * (w • (1 : Matrix n n ℂ) - A) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.nonsing_inv_mul _ hdet]
  have h2 : S * (S⁻¹ * ((w • (1 : Matrix n n ℂ) - A)⁻¹ * S) * S⁻¹) =
      (w • (1 : Matrix n n ℂ) - A)⁻¹ := by
    rw [Matrix.mul_assoc S⁻¹, Matrix.mul_assoc _ S, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have h3 : S * (S⁻¹ * ((w • (1 : Matrix n n ℂ) - A)⁻¹ * S)) * S⁻¹ =
      (w • (1 : Matrix n n ℂ) - A)⁻¹ := by rw [Matrix.mul_assoc S]; exact h2
  rw [h1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hdet,
    Matrix.star_mulVec, hS, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    h3]

end ImpurityComplexity
