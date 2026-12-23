import ImpurityComplexity.QuenchValue
import ImpurityComplexity.GappedModel

/-!
# Density matrices as sums of columns

`sum_ket`: a density matrix is a sum of rank-one matrices `|b⟩⟨b|` of total weight one.
`trace_two`: a correlator of two operators started from `|χ⟩⟨χ|` is a matrix element.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {a : Type*} [Fintype a] [DecidableEq a]

/-- Matrix exponentials as operators. -/
lemma op_exp (X : Matrix a a ℂ) : op (exp X) = exp (op X) := by
  have h : Continuous (toEuclideanCLM (𝕜 := ℂ) (n := a) : Matrix a a ℂ → _) :=
    LinearMap.continuous_of_finiteDimensional
      (toEuclideanCLM (𝕜 := ℂ) (n := a)).toAlgEquiv.toLinearMap
  exact map_exp_of_mem_ball (𝕂 := ℂ) (toEuclideanCLM (𝕜 := ℂ) (n := a)) h X
    (by simp [expSeries_radius_eq_top])

lemma op_evol (X : Matrix a a ℂ) (t : ℝ) : op (exp ((-(Complex.I * t)) • X)) = evol (op X) t := by
  rw [op_exp, evol, op, map_smul]; congr 2; ring

/-- `|ψ⟩⟨ψ|`. -/
def ket (ψ : EuclideanSpace ℂ a) : Matrix a a ℂ := vecMulVec ψ.ofLp (star ψ.ofLp)

lemma op_apply (X : Matrix a a ℂ) (ψ : EuclideanSpace ℂ a) : (op X ψ).ofLp = X *ᵥ ψ.ofLp :=
  ofLp_toEuclideanCLM _ _

lemma trace_ket (X Y : Matrix a a ℂ) (ψ : EuclideanSpace ℂ a) :
    (X * ket ψ * Yᴴ).trace = ⟪op Y ψ, op X ψ⟫_ℂ := by
  rw [ket, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_vecMulVec,
    EuclideanSpace.inner_eq_star_dotProduct, op_apply, op_apply]

/-- A density matrix is a sum of columns with total weight one. -/
lemma sum_ket {ρ : Matrix a a ℂ} (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    ∃ b : a → EuclideanSpace ℂ a, ρ = ∑ k, ket (b k) ∧ ∑ k, ‖b k‖ ^ 2 = 1 := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  replace hB : ρ = Bᴴ * B := hB
  have h2 : ρ = ∑ k, ket (WithLp.toLp 2 fun x => star (B k x)) := by
    rw [hB]; ext x y
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [ket, vecMulVec_apply]
  refine ⟨_, h2, ?_⟩
  have h3 : ∀ ψ : EuclideanSpace ℂ a, (ket ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    intro ψ
    have h := trace_ket 1 1 ψ
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
    rw [h, op, map_one]
    show ⟪ψ, ψ⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h2, trace_sum] at h1
  simp_rw [h3] at h1
  exact_mod_cast h1

lemma exp_adj {H : Matrix a a ℂ} (hH : H.IsHermitian) (t : ℝ) :
    exp ((Complex.I * t) • H) = (exp ((-(Complex.I * t)) • H))ᴴ := by
  rw [← exp_conjTranspose, conjTranspose_smul, hH]; congr 2; simp

/-- Two operators after the times `t'` and `t' + u`. -/
lemma trace_two {H : Matrix a a ℂ} (hH : H.IsHermitian) (X Y : Matrix a a ℂ) (u t' : ℝ)
    (χ : EuclideanSpace ℂ a) :
    (X * (exp ((-(Complex.I * u)) • H) * (Y * (exp ((-(Complex.I * t')) • H) * ket χ *
      exp ((Complex.I * t') • H))) * exp ((Complex.I * u) • H))).trace =
    ⟪evol (op H) u (evol (op H) t' χ), op X (evol (op H) u (op Y (evol (op H) t' χ)))⟫_ℂ := by
  have e1 : X * (exp ((-(Complex.I * u)) • H) * (Y * (exp ((-(Complex.I * t')) • H) * ket χ *
      exp ((Complex.I * t') • H))) * exp ((Complex.I * u) • H)) =
      (X * exp ((-(Complex.I * u)) • H) * Y * exp ((-(Complex.I * t')) • H)) * ket χ *
        (exp ((-(Complex.I * u)) • H) * exp ((-(Complex.I * t')) • H))ᴴ := by
    rw [conjTranspose_mul, ← exp_adj hH, ← exp_adj hH]
    simp only [Matrix.mul_assoc]
  rw [e1, trace_ket]
  simp only [op, map_mul]
  rw [← op_evol, ← op_evol]; rfl

end ImpurityComplexity.Quench
