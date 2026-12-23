import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The bandwise Krylov form used by the compression lemma

The properties of the bandwise hybridization form with an enlarged impurity (Jiang, Ju, Parekh,
Rayudu, Zhao, Eq. (3.15)) that the compression of the thermal state uses (Sections 4 and 6.1 there).
`DepthModel` lists them: residual-bath annihilators with band and Krylov depth, the band-diagonal
bath matrix with the weighted positivity of Lemma 3.2, an enlarged-impurity part commuting with the
residual bath, and a hybridization through the depth-one modes only. `DepthModel.Frame` is a Fock
basis in which the residual-bath occupation numbers are diagonal.
-/

namespace ImpurityComplexity.Jiang

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- **Bandwise Krylov form.** Operators on the Fock space with basis `n`; the residual-bath modes are
    `β`, the enlarged impurity is not named. Mode `i` lies in band `band i ∈ {0, …, L}` and at Krylov
    depth `depth i ≥ 1`; band `ℓ` has energies in `[ω_ℓ, 2ω_ℓ)`, `ω_ℓ = 2^ℓ ω`. The Hamiltonian is
    `H = K + Σ_{ij} E_ij a_i† a_j + Σ_i (a_i† X_i + X_i† a_i)` (`DepthModel.H`), where `K` commutes
    with the residual bath and `X_i = Σ_s ⟨u_s, e_i⟩ G_s` anticommutes with it and vanishes unless
    `i` has depth one. `pos` is the weighted positivity of the bath (Lemma 3.2, `λ = 1/4`), and
    `Σ_{band i = ℓ} X_i† X_i ≤ ξ_ℓ` is Eq. (3.16). -/
structure DepthModel (n β : Type*) [Fintype n] [DecidableEq n] [Fintype β] [DecidableEq β]
    [LinearOrder β] where
  /-- `L + 1` bands -/
  L : ℕ
  band : β → Fin (L + 1)
  depth : β → ℕ
  one_le_depth : ∀ i, 1 ≤ depth i
  /-- residual-bath annihilators -/
  a : β → Matrix n n ℂ
  anti : ∀ i j, a i * a j = -(a j * a i)
  car : ∀ i j, (a i)ᴴ * a j + a j * (a i)ᴴ = if i = j then 1 else 0
  /-- lowest band energy and an upper bound on the bath energies -/
  ω : ℝ
  ω_pos : 0 < ω
  J : ℝ
  /-- the residual-bath matrix, block diagonal in the bands -/
  E : Matrix β β ℂ
  E_herm : E.IsHermitian
  E_band : ∀ i j, band i ≠ band j → E i j = 0
  E_norm : ‖E‖ ≤ J
  /-- Lemma 3.2: `Re (e^{λD_ℓ} E_ℓ e^{-λD_ℓ}) ≥ ω_ℓ/2` for `λ = 1/4` -/
  pos : ∀ h : ℕ → ℝ, h 1 = 0 → (∀ d, |h (d + 1) - h d| ≤ 1) → ∀ (ℓ : Fin (L + 1)) (v : β → ℂ),
    (∀ i, band i ≠ ℓ → v i = 0) →
    2 ^ (ℓ : ℕ) * ω / 2 * ∑ i, ‖v i‖ ^ 2 ≤
      (∑ i, ∑ j, star (v i) * ((Real.exp (h (depth i) / 4) * Real.exp (-(h (depth j) / 4)) : ℝ) *
        E i j) * v j).re
  /-- the enlarged-impurity part -/
  K : Matrix n n ℂ
  K_herm : K.IsHermitian
  K_comm : ∀ i, K * a i = a i * K
  /-- the hybridization through the depth-one modes -/
  X : β → Matrix n n ℂ
  X_anti : ∀ i j, X i * a j = -(a j * X i)
  X_antiH : ∀ i j, X i * (a j)ᴴ = -((a j)ᴴ * X i)
  X_depth : ∀ i, depth i ≠ 1 → X i = 0
  ξ : Fin (L + 1) → ℝ
  X_le : ∀ ℓ, (ξ ℓ • (1 : Matrix n n ℂ) -
    ∑ i ∈ Finset.univ.filter (band · = ℓ), (X i)ᴴ * X i).PosSemidef

namespace DepthModel

variable {n β : Type*} [Fintype n] [DecidableEq n] [Fintype β] [DecidableEq β] [LinearOrder β]
variable (M : DepthModel n β)

/-- The quadratic residual-bath term `Φ(E) = Σ_{ij} E_ij a_i† a_j`. -/
noncomputable def bathH : Matrix n n ℂ := ∑ i, ∑ j, M.E i j • ((M.a i)ᴴ * M.a j)

/-- The hybridization `Σ_i (a_i† X_i + X_i† a_i)`. -/
noncomputable def hybH : Matrix n n ℂ := ∑ i, ((M.a i)ᴴ * M.X i + (M.X i)ᴴ * M.a i)

/-- The Hamiltonian in the bandwise Krylov form, Eq. (3.15). -/
noncomputable def H : Matrix n n ℂ := M.K + M.bathH + M.hybH

/-- `ω_ℓ = 2^ℓ ω`. -/
noncomputable def ωl (ℓ : Fin (M.L + 1)) : ℝ := 2 ^ (ℓ : ℕ) * M.ω

/-- `κ = Σ_ℓ ξ_ℓ / ω_ℓ²`, Eq. (3.17). -/
noncomputable def κ : ℝ := ∑ ℓ, M.ξ ℓ / M.ωl ℓ ^ 2

/-- A **Fock basis for the residual bath**: the occupation numbers `a_i† a_i` are diagonal, with
    `occ x` the residual-bath modes occupied in the basis state `x`, and at most `2^c` basis states
    (the enlarged impurity) share an occupation. -/
structure Frame where
  occ : n → Finset β
  num : ∀ i, (M.a i)ᴴ * M.a i = diagonal fun x => if i ∈ occ x then 1 else 0
  c : ℕ
  fiber : ∀ R, (Finset.univ.filter (occ · = R)).card ≤ 2 ^ c

end DepthModel

end ImpurityComplexity.Jiang
