import ImpurityComplexity.StaticsFrame
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Bandwise Krylov form: definitions

The number-conserving form of the statics preprocessing of Jiang, Ju, Parekh, Rayudu and Zhao
(arXiv:2610.02167, Sections 2.2, 3 and Appendix A). It defines the Krylov spaces and shells of a
family of vectors, the logarithmic levels `⌊log₂ (|ε| / ω)⌋` of the bath energies, the signed
bands and their Krylov pieces, the bath matrix and hybridization in a rotated basis, the standard
modes of a sign pattern, and the structure `KrylovForm` that records the result. The proofs are in
`JiangKrylov`.
-/

namespace ImpurityComplexity.Jiang

open Submodule
open scoped InnerProductSpace ComplexConjugate Kronecker

section Krylov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {ι : Type*} [Fintype ι]

/-- The Krylov space of depth `d`: the span of `E^i μ_j`, `i ≤ d`. -/
noncomputable def kry (E : V →ₗ[ℂ] V) (μ : ι → V) (d : ℕ) : Submodule ℂ V :=
  span ℂ (Set.range fun p : ι × Fin (d + 1) => (E ^ (p.2 : ℕ)) (μ p.1))

/-- The Krylov shell of depth `d`: `K_d ⊖ K_{d-1}`. -/
noncomputable def shell (E : V →ₗ[ℂ] V) (μ : ι → V) : ℕ → Submodule ℂ V
  | 0 => kry E μ 0
  | d + 1 => kry E μ (d + 1) ⊓ (kry E μ d)ᗮ

end Krylov

section Weighted

open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The weight matrix `e^{c D}` with `D = diag (w (dep j))`. -/
noncomputable def wexp (dep : κ → ℕ) (w : ℕ → ℝ) (c : ℝ) : Matrix κ κ ℂ :=
  diagonal fun j => (Real.exp (c * w (dep j)) : ℂ)

end Weighted

section Levels

/-- The level `⌊log₂ (|e| / ω)⌋` of a hard level, `|e| ≥ ω`; `none` for a soft level. -/
noncomputable def level (ω e : ℝ) : Option ℕ :=
  if |e| < ω then none else some (Nat.log 2 ⌊|e| / ω⌋₊)

/-- The number of levels, `⌈log₂ (J / ω)⌉` (Eq. (3.9)). -/
noncomputable def nlev (ω J : ℝ) : ℕ := ⌈Real.logb 2 (J / ω)⌉₊

variable {L : ℕ}

/-- Vectors supported on the modes `p` with `P p`. -/
def coord (P : Fin L → Prop) : Submodule ℂ (EuclideanSpace ℂ (Fin L)) where
  carrier := {x | ∀ p, ¬ P p → x p = 0}
  add_mem' hx hy p hp := by simp [hx p hp, hy p hp]
  zero_mem' _ _ := rfl
  smul_mem' c x hx p hp := by simp [hx p hp]

end Levels

section Bands

variable {m L : ℕ} (D : DiscreteModel m L) (ω : ℝ)

/-- The band of a bath level: its sign and its level. -/
noncomputable def bandOf (p : Fin L) : Bool × Option ℕ := (decide (0 < D.ε p), level ω (D.ε p))

/-- The single-particle space of a band. -/
def bandSp (b : Bool × Option ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin L)) :=
  coord fun p => bandOf D ω p = b

/-- The hybridization vectors projected to a band. -/
noncomputable def hybB (b : Bool × Option ℕ) (α : Fin m) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 fun p => if bandOf D ω p = b then D.V α p else 0

/-- The operator that generates the Krylov spaces of a band: the bath Hamiltonian for a hard band,
    zero for a soft one. -/
noncomputable def opB (b : Bool × Option ℕ) :
    EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin L) :=
  if b.2 = none then 0 else D.hOne

/-- The bands that occur. -/
noncomputable def bands : Finset (Bool × Option ℕ) := Finset.univ.image (bandOf D ω)

/-- Index of the pieces: a band and a Krylov depth; depth `none` is the dark part of the band. -/
abbrev Ix := ↥(bands D ω) × Option (Fin (L + 1))

/-- The pieces: the Krylov shells of every band, and the remainder of the band. -/
noncomputable def piece : Ix D ω → Submodule ℂ (EuclideanSpace ℂ (Fin L))
  | (b, some d) => shell (opB D b) (hybB D ω b) d
  | (b, none) => bandSp D ω b ⊓ (kry (opB D b) (hybB D ω b) L)ᗮ

end Bands

section Rotation

open Matrix DiscreteModel Exchange

variable {m L : ℕ} (D : DiscreteModel m L)
  (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))

/-- The bath matrix in the rotated basis: `M j k = ⟪u_k, h u_j⟫`. -/
noncomputable def bathMat : Matrix (Fin L) (Fin L) ℂ := fun j k => ⟪u k, D.hOne (u j)⟫_ℂ

/-- The hybridization amplitudes in the rotated basis. -/
noncomputable def hybMat (α : Fin m) (k : Fin L) : ℂ := ⟪u k, D.hybV α⟫_ℂ

end Rotation

section Fock

open Matrix DiscreteModel Exchange

variable {m L : ℕ}

/-- The standard bath mode `k` for the sign pattern `s`: the quasi-particle annihilator `b_k` if
    `s k`, its creator otherwise. -/
noncomputable def cs (s : Fin L → Bool) (k : Fin L) : Op m L :=
  parity (Fin m) ⊗ₖ (if s k then jw k else (jw k)ᴴ)

/-- The quasi-particle form of a rotation that preserves the sign classes `s`. -/
noncomputable def qU (s : Fin L → Bool)
    (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L))) :
    Matrix (Fin L) (Fin L) ℂ := fun k p => if s k then u k p else conj (u k p)

/-- A number-conserving model in the standard modes `cs s`: impurity Hamiltonian, hybridization
    amplitudes `W` and bath matrix `M` (`Σ_{jk} M_jk c_j† c_k`). -/
noncomputable def hamStd (Himp : IOp m) (W : Fin m → Fin L → ℂ) (M : Matrix (Fin L) (Fin L) ℂ)
    (s : Fin L → Bool) : Op m L :=
  imp Himp + ∑ α, ((d α)ᴴ * (∑ k, W α k • cs s k) + (∑ k, W α k • cs s k)ᴴ * d α) +
    ∑ j, ∑ k, M j k • ((cs s j)ᴴ * cs s k)

end Fock

section Form

open Matrix DiscreteModel Exchange

variable {m L : ℕ}

/-- **Bandwise Krylov form** of a discrete impurity model (Jiang, Ju, Parekh, Rayudu, Zhao,
    Sections 2.2, 3 and Appendix A, number-conserving version), for the threshold `ω`. `u` is the
    bandwise Krylov basis of the bath single-particle space. Mode `k` lies in the band `band k`,
    the sign of its energies and their level `⌊log₂ (|ε| / ω)⌋` (`none` for the soft levels
    `|ε| < ω`), and at the Krylov depth `dep k`: depth `none` is the dark part of the band,
    depth `0` the enlarged impurity, depths `d ≥ 1` the residual bath. The Fock-space unitary `U`
    fixes the impurity and maps the standard modes `cs` to the rotated modes `a(u_k)`. -/
structure KrylovForm (D : DiscreteModel m L) (ω : ℝ) where
  /-- the bandwise Krylov basis -/
  u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L))
  /-- band and Krylov depth of every rotated mode -/
  band : Fin L → Bool × Option ℕ
  /-- Krylov depth of every rotated mode; `none` for the dark modes -/
  dep : Fin L → Option ℕ
  /-- the induced Fock-space unitary -/
  U : Op m L
  U_left : Uᴴ * U = 1
  U_right : U * Uᴴ = 1
  U_imp : ∀ X : IOp m, U * imp X * Uᴴ = imp X
  U_mode : ∀ k, U * cs (fun j => (band j).1) k * Uᴴ = D.ann (u k)
  /-- the rotation preserves the bands, so it conserves the number of particles -/
  supp : ∀ k p, u k p ≠ 0 → bandOf D ω p = band k
  /-- the bath matrix does not mix bands -/
  block : ∀ j k, bathMat D u j k ≠ 0 → band j = band k
  /-- the impurity couples only to depth `0` -/
  hyb : ∀ α k, hybMat D u α k ≠ 0 → dep k = some 0
  /-- Lemma 3.1: in a hard band the bath couples neighbouring depths only, and not to the dark
      part -/
  chain : ∀ j k, bathMat D u j k ≠ 0 → (band j).2 ≠ none →
    (dep j = none ↔ dep k = none) ∧
      ∀ d d', dep j = some d → dep k = some d' → d ≤ d' + 1 ∧ d' ≤ d + 1
  /-- soft bands have no residual bath -/
  soft : ∀ k, (band k).2 = none → dep k = none ∨ dep k = some 0
  /-- Lemma 3.1: every shell has at most `m` modes -/
  shell_card : ∀ b d, (Finset.univ.filter fun k => band k = b ∧ dep k = some d).card ≤ m

namespace KrylovForm

variable {D : DiscreteModel m L} {ω : ℝ} (K : KrylovForm D ω)

/-- The sign class of mode `k`: particle-like (`true`) or hole-like. -/
def sgn (k : Fin L) : Bool := (K.band k).1

/-- The Krylov depth as a number; the dark modes get depth `0`. -/
def depth (k : Fin L) : ℕ := (K.dep k).getD 0

/-- The bath matrix of the quasi-particles: `M` on the particle-like modes and `-Mᵀ` on the
    hole-like ones, so that `Σ_{jk} M_jk c_j† c_k = Σ_{jk} Q_jk b_j† b_k + const`. -/
noncomputable def qmat : Matrix (Fin L) (Fin L) ℂ :=
  fun j k => if K.sgn j then bathMat D K.u j k else -bathMat D K.u k j

/-- `ξ_ℓ`: the squared coupling of the residual modes of level `ℓ` to the enlarged impurity
    (Eq. (3.16)). -/
noncomputable def xi (ℓ : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => (K.band i).2 = some ℓ ∧ 1 ≤ K.depth i),
    ∑ j ∈ Finset.univ.filter (fun j => K.depth j = 0), ‖bathMat D K.u i j‖ ^ 2

end KrylovForm

end Form

end ImpurityComplexity.Jiang
