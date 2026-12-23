import ImpurityComplexity.GroundSetup

/-!
# States of few orbitals

`OrbIso e Φ`: `Φ` maps states of `M` ancilla modes to states of the bath whose quanta occupy the
orbitals `e`. `orbJ Φ` is the same map with the impurity as a spectator, `noAnc` adds empty ancilla
modes.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace

variable {m L M n₀ : ℕ}

/-- The annihilator of a quantum in the orbital `v`, on the bath. -/
noncomputable def bmode (v : EuclideanSpace ℂ (Fin L)) : Fock L := ∑ p, conj (v p) • jw p

/-- `Φ` maps the state with ancilla modes `T` to the state with quanta in the orbitals `e a`,
    `a ∈ T`. -/
structure OrbIso (e : Fin M → EuclideanSpace ℂ (Fin L))
    (Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ) : Prop where
  iso : Φᴴ * Φ = 1
  vac : ∀ S, Φ S ∅ = if S = ∅ then 1 else 0
  card : ∀ S T, Φ S T ≠ 0 → S.card = T.card
  ann : ∀ v, bmode v * Φ = Φ * ∑ a, ⟪v, e a⟫_ℂ • jw a

/-- `Φ` with the impurity as a spectator. -/
noncomputable def orbJ (Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ) : Matrix (Occ m L) (Occ m M) ℂ :=
  (1 : IOp m) ⊗ₖ Φ

/-- `orbJ` on states with fewer than `K` quanta. -/
noncomputable def orbK (K : ℕ) (Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ) :
    Matrix (Kept m L K) (Kept m M K) ℂ := (orbJ Φ).submatrix Subtype.val Subtype.val

/-- Add empty ancilla modes. -/
def noAnc (m M L : ℕ) : Matrix (St (Occ m M) L) (Occ m L) ℂ := fun a b =>
  if a.1.1 = b.1 ∧ a.1.2 = ∅ ∧ a.2 = b.2 then 1 else 0

/-- `noAnc` on states with fewer than `K` quanta in the bath. -/
def noAncK (m M L K : ℕ) : Matrix (Few (Occ m M) L K) (Kept m L K) ℂ :=
  (noAnc m M L).submatrix Subtype.val Subtype.val

/-- A matrix on states with fewer than `K` ancilla quanta, extended by zero. -/
def fill (K : ℕ) (σ : Matrix (Kept m M K) (Kept m M K) ℂ) : Matrix (Occ m M) (Occ m M) ℂ := fun a b =>
  if h : a.2.card < K ∧ b.2.card < K then σ ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

end ImpurityComplexity.Quench
