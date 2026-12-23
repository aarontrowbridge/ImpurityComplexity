import ImpurityComplexity.QuenchCounter
import ImpurityComplexity.GappedDiscrete
import ImpurityComplexity.AuxModel

/-!
# The discrete model as a quench problem

Quasi-particles of positive energy are coupled through `d`, those of negative energy (holes) through
`d†`. So a discrete model with `m` spin-orbitals has `m + m` channels. `Approx`: a discrete bath with
levels in the band `Δ ≤ |ω| ≤ E` is close to the density `Γ` in the bounded-Lipschitz distance.
-/

namespace ImpurityComplexity.Quench

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Thermofield Exchange ComplexConjugate DiscreteModel MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator

variable {m L : ℕ}

/-- The band. -/
def Band (Δ E : ℝ) (x : ℝ) : Prop := Δ ≤ |x| ∧ |x| ≤ E

/-- Channel amplitudes with multipliers `φ`: channel `α` couples the negative levels, channel
    `m + α` the positive ones. The multiplier is a function of the energy `|ω|`. -/
noncomputable def amp (D : DiscreteModel m L) {n : ℕ} (ch : Fin n → Bool × Fin m) (φ : Fin n → ℝ → ℂ) :
    Fin n → Fin L → ℂ := fun c p =>
  (if (ch c).1 then (if 0 < D.ε p then D.V (ch c).2 p else 0)
    else (if 0 < D.ε p then 0 else conj (D.V (ch c).2 p))) * φ c |D.ε p|

/-- The `m + m` channels of the model: `false` for holes, `true` for particles. -/
def chan (m : ℕ) : Fin (m + m) → Bool × Fin m :=
  Fin.addCases (fun α => (false, α)) fun α => (true, α)

/-- The impurity operators of the channels. -/
noncomputable def chO (m : ℕ) : Fin (m + m) → IOp m :=
  Fin.addCases (fun α => -(jw α)ᴴ) fun α => jw α

/-- Bounded Lipschitz test functions on the band. -/
structure Test (Δ E : ℝ) (F : ℝ → ℂ) : Prop where
  bound : ∀ x, Band Δ E x → ‖F x‖ ≤ 1
  lip : ∀ x y, Band Δ E x → Band Δ E y → ‖F x - F y‖ ≤ |x - y|

/-- The discrete bath has its levels in the band and is `ε`-close to `Γ`. -/
def Approx (D : DiscreteModel m L) (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (Δ E ε : ℝ) : Prop :=
  (∀ p, Band Δ E (D.ε p)) ∧ ∀ F, Test Δ E F → ∀ α α',
    ‖∑ p, D.V α p * conj (D.V α' p) * F (D.ε p) - (∫ x : ℝ, F x • Γ x) α α'‖ ≤ ε

end ImpurityComplexity.Quench
