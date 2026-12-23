import ImpurityComplexity.AuxDrivenLimit
import ImpurityComplexity.ModesZeroBetaBounds

/-!
# The driven auxiliary bath against the continuous bath

`aux_driven_error`: if the nodes and weights are an `ε`-quadrature for the density `Γ`, the driven
auxiliary correlator, with ordered exponentials, equals the driven correlator of the continuous bath
up to `4 ε Lc²`, `Lc = m (2 (P + 1) T + β)`. There is no error from time steps, and `β ≥ 0`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Exchange Sectorial MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m P M : ℕ} {β : ℝ}

/-- Legs with Lipschitz drives are legs with continuous drives. -/
lemma exists_cleg {ℓ : ℝ} : ∀ l : List (FLeg m P), (∀ g ∈ l, g.toLeg.Good ℓ) →
    ∃ l' : List (CLeg m P), l'.map CLeg.toFLeg = l
  | [], _ => ⟨[], rfl⟩
  | g :: l, h => by
    obtain ⟨l', hl'⟩ := exists_cleg l fun g hg => h g (List.mem_cons_of_mem _ hg)
    exact ⟨CLeg.ofGood g (h g List.mem_cons_self) :: l', by rw [List.map_cons, hl']; rfl⟩

/-- **Error of the driven auxiliary bath.** Let the quadrature with nodes `z` and weights `W`
    reproduce the kernels of a positive integrable density up to `ε`, `4 ε Lc² < 1`, and let the
    drives of the legs `l` be Lipschitz. The driven auxiliary correlator equals the driven
    correlator `c` of the continuous bath up to `4 ε Lc²`, `Lc = m (2 (P + 1) T + β)`. -/
theorem aux_driven_error {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {T ε ℓ : ℝ} {z : Fin M → ℂ}
    {W : Fin M → Matrix (Fin m) (Fin m) ℂ} {h₀ : IOp m} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hβ : 0 ≤ β) (hT : 0 ≤ T) (hq : IsNodeQuad Γ β T ε z W)
    (hε : 0 ≤ ε) (h1 : 4 * (ε * Lc m P T β ^ 2) < 1) (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) {l : List (FLeg m P)} (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) {c : ℂ} (hc : IsDrivenCorrF Γ β T h₀ l c) :
    ‖auxCorrD (nodeFam z W) β h₀ l - c‖ ≤ 4 * (ε * Lc m P T β ^ 2) := by
  obtain ⟨l', rfl⟩ := exists_cleg l hl
  have a1 := ((tendsto_auxCorrD (nodeFam z W) β h₀ l').sub_const c).norm
  have a2 : Tendsto (fun N : ℕ => 4 * (ε * Lc m P T β ^ 2) +
      4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N)) atTop (𝓝 (4 * (ε * Lc m P T β ^ 2) +
        4 * (P + 1) * 0)) :=
    (((tendsto_const_div_atTop_nhds_zero_nat _).const_mul _).const_add _)
  rw [mul_zero, add_zero] at a2
  refine le_of_tendsto_of_tendsto a1 a2 ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  exact (node_driven_of_nonneg hi hp hβ hT hq hε h1 H hh hℓ hl hlT hc hN).2

end ImpurityComplexity.Folds
