import ImpurityComplexity.DMFTFullCoupled
import ImpurityComplexity.BathAlgebra

/-!
# Theorem 6 for an impurity with a time-dependent Hamiltonian on Fock space

`fockImp h` is the impurity with `m` spin-orbitals on the Fock space of dimension `2^m` (`m = 2
N_orb` in the paper), with annihilators `jw α` and any parity-even Hamiltonian `h`. `dmft_model`
states both parts of the theorem for a continuous parity-even Hamiltonian `h(x)` and driven
couplings: the Green's functions are those of the propagators of `h(x)`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

variable {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) {m : ℕ}

/-- **The impurity on Fock space** with `m` spin-orbitals and the Hamiltonian `h`. -/
def fockImp (h : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) (hh : h.IsHermitian)
    (hp : parity (Fin m) * h = h * parity (Fin m)) : Imp hT hβ.le m where
  N := Finset (Fin m)
  ft := inferInstance
  de := inferInstance
  ne := inferInstance
  H := h
  P := parity (Fin m)
  V i := Fin.elim0 i
  a α := jw α
  H_herm := hh
  P_herm := parity_conj
  P_sq := parity_sq
  PH := hp
  V_unit i := Fin.elim0 i
  PV i := Fin.elim0 i
  a_norm α := Exchange.norm_jw_le α
  Pa α := by rw [jw_parity, neg_neg]

lemma fockImp_nil (h : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) (hh : h.IsHermitian)
    (hp : parity (Fin m) * h = h * parity (Fin m)) : (fockImp hT hβ h hh hp).Nil :=
  fun α => DiscreteModel.jw_sq α

/-- **Theorem 6 for an impurity with a time-dependent Hamiltonian and time-dependent couplings.**
    The impurity has `m` spin-orbitals and the Hamiltonian `h(x)`, continuous on `[0, T]`, Hermitian
    and parity-even; it starts in the thermal state of `h(0)` at `β > 0`. Its spin-orbitals couple
    with amplitudes `λ_α(x)`, `|λ_α| ≤ 1`, to equal baths of hybridization function `Δ`. There are
    propagators `D.u` with `D.u(0) = 1` and `u' = -i h(x) u`, and for the Green's function `G[Δ]` of
    the spin-orbital `α₀` of this driven impurity, `L_C = 2T + β` and `L_Φ = 4 m t² L_C²`:
    (a) for the exact iteration from a bath with any finite spectral measure `γ` and an approximate
    iteration from any `Δt 0` with solver error `η`, the guard implies the bounds on `e_r` and on
    the Green's functions after `R` steps; (b) if `L_Φ ≤ 1/3`, the map `Δ ↦ t² G[Δ]` has exactly one
    fixed point in the ball `m ‖Δ‖₁ ≤ 1/8`. -/
theorem dmft_model (h : ℝ → Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ)
    (hc : ContinuousOn h (Set.Icc 0 T)) (hh : ∀ x ∈ Set.Icc 0 T, (h x).IsHermitian)
    (hp : ∀ x ∈ Set.Icc 0 T, parity (Fin m) * h x = h x * parity (Fin m))
    (Λ : CouplingDrive m) (α₀ : Fin m) :
    let h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
    let S : Imp hT hβ.le m := fockImp hT hβ (h 0) (hh 0 h0) (hp 0 h0)
    let hs : S.Nil := fockImp_nil hT hβ (h 0) (hh 0 h0) (hp 0 h0)
    let hS : ℝ → Matrix S.N S.N ℂ := h
    ∃ D : Drive S, (∀ x ∈ Set.Icc 0 T,
        HasDerivWithinAt D.u ((-I) • (hS x * D.u x)) (Set.Icc 0 T) x) ∧
      let G := (D.cplFun hs α₀ Λ).green
      let q := fun t : ℝ => 4 * m * t ^ 2 * (2 * T + β) ^ 2
      (∀ (γ : Measure ℝ) (_ : IsFiniteMeasure γ) (t η : ℝ) (R : ℕ)
        (Δ Δt : ℕ → L1C (kel hT hβ.le)) (Gt : ℕ → BM (CT (kel hT hβ.le))),
        Δ 0 = specL1 (kel hT hβ.le) γ →
        (∀ r < R, Δ (r + 1) = t ^ 2 • inc (kel hT hβ.le) (G (Δ r))) →
        (∀ r < R, ‖Gt r - G (Δt r)‖ ≤ η) →
        (∀ r < R, Δt (r + 1) = t ^ 2 • inc (kel hT hβ.le) (Gt r)) →
        m * max ‖Δt 0 - Δ 0‖ (q t ^ (R - 1) * ‖Δt 0 - Δ 0‖ +
          t ^ 2 * (2 * T + β) ^ 2 * η * ∑ j ∈ Finset.range (R - 1), q t ^ j) ≤ 1 / 4 →
        (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ q t ^ r * ‖Δt 0 - Δ 0‖ +
          t ^ 2 * (2 * T + β) ^ 2 * η * ∑ j ∈ Finset.range r, q t ^ j) ∧
        (m * ‖Δt R - Δ R‖ ≤ 1 / 4 → ‖G (Δt R) - G (Δ R)‖ ≤ 4 * m * ‖Δt R - Δ R‖)) ∧
      ∀ t : ℝ, q t ≤ 1 / 3 → ∃! Δ : L1C (kel hT hβ.le), m * ‖Δ‖ ≤ 1 / 8 ∧
        t ^ 2 • inc (kel hT hβ.le) (G Δ) = Δ := by
  intro h0 S hs hS
  obtain ⟨D, hD⟩ := Drive.exists_of_hamiltonian S hS hc hh hp
  refine ⟨D, hD, ?_, fun t hq => (dmft_coupled_fixed D hs α₀ Λ hq).2.2⟩
  intro γ _ t η R Δ Δt Gt e0 e1 e2 e3 e4
  exact (dmft_coupled_iterations hβ D hs α₀ Λ (by rw [e0]; exact spec_mem_baths γ) e1 e2 e3 e4).2

end

end ImpurityComplexity.Hyb
