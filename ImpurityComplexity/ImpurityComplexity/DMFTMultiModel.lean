import ImpurityComplexity.DMFTMultiDmft
import ImpurityComplexity.DMFTMultiStab

/-!
# The stability lemma and Theorem 6 for an impurity on Fock space

`fockSys` is the impurity with `m` spin-orbitals on the Fock space of dimension `2^m` and any
parity-even Hamiltonian. `stability_model` is the contour stability lemma for a continuous
parity-even Hamiltonian `h(x)`, continuous couplings `λ_α(x)`, any bath, any number of folds and
`β ≥ 0`. `dmft_model_of_nonneg` states both parts of the DMFT theorem for this impurity on one fold,
for `β ≥ 0`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

variable {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) {m : ℕ}

/-- **The impurity on Fock space** with `m` spin-orbitals and the Hamiltonian `h`, on any
    contour. -/
def fockSys (Cl : Closed) (h : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) (hh : h.IsHermitian)
    (hp : parity (Fin m) * h = h * parity (Fin m)) : Sys (Kicks.none Cl) m where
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

lemma fockSys_nil (Cl : Closed) (h : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ)
    (hh : h.IsHermitian) (hp : parity (Fin m) * h = h * parity (Fin m)) :
    (fockSys Cl h hh hp).Nil :=
  fun α => DiscreteModel.jw_sq α

/-- **The contour stability lemma for the impurity of the paper.** The impurity has `m`
    spin-orbitals and the Hamiltonian `h(x)`, continuous on `[0, T]`, Hermitian and parity-even; it
    starts in the thermal state of `h(0)` at `β ≥ 0`, and its spin-orbitals couple with amplitudes
    `λ_α(x)`, `|λ_α| ≤ 1`, to the bath with the kernel `K₀`. The contour has `P + 1` folds of
    length `T`. There are propagators `D.u` with `D.u(0) = 1` and `u' = -i h(x) u` such that for all
    integrable kernels `K'` within `1/4` of the exact kernel `K = λ K₀ λ̄` and all admissible
    insertions `X`, the correlators at `K'` and `K` differ by at most `4 ‖K' - K‖₁`. -/
theorem stability_model (P : ℕ) (h : ℝ → Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ)
    (hc : ContinuousOn h (Set.Icc 0 T)) (hh : ∀ x ∈ Set.Icc 0 T, (h x).IsHermitian)
    (hp : ∀ x ∈ Set.Icc 0 T, parity (Fin m) * h x = h x * parity (Fin m))
    (Λ : CouplingDrive m) :
    let C : Closed := multi T β P hT hβ
    let h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
    let S : ImpM hT hβ P m := fockSys C (h 0) (hh 0 h0) (hp 0 h0)
    let hS : ℝ → Matrix S.N S.N ℂ := h
    ∃ D : Drive S, (∀ x ∈ Set.Icc 0 T,
        HasDerivWithinAt D.u ((-I) • (hS x * D.u x)) (Set.Icc 0 T) x) ∧
      ∀ K₀ K' : Lab m → ℂ, Integrable K₀ (nu2 C m) → IsBath C K₀ → Integrable K' (nu2 C m) →
        let K := cpl (Λ.folds T β P) K₀
        knr (nu2 C m) (K' - K) ≤ 1 / 4 → ∀ X : List (Ins S.N), Adx S X →
          D.mPhi K' [] ≠ 0 ∧ ‖D.mPhi K X / D.mPhi K []‖ ≤ 1 ∧
            ‖D.mPhi K' X / D.mPhi K' [] - D.mPhi K X / D.mPhi K []‖ ≤
              4 * knr (nu2 C m) (K' - K) := by
  intro C h0 S hS
  obtain ⟨D, hD⟩ := Drive.exists_of_hamiltonian_folds S hS hc hh hp
  refine ⟨D, hD, ?_⟩
  intro K₀ K' hi hb hK' K hε X hX
  exact stability_folds D (fockSys_nil C (h 0) (hh 0 h0) (hp 0 h0)) Λ hi hb rfl hK' hε hX

/-- **Theorem 6 for an impurity with a time-dependent Hamiltonian and time-dependent couplings,
    for every `β ≥ 0`.** The impurity is that of `stability_model`, on one fold, and its
    spin-orbitals couple with the amplitudes `λ_α(x)` to equal baths of hybridization function `Δ`.
    For the Green's function `G[Δ]` of the spin-orbital `α₀`, `L_C = 2T + β` and
    `q = L_Φ = 4 m t² L_C²`:
    (a) for the exact iteration from a bath with any finite spectral measure `γ` and an approximate
    iteration from any `Δt 0` with solver error `η`, the guard implies the bounds on `e_r` and on
    the Green's functions after `R` steps; (b) if `q ≤ 1/3`, the map `Δ ↦ t² G[Δ]` has exactly one
    fixed point `Δs` in the ball `m ‖Δ‖₁ ≤ 1/8`; if `q ≤ 1/4`, the iteration from `0` with solver
    error `η ≤ 1/2`, `8 m t² L_C² η ≤ (1 - q) δ`, stays in the ball and gives
    `‖G[Δt R] - G[Δs]‖_∞ ≤ δ` after `R = ⌈log (1/δ) / log (1/q)⌉` steps. -/
theorem dmft_model_of_nonneg (h : ℝ → Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ)
    (hc : ContinuousOn h (Set.Icc 0 T)) (hh : ∀ x ∈ Set.Icc 0 T, (h x).IsHermitian)
    (hp : ∀ x ∈ Set.Icc 0 T, parity (Fin m) * h x = h x * parity (Fin m))
    (Λ : CouplingDrive m) (α₀ : Fin m) :
    let C : Closed := kel hT hβ
    let h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
    let S : Imp hT hβ m := fockSys C (h 0) (hh 0 h0) (hp 0 h0)
    let hs : S.Nil := fockSys_nil C (h 0) (hh 0 h0) (hp 0 h0)
    let hS : ℝ → Matrix S.N S.N ℂ := h
    ∃ D : Drive S, (∀ x ∈ Set.Icc 0 T,
        HasDerivWithinAt D.u ((-I) • (hS x * D.u x)) (Set.Icc 0 T) x) ∧
      let G := (D.cplFun hs α₀ Λ).green
      let q := fun t : ℝ => 4 * m * t ^ 2 * (2 * T + β) ^ 2
      (∀ (γ : Measure ℝ) (_ : IsFiniteMeasure γ) (t η : ℝ) (R : ℕ)
        (Δ Δt : ℕ → L1C C) (Gt : ℕ → BM (CT C)),
        Δ 0 = specL1 C γ →
        (∀ r < R, Δ (r + 1) = t ^ 2 • inc C (G (Δ r))) →
        (∀ r < R, ‖Gt r - G (Δt r)‖ ≤ η) →
        (∀ r < R, Δt (r + 1) = t ^ 2 • inc C (Gt r)) →
        m * max ‖Δt 0 - Δ 0‖ (q t ^ (R - 1) * ‖Δt 0 - Δ 0‖ +
          t ^ 2 * (2 * T + β) ^ 2 * η * ∑ j ∈ Finset.range (R - 1), q t ^ j) ≤ 1 / 4 →
        (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ q t ^ r * ‖Δt 0 - Δ 0‖ +
          t ^ 2 * (2 * T + β) ^ 2 * η * ∑ j ∈ Finset.range r, q t ^ j) ∧
        (m * ‖Δt R - Δ R‖ ≤ 1 / 4 → ‖G (Δt R) - G (Δ R)‖ ≤ 4 * m * ‖Δt R - Δ R‖)) ∧
      (∀ t : ℝ, q t ≤ 1 / 3 → ∃! Δ : L1C C, m * ‖Δ‖ ≤ 1 / 8 ∧ t ^ 2 • inc C (G Δ) = Δ) ∧
      ∀ (t δ η : ℝ) (R : ℕ) (Δs : L1C C) (Δt : ℕ → L1C C) (Gt : ℕ → BM (CT C)),
        q t ≤ 1 / 4 → 0 < δ → η ≤ 1 / 2 → 8 * m * t ^ 2 * (2 * T + β) ^ 2 * η ≤ (1 - q t) * δ →
        m * ‖Δs‖ ≤ 1 / 8 → t ^ 2 • inc C (G Δs) = Δs →
        R = ⌈Real.log (1 / δ) / Real.log (1 / q t)⌉₊ → Δt 0 = 0 →
        (∀ r < R, ‖Gt r - G (Δt r)‖ ≤ η) → (∀ r < R, Δt (r + 1) = t ^ 2 • inc C (Gt r)) →
        (∀ r ≤ R, m * ‖Δt r‖ ≤ 1 / 8) ∧ ‖G (Δt R) - G Δs‖ ≤ δ := by
  intro C h0 S hs hS
  obtain ⟨D, hD⟩ := Drive.exists_of_hamiltonian S hS hc hh hp
  refine ⟨D, hD, ?_, fun t hq => (dmft_coupled_fixed D hs α₀ Λ hq).2.2, ?_⟩
  · intro γ _ t η R Δ Δt Gt e0 e1 e2 e3 e4
    exact (dmft_coupled_iterations_of_nonneg D hs α₀ Λ (by rw [e0]; exact spec_mem_baths γ)
      e1 e2 e3 e4).2
  · intro t δ η R Δs Δt Gt hq hδ hη hη' hb hf hR h0 hG hΔ
    exact dmft_coupled_converges D hs α₀ Λ hq hδ hη hη' hb hf hR h0 hG hΔ

end

end ImpurityComplexity.Hyb
