import ImpurityComplexity.ContinuousGapApprox
import ImpurityComplexity.GroundClusterGapCost

/-!
# Theorem 2 with the gap of the continuous Hamiltonian

`HasContGap Γ Δ E h g` says that the lowest point of the spectrum of the continuous Hamiltonian
`contHam h (sqrtAmp Γ)` is separated from the rest by at least `g`. `HasContGap.hasGap`: this gives
the condition `HasGap` on discrete baths, and `hasContGap_iff` shows that both are equivalent for
`g ≤ Δ`. `theorem_two_continuous`, `theorem_two_continuous_bits` and `theorem_two_continuous_cost`
are Theorem 2 with this hypothesis. `hasContGap_of_weak_coupling`: it holds for an impurity with a
simple ground state and a small coupling.
-/

namespace ImpurityComplexity.ContGap

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open MeasureTheory ComplexConjugate ContinuousLinearMap GappedHam ContFock Quench Exchange
open DiscreteModel Sectorial Thermofield Arith
open scoped InnerProductSpace ENNReal Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {m n : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {h : IOp m} {g : ℝ}

lemma IsModel.mono {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] {H : F →ₗ.[ℂ] F} {b κ κ' : ℝ}
    {A : G →L[ℂ] G} {J : G →L[ℂ] F} (hM : IsModel H b κ A J) (hκ : κ ≤ κ') :
    IsModel H b κ' A J :=
  ⟨hM.sa, hM.lower, hM.iso, hM.mem, fun φ => (hM.close φ).trans
    (mul_le_mul_of_nonneg_right hκ (by positivity))⟩

/-- **The gap of a continuous bath passes to discrete baths**, for any amplitudes `V` that belong to
    the density `Γ`. -/
theorem hasGap_of_specGap (hΔ : 0 < Δ) (hh : h.IsHermitian) {V : Fin m → Quantum n Δ E → ℂ}
    (hV : IsAmp Γ V) (hi : Integrable fun x : ℝ => Γ x) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0)
    (hg : 0 < g) (H : HasSpecGap (contHam h V) g) : HasGap Γ Δ E h g := by
  intro g' hg' ε hε
  obtain ⟨κ, hκ, χ, E₀, hcl⟩ := (contHam_semiBdd hh V).exists_cluster (opNorm_nonneg _) H hg hg' hε
  obtain ⟨L, D, J, hD, hA, hM, hφ⟩ := exists_model hΔ hh hV hi h0 (lt_min hκ hε)
    fun _ : Unit => χ
  obtain ⟨φ, hφ⟩ := hφ ()
  obtain ⟨P₀, hP, hP0⟩ := hcl (hM.mono (min_le_left _ _)) ⟨φ, hφ.trans (min_le_left _ _)⟩
  refine ⟨L, D, P₀, E₀ + D.eb, hD, hA.mono (min_le_right _ _), ?_, hP0⟩
  rw [op_ham]
  exact hP.unshift

/-- **The gap of the continuous model gives the gap for discrete baths.** If the lowest point of the
    spectrum of the continuous Hamiltonian is separated from the rest by at least `g > 0`, then for
    every `g' < g` there are discrete baths arbitrarily close to `Γ` with arbitrarily narrow
    clusters of lowest energies with gap `g'`. -/
theorem HasContGap.hasGap (hΔ : 0 < Δ) (hh : h.IsHermitian) (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hg : 0 < g)
    (H : HasContGap Γ Δ E h g) : HasGap Γ Δ E h g :=
  hasGap_of_specGap hΔ hh (isAmp_sqrt hi hp) hi h0 hg H

/-- **The converse**, for `g ≤ Δ` and any amplitudes that belong to `Γ`. -/
theorem specGap_of_hasGap (hΔ : 0 < Δ) (hE : Δ ≤ E) (hh : HasPar (parity (Fin m)) h false)
    (h1 : h.PosSemidef) {V : Fin m → Quantum n Δ E → ℂ} (hV : IsAmp Γ V)
    (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hg : 0 < g) (hgΔ : g ≤ Δ) (H : HasGap Γ Δ E h g) :
    HasSpecGap (contHam h V) g := by
  refine (contHam_semiBdd h1.1 V).hasSpecGap (opNorm_nonneg _) hg fun g' _ hg' w hw κ hκ χ => ?_
  obtain ⟨ε, hε, hcl⟩ := H.persists hi hp h0 hΔ hE hh h1 hg hg' (hg'.trans_le hgΔ) hw
  obtain ⟨L, D, J, hD, hA, hM, hφ⟩ := exists_model hΔ h1.1 hV hi h0 (lt_min hκ hε) χ
  obtain ⟨P₀, e₀, hC, hP⟩ := hcl L D hD (hA.mono (min_le_right _ _))
  rw [op_ham] at hC
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, op (HQ D), J, P₀,
    e₀ - D.eb, hM.mono (min_le_left _ _),
    fun i => (hφ i).imp fun φ hφ => hφ.trans (min_le_left _ _), hC.shift, hP⟩

/-- **The two definitions of the gap agree.** For `0 < g ≤ Δ`, the spectrum of the continuous
    Hamiltonian has the gap `g` if and only if discrete baths close to `Γ` have narrow clusters with
    every gap below `g`. -/
theorem hasContGap_iff (hΔ : 0 < Δ) (hE : Δ ≤ E) (hh : HasPar (parity (Fin m)) h false)
    (h1 : h.PosSemidef) (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hg : 0 < g) (hgΔ : g ≤ Δ) :
    HasContGap Γ Δ E h g ↔ HasGap Γ Δ E h g :=
  ⟨fun H => H.hasGap hΔ h1.1 hi hp h0 hg,
    specGap_of_hasGap hΔ hE hh h1 (isAmp_sqrt hi hp) hi hp h0 hg hgΔ⟩

/-- **The gap at weak coupling.** Let the even impurity `h ≥ 0` have a simple ground state `χ₀` with
    energy `l` and gap `γ ≤ Δ`. If `g + 2 ∑ α, √(∫ Γ_αα) ≤ γ`, the spectrum of the continuous
    Hamiltonian has the gap `g`. -/
theorem hasContGap_of_weak_coupling (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) (hh : HasPar (parity (Fin m)) h false) (hs : h.PosSemidef)
    {χ₀ : EuclideanSpace ℂ (Finset (Fin m))} (h1 : ‖χ₀‖ = 1) {l γ : ℝ}
    (he : op h χ₀ = (l : ℂ) • χ₀)
    (hγ : ∀ χ, ⟪χ₀, χ⟫_ℂ = 0 → (l + γ) * ‖χ‖ ^ 2 ≤ (⟪χ, op h χ⟫_ℂ).re) (hγΔ : γ ≤ Δ) (hg : 0 < g)
    (hv : g + 2 * ∑ α, √((∫ x : ℝ, Γ x) α α).re ≤ γ) : HasContGap Γ Δ E h g := by
  refine (hasContGap_iff hΔ hE hh hs hi hp h0 hg ?_).mpr
    (hasGap_of_weak_coupling hi hp h0 hΔ hE hs h1 he hγ hγΔ hg hv)
  have : 0 ≤ ∑ α, √((∫ x : ℝ, Γ x) α α).re := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  linarith

/-! ## Theorem 2 -/

/-- **Theorem 2 for a gapped continuous model.** Let `Γ ≥ 0` be sectorial and zero outside the band
    `Δ ≤ |ω| ≤ E`, `Δ > 0`. There is a constant `K` such that for all `T ≥ 0`, `g > 0`, `δ < 1/2`
    and even impurity Hamiltonians `0 ≤ h ≤ Λ` for which the lowest point of the spectrum of the
    continuous Hamiltonian is separated from the rest by at least `g` (`HasContGap`), with
    `X = (2 + T + 1/g)/δ`: there is one auxiliary model with the sizes of `theorem_two` that gives
    the ground-state correlators of the continuous model (`IsGroundLimit`, which exist and are
    unique) to error `δ`, for all `‖A‖, ‖B‖ ≤ 1` and `|t| ≤ T`. -/
theorem theorem_two_continuous {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∀ (h : IOp m) (hh : HasPar (parity (Fin m)) h false), h.PosSemidef →
        ((Λ : ℂ) • 1 - h).PosSemidef → HasContGap Γ Δ E h g →
        ∃ (n₀ M k : ℕ) (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (u : ℝ) (hu : 0 < u)
          (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (q : List (ℂ × ℂ))
          (σ : Matrix (Kept m M k) (Kept m M k) ℂ),
          (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
          (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
          (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
          u ≤ ((2 + T + 1 / g) / δ) ^ K ∧
          (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
            ((2 + T + 1 / g) / δ) ^ K ∧
          σ.PosSemidef ∧ σ.trace = 1 ∧
          ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ t : ℝ, |t| ≤ T →
            ∃ c : ℂ, IsGroundLimit Γ Δ E h g A B t c ∧
              (∀ c', IsGroundLimit Γ Δ E h g A B t c' → c' = c) ∧
              ‖c - auxGroundR Γ q E k U hu hU h hh (fill k σ) A B t‖ ≤ δ := by
  obtain ⟨K, hK, H⟩ := theorem_two_gap (m := m) G hp h0 hΔ hE hΛ
  exact ⟨K, hK, fun T g δ hT hg hδ hδ2 h hh h1 h2 hgap => H T g δ hT hg hδ hδ2 h hh h1 h2
    (hgap.hasGap hΔ h1.1 (integrable_sectorial G) hp h0 hg)⟩

universe u

/-- **The bit complexity of Theorem 2 for a gapped continuous model**: `theorem_two_gap_bits` for
    all instances for which the lowest point of the spectrum of the continuous Hamiltonian is
    separated from the rest by at least `g`. The inputs are the times, `E`, `π`, the entries of `h`,
    `A`, `B`, and for each node its position, its weight and the entries of `Γ`. -/
theorem theorem_two_continuous_bits {S : Finset ℝ} {σ Cs r a : ℝ} (G : IsSectorial Γ S σ Cs r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∃ (n₀ M k : ℕ) (q : List (ℂ × ℂ)),
        (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
        (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
        (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
        GoodNodes S σ (((2 + T + 1 / g) / δ) ^ K) q ∧
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
          ((2 + T + 1 / g) / δ) ^ K ∧
        (∀ p ∈ q, ‖p.2‖ ≤ ((2 + T + 1 / g) / δ) ^ K ∧
          ∀ α α', ‖Γ p.1 α α'‖ ≤ ((2 + T + 1 / g) / δ) ^ K) ∧
        ∀ (Ω : Type u) (h A B : Ω → IOp m) (t : Ω → ℝ), ClusterFam Λ T h A B t →
          (∀ ω, HasContGap Γ Δ E (h ω) g) →
          ∃ (z : Ω → ℂ) (n b : ℕ), BitComputes (groundIn Γ q E h A B t) {z} n b δ ∧
            (n : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K ∧
            (b : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K * (1 + K * Real.log ((2 + T + 1 / g) / δ)) ∧
            (∀ x ∈ groundIn Γ q E h A B t, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            ∀ ω, ∃ c : ℂ, IsGroundLimit Γ Δ E (h ω) g (A ω) (B ω) (t ω) c ∧
              (∀ c', IsGroundLimit Γ Δ E (h ω) g (A ω) (B ω) (t ω) c' → c' = c) ∧
              ‖c - z ω‖ ≤ 2 * δ := by
  obtain ⟨K, hK, H⟩ := theorem_two_gap_bits.{u} (m := m) G hp h0 hΔ hE hΛ
  refine ⟨K, hK, fun T g δ hT hg hδ hδ2 => ?_⟩
  obtain ⟨n₀, M, k, q, c1, c2, c3, c4, c5, c6, c7, c8⟩ := H T g δ hT hg hδ hδ2
  exact ⟨n₀, M, k, q, c1, c2, c3, c4, c5, c6, c7, fun Ω h A B t hF hgap =>
    c8 Ω h A B t hF fun ω =>
      (hgap ω).hasGap hΔ (hF.pos ω).1 (integrable_sectorial G) hp h0 hg⟩

/-- **The cost of Theorem 2 for a gapped continuous model**: the operation count alone. One program
    for all instances computes the ground-state correlators up to `2δ` in at most `X^K` operations,
    `X = (2 + T + 1/g)/δ`. -/
theorem theorem_two_continuous_cost {S : Finset ℝ} {σ Cs r a : ℝ} (G : IsSectorial Γ S σ Cs r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∃ (n₀ M k : ℕ) (q : List (ℂ × ℂ)),
        (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
        (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
        (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
          ((2 + T + 1 / g) / δ) ^ K ∧
        ∀ (Ω : Type u) (h A B : Ω → IOp m) (t : Ω → ℝ), ClusterFam Λ T h A B t →
          (∀ ω, HasContGap Γ Δ E (h ω) g) →
          ∃ (z : Ω → ℂ) (n : ℕ), Computes (groundIn Γ q E h A B t) {z} n ∧
            (n : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K ∧
            ∀ ω, ∃ c : ℂ, IsGroundLimit Γ Δ E (h ω) g (A ω) (B ω) (t ω) c ∧
              (∀ c', IsGroundLimit Γ Δ E (h ω) g (A ω) (B ω) (t ω) c' → c' = c) ∧
              ‖c - z ω‖ ≤ 2 * δ := by
  obtain ⟨K, hK, H⟩ := theorem_two_gap_cost.{u} (m := m) G hp h0 hΔ hE hΛ
  refine ⟨K, hK, fun T g δ hT hg hδ hδ2 => ?_⟩
  obtain ⟨n₀, M, k, q, c1, c2, c3, c4, c5, c6⟩ := H T g δ hT hg hδ hδ2
  exact ⟨n₀, M, k, q, c1, c2, c3, c4, c5, fun Ω h A B t hF hgap =>
    c6 Ω h A B t hF fun ω =>
      (hgap ω).hasGap hΔ (hF.pos ω).1 (integrable_sectorial G) hp h0 hg⟩

end ImpurityComplexity.ContGap
