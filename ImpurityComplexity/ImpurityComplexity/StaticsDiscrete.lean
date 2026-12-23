import ImpurityComplexity.StaticsFrame

/-!
# Theorem 5 for discrete baths relative to an oracle for the statics

For the discrete model with a parity-even impurity Hamiltonian, `C_AB(t)` is computed to accuracy
`δ` from the answers of an oracle for the thermal expectation values of at most `4^(m (N+1))`
Majorana monomials in a rotated mode basis, each to accuracy `δ'` with
`4^(m (N+1)) δ' 6^(N+1) ≤ δ/2` (`theorem_five_discrete`). The rotation depends only on the model
and `N`.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix Majorana Exchange DiscreteModel
open scoped Kronecker Matrix.Norms.L2Operator

variable {m L : ℕ}

lemma DiscreteModel.Ham_herm (D : DiscreteModel m L) (hh : D.Himp.IsHermitian) :
    D.Ham.IsHermitian := by
  have h1 : (imp D.Himp : Op m L)ᴴ = imp D.Himp := by rw [imp_conj, hh.eq]
  have h2 : D.Hhybᴴ = D.Hhyb := by
    rw [Hhyb, conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, add_comm]
  show D.Hamᴴ = D.Ham
  rw [Ham, conjTranspose_add, conjTranspose_add, h1, h2, D.Hbath_conj]

/-- **Theorem 5 for discrete baths, relative to an oracle for the statics.** Let `Λ` be as in
    `dynamics_from_statics`, with `|ε_p| ≤ E`, and `N ≥ 2κ log(16κ/δ)`. There are a rotation `u` of
    the bath modes and a set `T` of at most `2 m (N + 1)` Majorana operators of the impurity and of
    the rotated modes such that, for every oracle for the thermal expectation values of the
    monomials `γ_S` with accuracy `δ'`, `4^(m (N+1)) δ' 6^(N+1) ≤ δ/2`, the `2^|T|` answers
    combined with the `β`-independent coefficients `staticCoef` and the weights give `C_AB(t)` to
    accuracy `δ`. -/
theorem theorem_five_discrete (D : DiscreteModel m L) (hev : parity (Fin m) * D.Himp =
    D.Himp * parity (Fin m)) (hh : D.Himp.IsHermitian) {Λi E Λ : ℝ}
    (hHi : ‖D.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : IOp m)‖ ≤ Λi / 2) (hE : ∀ p, |D.ε p| ≤ E)
    (hE0 : 0 ≤ E) (hΛdef : Λ = max (Λi + 4 * D.v) (E + D.v)) (hΛ : 0 < Λ) {β : ℝ} (hβ : 0 ≤ β)
    {A B : IOp m} (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {b ϑ : ℝ} (hb : b = β + 1 / Λ)
    (hϑ : ϑ = Real.pi / (2 * Λ * b)) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : 2 * kappa b ϑ t * Real.log (16 * kappa b ϑ t / δ) ≤ N) :
    ∃ (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))
      (T : Finset ((Fin m ⊕ Fin L) × Fin 2)), T.card ≤ 2 * m * (N + 1) ∧
      ∀ {δ' : ℝ} (O : StaticsOracle D.Ham β (D.majU u) δ'),
        4 ^ (m * (N + 1)) * δ' * 6 ^ (N + 1) ≤ δ / 2 →
        ‖correlator D.Ham β (imp A) (imp B) t - ∑ k ∈ Finset.range (N + 1),
          weight b ϑ t N k * staticEst D.Ham (imp A) (imp B) (D.majU u) T O.query k‖ ≤ δ := by
  set M := D.toModel hev
  obtain ⟨u, T, hT, hF⟩ := D.exists_frame hev N
  have hcard : T.card ≤ 2 * m * (N + 1) := by
    have h := M.finrank_krylov_le N
    rw [Fintype.card_fin] at h
    rw [hT]; nlinarith
  refine ⟨u, T, hcard, fun {δ'} O hδ' => ?_⟩
  have hH : M.H = D.Ham := toModel_H
  have hδ'0 : 0 ≤ δ' := (norm_nonneg _).trans (O.err ∅)
  have h2 : (2 : ℝ) ^ T.card ≤ 4 ^ (m * (N + 1)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have key := theorem_five_oracle (M := M) (hH ▸ D.Ham_herm hh) hF (toModel_hHi hHi)
    (toModel_hE hE) hE0 (by rw [toModel_v]; exact hΛdef) hΛ hβ (A := imp A) (B := imp B)
    ⟨A, rfl⟩ ((norm_imp_le A).trans hA1) ⟨B, rfl⟩ ((norm_imp_le B).trans hB1) hb hϑ t hδ hN
    (δ' := δ') ⟨O.query, by rw [hH]; exact O.err⟩ (le_trans (by gcongr) hδ')
  dsimp only at key
  rwa [hH] at key

end ImpurityComplexity
