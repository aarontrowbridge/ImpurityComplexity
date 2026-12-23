import ImpurityComplexity.GroundClose
import ImpurityComplexity.PowerState

/-!
# Theorem 2 with computed data

`ground_close_approx`: the model of `ground_close` stays within `δ` of every discrete bath close to
`Γ` when the exact rows `U` of the orbitals, the static matrix and the state on the kept sector are
replaced by computed ones. The rows enter through the swap (`model_error`), the static matrix
through the trial space (`ritz_discrete`), and the state through `keptCorr_state_le` on the
physical side.
The state need only be close to `Ph / tr Ph` once the energies of the static matrix on the range of
`Ph` lie in `[l, l + 7ρ]` (`ritz_width`), as the power method requires.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace ContinuousLinearMap Exchange DiscreteModel GappedHam ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

section ritz
variable {m L : ℕ} {D : DiscreteModel m L} {Δ W Λ v : ℝ}
  {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)} {e₀ g : ℝ}

/-- **Width of the low-energy space of the trial matrix.** Under the hypotheses of
    `ritz_discrete`, the energies of `T` below `l + g/2` lie in `[l, l + 7ρ]`. -/
theorem ritz_width {n : Type*} [Fintype n] [DecidableEq n] (h : D.Bounds Δ W Λ v)
    {χ : EuclideanSpace ℂ (Finset (Fin m))} (hχ : ‖χ‖ = 1) (hχ0 : op D.Himp χ = 0)
    (hG : IsGround (op D.Ham) P₀ e₀ g) (hg : 0 < g) (h0 : P₀ ≠ 0) {ℓ : ℝ} (hℓ : 4 ≤ ℓ) {K : ℕ}
    (hK : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K)
    {J : Matrix (Kept m L K) n ℂ} (hJ : Jᴴ * J = 1) {θ ζ : ℝ}
    (hθ : ∀ ψ, op D.Ham ψ = (e₀ : ℂ) • ψ → ‖adjoint (embed m L K) ψ -
      op (J * Jᴴ) (adjoint (embed m L K) ψ)‖ ≤ θ * ‖ψ‖)
    {T : Matrix n n ℂ} (hTζ : ‖T - Jᴴ * keep K (HQ D) * J‖ ≤ ζ) {l : ℝ} (hl : IsLowest (op T) l)
    {Ph : Matrix n n ℂ} (hP : IsSpectralBelow (op T) (op Ph) (l + g / 2))
    (hτθ : Real.exp (-ℓ) + θ ≤ 1 / 2)
    (hsmall : 12 * ((Λ + W * K + v) * (Real.exp (-ℓ) + θ) + ζ) ≤ g) (ψ : EuclideanSpace ℂ n)
    (hψ : op Ph ψ = ψ) :
    (⟪ψ, op T ψ⟫_ℂ).re ≤ (l + 7 * ((Λ + W * K + v) * (Real.exp (-ℓ) + θ) + ζ)) * ‖ψ‖ ^ 2 := by
  have hW : 0 ≤ W := h.Δ_pos.le.trans h.Δ_le
  have hΛ := Λ_nonneg h
  set τ := Real.exp (-ℓ) with hτdef
  have hτ0 : 0 ≤ τ := (Real.exp_pos _).le
  have hG' : IsGround (gapped h).H P₀ (e₀ - D.eb) g := by
    rw [gapped_H h] at hG; exact hG.shift
  have hθ0 : 0 ≤ θ := by
    obtain ⟨ψ, hψ⟩ : ∃ ψ, P₀ ψ ≠ 0 := by
      by_contra h; push Not at h; exact h0 (ContinuousLinearMap.ext h)
    have := (norm_nonneg _).trans (hθ _ (hG.eig ψ))
    exact nonneg_of_mul_nonneg_left this (norm_pos_iff.mpr hψ)
  have eHK : op (keep K (HQ D)) = (trunc h K).HK := op_few_HQ h K
  have tl1 : ∀ s ψ, ‖(cutoff h K).P ((gapped h).U s (P₀ ψ))‖ ≤ τ * ‖P₀ ψ‖ := by
    intro s ψ
    have h1 := ground_tail_le h hχ hχ0 hG hg.le hℓ hK (X := 1) norm_one_matrix_le s ψ
    have e : op (imp (1 : IOp m) : Matrix (Occ m L) (Occ m L) ℂ) = 1 := by
      rw [imp, one_kronecker_one, op, map_one]
    rwa [e] at h1
  have hT : Trial (trunc h K) P₀ (ropL J) (op T) τ θ ζ ((Λ + W * K + v) * (τ + θ) + ζ) := by
    refine ⟨ropL_iso hJ, fun ψ => ?_, fun ψ => ?_, ?_, ?_⟩
    · have := tl1 0 ψ
      rwa [GappedHam.U, evol_zero] at this
    · have h1 := hθ _ (hG.eig ψ)
      have e : op (J * Jᴴ) = ropL J ∘L adjoint (ropL J) := by
        have := op_sandwich J 1
        rw [Matrix.mul_one] at this
        rw [this, op, map_one]; rfl
      rw [e] at h1; exact h1
    · rw [← eHK, ← op_compress, ← map_sub]; exact hTζ
    · have h1 : ‖(trunc h K).HK‖ ≤ Λ + W * K + v := by
        rw [← eHK]; exact norm_keep_HQ_le h K
      have h2 := mul_le_mul_of_nonneg_right h1 hθ0
      have h3 : 0 ≤ (Λ + W * K) * τ := by positivity
      show v * τ + _ + _ ≤ _
      linarith
  exact hT.spread hG' hg h0 hτ0 hθ0 hτθ hsmall hl hP hψ

/-- An isometry has norm at most one. -/
lemma norm_iso_le {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {J : Matrix a b ℂ} (hJ : Jᴴ * J = 1) : ‖J‖ ≤ 1 := by
  have h1 : ‖J‖ * ‖J‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hJ]; exact norm_one_matrix_le
  nlinarith [norm_nonneg J]

/-- The truncated correlator changes by at most `η` with the state on the trial space. -/
lemma keptCorr_state_le {K : ℕ} (hD : D.Bounds Δ W Λ v) {A B : IOp m} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) (t : ℝ) {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix (Kept m L K) n ℂ}
    (hJ : Jᴴ * J = 1) {σ σ' : Matrix n n ℂ} {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ X, ‖((σ' - σ) * X).trace‖ ≤ η * ‖X‖) :
    ‖keptCorr D K A B t (J * σ * Jᴴ) - keptCorr D K A B t (J * σ' * Jᴴ)‖ ≤ η := by
  set H := keep K (HQ D) with hHdef
  have hH : H.IsHermitian := by
    show (keep K (HQ D))ᴴ = keep K (HQ D)
    rw [keep, conjTranspose_submatrix, (HQ_herm hD).eq]
  set Z := exp ((Complex.I * t) • H) * keep K (imp A) * exp ((-(Complex.I * t)) • H) *
    keep K (imp B) with hZ
  have e : ∀ X, keptCorr D K A B t X = (Z * X).trace := by
    intro X
    rw [keptCorr, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm, hZ]
    simp only [Matrix.mul_assoc]; rfl
  have hZ1 : ‖Z‖ ≤ 1 := by
    have p1 := norm_expI hH t
    have p2 := (norm_keep_le K _).trans ((norm_imp_le (L := L) A).trans hA)
    have p3 : ‖exp ((-(Complex.I * t)) • H)‖ ≤ 1 := norm_stepE hH t
    have p4 := (norm_keep_le K _).trans ((norm_imp_le (L := L) B).trans hB)
    refine (norm_mul_le _ _).trans (mul_le_one' ((norm_mul_le _ _).trans (mul_le_one'
      ((norm_mul_le _ _).trans (mul_le_one' p1 (norm_nonneg _) p2)) (norm_nonneg _) p3))
      (norm_nonneg _) p4)
  have hJ1 := norm_iso_le hJ
  have hX : ‖Jᴴ * Z * J‖ ≤ 1 := by
    refine (l2_opNorm_mul _ _).trans (mul_le_one' ((l2_opNorm_mul _ _).trans (mul_le_one' ?_
      (norm_nonneg _) hZ1)) (norm_nonneg _) hJ1)
    rw [l2_opNorm_conjTranspose]; exact hJ1
  have e3 : ∀ Y : Matrix n n ℂ, (Z * (J * Y * Jᴴ)).trace = (Y * (Jᴴ * Z * J)).trace := by
    intro Y
    rw [trace_mul_comm]
    have : J * Y * Jᴴ * Z = J * (Y * Jᴴ * Z) := by simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : keptCorr D K A B t (J * σ * Jᴴ) - keptCorr D K A B t (J * σ' * Jᴴ) =
      -((σ' - σ) * (Jᴴ * Z * J)).trace := by
    rw [e, e, e3, e3, ← trace_sub, ← Matrix.sub_mul, ← trace_neg, ← Matrix.neg_mul, neg_sub]
  rw [e2, norm_neg]
  exact (hη _).trans (mul_le_of_le_one_right hη0 hX)

end ritz

section ground
variable {m L M n₀ K : ℕ} {D : DiscreteModel m L} {Δ E Λ v : ℝ} {h : IOp m}

/-- **Theorem 2 for one discrete bath, with an approximate state.** As `ground_error`, for any
    density matrix `σ'` that is within `ηs` of `Ph / tr Ph` once the energies of `Tm` on the range
    of `Ph` lie in `[l, l + 7ρ]`. -/
theorem ground_error_approx (hD : D.Bounds Δ E Λ v) (hDh : D.Himp = h)
    (hh : HasPar (parity (Fin m)) h false)
    {χ : EuclideanSpace ℂ (Finset (Fin m))} (hχ : ‖χ‖ = 1) (hχ0 : op D.Himp χ = 0)
    {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)} {e₀ g : ℝ}
    (hG : IsGround (op D.Ham) P₀ e₀ g) (hg : 0 < g) (h0 : P₀ ≠ 0)
    {A B : IOp m} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hK : cutoffConst Δ E Λ v * (ℓ / Real.log ℓ) ≤ K) (hK0 : 0 < K)
    {u : ℝ} {U U₁ : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} (hu : 0 < u)
    (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (hU₁ : ∀ c, ∑ a, ‖U₁ a c‖ ≤ u)
    (horth : U₁ * gram D E n₀ * U₁ᴴ = 1) {ζ' θ : ℝ} (hζ'0 : 0 ≤ ζ')
    (hζ' : ∀ c, ‖orbV D E n₀ c - ∑ a, ⟪corb D E U₁ a, orbV D E n₀ c⟫_ℂ • corb D E U₁ a‖ ≤ ζ')
    (hθ : orbErr (amp1 D) Δ E 0 n₀ + Nch m n₀ * ζ' * (4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E) ≤ θ)
    {Tm : Matrix (Kept m M K) (Kept m M K) ℂ} {ζ : ℝ}
    (hTm : ‖Tm - keep K (statH h U₁ (gram D E n₀) (emom D E n₀))‖ ≤ ζ)
    {l : ℝ} (hl : IsLowest (op Tm) l) {Ph : Matrix (Kept m M K) (Kept m M K) ℂ}
    (hP : IsSpectralBelow (op Tm) (op Ph) (l + g / 2))
    (hτθ : Real.exp (-ℓ) + θ ≤ 1 / 2)
    (hsmall : 12 * ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ) ≤ g)
    {q : List (ℂ × ℂ)} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {η κ : ℝ} (hη : 0 ≤ η)
    (hc : Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T η)
    (hκ : ∀ o', ‖HS (fun p => |D.ε p|) (gamp D E n₀)
      (swapStep U hu hU (part B o') o' (part_par B o')) -
      HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U₁ hu hU₁ (part B o') o' (part_par B o'))‖ ≤ κ)
    {σ' : Matrix (Kept m M K) (Kept m M K) ℂ} (hσ'0 : σ'.PosSemidef) (hσ'1 : σ'.trace = 1)
    {ηs : ℝ} (hηs : 0 ≤ ηs)
    (hσ' : (∀ ψ, op Ph ψ = ψ → (⟪ψ, op Tm ψ⟫_ℂ).re ≤
        (l + 7 * ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ)) * ‖ψ‖ ^ 2) →
      ∀ X, ‖((σ' - Ph.trace⁻¹ • Ph) * X).trace‖ ≤ ηs * ‖X‖) :
    ‖corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E K U hu hU h hh (fill K σ') A B ht‖ ≤
      16 * ((1 + v * |t|) * Real.exp (-ℓ) + θ + ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ) / g) +
      ηs + 4 * (Real.exp (η * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2) - 1 +
        2 * (κ * (Real.pi / 2 * u))) := by
  obtain ⟨Φ, hΦ⟩ := exists_orbIso (orthonormal_corb horth)
  have hH : star (op D.Ham) = op D.Ham := by
    rw [DiscreteModel.gapped_H hD]; exact star_shift (gapped hD).H_sa
  have hlow : ∀ φ, e₀ * ‖φ‖ ^ 2 ≤ (⟪φ, op D.Ham φ⟫_ℂ).re := hG.energy_ge hH hg.le
  have hhD : HasPar (parity (Fin m)) D.Himp false := hDh ▸ hh
  have hh1 : h.IsHermitian := hDh ▸ hD.imp_nonneg.1
  have hθ' : ∀ ψ, op D.Ham ψ = (e₀ : ℂ) • ψ → ‖adjoint (embed m L K) ψ -
      op (orbK K Φ * (orbK K Φ)ᴴ) (adjoint (embed m L K) ψ)‖ ≤ θ * ‖ψ‖ := fun ψ hψ =>
    (ground_weight_keep hhD hD (orthonormal_corb horth) hΦ hlow hψ hζ'0 hζ' K).trans
      (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))
  have hT' : ‖Tm - (orbK K Φ)ᴴ * keep K (HQ D) * orbK K Φ‖ ≤ ζ := by
    rw [static_matrix_keep hhD hΦ K, hDh]; exact hTm
  obtain ⟨htr, hR⟩ := ritz_discrete hD hχ hχ0 hG hg h0 hA hB t hℓ hK (orbK_iso hΦ K) hθ' hT' hl hP
    hτθ hsmall
  have hgap := ritz_width hD hχ hχ0 hG hg h0 hℓ hK (orbK_iso hΦ K) hθ' hT' hl hP hτθ hsmall
  set σ := Ph.trace⁻¹ • Ph with hσdef
  set R := orbK K Φ * σ * (orbK K Φ)ᴴ with hRdef
  set R' := orbK K Φ * σ' * (orbK K Φ)ᴴ with hR'def
  have hR1 : ‖corr D.Ham (imp A) (imp B) P₀ t - keptCorr D K A B t R‖ ≤
      16 * ((1 + v * |t|) * Real.exp (-ℓ) + θ +
        ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ) / g) := by
    have eR : R = Ph.trace⁻¹ • (orbK K Φ * Ph * (orbK K Φ)ᴴ) := by
      rw [hRdef, hσdef, Matrix.mul_smul, Matrix.smul_mul]
    rw [keptCorr, eR]; exact hR
  have hR2 : ‖keptCorr D K A B t R - keptCorr D K A B t R'‖ ≤ ηs :=
    keptCorr_state_le hD hA hB t (orbK_iso hΦ K) hηs (hσ' hgap)
  obtain ⟨hs0, hs1⟩ := start_state (K := K) hσ'0 hσ'1
  set εm := Real.exp (η * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2) - 1 +
    2 * (κ * (Real.pi / 2 * u))
  have hmodel : ∀ o o', ‖qsec (· = 0) (ruleG Γ q E n₀)
      (((phase m M)ᴴ * fill K σ' * phase m M) ⊗ₖ zeroK K)
      (groundS U hu hU hh ht A B o o') - keptCorr D K (part A o) (part B o') t R'‖ ≤ εm := by
    intro o o'
    have h1 := model_error (D := D) (E := E) hh1 hu hU hU₁ hh ht hA hB o o' hK0 hs0 hs1 htT hη hc
      (hκ o')
    have h2 := kstate_ground (K := K) hDh hh1 (HQ_herm hD) U₁ hu hU₁ hh ht A B o o'
      (swap_few (D := D) (E := E) (U := U₁) (hu := hu) (hU := hU₁) (B := part B o') (o := o')
        (hB := part_par B o') (w := fun p => |D.ε p|) hΦ σ')
    rwa [h2] at h1
  have e : corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E K U hu hU h hh (fill K σ') A B ht =
      (corr D.Ham (imp A) (imp B) P₀ t - keptCorr D K A B t R) +
      (keptCorr D K A B t R - keptCorr D K A B t R') + ∑ o, ∑ o',
        (keptCorr D K (part A o) (part B o') t R' - qsec (· = 0) (ruleG Γ q E n₀)
          (((phase m M)ᴴ * fill K σ' * phase m M) ⊗ₖ zeroK K)
          (groundS U hu hU hh ht A B o o')) := by
    rw [← keptCorr_parts (D := D) A B t R']
    simp only [auxGround, groundS, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖∑ o, ∑ o', (keptCorr D K (part A o) (part B o') t R' - qsec (· = 0) (ruleG Γ q E n₀)
      (((phase m M)ᴴ * fill K σ' * phase m M) ⊗ₖ zeroK K) (groundS U hu hU hh ht A B o o'))‖ ≤
      4 * εm := by
    calc _ ≤ ∑ o : Bool, ∑ o' : Bool, εm := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o' _ => ?_)
          rw [norm_sub_rev]; exact hmodel o o'
      _ = 4 * εm := by simp only [Fintype.sum_bool]; ring
  linarith [norm_add_le (corr D.Ham (imp A) (imp B) P₀ t - keptCorr D K A B t R)
    (keptCorr D K A B t R - keptCorr D K A B t R')]

/-- The constant `γ` of `ground_close_approx`. -/
noncomputable def gamC (E v : ℝ) (n₀ : ℕ) : ℝ := (1 + E) * ((1 + 2 / E) ^ (2 * n₀) * v ^ 2)

/-- The constant `c₀` of `ground_close_approx`. -/
noncomputable def c0C (Δ E : ℝ) (n₀ : ℕ) : ℝ :=
  (1 + 2 / E) ^ (2 * n₀) * ((1 + 5 / Δ) + (1 + E + 5 * E / Δ))

/-- `ground_close_approx` for one discrete bath with closeness `ε`. -/
lemma close_one {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hi : MeasureTheory.Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {T g δ : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hg : 0 < g) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {s b : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hb : 1 ≤ b) (hO : OrbData (gramΓ Γ E n₀) U (s ^ 2) b) {u : ℝ} (hu : 0 < u)
    (hu2 : 2 * Nch m n₀ * b ≤ u) {U' : Matrix (Fin M) (Fin (Nch m n₀)) ℂ}
    (hU' : ∀ c, ∑ a, ‖U' a c‖ ≤ u) {εU : ℝ} (hεU0 : 0 ≤ εU) (hUU : ∀ a c, ‖U' a c - U a c‖ ≤ εU)
    {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hK : cutoffConst Δ E Λ (vΓ Γ) * (ℓ / Real.log ℓ) ≤ K) (hK0 : 0 < K)
    (hW : ((1 + vΓ Γ * T) + (Λ + E * K + vΓ Γ) / g) *
      (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) ≤ δ / 64)
    (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef)
    (h2 : ((Λ : ℂ) • 1 - h).PosSemidef) {χ : EuclideanSpace ℂ (Finset (Fin m))} (hχ : ‖χ‖ = 1)
    (hχ0 : op h χ = 0) {Tm : Matrix (Kept m M K) (Kept m M K) ℂ} {ζT : ℝ}
    (hTm : ‖Tm - keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))‖ ≤ ζT) (hζT : ζT ≤ g / 24)
    {ζ₀ : ℝ} (hζ₀ : 0 < ζ₀) (hζ₀δ : ζ₀ ≤ g * δ / 64)
    {l : ℝ} {Ph : Matrix (Kept m M K) (Kept m M K) ℂ} (hl : IsLowest (op Tm) l)
    (hP : IsSpectralBelow (op Tm) (op Ph) (l + g / 2))
    {σ' : Matrix (Kept m M K) (Kept m M K) ℂ} (hσ'0 : σ'.PosSemidef) (hσ'1 : σ'.trace = 1)
    {ηs : ℝ} (hηs : 0 ≤ ηs)
    (hσ' : (∀ ψ, op Ph ψ = ψ → (⟪ψ, op Tm ψ⟫_ℂ).re ≤ (l + 7 * ((Λ + E * K + vΓ Γ) *
        (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) + (ζ₀ + ζT))) * ‖ψ‖ ^ 2) →
      ∀ X, ‖((σ' - Ph.trace⁻¹ • Ph) * X).trace‖ ≤ ηs * ‖X‖)
    {q : List (ℂ × ℂ)} {εq : ℝ} (hεq0 : 0 ≤ εq)
    (hεq : ((1 + 2 / E) ^ n₀) ^ 2 * εq * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 ≤ δ / 128) 
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ka : 16 * (Nch m n₀ : ℝ) ^ 8 * b ^ 4 * gamC E (vΓ Γ) n₀ ^ 2 * (c0C Δ E n₀ * ε) ≤ s ^ 2)
    (kb : (Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c0C Δ E n₀ * ε ≤ b)
    (kc : (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
      ((2 * b) ^ 2 * gamC E (vΓ Γ) n₀ * ((Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c0C Δ E n₀ * ε +
        c0C Δ E n₀ * ε)) ≤ ζ₀)
    (kd : Real.pi * Nch m n₀ * M * ((Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c0C Δ E n₀) *
      ((1 + 2 / E) ^ n₀ * vΓ Γ) * ε ≤ δ / 32)
    (ke : Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T *
      (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 * ε ≤ δ / 128)
    {L : ℕ} (D : DiscreteModel m L) (hDh : D.Himp = h) (hD : Approx D Γ Δ E ε)
    (hc : Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T
        (((1 + 2 / E) ^ n₀) ^ 2 * εq + Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T * ε))
    {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)} {e₀ : ℝ}
    (hG : IsGround (op D.Ham) P₀ e₀ g) (hP₀ : P₀ ≠ 0) {A B : IOp m} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    ‖corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E K U' hu hU' h hh (fill K σ') A B ht‖ ≤
      δ + 16 * ζT / g + 8 * Real.pi * (Nch m n₀ * M) * ((1 + 2 / E) ^ n₀ * vΓ Γ) * εU + ηs := by
  have hE0 : 0 < E := hΔ.trans_le hE
  set v := vΓ Γ with hvdef
  have hv1 : 1 ≤ v := one_le_vΓ
  have hN0 : (0 : ℝ) ≤ Nch m n₀ := Nat.cast_nonneg _
  have hMN : (M : ℝ) ≤ Nch m n₀ := by exact_mod_cast hO.le
  obtain ⟨Bm, hBm⟩ : ∃ Bm : ℝ, Bm = (1 + 2 / E) ^ n₀ := ⟨_, rfl⟩
  have hB0 : 0 ≤ Bm := by rw [hBm]; positivity
  have hE1 : 1 ≤ 1 + 2 / E := by have : 0 ≤ 2 / E := by positivity
                                 linarith
  have hE2 : 1 ≤ (1 + 2 / E) ^ (2 * n₀) := one_le_pow₀ hE1
  set γ := gamC E v n₀ with hγ
  have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv1
  have hγ1 : 1 ≤ γ := by
    rw [hγ, gamC]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_mul_of_one_le_of_one_le hE2 hv2)
  have hgr : (1 + 2 / E) ^ (2 * n₀) * v ^ 2 ≤ γ := by
    rw [hγ, gamC]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hem : E * (1 + 2 / E) ^ (2 * n₀) * v ^ 2 ≤ γ := by
    rw [hγ, gamC, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  set c₀ := c0C Δ E n₀ with hc₀
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀, c0C]; positivity
  have hb0 : 0 < b := by linarith
  obtain ⟨cb, hcb⟩ : ∃ cb : ℝ, cb = (Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c₀ := ⟨_, rfl⟩
  have hcb0 : 0 ≤ cb := by rw [hcb]; positivity
  have hB' : D.Bounds Δ E Λ v :=
    bounds_of hD hε1 hΔ hE (by rw [hDh]; exact h1) (by rw [hDh]; exact h2)
  have hDv : D.v ≤ v := v_le_vΓ hD hε1
  have hgd : ∀ c c', ‖gram D E n₀ c c' - gramΓ Γ E n₀ c c'‖ ≤ c₀ * ε := fun c c' => by
    refine (gram_close hD hΔ hE0 c c').trans (mul_le_mul_of_nonneg_right ?_ hε0.le)
    rw [hc₀]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ 1 + E + 5 * E / Δ := by positivity
    linarith
  have hed : ∀ c c', ‖emom D E n₀ c c' - emomΓ Γ E n₀ c c'‖ ≤ c₀ * ε := fun c c' => by
    refine (emom_close hD hΔ hE0 c c').trans (mul_le_mul_of_nonneg_right ?_ hε0.le)
    rw [hc₀]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ 1 + 5 / Δ := by positivity
    linarith
  -- orthonormal rows for the bath
  have hκa : 16 * (Nch m n₀ : ℝ) ^ 8 * b ^ 4 * γ ^ 2 * (c₀ * ε) ≤ min (s ^ 2) 1 := by
    rw [min_eq_left (pow_le_one₀ hs.le hs1)]; exact ka
  obtain ⟨U₁, horth, hdU, hrest⟩ := hO.perturb (G' := gram D E n₀) gram_herm hgd
    (fun c c' => (norm_gramΓ_le hi hp h0 hΔ hE c c').trans hgr) hb hγ1 hκa
  have hdU' : ∀ a c, ‖U₁ a c - U a c‖ ≤ cb * ε := fun a c => by
    have h3 := hdU a c; rw [hcb]; linarith
  have kb' : cb * ε ≤ b := by rw [hcb]; exact kb
  have hUe : ∀ a c, ‖U a c‖ ≤ 2 * b := fun a c => by
    have := hO.bound a c; linarith
  have hU₁e : ∀ a c, ‖U₁ a c‖ ≤ 2 * b := fun a c => by
    have h3 := hO.bound a c
    have h4 := norm_sub_norm_le (U₁ a c) (U a c)
    linarith [hdU' a c, kb']
  have hU₁ : ∀ c, ∑ a, ‖U₁ a c‖ ≤ u := fun c => by
    calc ∑ a, ‖U₁ a c‖ ≤ ∑ _a : Fin M, 2 * b := Finset.sum_le_sum fun a _ => hU₁e a c
      _ = 2 * M * b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * Nch m n₀ * b := by gcongr
      _ ≤ u := hu2
  -- the error of the orbitals
  have hζ' : ∀ c, ‖orbV D E n₀ c - ∑ a, ⟪corb D E U₁ a, orbV D E n₀ c⟫_ℂ • corb D E U₁ a‖ ≤
      √(2 * s ^ 2) := fun c => by
    calc _ = √(‖orbV D E n₀ c - ∑ a, ⟪corb D E U₁ a, orbV D E n₀ c⟫_ℂ • corb D E U₁ a‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [rest_corb horth c]; exact hrest c)
  have hθ : orbErr (amp1 D) Δ E 0 n₀ + Nch m n₀ * √(2 * s ^ 2) *
      (4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E) ≤ thErr m n₀ Δ E v s := by
    have h3 : orbErr (amp1 D) Δ E 0 n₀ ≤ 2 * v * (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1)) := by
      rw [orbErr, mul_zero, zero_div, add_zero]
      exact mul_le_mul_of_nonneg_right ((sum_amp1_le D).trans (by linarith)) (by positivity)
    rw [thErr]; linarith
  have hθ0 : 0 ≤ thErr m n₀ Δ E v s := by rw [thErr]; positivity
  -- the static matrix
  have hTm0 : ‖keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)) -
      keep K (statH h U₁ (gram D E n₀) (emom D E n₀))‖ ≤ ζ₀ := by
    have e : keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)) -
        keep K (statH h U₁ (gram D E n₀) (emom D E n₀)) =
        keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀) - statH h U₁ (gram D E n₀) (emom D E n₀)) :=
      by ext i j; simp [keep]
    rw [e]
    refine (norm_keep_le K _).trans ?_
    refine (statH_sub_le h (u := 2 * b) (γ := γ) (κ := cb * ε + c₀ * ε) (by linarith) hγ1 hUe
      hU₁e (fun c c' => (norm_gram_le hD hε1 hΔ hE0 c c').trans hgr)
      (fun c c' => (norm_emomΓ_le hi hp h0 hΔ hE c c').trans hem)
      (fun c c' => (norm_emom_le hD hε1 hΔ hE0 c c').trans hem) (by positivity)
      (fun a c => by rw [norm_sub_rev]; linarith [hdU' a c, mul_nonneg hc₀0 hε0.le])
      (fun c c' => by rw [norm_sub_rev]; linarith [hgd c c', mul_nonneg hcb0 hε0.le])
      (fun c c' => by rw [norm_sub_rev]; linarith [hed c c', mul_nonneg hcb0 hε0.le])).trans ?_
    calc _ = (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
          ((2 * b) ^ 2 * γ * ((Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c₀ * ε + c₀ * ε)) := by rw [hcb]
      _ ≤ _ := kc
  have hTm' : ‖Tm - keep K (statH h U₁ (gram D E n₀) (emom D E n₀))‖ ≤ ζ₀ + ζT := by
    have e : Tm - keep K (statH h U₁ (gram D E n₀) (emom D E n₀)) =
        (Tm - keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))) +
        (keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)) -
          keep K (statH h U₁ (gram D E n₀) (emom D E n₀))) := by abel
    rw [e]; exact (norm_add_le _ _).trans (by linarith)
  -- the swap steps
  set κ := 2 * u⁻¹ * (Nch m n₀ * (M * ((εU + cb * ε) * (Bm * v)))) with hκdef
  have hsw : ∀ o', ‖HS (fun p => |D.ε p|) (gamp D E n₀)
      (swapStep U' hu hU' (part B o') o' (part_par B o')) - HS (fun p => |D.ε p|) (gamp D E n₀)
      (swapStep U₁ hu hU₁ (part B o') o' (part_par B o'))‖ ≤ κ := by
    intro o'
    refine (norm_swap_sub_le _ _ hu hU' hU₁ _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h3 : ∀ c a, ‖U' a c - U₁ a c‖ * √(∑ p, ‖gamp D E n₀ c p‖ ^ 2) ≤
        (εU + cb * ε) * (Bm * v) := by
      intro c a
      have h4 : ‖U' a c - U₁ a c‖ ≤ εU + cb * ε := by
        have e : U' a c - U₁ a c = (U' a c - U a c) - (U₁ a c - U a c) := by ring
        rw [e]; exact (_root_.norm_sub_le _ _).trans (add_le_add (hUU a c) (hdU' a c))
      refine mul_le_mul h4 ?_ (Real.sqrt_nonneg _) (by positivity)
      refine (sqrt_gamp_le hD.1 hΔ hE0 c).trans ?_
      rw [hBm]; exact mul_le_mul_of_nonneg_left hDv (by positivity)
    refine (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => h3 c a).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the rule
  rw [← hBm] at hc
  have hη0 : 0 ≤ Bm ^ 2 * εq + Cq Bm (2 * Bm / Δ) Δ T * ε := by
    have : 0 ≤ Cq Bm (2 * Bm / Δ) Δ T := by rw [Cq]; have := hu.le; positivity
    positivity
  have hηZ : (Bm ^ 2 * εq + Cq Bm (2 * Bm / Δ) Δ T * ε) *
      (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 ≤ δ / 64 := by
    have h3 : Cq Bm (2 * Bm / Δ) Δ T * ε * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 =
        Cq Bm (2 * Bm / Δ) Δ T * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 * ε := by ring
    rw [hBm] at h3 ⊢
    have e : (((1 + 2 / E) ^ n₀) ^ 2 * εq +
        Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T * ε) *
        (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 =
        ((1 + 2 / E) ^ n₀) ^ 2 * εq * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 +
        Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T * ε *
          (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 := by ring
    rw [e, h3]
    linarith [hεq, ke]
  have hκ1 : 2 * u⁻¹ * (Nch m n₀ * (M * (cb * ε * (Bm * v)))) * (Real.pi / 2 * u) ≤ δ / 32 := by
    have hu' : u⁻¹ * u = 1 := inv_mul_cancel₀ hu.ne'
    calc _ = Real.pi * Nch m n₀ * M * ((Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c₀) * (Bm * v) * ε := by
          rw [hcb]
          linear_combination (Real.pi * Nch m n₀ * M * ((Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c₀) *
            (Bm * v) * ε) * hu'
      _ ≤ _ := by rw [hBm]; exact kd
  have hκ2 : κ * (Real.pi / 2 * u) = 2 * u⁻¹ * (Nch m n₀ * (M * (cb * ε * (Bm * v)))) *
      (Real.pi / 2 * u) + Real.pi * (Nch m n₀ * M) * (Bm * v) * εU := by
    have hu' : u⁻¹ * u = 1 := inv_mul_cancel₀ hu.ne'
    rw [hκdef]
    linear_combination (Real.pi * (Nch m n₀ * M) * (Bm * v) * εU) * hu'
  obtain ⟨hτθ, -, htot⟩ := budget (a := Λ + E * K + v) (ζ := g * δ / 64) hδ hδ2 hg
    (by linarith) ht htT hθ0 (by positivity) hW le_rfl hη0 (sq_nonneg _) hηZ hκ1
  -- the energy part is small
  have haτ : (Λ + E * K + v) * (Real.exp (-ℓ) + thErr m n₀ Δ E v s) ≤ g * δ / 64 := by
    have he := Real.exp_pos (-ℓ)
    have hvT : 0 ≤ v * T := by positivity
    have ha0 : 0 ≤ (Λ + E * K + v) / g := by positivity
    have h3 : (Λ + E * K + v) / g * (Real.exp (-ℓ) + thErr m n₀ Δ E v s) ≤ δ / 64 := by
      have : 0 ≤ (1 + v * T) * (Real.exp (-ℓ) + thErr m n₀ Δ E v s) := by positivity
      have h4 := hW
      rw [add_mul] at h4
      linarith
    have e : (Λ + E * K + v) * (Real.exp (-ℓ) + thErr m n₀ Δ E v s) =
        g * ((Λ + E * K + v) / g * (Real.exp (-ℓ) + thErr m n₀ Δ E v s)) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hg.ne']
    rw [e]
    have := mul_le_mul_of_nonneg_left h3 hg.le
    linarith
  have hsmall : 12 * ((Λ + E * K + v) * (Real.exp (-ℓ) + thErr m n₀ Δ E v s) +
      (ζ₀ + ζT)) ≤ g := by
    have : g * δ ≤ g * (1 / 2) := mul_le_mul_of_nonneg_left hδ2.le hg.le
    linarith
  have hζT0 : 0 ≤ ζT := (norm_nonneg _).trans hTm
  have hκ0 : 0 ≤ κ := by rw [hκdef]; positivity
  have hmain := ground_error_approx hB' hDh hh hχ (by rw [hDh]; exact hχ0) hG hg hP₀ hA hB ht htT
    hℓ hK hK0 hu hU' hU₁ horth (Real.sqrt_nonneg _) hζ' hθ hTm' hl hP hτθ hsmall hη0 hc hsw
    hσ'0 hσ'1 hηs hσ'
  refine hmain.trans ?_
  have e1 : ((Λ + E * K + v) * (Real.exp (-ℓ) + thErr m n₀ Δ E v s) + (ζ₀ + ζT)) / g ≤
      ((Λ + E * K + v) * (Real.exp (-ℓ) + thErr m n₀ Δ E v s) + g * δ / 64) / g + ζT / g := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hg.le
  rw [hκ2, ← hBm]
  have e2 : 16 * ζT / g = 16 * (ζT / g) := by ring
  rw [e2]
  linarith

/-- **One model for all discrete baths close to `Γ`, with computed data.** The hypotheses of
    `ground_close`, with exact rows `U` of entries at most `b`, and computed data: rows `U'` within
    `εU` of `U`, a static matrix `Tm` within `ζT` of the exact one, and a state `σ'` within `ηs` of
    `Ph / tr Ph` once the energies of `Tm` below `l + g/2` lie in `[l, l + 7ρ]`. The correlator
    of the model is within `δ + 16 ζT/g + 8π N M (1+2/E)^n₀ v εU + ηs` of every discrete bath. -/
theorem ground_close_approx {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hi : MeasureTheory.Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {T g δ : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hg : 0 < g) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {s b : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hb : 1 ≤ b) (hO : OrbData (gramΓ Γ E n₀) U (s ^ 2) b) {u : ℝ} (hu : 0 < u)
    (hu2 : 2 * Nch m n₀ * b ≤ u) {U' : Matrix (Fin M) (Fin (Nch m n₀)) ℂ}
    (hU' : ∀ c, ∑ a, ‖U' a c‖ ≤ u) {εU : ℝ} (hεU0 : 0 ≤ εU) (hUU : ∀ a c, ‖U' a c - U a c‖ ≤ εU)
    {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hK : cutoffConst Δ E Λ (vΓ Γ) * (ℓ / Real.log ℓ) ≤ K) (hK0 : 0 < K)
    (hW : ((1 + vΓ Γ * T) + (Λ + E * K + vΓ Γ) / g) *
      (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) ≤ δ / 64)
    (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef)
    (h2 : ((Λ : ℂ) • 1 - h).PosSemidef) {χ : EuclideanSpace ℂ (Finset (Fin m))} (hχ : ‖χ‖ = 1)
    (hχ0 : op h χ = 0) {Tm : Matrix (Kept m M K) (Kept m M K) ℂ} {ζT : ℝ}
    (hTm : ‖Tm - keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))‖ ≤ ζT) (hζT : ζT ≤ g / 24)
    {ζ₀ : ℝ} (hζ₀ : 0 < ζ₀) (hζ₀δ : ζ₀ ≤ g * δ / 64)
    {l : ℝ} {Ph : Matrix (Kept m M K) (Kept m M K) ℂ} (hl : IsLowest (op Tm) l)
    (hP : IsSpectralBelow (op Tm) (op Ph) (l + g / 2))
    {σ' : Matrix (Kept m M K) (Kept m M K) ℂ} (hσ'0 : σ'.PosSemidef) (hσ'1 : σ'.trace = 1)
    {ηs : ℝ} (hηs : 0 ≤ ηs)
    (hσ' : (∀ ψ, op Ph ψ = ψ → (⟪ψ, op Tm ψ⟫_ℂ).re ≤ (l + 7 * ((Λ + E * K + vΓ Γ) *
        (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) + (ζ₀ + ζT))) * ‖ψ‖ ^ 2) →
      ∀ X, ‖((σ' - Ph.trace⁻¹ • Ph) * X).trace‖ ≤ ηs * ‖X‖)
    {q : List (ℂ × ℂ)} {εq : ℝ} (hεq0 : 0 ≤ εq)
    (hq : ∀ (L : ℕ) (D : DiscreteModel m L) (ε' : ℝ), Approx D Γ Δ E ε' →
      Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T
        (((1 + 2 / E) ^ n₀) ^ 2 * εq + Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T * ε'))
    (hεq : ((1 + 2 / E) ^ n₀) ^ 2 * εq * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 ≤ δ / 128) :
    ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h → Approx D Γ Δ E ε →
      ∀ P₀ e₀, IsGround (op D.Ham) P₀ e₀ g → P₀ ≠ 0 →
      ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ (t : ℝ) (ht : 0 ≤ t), t ≤ T →
        ‖corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E K U' hu hU' h hh (fill K σ') A B ht‖ ≤
          δ + 16 * ζT / g + 8 * Real.pi * (Nch m n₀ * M) * ((1 + 2 / E) ^ n₀ * vΓ Γ) * εU +
            ηs := by
  have hE0 : 0 < E := hΔ.trans_le hE
  set v := vΓ Γ with hvdef
  have hN0 : (0 : ℝ) ≤ Nch m n₀ := Nat.cast_nonneg _
  have hγ0 : 0 ≤ gamC E v n₀ := by rw [gamC]; positivity
  have hc₀0 : 0 ≤ c0C Δ E n₀ := by rw [c0C]; positivity
  set Bm := (1 + 2 / E) ^ n₀ with hBm
  have hB0 : 0 ≤ Bm := by positivity
  set ca := 16 * (Nch m n₀ : ℝ) ^ 8 * b ^ 4 * gamC E v n₀ ^ 2 * c0C Δ E n₀ with hca
  set cb := (Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c0C Δ E n₀ with hcb
  set cc := (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
      ((2 * b) ^ 2 * gamC E v n₀ * (cb + c0C Δ E n₀)) with hcc
  set cd := Real.pi * Nch m n₀ * M * cb * (Bm * v) with hcd
  set ce := Cq Bm (2 * Bm / Δ) Δ T * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 with hce
  have hv0 : 0 ≤ v := zero_le_one.trans one_le_vΓ
  have hca0 : 0 ≤ ca := by positivity
  have hcb0 : 0 ≤ cb := by positivity
  have hcc0 : 0 ≤ cc := by positivity
  have hcd0 : 0 ≤ cd := by positivity
  have hce0 : 0 ≤ ce := by rw [hce, Cq]; have := hu.le; positivity
  set S := ca / s ^ 2 + cb / b + cc / ζ₀ + cd / (δ / 32) + ce / (δ / 128) with hS
  have p1 : 0 ≤ ca / s ^ 2 := by positivity
  have p2 : 0 ≤ cb / b := by positivity
  have p3 : 0 ≤ cc / ζ₀ := by positivity
  have p4 : 0 ≤ cd / (δ / 32) := by positivity
  have p5 : 0 ≤ ce / (δ / 128) := by positivity
  have hS0 : 0 ≤ S := by linarith
  set ε := 1 / (1 + S) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have ka : ca * ε ≤ s ^ 2 := eps_le (by positivity) hS0 (by linarith)
  have kb : cb * ε ≤ b := eps_le (by positivity) hS0 (by linarith)
  have kc : cc * ε ≤ ζ₀ := eps_le (by positivity) hS0 (by linarith)
  have kd : cd * ε ≤ δ / 32 := eps_le (by positivity) hS0 (by linarith)
  have ke : ce * ε ≤ δ / 128 := eps_le (by positivity) hS0 (by linarith)
  refine ⟨ε, hε0, fun L D hDh hD P₀ e₀ hG hP₀ A B hA hB t ht htT => ?_⟩
  refine close_one hi hp h0 hΔ hE hΛ hT hg hδ hδ2 hs hs1 hb hO hu hu2 hU' hεU0 hUU hℓ hK hK0 hW
    hh h1 h2 hχ hχ0 hTm hζT hζ₀ hζ₀δ hl hP hσ'0 hσ'1 hηs hσ' hεq0 hεq hε0 hε1 ?_ kb ?_ ?_ ?_ D hDh
    hD (hq L D ε hD) hG hP₀ hA hB ht htT
  · calc _ = ca * ε := by rw [hca]; ring
      _ ≤ _ := ka
  · calc _ = cc * ε := by rw [hcc, hcb]; ring
      _ ≤ _ := kc
  · calc _ = cd * ε := by rw [hcd, hcb]
      _ ≤ _ := kd
  · calc _ = ce * ε := by rw [hce]
      _ ≤ _ := ke

/-- The static matrix of computed data: rows `U'` and matrices `G'`, `W'` within `ε₁` of the
    exact `U`, `gramΓ` and `emomΓ` give a static matrix within a multiple of `ε₁`. -/
theorem static_sub_le {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hi : MeasureTheory.Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {U U' : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {b : ℝ} (hb : 1 ≤ b)
    (hU : ∀ a c, ‖U a c‖ ≤ b) {G' W' : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ} {ε₁ : ℝ}
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hUU : ∀ a c, ‖U' a c - U a c‖ ≤ ε₁)
    (hGG : ∀ c c', ‖G' c c' - gramΓ Γ E n₀ c c'‖ ≤ ε₁)
    (hWW : ∀ c c', ‖W' c c' - emomΓ Γ E n₀ c c'‖ ≤ ε₁) (K : ℕ) :
    ‖keep K (statH h U' G' W') - keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))‖ ≤
      (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
        ((2 * b) ^ 2 * (gamC E (vΓ Γ) n₀ + 1)) * ε₁ := by
  set γ := gamC E (vΓ Γ) n₀ with hγ
  have hE0 : 0 < E := hΔ.trans_le hE
  have hv1 : 1 ≤ vΓ Γ := one_le_vΓ
  have hE1 : 1 ≤ 1 + 2 / E := by have : 0 ≤ 2 / E := by positivity
                                 linarith
  have hE2 : 1 ≤ (1 + 2 / E) ^ (2 * n₀) := one_le_pow₀ hE1
  have hgr : (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2 ≤ γ := by
    rw [hγ, gamC]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hem : E * (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2 ≤ γ := by
    rw [hγ, gamC, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hγ0 : 0 ≤ γ := (by positivity : (0 : ℝ) ≤ (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2).trans hgr
  have e : keep K (statH h U' G' W') - keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)) =
      keep K (statH h U' G' W' - statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)) := by
    ext i j; simp [keep]
  rw [e]
  refine (norm_keep_le K _).trans ((statH_sub_le h (u := 2 * b) (γ := γ + 1) (κ := ε₁)
    (by linarith) (by linarith) (fun a c => ?_) (fun a c => ?_) (fun c c' => ?_) (fun c c' => ?_)
    (fun c c' => ?_) hε₁0 hUU hGG hWW).trans (le_of_eq (by ring)))
  · have h3 := norm_sub_norm_le (U' a c) (U a c)
    linarith [hUU a c, hU a c]
  · linarith [hU a c]
  · linarith [(norm_gramΓ_le hi hp h0 hΔ hE c c').trans hgr]
  · have h3 := norm_sub_norm_le (W' c c') (emomΓ Γ E n₀ c c')
    linarith [hWW c c', (norm_emomΓ_le hi hp h0 hΔ hE c c').trans hem]
  · linarith [(norm_emomΓ_le hi hp h0 hΔ hE c c').trans hem]

end ground

end ImpurityComplexity.Quench
