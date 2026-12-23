import ImpurityComplexity.GroundExchange
import ImpurityComplexity.RitzGround
import ImpurityComplexity.StaticMatrix
import ImpurityComplexity.SwapIn

/-!
# Theorem 2 for one discrete bath

`ground_error`: the ground-state correlator of a discrete bath is close to the auxiliary model built
from orbitals `U` and a static matrix `Tm`, once orthonormal orbitals `U₁` of the bath are close to `U`
and `Tm` is close to the static Hamiltonian of `U₁`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace ContinuousLinearMap Exchange DiscreteModel GappedHam ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

variable {m L M n₀ K : ℕ} {D : DiscreteModel m L} {Δ E Λ v : ℝ} {h : IOp m}

lemma keep_imp_add (X Y : IOp m) :
    keep K (imp (L := L) (X + Y)) = keep K (imp X) + keep K (imp Y) := by
  ext a b; simp [keep, imp, Matrix.add_kronecker]

lemma keptCorr_add_left (X Y B : IOp m) (t : ℝ) (R : Matrix (Kept m L K) (Kept m L K) ℂ) :
    keptCorr D K (X + Y) B t R = keptCorr D K X B t R + keptCorr D K Y B t R := by
  simp only [keptCorr, keep_imp_add, Matrix.add_mul, Matrix.trace_add]

lemma keptCorr_add_right (A X Y : IOp m) (t : ℝ) (R : Matrix (Kept m L K) (Kept m L K) ℂ) :
    keptCorr D K A (X + Y) t R = keptCorr D K A X t R + keptCorr D K A Y t R := by
  simp only [keptCorr, keep_imp_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]

lemma keptCorr_parts (A B : IOp m) (t : ℝ) (R : Matrix (Kept m L K) (Kept m L K) ℂ) :
    ∑ o, ∑ o', keptCorr D K (part A o) (part B o') t R = keptCorr D K A B t R := by
  conv_rhs => rw [← part_add A, ← part_add B]
  simp only [keptCorr_add_left, keptCorr_add_right, Fintype.sum_bool]
  ring

/-- **Theorem 2 for one discrete bath.** -/
theorem ground_error (hD : D.Bounds Δ E Λ v) (hDh : D.Himp = h) (hh : HasPar (parity (Fin m)) h false)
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
    (hτθ : Real.exp (-ℓ) + θ ≤ 1 / 2) (hsmall : 12 * ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ) ≤ g)
    {q : List (ℂ × ℂ)} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {η κ : ℝ} (hη : 0 ≤ η)
    (hc : Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T η)
    (hκ : ∀ o', ‖HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U hu hU (part B o') o' (part_par B o')) -
      HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U₁ hu hU₁ (part B o') o' (part_par B o'))‖ ≤ κ) :
    Ph.trace ≠ 0 ∧ ‖corr D.Ham (imp A) (imp B) P₀ t -
      auxGround Γ q E K U hu hU h hh (fill K (Ph.trace⁻¹ • Ph)) A B ht‖ ≤
      16 * ((1 + v * |t|) * Real.exp (-ℓ) + θ + ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ) / g) +
      4 * (Real.exp (η * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2) - 1 +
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
  obtain ⟨htr, hR⟩ := ritz_discrete hD hχ hχ0 hG hg h0 hA hB t hℓ hK (orbK_iso hΦ K) hθ' hT' hl hP hτθ hsmall
  obtain ⟨-, hσ, hσ1⟩ := spectral_state hP htr
  set σ := Ph.trace⁻¹ • Ph with hσdef
  set R := orbK K Φ * σ * (orbK K Φ)ᴴ with hRdef
  have hR' : ‖corr D.Ham (imp A) (imp B) P₀ t - keptCorr D K A B t R‖ ≤
      16 * ((1 + v * |t|) * Real.exp (-ℓ) + θ + ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ) / g) := by
    have eR : R = Ph.trace⁻¹ • (orbK K Φ * Ph * (orbK K Φ)ᴴ) := by
      rw [hRdef, hσdef, Matrix.mul_smul, Matrix.smul_mul]
    rw [keptCorr, eR]; exact hR
  obtain ⟨hs0, hs1⟩ := start_state (K := K) hσ hσ1
  set εm := Real.exp (η * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2) - 1 + 2 * (κ * (Real.pi / 2 * u))
  have hmodel : ∀ o o', ‖qsec (· = 0) (ruleG Γ q E n₀) (((phase m M)ᴴ * fill K σ * phase m M) ⊗ₖ zeroK K)
      (groundS U hu hU hh ht A B o o') - keptCorr D K (part A o) (part B o') t R‖ ≤ εm := by
    intro o o'
    have h1 := model_error (D := D) (E := E) hh1 hu hU hU₁ hh ht hA hB o o' hK0 hs0 hs1 htT hη hc (hκ o')
    have h2 := kstate_ground (K := K) hDh hh1 (HQ_herm hD) U₁ hu hU₁ hh ht A B o o'
      (swap_few (D := D) (E := E) (U := U₁) (hu := hu) (hU := hU₁) (B := part B o') (o := o')
        (hB := part_par B o') (w := fun p => |D.ε p|) hΦ σ)
    rwa [h2] at h1
  refine ⟨htr, ?_⟩
  have e : corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E K U hu hU h hh (fill K σ) A B ht =
      (corr D.Ham (imp A) (imp B) P₀ t - keptCorr D K A B t R) + ∑ o, ∑ o',
        (keptCorr D K (part A o) (part B o') t R - qsec (· = 0) (ruleG Γ q E n₀)
          (((phase m M)ᴴ * fill K σ * phase m M) ⊗ₖ zeroK K) (groundS U hu hU hh ht A B o o')) := by
    rw [← keptCorr_parts (D := D) A B t R]
    simp only [auxGround, groundS, Finset.sum_sub_distrib]
    ring
  calc _ = ‖(corr D.Ham (imp A) (imp B) P₀ t - keptCorr D K A B t R) + ∑ o, ∑ o',
        (keptCorr D K (part A o) (part B o') t R - qsec (· = 0) (ruleG Γ q E n₀)
          (((phase m M)ᴴ * fill K σ * phase m M) ⊗ₖ zeroK K) (groundS U hu hU hh ht A B o o'))‖ := by
        rw [← e]
    _ ≤ ‖corr D.Ham (imp A) (imp B) P₀ t - keptCorr D K A B t R‖ + ∑ o : Bool, ∑ o' : Bool, εm := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o' _ => ?_)
        rw [norm_sub_rev]; exact hmodel o o'
    _ ≤ _ := by
        simp only [Fintype.sum_bool]
        linarith [hR']

end ImpurityComplexity.Quench
