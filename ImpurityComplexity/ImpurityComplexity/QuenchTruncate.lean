import ImpurityComplexity.QuenchLink
import ImpurityComplexity.TruncationPerturbed
import ImpurityComplexity.Kets
import ImpurityComplexity.CutoffChoice

/-!
# Truncation error after a quench

`quench_truncated`: with fewer than `K` quanta the correlator `Tr[(σ ⊗ |Ω⟩⟨Ω|) e^{iHt} A
e^{-iH(t-t')} B e^{-iHt'}]` changes by at most `3τ + 2vtτ`, where `τ` bounds the weight above the
cutoff. `quench_cutoff`: a cutoff `K = O(ℓ / log ℓ)`, `ℓ = 4 + log ((1+vt)/δ)`, gives error `δ/4`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace ContinuousLinearMap Thermofield Exchange DiscreteModel GappedHam
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ} {D : DiscreteModel m L} {Δ W Λ v : ℝ}

/-- `χ ⊗ Ω`. -/
def withVac (L : ℕ) (χ : EuclideanSpace ℂ (Finset (Fin m))) : EuclideanSpace ℂ (Occ m L) :=
  WithLp.toLp 2 fun x => if x.2 = ∅ then χ x.1 else 0

lemma norm_withVac (χ : EuclideanSpace ℂ (Finset (Fin m))) : ‖withVac L χ‖ = ‖χ‖ := by
  have h1 : ‖withVac L χ‖ ^ 2 = ‖χ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_eq_single ∅]
    · simp [withVac]
    · intro T _ hT; simp [withVac, hT]
    · simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

lemma num_withVac (χ : EuclideanSpace ℂ (Finset (Fin m))) : op (num m L) (withVac L χ) = 0 := by
  ext ⟨S, T⟩
  rw [num_diag, ofLp_toEuclideanCLM, mulVec_diagonal]
  by_cases hT : T = ∅ <;> simp [withVac, hT]

lemma ket_withVac (χ : EuclideanSpace ℂ (Finset (Fin m))) : ket χ ⊗ₖ vacB L = ket (withVac L χ) := by
  ext ⟨S, T⟩ ⟨S', T'⟩
  by_cases hT : T = ∅ <;> by_cases hT' : T' = ∅ <;>
    simp [ket, withVac, vacB, vecMulVec_apply, hT, hT', eq_comm]

lemma few_ket (K : ℕ) (h : D.Bounds Δ W Λ v) (ψ : EuclideanSpace ℂ (Occ m L)) :
    few K (ket ψ) = ket (adjoint (trunc h K).J ψ) := by
  ext a b
  show ket ψ a.1 b.1 = _
  rw [ket, ket, vecMulVec_apply, vecMulVec_apply, Pi.star_apply, Pi.star_apply]
  show _ = adjoint (embed m L K) ψ a * star (adjoint (embed m L K) ψ b)
  rw [adjoint_embed_apply, adjoint_embed_apply]

section two
variable (hh : HasPar (parity (Fin m)) D.Himp false) {A B : IOp m} {o o' : Bool}
  (hA : HasPar (parity (Fin m)) A o) (hB : HasPar (parity (Fin m)) B o') {u t' : ℝ}
  (hu : 0 ≤ u) (ht : 0 ≤ t')

/-- The contour of `C(t'+u, t')`, latest first. -/
noncomputable def twoSteps : List (QStep (parity (Fin m)) (m + m)) :=
  [mstep D.Himp hh u hu A o hA, mstep D.Himp hh t' ht B o' hB]

/-- The Hamiltonian during the quench. -/
noncomputable def HQ (D : DiscreteModel m L) : Matrix (Occ m L) (Occ m L) ℂ :=
  D.Ham - (D.eb : ℂ) • 1

lemma HS_eq (s : QStep (parity (Fin m)) (m + m)) (h1 : s.h = D.Himp) (h2 : s.O = chO m)
    (h3 : s.on = true) : HS (fun p => |D.ε p|) (amp1 D) s = HQ D :=
  eq_sub_of_add_eq (HS_model D s h1 h2 h3)

lemma op_HQ (h : D.Bounds Δ W Λ v) : op (HQ D) = (gapped h).H := by
  rw [HQ, op, map_sub, map_smul, map_one]
  exact sub_eq_of_eq_add (gapped_H h)

lemma op_few_HQ (h : D.Bounds Δ W Λ v) (K : ℕ) : op (few K (HQ D)) = (trunc h K).HK := by
  rw [GappedHam.Truncation.HK, ← op_HQ h]; exact (cut_eq h K _).symm

lemma HQ_herm (h : D.Bounds Δ W Λ v) : (HQ D).IsHermitian := by
  have h1 : op (HQ D)ᴴ = op (HQ D) := by rw [← op_star, op_HQ h, (gapped h).H_sa]
  exact (toEuclideanCLM (𝕜 := ℂ) (n := Occ m L)).injective h1

lemma qcorr_two (σ : IOp m) : qcorr (fun p => |D.ε p|) (amp1 D) σ (twoSteps hh hA hB hu ht) =
    (imp A * (exp ((-(Complex.I * u)) • HQ D) * (imp B * (exp ((-(Complex.I * t')) • HQ D) *
      (σ ⊗ₖ vacB L) * exp ((Complex.I * t') • HQ D))) * exp ((Complex.I * u) • HQ D))).trace := by
  have e1 := HS_eq (D := D) (mstep D.Himp hh u hu A o hA) rfl rfl rfl
  have e2 := HS_eq (D := D) (mstep D.Himp hh t' ht B o' hB) rfl rfl rfl
  rw [← e1]; nth_rewrite 2 3 [e1]; rw [← e2]; rfl

end two

end ImpurityComplexity.Quench
