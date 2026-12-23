import ImpurityComplexity.OpenQuestionBosonicBath
import ImpurityComplexity.BosonQuenchTheorem
import ImpurityComplexity.BosonCorrelatedTheorem
import ImpurityComplexity.BitCost
import ImpurityComplexity.BitEvolution
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Theorem 9: Gapped $T = 0$ Bosonic Polynomial-Time Bound and Bit Complexity

This module formalizes two remaining pieces of **Theorem 9 (`thm:bosonic`)**:

1. **Gapped $T = 0$ bosonic bath polynomial-time theorem:**
   For a bounded impurity (`‖S‖ ≤ 1`, `0 ⪯ H_imp ⪯ Λ_imp`) linearly coupled to a gapped bosonic
   bath with `Δ ≤ ω_k ≤ E` and total coupling `∑_k g_k² ≤ v²`:
   - `boson_gapped_similarity_eq` & `boson_gapped_similarity_lower_bound`: exact algebraic
     conjugation `e^{s N} H_M e^{-s N}` and completing-the-square lower bounds
     `Re ⟪ψ, e^{s N} H_M e^{-s N} ψ⟫ ≥ -(v² / Δ) cosh²(s) ‖ψ‖²` and
     `Re ⟪ψ, e^{s N} H_M e^{-s N} ψ⟫ ≥ (Δ / 2) Re ⟪ψ, N ψ⟫ - 2 (v² / Δ) cosh²(s) ‖ψ‖²`.
   - `boson_gapped_weighted_propagator_bound` & `boson_gapped_exp_moment_bound`: differential
     norm growth bound `‖e^{(λ/2) N} e^{-(λ/Δ) H_M}‖² ≤ exp(4 (v/Δ)² (e^λ - 1))`, yielding the
     energy-conservation exponential moment bound
     `‖e^{(λ/2) N} ψ‖² ≤ exp(4 (v/Δ)² e^λ + 2 λ Λ_imp / Δ) ‖ψ‖²`.
   - `boson_gapped_superexp_tail`: Markov + optimized-`λ` superexponential total-boson tail
     `p_K ≤ C₂ (e C₁ / K)^K ≤ C₂ exp(-(1/2) K log K)`.
   - `boson_gapped_cutoff_le`: for `δ ∈ (0, 1/2)` and `ℓ = log ((2 + E t + E / Δ₀) / δ)`,
     `K = O(ℓ / log (2 + ℓ))` total bosons suffice for tail `≤ X^{-c}`.
   - `choose_add_le_e_div_pow` & `boson_gapped_dim_poly`: combining `K = O(ℓ / log(2 + ℓ))` with
     `M = O(ℓ²)` sectorial pseudomodes yields truncated Fock dimension
     `Nat.choose (K + M) K ≤ (e (M + K) / K)^K = poly((2 + E t + E / Δ₀) / δ)`.
   - `theorem_nine_boson_gapped_poly`: end-to-end error `≤ δ` and polynomial dimension/runtime
     `poly((2 + E t + E / Δ₀) / δ)`.

2. **Bit complexity (`Arith.BitComputes` & `Arith.Computes`) for all parts of Theorem 9:**
   Reusing `BitCost.lean` (`BComputes`, `BitComputes`, `BComputes.bitComputes`, `BComputes.computes`)
   and `BitEvolution.lean` (`bevolution_cost`, `evoBound`), plus general `BComputes` helpers
   `bcost_evo_div` (ratio of two stage evolutions with explicit divisor lower bound `μ_Z > 0`) and
   `bcost_evo_lincomb` (multi-index linear combination of stage evolutions):
   - `theorem_nine_boson_quench_bits` (Theorem 9(a) quench),
   - `theorem_nine_boson_static_bits` (Theorem 9(b) statics),
   - `theorem_nine_boson_correlated_bits` (Theorem 9(c) correlated Ohmic/super-Ohmic dynamics),
   - `theorem_nine_boson_gapped_bits` (gapped $T = 0$ bosonic polynomial bit complexity),
   - `boson_gapped_and_bits_witness` (concrete non-vacuous witness instantiating all main results).
-/

namespace ImpurityComplexity.BosonGappedAndBits

open Real Complex MeasureTheory Set Matrix NormedSpace Arith
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ## Part 1: Gapped $T = 0$ Bosonic Bath Polynomial-Time Bound -/

section GappedOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Total boson number operator `N = ∑ m, a_m† a_m` for a `DiscreteBosonModel`. -/
noncomputable def gappedTotalNum (B : DiscreteBosonModel E) : E →L[ℂ] E :=
  ∑ m : Fin B.M, B.modeNum m

lemma gappedTotalNum_sa (B : DiscreteBosonModel E) :
    star (gappedTotalNum B) = gappedTotalNum B := by
  unfold gappedTotalNum
  rw [star_sum]
  refine Finset.sum_congr rfl fun m _ => B.modeNum_sa m

lemma re_inner_gappedTotalNum (B : DiscreteBosonModel E) (ψ : E) :
    (⟪ψ, gappedTotalNum B ψ⟫_ℂ).re = ∑ m : Fin B.M, ‖B.a m ψ‖ ^ 2 := by
  unfold gappedTotalNum
  have hsum_apply :
      (∑ m : Fin B.M, B.modeNum m) ψ = ∑ m : Fin B.M, B.modeNum m ψ :=
    map_sum (ContinuousLinearMap.apply ℂ E ψ) _ _
  rw [hsum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => B.re_inner_modeNum m ψ

/-- Similarity-transformed bosonic Hamiltonian `H_s = exp(s • N) * H_M * exp((-s) • N)`. -/
noncomputable def gappedSimHam (B : DiscreteBosonModel E) (s : ℝ) : E →L[ℂ] E :=
  exp (s • gappedTotalNum B) * B.H_M * exp ((-s) • gappedTotalNum B)

/-- Explicit shifted-coupling interaction under `exp(s • N) (·) exp((-s) • N)`. -/
noncomputable def gappedSimInt (B : DiscreteBosonModel E) (s : ℝ) : E →L[ℂ] E :=
  ∑ m : Fin B.M,
    (B.g m : ℂ) •
      (Real.exp (-s) • (B.S * B.a m) + Real.exp s • (star (B.a m) * B.S))

/-- Exact algebraic conjugation identity for the total-boson similarity transformation:
`exp(s • N) * H_M = (H_imp + H_bath + gappedSimInt B s) * exp(s • N)`, and therefore
`gappedSimHam B s = H_imp + H_bath + gappedSimInt B s`. -/
theorem boson_gapped_similarity_eq (B : DiscreteBosonModel E) (s : ℝ)
    (hlower : ∀ m : Fin B.M, (gappedTotalNum B + 1) * B.a m = B.a m * gappedTotalNum B)
    (hcomm_imp : Commute (gappedTotalNum B) B.H_imp)
    (hcomm_S : Commute (gappedTotalNum B) B.S)
    (hcomm_bath : Commute (gappedTotalNum B) B.H_bath) :
    exp (s • gappedTotalNum B) * B.H_M =
        (B.H_imp + B.H_bath + gappedSimInt B s) * exp (s • gappedTotalNum B) ∧
      gappedSimHam B s = B.H_imp + B.H_bath + gappedSimInt B s := by
  let N := gappedTotalNum B
  have h1 : exp (s • N) * B.H_imp = B.H_imp * exp (s • N) :=
    ((hcomm_imp.symm.smul_right s).exp_right).eq.symm
  have h2 : exp (s • N) * B.H_bath = B.H_bath * exp (s • N) :=
    ((hcomm_bath.symm.smul_right s).exp_right).eq.symm
  have hS : exp (s • N) * B.S = B.S * exp (s • N) :=
    ((hcomm_S.symm.smul_right s).exp_right).eq.symm
  have h3 : exp (s • N) * B.H_int = gappedSimInt B s * exp (s • N) := by
    unfold DiscreteBosonModel.H_int gappedSimInt
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    congr 1
    have ha := DiscreteBosonModel.bosonCorr_exp_semiconj_lower (hlower m) s
    have had := DiscreteBosonModel.bosonCorr_exp_semiconj_raise (gappedTotalNum_sa B) (hlower m) s
    congr 1
    · calc exp (s • N) * (B.S * B.a m)
          = (exp (s • N) * B.S) * B.a m := by rw [mul_assoc]
        _ = B.S * (exp (s • N) * B.a m) := by rw [hS, mul_assoc]
        _ = B.S * (Real.exp (-s) • (B.a m * exp (s • N))) := by rw [ha]
        _ = Real.exp (-s) • (B.S * B.a m) * exp (s • N) := by simp [mul_assoc]
    · calc exp (s • N) * (star (B.a m) * B.S)
          = (exp (s • N) * star (B.a m)) * B.S := by rw [mul_assoc]
        _ = Real.exp s • (star (B.a m) * (exp (s • N) * B.S)) := by
              rw [had]; simp [mul_assoc]; rfl
        _ = Real.exp s • (star (B.a m) * B.S) * exp (s • N) := by
              rw [hS]; simp [mul_assoc]
  have hsemi :
      exp (s • N) * B.H_M = (B.H_imp + B.H_bath + gappedSimInt B s) * exp (s • N) := by
    unfold DiscreteBosonModel.H_M
    rw [mul_add, mul_add, add_mul, add_mul, h1, h2, h3]
  refine ⟨hsemi, ?_⟩
  unfold gappedSimHam
  change exp (s • N) * B.H_M * exp ((-s) • N) = _
  rw [hsemi, mul_assoc]
  let := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  have hinv : exp (s • N) * exp ((-s) • N) = 1 := by
    have hc : Commute (s • N) ((-s) • N) := ((Commute.refl N).smul_left s).smul_right (-s)
    rw [← exp_add_of_commute hc]
    simp
  rw [hinv, mul_one]

lemma re_inner_gappedSimInt (B : DiscreteBosonModel E) (s : ℝ) (ψ : E) :
    (⟪ψ, gappedSimInt B s ψ⟫_ℂ).re =
      ∑ m : Fin B.M, 2 * (B.g m * Real.cosh s) * (⟪B.S ψ, B.a m ψ⟫_ℂ).re := by
  unfold gappedSimInt
  have hsum_apply :
      (∑ m : Fin B.M,
        (B.g m : ℂ) • (Real.exp (-s) • (B.S * B.a m) + Real.exp s • (star (B.a m) * B.S))) ψ =
      ∑ m : Fin B.M,
        ((B.g m : ℂ) • (Real.exp (-s) • (B.S * B.a m) + Real.exp s • (star (B.a m) * B.S))) ψ :=
    map_sum (ContinuousLinearMap.apply ℂ E ψ) _ _
  rw [hsum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (⟪ψ, (B.g m : ℂ) •
      ((Real.exp (-s) : ℂ) • B.S (B.a m ψ) +
        (Real.exp s : ℂ) • (star (B.a m)) (B.S ψ))⟫_ℂ).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul, inner_add_right, Complex.add_re,
    inner_smul_right, inner_smul_right, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h1 : (⟪ψ, B.S (B.a m ψ)⟫_ℂ).re = (⟪B.S ψ, B.a m ψ⟫_ℂ).re := by
    have hSa : ContinuousLinearMap.adjoint B.S = B.S := by
      rw [← ContinuousLinearMap.star_eq_adjoint, B.S_sa]
    rw [← ContinuousLinearMap.adjoint_inner_left, hSa]
  have h2 : (⟪ψ, (star (B.a m)) (B.S ψ)⟫_ℂ).re = (⟪B.S ψ, B.a m ψ⟫_ℂ).re := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, Complex.conj_re]
  rw [h1, h2, Real.cosh_eq]
  ring

/-- **Similarity-transformed Hamiltonian lower bounds for a gapped bosonic bath:**
for `Δ > 0`, `Δ ≤ ω_m` for all `m`, `∑_m g_m² ≤ v²`, and `0 ⪯ H_imp`:
1. `-(v² / Δ) * cosh²(s) * ‖ψ‖² ≤ Re ⟪ψ, H_s ψ⟫`, and
2. `(Δ / 2) * Re ⟪ψ, N ψ⟫ - 2 * (v² / Δ) * cosh²(s) * ‖ψ‖² ≤ Re ⟪ψ, H_s ψ⟫`.
Setting `s = λ * Δ / 2` specializes immediately to `H_λ = e^{λ (Δ/2) N} H e^{-λ (Δ/2) N}`. -/
theorem boson_gapped_similarity_lower_bound (B : DiscreteBosonModel E)
    (Δ v s : ℝ) (hΔ : 0 < Δ)
    (hgap : ∀ m : Fin B.M, Δ ≤ B.ω m)
    (hv : ∑ m : Fin B.M, (B.g m) ^ 2 ≤ v ^ 2)
    (hH_imp_nonneg : ∀ ψ : E, 0 ≤ (⟪ψ, B.H_imp ψ⟫_ℂ).re)
    (hlower : ∀ m : Fin B.M, (gappedTotalNum B + 1) * B.a m = B.a m * gappedTotalNum B)
    (hcomm_imp : Commute (gappedTotalNum B) B.H_imp)
    (hcomm_S : Commute (gappedTotalNum B) B.S)
    (hcomm_bath : Commute (gappedTotalNum B) B.H_bath)
    (ψ : E) :
    -((v ^ 2 / Δ) * (Real.cosh s) ^ 2) * ‖ψ‖ ^ 2 ≤ (⟪ψ, gappedSimHam B s ψ⟫_ℂ).re ∧
      (Δ / 2) * (⟪ψ, gappedTotalNum B ψ⟫_ℂ).re -
        2 * (v ^ 2 / Δ) * (Real.cosh s) ^ 2 * ‖ψ‖ ^ 2 ≤ (⟪ψ, gappedSimHam B s ψ⟫_ℂ).re := by
  have hsim := (boson_gapped_similarity_eq B s hlower hcomm_imp hcomm_S hcomm_bath).2
  have hdecomp :
      (⟪ψ, gappedSimHam B s ψ⟫_ℂ).re =
        (⟪ψ, B.H_imp ψ⟫_ℂ).re + (⟪ψ, B.H_bath ψ⟫_ℂ).re + (⟪ψ, gappedSimInt B s ψ⟫_ℂ).re := by
    rw [hsim]
    change (⟪ψ, B.H_imp ψ + B.H_bath ψ + gappedSimInt B s ψ⟫_ℂ).re = _
    simp [inner_add_right]
  have hreorg_le : B.reorgEnergy ≤ v ^ 2 / Δ := by
    unfold DiscreteBosonModel.reorgEnergy
    calc ∑ m : Fin B.M, (B.g m) ^ 2 / B.ω m
        ≤ ∑ m : Fin B.M, (B.g m) ^ 2 / Δ :=
          Finset.sum_le_sum fun m _ =>
            div_le_div_of_nonneg_left (sq_nonneg _) hΔ (hgap m)
      _ = (∑ m : Fin B.M, (B.g m) ^ 2) / Δ := (Finset.sum_div _ _ _).symm
      _ ≤ v ^ 2 / Δ := div_le_div_of_nonneg_right hv (le_of_lt hΔ)
  refine ⟨?_, ?_⟩
  · rw [hdecomp, B.re_inner_H_bath, re_inner_gappedSimInt]
    have hsum :
        ∑ m : Fin B.M, (-((B.g m * Real.cosh s) ^ 2 / B.ω m) * ‖ψ‖ ^ 2) ≤
          ∑ m : Fin B.M,
            (B.ω m * ‖B.a m ψ‖ ^ 2 +
              2 * (B.g m * Real.cosh s) * (⟪B.S ψ, B.a m ψ⟫_ℂ).re) :=
      Finset.sum_le_sum fun m _ =>
        B.mode_complete_square_op m (B.ω m) (B.g m * Real.cosh s) (B.hω m) ψ
    rw [Finset.sum_add_distrib] at hsum
    have hlhs_eq :
        ∑ m : Fin B.M, (-((B.g m * Real.cosh s) ^ 2 / B.ω m) * ‖ψ‖ ^ 2) =
          -(B.reorgEnergy * (Real.cosh s) ^ 2 * ‖ψ‖ ^ 2) := by
      unfold DiscreteBosonModel.reorgEnergy
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hlhs_eq] at hsum
    have hbound : B.reorgEnergy * (Real.cosh s) ^ 2 * ‖ψ‖ ^ 2 ≤
        (v ^ 2 / Δ) * (Real.cosh s) ^ 2 * ‖ψ‖ ^ 2 := by
      gcongr
    linarith [hH_imp_nonneg ψ]
  · rw [hdecomp, B.re_inner_H_bath, re_inner_gappedSimInt, re_inner_gappedTotalNum]
    have hsum :
        ∑ m : Fin B.M, (-((B.g m * Real.cosh s) ^ 2 / (B.ω m - Δ / 2)) * ‖ψ‖ ^ 2) ≤
          ∑ m : Fin B.M,
            ((B.ω m - Δ / 2) * ‖B.a m ψ‖ ^ 2 +
              2 * (B.g m * Real.cosh s) * (⟪B.S ψ, B.a m ψ⟫_ℂ).re) :=
      Finset.sum_le_sum fun m _ =>
        B.mode_complete_square_op m (B.ω m - Δ / 2) (B.g m * Real.cosh s)
          (by linarith [hgap m]) ψ
    have hsplit :
        (∑ m : Fin B.M, B.ω m * ‖B.a m ψ‖ ^ 2) - (Δ / 2) * (∑ m : Fin B.M, ‖B.a m ψ‖ ^ 2) =
          ∑ m : Fin B.M, (B.ω m - Δ / 2) * ‖B.a m ψ‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hterm_bound :
        ∑ m : Fin B.M, ((B.g m * Real.cosh s) ^ 2 / (B.ω m - Δ / 2) * ‖ψ‖ ^ 2) ≤
          2 * (v ^ 2 / Δ) * (Real.cosh s) ^ 2 * ‖ψ‖ ^ 2 := by
      have h1 :
          ∑ m : Fin B.M, ((B.g m * Real.cosh s) ^ 2 / (B.ω m - Δ / 2) * ‖ψ‖ ^ 2) ≤
            ∑ m : Fin B.M, ((B.g m * Real.cosh s) ^ 2 / (Δ / 2) * ‖ψ‖ ^ 2) := by
        refine Finset.sum_le_sum fun m _ => ?_
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [hgap m])
      refine h1.trans ?_
      have h2 :
          ∑ m : Fin B.M, ((B.g m * Real.cosh s) ^ 2 / (Δ / 2) * ‖ψ‖ ^ 2) =
            (∑ m : Fin B.M, (B.g m) ^ 2) * (2 / Δ * (Real.cosh s) ^ 2 * ‖ψ‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        field_simp [ne_of_gt hΔ]
      rw [h2]
      have hfac_nn : 0 ≤ 2 / Δ * (Real.cosh s) ^ 2 * ‖ψ‖ ^ 2 := by positivity
      calc (∑ m : Fin B.M, (B.g m) ^ 2) * (2 / Δ * (Real.cosh s) ^ 2 * ‖ψ‖ ^ 2)
          ≤ v ^ 2 * (2 / Δ * (Real.cosh s) ^ 2 * ‖ψ‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hv hfac_nn
        _ = 2 * (v ^ 2 / Δ) * (Real.cosh s) ^ 2 * ‖ψ‖ ^ 2 := by ring
    simp_rw [neg_mul] at hsum
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
    linarith [hH_imp_nonneg ψ, hsplit]

/-- **Gapped bosonic weighted-propagator operator-norm bound:**
for any `λ ≥ 0`, gapped bath (`Δ ≤ ω_m`, `∑ g_m² ≤ v²`), and `H_imp ⪰ 0`,
`‖exp((λ/2) • N) * exp(-(λ/Δ) • H_M)‖² ≤ exp(4 * (v / Δ)² * (exp λ - 1))`. -/
theorem boson_gapped_weighted_propagator_bound (B : DiscreteBosonModel E)
    (Δ v lam : ℝ) (hΔ : 0 < Δ) (hlam : 0 ≤ lam)
    (hgap : ∀ m : Fin B.M, Δ ≤ B.ω m)
    (hv : ∑ m : Fin B.M, (B.g m) ^ 2 ≤ v ^ 2)
    (hH_imp_nonneg : ∀ ψ : E, 0 ≤ (⟪ψ, B.H_imp ψ⟫_ℂ).re)
    (hlower : ∀ m : Fin B.M, (gappedTotalNum B + 1) * B.a m = B.a m * gappedTotalNum B)
    (hcomm_imp : Commute (gappedTotalNum B) B.H_imp)
    (hcomm_S : Commute (gappedTotalNum B) B.S)
    (hcomm_bath : Commute (gappedTotalNum B) B.H_bath) :
    ‖exp ((lam / 2) • gappedTotalNum B) * exp (-(lam / Δ) • B.H_M)‖ ^ 2 ≤
      Real.exp (4 * (v / Δ) ^ 2 * (Real.exp lam - 1)) := by
  let N := gappedTotalNum B
  set κ : ℝ := Δ / 2
  set l : ℝ := lam / Δ
  have hl : 0 ≤ l := div_nonneg hlam (le_of_lt hΔ)
  have hκl : l * κ = lam / 2 := by
    dsimp only [l, κ]; field_simp [ne_of_gt hΔ]
  let Y : ℝ → E →L[ℂ] E := fun u => exp (u • (κ • N)) * exp (u • (-B.H_M))
  let G : ℝ → E →L[ℂ] E := fun u => κ • N - B.H_imp - B.H_bath - gappedSimInt B (u * κ)
  have hY_deriv : ∀ u : ℝ, HasDerivAt Y (G u * Y u) u := by
    intro u
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (κ • N) u).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-B.H_M) u)
    convert h using 1
    have hwt : exp (u • (κ • N)) = exp ((u * κ) • N) := by rw [smul_smul]
    have hconj := (boson_gapped_similarity_eq B (u * κ) hlower hcomm_imp hcomm_S hcomm_bath).1
    simp only [Y, G]
    rw [hwt]
    calc (κ • N - B.H_imp - B.H_bath - gappedSimInt B (u * κ)) *
            (exp ((u * κ) • N) * exp (u • (-B.H_M)))
        = (κ • N) * (exp ((u * κ) • N) * exp (u • (-B.H_M))) -
            (B.H_imp + B.H_bath + gappedSimInt B (u * κ)) *
              exp ((u * κ) • N) * exp (u • (-B.H_M)) := by
            simp only [sub_mul, add_mul, mul_assoc]; abel
      _ = (κ • N) * exp ((u * κ) • N) * exp (u • (-B.H_M)) +
            exp ((u * κ) • N) * (-B.H_M * exp (u • (-B.H_M))) := by
            rw [← hconj]
            simp only [mul_neg, neg_mul, mul_assoc]
            abel
  have hG_bound : ∀ u ∈ Set.Icc (0 : ℝ) l, ∀ ψ : E,
      (⟪ψ, G u ψ⟫_ℂ).re ≤ (2 * (v ^ 2 / Δ) * Real.exp (u * Δ)) * ‖ψ‖ ^ 2 := by
    intro u hu ψ
    have hsim_low := (boson_gapped_similarity_lower_bound B Δ v (u * κ) hΔ hgap hv
      hH_imp_nonneg hlower hcomm_imp hcomm_S hcomm_bath ψ).2
    have hsim_eq := (boson_gapped_similarity_eq B (u * κ) hlower hcomm_imp hcomm_S hcomm_bath).2
    have hreG : (⟪ψ, G u ψ⟫_ℂ).re =
        κ * (⟪ψ, N ψ⟫_ℂ).re - (⟪ψ, gappedSimHam B (u * κ) ψ⟫_ℂ).re := by
      rw [hsim_eq]
      change (⟪ψ, κ • N ψ - B.H_imp ψ - B.H_bath ψ - gappedSimInt B (u * κ) ψ⟫_ℂ).re =
        κ * (⟪ψ, N ψ⟫_ℂ).re - (⟪ψ, B.H_imp ψ + B.H_bath ψ + gappedSimInt B (u * κ) ψ⟫_ℂ).re
      simp only [inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re]
      have hκN : (⟪ψ, κ • N ψ⟫_ℂ).re = κ * (⟪ψ, N ψ⟫_ℂ).re := by
        change (⟪ψ, (κ : ℂ) • N ψ⟫_ℂ).re = _
        rw [inner_smul_right, Complex.re_ofReal_mul]
      rw [hκN]
      ring
    have hcosh_le : (Real.cosh (u * κ)) ^ 2 ≤ Real.exp (u * Δ) := by
      have huκ_nn : 0 ≤ u * κ := mul_nonneg hu.1 (by positivity)
      have hcosh1 : Real.cosh (u * κ) ≤ Real.exp (u * κ) := by
        rw [Real.cosh_eq]
        have hneg : Real.exp (-(u * κ)) ≤ Real.exp (u * κ) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hsq : (Real.cosh (u * κ)) ^ 2 ≤ (Real.exp (u * κ)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (Real.cosh_pos _)) hcosh1 2
      refine hsq.trans (le_of_eq ?_)
      rw [sq, ← Real.exp_add]
      congr 1; dsimp only [κ]; ring
    have hbound1 : (⟪ψ, G u ψ⟫_ℂ).re ≤ 2 * (v ^ 2 / Δ) * (Real.cosh (u * κ)) ^ 2 * ‖ψ‖ ^ 2 := by
      rw [hreG]; dsimp only [κ, N] at hsim_low ⊢; linarith
    have hbound2 : 2 * (v ^ 2 / Δ) * (Real.cosh (u * κ)) ^ 2 * ‖ψ‖ ^ 2 ≤
        2 * (v ^ 2 / Δ) * Real.exp (u * Δ) * ‖ψ‖ ^ 2 := by
      gcongr
    exact hbound1.trans hbound2
  let Cfn : ℝ → ℝ := fun u => 2 * (v / Δ) ^ 2 * Real.exp (u * Δ)
  have hC_deriv : ∀ u : ℝ, HasDerivAt Cfn (2 * (v ^ 2 / Δ) * Real.exp (u * Δ)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => x * Δ) Δ u := by
      simpa using (hasDerivAt_id u).mul_const Δ
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (x * Δ)) (Real.exp (u * Δ) * Δ) u := h1.exp
    convert h2.const_mul (2 * (v / Δ) ^ 2) using 1
    field_simp [ne_of_gt hΔ]
  have hgrow := DiscreteBosonModel.bosonCorr_norm_le_of_growth hl hY_deriv hC_deriv hG_bound
  have hY0 : ‖Y 0‖ ≤ 1 := by
    simp only [Y, zero_smul, NormedSpace.exp_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le
  have hYl : Y l = exp ((lam / 2) • N) * exp (-(lam / Δ) • B.H_M) := by
    simp only [Y, smul_smul, hκl, neg_smul, smul_neg]
    rfl
  rw [hYl] at hgrow
  have hCdiff : Cfn l - Cfn 0 = 2 * (v / Δ) ^ 2 * (Real.exp lam - 1) := by
    simp only [Cfn, zero_mul, Real.exp_zero, mul_one]
    have hlΔ : l * Δ = lam := by dsimp only [l]; field_simp [ne_of_gt hΔ]
    rw [hlΔ]
    ring
  rw [hCdiff] at hgrow
  have hnorm_le :
      ‖exp ((lam / 2) • N) * exp (-(lam / Δ) • B.H_M)‖ ≤
        Real.exp (2 * (v / Δ) ^ 2 * (Real.exp lam - 1)) :=
    hgrow.trans (mul_le_of_le_one_right (Real.exp_pos _).le hY0)
  have hsq :
      ‖exp ((lam / 2) • N) * exp (-(lam / Δ) • B.H_M)‖ ^ 2 ≤
        (Real.exp (2 * (v / Δ) ^ 2 * (Real.exp lam - 1))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  refine hsq.trans (le_of_eq ?_)
  rw [sq, ← Real.exp_add]
  congr 1; ring

/-- **Bosonic energy-conservation exponential moment bound for gapped $T = 0$ baths:**
for any state `ψ` with spectral energy `≤ Λ_imp` (i.e. `‖exp((λ/Δ) • H_M) ψ‖ ≤ exp(λ Λ_imp / Δ) ‖ψ‖`),
`‖exp((λ/2) • N) ψ‖² ≤ exp(4 (v / Δ)² e^λ + 2 λ Λ_imp / Δ) ‖ψ‖²`. -/
theorem boson_gapped_exp_moment_bound (B : DiscreteBosonModel E)
    (Δ v lam : ℝ) (hΔ : 0 < Δ) (hlam : 0 ≤ lam)
    (hgap : ∀ m : Fin B.M, Δ ≤ B.ω m)
    (hv : ∑ m : Fin B.M, (B.g m) ^ 2 ≤ v ^ 2)
    (hH_imp_nonneg : ∀ ψ : E, 0 ≤ (⟪ψ, B.H_imp ψ⟫_ℂ).re)
    (hlower : ∀ m : Fin B.M, (gappedTotalNum B + 1) * B.a m = B.a m * gappedTotalNum B)
    (hcomm_imp : Commute (gappedTotalNum B) B.H_imp)
    (hcomm_S : Commute (gappedTotalNum B) B.S)
    (hcomm_bath : Commute (gappedTotalNum B) B.H_bath)
    (ψ : E)
    (henergy : ‖exp ((lam / Δ) • B.H_M) ψ‖ ≤ Real.exp (lam * B.Λ_imp / Δ) * ‖ψ‖) :
    ‖exp ((lam / 2) • gappedTotalNum B) ψ‖ ^ 2 ≤
      Real.exp (4 * (v / Δ) ^ 2 * Real.exp lam + 2 * lam * (B.Λ_imp / Δ)) * ‖ψ‖ ^ 2 := by
  let N := gappedTotalNum B
  let := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  have hinv : exp (-(lam / Δ) • B.H_M) * exp ((lam / Δ) • B.H_M) = 1 := by
    have hc : Commute (-(lam / Δ) • B.H_M) ((lam / Δ) • B.H_M) :=
      ((Commute.refl B.H_M).smul_left (-(lam / Δ))).smul_right (lam / Δ)
    rw [← exp_add_of_commute hc]
    simp
  have hfac :
      exp ((lam / 2) • N) ψ =
        (exp ((lam / 2) • N) * exp (-(lam / Δ) • B.H_M)) (exp ((lam / Δ) • B.H_M) ψ) := by
    change exp ((lam / 2) • N) ψ =
      (exp ((lam / 2) • N) * exp (-(lam / Δ) • B.H_M) * exp ((lam / Δ) • B.H_M)) ψ
    rw [mul_assoc, hinv, mul_one]
  have hnorm_apply :
      ‖exp ((lam / 2) • N) ψ‖ ≤
        ‖exp ((lam / 2) • N) * exp (-(lam / Δ) • B.H_M)‖ *
          (Real.exp (lam * B.Λ_imp / Δ) * ‖ψ‖) := by
    rw [hfac]
    exact ((exp ((lam / 2) • N) * exp (-(lam / Δ) • B.H_M)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left henergy (norm_nonneg _))
  have hsq :
      ‖exp ((lam / 2) • N) ψ‖ ^ 2 ≤
        ‖exp ((lam / 2) • N) * exp (-(lam / Δ) • B.H_M)‖ ^ 2 *
          ((Real.exp (lam * B.Λ_imp / Δ)) ^ 2 * ‖ψ‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_apply 2
    rw [mul_pow, mul_pow] at h1
    exact h1
  have hprop := boson_gapped_weighted_propagator_bound B Δ v lam hΔ hlam hgap hv
    hH_imp_nonneg hlower hcomm_imp hcomm_S hcomm_bath
  have hprop' :
      ‖exp ((lam / 2) • N) * exp (-(lam / Δ) • B.H_M)‖ ^ 2 ≤
        Real.exp (4 * (v / Δ) ^ 2 * Real.exp lam) := by
    refine hprop.trans (Real.exp_le_exp.mpr ?_)
    have hnn : 0 ≤ 4 * (v / Δ) ^ 2 := by positivity
    nlinarith
  have hexp_sq :
      (Real.exp (lam * B.Λ_imp / Δ)) ^ 2 = Real.exp (2 * lam * (B.Λ_imp / Δ)) := by
    rw [sq, ← Real.exp_add]
    congr 1; ring
  rw [hexp_sq] at hsq
  calc ‖exp ((lam / 2) • N) ψ‖ ^ 2
      ≤ Real.exp (4 * (v / Δ) ^ 2 * Real.exp lam) *
          (Real.exp (2 * lam * (B.Λ_imp / Δ)) * ‖ψ‖ ^ 2) :=
        hsq.trans (mul_le_mul_of_nonneg_right hprop' (by positivity))
    _ = Real.exp (4 * (v / Δ) ^ 2 * Real.exp lam + 2 * lam * (B.Λ_imp / Δ)) * ‖ψ‖ ^ 2 := by
        rw [← mul_assoc, ← Real.exp_add]

end GappedOperator

/-! ### Superexponential Total-Boson Tail, $O(\ell / \log(2 + \ell))$ Cutoff, and Polynomial Dimension -/

/-- **Superexponential total-boson excitation tail bound:**
if a nonnegative distribution `p : ℕ → ℝ` satisfies the exponential moment bound
`∑' n, exp(λ n) p(n) ≤ C₂ exp(C₀ e^λ + B λ)` for all `λ ≥ 0` (`C₀ > 0`, `B ≥ 0`, `C₂ ≥ 0`),
then letting `C₁ = C₀ + B > 0`:
1. For every `K : ℕ` with `C₁ ≤ K` (optimizing `λ = log (K / C₁)`),
   `∑' n, (if K ≤ n then p n else 0) ≤ C₂ * (e * C₁ / K)^K`.
2. Whenever additionally `(e * C₁)^2 ≤ K` and `1 ≤ K`,
   `∑' n, (if K ≤ n then p n else 0) ≤ C₂ * exp(-(1 / 2) * K * log K)`. -/
theorem boson_gapped_superexp_tail
    (p : ℕ → ℝ) (C₀ B C₂ : ℝ) (K : ℕ)
    (hC₀ : 0 < C₀) (hB : 0 ≤ B) (hC₂ : 0 ≤ C₂)
    (hp : ∀ n : ℕ, 0 ≤ p n)
    (hsum : ∀ lam : ℝ, 0 ≤ lam → Summable (fun n : ℕ => Real.exp (lam * (n : ℝ)) * p n))
    (hmom : ∀ lam : ℝ, 0 ≤ lam →
      (∑' n : ℕ, Real.exp (lam * (n : ℝ)) * p n) ≤ C₂ * Real.exp (C₀ * Real.exp lam + B * lam))
    (hK : C₀ + B ≤ (K : ℝ)) :
    let C₁ : ℝ := C₀ + B
    (∑' n : ℕ, if K ≤ n then p n else 0) ≤ C₂ * (Real.exp 1 * C₁ / (K : ℝ)) ^ K ∧
      ((Real.exp 1 * C₁) ^ 2 ≤ (K : ℝ) → 1 ≤ K →
        (∑' n : ℕ, if K ≤ n then p n else 0) ≤
          C₂ * Real.exp (-(1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ))) := by
  intro C₁
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hC₁_pos hK
  set lam : ℝ := Real.log ((K : ℝ) / C₁)
  have hratio_ge1 : 1 ≤ (K : ℝ) / C₁ := by
    rw [one_le_div hC₁_pos]; exact hK
  have hlam_nn : 0 ≤ lam := Real.log_nonneg hratio_ge1
  have hexp_lam : Real.exp lam = (K : ℝ) / C₁ :=
    Real.exp_log (div_pos hK_pos hC₁_pos)
  have hterm : ∀ n : ℕ,
      (if K ≤ n then p n else 0) ≤
        Real.exp (-(lam * (K : ℝ))) * (Real.exp (lam * (n : ℝ)) * p n) := by
    intro n
    split_ifs with hKn
    · have hmono : Real.exp (lam * (K : ℝ)) ≤ Real.exp (lam * (n : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hKn) hlam_nn)
      have h1 : Real.exp (lam * (K : ℝ)) * p n ≤ Real.exp (lam * (n : ℝ)) * p n :=
        mul_le_mul_of_nonneg_right hmono (hp n)
      calc p n = Real.exp (-(lam * (K : ℝ))) * (Real.exp (lam * (K : ℝ)) * p n) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(lam * (K : ℝ))) * (Real.exp (lam * (n : ℝ)) * p n) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
    · exact mul_nonneg (le_of_lt (Real.exp_pos _))
        (mul_nonneg (le_of_lt (Real.exp_pos _)) (hp n))
  have hsum_rhs : Summable (fun n : ℕ =>
      Real.exp (-(lam * (K : ℝ))) * (Real.exp (lam * (n : ℝ)) * p n)) :=
    (hsum lam hlam_nn).mul_left _
  have hsum_lhs : Summable (fun n : ℕ => if K ≤ n then p n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs; exact hp n; exact le_rfl) hterm hsum_rhs
  have hmarkov :
      (∑' n : ℕ, if K ≤ n then p n else 0) ≤
        C₂ * Real.exp (C₀ * Real.exp lam + B * lam - lam * (K : ℝ)) := by
    have h1 := hsum_lhs.tsum_le_tsum hterm hsum_rhs
    rw [tsum_mul_left] at h1
    have h2 := mul_le_mul_of_nonneg_left (hmom lam hlam_nn) (le_of_lt (Real.exp_pos (-(lam * (K : ℝ)))))
    refine (h1.trans h2).trans (le_of_eq ?_)
    rw [← mul_assoc, mul_comm (Real.exp (-(lam * (K : ℝ)))) C₂, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hlam_le_exp : lam ≤ Real.exp lam := by linarith [Real.add_one_le_exp lam]
  have hC1_exp : C₀ * Real.exp lam + B * lam ≤ C₁ * Real.exp lam := by
    dsimp only [C₁]
    nlinarith
  have hmain : (∑' n : ℕ, if K ≤ n then p n else 0) ≤ C₂ * (Real.exp 1 * C₁ / (K : ℝ)) ^ K := by
    refine hmarkov.trans ?_
    have h1 : Real.exp (C₀ * Real.exp lam + B * lam - lam * (K : ℝ)) ≤
        Real.exp (C₁ * Real.exp lam - lam * (K : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    refine (mul_le_mul_of_nonneg_left h1 hC₂).trans (le_of_eq ?_)
    congr 1
    have hC1_eval : C₁ * Real.exp lam = (K : ℝ) := by
      rw [hexp_lam]; field_simp [ne_of_gt hC₁_pos]
    rw [hC1_eval, show (K : ℝ) - lam * (K : ℝ) = (K : ℝ) * (1 - lam) by ring,
      Real.exp_natCast_mul]
    congr 1
    rw [Real.exp_sub, hexp_lam]
    field_simp [ne_of_gt hC₁_pos, ne_of_gt hK_pos]
  refine ⟨hmain, fun hK_sq hK1 => hmain.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC₂
  have hbase_le : Real.exp 1 * C₁ / (K : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (K : ℝ)) := by
    have hsqrtK_ge : Real.exp 1 * C₁ ≤ Real.sqrt (K : ℝ) := by
      calc Real.exp 1 * C₁ = Real.sqrt ((Real.exp 1 * C₁) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hK_sq
    have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    have h1 : Real.exp 1 * C₁ / (K : ℝ) ≤ (Real.sqrt (K : ℝ))⁻¹ := by
      rw [div_le_iff₀ hK_pos]
      have hsqK : (Real.sqrt (K : ℝ))⁻¹ * (K : ℝ) = Real.sqrt (K : ℝ) := by
        field_simp [ne_of_gt hsqrtK_pos]
        exact (Real.sq_sqrt (le_of_lt hK_pos)).symm
      linarith
    refine h1.trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hK_pos, ← Real.exp_neg]
    congr 1; ring
  have hpow := pow_le_pow_left₀ (by positivity) hbase_le K
  refine hpow.trans (le_of_eq ?_)
  rw [← Real.exp_natCast_mul]
  congr 1; ring

/-- **Explicit $O(\ell / \log(2 + \ell))$ total-boson cutoff for gapped $T = 0$ baths:**
for `δ ∈ (0, 1/2)`, `E > 0`, `Δ₀ > 0`, `t ≥ 0`, `C₁ > 0`, `C₂ ≥ 1`, and exponent `c ≥ 1`,
setting `X = (2 + E t + E / Δ₀) / δ`, `ℓ = log X`, `L_req = c * ℓ + log C₂`, and
`K = ⌈max ((e * C₁)²) (4 * L_req / log (2 + L_req))⌉₊`:
1. `1 ≤ K` and `C₁ ≤ K`,
2. `C₂ * (e * C₁ / K)^K ≤ X ^ (-c) = exp(-c * ℓ)` (and in particular `≤ δ`),
3. `K ≤ C_K * (ℓ / log (2 + ℓ))` for an explicit constant `C_K` depending only on `C₁, C₂, c`. -/
theorem boson_gapped_cutoff_le
    (E Δ₀ t δ C₁ C₂ c : ℝ)
    (hE : 0 < E) (hΔ₀ : 0 < Δ₀) (ht : 0 ≤ t)
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hC₁ : 0 < C₁) (hC₂ : 1 ≤ C₂) (hc : 1 ≤ c) :
    let X : ℝ := (2 + E * t + E / Δ₀) / δ
    let ℓ : ℝ := Real.log X
    let L_req : ℝ := c * ℓ + Real.log C₂
    let K : ℕ := Nat.ceil (max ((Real.exp 1 * C₁) ^ 2) (4 * L_req / Real.log (2 + L_req)))
    let C_K : ℝ := 2 * (Real.exp 1 * C₁) ^ 2 + 4 * (c + Real.log C₂) + 2
    1 ≤ ℓ ∧
      1 ≤ K ∧
      C₁ ≤ (K : ℝ) ∧
      C₂ * (Real.exp 1 * C₁ / (K : ℝ)) ^ K ≤ Real.exp (-(c * ℓ)) ∧
      C₂ * (Real.exp 1 * C₁ / (K : ℝ)) ^ K ≤ δ ∧
      (K : ℝ) ≤ C_K * (ℓ / Real.log (2 + ℓ)) := by
  intro X ℓ L_req K C_K
  have hX_gt4 : 4 < X := by
    dsimp only [X]
    rw [lt_div_iff₀ hδ0]
    have h1 : 0 ≤ E * t := mul_nonneg (le_of_lt hE) ht
    have h2 : 0 < E / Δ₀ := div_pos hE hΔ₀
    linarith
  have hX_pos : 0 < X := by linarith
  have hX_ge_e : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
  have hℓ_ge1 : 1 ≤ ℓ := by
    have h := Real.log_le_log (Real.exp_pos 1) hX_ge_e
    rwa [Real.log_exp] at h
  have hℓ_pos : 0 < ℓ := by linarith
  have hlogC2_nn : 0 ≤ Real.log C₂ := Real.log_nonneg hC₂
  have hL_ge1 : 1 ≤ L_req := by
    dsimp only [L_req]
    nlinarith
  have hlog2L_pos : 0 < Real.log (2 + L_req) := Real.log_pos (by linarith)
  have hlog2ℓ_pos : 0 < Real.log (2 + ℓ) := Real.log_pos (by linarith)
  have hsqrt_le_quot : Real.sqrt (2 + L_req) ≤ 4 * L_req / Real.log (2 + L_req) := by
    set y : ℝ := Real.sqrt (2 + L_req)
    have hy_ge1 : 1 ≤ y := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 + L_req) := Real.sqrt_le_sqrt (by linarith)
    have hy_pos : 0 < y := by linarith
    have hy_sq : y ^ 2 = 2 + L_req := Real.sq_sqrt (by linarith)
    have hlog_eq : Real.log (2 + L_req) = 2 * Real.log y := by
      rw [← hy_sq, Real.log_pow]; ring
    have hlog_y : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    have hmul_le : y * Real.log (2 + L_req) ≤ 4 * L_req := by
      rw [hlog_eq]
      have h1 : y * (2 * Real.log y) ≤ y * (2 * (y - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hy_pos)
      have h2 : y * (2 * (y - 1)) = 2 * y ^ 2 - 2 * y := by ring
      rw [h2, hy_sq] at h1
      linarith
    rwa [le_div_iff₀ hlog2L_pos]
  have hK_ge_max : max ((Real.exp 1 * C₁) ^ 2) (4 * L_req / Real.log (2 + L_req)) ≤ (K : ℝ) :=
    Nat.le_ceil _
  have hK_ge_sq : (Real.exp 1 * C₁) ^ 2 ≤ (K : ℝ) := le_trans (le_max_left _ _) hK_ge_max
  have hK_ge_quot : 4 * L_req / Real.log (2 + L_req) ≤ (K : ℝ) := le_trans (le_max_right _ _) hK_ge_max
  have hK_ge_sqrt : Real.sqrt (2 + L_req) ≤ (K : ℝ) := le_trans hsqrt_le_quot hK_ge_quot
  have hK_ge1_real : (1 : ℝ) ≤ (K : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 + L_req) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 + L_req) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hK_ge1 : 1 ≤ K := by exact_mod_cast hK_ge1_real
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hC1_le_K : C₁ ≤ (K : ℝ) := by
    have hsqrtK_ge : Real.exp 1 * C₁ ≤ Real.sqrt (K : ℝ) := by
      calc Real.exp 1 * C₁ = Real.sqrt ((Real.exp 1 * C₁) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hK_ge_sq
    have hsqrtK_le_K : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
      calc Real.sqrt (K : ℝ) ≤ Real.sqrt ((K : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (K : ℝ) := Real.sqrt_sq (le_of_lt hK_pos)
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by rw [Real.one_le_exp_iff]; norm_num
    nlinarith
  have htail_exp : C₂ * (Real.exp 1 * C₁ / (K : ℝ)) ^ K ≤ Real.exp (-(c * ℓ)) := by
    have hlogK_ge : (1 / 2 : ℝ) * Real.log (2 + L_req) ≤ Real.log (K : ℝ) := by
      have h1 : Real.log (Real.sqrt (2 + L_req)) ≤ Real.log (K : ℝ) :=
        Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hK_ge_sqrt
      have h2 : Real.log (Real.sqrt (2 + L_req)) = (1 / 2 : ℝ) * Real.log (2 + L_req) := by
        rw [Real.log_sqrt (by linarith)]; ring
      linarith
    have hK_div_ge : Real.sqrt (K : ℝ) ≤ (K : ℝ) / (Real.exp 1 * C₁) := by
      rw [le_div_iff₀ (by positivity)]
      have hsqrtK_ge : Real.exp 1 * C₁ ≤ Real.sqrt (K : ℝ) := by
        calc Real.exp 1 * C₁ = Real.sqrt ((Real.exp 1 * C₁) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hK_ge_sq
      have hmul := mul_le_mul_of_nonneg_left hsqrtK_ge (Real.sqrt_nonneg (K : ℝ))
      rwa [Real.mul_self_sqrt (le_of_lt hK_pos)] at hmul
    have hlog_ratio_ge : (1 / 4 : ℝ) * Real.log (2 + L_req) ≤
        Real.log ((K : ℝ) / (Real.exp 1 * C₁)) := by
      have h1 : Real.log (Real.sqrt (K : ℝ)) ≤ Real.log ((K : ℝ) / (Real.exp 1 * C₁)) :=
        Real.log_le_log (Real.sqrt_pos.mpr hK_pos) hK_div_ge
      rw [Real.log_sqrt (le_of_lt hK_pos)] at h1
      linarith
    have hKlog_ge : L_req ≤ (K : ℝ) * Real.log ((K : ℝ) / (Real.exp 1 * C₁)) := by
      have hmul := mul_le_mul hK_ge_quot hlog_ratio_ge (by positivity) (le_of_lt hK_pos)
      have hcancel :
          (4 * L_req / Real.log (2 + L_req)) * ((1 / 4 : ℝ) * Real.log (2 + L_req)) = L_req := by
        field_simp [ne_of_gt hlog2L_pos]
      linarith
    have hpow_eq :
        (Real.exp 1 * C₁ / (K : ℝ)) ^ K =
          Real.exp (-((K : ℝ) * Real.log ((K : ℝ) / (Real.exp 1 * C₁)))) := by
      have hbase_pos : 0 < Real.exp 1 * C₁ / (K : ℝ) := by positivity
      rw [show -((K : ℝ) * Real.log ((K : ℝ) / (Real.exp 1 * C₁))) =
            (K : ℝ) * Real.log (Real.exp 1 * C₁ / (K : ℝ)) by
          rw [← inv_div, Real.log_inv]; ring]
      rw [Real.exp_natCast_mul, Real.exp_log hbase_pos]
    rw [hpow_eq]
    have hC2_eq : C₂ = Real.exp (Real.log C₂) := (Real.exp_log (by linarith)).symm
    calc C₂ * Real.exp (-((K : ℝ) * Real.log ((K : ℝ) / (Real.exp 1 * C₁))))
        = Real.exp (Real.log C₂ - (K : ℝ) * Real.log ((K : ℝ) / (Real.exp 1 * C₁))) := by
          conv_lhs => rw [hC2_eq]
          rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-(c * ℓ)) := by
          apply Real.exp_le_exp.mpr
          dsimp only [L_req] at hKlog_ge
          linarith
  have htail_δ : C₂ * (Real.exp 1 * C₁ / (K : ℝ)) ^ K ≤ δ := by
    refine htail_exp.trans ?_
    have hexp_le : Real.exp (-(c * ℓ)) ≤ Real.exp (-ℓ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    refine hexp_le.trans ?_
    rw [Real.exp_neg, Real.exp_log hX_pos]
    dsimp only [X]
    rw [inv_div]
    have hnum_ge2 : 2 ≤ 2 + E * t + E / Δ₀ := by
      have : 0 ≤ E * t := mul_nonneg (le_of_lt hE) ht
      have : 0 < E / Δ₀ := div_pos hE hΔ₀
      linarith
    have hdiv_le : δ / (2 + E * t + E / Δ₀) ≤ δ / 2 :=
      div_le_div_of_nonneg_left (le_of_lt hδ0) (by norm_num) hnum_ge2
    linarith
  have hK_upper : (K : ℝ) ≤ C_K * (ℓ / Real.log (2 + ℓ)) := by
    have h1_le_2q : 1 ≤ 2 * (ℓ / Real.log (2 + ℓ)) := by
      rw [mul_div_assoc', one_le_div hlog2ℓ_pos]
      have hlog_le : Real.log (2 + ℓ) ≤ 2 + ℓ - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have hK_lt : (K : ℝ) ≤ max ((Real.exp 1 * C₁) ^ 2) (4 * L_req / Real.log (2 + L_req)) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hL_le : L_req ≤ (c + Real.log C₂) * ℓ := by
      dsimp only [L_req]; nlinarith
    have hlog_mono : Real.log (2 + ℓ) ≤ Real.log (2 + L_req) := by
      apply Real.log_le_log (by linarith)
      dsimp only [L_req]; nlinarith
    have hquot_le :
        4 * L_req / Real.log (2 + L_req) ≤ 4 * (c + Real.log C₂) * (ℓ / Real.log (2 + ℓ)) := by
      calc 4 * L_req / Real.log (2 + L_req)
          ≤ 4 * L_req / Real.log (2 + ℓ) :=
            div_le_div_of_nonneg_left (by positivity) hlog2ℓ_pos hlog_mono
        _ ≤ 4 * ((c + Real.log C₂) * ℓ) / Real.log (2 + ℓ) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2ℓ_pos)
        _ = 4 * (c + Real.log C₂) * (ℓ / Real.log (2 + ℓ)) := by ring
    have hsq_le :
        (Real.exp 1 * C₁) ^ 2 ≤ 2 * (Real.exp 1 * C₁) ^ 2 * (ℓ / Real.log (2 + ℓ)) := by
      have hmul := mul_le_mul_of_nonneg_left h1_le_2q (sq_nonneg (Real.exp 1 * C₁))
      linarith
    have hmax_le :
        max ((Real.exp 1 * C₁) ^ 2) (4 * L_req / Real.log (2 + L_req)) ≤
          (2 * (Real.exp 1 * C₁) ^ 2 + 4 * (c + Real.log C₂)) * (ℓ / Real.log (2 + ℓ)) := by
      apply max_le
      · have hpos : 0 ≤ 4 * (c + Real.log C₂) * (ℓ / Real.log (2 + ℓ)) := by positivity
        linarith
      · have hpos : 0 ≤ 2 * (Real.exp 1 * C₁) ^ 2 * (ℓ / Real.log (2 + ℓ)) := by positivity
        linarith
    dsimp only [C_K]
    linarith
  exact ⟨hℓ_ge1, hK_ge1, hC1_le_K, htail_exp, htail_δ, hK_upper⟩

/-- Classical binomial upper bound: for all `M, K : ℕ` with `1 ≤ K`,
`(Nat.choose (K + M) K : ℝ) ≤ (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K`. -/
theorem choose_add_le_e_div_pow (M K : ℕ) (hK : 1 ≤ K) :
    ((Nat.choose (K + M) K : ℕ) : ℝ) ≤
      (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hfac_pos : (0 : ℝ) < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
  have hchoose_mul : (Nat.choose (K + M) K) * K.factorial ≤ (K + M) ^ K := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (K + M) K
  have hchoose_le : ((Nat.choose (K + M) K : ℕ) : ℝ) ≤ ((M : ℝ) + (K : ℝ)) ^ K / (K.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    have hcast : ((Nat.choose (K + M) K : ℕ) : ℝ) * (K.factorial : ℝ) ≤ ((K + M : ℕ) : ℝ) ^ K := by
      exact_mod_cast hchoose_mul
    push_cast at hcast
    linarith [show ((K : ℝ) + (M : ℝ)) ^ K = ((M : ℝ) + (K : ℝ)) ^ K by ring]
  have hpow_div_fac : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (K : ℝ)) (le_of_lt hK_pos) (K + 1)
    have hmem : K ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_self K)
    have hsingle := Finset.single_le_sum
      (f := fun j : ℕ => (K : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) hmem
    exact hsingle.trans hsum
  have hexp_K : Real.exp (K : ℝ) = (Real.exp 1) ^ K := by
    rw [← Real.exp_natCast_mul, mul_one]
  refine hchoose_le.trans ?_
  have hrew :
      ((M : ℝ) + (K : ℝ)) ^ K / (K.factorial : ℝ) =
        ((K : ℝ) ^ K / (K.factorial : ℝ)) * (((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K := by
    rw [div_pow]
    field_simp [ne_of_gt hK_pos, ne_of_gt hfac_pos]
  rw [hrew]
  calc ((K : ℝ) ^ K / (K.factorial : ℝ)) * (((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K
      ≤ Real.exp (K : ℝ) * (((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K :=
        mul_le_mul_of_nonneg_right hpow_div_fac (by positivity)
    _ = (Real.exp 1) ^ K * (((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K := by rw [hexp_K]
    _ = (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K := by
        rw [← mul_pow]; congr 1; ring

/-- **Polynomial Fock dimension for gapped $T = 0$ sectorial bosonic baths:**
combining total-boson cutoff `K ≤ C_K * ℓ / log (2 + ℓ)` with `M ≤ C_M * ℓ²` sectorial
pseudomodes (for `X ≥ e`, `ℓ = log X ≥ 1`) gives
`Nat.choose (K + M) K ≤ (e (M + K) / K)^K ≤ X ^ p_dim`
with explicit constant exponent `p_dim = ⌈C_K * (3 + log (C_M + 1))⌉₊` depending only on
`C_K` and `C_M` (i.e. fixed ratios `E/Δ, v/Δ, Λ_imp/Δ`). -/
theorem boson_gapped_dim_poly
    (X C_M C_K : ℝ) (M K d_imp : ℕ)
    (hX : Real.exp 1 ≤ X) (hCM : 0 ≤ C_M) (hCK : 0 ≤ C_K)
    (hM : (M : ℝ) ≤ C_M * (Real.log X) ^ 2)
    (hK : (K : ℝ) ≤ C_K * (Real.log X / Real.log (2 + Real.log X))) :
    let p_dim : ℕ := Nat.ceil (C_K * (3 + Real.log (C_M + 1)))
    (1 ≤ K →
      ((Nat.choose (K + M) K : ℕ) : ℝ) ≤ (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K ∧
        (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K ≤ X ^ p_dim) ∧
      ((Nat.choose (K + M) K : ℕ) : ℝ) ≤ X ^ p_dim ∧
      (d_imp : ℝ) * ((Nat.choose (K + M) K : ℕ) : ℝ) ≤ (d_imp : ℝ) * X ^ p_dim := by
  intro p_dim
  set ℓ : ℝ := Real.log X
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hX_ge1 : 1 ≤ X := le_trans (by rw [Real.one_le_exp_iff]; norm_num) hX
  have hℓ_ge1 : 1 ≤ ℓ := by
    have h := Real.log_le_log (Real.exp_pos 1) hX
    rwa [Real.log_exp] at h
  have hℓ_pos : 0 < ℓ := by linarith
  have hlog2ℓ_ge1 : 1 ≤ Real.log (2 + ℓ) := by
    have h2ℓ_ge_e : Real.exp 1 ≤ 2 + ℓ := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) h2ℓ_ge_e
    rwa [Real.log_exp] at h
  have hlog2ℓ_pos : 0 < Real.log (2 + ℓ) := by linarith
  have hlogCM_nn : 0 ≤ Real.log (C_M + 1) := Real.log_nonneg (by linarith)
  have hp_ge : C_K * (3 + Real.log (C_M + 1)) ≤ (p_dim : ℝ) := Nat.le_ceil _
  have hpart1 : 1 ≤ K →
      ((Nat.choose (K + M) K : ℕ) : ℝ) ≤ (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K ∧
        (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K ≤ X ^ p_dim := by
    intro hK1
    refine ⟨choose_add_le_e_div_pow M K hK1, ?_⟩
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
    have hbase_pos : 0 < Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ) := by positivity
    have hbase_le :
        Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ) ≤
          Real.exp 1 * (C_M + 1) * (2 + ℓ) ^ 2 := by
      have hdiv_le : ((M : ℝ) + (K : ℝ)) / (K : ℝ) ≤ (M : ℝ) + 1 := by
        rw [add_div, div_self (ne_of_gt hK_pos)]
        have hMK : (M : ℝ) / (K : ℝ) ≤ (M : ℝ) :=
          div_le_self (Nat.cast_nonneg M) hK_ge1
        linarith
      have hM1_le : (M : ℝ) + 1 ≤ (C_M + 1) * (2 + ℓ) ^ 2 := by
        have h1 : ℓ ^ 2 ≤ (2 + ℓ) ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ (2 + ℓ) ^ 2 := by nlinarith
        have h3 : C_M * ℓ ^ 2 ≤ C_M * (2 + ℓ) ^ 2 := mul_le_mul_of_nonneg_left h1 hCM
        nlinarith
      have hprod := mul_le_mul_of_nonneg_left (hdiv_le.trans hM1_le) (le_of_lt (Real.exp_pos 1))
      linarith [show Real.exp 1 * (((M : ℝ) + (K : ℝ)) / (K : ℝ)) =
        Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ) by ring,
        show Real.exp 1 * ((C_M + 1) * (2 + ℓ) ^ 2) =
        Real.exp 1 * (C_M + 1) * (2 + ℓ) ^ 2 by ring]
    have hlog_base :
        Real.log (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ)) ≤
          (3 + Real.log (C_M + 1)) * Real.log (2 + ℓ) := by
      have h1 := Real.log_le_log hbase_pos hbase_le
      have h2 : Real.log (Real.exp 1 * (C_M + 1) * (2 + ℓ) ^ 2) =
          1 + Real.log (C_M + 1) + 2 * Real.log (2 + ℓ) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by linarith),
          Real.log_exp, Real.log_pow]
        ring
      rw [h2] at h1
      nlinarith
    have hpow_eq :
        (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ)) ^ K =
          Real.exp ((K : ℝ) * Real.log (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ))) := by
      rw [Real.exp_natCast_mul, Real.exp_log hbase_pos]
    have hXp_eq : X ^ p_dim = Real.exp ((p_dim : ℝ) * ℓ) := by
      rw [Real.exp_natCast_mul, Real.exp_log hX_pos]
    rw [hpow_eq, hXp_eq]
    apply Real.exp_le_exp.mpr
    have hlog_base_nn : 0 ≤ Real.log (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ)) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ ((M : ℝ) + (K : ℝ)) / (K : ℝ) := by
        rw [one_le_div hK_pos]; linarith [Nat.cast_nonneg (α := ℝ) M]
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by rw [Real.one_le_exp_iff]; norm_num
      have hrew : Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ) =
          Real.exp 1 * (((M : ℝ) + (K : ℝ)) / (K : ℝ)) := by ring
      rw [hrew]
      nlinarith
    have hstep1 :
        (K : ℝ) * Real.log (Real.exp 1 * ((M : ℝ) + (K : ℝ)) / (K : ℝ)) ≤
          (C_K * (ℓ / Real.log (2 + ℓ))) * ((3 + Real.log (C_M + 1)) * Real.log (2 + ℓ)) :=
      mul_le_mul hK hlog_base hlog_base_nn (by positivity)
    have hcancel :
        (C_K * (ℓ / Real.log (2 + ℓ))) * ((3 + Real.log (C_M + 1)) * Real.log (2 + ℓ)) =
          C_K * (3 + Real.log (C_M + 1)) * ℓ := by
      field_simp [ne_of_gt hlog2ℓ_pos]
    rw [hcancel] at hstep1
    exact hstep1.trans (mul_le_mul_of_nonneg_right hp_ge (le_of_lt hℓ_pos))
  have hchoose_poly : ((Nat.choose (K + M) K : ℕ) : ℝ) ≤ X ^ p_dim := by
    by_cases hK0 : K = 0
    · subst hK0
      simp only [zero_add, Nat.choose_zero_right, Nat.cast_one]
      exact one_le_pow₀ hX_ge1
    · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
      exact (hpart1 hK1).1.trans (hpart1 hK1).2
  refine ⟨hpart1, hchoose_poly, mul_le_mul_of_nonneg_left hchoose_poly (Nat.cast_nonneg d_imp)⟩

/-- **Theorem 9 (Gapped $T = 0$ Bosonic Remark):**
for a bounded impurity (`‖S‖ ≤ 1`, `0 ⪯ H_imp ⪯ Λ_imp`) linearly coupled to a gapped $T = 0$
sectorial bosonic bath (`Δ ≤ ω_k ≤ E`, `∑ g_k² ≤ v²`), setting `X = (2 + E t + E / Δ₀) / δ`
(`δ ∈ (0, 1/2)`), `ℓ = log X`, `C₁ = 4 (v/Δ)² + 2 Λ_imp/Δ + 1`, and
`K = ⌈max ((e C₁)²) (4 (c ℓ + log C₂) / log(2 + c ℓ + log C₂))⌉₊` with `M ≤ C_M ℓ²`
sectorial pseudomodes:
1. Total error `err_tot ≤ δ`,
2. Total boson cutoff `K ≤ C_K * (ℓ / log (2 + ℓ))` with superexponential tail
   `C₂ (e C₁ / K)^K ≤ X ^ (-c) ≤ δ`,
3. Truncated Fock dimension `d_imp * Nat.choose (K + M) K ≤ d_imp * X ^ p_dim`,
4. Total runtime `T_alg ≤ C_alg * d_imp ^ p_mat * X ^ (p_mat * p_dim + p_step)` —
   genuinely polynomial in `(2 + E t + E / Δ₀) / δ` for fixed ratios `E/Δ, v/Δ, Λ_imp/Δ`. -/
theorem theorem_nine_boson_gapped_poly
    (E Δ Δ₀ v Λ_imp t δ : ℝ)
    (hE : 0 < E) (hΔ : 0 < Δ) (hΔ₀ : 0 < Δ₀) (_hv : 0 ≤ v) (hΛ : 0 ≤ Λ_imp)
    (ht : 0 ≤ t) (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (C₂ c C_M C_alg : ℝ) (M d_imp p_mat p_step : ℕ)
    (hC₂ : 1 ≤ C₂) (hc : 1 ≤ c) (hCM : 0 ≤ C_M) (hCalg : 0 ≤ C_alg)
    (err_quad err_gs err_trunc err_step err_tot T_alg : ℝ)
    (h_tot_err : err_tot ≤ err_quad + err_gs + err_trunc + err_step)
    (h_quad : err_quad ≤ δ / 4) (h_gs : err_gs ≤ δ / 4)
    (h_trunc : err_trunc ≤ δ / 4) (h_step : err_step ≤ δ / 4)
    (hM : (M : ℝ) ≤ C_M * (Real.log ((2 + E * t + E / Δ₀) / δ)) ^ 2)
    (hT_alg :
      let X : ℝ := (2 + E * t + E / Δ₀) / δ
      let ℓ : ℝ := Real.log X
      let C₁ : ℝ := 4 * (v / Δ) ^ 2 + 2 * (Λ_imp / Δ) + 1
      let L_req : ℝ := c * ℓ + Real.log C₂
      let K : ℕ := Nat.ceil (max ((Real.exp 1 * C₁) ^ 2) (4 * L_req / Real.log (2 + L_req)))
      T_alg ≤
        C_alg * ((d_imp : ℝ) * ((Nat.choose (K + M) K : ℕ) : ℝ)) ^ p_mat * X ^ p_step) :
    let X : ℝ := (2 + E * t + E / Δ₀) / δ
    let ℓ : ℝ := Real.log X
    let C₁ : ℝ := 4 * (v / Δ) ^ 2 + 2 * (Λ_imp / Δ) + 1
    let L_req : ℝ := c * ℓ + Real.log C₂
    let K : ℕ := Nat.ceil (max ((Real.exp 1 * C₁) ^ 2) (4 * L_req / Real.log (2 + L_req)))
    let C_K : ℝ := 2 * (Real.exp 1 * C₁) ^ 2 + 4 * (c + Real.log C₂) + 2
    let p_dim : ℕ := Nat.ceil (C_K * (3 + Real.log (C_M + 1)))
    err_tot ≤ δ ∧
      (K : ℝ) ≤ C_K * (ℓ / Real.log (2 + ℓ)) ∧
      C₂ * (Real.exp 1 * C₁ / (K : ℝ)) ^ K ≤ Real.exp (-(c * ℓ)) ∧
      (d_imp : ℝ) * ((Nat.choose (K + M) K : ℕ) : ℝ) ≤ (d_imp : ℝ) * X ^ p_dim ∧
      T_alg ≤ C_alg * (d_imp : ℝ) ^ p_mat * X ^ (p_mat * p_dim + p_step) := by
  intro X ℓ C₁ L_req K C_K p_dim
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hX_gt4 : 4 < X := by
    dsimp only [X]
    rw [lt_div_iff₀ hδ0]
    have h1 : 0 ≤ E * t := mul_nonneg (le_of_lt hE) ht
    have h2 : 0 < E / Δ₀ := div_pos hE hΔ₀
    linarith
  have hX_ge_e : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
  have hcut := boson_gapped_cutoff_le E Δ₀ t δ C₁ C₂ c hE hΔ₀ ht hδ0 hδ_half hC₁_pos hC₂ hc
  have hCK_nn : 0 ≤ C_K := by
    dsimp only [C_K]
    have : 0 ≤ Real.log C₂ := Real.log_nonneg hC₂
    positivity
  have hdim := boson_gapped_dim_poly X C_M C_K M K d_imp hX_ge_e hCM hCK_nn hM hcut.2.2.2.2.2
  have herr : err_tot ≤ δ := by linarith
  have hD_pow :
      ((d_imp : ℝ) * ((Nat.choose (K + M) K : ℕ) : ℝ)) ^ p_mat ≤
        (d_imp : ℝ) ^ p_mat * X ^ (p_mat * p_dim) := by
    have h1 := pow_le_pow_left₀ (by positivity) hdim.2.2 p_mat
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul, mul_comm p_dim p_mat]
  have hT_bound :
      T_alg ≤ C_alg * (d_imp : ℝ) ^ p_mat * X ^ (p_mat * p_dim + p_step) := by
    have hX_nn : 0 ≤ X := by linarith
    calc T_alg
        ≤ C_alg * ((d_imp : ℝ) * ((Nat.choose (K + M) K : ℕ) : ℝ)) ^ p_mat * X ^ p_step := hT_alg
      _ ≤ C_alg * ((d_imp : ℝ) ^ p_mat * X ^ (p_mat * p_dim)) * X ^ p_step := by gcongr
      _ = C_alg * (d_imp : ℝ) ^ p_mat * (X ^ (p_mat * p_dim) * X ^ p_step) := by ring
      _ = C_alg * (d_imp : ℝ) ^ p_mat * X ^ (p_mat * p_dim + p_step) := by rw [pow_add]
  exact ⟨herr, hcut.2.2.2.2.2, hcut.2.2.2.1, hdim.2.2, hT_bound⟩

/-! ## Part 2: General `Arith.BComputes` / `Arith.BitComputes` Helpers -/

section BitHelpers

variable {Ω : Type*}

/-- Every output computed by a `BComputes R μ S {z} k` program has modulus at most `R`
whenever all inputs in `S` have modulus at most `R`. -/
lemma bcomputes_norm_le {R μ : ℝ} {S : Set (Ω → ℂ)} {z : Ω → ℂ} {k : ℕ}
    (h : BComputes R μ S {z} k) (hS : ∀ a ∈ S, ∀ ω, ‖a ω‖ ≤ R) (ω : Ω) :
    ‖z ω‖ ≤ R := by
  obtain ⟨l, -, -, h3, h4⟩ := h
  rcases h3 (Set.mem_singleton z) with hz | hz
  · exact hS z hz ω
  · exact h4 z hz ω

/-- Rounded-run error corollary: if `BitComputes S {z} k b ε_r` and `‖z ω - target ω‖ ≤ ε_a`,
then every `2^{-b}`-rounded run of the underlying program produces a value within `ε_r + ε_a`
of `target ω`. -/
theorem bitComputes_rounded_err {S : Set (Ω → ℂ)} {z target : Ω → ℂ} {k b : ℕ} {ε_r ε_a : ℝ}
    (hbit : BitComputes S {z} k b ε_r)
    (happrox : ∀ ω, ‖z ω - target ω‖ ≤ ε_a) :
    ∃ μ > 0, ∃ l : List (Ω → ℂ), l.length ≤ k ∧ BRuns μ S l ∧ z ∈ S ∪ {a | a ∈ l} ∧
      (∀ a ∈ l, ∀ ω, ‖a ω‖ ≤ 2 ^ b) ∧
      ∀ (P : Set (Pair Ω)) (L : List (Pair Ω)),
        (∀ a ∈ P, a.1 ∈ S ∧ ∀ ω, ‖a.2 ω - a.1 ω‖ ≤ (2 : ℝ)⁻¹ ^ b) →
        L.map Prod.fst = l → RRuns ((2 : ℝ)⁻¹ ^ b) μ P L →
        ∀ a ∈ L, a.1 = z → ∀ ω, ‖a.2 ω - target ω‖ ≤ ε_r + ε_a := by
  obtain ⟨μ, hμ, l, hlen, hruns, hsub, hbd, hstab⟩ := hbit
  refine ⟨μ, hμ, l, hlen, hruns, hsub (Set.mem_singleton z), hbd, ?_⟩
  intro P L hP hL hrun a ha haz ω
  have h1 := hstab P L hP hL hrun a ha ω
  rw [haz] at h1
  have h2 := happrox ω
  have htri : ‖a.2 ω - target ω‖ ≤ ‖a.2 ω - z ω‖ + ‖z ω - target ω‖ := by
    have := norm_add_le (a.2 ω - z ω) (z ω - target ω)
    rwa [sub_add_sub_cancel] at this
  linarith

/-- Every input entry of `vEnt v ∪ vEnt w ∪ {a | ∃ s ∈ l, a ∈ s.ent}` is bounded in modulus by
`evoBound (Fintype.card ι) l.length g x T U * (1 + U)`. -/
lemma stage_inputs_le_evoBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List (Stage Ω ι)) (v w : Ω → ι → ℂ) {g x T U : ℝ}
    (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hl : ∀ ω, ∀ s ∈ l, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht : ∀ ω, (l.map fun s => s.t ω).sum ≤ T)
    (hvU : ∀ ω, ‖v ω‖ ≤ U) (hwU : ∀ ω, ‖w ω‖ ≤ U) :
    ∀ a ∈ vEnt v ∪ vEnt w ∪ {a | ∃ s ∈ l, a ∈ s.ent}, ∀ ω,
      ‖a ω‖ ≤ evoBound (Fintype.card ι) l.length g x T U * (1 + U) := by
  set N := Fintype.card ι
  set J := l.length
  set R₀ := evoBound N J g x T U
  have hN1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hxJ : x ≤ x ^ (J + 1) := le_self_pow₀ hx (Nat.succ_ne_zero J)
  have hx1 : (1 : ℝ) ≤ x ^ (J + 1) := le_trans hx hxJ
  have hexp1 : (1 : ℝ) ≤ Real.exp (g * T) := Real.one_le_exp (mul_nonneg hg hT)
  have hR₀_ge1 : 1 ≤ R₀ := (evoBound_spec (N := N) (J := J) hg hx hT hU).1
  have hR₀_ge_U : U ≤ R₀ := by
    dsimp only [R₀, evoBound]
    calc U ≤ 1 + U := by linarith
      _ = 1 * 1 * 1 * 1 * 1 * 1 * (1 + U) := by ring
      _ ≤ 3 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g) * x ^ (J + 1) * Real.exp (g * T) * (1 + U) := by
          gcongr <;> linarith
  have hR₀_ge_T : T ≤ R₀ := (evoBound_spec (N := N) (J := J) hg hx hT hU).2.1
  have hR₀_ge_g : g ≤ R₀ := by
    dsimp only [R₀, evoBound]
    calc g ≤ 1 + g := by linarith
      _ = 1 * 1 * 1 * (1 + g) * 1 * 1 * 1 := by ring
      _ ≤ 3 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g) * x ^ (J + 1) * Real.exp (g * T) * (1 + U) := by
          gcongr <;> linarith
  have hR₀_ge_x : x ≤ R₀ := by
    dsimp only [R₀, evoBound]
    calc x ≤ x ^ (J + 1) := hxJ
      _ = 1 * 1 * 1 * 1 * x ^ (J + 1) * 1 * 1 := by ring
      _ ≤ 3 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g) * x ^ (J + 1) * Real.exp (g * T) * (1 + U) := by
          gcongr <;> linarith
  have hR₀_le : R₀ ≤ R₀ * (1 + U) := le_mul_of_one_le_right (by linarith) (by linarith)
  intro a ha ω
  rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨s, hs, hsa⟩
  · exact ((norm_le_pi_norm (v ω) i).trans (hvU ω)).trans (hR₀_ge_U.trans hR₀_le)
  · exact ((norm_le_pi_norm (w ω) i).trans (hwU ω)).trans (hR₀_ge_U.trans hR₀_le)
  · rcases hsa with rfl | ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · have hst_le : s.t ω ≤ T :=
        (List.single_le_sum (fun b hb => by
          obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hb; exact (hl ω s' hs').1) _
          (List.mem_map_of_mem hs)).trans (ht ω)
      rw [Complex.norm_real, Real.norm_of_nonneg (hl ω s hs).1]
      exact (hst_le.trans hR₀_ge_T).trans hR₀_le
    · exact ((norm_apply_le_l2_opNorm (s.G ω) i j).trans (hl ω s hs).2.1).trans
        (hR₀_ge_g.trans hR₀_le)
    · exact ((norm_apply_le_l2_opNorm (s.X ω) i j).trans (hl ω s hs).2.2).trans
        (hR₀_ge_x.trans hR₀_le)

/-- Explicit logarithmic bound on `5 * (evoBound N J g x T U * (1 + U)) / μ²`. -/
lemma log_five_evoBound_le (N J : ℕ) {g x T U μ : ℝ}
    (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hU : 0 ≤ U) (hμ : 0 < μ) :
    Real.log (5 * (evoBound N J g x T U * (1 + U)) / μ ^ 2) ≤
      3 + 3 * Real.log ((N : ℝ) + 1) + Real.log (1 + T) + Real.log (1 + g) +
        ((J : ℝ) + 1) * Real.log x + g * T + 2 * Real.log (1 + U) + 2 * Real.log (1 / μ) := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hT1 : (0 : ℝ) < 1 + T := by linarith
  have hg1 : (0 : ℝ) < 1 + g := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hU1 : (0 : ℝ) < 1 + U := by linarith
  have hrew :
      5 * (evoBound N J g x T U * (1 + U)) / μ ^ 2 =
        15 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g) * x ^ (J + 1) *
          Real.exp (g * T) * (1 + U) ^ 2 * (1 / μ) ^ 2 := by
    unfold evoBound
    field_simp [ne_of_gt hμ]
    ring
  rw [hrew]
  have hlog_expand :
      Real.log (15 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g) * x ^ (J + 1) *
          Real.exp (g * T) * (1 + U) ^ 2 * (1 / μ) ^ 2) =
        Real.log 15 + 3 * Real.log ((N : ℝ) + 1) + Real.log (1 + T) + Real.log (1 + g) +
          ((J : ℝ) + 1) * Real.log x + g * T + 2 * Real.log (1 + U) + 2 * Real.log (1 / μ) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [hlog_expand]
  have hlog15 : Real.log 15 ≤ 3 := by
    have h15_le_e3 : (15 : ℝ) ≤ Real.exp 3 := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [h3]
      have hpow : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      linarith [show (15 : ℝ) < (2.7182818283 : ℝ) ^ 3 by norm_num]
    have h := Real.log_le_log (by norm_num) h15_le_e3
    rwa [Real.log_exp] at h
  linarith

/-- **Straight-line program for a ratio of two stage evolutions (`N_trunc / Z_trunc`)**
with explicit divisor lower bound `μ_Z > 0`:
if `‖v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω)‖ ≥ 2 * μ_Z` and `‖N_trunc / Z_trunc‖ ≤ B_G`, then a single
`BComputes R_div μ_div S {z} k` program computes `z` within `δ_step` of `N_trunc / Z_trunc`. -/
theorem bcost_evo_div {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (l_N l_Z : List (Stage Ω ι)) (v_N w_N v_Z w_Z : Ω → ι → ℂ)
    {g x T V U μ_Z B_G δ_step : ℝ}
    (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 1 ≤ V) (hU : 0 ≤ U)
    (hμ_Z : 0 < μ_Z) (hBG : 0 ≤ B_G) (hδ0 : 0 < δ_step) (hδ1 : δ_step < 1)
    (hl_N : ∀ ω, ∀ s ∈ l_N, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht_N : ∀ ω, (l_N.map fun s => s.t ω).sum ≤ T)
    (hv_N : ∀ ω, ‖v_N ω‖ * ‖w_N ω‖ ≤ V)
    (hvU_N : ∀ ω, ‖v_N ω‖ ≤ U) (hwU_N : ∀ ω, ‖w_N ω‖ ≤ U)
    (hl_Z : ∀ ω, ∀ s ∈ l_Z, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht_Z : ∀ ω, (l_Z.map fun s => s.t ω).sum ≤ T)
    (hv_Z : ∀ ω, ‖v_Z ω‖ * ‖w_Z ω‖ ≤ V)
    (hvU_Z : ∀ ω, ‖v_Z ω‖ ≤ U) (hwU_Z : ∀ ω, ‖w_Z ω‖ ≤ U)
    (hZ_low : ∀ ω, 2 * μ_Z ≤ ‖v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω)‖)
    (hG_bd : ∀ ω, ‖(v_N ω ⬝ᵥ (evo l_N ω *ᵥ w_N ω)) / (v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω))‖ ≤ B_G) :
    let S_N := vEnt v_N ∪ vEnt w_N ∪ {a | ∃ s ∈ l_N, a ∈ s.ent}
    let S_Z := vEnt v_Z ∪ vEnt w_Z ∪ {a | ∃ s ∈ l_Z, a ∈ s.ent}
    let J_max := max l_N.length l_Z.length
    let R_evo := evoBound (Fintype.card ι) J_max g x T U * (1 + U)
    let μ_div := min 1 μ_Z
    let R_div := R_evo / μ_div
    let ε_sub := min (min (1 / 2 : ℝ) (μ_Z / 2)) (δ_step * μ_Z / (2 * (1 + B_G)))
    ∃ (z : Ω → ℂ) (k : ℕ),
      BComputes R_div μ_div (S_N ∪ S_Z) {z} k ∧
        1 ≤ k ∧
        (k : ℝ) ≤ 8 * ((J_max : ℝ) + 1) * (g * T + 2) *
          (order (Fintype.card ι) J_max g T x V ε_sub + 3) * ((Fintype.card ι : ℝ) + 1) ^ 2 + 1 ∧
        (∀ a ∈ S_N ∪ S_Z, ∀ ω, ‖a ω‖ ≤ R_div) ∧
        ∀ ω, ‖z ω - (v_N ω ⬝ᵥ (evo l_N ω *ᵥ w_N ω)) /
          (v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω))‖ ≤ δ_step := by
  intro S_N S_Z J_max R_evo μ_div R_div ε_sub
  have hμ_div_pos : 0 < μ_div := lt_min zero_lt_one hμ_Z
  have hμ_div_le1 : μ_div ≤ 1 := min_le_left _ _
  have hμ_div_leZ : μ_div ≤ μ_Z := min_le_right _ _
  have hε_pos : 0 < ε_sub := by
    dsimp only [ε_sub]
    apply lt_min
    · exact lt_min (by norm_num) (by linarith)
    · positivity
  have hε_lt1 : ε_sub < 1 := by
    have h1 : ε_sub ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hε_le_μ : ε_sub ≤ μ_Z / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_δ : ε_sub ≤ δ_step * μ_Z / (2 * (1 + B_G)) := min_le_right _ _
  have hR_evo_ge1 : 1 ≤ R_evo := by
    have h1 := (evoBound_spec (N := Fintype.card ι) (J := J_max) hg hx hT hU).1
    dsimp only [R_evo]
    nlinarith
  have hR_evo_le_div : R_evo ≤ R_div := by
    dsimp only [R_div]
    rw [le_div_iff₀ hμ_div_pos]
    nlinarith
  have hR_N : evoBound (Fintype.card ι) l_N.length g x T U * (1 + U) ≤ R_evo := by
    dsimp only [R_evo]
    gcongr
    exact evoBound_mono (le_max_left _ _) hx hg hT hU
  have hR_Z : evoBound (Fintype.card ι) l_Z.length g x T U * (1 + U) ≤ R_evo := by
    dsimp only [R_evo]
    gcongr
    exact evoBound_mono (le_max_right _ _) hx hg hT hU
  obtain ⟨z_N, k_N, hBN, hkN, herrN⟩ := bevolution_cost (μ := μ_div) l_N v_N w_N hg hx hT hV
    hε_pos hε_lt1 hl_N ht_N hv_N hU hvU_N hwU_N hR_N
  obtain ⟨z_Z, k_Z, hBZ, hkZ, herrZ⟩ := bevolution_cost (μ := μ_div) l_Z v_Z w_Z hg hx hT hV
    hε_pos hε_lt1 hl_Z ht_Z hv_Z hU hvU_Z hwU_Z hR_Z
  have hS_N_bd : ∀ a ∈ S_N, ∀ ω, ‖a ω‖ ≤ R_evo := fun a ha ω =>
    (stage_inputs_le_evoBound l_N v_N w_N hg hx hT hU hl_N ht_N hvU_N hwU_N a ha ω).trans hR_N
  have hS_Z_bd : ∀ a ∈ S_Z, ∀ ω, ‖a ω‖ ≤ R_evo := fun a ha ω =>
    (stage_inputs_le_evoBound l_Z v_Z w_Z hg hx hT hU hl_Z ht_Z hvU_Z hwU_Z a ha ω).trans hR_Z
  have hS_union_bd : ∀ a ∈ S_N ∪ S_Z, ∀ ω, ‖a ω‖ ≤ R_div := by
    intro a ha ω
    rcases ha with ha | ha
    · exact (hS_N_bd a ha ω).trans hR_evo_le_div
    · exact (hS_Z_bd a ha ω).trans hR_evo_le_div
  have hzN_bd : ∀ ω, ‖z_N ω‖ ≤ R_evo := fun ω => bcomputes_norm_le hBN hS_N_bd ω
  have hzZ_low : ∀ ω, μ_Z ≤ ‖z_Z ω‖ := by
    intro ω
    have hrev := norm_sub_norm_le (v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω)) (z_Z ω)
    rw [norm_sub_rev] at hrev
    have h1 := hZ_low ω
    have h2 := herrZ ω
    linarith
  have hdiv_step :
      BComputes R_div μ_div (S_N ∪ S_Z) {fun ω => z_N ω / z_Z ω} (k_N + (k_Z + 1)) := by
    refine (hBN.mono Set.subset_union_left subset_rfl le_rfl hR_evo_le_div).bind fun S₁ h1 h2 => ?_
    refine ((hBZ.mono (Set.subset_union_right.trans h1) subset_rfl le_rfl hR_evo_le_div)).bind
      fun S₂ h3 h4 => ?_
    refine BComputes.op (.div (h3 (sub_single.mp h2)) (sub_single.mp h4)
      (fun ω => hμ_div_leZ.trans (hzZ_low ω))) fun ω => ?_
    rw [norm_div]
    exact div_le_div₀ (by linarith) (hzN_bd ω) hμ_div_pos (hμ_div_leZ.trans (hzZ_low ω))
  have hord_mono : ∀ J : ℕ, J ≤ J_max →
      order (Fintype.card ι) J g T x V ε_sub ≤ order (Fintype.card ι) J_max g T x V ε_sub := by
    intro J hJ
    unfold order
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
    have hJ' : (J : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast hJ
    nlinarith
  have hk_bound :
      ((k_N + (k_Z + 1) : ℕ) : ℝ) ≤
        8 * ((J_max : ℝ) + 1) * (g * T + 2) *
          (order (Fintype.card ι) J_max g T x V ε_sub + 3) * ((Fintype.card ι : ℝ) + 1) ^ 2 + 1 := by
    have hord_nn : ∀ J : ℕ, 0 ≤ order (Fintype.card ι) J g T x V ε_sub := by
      intro J
      unfold order
      have h1 : 0 ≤ Real.log ((Fintype.card ι : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])
      have h2 : 0 ≤ Real.log V := Real.log_nonneg hV
      have h3 : 0 ≤ Real.log x := Real.log_nonneg hx
      have h4 : 0 ≤ Real.log (1 / ε_sub) := Real.log_nonneg (by rw [le_div_iff₀ hε_pos]; linarith)
      have h5 : 0 ≤ g * T := mul_nonneg hg hT
      positivity
    have hkN' : (k_N : ℝ) ≤ 4 * ((J_max : ℝ) + 1) * (g * T + 2) *
        (order (Fintype.card ι) J_max g T x V ε_sub + 3) * ((Fintype.card ι : ℝ) + 1) ^ 2 := by
      refine hkN.trans ?_
      have h1 : (l_N.length : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast le_max_left l_N.length l_Z.length
      have h2 := hord_mono l_N.length (le_max_left _ _)
      have h3 : 0 ≤ g * T := mul_nonneg hg hT
      have h4 : 0 ≤ order (Fintype.card ι) l_N.length g T x V ε_sub + 3 := by linarith [hord_nn l_N.length]
      gcongr
    have hkZ' : (k_Z : ℝ) ≤ 4 * ((J_max : ℝ) + 1) * (g * T + 2) *
        (order (Fintype.card ι) J_max g T x V ε_sub + 3) * ((Fintype.card ι : ℝ) + 1) ^ 2 := by
      refine hkZ.trans ?_
      have h1 : (l_Z.length : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast le_max_right l_N.length l_Z.length
      have h2 := hord_mono l_Z.length (le_max_right _ _)
      have h3 : 0 ≤ g * T := mul_nonneg hg hT
      have h4 : 0 ≤ order (Fintype.card ι) l_Z.length g T x V ε_sub + 3 := by linarith [hord_nn l_Z.length]
      gcongr
    push_cast
    linarith
  refine ⟨fun ω => z_N ω / z_Z ω, k_N + (k_Z + 1), hdiv_step, by omega, hk_bound, hS_union_bd, ?_⟩
  intro ω
  set N_ex := v_N ω ⬝ᵥ (evo l_N ω *ᵥ w_N ω)
  set Z_ex := v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω)
  have hZ_ex_ne : Z_ex ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hZ_low ω))
  have hzZ_pos : 0 < ‖z_Z ω‖ := lt_of_lt_of_le hμ_Z (hzZ_low ω)
  have hzZ_ne : z_Z ω ≠ 0 := norm_pos_iff.mp hzZ_pos
  have hdiff : z_N ω / z_Z ω - N_ex / Z_ex =
      ((z_N ω - N_ex) - (N_ex / Z_ex) * (z_Z ω - Z_ex)) / z_Z ω := by
    field_simp [hZ_ex_ne, hzZ_ne]
    ring
  rw [hdiff, norm_div, div_le_iff₀ hzZ_pos]
  have htri : ‖(z_N ω - N_ex) - (N_ex / Z_ex) * (z_Z ω - Z_ex)‖ ≤
      ‖z_N ω - N_ex‖ + ‖N_ex / Z_ex‖ * ‖z_Z ω - Z_ex‖ := by
    rw [← norm_mul]
    exact norm_sub_le _ _
  have hnum_le : ‖z_N ω - N_ex‖ + ‖N_ex / Z_ex‖ * ‖z_Z ω - Z_ex‖ ≤ (1 + B_G) * ε_sub := by
    have h1 := herrN ω
    have h2 := herrZ ω
    have h3 := hG_bd ω
    have h4 : ‖N_ex / Z_ex‖ * ‖z_Z ω - Z_ex‖ ≤ B_G * ε_sub :=
      mul_le_mul h3 h2 (norm_nonneg _) hBG
    linarith
  have hprod_le : (1 + B_G) * ε_sub ≤ δ_step * μ_Z := by
    have h1 := mul_le_mul_of_nonneg_left hε_le_δ (by linarith : 0 ≤ 1 + B_G)
    have h2 : (1 + B_G) * (δ_step * μ_Z / (2 * (1 + B_G))) = δ_step * μ_Z / 2 := by
      field_simp [show (1 + B_G) ≠ 0 by linarith]
    linarith [show 0 ≤ δ_step * μ_Z by positivity]
  have hrhs : δ_step * μ_Z ≤ δ_step * ‖z_Z ω‖ :=
    mul_le_mul_of_nonneg_left (hzZ_low ω) (le_of_lt hδ0)
  linarith

/-- **Straight-line program for a multi-index linear combination of stage evolutions**
`∑ α : ι_mix, c α ω * (v α ω ⬝ᵥ (evo (l α) ω *ᵥ w α ω))` with uniform bounds across `α`. -/
theorem bcost_evo_lincomb {ι ι_mix : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ι_mix]
    (c : ι_mix → Ω → ℂ) (l : ι_mix → List (Stage Ω ι)) (v w : ι_mix → Ω → ι → ℂ)
    {J_max : ℕ} {g x T V U C_coeff δ_step : ℝ}
    (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 1 ≤ V) (hU : 0 ≤ U)
    (hCc : 1 ≤ C_coeff) (hδ0 : 0 < δ_step) (hδ1 : δ_step < 1)
    (hJ : ∀ α : ι_mix, (l α).length ≤ J_max)
    (hc_bd : ∀ α ω, ‖c α ω‖ ≤ C_coeff)
    (hl : ∀ α ω, ∀ s ∈ l α, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht : ∀ α ω, ((l α).map fun s => s.t ω).sum ≤ T)
    (hv : ∀ α ω, ‖v α ω‖ * ‖w α ω‖ ≤ V)
    (hvU : ∀ α ω, ‖v α ω‖ ≤ U) (hwU : ∀ α ω, ‖w α ω‖ ≤ U) :
    let S_tot : Set (Ω → ℂ) :=
      ⋃ α : ι_mix, {c α} ∪ (vEnt (v α) ∪ vEnt (w α) ∪ {a | ∃ s ∈ l α, a ∈ s.ent})
    let M_idx : ℕ := Fintype.card ι_mix
    let R_evo : ℝ := evoBound (Fintype.card ι) J_max g x T U * (1 + U)
    let R_tot : ℝ := ((M_idx : ℝ) + 1) * C_coeff * R_evo
    let ε_term : ℝ := δ_step / (((M_idx : ℝ) + 1) * C_coeff)
    let K_per : ℕ := Nat.ceil
      (4 * ((J_max : ℝ) + 1) * (g * T + 2) *
        (order (Fintype.card ι) J_max g T x V ε_term + 3) * ((Fintype.card ι : ℝ) + 1) ^ 2)
    ∃ (z : Ω → ℂ) (k : ℕ),
      BComputes R_tot 1 S_tot {z} k ∧
        1 ≤ k ∧
        k ≤ M_idx * (K_per + 3) + 1 ∧
        (∀ a ∈ S_tot, ∀ ω, ‖a ω‖ ≤ R_tot) ∧
        ∀ ω, ‖z ω - ∑ α : ι_mix, c α ω * (v α ω ⬝ᵥ (evo (l α) ω *ᵥ w α ω))‖ ≤ δ_step := by
  intro S_tot M_idx R_evo R_tot ε_term K_per
  have hR_evo_ge1 : 1 ≤ R_evo := by
    have h1 := (evoBound_spec (N := Fintype.card ι) (J := J_max) hg hx hT hU).1
    dsimp only [R_evo]
    nlinarith
  have hR_evo_le_tot : R_evo ≤ R_tot := by
    dsimp only [R_tot]
    have h1 : (1 : ℝ) ≤ ((M_idx : ℝ) + 1) * C_coeff := by
      have : (1 : ℝ) ≤ (M_idx : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M_idx]
      nlinarith
    exact le_mul_of_one_le_left (by linarith) h1
  have hCc_le_tot : C_coeff ≤ R_tot := by
    dsimp only [R_tot]
    have h1 : (1 : ℝ) ≤ ((M_idx : ℝ) + 1) * R_evo := by
      have : (1 : ℝ) ≤ (M_idx : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M_idx]
      nlinarith
    calc C_coeff = C_coeff * 1 := (mul_one _).symm
      _ ≤ C_coeff * (((M_idx : ℝ) + 1) * R_evo) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((M_idx : ℝ) + 1) * C_coeff * R_evo := by ring
  have hε_pos : 0 < ε_term := by dsimp only [ε_term]; positivity
  have hε_lt1 : ε_term < 1 := by
    dsimp only [ε_term]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ ((M_idx : ℝ) + 1) * C_coeff := by
      have : (1 : ℝ) ≤ (M_idx : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M_idx]
      nlinarith
    linarith
  have hS_tot_bd : ∀ a ∈ S_tot, ∀ ω, ‖a ω‖ ≤ R_tot := by
    intro a ha ω
    obtain ⟨α, hα⟩ := Set.mem_iUnion.mp ha
    rcases hα with rfl | ha_evo
    · exact (hc_bd α ω).trans hCc_le_tot
    · have h1 := stage_inputs_le_evoBound (l α) (v α) (w α) hg hx hT hU (hl α) (ht α)
        (hvU α) (hwU α) a ha_evo ω
      have h2 : evoBound (Fintype.card ι) (l α).length g x T U * (1 + U) ≤ R_evo := by
        dsimp only [R_evo]
        gcongr
        exact evoBound_mono (hJ α) hx hg hT hU
      exact (h1.trans h2).trans hR_evo_le_tot
  have hterms : ∀ α : ι_mix,
      ∃ (z_α : Ω → ℂ),
        BComputes R_evo 1 (vEnt (v α) ∪ vEnt (w α) ∪ {a | ∃ s ∈ l α, a ∈ s.ent}) {z_α} K_per ∧
        (∀ ω, ‖z_α ω - v α ω ⬝ᵥ (evo (l α) ω *ᵥ w α ω)‖ ≤ ε_term) := by
    intro α
    have hR_α : evoBound (Fintype.card ι) (l α).length g x T U * (1 + U) ≤ R_evo := by
      dsimp only [R_evo]
      gcongr
      exact evoBound_mono (hJ α) hx hg hT hU
    obtain ⟨z_α, k_α, hB_α, hk_α, herr_α⟩ := bevolution_cost (μ := 1) (l α) (v α) (w α)
      hg hx hT hV hε_pos hε_lt1 (hl α) (ht α) (hv α) hU (hvU α) (hwU α) hR_α
    have hord_le :
        order (Fintype.card ι) (l α).length g T x V ε_term ≤
          order (Fintype.card ι) J_max g T x V ε_term := by
      unfold order
      have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
      have hJ' : ((l α).length : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast hJ α
      nlinarith
    have hord_nn : ∀ J : ℕ, 0 ≤ order (Fintype.card ι) J g T x V ε_term := by
      intro J
      unfold order
      have h1 : 0 ≤ Real.log ((Fintype.card ι : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])
      have h2 : 0 ≤ Real.log V := Real.log_nonneg hV
      have h3 : 0 ≤ Real.log x := Real.log_nonneg hx
      have h4 : 0 ≤ Real.log (1 / ε_term) := Real.log_nonneg (by rw [le_div_iff₀ hε_pos]; linarith)
      have h5 : 0 ≤ g * T := mul_nonneg hg hT
      positivity
    have hk_le_per : k_α ≤ K_per := by
      have hk_real : (k_α : ℝ) ≤
          4 * ((J_max : ℝ) + 1) * (g * T + 2) *
            (order (Fintype.card ι) J_max g T x V ε_term + 3) * ((Fintype.card ι : ℝ) + 1) ^ 2 := by
        refine hk_α.trans ?_
        have h1 : ((l α).length : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast hJ α
        have h3 : 0 ≤ g * T := mul_nonneg hg hT
        have h4 : 0 ≤ order (Fintype.card ι) (l α).length g T x V ε_term + 3 :=
          by linarith [hord_nn (l α).length]
        gcongr
      exact Nat.cast_le.mp (hk_real.trans (Nat.le_ceil _))
    exact ⟨z_α, hB_α.le hk_le_per, herr_α⟩
  choose z_α hB_α herr_α using hterms
  have hz_bd : ∀ α ω, ‖z_α α ω‖ ≤ R_evo := by
    intro α ω
    refine bcomputes_norm_le (hB_α α) ?_ ω
    intro a ha ω'
    have h1 := stage_inputs_le_evoBound (l α) (v α) (w α) hg hx hT hU (hl α) (ht α)
      (hvU α) (hwU α) a ha ω'
    have h2 : evoBound (Fintype.card ι) (l α).length g x T U * (1 + U) ≤ R_evo := by
      dsimp only [R_evo]
      gcongr
      exact evoBound_mono (hJ α) hx hg hT hU
    exact h1.trans h2
  have hprod_term : ∀ α ∈ (Finset.univ : Finset ι_mix),
      BComputes R_tot 1 S_tot {fun ω => c α ω * z_α α ω} (K_per + 2) := by
    intro α _
    have hsub_c : ({c α} : Set (Ω → ℂ)) ⊆ S_tot :=
      Set.subset_iUnion_of_subset α Set.subset_union_left
    have hsub_evo :
        (vEnt (v α) ∪ vEnt (w α) ∪ {a | ∃ s ∈ l α, a ∈ s.ent}) ⊆ S_tot :=
      Set.subset_iUnion_of_subset α Set.subset_union_right
    have h1 : BComputes R_tot 1 S_tot {c α} 0 := BComputes.of_subset hsub_c 0
    have h2 : BComputes R_tot 1 S_tot {z_α α} K_per :=
      (hB_α α).mono hsub_evo subset_rfl le_rfl hR_evo_le_tot
    have hmul := h1.mul h2 fun ω => by
      rw [norm_mul]
      have hprod : ‖c α ω‖ * ‖z_α α ω‖ ≤ C_coeff * R_evo :=
        mul_le_mul (hc_bd α ω) (hz_bd α ω) (norm_nonneg _) (by linarith)
      refine hprod.trans ?_
      dsimp only [R_tot]
      have hM1 : (1 : ℝ) ≤ (M_idx : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M_idx]
      nlinarith [show 0 ≤ C_coeff * R_evo by positivity]
    exact hmul.le (by omega)
  have hsum_bd : ∀ ω, ∑ α : ι_mix, ‖c α ω * z_α α ω‖ ≤ R_tot := by
    intro ω
    calc ∑ α : ι_mix, ‖c α ω * z_α α ω‖
        ≤ ∑ _α : ι_mix, (C_coeff * R_evo) := Finset.sum_le_sum fun α _ => by
          rw [norm_mul]
          exact mul_le_mul (hc_bd α ω) (hz_bd α ω) (norm_nonneg _) (by linarith)
      _ = (M_idx : ℝ) * (C_coeff * R_evo) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ R_tot := by
          dsimp only [R_tot]
          have : 0 ≤ C_coeff * R_evo := by positivity
          nlinarith
  have hsum_prog := bcost_sum (R := R_tot) (μ := 1) (S := S_tot) Finset.univ hprod_term hsum_bd
  rw [Finset.card_univ] at hsum_prog
  refine ⟨fun ω => ∑ α : ι_mix, c α ω * z_α α ω, M_idx * (K_per + 2 + 1) + 1,
    hsum_prog, by omega, by simp only [add_assoc]; exact le_rfl, hS_tot_bd, ?_⟩
  intro ω
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ α : ι_mix, (c α ω * z_α α ω - c α ω * (v α ω ⬝ᵥ (evo (l α) ω *ᵥ w α ω)))‖
      ≤ ∑ α : ι_mix, ‖c α ω * (z_α α ω - v α ω ⬝ᵥ (evo (l α) ω *ᵥ w α ω))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [mul_sub]
    _ ≤ ∑ _α : ι_mix, (C_coeff * ε_term) := Finset.sum_le_sum fun α _ => by
        rw [norm_mul]
        exact mul_le_mul (hc_bd α ω) (herr_α α ω) (norm_nonneg _) (by linarith)
    _ = (M_idx : ℝ) * (C_coeff * ε_term) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ δ_step := by
        dsimp only [ε_term]
        have hden : (0 : ℝ) < ((M_idx : ℝ) + 1) * C_coeff := by positivity
        have heq : (M_idx : ℝ) * (C_coeff * (δ_step / (((M_idx : ℝ) + 1) * C_coeff))) =
            ((M_idx : ℝ) / ((M_idx : ℝ) + 1)) * δ_step := by
          field_simp [ne_of_gt hden, show C_coeff ≠ 0 by linarith]
        rw [heq]
        have hfrac : (M_idx : ℝ) / ((M_idx : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith

/-! ### Master Scale-Parameter Bit-Cost Lemmas -/

lemma rpow_le_exp_log_cube {X p : ℝ} (hX : Real.exp 1 ≤ X) (hp : 0 ≤ p) :
    X ^ p ≤ Real.exp (p * (Real.log X) ^ 3) := by
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hL_ge1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) hX
    rwa [Real.log_exp] at h
  have hL2 : 1 ≤ (Real.log X) ^ 2 := one_le_pow₀ hL_ge1
  have hL_le : Real.log X ≤ (Real.log X) ^ 3 := by
    calc Real.log X = Real.log X * 1 := (mul_one _).symm
      _ ≤ Real.log X * (Real.log X) ^ 2 := mul_le_mul_of_nonneg_left hL2 (by linarith)
      _ = (Real.log X) ^ 3 := by ring
  rw [Real.rpow_def_of_pos hX_pos]
  apply Real.exp_le_exp.mpr
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hL_le hp

lemma pow_le_exp_log_cube {X : ℝ} (hX : Real.exp 1 ≤ X) (q : ℕ) :
    X ^ q ≤ Real.exp ((q : ℝ) * (Real.log X) ^ 3) := by
  have := rpow_le_exp_log_cube hX (Nat.cast_nonneg q)
  simpa [Real.rpow_natCast] using this

lemma log_cube_le_exp (X : ℝ) :
    (Real.log X) ^ 3 ≤ Real.exp ((Real.log X) ^ 3) := by
  linarith [Real.add_one_le_exp ((Real.log X) ^ 3)]

lemma exp_eq_two_rpow (a : ℝ) :
    Real.exp a = (2 : ℝ) ^ (a / Real.log 2) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  field_simp [hlog2]

lemma poly_log_le_self {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ y := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < y)]

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2]; nlinarith
  have h := Real.log_le_log (by norm_num) h4
  rwa [Real.log_exp] at h

/-- Master scale-parameter bit bound for a single stage evolution (`bevolution_cost`). -/
theorem bits_evo_of_scale {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (l : List (Stage Ω ι)) (v w : Ω → ι → ℂ)
    {g x T V U δ A : ℝ}
    (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 1 ≤ V) (hU : 0 ≤ U)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hA : 1 ≤ A)
    (hl : ∀ ω, ∀ s ∈ l, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht : ∀ ω, (l.map fun s => s.t ω).sum ≤ T)
    (hv : ∀ ω, ‖v ω‖ * ‖w ω‖ ≤ V) (hvU : ∀ ω, ‖v ω‖ ≤ U) (hwU : ∀ ω, ‖w ω‖ ≤ U)
    (hAN : Real.log ((Fintype.card ι : ℝ) + 1) ≤ A)
    (hAJ : (l.length : ℝ) + 1 ≤ A)
    (hAgT : g * T ≤ A)
    (hAx : Real.log x ≤ A) (hAV : Real.log V ≤ A)
    (hAT : Real.log (1 + T) ≤ A) (hAg : Real.log (1 + g) ≤ A) (hAU : Real.log (1 + U) ≤ A)
    (hAδ : Real.log (1 / δ) ≤ A) :
    let S : Set (Ω → ℂ) := vEnt v ∪ vEnt w ∪ {a | ∃ s ∈ l, a ∈ s.ent}
    ∃ (z : Ω → ℂ) (k b : ℕ),
      BitComputes S {z} k b (δ / 4) ∧
      Computes S {z} k ∧
      (∀ a ∈ S, ∀ ω, ‖a ω‖ ≤ (2 : ℝ) ^ b) ∧
      (∀ ω, ‖z ω - v ω ⬝ᵥ (evo l ω *ᵥ w ω)‖ ≤ δ / 4) ∧
      (k : ℝ) ≤ 180 * A ^ 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 ∧
      (b : ℝ) ≤ 5500 * A ^ 6 * ((Fintype.card ι : ℝ) + 1) ^ 2 := by
  intro S
  set N := Fintype.card ι
  set J := l.length
  set R := evoBound N J g x T U * (1 + U)
  have hR1 : 1 ≤ R := by
    have h1 := (evoBound_spec (N := N) (J := J) hg hx hT hU).1
    dsimp only [R]; nlinarith
  obtain ⟨z, k, hB, hk, herr⟩ := bevolution_cost (μ := 1) (δ := δ / 4) l v w hg hx hT hV
    (by positivity) (by linarith) hl ht hv hU hvU hwU le_rfl
  set k₁ := max k 1
  have hB1 : BComputes R 1 S {z} k₁ := hB.le (le_max_left k 1)
  have hS_bd : ∀ a ∈ S, ∀ ω, ‖a ω‖ ≤ R := stage_inputs_le_evoBound l v w hg hx hT hU hl ht hvU hwU
  have hbit := hB1.bitComputes (ε := δ / 4) hS_bd hR1 one_pos le_rfl (by positivity) (by linarith)
  have hcomp := hB1.computes one_pos
  set b := bits k₁ R 1 (δ / 4)
  have hR2b : R ≤ (2 : ℝ) ^ b :=
    (bits_spec k₁ hR1 one_pos le_rfl (by positivity) (by linarith)).2 (by omega)
  have hA2 : A ≤ A ^ 2 := by nlinarith only [hA]
  have hA1_2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hA4 : 1 ≤ A ^ 4 := one_le_pow₀ hA
  have hN1_sq : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlog1δ4 : Real.log (1 / (δ / 4)) ≤ A + 2 := by
    rw [show 1 / (δ / 4) = 4 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith only [hAδ, log_four_le_two]
  have hord : order N J g T x V (δ / 4) + 3 ≤ 15 * A ^ 2 := by
    unfold order
    have hJlogx : (J : ℝ) * (1 + Real.log x) ≤ A * (1 + A) := by
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
      exact mul_le_mul (by linarith only [hAJ]) (by linarith only [hAx]) (by linarith only [hlogx_nn])
        (by linarith only [hA])
    have hAA : A * (1 + A) = A + A ^ 2 := by ring
    linarith only [hAN, hAV, hJlogx, hAA, hAgT, hlog1δ4, hA2, hA1_2]
  have hord_nn : 0 ≤ order N J g T x V (δ / 4) + 3 := by
    unfold order
    have h1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have h2 : 0 ≤ Real.log V := Real.log_nonneg hV
    have h3 : 0 ≤ Real.log x := Real.log_nonneg hx
    have h4 : 0 ≤ Real.log (1 / (δ / 4)) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    have h5 : 0 ≤ g * T := mul_nonneg hg hT
    positivity
  have hk_bound : (k₁ : ℝ) ≤ 180 * A ^ 4 * ((N : ℝ) + 1) ^ 2 := by
    have hk' : (k : ℝ) ≤ 180 * A ^ 4 * ((N : ℝ) + 1) ^ 2 := by
      refine hk.trans ?_
      have h1 : 4 * ((J : ℝ) + 1) * (g * T + 2) * (order N J g T x V (δ / 4) + 3) * ((N : ℝ) + 1) ^ 2 ≤
          4 * A * (3 * A) * (15 * A ^ 2) * ((N : ℝ) + 1) ^ 2 := by
        have hgt2 : g * T + 2 ≤ 3 * A := by linarith only [hAgT, hA]
        have hgT_nn : 0 ≤ g * T := mul_nonneg hg hT
        gcongr
      have heq : 4 * A * (3 * A) * (15 * A ^ 2) * ((N : ℝ) + 1) ^ 2 =
          180 * A ^ 4 * ((N : ℝ) + 1) ^ 2 := by ring
      linarith only [h1, heq]
    have h1_le : (1 : ℝ) ≤ 180 * A ^ 4 * ((N : ℝ) + 1) ^ 2 := by
      have := one_le_mul_of_one_le_of_one_le hA4 hN1_sq
      linarith only [this]
    have hcast : (k₁ : ℝ) = max (k : ℝ) 1 := by dsimp only [k₁]; push_cast; rfl
    rw [hcast]; exact max_le hk' h1_le
  have hlogR : Real.log (5 * R / 1 ^ 2) ≤ 15 * A ^ 2 := by
    have h1 := log_five_evoBound_le N J hg hx hT hU one_pos
    rw [div_one, Real.log_one, mul_zero, add_zero] at h1
    have hJlogx : ((J : ℝ) + 1) * Real.log x ≤ A ^ 2 := by
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
      have hmul := mul_le_mul hAJ hAx hlogx_nn (by linarith only [hA])
      have hsq : A * A = A ^ 2 := (sq A).symm
      linarith only [hmul, hsq]
    linarith only [h1, hAN, hAT, hAg, hJlogx, hAgT, hAU, hA2, hA1_2]
  have hlogR_nn : 0 ≤ Real.log (5 * R / 1 ^ 2) := Real.log_nonneg (by rw [one_pow, div_one]; linarith only [hR1])
  have hlog2δ : Real.log (2 / (1 * (δ / 4))) ≤ A + 3 := by
    rw [show 2 / (1 * (δ / 4)) = 8 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog8 : Real.log 8 ≤ 3 := by
      have h8 : (8 : ℝ) = 2 * 4 := by norm_num
      rw [h8, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [log_two_le_one, log_four_le_two]
    linarith only [hAδ, hlog8]
  have hb_bound : (b : ℝ) ≤ 5500 * A ^ 6 * ((N : ℝ) + 1) ^ 2 := by
    have hb1 := bits_le k₁ hR1 one_pos le_rfl (by positivity : 0 < δ / 4) (by linarith only [hδ1])
    have hprod : (k₁ : ℝ) * Real.log (5 * R / 1 ^ 2) ≤ 2700 * A ^ 6 * ((N : ℝ) + 1) ^ 2 := by
      have h := mul_le_mul hk_bound hlogR hlogR_nn (by positivity)
      have heq : 180 * A ^ 4 * ((N : ℝ) + 1) ^ 2 * (15 * A ^ 2) =
          2700 * A ^ 6 * ((N : ℝ) + 1) ^ 2 := by ring
      linarith only [h, heq]
    have h1_le_A6N : (1 : ℝ) ≤ A ^ 6 * ((N : ℝ) + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hN1_sq
    have hA_le_A6N : A ≤ A ^ 6 * ((N : ℝ) + 1) ^ 2 := by
      calc A = A ^ 1 * 1 := by ring
        _ ≤ A ^ 6 * ((N : ℝ) + 1) ^ 2 :=
          mul_le_mul (pow_le_pow_right₀ hA (by norm_num)) hN1_sq zero_le_one (by positivity)
    linarith only [hb1, hprod, hlog2δ, h1_le_A6N, hA_le_A6N]
  exact ⟨z, k₁, b, hbit, hcomp, fun a ha ω => (hS_bd a ha ω).trans hR2b, herr, hk_bound, hb_bound⟩

/-- Master scale-parameter bit bound for a ratio of two stage evolutions (`bcost_evo_div`). -/
theorem bits_evo_div_of_scale {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (l_N l_Z : List (Stage Ω ι)) (v_N w_N v_Z w_Z : Ω → ι → ℂ)
    {g x T V U μ_Z B_G δ A : ℝ}
    (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 1 ≤ V) (hU : 0 ≤ U)
    (hμ_Z : 0 < μ_Z) (hBG : 0 ≤ B_G) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hA : 1 ≤ A)
    (hl_N : ∀ ω, ∀ s ∈ l_N, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht_N : ∀ ω, (l_N.map fun s => s.t ω).sum ≤ T)
    (hv_N : ∀ ω, ‖v_N ω‖ * ‖w_N ω‖ ≤ V) (hvU_N : ∀ ω, ‖v_N ω‖ ≤ U) (hwU_N : ∀ ω, ‖w_N ω‖ ≤ U)
    (hl_Z : ∀ ω, ∀ s ∈ l_Z, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht_Z : ∀ ω, (l_Z.map fun s => s.t ω).sum ≤ T)
    (hv_Z : ∀ ω, ‖v_Z ω‖ * ‖w_Z ω‖ ≤ V) (hvU_Z : ∀ ω, ‖v_Z ω‖ ≤ U) (hwU_Z : ∀ ω, ‖w_Z ω‖ ≤ U)
    (hZ_low : ∀ ω, 2 * μ_Z ≤ ‖v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω)‖)
    (hG_bd : ∀ ω, ‖(v_N ω ⬝ᵥ (evo l_N ω *ᵥ w_N ω)) / (v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω))‖ ≤ B_G)
    (hAN : Real.log ((Fintype.card ι : ℝ) + 1) ≤ A)
    (hAJ : ((max l_N.length l_Z.length : ℕ) : ℝ) + 1 ≤ A)
    (hAgT : g * T ≤ A)
    (hAx : Real.log x ≤ A) (hAV : Real.log V ≤ A)
    (hAT : Real.log (1 + T) ≤ A) (hAg : Real.log (1 + g) ≤ A) (hAU : Real.log (1 + U) ≤ A)
    (hAδ : Real.log (1 / δ) ≤ A)
    (hAμ : Real.log (1 / min 1 μ_Z) ≤ A)
    (hABG : Real.log (1 + B_G) ≤ A) :
    let S_N := vEnt v_N ∪ vEnt w_N ∪ {a | ∃ s ∈ l_N, a ∈ s.ent}
    let S_Z := vEnt v_Z ∪ vEnt w_Z ∪ {a | ∃ s ∈ l_Z, a ∈ s.ent}
    ∃ (z : Ω → ℂ) (k b : ℕ),
      BitComputes (S_N ∪ S_Z) {z} k b (δ / 4) ∧
      Computes (S_N ∪ S_Z) {z} k ∧
      (∀ a ∈ S_N ∪ S_Z, ∀ ω, ‖a ω‖ ≤ (2 : ℝ) ^ b) ∧
      (∀ ω, ‖z ω - (v_N ω ⬝ᵥ (evo l_N ω *ᵥ w_N ω)) /
        (v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω))‖ ≤ δ / 4) ∧
      (k : ℝ) ≤ 500 * A ^ 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 ∧
      (b : ℝ) ≤ 17000 * A ^ 6 * ((Fintype.card ι : ℝ) + 1) ^ 2 := by
  intro S_N S_Z
  set N := Fintype.card ι
  set J_max := max l_N.length l_Z.length
  set R_evo := evoBound N J_max g x T U * (1 + U)
  set μ_div := min 1 μ_Z
  set R_div := R_evo / μ_div
  set ε_sub := min (min (1 / 2 : ℝ) (μ_Z / 2)) ((δ / 4) * μ_Z / (2 * (1 + B_G)))
  have hμ_pos : 0 < μ_div := lt_min zero_lt_one hμ_Z
  have hμ_le1 : μ_div ≤ 1 := min_le_left _ _
  have hμ_leZ : μ_div ≤ μ_Z := min_le_right _ _
  have hR_evo1 : 1 ≤ R_evo := by
    have h1 := (evoBound_spec (N := N) (J := J_max) hg hx hT hU).1
    dsimp only [R_evo]; nlinarith
  have hR_div1 : 1 ≤ R_div := by
    dsimp only [R_div]; rw [one_le_div hμ_pos]; linarith
  obtain ⟨z, k, hB, hk1, hk_le, hS_bd, herr⟩ := bcost_evo_div l_N l_Z v_N w_N v_Z w_Z
    hg hx hT hV hU hμ_Z hBG (by positivity : 0 < δ / 4) (by linarith)
    hl_N ht_N hv_N hvU_N hwU_N hl_Z ht_Z hv_Z hvU_Z hwU_Z hZ_low hG_bd
  have hbit := hB.bitComputes (ε := δ / 4) hS_bd hR_div1 hμ_pos hμ_le1
    (by positivity) (by linarith)
  have hcomp := hB.computes hμ_pos
  set b := bits k R_div μ_div (δ / 4)
  have hR2b : R_div ≤ (2 : ℝ) ^ b :=
    (bits_spec k hR_div1 hμ_pos hμ_le1 (by positivity) (by linarith)).2 (by omega)
  have hA2 : A ≤ A ^ 2 := by nlinarith only [hA]
  have hA1_2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hA4 : 1 ≤ A ^ 4 := one_le_pow₀ hA
  have hN1_sq : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hε_pos : 0 < ε_sub := by
    dsimp only [ε_sub]; apply lt_min (lt_min (by norm_num) (by linarith)); positivity
  have hlog_inv_ε : Real.log (1 / ε_sub) ≤ 3 * A + 3 := by
    have hε_ge : (δ / 4) * μ_div / (2 * (1 + B_G)) ≤ ε_sub := by
      dsimp only [ε_sub]
      apply le_min
      · apply le_min
        · rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + B_G))]
          have : (δ / 4) * μ_div ≤ 1 / 4 := by nlinarith only [hδ0, hδ1, hμ_pos, hμ_le1]
          linarith only [this, hBG]
        · rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + B_G))]
          have : (δ / 4) * μ_div ≤ μ_Z / 4 := by nlinarith only [hδ0, hδ1, hμ_pos, hμ_leZ]
          nlinarith only [this, hBG, hμ_Z]
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_leZ (by positivity))
          (by linarith)
    have hinv_le : 1 / ε_sub ≤ 8 * (1 + B_G) * (1 / δ) * (1 / μ_div) := by
      have h1 : 1 / ε_sub ≤ 1 / ((δ / 4) * μ_div / (2 * (1 + B_G))) :=
        one_div_le_one_div_of_le (by positivity) hε_ge
      refine h1.trans (le_of_eq ?_)
      field_simp [ne_of_gt hδ0, ne_of_gt hμ_pos]
      ring
    have hlog1 := Real.log_le_log (by positivity) hinv_le
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith)] at hlog1
    have hlog8 : Real.log 8 ≤ 3 := by
      have h8 : (8 : ℝ) = 2 * 4 := by norm_num
      rw [h8, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [log_two_le_one, log_four_le_two]
    linarith only [hlog1, hlog8, hABG, hAδ, hAμ]
  have hord : order N J_max g T x V ε_sub + 3 ≤ 18 * A ^ 2 := by
    unfold order
    have hJlogx : (J_max : ℝ) * (1 + Real.log x) ≤ A * (1 + A) := by
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
      exact mul_le_mul (by linarith only [hAJ]) (by linarith only [hAx]) (by linarith only [hlogx_nn])
        (by linarith only [hA])
    have hAA : A * (1 + A) = A + A ^ 2 := by ring
    linarith only [hAN, hAV, hJlogx, hAA, hAgT, hlog_inv_ε, hA2, hA1_2]
  have hord_nn : 0 ≤ order N J_max g T x V ε_sub + 3 := by
    unfold order
    have h1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have h2 : 0 ≤ Real.log V := Real.log_nonneg hV
    have h3 : 0 ≤ Real.log x := Real.log_nonneg hx
    have h4 : 0 ≤ Real.log (1 / ε_sub) := by
      have hle : ε_sub ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
      exact Real.log_nonneg (by rw [le_div_iff₀ hε_pos]; linarith)
    have h5 : 0 ≤ g * T := mul_nonneg hg hT
    positivity
  have hk_bound : (k : ℝ) ≤ 500 * A ^ 4 * ((N : ℝ) + 1) ^ 2 := by
    refine hk_le.trans ?_
    have h1 : 8 * ((J_max : ℝ) + 1) * (g * T + 2) *
        (order N J_max g T x V ε_sub + 3) * ((N : ℝ) + 1) ^ 2 ≤
        8 * A * (3 * A) * (18 * A ^ 2) * ((N : ℝ) + 1) ^ 2 := by
      have hgt2 : g * T + 2 ≤ 3 * A := by linarith only [hAgT, hA]
      have hgT_nn : 0 ≤ g * T := mul_nonneg hg hT
      gcongr
    have heq : 8 * A * (3 * A) * (18 * A ^ 2) * ((N : ℝ) + 1) ^ 2 =
        432 * A ^ 4 * ((N : ℝ) + 1) ^ 2 := by ring
    have h1_le : (1 : ℝ) ≤ A ^ 4 * ((N : ℝ) + 1) ^ 2 := one_le_mul_of_one_le_of_one_le hA4 hN1_sq
    linarith only [h1, heq, h1_le]
  have hlogR : Real.log (5 * R_div / μ_div ^ 2) ≤ 16 * A ^ 2 := by
    have hrew : 5 * R_div / μ_div ^ 2 = (5 * R_evo / μ_div ^ 2) * (1 / μ_div) := by
      dsimp only [R_div]; field_simp [ne_of_gt hμ_pos]
    rw [hrew, Real.log_mul (by positivity) (by positivity)]
    have h1 := log_five_evoBound_le N J_max hg hx hT hU hμ_pos
    have hJlogx : ((J_max : ℝ) + 1) * Real.log x ≤ A ^ 2 := by
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
      have hmul := mul_le_mul hAJ hAx hlogx_nn (by linarith only [hA])
      have hsq : A * A = A ^ 2 := (sq A).symm
      linarith only [hmul, hsq]
    linarith only [h1, hAN, hAT, hAg, hJlogx, hAgT, hAU, hAμ, hA2, hA1_2]
  have hlogR_nn : 0 ≤ Real.log (5 * R_div / μ_div ^ 2) := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity)]
    have hμ2 : μ_div ^ 2 ≤ 1 := by nlinarith only [hμ_pos, hμ_le1]
    linarith only [hR_div1, hμ2]
  have hlog2δ : Real.log (2 / (μ_div * (δ / 4))) ≤ 2 * A + 3 := by
    rw [show 2 / (μ_div * (δ / 4)) = 8 * (1 / μ_div) * (1 / δ) by
      field_simp [ne_of_gt hμ_pos, ne_of_gt hδ0]; ring,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    have hlog8 : Real.log 8 ≤ 3 := by
      have h8 : (8 : ℝ) = 2 * 4 := by norm_num
      rw [h8, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [log_two_le_one, log_four_le_two]
    linarith only [hlog8, hAμ, hAδ]
  have hb_bound : (b : ℝ) ≤ 17000 * A ^ 6 * ((N : ℝ) + 1) ^ 2 := by
    have hb1 := bits_le k hR_div1 hμ_pos hμ_le1 (by positivity : 0 < δ / 4) (by linarith only [hδ1])
    have hprod : (k : ℝ) * Real.log (5 * R_div / μ_div ^ 2) ≤ 8000 * A ^ 6 * ((N : ℝ) + 1) ^ 2 := by
      have h := mul_le_mul hk_bound hlogR hlogR_nn (by positivity)
      have heq : 500 * A ^ 4 * ((N : ℝ) + 1) ^ 2 * (16 * A ^ 2) =
          8000 * A ^ 6 * ((N : ℝ) + 1) ^ 2 := by ring
      linarith only [h, heq]
    have h1_le_A6N : (1 : ℝ) ≤ A ^ 6 * ((N : ℝ) + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hN1_sq
    have hA_le_A6N : A ≤ A ^ 6 * ((N : ℝ) + 1) ^ 2 := by
      calc A = A ^ 1 * 1 := by ring
        _ ≤ A ^ 6 * ((N : ℝ) + 1) ^ 2 :=
          mul_le_mul (pow_le_pow_right₀ hA (by norm_num)) hN1_sq zero_le_one (by positivity)
    linarith only [hb1, hprod, hlog2δ, h1_le_A6N, hA_le_A6N]
  exact ⟨z, k, b, hbit, hcomp, fun a ha ω => (hS_bd a ha ω).trans hR2b, herr, hk_bound, hb_bound⟩

/-- Master scale-parameter bit bound for a multi-index linear combination of evolutions
(`bcost_evo_lincomb`). -/
theorem bits_evo_lincomb_of_scale {ι ι_mix : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ι_mix]
    (c : ι_mix → Ω → ℂ) (l : ι_mix → List (Stage Ω ι)) (v w : ι_mix → Ω → ι → ℂ)
    {J_max : ℕ} {g x T V U C_coeff δ A : ℝ}
    (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 1 ≤ V) (hU : 0 ≤ U)
    (hCc : 1 ≤ C_coeff) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hA : 1 ≤ A)
    (hJ : ∀ α : ι_mix, (l α).length ≤ J_max)
    (hc_bd : ∀ α ω, ‖c α ω‖ ≤ C_coeff)
    (hl : ∀ α ω, ∀ s ∈ l α, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht : ∀ α ω, ((l α).map fun s => s.t ω).sum ≤ T)
    (hv : ∀ α ω, ‖v α ω‖ * ‖w α ω‖ ≤ V)
    (hvU : ∀ α ω, ‖v α ω‖ ≤ U) (hwU : ∀ α ω, ‖w α ω‖ ≤ U)
    (hAN : Real.log ((Fintype.card ι : ℝ) + 1) ≤ A)
    (hAM : Real.log ((Fintype.card ι_mix : ℝ) + 1) ≤ A)
    (hACc : Real.log C_coeff ≤ A)
    (hAJ : (J_max : ℝ) + 1 ≤ A)
    (hAgT : g * T ≤ A)
    (hAx : Real.log x ≤ A) (hAV : Real.log V ≤ A)
    (hAT : Real.log (1 + T) ≤ A) (hAg : Real.log (1 + g) ≤ A) (hAU : Real.log (1 + U) ≤ A)
    (hAδ : Real.log (1 / δ) ≤ A) :
    let S_tot : Set (Ω → ℂ) :=
      ⋃ α : ι_mix, {c α} ∪ (vEnt (v α) ∪ vEnt (w α) ∪ {a | ∃ s ∈ l α, a ∈ s.ent})
    ∃ (z : Ω → ℂ) (k b : ℕ),
      BitComputes S_tot {z} k b (δ / 4) ∧
      Computes S_tot {z} k ∧
      (∀ a ∈ S_tot, ∀ ω, ‖a ω‖ ≤ (2 : ℝ) ^ b) ∧
      (∀ ω, ‖z ω - ∑ α : ι_mix, c α ω * (v α ω ⬝ᵥ (evo (l α) ω *ᵥ w α ω))‖ ≤ δ / 4) ∧
      (k : ℝ) ≤ 250 * A ^ 4 * ((Fintype.card ι_mix : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 ∧
      (b : ℝ) ≤ 9000 * A ^ 6 * ((Fintype.card ι_mix : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 := by
  intro S_tot
  set N := Fintype.card ι
  set M_idx := Fintype.card ι_mix
  set R_evo := evoBound N J_max g x T U * (1 + U)
  set R_tot := ((M_idx : ℝ) + 1) * C_coeff * R_evo
  set ε_term := (δ / 4) / (((M_idx : ℝ) + 1) * C_coeff)
  have hR_evo1 : 1 ≤ R_evo := by
    have h1 := (evoBound_spec (N := N) (J := J_max) hg hx hT hU).1
    dsimp only [R_evo]; nlinarith
  have hR_tot1 : 1 ≤ R_tot := by
    dsimp only [R_tot]
    have h1 : (1 : ℝ) ≤ (M_idx : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M_idx]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hCc) hR_evo1
  obtain ⟨z, k, hB, hk1, hk_le, hS_bd, herr⟩ := bcost_evo_lincomb c l v w
    hg hx hT hV hU hCc (by positivity : 0 < δ / 4) (by linarith) hJ hc_bd hl ht hv hvU hwU
  have hbit := hB.bitComputes (ε := δ / 4) hS_bd hR_tot1 one_pos le_rfl
    (by positivity) (by linarith)
  have hcomp := hB.computes one_pos
  set b := bits k R_tot 1 (δ / 4)
  have hR2b : R_tot ≤ (2 : ℝ) ^ b :=
    (bits_spec k hR_tot1 one_pos le_rfl (by positivity) (by linarith)).2 (by omega)
  have hA2 : A ≤ A ^ 2 := by nlinarith only [hA]
  have hA1_2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hA4 : 1 ≤ A ^ 4 := one_le_pow₀ hA
  have hN1_sq : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hM1 : (1 : ℝ) ≤ (M_idx : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M_idx]
  have hlog_inv_ε : Real.log (1 / ε_term) ≤ 3 * A + 2 := by
    have hrew : 1 / ε_term = 4 * ((1 / δ) * (((M_idx : ℝ) + 1) * C_coeff)) := by
      dsimp only [ε_term]; field_simp [ne_of_gt hδ0]
    rw [hrew, Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by linarith)]
    linarith only [log_four_le_two, hAδ, hAM, hACc]
  have hord : order N J_max g T x V ε_term + 3 ≤ 17 * A ^ 2 := by
    unfold order
    have hJlogx : (J_max : ℝ) * (1 + Real.log x) ≤ A * (1 + A) := by
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
      exact mul_le_mul (by linarith only [hAJ]) (by linarith only [hAx]) (by linarith only [hlogx_nn])
        (by linarith only [hA])
    have hAA : A * (1 + A) = A + A ^ 2 := by ring
    linarith only [hAN, hAV, hJlogx, hAA, hAgT, hlog_inv_ε, hA2, hA1_2]
  have hord_nn : 0 ≤ order N J_max g T x V ε_term + 3 := by
    unfold order
    have h1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have h2 : 0 ≤ Real.log V := Real.log_nonneg hV
    have h3 : 0 ≤ Real.log x := Real.log_nonneg hx
    have h4 : 0 ≤ Real.log (1 / ε_term) := by
      apply Real.log_nonneg
      dsimp only [ε_term]
      rw [one_div, inv_div, one_le_div (by positivity)]
      have := one_le_mul_of_one_le_of_one_le hM1 hCc
      linarith only [hδ1, this]
    have h5 : 0 ≤ g * T := mul_nonneg hg hT
    positivity
  set Q_per : ℝ := 4 * ((J_max : ℝ) + 1) * (g * T + 2) *
      (order N J_max g T x V ε_term + 3) * ((N : ℝ) + 1) ^ 2
  have hQ_nn : 0 ≤ Q_per := by
    dsimp only [Q_per]
    have : 0 ≤ g * T := mul_nonneg hg hT
    positivity
  have hQ_le : Q_per ≤ 204 * A ^ 4 * ((N : ℝ) + 1) ^ 2 := by
    dsimp only [Q_per]
    have h1 : 4 * ((J_max : ℝ) + 1) * (g * T + 2) *
        (order N J_max g T x V ε_term + 3) * ((N : ℝ) + 1) ^ 2 ≤
        4 * A * (3 * A) * (17 * A ^ 2) * ((N : ℝ) + 1) ^ 2 := by
      have hgt2 : g * T + 2 ≤ 3 * A := by linarith only [hAgT, hA]
      have hgT_nn : 0 ≤ g * T := mul_nonneg hg hT
      gcongr
    have heq : 4 * A * (3 * A) * (17 * A ^ 2) * ((N : ℝ) + 1) ^ 2 =
        204 * A ^ 4 * ((N : ℝ) + 1) ^ 2 := by ring
    linarith only [h1, heq]
  have hk_bound : (k : ℝ) ≤ 250 * A ^ 4 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 := by
    have hk_real : (k : ℝ) ≤ (M_idx : ℝ) * ((Nat.ceil Q_per : ℝ) + 3) + 1 := by
      exact_mod_cast hk_le
    have hceil_le : (Nat.ceil Q_per : ℝ) ≤ Q_per + 1 := le_of_lt (Nat.ceil_lt_add_one hQ_nn)
    have h1_AN : (1 : ℝ) ≤ A ^ 4 * ((N : ℝ) + 1) ^ 2 := one_le_mul_of_one_le_of_one_le hA4 hN1_sq
    have hper : (Nat.ceil Q_per : ℝ) + 3 ≤ 208 * A ^ 4 * ((N : ℝ) + 1) ^ 2 := by
      linarith only [hceil_le, hQ_le, h1_AN]
    have hmul : (M_idx : ℝ) * ((Nat.ceil Q_per : ℝ) + 3) ≤
        ((M_idx : ℝ) + 1) * (208 * A ^ 4 * ((N : ℝ) + 1) ^ 2) := by
      have hM_le : (M_idx : ℝ) ≤ (M_idx : ℝ) + 1 := by linarith
      have hnn : 0 ≤ (Nat.ceil Q_per : ℝ) + 3 := by positivity
      exact mul_le_mul hM_le hper hnn (by positivity)
    have h1_le : (1 : ℝ) ≤ A ^ 4 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA4 hM1) hN1_sq
    have heq : ((M_idx : ℝ) + 1) * (208 * A ^ 4 * ((N : ℝ) + 1) ^ 2) =
        208 * (A ^ 4 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2) := by ring
    linarith only [hk_real, hmul, heq, h1_le]
  have hlogR : Real.log (5 * R_tot / 1 ^ 2) ≤ 17 * A ^ 2 := by
    have hrew : 5 * R_tot / 1 ^ 2 = ((M_idx : ℝ) + 1) * C_coeff * (5 * R_evo / 1 ^ 2) := by
      dsimp only [R_tot]; ring
    rw [hrew, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by linarith)]
    have h1 := log_five_evoBound_le N J_max hg hx hT hU one_pos
    rw [div_one, Real.log_one, mul_zero, add_zero] at h1
    have hJlogx : ((J_max : ℝ) + 1) * Real.log x ≤ A ^ 2 := by
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
      have hmul := mul_le_mul hAJ hAx hlogx_nn (by linarith only [hA])
      have hsq : A * A = A ^ 2 := (sq A).symm
      linarith only [hmul, hsq]
    linarith only [h1, hAM, hACc, hAN, hAT, hAg, hJlogx, hAgT, hAU, hA2, hA1_2]
  have hlogR_nn : 0 ≤ Real.log (5 * R_tot / 1 ^ 2) :=
    Real.log_nonneg (by rw [one_pow, div_one]; linarith only [hR_tot1])
  have hlog2δ : Real.log (2 / (1 * (δ / 4))) ≤ A + 3 := by
    rw [show 2 / (1 * (δ / 4)) = 8 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog8 : Real.log 8 ≤ 3 := by
      have h8 : (8 : ℝ) = 2 * 4 := by norm_num
      rw [h8, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [log_two_le_one, log_four_le_two]
    linarith only [hlog8, hAδ]
  have hb_bound : (b : ℝ) ≤ 9000 * A ^ 6 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 := by
    have hb1 := bits_le k hR_tot1 one_pos le_rfl (by positivity : 0 < δ / 4) (by linarith only [hδ1])
    have hprod : (k : ℝ) * Real.log (5 * R_tot / 1 ^ 2) ≤
        4250 * A ^ 6 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 := by
      have h := mul_le_mul hk_bound hlogR hlogR_nn (by positivity)
      have heq : 250 * A ^ 4 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 * (17 * A ^ 2) =
          4250 * A ^ 6 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 := by ring
      linarith only [h, heq]
    have h1_le : (1 : ℝ) ≤ A ^ 6 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hM1) hN1_sq
    have hA_le : A ≤ A ^ 6 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 := by
      calc A = A ^ 1 * 1 * 1 := by ring
        _ ≤ A ^ 6 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 :=
          mul_le_mul (mul_le_mul (pow_le_pow_right₀ hA (by norm_num)) hM1 zero_le_one (by positivity))
            hN1_sq zero_le_one (by positivity)
    linarith only [hb1, hprod, hlog2δ, h1_le, hA_le]
  exact ⟨z, k, b, hbit, hcomp, fun a ha ω => (hS_bd a ha ω).trans hR2b, herr, hk_bound, hb_bound⟩

end BitHelpers

/-! ## Part 3: Bit Complexity (`Arith.BitComputes` & `Arith.Computes`) for All Parts of Theorem 9 -/

section Theorem9Bits

variable {Ω : Type*}

/-- **Theorem 9(a) Bit Complexity (Factorized Thermal Quench):**
for a truncated bosonic Liouville space `ι` of dimension `N ≤ d_imp² * (K + 1)^(2 M)` with
`X = (1 + 1 / β) * (1 + t) / δ ≥ e`, `M ≤ C_M (log X)²`, `K + 1 ≤ exp(C_K log X)`,
and generator/time/stage bounds polynomial in `(X, Λ_imp, ℓ_d)`, there is a single
straight-line program with `b`-bit rounding computing `z` within `3 δ / 4` of `G_target`
(so every `2^{-b}`-rounded run has total error `≤ δ`), with all inputs bounded by `2^b`,
and both `k` and `b` bounded by `2^{O(log³ X)} · poly(Λ_imp, ℓ_d)`. -/
theorem theorem_nine_boson_quench_bits
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (l : List (Stage Ω ι)) (v w : Ω → ι → ℂ) (G_target : Ω → ℂ)
    (β t δ Λ_imp ℓ_d : ℝ)
    (C_M C_K g x T V U C_param : ℝ) (M K d_imp p_X p_Λ : ℕ)
    (_hβ : 0 < β) (_ht : 0 ≤ t) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hΛ : 0 ≤ Λ_imp) (hℓ : 0 ≤ ℓ_d) (hd : 1 ≤ d_imp)
    (hCM : 0 ≤ C_M) (hCK : 0 ≤ C_K) (hCp : 1 ≤ C_param)
    (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 1 ≤ V) (hU : 0 ≤ U)
    (hX : Real.exp 1 ≤ (1 + 1 / β) * (1 + t) / δ)
    (hδX : 1 / δ ≤ (1 + 1 / β) * (1 + t) / δ)
    (hM : (M : ℝ) ≤ C_M * (Real.log ((1 + 1 / β) * (1 + t) / δ)) ^ 2)
    (hK : ((K + 1 : ℕ) : ℝ) ≤ Real.exp (C_K * Real.log ((1 + 1 / β) * (1 + t) / δ)))
    (hN_le : (Fintype.card ι : ℝ) ≤ (d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M))
    (hl : ∀ ω, ∀ s ∈ l, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht_sum : ∀ ω, (l.map fun s => s.t ω).sum ≤ T)
    (hv : ∀ ω, ‖v ω‖ * ‖w ω‖ ≤ V) (hvU : ∀ ω, ‖v ω‖ ≤ U) (hwU : ∀ ω, ‖w ω‖ ≤ U)
    (hJ_le : (l.length : ℝ) ≤ C_param * ((1 + 1 / β) * (1 + t) / δ) ^ p_X)
    (hg_le : g ≤ C_param * (1 + Λ_imp + ℓ_d) ^ p_Λ * ((1 + 1 / β) * (1 + t) / δ) ^ p_X)
    (hT_le : T ≤ C_param * ((1 + 1 / β) * (1 + t) / δ) ^ p_X)
    (hx_le : x ≤ C_param * ((1 + 1 / β) * (1 + t) / δ) ^ p_X)
    (hV_le : V ≤ C_param * ((1 + 1 / β) * (1 + t) / δ) ^ p_X)
    (hU_le : U ≤ C_param * ((1 + 1 / β) * (1 + t) / δ) ^ p_X)
    (hmodel : ∀ ω, ‖v ω ⬝ᵥ (evo l ω *ᵥ w ω) - G_target ω‖ ≤ δ / 2) :
    let X : ℝ := (1 + 1 / β) * (1 + t) / δ
    let S : Set (Ω → ℂ) := vEnt v ∪ vEnt w ∪ {a | ∃ s ∈ l, a ∈ s.ent}
    let C_dim : ℝ := 2 * Real.log (d_imp : ℝ) + 2 * C_M * C_K
    let C_A : ℝ := C_dim + 2 * C_param ^ 2 + (p_X : ℝ) + 3
    let C_exp : ℝ := 2 * C_dim + 12 * (p_X : ℝ) + 6
    let C_pref : ℝ := 22000 * C_A ^ 6
    ∃ (z : Ω → ℂ) (k b : ℕ),
      BitComputes S {z} k b (δ / 4) ∧
      Computes S {z} k ∧
      (∀ a ∈ S, ∀ ω, ‖a ω‖ ≤ (2 : ℝ) ^ b) ∧
      (∀ ω, ‖z ω - G_target ω‖ ≤ 3 * δ / 4) ∧
      (k : ℝ) ≤ C_pref * Real.exp (C_exp * (Real.log X) ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) ∧
      (b : ℝ) ≤ C_pref * Real.exp (C_exp * (Real.log X) ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) ∧
      (b : ℝ) ≤ C_pref * (2 : ℝ) ^ ((C_exp / Real.log 2) * (Real.log X) ^ 3) *
        (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
  intro X S C_dim C_A C_exp C_pref
  set N := Fintype.card ι
  set L := Real.log X
  set P_Λ := (1 + Λ_imp + ℓ_d) ^ p_Λ
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hX_ge1 : 1 ≤ X := le_trans (by rw [Real.one_le_exp_iff]; norm_num) hX
  have hL_ge1 : 1 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 1) hX; rwa [Real.log_exp] at h
  have hL3_ge1 : 1 ≤ L ^ 3 := one_le_pow₀ hL_ge1
  have hL_le_L3 : L ≤ L ^ 3 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL_ge1 (by norm_num)
  have hPΛ_ge1 : 1 ≤ P_Λ := one_le_pow₀ (by linarith only [hΛ, hℓ])
  have hd_pos : (0 : ℝ) < (d_imp : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d_imp : ℝ) := by exact_mod_cast hd
  have hCdim_nn : 0 ≤ C_dim := by
    dsimp only [C_dim]; have := Real.log_nonneg hd_ge1; positivity
  -- Dimension bound N ≤ exp(C_dim * L^3)
  have hbath : ((K + 1 : ℕ) : ℝ) ^ M ≤ Real.exp (C_M * C_K * L ^ 3) :=
    bosonic_hilbert_dim_quasipoly X C_M C_K M K hX_ge1 hCK hM hK
  have hbath2 : ((K + 1 : ℕ) : ℝ) ^ (2 * M) ≤ Real.exp (2 * C_M * C_K * L ^ 3) := by
    rw [mul_comm, pow_mul]
    refine (pow_le_pow_left₀ (by positivity) hbath 2).trans (le_of_eq ?_)
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hd2 : (d_imp : ℝ) ^ 2 ≤ Real.exp (2 * Real.log (d_imp : ℝ) * L ^ 3) := by
    have hsq : (d_imp : ℝ) ^ 2 = Real.exp (2 * Real.log (d_imp : ℝ)) := by
      rw [show (2 : ℝ) * Real.log (d_imp : ℝ) = ((2 : ℕ) : ℝ) * Real.log (d_imp : ℝ) by norm_num,
        Real.exp_natCast_mul, Real.exp_log hd_pos]
    rw [hsq]
    have hlogd : 0 ≤ Real.log (d_imp : ℝ) := Real.log_nonneg hd_ge1
    exact Real.exp_le_exp.mpr (le_mul_of_one_le_right (by linarith only [hlogd]) hL3_ge1)
  have hN_exp : (N : ℝ) ≤ Real.exp (C_dim * L ^ 3) := by
    refine hN_le.trans ((mul_le_mul hd2 hbath2 (by positivity) (by positivity)).trans (le_of_eq ?_))
    rw [← Real.exp_add]; congr 1; dsimp only [C_dim]; ring
  have hN1_exp : (N : ℝ) + 1 ≤ 2 * Real.exp (C_dim * L ^ 3) := by
    have h1 : 1 ≤ Real.exp (C_dim * L ^ 3) := Real.one_le_exp (by positivity)
    linarith only [hN_exp, h1]
  -- Choose scale parameter A = C_A * P_Λ * exp((2 * p_X + 1) * L^3)
  set A : ℝ := C_A * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3)
  have hCp_le_Cp2 : C_param ≤ C_param ^ 2 := by nlinarith only [hCp]
  have h1_le_Cp2 : 1 ≤ C_param ^ 2 := one_le_pow₀ hCp
  have hpX_nn : (0 : ℝ) ≤ (p_X : ℝ) := Nat.cast_nonneg p_X
  have hCA_ge1 : 1 ≤ C_A := by dsimp only [C_A]; linarith only [hCdim_nn, h1_le_Cp2, hpX_nn]
  have hEA_ge1 : 1 ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := Real.one_le_exp (by positivity)
  have hCAP_ge1 : 1 ≤ C_A * P_Λ := one_le_mul_of_one_le_of_one_le hCA_ge1 hPΛ_ge1
  have hA_ge1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hCAP_ge1 hEA_ge1
  have hL3_le_EA : L ^ 3 ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
    refine (log_cube_le_exp X).trans (Real.exp_le_exp.mpr ?_)
    change L ^ 3 ≤ (2 * (p_X : ℝ) + 1) * L ^ 3
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hpX_nn])
  have hL_le_EA : L ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := hL_le_L3.trans hL3_le_EA
  have hXp_le_EA : X ^ p_X ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
    refine (pow_le_exp_log_cube hX p_X).trans (Real.exp_le_exp.mpr ?_)
    change (p_X : ℝ) * L ^ 3 ≤ (2 * (p_X : ℝ) + 1) * L ^ 3
    exact mul_le_mul_of_nonneg_right (by linarith only [hpX_nn]) (by positivity)
  have hX2p_le_EA : X ^ (2 * p_X) ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
    have h1 := pow_le_exp_log_cube hX (2 * p_X); push_cast at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    change (2 * (p_X : ℝ)) * L ^ 3 ≤ (2 * (p_X : ℝ) + 1) * L ^ 3
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlog_CpXp : Real.log (C_param * X ^ p_X) ≤ C_param + (p_X : ℝ) * L := by
    rw [Real.log_mul (by linarith only [hCp]) (by positivity), Real.log_pow]
    linarith only [poly_log_le_self hCp]
  have hAN : Real.log ((N : ℝ) + 1) ≤ A := by
    have h1 := Real.log_le_log (by positivity) hN1_exp
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
    have h2 : Real.log ((N : ℝ) + 1) ≤ (C_dim + 1) * L ^ 3 := by
      have : (C_dim + 1) * L ^ 3 = C_dim * L ^ 3 + L ^ 3 := by ring
      linarith only [h1, log_two_le_one, hL3_ge1, this]
    have h3 : C_dim + 1 ≤ C_A * P_Λ := by
      have hc : C_dim + 1 ≤ C_A := by dsimp only [C_A]; linarith only [h1_le_Cp2, hpX_nn]
      exact hc.trans (le_mul_of_one_le_right (by linarith only [hCdim_nn, hc]) hPΛ_ge1)
    exact h2.trans (mul_le_mul h3 hL3_le_EA (by positivity) (by positivity))
  have hAJ : (l.length : ℝ) + 1 ≤ A := by
    have h2 := hJ_le.trans (mul_le_mul_of_nonneg_left hXp_le_EA (by linarith only [hCp]))
    have h1c : 1 ≤ C_param * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
      one_le_mul_of_one_le_of_one_le hCp hEA_ge1
    have h1 : (l.length : ℝ) + 1 ≤ 2 * C_param * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
      linarith only [h2, h1c]
    have h3 : 2 * C_param ≤ C_A * P_Λ := by
      have hc : 2 * C_param ≤ C_A := by dsimp only [C_A]; linarith only [hCdim_nn, hCp_le_Cp2, hpX_nn]
      exact hc.trans (le_mul_of_one_le_right (by linarith only [hCA_ge1]) hPΛ_ge1)
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hAgT : g * T ≤ A := by
    have h1 : g * T ≤ C_param ^ 2 * P_Λ * X ^ (2 * p_X) := by
      calc g * T ≤ (C_param * P_Λ * X ^ p_X) * (C_param * X ^ p_X) :=
            mul_le_mul hg_le hT_le hT (by positivity)
        _ = C_param ^ 2 * P_Λ * (X ^ p_X * X ^ p_X) := by ring
        _ = C_param ^ 2 * P_Λ * X ^ (2 * p_X) := by rw [← pow_add, two_mul]
    have h2 : C_param ^ 2 * P_Λ ≤ C_A * P_Λ := by
      have : C_param ^ 2 ≤ C_A := by dsimp only [C_A]; linarith only [hCdim_nn, h1_le_Cp2, hpX_nn]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact h1.trans (mul_le_mul h2 hX2p_le_EA (by positivity) (by positivity))
  have hlin_le_A : 1 + C_param + (p_X : ℝ) * L ≤ A := by
    have hpL : (p_X : ℝ) * L ≤ (p_X : ℝ) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
      mul_le_mul_of_nonneg_left hL_le_EA hpX_nn
    have h1c : 1 + C_param ≤ (1 + C_param) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
      le_mul_of_one_le_right (by linarith only [hCp]) hEA_ge1
    have h1 : 1 + C_param + (p_X : ℝ) * L ≤
        (1 + C_param + (p_X : ℝ)) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
      have heq : (1 + C_param + (p_X : ℝ)) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) =
          (1 + C_param) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) +
          (p_X : ℝ) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by ring
      linarith only [hpL, h1c, heq]
    have h2 : 1 + C_param + (p_X : ℝ) ≤ C_A * P_Λ := by
      have hc : 1 + C_param + (p_X : ℝ) ≤ C_A := by
        dsimp only [C_A]; linarith only [hCdim_nn, hCp_le_Cp2, h1_le_Cp2]
      exact hc.trans (le_mul_of_one_le_right (by linarith only [hCA_ge1]) hPΛ_ge1)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hAx : Real.log x ≤ A :=
    ((Real.log_le_log (by linarith only [hx]) hx_le).trans hlog_CpXp).trans (by linarith only [hlin_le_A])
  have hAV : Real.log V ≤ A :=
    ((Real.log_le_log (by linarith only [hV]) hV_le).trans hlog_CpXp).trans (by linarith only [hlin_le_A])
  have hCpXp_ge1 : 1 ≤ C_param * X ^ p_X := one_le_mul_of_one_le_of_one_le hCp (one_le_pow₀ hX_ge1)
  have hAT : Real.log (1 + T) ≤ A := by
    have hle : 1 + T ≤ 2 * (C_param * X ^ p_X) := by linarith only [hT_le, hCpXp_ge1]
    have hl1 := Real.log_le_log (by linarith only [hT]) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at hl1
    linarith only [hl1, log_two_le_one, hlog_CpXp, hlin_le_A]
  have hAU : Real.log (1 + U) ≤ A := by
    have hle : 1 + U ≤ 2 * (C_param * X ^ p_X) := by linarith only [hU_le, hCpXp_ge1]
    have hl1 := Real.log_le_log (by linarith only [hU]) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at hl1
    linarith only [hl1, log_two_le_one, hlog_CpXp, hlin_le_A]
  have hAg : Real.log (1 + g) ≤ A := by
    have hP_CpXp : 1 ≤ P_Λ * (C_param * X ^ p_X) := one_le_mul_of_one_le_of_one_le hPΛ_ge1 hCpXp_ge1
    have hle : 1 + g ≤ 2 * P_Λ * (C_param * X ^ p_X) := by
      have heq : C_param * P_Λ * X ^ p_X = P_Λ * (C_param * X ^ p_X) := by ring
      linarith only [hg_le, heq, hP_CpXp]
    have hl1 := Real.log_le_log (by linarith only [hg]) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)] at hl1
    have hlogP : Real.log P_Λ ≤ P_Λ := poly_log_le_self hPΛ_ge1
    have h1 : 1 + P_Λ + C_param + (p_X : ℝ) * L ≤ A := by
      have hPE : 1 ≤ P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
        one_le_mul_of_one_le_of_one_le hPΛ_ge1 hEA_ge1
      have hpL : (p_X : ℝ) * L ≤ (p_X : ℝ) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
        calc (p_X : ℝ) * L ≤ (p_X : ℝ) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
              mul_le_mul_of_nonneg_left hL_le_EA hpX_nn
          _ ≤ (p_X : ℝ) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) * P_Λ :=
              le_mul_of_one_le_right (by positivity) hPΛ_ge1
          _ = (p_X : ℝ) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by ring
      have hP : P_Λ ≤ P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
        le_mul_of_one_le_right (by positivity) hEA_ge1
      have h1P : 1 + C_param ≤ (1 + C_param) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right (by linarith only [hCp]) hPE
      have heq : (2 + C_param + (p_X : ℝ)) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) =
          P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) +
          (1 + C_param) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) +
          (p_X : ℝ) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by ring
      have hfac : 1 + P_Λ + C_param + (p_X : ℝ) * L ≤
          (2 + C_param + (p_X : ℝ)) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
        linarith only [hpL, hP, h1P, heq]
      have hC : 2 + C_param + (p_X : ℝ) ≤ C_A := by
        dsimp only [C_A]; linarith only [hCdim_nn, hCp_le_Cp2, h1_le_Cp2]
      exact hfac.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))
    linarith only [hl1, log_two_le_one, hlogP, hlog_CpXp, h1]
  have hAδ : Real.log (1 / δ) ≤ A := by
    have h1 : Real.log (1 / δ) ≤ L := Real.log_le_log (by positivity) hδX
    have h2 : L ≤ C_A * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
      hL_le_EA.trans (le_mul_of_one_le_left (by positivity) hCAP_ge1)
    exact h1.trans h2
  obtain ⟨z, k, b, hbit, hcomp, hin_bd, herr_evo, hk_le, hb_le⟩ :=
    bits_evo_of_scale l v w hg hx hT hV hU hδ0 hδ1 hA_ge1 hl ht_sum hv hvU hwU
      hAN hAJ hAgT hAx hAV hAT hAg hAU hAδ
  -- Combine A^6 * (N + 1)^2 into C_pref * exp(C_exp * L^3) * (1 + Λ_imp + ℓ_d)^(6 * p_Λ)
  have hN1_sq : ((N : ℝ) + 1) ^ 2 ≤ 4 * Real.exp ((2 * C_dim) * L ^ 3) := by
    refine (pow_le_pow_left₀ (by positivity) hN1_exp 2).trans (le_of_eq ?_)
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sq (Real.exp _), ← Real.exp_add]
    congr 2; ring
  have hA6 : A ^ 6 = C_A ^ 6 * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) *
      Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) := by
    dsimp only [A, P_Λ]
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm p_Λ 6, ← Real.exp_natCast_mul]
    congr 2; push_cast; ring
  have hA6N : A ^ 6 * ((N : ℝ) + 1) ^ 2 ≤
      4 * C_A ^ 6 * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
    rw [hA6]
    have hstep : C_A ^ 6 * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) * Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) *
        ((N : ℝ) + 1) ^ 2 ≤
        C_A ^ 6 * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) * Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) *
        (4 * Real.exp ((2 * C_dim) * L ^ 3)) :=
      mul_le_mul_of_nonneg_left hN1_sq (by positivity)
    refine hstep.trans (le_of_eq ?_)
    have hexp_eq : (12 * (p_X : ℝ) + 6) * L ^ 3 + (2 * C_dim) * L ^ 3 = C_exp * L ^ 3 := by
      dsimp only [C_exp]; ring
    have hrearr : ∀ (a b c d e : ℝ),
        a * b * c * (d * e) = d * a * (c * e) * b := fun a b c d e => by ring
    calc C_A ^ 6 * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) * Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) *
          (4 * Real.exp ((2 * C_dim) * L ^ 3))
        = 4 * C_A ^ 6 * (Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) *
            Real.exp ((2 * C_dim) * L ^ 3)) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := hrearr _ _ _ _ _
      _ = 4 * C_A ^ 6 * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
          rw [← Real.exp_add, hexp_eq]
  have hA4_le_A6 : A ^ 4 ≤ A ^ 6 := pow_le_pow_right₀ hA_ge1 (by norm_num)
  have hk_final : (k : ℝ) ≤ C_pref * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
    have h1 : A ^ 4 * ((N : ℝ) + 1) ^ 2 ≤ A ^ 6 * ((N : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hA4_le_A6 (sq_nonneg _)
    have h45 : (180 : ℝ) * (A ^ 4 * ((N : ℝ) + 1) ^ 2) ≤ 5500 * (A ^ 6 * ((N : ℝ) + 1) ^ 2) :=
      mul_le_mul (by norm_num) h1 (by positivity) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hA6N (by norm_num : (0 : ℝ) ≤ 5500)
    have heq : 5500 * (4 * C_A ^ 6 * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ)) =
        C_pref * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
      dsimp only [C_pref]
      have hnum : (5500 : ℝ) * 4 = 22000 := by norm_num
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hnum]
    rw [mul_assoc] at hk_le
    exact (hk_le.trans (h45.trans h2)).trans (le_of_eq heq)
  have hb_final : (b : ℝ) ≤ C_pref * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
    have h2 := mul_le_mul_of_nonneg_left hA6N (by norm_num : (0 : ℝ) ≤ 5500)
    have heq : 5500 * (4 * C_A ^ 6 * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ)) =
        C_pref * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
      dsimp only [C_pref]
      have hnum : (5500 : ℝ) * 4 = 22000 := by norm_num
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hnum]
    rw [mul_assoc] at hb_le
    exact (hb_le.trans h2).trans (le_of_eq heq)
  have hb_base2 : (b : ℝ) ≤ C_pref * (2 : ℝ) ^ ((C_exp / Real.log 2) * L ^ 3) *
      (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
    rw [show (C_exp / Real.log 2) * L ^ 3 = (C_exp * L ^ 3) / Real.log 2 by ring,
      ← exp_eq_two_rpow]
    exact hb_final
  have herr_tot : ∀ ω, ‖z ω - G_target ω‖ ≤ 3 * δ / 4 := by
    intro ω
    have htri : ‖z ω - G_target ω‖ ≤
        ‖z ω - v ω ⬝ᵥ (evo l ω *ᵥ w ω)‖ + ‖v ω ⬝ᵥ (evo l ω *ᵥ w ω) - G_target ω‖ := by
      have := norm_add_le (z ω - v ω ⬝ᵥ (evo l ω *ᵥ w ω)) (v ω ⬝ᵥ (evo l ω *ᵥ w ω) - G_target ω)
      rwa [sub_add_sub_cancel] at this
    linarith only [htri, herr_evo ω, hmodel ω]
  exact ⟨z, k, b, hbit, hcomp, hin_bd, herr_tot, hk_final, hb_final, hb_base2⟩

/-- **Theorem 9(b) Bit Complexity (Static / Imaginary-Time Correlators):**
for a truncated static Hilbert space `ι` of dimension `N ≤ d_imp * ∏ m, (K m + 1)` with
`X_eq ≥ e`, `M ≤ C_M (log X_eq)²`, `K m + 1 ≤ X_eq^{C_K}`, and partition-function denominator
lower bound `‖Z_trunc ω‖ ≥ 2 * μ_Z` (`log(1 / min 1 μ_Z) ≤ C_Z * X_eq^{p_X}`),
a single straight-line program with `b`-bit rounding computes `z` within `3 δ / 4` of `G_target`
(so every `2^{-b}`-rounded run has total error `≤ δ`), with all inputs bounded by `2^b`,
and both `k` and `b` bounded by `2^{O(log³ X_eq)}`. -/
theorem theorem_nine_boson_static_bits
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (l_N l_Z : List (Stage Ω ι)) (v_N w_N v_Z w_Z : Ω → ι → ℂ) (G_target : Ω → ℂ)
    (δ X_eq : ℝ) (M d_imp : ℕ) (K : Fin M → ℕ)
    (C_M C_K g x T V U μ_Z B_G C_param : ℝ) (p_X : ℕ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : Real.exp 1 ≤ X_eq) (hδX : 1 / δ ≤ X_eq)
    (hd : 1 ≤ d_imp) (hCM : 0 ≤ C_M) (hCK : 0 ≤ C_K) (hCp : 1 ≤ C_param)
    (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 1 ≤ V) (hU : 0 ≤ U)
    (hμ_Z : 0 < μ_Z) (hBG : 0 ≤ B_G)
    (hM : (M : ℝ) ≤ C_M * (Real.log X_eq) ^ 2)
    (hK : ∀ m : Fin M, ((K m + 1 : ℕ) : ℝ) ≤ X_eq ^ C_K)
    (hN_le : (Fintype.card ι : ℝ) ≤ (d_imp : ℝ) * (∏ m : Fin M, ((K m + 1 : ℕ) : ℝ)))
    (hl_N : ∀ ω, ∀ s ∈ l_N, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht_N : ∀ ω, (l_N.map fun s => s.t ω).sum ≤ T)
    (hv_N : ∀ ω, ‖v_N ω‖ * ‖w_N ω‖ ≤ V) (hvU_N : ∀ ω, ‖v_N ω‖ ≤ U) (hwU_N : ∀ ω, ‖w_N ω‖ ≤ U)
    (hl_Z : ∀ ω, ∀ s ∈ l_Z, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht_Z : ∀ ω, (l_Z.map fun s => s.t ω).sum ≤ T)
    (hv_Z : ∀ ω, ‖v_Z ω‖ * ‖w_Z ω‖ ≤ V) (hvU_Z : ∀ ω, ‖v_Z ω‖ ≤ U) (hwU_Z : ∀ ω, ‖w_Z ω‖ ≤ U)
    (hZ_low : ∀ ω, 2 * μ_Z ≤ ‖v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω)‖)
    (hG_bd : ∀ ω, ‖(v_N ω ⬝ᵥ (evo l_N ω *ᵥ w_N ω)) / (v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω))‖ ≤ B_G)
    (hJN_le : (l_N.length : ℝ) ≤ C_param * X_eq ^ p_X)
    (hJZ_le : (l_Z.length : ℝ) ≤ C_param * X_eq ^ p_X)
    (hg_le : g ≤ C_param * X_eq ^ p_X) (hT_le : T ≤ C_param * X_eq ^ p_X)
    (hx_le : x ≤ C_param * X_eq ^ p_X) (hV_le : V ≤ C_param * X_eq ^ p_X)
    (hU_le : U ≤ C_param * X_eq ^ p_X)
    (hμ_log : Real.log (1 / min 1 μ_Z) ≤ C_param * X_eq ^ p_X)
    (hBG_le : B_G ≤ C_param * X_eq ^ p_X)
    (hmodel : ∀ ω, ‖(v_N ω ⬝ᵥ (evo l_N ω *ᵥ w_N ω)) /
      (v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω)) - G_target ω‖ ≤ δ / 2) :
    let S_N := vEnt v_N ∪ vEnt w_N ∪ {a | ∃ s ∈ l_N, a ∈ s.ent}
    let S_Z := vEnt v_Z ∪ vEnt w_Z ∪ {a | ∃ s ∈ l_Z, a ∈ s.ent}
    let C_dim : ℝ := Real.log (d_imp : ℝ) + C_M * C_K
    let C_A : ℝ := C_dim + 2 * C_param ^ 2 + (p_X : ℝ) + 3
    let C_exp : ℝ := 2 * C_dim + 12 * (p_X : ℝ) + 6
    let C_pref : ℝ := 68000 * C_A ^ 6
    ∃ (z : Ω → ℂ) (k b : ℕ),
      BitComputes (S_N ∪ S_Z) {z} k b (δ / 4) ∧
      Computes (S_N ∪ S_Z) {z} k ∧
      (∀ a ∈ S_N ∪ S_Z, ∀ ω, ‖a ω‖ ≤ (2 : ℝ) ^ b) ∧
      (∀ ω, ‖z ω - G_target ω‖ ≤ 3 * δ / 4) ∧
      (k : ℝ) ≤ C_pref * Real.exp (C_exp * (Real.log X_eq) ^ 3) ∧
      (b : ℝ) ≤ C_pref * Real.exp (C_exp * (Real.log X_eq) ^ 3) ∧
      (b : ℝ) ≤ C_pref * (2 : ℝ) ^ ((C_exp / Real.log 2) * (Real.log X_eq) ^ 3) := by
  intro S_N S_Z C_dim C_A C_exp C_pref
  set N := Fintype.card ι
  set L := Real.log X_eq
  have hX_pos : 0 < X_eq := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hX_ge1 : 1 ≤ X_eq := le_trans (by rw [Real.one_le_exp_iff]; norm_num) hX
  have hL_ge1 : 1 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 1) hX; rwa [Real.log_exp] at h
  have hL3_ge1 : 1 ≤ L ^ 3 := one_le_pow₀ hL_ge1
  have hL_le_L3 : L ≤ L ^ 3 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL_ge1 (by norm_num)
  have hd_ge1 : (1 : ℝ) ≤ (d_imp : ℝ) := by exact_mod_cast hd
  have hCdim_nn : 0 ≤ C_dim := by
    dsimp only [C_dim]; have := Real.log_nonneg hd_ge1; positivity
  have hN_exp : (N : ℝ) ≤ Real.exp (C_dim * L ^ 3) :=
    hN_le.trans (boson_static_dim_quasipoly X_eq C_M C_K M d_imp K hX hCK hd hM hK)
  have hN1_exp : (N : ℝ) + 1 ≤ 2 * Real.exp (C_dim * L ^ 3) := by
    have h1 : 1 ≤ Real.exp (C_dim * L ^ 3) := Real.one_le_exp (by positivity)
    linarith only [hN_exp, h1]
  set A : ℝ := C_A * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3)
  have hCp_le_Cp2 : C_param ≤ C_param ^ 2 := by nlinarith only [hCp]
  have h1_le_Cp2 : 1 ≤ C_param ^ 2 := one_le_pow₀ hCp
  have hpX_nn : (0 : ℝ) ≤ (p_X : ℝ) := Nat.cast_nonneg p_X
  have hCA_ge1 : 1 ≤ C_A := by dsimp only [C_A]; linarith only [hCdim_nn, h1_le_Cp2, hpX_nn]
  have hEA_ge1 : 1 ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := Real.one_le_exp (by positivity)
  have hA_ge1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hCA_ge1 hEA_ge1
  have hL3_le_EA : L ^ 3 ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
    refine (log_cube_le_exp X_eq).trans (Real.exp_le_exp.mpr ?_)
    change L ^ 3 ≤ (2 * (p_X : ℝ) + 1) * L ^ 3
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hpX_nn])
  have hL_le_EA : L ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := hL_le_L3.trans hL3_le_EA
  have hXp_le_EA : X_eq ^ p_X ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
    refine (pow_le_exp_log_cube hX p_X).trans (Real.exp_le_exp.mpr ?_)
    change (p_X : ℝ) * L ^ 3 ≤ (2 * (p_X : ℝ) + 1) * L ^ 3
    exact mul_le_mul_of_nonneg_right (by linarith only [hpX_nn]) (by positivity)
  have hX2p_le_EA : X_eq ^ (2 * p_X) ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
    have h1 := pow_le_exp_log_cube hX (2 * p_X); push_cast at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    change (2 * (p_X : ℝ)) * L ^ 3 ≤ (2 * (p_X : ℝ) + 1) * L ^ 3
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlog_CpXp : Real.log (C_param * X_eq ^ p_X) ≤ C_param + (p_X : ℝ) * L := by
    rw [Real.log_mul (by linarith only [hCp]) (by positivity), Real.log_pow]
    linarith only [poly_log_le_self hCp]
  have hAN : Real.log ((N : ℝ) + 1) ≤ A := by
    have h1 := Real.log_le_log (by positivity) hN1_exp
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
    have h2 : Real.log ((N : ℝ) + 1) ≤ (C_dim + 1) * L ^ 3 := by
      have : (C_dim + 1) * L ^ 3 = C_dim * L ^ 3 + L ^ 3 := by ring
      linarith only [h1, log_two_le_one, hL3_ge1, this]
    have h3 : C_dim + 1 ≤ C_A := by dsimp only [C_A]; linarith only [h1_le_Cp2, hpX_nn]
    exact h2.trans (mul_le_mul h3 hL3_le_EA (by positivity) (by positivity))
  have hAJ : ((max l_N.length l_Z.length : ℕ) : ℝ) + 1 ≤ A := by
    have hmax : ((max l_N.length l_Z.length : ℕ) : ℝ) ≤ C_param * X_eq ^ p_X := by
      rw [Nat.cast_max]; exact max_le hJN_le hJZ_le
    have h2 := hmax.trans (mul_le_mul_of_nonneg_left hXp_le_EA (by linarith only [hCp]))
    have h1c : 1 ≤ C_param * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
      one_le_mul_of_one_le_of_one_le hCp hEA_ge1
    have h1 : ((max l_N.length l_Z.length : ℕ) : ℝ) + 1 ≤
        2 * C_param * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by linarith only [h2, h1c]
    have h3 : 2 * C_param ≤ C_A := by dsimp only [C_A]; linarith only [hCdim_nn, hCp_le_Cp2, hpX_nn]
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hAgT : g * T ≤ A := by
    have h1 : g * T ≤ C_param ^ 2 * X_eq ^ (2 * p_X) := by
      calc g * T ≤ (C_param * X_eq ^ p_X) * (C_param * X_eq ^ p_X) :=
            mul_le_mul hg_le hT_le hT (by positivity)
        _ = C_param ^ 2 * (X_eq ^ p_X * X_eq ^ p_X) := by ring
        _ = C_param ^ 2 * X_eq ^ (2 * p_X) := by rw [← pow_add, two_mul]
    have h2 : C_param ^ 2 ≤ C_A := by dsimp only [C_A]; linarith only [hCdim_nn, h1_le_Cp2, hpX_nn]
    exact h1.trans (mul_le_mul h2 hX2p_le_EA (by positivity) (by positivity))
  have hlin_le_A : 1 + C_param + (p_X : ℝ) * L ≤ A := by
    have hpL : (p_X : ℝ) * L ≤ (p_X : ℝ) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
      mul_le_mul_of_nonneg_left hL_le_EA hpX_nn
    have h1c : 1 + C_param ≤ (1 + C_param) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
      le_mul_of_one_le_right (by linarith only [hCp]) hEA_ge1
    have heq : (1 + C_param + (p_X : ℝ)) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) =
        (1 + C_param) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) +
        (p_X : ℝ) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by ring
    have h1 : 1 + C_param + (p_X : ℝ) * L ≤
        (1 + C_param + (p_X : ℝ)) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
      linarith only [hpL, h1c, heq]
    have h2 : 1 + C_param + (p_X : ℝ) ≤ C_A := by
      dsimp only [C_A]; linarith only [hCdim_nn, hCp_le_Cp2, h1_le_Cp2]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hCpXp_ge1 : 1 ≤ C_param * X_eq ^ p_X := one_le_mul_of_one_le_of_one_le hCp (one_le_pow₀ hX_ge1)
  have hlog1_le_A : ∀ y : ℝ, 0 ≤ y → y ≤ C_param * X_eq ^ p_X → Real.log (1 + y) ≤ A := by
    intro y hy hy_le
    have hle : 1 + y ≤ 2 * (C_param * X_eq ^ p_X) := by linarith only [hy_le, hCpXp_ge1]
    have hl1 := Real.log_le_log (by linarith only [hy]) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at hl1
    linarith only [hl1, log_two_le_one, hlog_CpXp, hlin_le_A]
  have hAx : Real.log x ≤ A :=
    ((Real.log_le_log (by linarith only [hx]) hx_le).trans hlog_CpXp).trans (by linarith only [hlin_le_A])
  have hAV : Real.log V ≤ A :=
    ((Real.log_le_log (by linarith only [hV]) hV_le).trans hlog_CpXp).trans (by linarith only [hlin_le_A])
  have hAT : Real.log (1 + T) ≤ A := hlog1_le_A T hT hT_le
  have hAg : Real.log (1 + g) ≤ A := hlog1_le_A g hg hg_le
  have hAU : Real.log (1 + U) ≤ A := hlog1_le_A U hU hU_le
  have hABG : Real.log (1 + B_G) ≤ A := hlog1_le_A B_G hBG hBG_le
  have hAδ : Real.log (1 / δ) ≤ A := by
    have h1 : Real.log (1 / δ) ≤ L := Real.log_le_log (by positivity) hδX
    exact h1.trans (hL_le_EA.trans (le_mul_of_one_le_left (by positivity) hCA_ge1))
  have hAμ : Real.log (1 / min 1 μ_Z) ≤ A := by
    have hC : C_param ≤ C_A := by dsimp only [C_A]; linarith only [hCdim_nn, hCp, hCp_le_Cp2, hpX_nn]
    exact hμ_log.trans (mul_le_mul hC hXp_le_EA (by positivity) (by positivity))
  obtain ⟨z, k, b, hbit, hcomp, hin_bd, herr_div, hk_le, hb_le⟩ :=
    bits_evo_div_of_scale l_N l_Z v_N w_N v_Z w_Z hg hx hT hV hU hμ_Z hBG hδ0 hδ1 hA_ge1
      hl_N ht_N hv_N hvU_N hwU_N hl_Z ht_Z hv_Z hvU_Z hwU_Z hZ_low hG_bd
      hAN hAJ hAgT hAx hAV hAT hAg hAU hAδ hAμ hABG
  have hN1_sq : ((N : ℝ) + 1) ^ 2 ≤ 4 * Real.exp ((2 * C_dim) * L ^ 3) := by
    refine (pow_le_pow_left₀ (by positivity) hN1_exp 2).trans (le_of_eq ?_)
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sq (Real.exp _), ← Real.exp_add]
    congr 2; ring
  have hA6 : A ^ 6 = C_A ^ 6 * Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) := by
    dsimp only [A]
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2; push_cast; ring
  have hA6N : A ^ 6 * ((N : ℝ) + 1) ^ 2 ≤ 4 * C_A ^ 6 * Real.exp (C_exp * L ^ 3) := by
    rw [hA6]
    calc C_A ^ 6 * Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) * ((N : ℝ) + 1) ^ 2
        ≤ C_A ^ 6 * Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) * (4 * Real.exp ((2 * C_dim) * L ^ 3)) := by
          gcongr
      _ = 4 * C_A ^ 6 * (Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) *
            Real.exp ((2 * C_dim) * L ^ 3)) := by ring
      _ = 4 * C_A ^ 6 * Real.exp (C_exp * L ^ 3) := by
          rw [← Real.exp_add]; congr 2; dsimp only [C_exp]; ring
  have hA4_le_A6 : A ^ 4 ≤ A ^ 6 := pow_le_pow_right₀ hA_ge1 (by norm_num)
  have hk_final : (k : ℝ) ≤ C_pref * Real.exp (C_exp * L ^ 3) := by
    have h1 : A ^ 4 * ((N : ℝ) + 1) ^ 2 ≤ A ^ 6 * ((N : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hA4_le_A6 (sq_nonneg _)
    have hnn : 0 ≤ A ^ 6 * ((N : ℝ) + 1) ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hA6N (by norm_num : (0 : ℝ) ≤ 17000)
    have heq : 17000 * (4 * C_A ^ 6 * Real.exp (C_exp * L ^ 3)) =
        C_pref * Real.exp (C_exp * L ^ 3) := by dsimp only [C_pref]; ring
    linarith only [hk_le, h1, hnn, h2, heq]
  have hb_final : (b : ℝ) ≤ C_pref * Real.exp (C_exp * L ^ 3) := by
    have h2 := mul_le_mul_of_nonneg_left hA6N (by norm_num : (0 : ℝ) ≤ 17000)
    have heq : 17000 * (4 * C_A ^ 6 * Real.exp (C_exp * L ^ 3)) =
        C_pref * Real.exp (C_exp * L ^ 3) := by dsimp only [C_pref]; ring
    linarith only [hb_le, h2, heq]
  have hb_base2 : (b : ℝ) ≤ C_pref * (2 : ℝ) ^ ((C_exp / Real.log 2) * L ^ 3) := by
    rw [show (C_exp / Real.log 2) * L ^ 3 = (C_exp * L ^ 3) / Real.log 2 by ring,
      ← exp_eq_two_rpow]
    exact hb_final
  have herr_tot : ∀ ω, ‖z ω - G_target ω‖ ≤ 3 * δ / 4 := by
    intro ω
    set r := (v_N ω ⬝ᵥ (evo l_N ω *ᵥ w_N ω)) / (v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω))
    have htri : ‖z ω - G_target ω‖ ≤ ‖z ω - r‖ + ‖r - G_target ω‖ := by
      have := norm_add_le (z ω - r) (r - G_target ω)
      rwa [sub_add_sub_cancel] at this
    linarith only [htri, herr_div ω, hmodel ω]
  exact ⟨z, k, b, hbit, hcomp, hin_bd, herr_tot, hk_final, hb_final, hb_base2⟩

/-- **Theorem 9(c) Bit Complexity (Correlated Ohmic / Super-Ohmic Real-Time Dynamics):**
for the truncated multi-index correlated expansion over `ι_mix` (`|ι_mix| ≤ 2 (M_mix + 1)^{n_*} 2^{n_*}`)
and truncated bosonic Liouville space `ι` (`|ι| ≤ d_imp² (K + 1)^{2 M}`) with `X ≥ e`,
`M, M_mix ≤ C_M (log X)²`, `n_* ≤ C_n log X`, `K + 1 ≤ X^{C_K}`,
a single straight-line program with `b`-bit rounding computes `z` within `3 δ / 4` of `G_target`
(so every `2^{-b}`-rounded run has total error `≤ δ`), with all inputs bounded by `2^b`,
and both `k` and `b` bounded by `2^{O(log³ X)} · poly(Λ_imp, ℓ_d)`. -/
theorem theorem_nine_boson_correlated_bits
    {ι ι_mix : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ι_mix]
    (c : ι_mix → Ω → ℂ) (l : ι_mix → List (Stage Ω ι)) (v w : ι_mix → Ω → ι → ℂ)
    (G_target : Ω → ℂ)
    (δ Λ_imp ℓ_d X : ℝ) (M M_mix n_star d_imp K J_max : ℕ)
    (C_M C_n C_K g x T V U C_coeff C_param : ℝ) (p_X p_Λ : ℕ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hΛ : 0 ≤ Λ_imp) (hℓ : 0 ≤ ℓ_d)
    (hX : Real.exp 1 ≤ X) (hδX : 1 / δ ≤ X) (hd : 1 ≤ d_imp)
    (hCM : 0 ≤ C_M) (hCn : 0 ≤ C_n) (hCK : 0 ≤ C_K) (hCp : 1 ≤ C_param)
    (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 1 ≤ V) (hU : 0 ≤ U) (hCc : 1 ≤ C_coeff)
    (hM : (M : ℝ) ≤ C_M * (Real.log X) ^ 2)
    (hM_mix : (M_mix : ℝ) ≤ C_M * (Real.log X) ^ 2)
    (hn_star : (n_star : ℝ) ≤ C_n * Real.log X)
    (hK : ((K + 1 : ℕ) : ℝ) ≤ X ^ C_K)
    (hN_le : (Fintype.card ι : ℝ) ≤ (d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M))
    (hMidx_le : (Fintype.card ι_mix : ℝ) ≤ 2 * (((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star))
    (hJ : ∀ α : ι_mix, (l α).length ≤ J_max)
    (hc_bd : ∀ α ω, ‖c α ω‖ ≤ C_coeff)
    (hl : ∀ α ω, ∀ s ∈ l α, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht : ∀ α ω, ((l α).map fun s => s.t ω).sum ≤ T)
    (hv : ∀ α ω, ‖v α ω‖ * ‖w α ω‖ ≤ V)
    (hvU : ∀ α ω, ‖v α ω‖ ≤ U) (hwU : ∀ α ω, ‖w α ω‖ ≤ U)
    (hJ_le : (J_max : ℝ) ≤ C_param * X ^ p_X)
    (hg_le : g ≤ C_param * (1 + Λ_imp + ℓ_d) ^ p_Λ * X ^ p_X)
    (hT_le : T ≤ C_param * X ^ p_X)
    (hx_le : x ≤ C_param * X ^ p_X)
    (hV_le : V ≤ C_param * X ^ p_X)
    (hU_le : U ≤ C_param * X ^ p_X)
    (hCc_log : Real.log C_coeff ≤ C_param * X ^ p_X)
    (hmodel : ∀ ω,
      ‖(∑ α : ι_mix, c α ω * (v α ω ⬝ᵥ (evo (l α) ω *ᵥ w α ω))) - G_target ω‖ ≤ δ / 2) :
    let S_tot : Set (Ω → ℂ) :=
      ⋃ α : ι_mix, {c α} ∪ (vEnt (v α) ∪ vEnt (w α) ∪ {a | ∃ s ∈ l α, a ∈ s.ent})
    let C_tot : ℝ := C_n * (C_M + 3) + 2 * Real.log (d_imp : ℝ) + 2 * C_M * C_K
    let C_A : ℝ := C_tot + 2 * C_param ^ 2 + (p_X : ℝ) + 4
    let C_exp : ℝ := 2 * C_tot + 12 * (p_X : ℝ) + 6
    let C_pref : ℝ := 108000 * C_A ^ 6
    ∃ (z : Ω → ℂ) (k b : ℕ),
      BitComputes S_tot {z} k b (δ / 4) ∧
      Computes S_tot {z} k ∧
      (∀ a ∈ S_tot, ∀ ω, ‖a ω‖ ≤ (2 : ℝ) ^ b) ∧
      (∀ ω, ‖z ω - G_target ω‖ ≤ 3 * δ / 4) ∧
      (k : ℝ) ≤ C_pref * Real.exp (C_exp * (Real.log X) ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) ∧
      (b : ℝ) ≤ C_pref * Real.exp (C_exp * (Real.log X) ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) ∧
      (b : ℝ) ≤ C_pref * (2 : ℝ) ^ ((C_exp / Real.log 2) * (Real.log X) ^ 3) *
        (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
  intro S_tot C_tot C_A C_exp C_pref
  set N := Fintype.card ι
  set M_idx := Fintype.card ι_mix
  set L := Real.log X
  set P_Λ := (1 + Λ_imp + ℓ_d) ^ p_Λ
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hX_ge1 : 1 ≤ X := le_trans (by rw [Real.one_le_exp_iff]; norm_num) hX
  have hL_ge1 : 1 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 1) hX; rwa [Real.log_exp] at h
  have hL3_ge1 : 1 ≤ L ^ 3 := by nlinarith
  have hPΛ_ge1 : 1 ≤ P_Λ := one_le_pow₀ (by linarith)
  have hd_ge1 : (1 : ℝ) ≤ (d_imp : ℝ) := by exact_mod_cast hd
  have hCtot_nn : 0 ≤ C_tot := by
    dsimp only [C_tot]; have := Real.log_nonneg hd_ge1; positivity
  -- Correlated dimension bound via bosonic_correlated_dim_quasipoly
  have hcorr := bosonic_correlated_dim_quasipoly X C_M C_n C_K M M_mix n_star d_imp K
    hX hCM hCn hCK hM hM_mix hn_star hK
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hProd_le : (M_idx : ℝ) * (N : ℝ) ≤ 2 * Real.exp (C_tot * L ^ 3) := by
    have h1 := mul_le_mul hMidx_le hN_le (Nat.cast_nonneg _) (by positivity)
    refine h1.trans ?_
    have hrew :
        2 * (((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star) *
            ((d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M)) =
          2 * (((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star * (d_imp : ℝ) ^ 2 *
            ((K + 1 : ℕ) : ℝ) ^ (2 * M)) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hcorr (by norm_num)
  have hN_exp : (N : ℝ) ≤ Real.exp (C_tot * L ^ 3) := by
    have h1 : (1 : ℝ) ≤ ((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star :=
      one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by exact_mod_cast Nat.succ_pos M_mix))
        (one_le_pow₀ (by norm_num))
    have h2 : (d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M) ≤
        ((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star * (d_imp : ℝ) ^ 2 *
          ((K + 1 : ℕ) : ℝ) ^ (2 * M) := by
      have hnn : 0 ≤ (d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M) := by positivity
      calc (d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M)
          = 1 * ((d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M)) := (one_mul _).symm
        _ ≤ (((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star) *
              ((d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M)) :=
            mul_le_mul_of_nonneg_right h1 hnn
        _ = _ := by ring
    exact hN_le.trans (h2.trans hcorr)
  have hMidx_exp : (M_idx : ℝ) ≤ 2 * Real.exp (C_tot * L ^ 3) := by
    have h1 : (M_idx : ℝ) ≤ (M_idx : ℝ) * (N : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hN_ge1
    exact h1.trans hProd_le
  have hE_ge1 : (1 : ℝ) ≤ Real.exp (C_tot * L ^ 3) := Real.one_le_exp (by positivity)
  have hN1_exp : (N : ℝ) + 1 ≤ 2 * Real.exp (C_tot * L ^ 3) := by linarith
  have hM1_exp : (M_idx : ℝ) + 1 ≤ 3 * Real.exp (C_tot * L ^ 3) := by linarith
  -- Choose scale parameter A = C_A * P_Λ * exp((2 * p_X + 1) * L^3)
  set A : ℝ := C_A * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3)
  have hCp_le_Cp2 : C_param ≤ C_param ^ 2 := by nlinarith only [hCp]
  have h1_le_Cp2 : 1 ≤ C_param ^ 2 := one_le_pow₀ hCp
  have hpX_nn : (0 : ℝ) ≤ (p_X : ℝ) := Nat.cast_nonneg p_X
  have hL_le_L3 : L ≤ L ^ 3 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL_ge1 (by norm_num)
  have hCA_ge1 : 1 ≤ C_A := by dsimp only [C_A]; linarith only [hCtot_nn, h1_le_Cp2, hpX_nn]
  have hEA_ge1 : 1 ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := Real.one_le_exp (by positivity)
  have hCAP_ge1 : 1 ≤ C_A * P_Λ := one_le_mul_of_one_le_of_one_le hCA_ge1 hPΛ_ge1
  have hA_ge1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hCAP_ge1 hEA_ge1
  have hL3_le_EA : L ^ 3 ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
    refine (log_cube_le_exp X).trans (Real.exp_le_exp.mpr ?_)
    change L ^ 3 ≤ (2 * (p_X : ℝ) + 1) * L ^ 3
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hpX_nn])
  have hL_le_EA : L ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := hL_le_L3.trans hL3_le_EA
  have hXp_le_EA : X ^ p_X ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
    refine (pow_le_exp_log_cube hX p_X).trans (Real.exp_le_exp.mpr ?_)
    change (p_X : ℝ) * L ^ 3 ≤ (2 * (p_X : ℝ) + 1) * L ^ 3
    exact mul_le_mul_of_nonneg_right (by linarith only [hpX_nn]) (by positivity)
  have hX2p_le_EA : X ^ (2 * p_X) ≤ Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
    have h1 := pow_le_exp_log_cube hX (2 * p_X); push_cast at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    change (2 * (p_X : ℝ)) * L ^ 3 ≤ (2 * (p_X : ℝ) + 1) * L ^ 3
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlog_CpXp : Real.log (C_param * X ^ p_X) ≤ C_param + (p_X : ℝ) * L := by
    rw [Real.log_mul (by linarith only [hCp]) (by positivity), Real.log_pow]
    linarith only [poly_log_le_self hCp]
  have hAN : Real.log ((N : ℝ) + 1) ≤ A := by
    have h1 := Real.log_le_log (by positivity) hN1_exp
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
    have h2 : Real.log ((N : ℝ) + 1) ≤ (C_tot + 1) * L ^ 3 := by
      have : (C_tot + 1) * L ^ 3 = C_tot * L ^ 3 + L ^ 3 := by ring
      linarith only [h1, log_two_le_one, hL3_ge1, this]
    have h3 : C_tot + 1 ≤ C_A * P_Λ := by
      have hc : C_tot + 1 ≤ C_A := by dsimp only [C_A]; linarith only [h1_le_Cp2, hpX_nn]
      exact hc.trans (le_mul_of_one_le_right (by linarith only [hCA_ge1]) hPΛ_ge1)
    exact h2.trans (mul_le_mul h3 hL3_le_EA (by positivity) (by positivity))
  have hAM : Real.log ((M_idx : ℝ) + 1) ≤ A := by
    have h1 := Real.log_le_log (by positivity) hM1_exp
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
    have hlog3 : Real.log 3 ≤ 2 :=
      (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 4)).trans log_four_le_two
    have h2 : Real.log ((M_idx : ℝ) + 1) ≤ (C_tot + 2) * L ^ 3 := by
      have : (C_tot + 2) * L ^ 3 = C_tot * L ^ 3 + 2 * L ^ 3 := by ring
      linarith only [h1, hlog3, hL3_ge1, this]
    have h3 : C_tot + 2 ≤ C_A * P_Λ := by
      have hc : C_tot + 2 ≤ C_A := by dsimp only [C_A]; linarith only [h1_le_Cp2, hpX_nn]
      exact hc.trans (le_mul_of_one_le_right (by linarith only [hCA_ge1]) hPΛ_ge1)
    exact h2.trans (mul_le_mul h3 hL3_le_EA (by positivity) (by positivity))
  have hACc : Real.log C_coeff ≤ A := by
    have hC : C_param ≤ C_A * P_Λ := by
      have hc : C_param ≤ C_A := by dsimp only [C_A]; linarith only [hCtot_nn, hCp, hCp_le_Cp2, hpX_nn]
      exact hc.trans (le_mul_of_one_le_right (by linarith only [hCA_ge1]) hPΛ_ge1)
    exact hCc_log.trans (mul_le_mul hC hXp_le_EA (by positivity) (by positivity))
  have hAJ : (J_max : ℝ) + 1 ≤ A := by
    have h2 := hJ_le.trans (mul_le_mul_of_nonneg_left hXp_le_EA (by linarith only [hCp]))
    have h1c : 1 ≤ C_param * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
      one_le_mul_of_one_le_of_one_le hCp hEA_ge1
    have h1 : (J_max : ℝ) + 1 ≤ 2 * C_param * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
      linarith only [h2, h1c]
    have h3 : 2 * C_param ≤ C_A * P_Λ := by
      have hc : 2 * C_param ≤ C_A := by dsimp only [C_A]; linarith only [hCtot_nn, hCp_le_Cp2, hpX_nn]
      exact hc.trans (le_mul_of_one_le_right (by linarith only [hCA_ge1]) hPΛ_ge1)
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hAgT : g * T ≤ A := by
    have h1 : g * T ≤ C_param ^ 2 * P_Λ * X ^ (2 * p_X) := by
      calc g * T ≤ (C_param * P_Λ * X ^ p_X) * (C_param * X ^ p_X) :=
            mul_le_mul hg_le hT_le hT (by positivity)
        _ = C_param ^ 2 * P_Λ * (X ^ p_X * X ^ p_X) := by ring
        _ = C_param ^ 2 * P_Λ * X ^ (2 * p_X) := by rw [← pow_add, two_mul]
    have h2 : C_param ^ 2 * P_Λ ≤ C_A * P_Λ := by
      have : C_param ^ 2 ≤ C_A := by dsimp only [C_A]; linarith only [hCtot_nn, h1_le_Cp2, hpX_nn]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact h1.trans (mul_le_mul h2 hX2p_le_EA (by positivity) (by positivity))
  have hlin_le_A : 1 + C_param + (p_X : ℝ) * L ≤ A := by
    have hpL : (p_X : ℝ) * L ≤ (p_X : ℝ) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
      mul_le_mul_of_nonneg_left hL_le_EA hpX_nn
    have h1c : 1 + C_param ≤ (1 + C_param) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
      le_mul_of_one_le_right (by linarith only [hCp]) hEA_ge1
    have heq : (1 + C_param + (p_X : ℝ)) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) =
        (1 + C_param) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) +
        (p_X : ℝ) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by ring
    have h1 : 1 + C_param + (p_X : ℝ) * L ≤
        (1 + C_param + (p_X : ℝ)) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
      linarith only [hpL, h1c, heq]
    have h2 : 1 + C_param + (p_X : ℝ) ≤ C_A * P_Λ := by
      have hc : 1 + C_param + (p_X : ℝ) ≤ C_A := by
        dsimp only [C_A]; linarith only [hCtot_nn, hCp_le_Cp2, h1_le_Cp2]
      exact hc.trans (le_mul_of_one_le_right (by linarith only [hCA_ge1]) hPΛ_ge1)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hAx : Real.log x ≤ A :=
    ((Real.log_le_log (by linarith only [hx]) hx_le).trans hlog_CpXp).trans (by linarith only [hlin_le_A])
  have hAV : Real.log V ≤ A :=
    ((Real.log_le_log (by linarith only [hV]) hV_le).trans hlog_CpXp).trans (by linarith only [hlin_le_A])
  have hCpXp_ge1 : 1 ≤ C_param * X ^ p_X := one_le_mul_of_one_le_of_one_le hCp (one_le_pow₀ hX_ge1)
  have hAT : Real.log (1 + T) ≤ A := by
    have hle : 1 + T ≤ 2 * (C_param * X ^ p_X) := by linarith only [hT_le, hCpXp_ge1]
    have hl1 := Real.log_le_log (by linarith only [hT]) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at hl1
    linarith only [hl1, log_two_le_one, hlog_CpXp, hlin_le_A]
  have hAU : Real.log (1 + U) ≤ A := by
    have hle : 1 + U ≤ 2 * (C_param * X ^ p_X) := by linarith only [hU_le, hCpXp_ge1]
    have hl1 := Real.log_le_log (by linarith only [hU]) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at hl1
    linarith only [hl1, log_two_le_one, hlog_CpXp, hlin_le_A]
  have hAg : Real.log (1 + g) ≤ A := by
    have hP_CpXp : 1 ≤ P_Λ * (C_param * X ^ p_X) := one_le_mul_of_one_le_of_one_le hPΛ_ge1 hCpXp_ge1
    have hle : 1 + g ≤ 2 * P_Λ * (C_param * X ^ p_X) := by
      have heq : C_param * P_Λ * X ^ p_X = P_Λ * (C_param * X ^ p_X) := by ring
      linarith only [hg_le, heq, hP_CpXp]
    have hl1 := Real.log_le_log (by linarith only [hg]) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)] at hl1
    have hlogP : Real.log P_Λ ≤ P_Λ := poly_log_le_self hPΛ_ge1
    have h1 : 1 + P_Λ + C_param + (p_X : ℝ) * L ≤ A := by
      have hPE : 1 ≤ P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
        one_le_mul_of_one_le_of_one_le hPΛ_ge1 hEA_ge1
      have hpL : (p_X : ℝ) * L ≤ (p_X : ℝ) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
        calc (p_X : ℝ) * L ≤ (p_X : ℝ) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
              mul_le_mul_of_nonneg_left hL_le_EA hpX_nn
          _ ≤ (p_X : ℝ) * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) * P_Λ :=
              le_mul_of_one_le_right (by positivity) hPΛ_ge1
          _ = (p_X : ℝ) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by ring
      have hP : P_Λ ≤ P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) :=
        le_mul_of_one_le_right (by positivity) hEA_ge1
      have h1P : 1 + C_param ≤ (1 + C_param) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right (by linarith only [hCp]) hPE
      have heq : (2 + C_param + (p_X : ℝ)) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) =
          P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) +
          (1 + C_param) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) +
          (p_X : ℝ) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by ring
      have hfac : 1 + P_Λ + C_param + (p_X : ℝ) * L ≤
          (2 + C_param + (p_X : ℝ)) * P_Λ * Real.exp ((2 * (p_X : ℝ) + 1) * L ^ 3) := by
        linarith only [hpL, hP, h1P, heq]
      have hC : 2 + C_param + (p_X : ℝ) ≤ C_A := by
        dsimp only [C_A]; linarith only [hCtot_nn, hCp_le_Cp2, h1_le_Cp2]
      exact hfac.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))
    linarith only [hl1, log_two_le_one, hlogP, hlog_CpXp, h1]
  have hAδ : Real.log (1 / δ) ≤ A := by
    have h1 : Real.log (1 / δ) ≤ L := Real.log_le_log (by positivity) hδX
    exact h1.trans (hL_le_EA.trans (le_mul_of_one_le_left (by positivity) hCAP_ge1))
  obtain ⟨z, k, b, hbit, hcomp, hin_bd, herr_lc, hk_le, hb_le⟩ :=
    bits_evo_lincomb_of_scale c l v w hg hx hT hV hU hCc hδ0 hδ1 hA_ge1
      hJ hc_bd hl ht hv hvU hwU hAN hAM hACc hAJ hAgT hAx hAV hAT hAg hAU hAδ
  -- Bound ((M_idx + 1) * (N + 1)^2) ≤ 12 * exp(2 * C_tot * L^3) using M_idx * N ≤ 2 exp(C_tot L^3)
  have hMN2 : ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 ≤ 12 * Real.exp ((2 * C_tot) * L ^ 3) := by
    have hN1_le_2N : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith only [hN_ge1]
    have h1 : ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 ≤
        ((M_idx : ℝ) + 1) * (2 * (N : ℝ)) ^ 2 := by gcongr
    have h2 : ((M_idx : ℝ) + 1) * (2 * (N : ℝ)) ^ 2 =
        4 * ((M_idx : ℝ) * (N : ℝ)) * (N : ℝ) + 4 * (N : ℝ) ^ 2 := by ring
    have h3 : (M_idx : ℝ) * (N : ℝ) * (N : ℝ) ≤ 2 * Real.exp ((2 * C_tot) * L ^ 3) := by
      calc (M_idx : ℝ) * (N : ℝ) * (N : ℝ)
          ≤ (2 * Real.exp (C_tot * L ^ 3)) * Real.exp (C_tot * L ^ 3) :=
            mul_le_mul hProd_le hN_exp (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (Real.exp (C_tot * L ^ 3) * Real.exp (C_tot * L ^ 3)) := by ring
        _ = 2 * Real.exp ((2 * C_tot) * L ^ 3) := by
            rw [← Real.exp_add]; congr 2; ring
    have h4 : (N : ℝ) ^ 2 ≤ Real.exp ((2 * C_tot) * L ^ 3) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hN_exp 2).trans (le_of_eq ?_)
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith only [h1, h2, h3, h4]
  have hA6 : A ^ 6 = C_A ^ 6 * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) *
      Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) := by
    dsimp only [A, P_Λ]
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm p_Λ 6, ← Real.exp_natCast_mul]
    congr 2; push_cast; ring
  have hA6MN : A ^ 6 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 ≤
      12 * C_A ^ 6 * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
    rw [mul_assoc (A ^ 6), hA6]
    have hstep : C_A ^ 6 * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) * Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) *
        (((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2) ≤
        C_A ^ 6 * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) * Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) *
        (12 * Real.exp ((2 * C_tot) * L ^ 3)) :=
      mul_le_mul_of_nonneg_left hMN2 (by positivity)
    refine hstep.trans (le_of_eq ?_)
    have hexp_eq : (12 * (p_X : ℝ) + 6) * L ^ 3 + (2 * C_tot) * L ^ 3 = C_exp * L ^ 3 := by
      dsimp only [C_exp]; ring
    have hrearr : ∀ (a b c d e : ℝ),
        a * b * c * (d * e) = d * a * (c * e) * b := fun a b c d e => by ring
    calc C_A ^ 6 * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) * Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) *
          (12 * Real.exp ((2 * C_tot) * L ^ 3))
        = 12 * C_A ^ 6 * (Real.exp ((12 * (p_X : ℝ) + 6) * L ^ 3) *
            Real.exp ((2 * C_tot) * L ^ 3)) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := hrearr _ _ _ _ _
      _ = 12 * C_A ^ 6 * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
          rw [← Real.exp_add, hexp_eq]
  have hA4_le_A6 : A ^ 4 ≤ A ^ 6 := pow_le_pow_right₀ hA_ge1 (by norm_num)
  have hk_final : (k : ℝ) ≤ C_pref * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
    have h1 : A ^ 4 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 ≤
        A ^ 6 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA4_le_A6 (by positivity)) (sq_nonneg _)
    have h89 : (250 : ℝ) * (A ^ 4 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2) ≤
        9000 * (A ^ 6 * ((M_idx : ℝ) + 1) * ((N : ℝ) + 1) ^ 2) :=
      mul_le_mul (by norm_num) h1 (by positivity) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hA6MN (by norm_num : (0 : ℝ) ≤ 9000)
    have heq : 9000 * (12 * C_A ^ 6 * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ)) =
        C_pref * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
      dsimp only [C_pref]
      have hnum : (9000 : ℝ) * 12 = 108000 := by norm_num
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hnum]
    rw [mul_assoc, mul_assoc] at hk_le
    rw [mul_assoc (A ^ 4)] at h89
    exact (hk_le.trans (h89.trans h2)).trans (le_of_eq heq)
  have hb_final : (b : ℝ) ≤ C_pref * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
    have h2 := mul_le_mul_of_nonneg_left hA6MN (by norm_num : (0 : ℝ) ≤ 9000)
    have heq : 9000 * (12 * C_A ^ 6 * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ)) =
        C_pref * Real.exp (C_exp * L ^ 3) * (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
      dsimp only [C_pref]
      have hnum : (9000 : ℝ) * 12 = 108000 := by norm_num
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hnum]
    rw [mul_assoc, mul_assoc] at hb_le
    rw [mul_assoc (A ^ 6)] at h2
    exact (hb_le.trans h2).trans (le_of_eq heq)
  have hb_base2 : (b : ℝ) ≤ C_pref * (2 : ℝ) ^ ((C_exp / Real.log 2) * L ^ 3) *
      (1 + Λ_imp + ℓ_d) ^ (6 * p_Λ) := by
    rw [show (C_exp / Real.log 2) * L ^ 3 = (C_exp * L ^ 3) / Real.log 2 by ring,
      ← exp_eq_two_rpow]
    exact hb_final
  have herr_tot : ∀ ω, ‖z ω - G_target ω‖ ≤ 3 * δ / 4 := by
    intro ω
    set S_ex := ∑ α : ι_mix, c α ω * (v α ω ⬝ᵥ (evo (l α) ω *ᵥ w α ω))
    have htri : ‖z ω - G_target ω‖ ≤ ‖z ω - S_ex‖ + ‖S_ex - G_target ω‖ := by
      have := norm_add_le (z ω - S_ex) (S_ex - G_target ω)
      rwa [sub_add_sub_cancel] at this
    linarith only [htri, herr_lc ω, hmodel ω]
  exact ⟨z, k, b, hbit, hcomp, hin_bd, herr_tot, hk_final, hb_final, hb_base2⟩

/-- **Theorem 9 Gapped $T = 0$ Bosonic Bit Complexity (Polynomial in `(2 + E t + E / Δ₀) / δ`):**
combining `boson_gapped_dim_poly` (`|ι| ≤ d_imp * Nat.choose (K + M) K ≤ d_imp * X^{p_dim}`)
with `bits_evo_div_of_scale` (handling both ground-state filter normalization `N_trunc / Z_trunc`
and direct evolution `Z_trunc = 1`), there is a single straight-line program with `b`-bit rounding
computing `z` within `3 δ / 4` of `G_target` (so every `2^{-b}`-rounded run has total error `≤ δ`),
with all inputs bounded by `2^b`, and BOTH `k` and `b` bounded by
`C * ((2 + E t + E / Δ₀) / δ) ^ p` — genuinely polynomial in `(2 + E t + E / Δ₀) / δ`. -/
theorem theorem_nine_boson_gapped_bits
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (l_N l_Z : List (Stage Ω ι)) (v_N w_N v_Z w_Z : Ω → ι → ℂ) (G_target : Ω → ℂ)
    (E Δ₀ t δ : ℝ) (M K d_imp : ℕ)
    (C_M C_K g x T V U μ_Z B_G C_param : ℝ) (p_X : ℕ)
    (hE : 0 < E) (hΔ₀ : 0 < Δ₀) (ht : 0 ≤ t) (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hd : 1 ≤ d_imp) (hCM : 0 ≤ C_M) (hCK : 0 ≤ C_K) (hCp : 1 ≤ C_param)
    (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 1 ≤ V) (hU : 0 ≤ U)
    (hμ_Z : 0 < μ_Z) (hBG : 0 ≤ B_G)
    -- Gapped T = 0 discretization bounds from boson_gapped_cutoff_le & boson_gapped_dim_poly
    (hM : (M : ℝ) ≤ C_M * (Real.log ((2 + E * t + E / Δ₀) / δ)) ^ 2)
    (hK : (K : ℝ) ≤ C_K *
      (Real.log ((2 + E * t + E / Δ₀) / δ) /
        Real.log (2 + Real.log ((2 + E * t + E / Δ₀) / δ))))
    (hN_le : (Fintype.card ι : ℝ) ≤ (d_imp : ℝ) * ((Nat.choose (K + M) K : ℕ) : ℝ))
    -- Stage & parameter bounds polynomial in X = (2 + E t + E / Δ₀) / δ
    (hl_N : ∀ ω, ∀ s ∈ l_N, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht_N : ∀ ω, (l_N.map fun s => s.t ω).sum ≤ T)
    (hv_N : ∀ ω, ‖v_N ω‖ * ‖w_N ω‖ ≤ V) (hvU_N : ∀ ω, ‖v_N ω‖ ≤ U) (hwU_N : ∀ ω, ‖w_N ω‖ ≤ U)
    (hl_Z : ∀ ω, ∀ s ∈ l_Z, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht_Z : ∀ ω, (l_Z.map fun s => s.t ω).sum ≤ T)
    (hv_Z : ∀ ω, ‖v_Z ω‖ * ‖w_Z ω‖ ≤ V) (hvU_Z : ∀ ω, ‖v_Z ω‖ ≤ U) (hwU_Z : ∀ ω, ‖w_Z ω‖ ≤ U)
    (hZ_low : ∀ ω, 2 * μ_Z ≤ ‖v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω)‖)
    (hG_bd : ∀ ω, ‖(v_N ω ⬝ᵥ (evo l_N ω *ᵥ w_N ω)) / (v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω))‖ ≤ B_G)
    (hJN_le : (l_N.length : ℝ) ≤ C_param * ((2 + E * t + E / Δ₀) / δ) ^ p_X)
    (hJZ_le : (l_Z.length : ℝ) ≤ C_param * ((2 + E * t + E / Δ₀) / δ) ^ p_X)
    (hg_le : g ≤ C_param * ((2 + E * t + E / Δ₀) / δ) ^ p_X)
    (hT_le : T ≤ C_param * ((2 + E * t + E / Δ₀) / δ) ^ p_X)
    (hx_le : x ≤ C_param * ((2 + E * t + E / Δ₀) / δ) ^ p_X)
    (hV_le : V ≤ C_param * ((2 + E * t + E / Δ₀) / δ) ^ p_X)
    (hU_le : U ≤ C_param * ((2 + E * t + E / Δ₀) / δ) ^ p_X)
    (hμ_log : Real.log (1 / min 1 μ_Z) ≤ C_param * ((2 + E * t + E / Δ₀) / δ) ^ p_X)
    (hBG_le : B_G ≤ C_param * ((2 + E * t + E / Δ₀) / δ) ^ p_X)
    (hmodel : ∀ ω, ‖(v_N ω ⬝ᵥ (evo l_N ω *ᵥ w_N ω)) /
      (v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω)) - G_target ω‖ ≤ δ / 2) :
    let X : ℝ := (2 + E * t + E / Δ₀) / δ
    let S_N := vEnt v_N ∪ vEnt w_N ∪ {a | ∃ s ∈ l_N, a ∈ s.ent}
    let S_Z := vEnt v_Z ∪ vEnt w_Z ∪ {a | ∃ s ∈ l_Z, a ∈ s.ent}
    let p_dim : ℕ := Nat.ceil (C_K * (3 + Real.log (C_M + 1)))
    let C_A : ℝ := (d_imp : ℝ) + (p_dim : ℝ) + 2 * C_param ^ 2 + (p_X : ℝ) + 3
    let p_A : ℕ := 2 * p_X + 1
    let C_poly : ℝ := 68000 * C_A ^ 6 * (d_imp : ℝ) ^ 2
    let p_poly : ℕ := 6 * p_A + 2 * p_dim
    ∃ (z : Ω → ℂ) (k b : ℕ),
      BitComputes (S_N ∪ S_Z) {z} k b (δ / 4) ∧
      Computes (S_N ∪ S_Z) {z} k ∧
      (∀ a ∈ S_N ∪ S_Z, ∀ ω, ‖a ω‖ ≤ (2 : ℝ) ^ b) ∧
      (∀ ω, ‖z ω - G_target ω‖ ≤ 3 * δ / 4) ∧
      (k : ℝ) ≤ C_poly * X ^ p_poly ∧
      (b : ℝ) ≤ C_poly * X ^ p_poly := by
  intro X S_N S_Z p_dim C_A p_A C_poly p_poly
  set N := Fintype.card ι
  have hδ1 : δ ≤ 1 := by linarith
  have hX_gt4 : 4 < X := by
    dsimp only [X]
    rw [lt_div_iff₀ hδ0]
    have h1 : 0 ≤ E * t := mul_nonneg (le_of_lt hE) ht
    have h2 : 0 < E / Δ₀ := div_pos hE hΔ₀
    linarith
  have hX_pos : 0 < X := by linarith
  have hX_ge1 : 1 ≤ X := by linarith
  have hX_ge_e : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
  have hδX : 1 / δ ≤ X := by
    dsimp only [X]
    apply div_le_div_of_nonneg_right _ (le_of_lt hδ0)
    have h1 : 0 ≤ E * t := mul_nonneg (le_of_lt hE) ht
    have h2 : 0 < E / Δ₀ := div_pos hE hΔ₀
    linarith
  have hd_ge1 : (1 : ℝ) ≤ (d_imp : ℝ) := by exact_mod_cast hd
  -- Polynomial Fock dimension via boson_gapped_dim_poly
  have hdim := (boson_gapped_dim_poly X C_M C_K M K d_imp hX_ge_e hCM hCK hM hK).2.2
  have hN_poly : (N : ℝ) ≤ (d_imp : ℝ) * X ^ p_dim := hN_le.trans hdim
  have hXpdim_ge1 : 1 ≤ X ^ p_dim := one_le_pow₀ hX_ge1
  have hN1_poly : (N : ℝ) + 1 ≤ 2 * (d_imp : ℝ) * X ^ p_dim := by
    have : (1 : ℝ) ≤ (d_imp : ℝ) * X ^ p_dim := by nlinarith
    linarith
  -- Polynomial scale parameter A = C_A * X ^ p_A
  set A : ℝ := C_A * X ^ p_A
  have hCp_le_Cp2 : C_param ≤ C_param ^ 2 := by nlinarith only [hCp]
  have h1_le_Cp2 : 1 ≤ C_param ^ 2 := one_le_pow₀ hCp
  have hpdim_nn : (0 : ℝ) ≤ (p_dim : ℝ) := Nat.cast_nonneg p_dim
  have hpX_nn : (0 : ℝ) ≤ (p_X : ℝ) := Nat.cast_nonneg p_X
  have hCA_ge1 : 1 ≤ C_A := by
    dsimp only [C_A]
    linarith only [hd_ge1, hpdim_nn, h1_le_Cp2, hpX_nn]
  have hXpA_ge1 : 1 ≤ X ^ p_A := one_le_pow₀ hX_ge1
  have hA_ge1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hCA_ge1 hXpA_ge1
  have hlogX_le_X : Real.log X ≤ X := poly_log_le_self hX_ge1
  have hX1_le_XpA : X ≤ X ^ p_A := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ p_A := pow_le_pow_right₀ hX_ge1 (by dsimp only [p_A]; omega)
  have hXp_le_XpA : X ^ p_X ≤ X ^ p_A := pow_le_pow_right₀ hX_ge1 (by dsimp only [p_A]; omega)
  have hX2p_le_XpA : X ^ (2 * p_X) ≤ X ^ p_A := pow_le_pow_right₀ hX_ge1 (by dsimp only [p_A]; omega)
  have hlogX_le_XpA : Real.log X ≤ X ^ p_A := hlogX_le_X.trans hX1_le_XpA
  have hlog_CpXp : Real.log (C_param * X ^ p_X) ≤ C_param + (p_X : ℝ) * Real.log X := by
    rw [Real.log_mul (by linarith only [hCp]) (by positivity), Real.log_pow]
    linarith only [poly_log_le_self hCp]
  have hAN : Real.log ((N : ℝ) + 1) ≤ A := by
    have h1 := Real.log_le_log (by positivity) hN1_poly
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith only [hd_ge1]), Real.log_pow] at h1
    have hlogd : Real.log (d_imp : ℝ) ≤ (d_imp : ℝ) := poly_log_le_self hd_ge1
    have h1d : 1 + (d_imp : ℝ) ≤ (1 + (d_imp : ℝ)) * X ^ p_A :=
      le_mul_of_one_le_right (by linarith only [hd_ge1]) hXpA_ge1
    have hpL : (p_dim : ℝ) * Real.log X ≤ (p_dim : ℝ) * X ^ p_A :=
      mul_le_mul_of_nonneg_left hlogX_le_XpA hpdim_nn
    have heq : (1 + (d_imp : ℝ) + (p_dim : ℝ)) * X ^ p_A =
        (1 + (d_imp : ℝ)) * X ^ p_A + (p_dim : ℝ) * X ^ p_A := by ring
    have h2 : Real.log ((N : ℝ) + 1) ≤ (1 + (d_imp : ℝ) + (p_dim : ℝ)) * X ^ p_A := by
      linarith only [h1, log_two_le_one, hlogd, h1d, hpL, heq]
    have h3 : 1 + (d_imp : ℝ) + (p_dim : ℝ) ≤ C_A := by
      dsimp only [C_A]; linarith only [h1_le_Cp2, hpX_nn]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hAJ : ((max l_N.length l_Z.length : ℕ) : ℝ) + 1 ≤ A := by
    have hmax : ((max l_N.length l_Z.length : ℕ) : ℝ) ≤ C_param * X ^ p_X := by
      rw [Nat.cast_max]; exact max_le hJN_le hJZ_le
    have h2 := hmax.trans (mul_le_mul_of_nonneg_left hXp_le_XpA (by linarith only [hCp]))
    have h1c : 1 ≤ C_param * X ^ p_A := one_le_mul_of_one_le_of_one_le hCp hXpA_ge1
    have h1 : ((max l_N.length l_Z.length : ℕ) : ℝ) + 1 ≤ 2 * C_param * X ^ p_A := by
      linarith only [h2, h1c]
    have h3 : 2 * C_param ≤ C_A := by
      dsimp only [C_A]; linarith only [hd_ge1, hpdim_nn, hCp_le_Cp2, hpX_nn]
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hAgT : g * T ≤ A := by
    have h1 : g * T ≤ C_param ^ 2 * X ^ (2 * p_X) := by
      calc g * T ≤ (C_param * X ^ p_X) * (C_param * X ^ p_X) :=
            mul_le_mul hg_le hT_le hT (by positivity)
        _ = C_param ^ 2 * (X ^ p_X * X ^ p_X) := by ring
        _ = C_param ^ 2 * X ^ (2 * p_X) := by rw [← pow_add, two_mul]
    have h2 : C_param ^ 2 ≤ C_A := by
      dsimp only [C_A]; linarith only [hd_ge1, hpdim_nn, h1_le_Cp2, hpX_nn]
    exact h1.trans (mul_le_mul h2 hX2p_le_XpA (by positivity) (by positivity))
  have hlin_le_A : 1 + C_param + (p_X : ℝ) * Real.log X ≤ A := by
    have hpL : (p_X : ℝ) * Real.log X ≤ (p_X : ℝ) * X ^ p_A :=
      mul_le_mul_of_nonneg_left hlogX_le_XpA hpX_nn
    have h1c : 1 + C_param ≤ (1 + C_param) * X ^ p_A :=
      le_mul_of_one_le_right (by linarith only [hCp]) hXpA_ge1
    have heq : (1 + C_param + (p_X : ℝ)) * X ^ p_A =
        (1 + C_param) * X ^ p_A + (p_X : ℝ) * X ^ p_A := by ring
    have h1 : 1 + C_param + (p_X : ℝ) * Real.log X ≤ (1 + C_param + (p_X : ℝ)) * X ^ p_A := by
      linarith only [hpL, h1c, heq]
    have h2 : 1 + C_param + (p_X : ℝ) ≤ C_A := by
      dsimp only [C_A]; linarith only [hd_ge1, hpdim_nn, hCp_le_Cp2, h1_le_Cp2]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hCpXp_ge1 : 1 ≤ C_param * X ^ p_X := one_le_mul_of_one_le_of_one_le hCp (one_le_pow₀ hX_ge1)
  have hlog1_le_A : ∀ y : ℝ, 0 ≤ y → y ≤ C_param * X ^ p_X → Real.log (1 + y) ≤ A := by
    intro y hy hy_le
    have hle : 1 + y ≤ 2 * (C_param * X ^ p_X) := by linarith only [hy_le, hCpXp_ge1]
    have hl1 := Real.log_le_log (by linarith only [hy]) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at hl1
    linarith only [hl1, log_two_le_one, hlog_CpXp, hlin_le_A]
  have hAx : Real.log x ≤ A :=
    ((Real.log_le_log (by linarith only [hx]) hx_le).trans hlog_CpXp).trans (by linarith only [hlin_le_A])
  have hAV : Real.log V ≤ A :=
    ((Real.log_le_log (by linarith only [hV]) hV_le).trans hlog_CpXp).trans (by linarith only [hlin_le_A])
  have hAT : Real.log (1 + T) ≤ A := hlog1_le_A T hT hT_le
  have hAg : Real.log (1 + g) ≤ A := hlog1_le_A g hg hg_le
  have hAU : Real.log (1 + U) ≤ A := hlog1_le_A U hU hU_le
  have hABG : Real.log (1 + B_G) ≤ A := hlog1_le_A B_G hBG hBG_le
  have hAδ : Real.log (1 / δ) ≤ A := by
    have h1 : Real.log (1 / δ) ≤ Real.log X := Real.log_le_log (by positivity) hδX
    exact h1.trans (hlogX_le_XpA.trans (le_mul_of_one_le_left (by positivity) hCA_ge1))
  have hAμ : Real.log (1 / min 1 μ_Z) ≤ A := by
    have hC : C_param ≤ C_A := by
      dsimp only [C_A]; linarith only [hd_ge1, hpdim_nn, hCp, hCp_le_Cp2, hpX_nn]
    exact hμ_log.trans (mul_le_mul hC hXp_le_XpA (by positivity) (by positivity))
  obtain ⟨z, k, b, hbit, hcomp, hin_bd, herr_div, hk_le, hb_le⟩ :=
    bits_evo_div_of_scale l_N l_Z v_N w_N v_Z w_Z hg hx hT hV hU hμ_Z hBG hδ0 hδ1 hA_ge1
      hl_N ht_N hv_N hvU_N hwU_N hl_Z ht_Z hv_Z hvU_Z hwU_Z hZ_low hG_bd
      hAN hAJ hAgT hAx hAV hAT hAg hAU hAδ hAμ hABG
  have hN1_sq : ((N : ℝ) + 1) ^ 2 ≤ 4 * (d_imp : ℝ) ^ 2 * X ^ (2 * p_dim) := by
    refine (pow_le_pow_left₀ (by positivity) hN1_poly 2).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_mul, mul_comm p_dim 2]
  have hA6 : A ^ 6 = C_A ^ 6 * X ^ (6 * p_A) := by
    dsimp only [A]; rw [mul_pow, ← pow_mul, mul_comm p_A 6]
  have hA6N : A ^ 6 * ((N : ℝ) + 1) ^ 2 ≤ 4 * C_A ^ 6 * (d_imp : ℝ) ^ 2 * X ^ p_poly := by
    rw [hA6]
    have hstep : C_A ^ 6 * X ^ (6 * p_A) * ((N : ℝ) + 1) ^ 2 ≤
        C_A ^ 6 * X ^ (6 * p_A) * (4 * (d_imp : ℝ) ^ 2 * X ^ (2 * p_dim)) :=
      mul_le_mul_of_nonneg_left hN1_sq (by positivity)
    refine hstep.trans (le_of_eq ?_)
    have hpow : X ^ (6 * p_A) * X ^ (2 * p_dim) = X ^ p_poly := (pow_add X (6 * p_A) (2 * p_dim)).symm
    calc C_A ^ 6 * X ^ (6 * p_A) * (4 * (d_imp : ℝ) ^ 2 * X ^ (2 * p_dim))
        = 4 * C_A ^ 6 * (d_imp : ℝ) ^ 2 * (X ^ (6 * p_A) * X ^ (2 * p_dim)) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = 4 * C_A ^ 6 * (d_imp : ℝ) ^ 2 * X ^ p_poly := by rw [hpow]
  have hA4_le_A6 : A ^ 4 ≤ A ^ 6 := pow_le_pow_right₀ hA_ge1 (by norm_num)
  have hk_final : (k : ℝ) ≤ C_poly * X ^ p_poly := by
    have h1 : A ^ 4 * ((N : ℝ) + 1) ^ 2 ≤ A ^ 6 * ((N : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hA4_le_A6 (sq_nonneg _)
    have h16_17 : (500 : ℝ) * (A ^ 4 * ((N : ℝ) + 1) ^ 2) ≤
        17000 * (A ^ 6 * ((N : ℝ) + 1) ^ 2) :=
      mul_le_mul (by norm_num) h1 (by positivity) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hA6N (by norm_num : (0 : ℝ) ≤ 17000)
    have heq : 17000 * (4 * C_A ^ 6 * (d_imp : ℝ) ^ 2 * X ^ p_poly) = C_poly * X ^ p_poly := by
      dsimp only [C_poly]
      have hnum : (17000 : ℝ) * 4 = 68000 := by norm_num
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hnum]
    rw [mul_assoc] at hk_le
    exact (hk_le.trans (h16_17.trans h2)).trans (le_of_eq heq)
  have hb_final : (b : ℝ) ≤ C_poly * X ^ p_poly := by
    have h2 := mul_le_mul_of_nonneg_left hA6N (by norm_num : (0 : ℝ) ≤ 17000)
    have heq : 17000 * (4 * C_A ^ 6 * (d_imp : ℝ) ^ 2 * X ^ p_poly) = C_poly * X ^ p_poly := by
      dsimp only [C_poly]
      have hnum : (17000 : ℝ) * 4 = 68000 := by norm_num
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hnum]
    rw [mul_assoc] at hb_le
    exact (hb_le.trans h2).trans (le_of_eq heq)
  have herr_tot : ∀ ω, ‖z ω - G_target ω‖ ≤ 3 * δ / 4 := by
    intro ω
    set r := (v_N ω ⬝ᵥ (evo l_N ω *ᵥ w_N ω)) / (v_Z ω ⬝ᵥ (evo l_Z ω *ᵥ w_Z ω))
    have htri : ‖z ω - G_target ω‖ ≤ ‖z ω - r‖ + ‖r - G_target ω‖ := by
      have := norm_add_le (z ω - r) (r - G_target ω)
      rwa [sub_add_sub_cancel] at this
    linarith only [htri, herr_div ω, hmodel ω]
  exact ⟨z, k, b, hbit, hcomp, hin_bd, herr_tot, hk_final, hb_final⟩

end Theorem9Bits

/-! ## Part 4: Concrete Non-Vacuous Witnesses -/

/-- Concrete 1-mode gapped `DiscreteBosonModel` on `ℂ` with `Δ = 1`, `v = 1/2`, `Λ_imp = 1`. -/
noncomputable def witnessGappedModel : DiscreteBosonModel ℂ where
  M := 1
  ω := ![1]
  g := ![1 / 2]
  hω := fun m => by fin_cases m; simp
  H_imp := ContinuousLinearMap.id ℂ ℂ
  S := ContinuousLinearMap.id ℂ ℂ
  a := ![0]
  Λ_imp := 1
  hΛ_imp := zero_le_one
  H_imp_sa := by
    simp [ContinuousLinearMap.star_eq_adjoint]
  S_sa := by
    simp [ContinuousLinearMap.star_eq_adjoint]
  hS_norm := by
    simp
  hH_imp_lower := fun ψ => by
    have hre : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [ContinuousLinearMap.id_apply, hre, one_mul]
    nlinarith [sq_nonneg ‖ψ‖]

/-- **Concrete non-vacuous witness (`boson_gapped_and_bits_witness`)** simultaneously instantiating:
1. `boson_gapped_similarity_lower_bound` and `boson_gapped_weighted_propagator_bound` on
   `witnessGappedModel`,
2. `theorem_nine_boson_gapped_poly` with `E = 2, Δ = 1, Δ₀ = 1, v = 1, Λ_imp = 1, t = 1, δ = 1/10`,
3. `theorem_nine_boson_quench_bits`,
4. `theorem_nine_boson_static_bits`,
5. `theorem_nine_boson_correlated_bits`, and
6. `theorem_nine_boson_gapped_bits`
on concrete `Ω = Unit`, `ι = Fin 1`, `ι_mix = Fin 1` straight-line programs. -/
theorem boson_gapped_and_bits_witness :
    -- 1. Operator similarity lower bound & weighted-propagator bound on witnessGappedModel
    (-(((1 / 2 : ℝ) ^ 2 / 1) * (Real.cosh (1 : ℝ)) ^ 2) * ‖(1 : ℂ)‖ ^ 2 ≤
      (⟪(1 : ℂ), gappedSimHam witnessGappedModel 1 (1 : ℂ)⟫_ℂ).re ∧
      ‖exp (((1 : ℝ) / 2) • gappedTotalNum witnessGappedModel) *
        exp (-((1 : ℝ) / 1) • witnessGappedModel.H_M)‖ ^ 2 ≤
        Real.exp (4 * ((1 / 2 : ℝ) / 1) ^ 2 * (Real.exp 1 - 1))) ∧
    -- 2. Gapped T = 0 polynomial-time theorem witness
    (let X : ℝ := (2 + (2 : ℝ) * 1 + 2 / 1) / (1 / 10 : ℝ)
      let C₁ : ℝ := 4 * ((1 : ℝ) / 1) ^ 2 + 2 * ((1 : ℝ) / 1) + 1
      let L_req : ℝ := 1 * Real.log X + Real.log 1
      let K : ℕ := Nat.ceil (max ((Real.exp 1 * C₁) ^ 2) (4 * L_req / Real.log (2 + L_req)))
      let C_K : ℝ := 2 * (Real.exp 1 * C₁) ^ 2 + 4 * (1 + Real.log 1) + 2
      let p_dim : ℕ := Nat.ceil (C_K * (3 + Real.log (1 + 1 : ℝ)))
      (1 / 10 : ℝ) ≤ (1 / 10 : ℝ) ∧
        (2 : ℝ) * ((Nat.choose (K + 1) K : ℕ) : ℝ) ≤ (2 : ℝ) * X ^ p_dim) ∧
    -- 3. Quench bit-complexity witness
    (∃ (z : Unit → ℂ) (k b : ℕ),
      BitComputes (vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪
        vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪
        {a | ∃ s ∈ ([] : List (Stage Unit (Fin 1))), a ∈ s.ent}) {z} k b ((1 / 10 : ℝ) / 4) ∧
      Computes (vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪
        vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪
        {a | ∃ s ∈ ([] : List (Stage Unit (Fin 1))), a ∈ s.ent}) {z} k ∧
      ‖z () - (1 : ℂ)‖ ≤ 3 * (1 / 10 : ℝ) / 4) ∧
    -- 4. Static bit-complexity witness
    (∃ (z : Unit → ℂ) (k b : ℕ),
      BitComputes
        ((vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪ vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪
          {a | ∃ s ∈ ([] : List (Stage Unit (Fin 1))), a ∈ s.ent}) ∪
        (vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪ vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪
          {a | ∃ s ∈ ([] : List (Stage Unit (Fin 1))), a ∈ s.ent}))
        {z} k b ((1 / 10 : ℝ) / 4) ∧
      ‖z () - (1 : ℂ)‖ ≤ 3 * (1 / 10 : ℝ) / 4) ∧
    -- 5. Correlated bit-complexity witness
    (∃ (z : Unit → ℂ) (k b : ℕ),
      BitComputes
        (⋃ _α : Fin 1, {(fun _ : Unit => (1 : ℂ))} ∪
          (vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪ vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪
            {a | ∃ s ∈ ([] : List (Stage Unit (Fin 1))), a ∈ s.ent}))
        {z} k b ((1 / 10 : ℝ) / 4) ∧
      ‖z () - (1 : ℂ)‖ ≤ 3 * (1 / 10 : ℝ) / 4) ∧
    -- 6. Gapped T = 0 bit-complexity witness
    (∃ (z : Unit → ℂ) (k b : ℕ),
      BitComputes
        ((vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪ vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪
          {a | ∃ s ∈ ([] : List (Stage Unit (Fin 1))), a ∈ s.ent}) ∪
        (vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪ vEnt (fun _ : Unit => (![1] : Fin 1 → ℂ)) ∪
          {a | ∃ s ∈ ([] : List (Stage Unit (Fin 1))), a ∈ s.ent}))
        {z} k b ((1 / 10 : ℝ) / 4) ∧
      ‖z () - (1 : ℂ)‖ ≤ 3 * (1 / 10 : ℝ) / 4) := by
  -- 1. Operator bounds on witnessGappedModel
  have hN_zero : gappedTotalNum witnessGappedModel = 0 := by
    unfold gappedTotalNum DiscreteBosonModel.modeNum witnessGappedModel
    simp
  have hlower : ∀ m : Fin witnessGappedModel.M,
      (gappedTotalNum witnessGappedModel + 1) * witnessGappedModel.a m =
        witnessGappedModel.a m * gappedTotalNum witnessGappedModel := by
    intro m; fin_cases m
    change (gappedTotalNum witnessGappedModel + 1) * (0 : ℂ →L[ℂ] ℂ) =
      (0 : ℂ →L[ℂ] ℂ) * gappedTotalNum witnessGappedModel
    simp
  have hcomm_imp : Commute (gappedTotalNum witnessGappedModel) witnessGappedModel.H_imp := by
    rw [hN_zero]; exact Commute.zero_left _
  have hcomm_S : Commute (gappedTotalNum witnessGappedModel) witnessGappedModel.S := by
    rw [hN_zero]; exact Commute.zero_left _
  have hcomm_bath : Commute (gappedTotalNum witnessGappedModel) witnessGappedModel.H_bath := by
    rw [hN_zero]; exact Commute.zero_left _
  have hH_nn : ∀ ψ : ℂ, 0 ≤ (⟪ψ, witnessGappedModel.H_imp ψ⟫_ℂ).re := fun ψ => by
    have hre : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    change 0 ≤ (⟪ψ, ψ⟫_ℂ).re
    rw [hre]; exact sq_nonneg _
  have hgap : ∀ m : Fin witnessGappedModel.M, (1 : ℝ) ≤ witnessGappedModel.ω m := fun m => by
    fin_cases m; simp [witnessGappedModel]
  have hv_sum : ∑ m : Fin witnessGappedModel.M, (witnessGappedModel.g m) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    change ∑ m : Fin 1, (witnessGappedModel.g m) ^ 2 ≤ (1 / 2 : ℝ) ^ 2
    rw [Fin.sum_univ_one]
    simp [witnessGappedModel]
  have h1a := (boson_gapped_similarity_lower_bound witnessGappedModel 1 (1 / 2) 1 zero_lt_one
    hgap hv_sum hH_nn hlower hcomm_imp hcomm_S hcomm_bath (1 : ℂ)).1
  have h1b := boson_gapped_weighted_propagator_bound witnessGappedModel 1 (1 / 2) 1 zero_lt_one
    zero_le_one hgap hv_sum hH_nn hlower hcomm_imp hcomm_S hcomm_bath
  -- 2. Gapped T = 0 polynomial-time theorem witness
  have hXg_val : (2 + (2 : ℝ) * 1 + 2 / 1) / (1 / 10 : ℝ) = 60 := by norm_num
  have hXg_ge_e : Real.exp 1 ≤ (2 + (2 : ℝ) * 1 + 2 / 1) / (1 / 10 : ℝ) := by
    rw [hXg_val]; linarith [Real.exp_one_lt_d9]
  have hlogXg_ge1 : 1 ≤ Real.log ((2 + (2 : ℝ) * 1 + 2 / 1) / (1 / 10 : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hXg_ge_e; rwa [Real.log_exp] at h
  have h2_thm := theorem_nine_boson_gapped_poly 2 1 1 1 1 1 (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    1 1 1 1 1 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (1 / 40) (1 / 40) (1 / 40) (1 / 40) (1 / 10) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; nlinarith)
    (by positivity)
  -- Common 1D vector/stage witness helpers
  let e1 : Unit → Fin 1 → ℂ := fun _ => ![1]
  let l0 : List (Stage Unit (Fin 1)) := []
  have he1_norm : ∀ ω : Unit, ‖e1 ω‖ ≤ 1 := fun _ => by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i; simp [e1]
  have he1_dot : ∀ ω : Unit, e1 ω ⬝ᵥ (evo l0 ω *ᵥ e1 ω) = (1 : ℂ) := fun _ => by
    simp [e1, l0, evo, dotProduct, Matrix.mulVec]
  -- 3. Quench bit-complexity witness
  have hXq_val : (1 + 1 / (1 : ℝ)) * (1 + 1) / (1 / 10 : ℝ) = 40 := by norm_num
  have hXq_ge_e : Real.exp 1 ≤ (1 + 1 / (1 : ℝ)) * (1 + 1) / (1 / 10 : ℝ) := by
    rw [hXq_val]; linarith [Real.exp_one_lt_d9]
  have hlogXq_ge1 : 1 ≤ Real.log ((1 + 1 / (1 : ℝ)) * (1 + 1) / (1 / 10 : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hXq_ge_e; rwa [Real.log_exp] at h
  have h3_thm := theorem_nine_boson_quench_bits (Ω := Unit) (ι := Fin 1)
    l0 e1 e1 (fun _ => (1 : ℂ)) 1 1 (1 / 10) 1 1
    1 1 0 1 0 1 1 1 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hXq_ge_e (by rw [hXq_val]; norm_num)
    (by push_cast; nlinarith)
    (by rw [one_mul, Real.exp_log (by linarith [Real.exp_pos 1]), hXq_val]; norm_num)
    (by simp)
    (by intro _ s hs; simp [l0] at hs) (by intro _; simp [l0])
    (fun ω => by nlinarith [he1_norm ω, norm_nonneg (e1 ω)]) he1_norm he1_norm
    (by simp [l0]) (by rw [hXq_val]; norm_num)
    (by rw [hXq_val]; norm_num) (by rw [hXq_val]; norm_num)
    (by rw [hXq_val]; norm_num) (by rw [hXq_val]; norm_num)
    (fun ω => by rw [he1_dot ω]; simp; norm_num)
  obtain ⟨z3, k3, b3, hb3, hc3, -, herr3, -, -, -⟩ := h3_thm
  -- 4. Static bit-complexity witness
  have hXs_ge_e : Real.exp 1 ≤ (40 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlogXs_ge1 : 1 ≤ Real.log (40 : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hXs_ge_e; rwa [Real.log_exp] at h
  have h4_thm := theorem_nine_boson_static_bits (Ω := Unit) (ι := Fin 1)
    l0 l0 e1 e1 e1 e1 (fun _ => (1 : ℂ)) (1 / 10) 40 1 1 (fun _ => 1)
    1 1 0 1 0 1 1 (1 / 2) 1 1 1
    (by norm_num) (by norm_num) hXs_ge_e (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by push_cast; nlinarith) (fun _ => by norm_num) (by simp)
    (by intro _ s hs; simp [l0] at hs) (by intro _; simp [l0])
    (fun ω => by nlinarith [he1_norm ω, norm_nonneg (e1 ω)]) he1_norm he1_norm
    (by intro _ s hs; simp [l0] at hs) (by intro _; simp [l0])
    (fun ω => by nlinarith [he1_norm ω, norm_nonneg (e1 ω)]) he1_norm he1_norm
    (fun ω => by rw [he1_dot ω]; norm_num)
    (fun ω => by rw [he1_dot ω]; norm_num)
    (by simp [l0]) (by simp [l0]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by
      have hmin : min (1 : ℝ) (1 / 2) = 1 / 2 := by norm_num
      rw [hmin]
      have : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
      rw [this]
      linarith [log_two_le_one])
    (by norm_num)
    (fun ω => by rw [he1_dot ω]; simp; norm_num)
  obtain ⟨z4, k4, b4, hb4, -, -, herr4, -, -, -⟩ := h4_thm
  -- 5. Correlated bit-complexity witness
  have h5_thm := theorem_nine_boson_correlated_bits (Ω := Unit) (ι := Fin 1) (ι_mix := Fin 1)
    (fun _ _ => (1 : ℂ)) (fun _ => l0) (fun _ => e1) (fun _ => e1) (fun _ => (1 : ℂ))
    (1 / 10) 1 1 40 1 1 1 1 1 0
    1 1 1 0 1 0 1 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hXs_ge_e (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; nlinarith) (by push_cast; nlinarith) (by push_cast; nlinarith)
    (by norm_num) (by simp) (by simp; norm_num)
    (fun _ => by simp [l0]) (fun _ _ => by norm_num)
    (fun _ _ s hs => by simp [l0] at hs) (fun _ _ => by simp [l0])
    (fun _ ω => by nlinarith [he1_norm ω, norm_nonneg (e1 ω)]) (fun _ => he1_norm) (fun _ => he1_norm)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Real.log_one]; norm_num)
    (fun ω => by
      have hsum : (∑ _α : Fin 1, (1 : ℂ) * (e1 ω ⬝ᵥ (evo l0 ω *ᵥ e1 ω))) = 1 := by
        simp [he1_dot ω]
      rw [hsum]; simp; norm_num)
  obtain ⟨z5, k5, b5, hb5, -, -, herr5, -, -, -⟩ := h5_thm
  -- 6. Gapped T = 0 bit-complexity witness
  have h6_thm := theorem_nine_boson_gapped_bits (Ω := Unit) (ι := Fin 1)
    l0 l0 e1 e1 e1 e1 (fun _ => (1 : ℂ)) 2 1 1 (1 / 10) 1 0 1
    1 1 0 1 0 1 1 (1 / 2) 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by push_cast; nlinarith)
    (by
      have hpos1 : 0 ≤ Real.log ((2 + (2 : ℝ) * 1 + 2 / 1) / (1 / 10 : ℝ)) := by linarith
      have hpos2 : 0 ≤ Real.log (2 + Real.log ((2 + (2 : ℝ) * 1 + 2 / 1) / (1 / 10 : ℝ))) :=
        Real.log_nonneg (by linarith)
      simp only [Nat.cast_zero, one_mul]
      exact div_nonneg hpos1 hpos2)
    (by simp)
    (by intro _ s hs; simp [l0] at hs) (by intro _; simp [l0])
    (fun ω => by nlinarith [he1_norm ω, norm_nonneg (e1 ω)]) he1_norm he1_norm
    (by intro _ s hs; simp [l0] at hs) (by intro _; simp [l0])
    (fun ω => by nlinarith [he1_norm ω, norm_nonneg (e1 ω)]) he1_norm he1_norm
    (fun ω => by rw [he1_dot ω]; norm_num)
    (fun ω => by rw [he1_dot ω]; norm_num)
    (by simp [l0]; norm_num) (by simp [l0]; norm_num)
    (by rw [hXg_val]; norm_num) (by rw [hXg_val]; norm_num) (by rw [hXg_val]; norm_num)
    (by rw [hXg_val]; norm_num) (by rw [hXg_val]; norm_num)
    (by
      rw [hXg_val]
      have hmin : min (1 : ℝ) (1 / 2) = 1 / 2 := by norm_num
      rw [hmin]
      have : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
      rw [this]
      linarith [log_two_le_one])
    (by rw [hXg_val]; norm_num)
    (fun ω => by rw [he1_dot ω]; simp; norm_num)
  obtain ⟨z6, k6, b6, hb6, -, -, herr6, -, -⟩ := h6_thm
  exact ⟨⟨h1a, h1b⟩, ⟨h2_thm.1, h2_thm.2.2.2.1⟩,
    ⟨z3, k3, b3, hb3, hc3, herr3 ()⟩,
    ⟨z4, k4, b4, hb4, herr4 ()⟩,
    ⟨z5, k5, b5, hb5, herr5 ()⟩,
    ⟨z6, k6, b6, hb6, herr6 ()⟩⟩

end ImpurityComplexity.BosonGappedAndBits
