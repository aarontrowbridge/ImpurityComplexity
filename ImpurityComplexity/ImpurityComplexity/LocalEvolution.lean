import ImpurityComplexity.ImpurityCommutator
import ImpurityComplexity.ExpLemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Complex-time evolution of an impurity operator

In a quantum impurity model `‖e^{wH} A e^{-wH}‖ ≤ 2` for `|w| ≤ 1/(2Λ)`, independent of the bath
size. This gives the strip of analyticity used for the continuation in time.
-/

namespace ImpurityComplexity

open NormedSpace

section Conjugation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- `e^{X} y e^{-X} = ∑ ad_X^n(y) / n!`. -/
theorem hasSum_conj (X y : A) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (ImpurityModel.adj X ^ n) y)
      (exp X * y * exp (-X)) := by
  let L : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A X
  let R : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A).flip (-X)
  have hLp : ∀ n a, (L ^ n) a = X ^ n * a := by
    intro n; induction n with
    | zero => intro a; simp
    | succ n ih => intro a; rw [pow_succ]; show (L ^ n) (X * a) = _; rw [ih, pow_succ, mul_assoc]
  have hRp : ∀ n a, (R ^ n) a = a * (-X) ^ n := by
    intro n; induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a; rw [pow_succ]; show (R ^ n) (a * -X) = _; rw [ih, pow_succ', ← mul_assoc]
  have hL : ∀ a, exp L a = exp X * a := by
    intro a
    have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) L).mapL (ContinuousLinearMap.apply ℂ A a)
    have h2 := (exp_series_hasSum_exp' (𝕂 := ℂ) X).mul_right a
    refine h1.unique ?_
    convert h2 using 2 with n
    simp [hLp]
  have hR : ∀ a, exp R a = a * exp (-X) := by
    intro a
    have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) R).mapL (ContinuousLinearMap.apply ℂ A a)
    have h2 := (exp_series_hasSum_exp' (𝕂 := ℂ) (-X)).mul_left a
    refine h1.unique ?_
    convert h2 using 2 with n
    show ((n.factorial : ℂ))⁻¹ • (R ^ n) a = _
    rw [hRp, mul_smul_comm]
  have hc : Commute L R := by
    ext a
    show X * (a * -X) = X * a * -X
    rw [mul_assoc]
  have hadj : ∀ n, ((L + R) ^ n) y = (ImpurityModel.adj X ^ n) y := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      show X * ((L + R) ^ n) y + ((L + R) ^ n) y * -X = ImpurityModel.adj X ((ImpurityModel.adj X ^ n) y)
      rw [ih, ImpurityModel.adj_apply]
      rw [mul_neg, sub_eq_add_neg]
  have h := (exp_series_hasSum_exp' (𝕂 := ℂ) (L + R)).mapL (ContinuousLinearMap.apply ℂ A y)
  rw [exp_add_commute hc] at h
  convert h using 1
  · ext n; simp [hadj]
  · show _ = exp L (exp R y)
    rw [hL, hR, mul_assoc]

end Conjugation

namespace ImpurityModel

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
  [CompleteSpace A] [Nontrivial A]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- **Complex-time evolution.** `‖e^{wH} O e^{-wH}‖ ≤ 2` for every impurity contraction `O` and
    `|w| Λ ≤ 1/2`. -/
theorem norm_evolution_le_two (M : ImpurityModel A V ι) {Λi E : ℝ}
    (hHi : ‖M.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : A)‖ ≤ Λi / 2)
    (hE : ∀ x, ‖M.h x‖ ≤ E * ‖x‖) (hE0 : 0 ≤ E) {O : A} (hO : O ∈ M.imp) (hO1 : ‖O‖ ≤ 1) {w : ℂ}
    (hw : ‖w‖ * max (Λi + 4 * ∑ α, ‖M.hyb α‖) (E + ∑ α, ‖M.hyb α‖) ≤ 1 / 2) :
    ‖exp (w • M.H) * O * exp (-(w • M.H))‖ ≤ 2 := by
  set Λ := max (Λi + 4 * ∑ α, ‖M.hyb α‖) (E + ∑ α, ‖M.hyb α‖) with hΛ
  have hΛ0 : 0 ≤ Λ :=
    (add_nonneg hE0 (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (le_max_right _ _)
  have hs := hasSum_conj (w • M.H) O
  have hadj : ∀ n, (adj (w • M.H) ^ n) O = w ^ n • (adj M.H ^ n) O := by
    have h1 : adj (w • M.H) = w • adj M.H := by
      ext y; simp only [adj_apply, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub]
    intro n; rw [h1, smul_pow, LinearMap.smul_apply]
  have hg : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ n) 2 := hasSum_geometric_two
  rw [← hs.tsum_eq]
  refine tsum_of_norm_bounded hg fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [hadj, norm_smul, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
  calc (n.factorial : ℝ)⁻¹ * (‖w‖ ^ n * ‖(adj M.H ^ n) O‖)
      ≤ (n.factorial : ℝ)⁻¹ * (‖w‖ ^ n * (n.factorial * Λ ^ n)) := by
        gcongr; exact nested_commutator_le M hHi hE hE0 hO hO1 n
    _ = (‖w‖ * Λ) ^ n := by rw [mul_pow]; field_simp
    _ ≤ (1 / 2) ^ n := by gcongr

end ImpurityModel

end ImpurityComplexity
