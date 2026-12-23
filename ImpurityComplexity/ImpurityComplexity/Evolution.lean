import ImpurityComplexity.ExpLemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Unitary evolution and traces against projections
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open NormedSpace
open scoped InnerProductSpace

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `e^{-iHt}`. -/
noncomputable def evol (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E := exp ((-(t : ℂ) * Complex.I) • H)

lemma evol_mem {H : E →L[ℂ] E} (hH : star H = H) (t : ℝ) : evol H t ∈ unitary (E →L[ℂ] E) := by
  refine exp_unitary (skewAdjoint.mem_iff.mpr ?_)
  rw [star_smul, hH, ← neg_smul]
  congr 1
  simp

lemma evol_zero (H : E →L[ℂ] E) : evol H 0 = 1 := by simp [evol]

lemma evol_neg_mul (H : E →L[ℂ] E) (t : ℝ) : evol H (-t) * evol H t = 1 := by
  have : (-((-t : ℝ) : ℂ) * Complex.I) • H = -((-(t : ℂ) * Complex.I) • H) := by
    rw [← neg_smul]; congr 1; push_cast; ring
  rw [evol, this]; exact exp_neg_mul_exp _

lemma evol_mul_neg (H : E →L[ℂ] E) (t : ℝ) : evol H t * evol H (-t) = 1 := by
  simpa using evol_neg_mul H (-t)

lemma star_evol {H : E →L[ℂ] E} (hH : star H = H) (t : ℝ) : star (evol H t) = evol H (-t) := by
  have h := (Unitary.mem_iff.mp (evol_mem hH t)).1
  calc star (evol H t) = star (evol H t) * (evol H t * evol H (-t)) := by
        rw [evol_mul_neg, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

lemma norm_evol_apply {H : E →L[ℂ] E} (hH : star H = H) (t : ℝ) (φ : E) :
    ‖evol H t φ‖ = ‖φ‖ := by
  have h := (Unitary.mem_iff.mp (evol_mem hH t)).1
  have h1 : ⟪evol H t φ, evol H t φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    exact congrArg (fun X : E →L[ℂ] E => ⟪φ, X φ⟫_ℂ) h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖evol H t φ‖ ^ 2 = ‖φ‖ ^ 2 := by exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

lemma hasDerivAt_evol (H : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (evol H) (-Complex.I • (H * evol H t)) t := by
  have e : evol H = fun t : ℝ => exp (t • (-Complex.I • H)) := by
    ext1 t; rw [evol, ← Complex.coe_smul, smul_smul]; congr 2; ring
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Complex.I • H) t
  rw [e]
  convert h using 1
  simp only [smul_mul_assoc]

lemma evol_comm (H : E →L[ℂ] E) (t : ℝ) : H * evol H t = evol H t * H :=
  (commute_exp ((Commute.refl H).smul_right _)).eq

end Evolution

section Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- Trace of a continuous linear map. -/
noncomputable def tr (X : E →L[ℂ] E) : ℂ := LinearMap.trace ℂ E (X : E →ₗ[ℂ] E)

lemma tr_eq_sum (X : E →L[ℂ] E) :
    tr X = ∑ i, ⟪stdOrthonormalBasis ℂ E i, X (stdOrthonormalBasis ℂ E i)⟫_ℂ :=
  LinearMap.trace_eq_sum_inner _ _

lemma tr_mul_comm (X Y : E →L[ℂ] E) : tr (X * Y) = tr (Y * X) :=
  LinearMap.trace_mul_comm ℂ (X : E →ₗ[ℂ] E) (Y : E →ₗ[ℂ] E)

lemma tr_sub (X Y : E →L[ℂ] E) : tr (X - Y) = tr X - tr Y := by
  rw [tr, tr, tr, ← map_sub]; rfl

lemma tr_add (X Y : E →L[ℂ] E) : tr (X + Y) = tr X + tr Y := by
  rw [tr, tr, tr, ← map_add]; rfl

/-- `Σ_i ‖X e_i‖²`. -/
noncomputable def hs (X : E →L[ℂ] E) : ℝ := ∑ i, ‖X (stdOrthonormalBasis ℂ E i)‖ ^ 2

lemma hs_nonneg (X : E →L[ℂ] E) : 0 ≤ hs X := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma tr_star_mul (X Y : E →L[ℂ] E) :
    tr (star X * Y) = ∑ i, ⟪X (stdOrthonormalBasis ℂ E i), Y (stdOrthonormalBasis ℂ E i)⟫_ℂ := by
  rw [tr_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

lemma tr_star_mul_self (X : E →L[ℂ] E) : tr (star X * X) = hs X := by
  rw [tr_star_mul, hs]; push_cast
  exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq_to_K _

/-- Cauchy–Schwarz for the trace. -/
lemma norm_tr_star_mul_le (X Y : E →L[ℂ] E) : ‖tr (star X * Y)‖ ≤ √(hs X) * √(hs Y) := by
  rw [tr_star_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _).trans ?_)
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma hs_le {X Y : E →L[ℂ] E} {c : ℝ} (h : ∀ ψ, ‖X ψ‖ ≤ c * ‖Y ψ‖) :
    hs X ≤ c ^ 2 * hs Y := by
  rw [hs, hs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

lemma hs_proj {P : E →L[ℂ] E} (hs' : star P = P) (hi : P * P = P) : (hs P : ℂ) = tr P := by
  rw [← tr_star_mul_self, hs', hi]

/-- A quadratic-form bound on the range of a projection bounds the trace against it. -/
lemma norm_tr_proj_le {P Y : E →L[ℂ] E} (hP : star P = P) (hi : P * P = P) {c : ℝ}
    (h : ∀ ψ, ‖⟪P ψ, Y (P ψ)⟫_ℂ‖ ≤ c * ‖P ψ‖ ^ 2) : ‖tr (P * Y)‖ ≤ c * hs P := by
  have e : tr (P * Y) = tr (star P * (Y * P)) := by
    rw [hP, ← mul_assoc, tr_mul_comm (P * Y) P, ← mul_assoc, hi]
  rw [e, tr_star_mul, hs, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h _)

/-- **Two projections of equal rank.** If `P'` nearly contains the range of `P`, then the traces
    against any contraction agree up to `2 κ` per dimension. -/
theorem norm_tr_proj_sub_le {P P' X : E →L[ℂ] E} (hP : star P = P) (hi : P * P = P)
    (hP' : star P' = P') (hi' : P' * P' = P') (hm : tr P' = tr P) (hX : ‖X‖ ≤ 1) {κ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ ψ, ‖((1 - P') * P) ψ‖ ≤ κ * ‖P ψ‖) :
    ‖tr (P * X) - tr (P' * X)‖ ≤ 2 * κ * hs P := by
  have hc : star (1 - P') = 1 - P' := by rw [star_sub, star_one, hP']
  have hc' : star (1 - P) = 1 - P := by rw [star_sub, star_one, hP]
  have hci : (1 - P') * (1 - P') = 1 - P' := by
    rw [mul_sub, sub_mul, sub_mul, hi']; simp
  have hci' : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, sub_mul, sub_mul, hi]; simp
  have hXs : ‖star X‖ ≤ 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]; exact hX
  have hcontr : ∀ {Z : E →L[ℂ] E}, ‖Z‖ ≤ 1 → ∀ {R : E →L[ℂ] E}, hs (Z * R) ≤ hs R := by
    intro Z hZ R
    have := hs_le (X := Z * R) (Y := R) (c := 1) (fun ψ => (Z.le_opNorm (R ψ)).trans (by gcongr))
    simpa using this
  have hsP' : hs P' = hs P := by
    have := (hs_proj hP' hi').trans (hm.trans (hs_proj hP hi).symm); exact_mod_cast this
  have h1 : hs ((1 - P') * P) ≤ κ ^ 2 * hs P := hs_le h
  have h2 : hs ((1 - P) * P') = hs ((1 - P') * P) := by
    have e1 : (hs ((1 - P) * P') : ℂ) = tr P' - tr (P * P') := by
      rw [← tr_star_mul_self, star_mul, hc', hP', mul_assoc, ← mul_assoc (1 - P), hci',
        tr_mul_comm, mul_assoc, hi', sub_mul, one_mul, tr_sub]
    have e2 : (hs ((1 - P') * P) : ℂ) = tr P - tr (P' * P) := by
      rw [← tr_star_mul_self, star_mul, hc, hP, mul_assoc, ← mul_assoc (1 - P'), hci,
        tr_mul_comm, mul_assoc, hi, sub_mul, one_mul, tr_sub]
    have : (hs ((1 - P) * P') : ℂ) = hs ((1 - P') * P) := by rw [e1, e2, hm, tr_mul_comm P P']
    exact_mod_cast this
  have hs0 := hs_nonneg P
  have key : √(κ ^ 2 * hs P) * √(hs P) = κ * hs P := by
    rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ, mul_assoc, Real.mul_self_sqrt hs0]
  have t1 : ‖tr (P * (1 - P') * X)‖ ≤ κ * hs P := by
    have e : tr (P * (1 - P') * X) = tr (star ((1 - P') * P) * (X * P)) := by
      rw [star_mul, hP, hc, ← mul_assoc, tr_mul_comm _ P, ← mul_assoc, ← mul_assoc, hi]
    rw [e, ← key]
    exact (norm_tr_star_mul_le _ _).trans (mul_le_mul (Real.sqrt_le_sqrt h1)
      (Real.sqrt_le_sqrt (hcontr hX)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have t2 : ‖tr ((1 - P) * P' * X)‖ ≤ κ * hs P := by
    have e : tr ((1 - P) * P' * X) = tr (star (star X * P') * ((1 - P) * P')) := by
      rw [star_mul, star_star, hP', tr_mul_comm (P' * X), mul_assoc (1 - P) P' (P' * X), ← mul_assoc P' P' X, hi',
        ← mul_assoc]
    rw [e, ← key, mul_comm (√(κ ^ 2 * _))]
    exact (norm_tr_star_mul_le _ _).trans (mul_le_mul
      (Real.sqrt_le_sqrt ((hcontr hXs).trans hsP'.le)) (Real.sqrt_le_sqrt (h2.le.trans h1))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have e : tr (P * X) - tr (P' * X) = tr (P * (1 - P') * X) - tr ((1 - P) * P' * X) := by
    rw [← tr_sub, ← tr_sub]; congr 1; noncomm_ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith

end Trace

end ImpurityComplexity
