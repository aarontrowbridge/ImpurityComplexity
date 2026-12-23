import ImpurityComplexity.TruncationPerturbed

/-!
# Truncation of a matrix element with two operators

`two_point`: the matrix element `⟨U(u)U(t')φ, A U(u) B U(t')φ⟩` changes little when the evolution
is restricted to states with few excitations.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma evol_add (H : E →L[ℂ] E) (s t : ℝ) (φ : E) : evol H (s + t) φ = evol H s (evol H t φ) := by
  have hc : Commute ((-(s : ℂ) * Complex.I) • H) ((-(t : ℂ) * Complex.I) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  have : evol H (s + t) = evol H s * evol H t := by
    rw [evol, evol, evol, ← exp_add_commute hc, ← add_smul]
    congr 2; push_cast; ring
  rw [this]; rfl

lemma norm_apply_le_of {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) (ψ : E) : ‖X ψ‖ ≤ ‖ψ‖ :=
  (X.le_opNorm ψ).trans (mul_le_of_le_one_left (norm_nonneg _) hX)

lemma pair_diff {A : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) {x x' z z' : E} {r a b : ℝ} (hx : ‖x - x'‖ ≤ a)
    (hz : ‖z - z'‖ ≤ b) (nx : ‖x'‖ ≤ r) (nz : ‖z‖ ≤ r) :
    ‖⟪x, A z⟫_ℂ - ⟪x', A z'⟫_ℂ‖ ≤ (a + b) * r := by
  have e3 : ⟪x, A z⟫_ℂ - ⟪x', A z'⟫_ℂ = ⟪x - x', A z⟫_ℂ + ⟪x', A (z - z')⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  have b1 : ‖⟪x - x', A z⟫_ℂ‖ ≤ a * r :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hx ((norm_apply_le_of hA _).trans nz) (norm_nonneg _)
      ((norm_nonneg _).trans hx))
  have b2 : ‖⟪x', A (z - z')⟫_ℂ‖ ≤ r * b :=
    (norm_inner_le_norm _ _).trans (mul_le_mul nx ((norm_apply_le_of hA _).trans hz) (norm_nonneg _)
      ((norm_nonneg _).trans nx))
  refine (add_le_add b1 b2).trans_eq ?_
  ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {M : GappedHam E} {Q : M.Cutoff} (T : GappedHam.Truncation Q F)

lemma GappedHam.Truncation.cut_apply (X : E →L[ℂ] E) (ψ : F) :
    T.cut X ψ = adjoint T.J (X (T.J ψ)) := rfl

/-- The truncation changes a matrix element of two operators, evolved for the times `t'` and `u`, by
    little if the states with one and no operator have small weight above the cutoff. -/
theorem GappedHam.Truncation.two_point {A B : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {φ : E}
    {τ u t' : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t') (h1 : ∀ s, ‖Q.P (M.U s φ)‖ ≤ τ * ‖φ‖)
    (h2 : ∀ s, ‖Q.P (M.U s (B (M.U t' φ)))‖ ≤ τ * ‖φ‖) :
    ‖⟪M.U u (M.U t' φ), A (M.U u (B (M.U t' φ)))⟫_ℂ -
      ⟪evol T.HK u (evol T.HK t' (adjoint T.J φ)),
        T.cut A (evol T.HK u (T.cut B (evol T.HK t' (adjoint T.J φ))))⟫_ℂ‖ ≤
      (3 * τ + 2 * (u + t') * (M.v * τ)) * ‖φ‖ ^ 2 := by
  have hy : ‖M.U t' φ - T.J (evol T.HK t' (adjoint T.J φ))‖ ≤ τ * ‖φ‖ + t' * (M.v * (τ * ‖φ‖)) := by
    have := T.truncation h1 t'; rwa [abs_of_nonneg ht] at this
  have hx : ‖M.U u (M.U t' φ) - T.J (evol T.HK u (evol T.HK t' (adjoint T.J φ)))‖ ≤
      τ * ‖φ‖ + (u + t') * (M.v * (τ * ‖φ‖)) := by
    have := T.truncation h1 (u + t')
    rwa [abs_of_nonneg (add_nonneg hu ht), GappedHam.U, evol_add, evol_add] at this
  have hz : ‖M.U u (B (M.U t' φ)) -
      T.J (evol T.HK u (adjoint T.J (B (T.J (evol T.HK t' (adjoint T.J φ))))))‖ ≤
      τ * ‖φ‖ + u * (M.v * (τ * ‖φ‖)) + (τ * ‖φ‖ + t' * (M.v * (τ * ‖φ‖))) := by
    have h3 := T.truncation h2 u
    rw [abs_of_nonneg hu] at h3
    have e : ∀ y y' : E, M.U u (B y) - T.J (evol T.HK u (adjoint T.J (B y'))) =
        (M.U u (B y) - T.J (evol T.HK u (adjoint T.J (B y)))) +
        T.J (evol T.HK u (adjoint T.J (B (y - y')))) := by
      intro y y'
      rw [map_sub, map_sub, map_sub, map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add h3 ?_)
    rw [T.norm_J, norm_evol_apply T.HK_sa]
    exact ((T.norm_Jd _).trans (norm_apply_le_of hB _)).trans hy
  have nx : ‖T.J (evol T.HK u (evol T.HK t' (adjoint T.J φ)))‖ ≤ ‖φ‖ := by
    rw [T.norm_J, norm_evol_apply T.HK_sa, norm_evol_apply T.HK_sa]; exact T.norm_Jd φ
  have nz : ‖M.U u (B (M.U t' φ))‖ ≤ ‖φ‖ := by
    rw [M.norm_U_apply]; refine (norm_apply_le_of hB _).trans_eq (M.norm_U_apply _ _)
  rw [T.cut_apply, T.cut_apply, adjoint_inner_right]
  refine (pair_diff hA hx hz nx nz).trans_eq ?_
  ring

end ImpurityComplexity
