import ImpurityComplexity.WeightedPropagators
import ImpurityComplexity.Evolution

/-!
# Few excitations at all times (Lemma 5)

`ground_tail`: an impurity operator applied to the ground state creates, at all later times, fewer
than `K` excitations up to `exp (-(ΔK/2E) ln (Δ²K / (2e²vE)))`. `quench_tail` is the same for
factorized initial states.
-/

namespace ImpurityComplexity.GappedHam

open NormedSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (M : GappedHam E)

/-- `e^{-iHt}`. -/
noncomputable def U (t : ℝ) : E →L[ℂ] E := evol M.H t

lemma norm_U_apply (t : ℝ) (φ : E) : ‖M.U t φ‖ = ‖φ‖ := norm_evol_apply M.H_sa t φ

/-- Energy conservation. -/
lemma U_comm (t l : ℝ) : M.U t * exp (l • M.H) = exp (l • M.H) * M.U t :=
  (commute_exp (commute_exp (((Commute.refl M.H).smul_right _).smul_left _)).symm).symm.eq

lemma wt_add (a b : ℝ) : M.wt (a + b) = M.wt a * M.wt b := by
  rw [wt, add_smul, exp_add_commute (((Commute.refl M.N).smul_right b).smul_left a)]; rfl

lemma wt_zero : M.wt 0 = 1 := by simp [wt]

/-- A projection onto at least `K` excitations. -/
structure Cutoff (M : GappedHam E) where
  K : ℝ
  P : E →L[ℂ] E
  sa : star P = P
  idem : P * P = P
  comm : Commute M.N P
  comm_b : Commute M.Hb P
  comm_i : Commute M.Hi P
  ge : ∀ ψ, K * ‖P ψ‖ ^ 2 ≤ (⟪P ψ, M.N (P ψ)⟫_ℂ).re

variable {M}

lemma Cutoff.decay (Q : M.Cutoff) (a : ℝ) (ha : 0 ≤ a) :
    ‖Q.P * M.wt (-a)‖ ≤ Real.exp (-(a * Q.K)) := by
  let Y : ℝ → E →L[ℂ] E := fun s => Q.P * exp (s • -M.N)
  let G : ℝ → E →L[ℂ] E := fun _ => -(Q.P * M.N * Q.P) - Q.K • (1 - Q.P)
  have hY : ∀ s, HasDerivAt Y (G s * Y s) s := by
    intro s
    refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-M.N) s).const_mul Q.P).congr_deriv ?_
    have h1 : Q.P * M.N * Q.P * Q.P = Q.P * M.N := by
      rw [mul_assoc, Q.idem, mul_assoc, Q.comm.eq, ← mul_assoc, Q.idem]
    have h2 : (1 - Q.P) * Q.P = 0 := by rw [sub_mul, one_mul, Q.idem, sub_self]
    simp only [Y, G]
    rw [sub_mul, neg_mul (Q.P * M.N * Q.P), ← mul_assoc (Q.P * M.N * Q.P), h1, smul_mul_assoc, ← mul_assoc (1 - Q.P),
      h2, zero_mul, smul_zero, sub_zero]
    simp only [neg_mul, mul_neg, mul_assoc]
  have hG : ∀ s ψ, (⟪ψ, G s ψ⟫_ℂ).re ≤ -Q.K * ‖ψ‖ ^ 2 := by
    intro s ψ
    have hs : ∀ x y, ⟪x, Q.P y⟫_ℂ = ⟪Q.P x, y⟫_ℂ := fun x y => by
      have h := Q.sa
      rw [ContinuousLinearMap.star_eq_adjoint] at h
      nth_rewrite 2 [← h]; exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    have hn : (⟪ψ, Q.P ψ⟫_ℂ).re = ‖Q.P ψ‖ ^ 2 := by
      have h : Q.P ψ = Q.P (Q.P ψ) := (congrArg (fun X : E →L[ℂ] E => X ψ) Q.idem).symm
      rw [h, hs, ← h, inner_self_eq_norm_sq_to_K]; norm_cast
    have hψ : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have e : G s ψ = -(Q.P (M.N (Q.P ψ))) - (Q.K : ℂ) • (ψ - Q.P ψ) := rfl
    rw [e, inner_sub_right, inner_neg_right, inner_smul_right, inner_sub_right, hs,
      Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul, Complex.sub_re, hn, hψ]
    linarith [Q.ge ψ]
  have h := norm_le_of_growth (C := fun s => -Q.K * s) hY
    (fun s => by simpa using (hasDerivAt_id s).const_mul (-Q.K)) hG ha
  have h0 : ‖Y 0‖ ≤ 1 := by
    simp only [Y, zero_smul, exp_zero, mul_one]
    have h1 : ‖Q.P‖ * ‖Q.P‖ = ‖Q.P‖ := by
      have := CStarRing.norm_star_mul_self (x := Q.P)
      rw [Q.sa, Q.idem] at this; exact this.symm
    nlinarith [norm_nonneg Q.P]
  have e : Q.P * M.wt (-a) = Y a := by simp only [Y, wt, neg_smul, smul_neg]
  rw [e]
  refine h.trans ((mul_le_of_le_one_right (Real.exp_pos _).le h0).trans (le_of_eq ?_))
  congr 1; ring

/-- **General tail bound.** -/
theorem general_tail (Q : M.Cutoff) {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1) (hBN : Commute M.N B) (Φ : E)
    (s : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ‖Q.P (M.U s (B Φ))‖ ≤ Real.exp (-(l * M.Δ * Q.K) + M.v / M.Δ * Real.sinh (l * M.Δ)) *
      (Real.exp (l * M.Λ + M.v / M.W * Real.sinh (l * M.W)) * ‖M.wt (l * M.W) Φ‖) := by
  have h1 : ‖Q.P * exp (-(l • M.H))‖ ≤
      Real.exp (-(l * M.Δ * Q.K) + M.v / M.Δ * Real.sinh (l * M.Δ)) := by
    have e : Q.P * exp (-(l • M.H)) =
        (Q.P * M.wt (-(l * M.Δ))) * (M.wt (l * M.Δ) * exp (-(l • M.H))) := by
      rw [mul_assoc, ← mul_assoc (M.wt _), ← M.wt_add, neg_add_cancel, M.wt_zero, one_mul]
    rw [e, Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (Q.decay _ (by have := M.Δ_pos; positivity))
      (M.weighted_down hl) (norm_nonneg _) (Real.exp_pos _).le)
  have e : Q.P * (M.U s * B) = (Q.P * exp (-(l • M.H))) * (M.U s *
      ((exp (l • M.H) * M.wt (-(l * M.W))) * (B * M.wt (l * M.W)))) := by
    have e1 : (exp (l • M.H) * M.wt (-(l * M.W))) * (B * M.wt (l * M.W)) = exp (l • M.H) * B := by
      rw [← M.wt_commute hBN, mul_assoc, ← mul_assoc (M.wt (-(l * M.W))), ← M.wt_add,
        neg_add_cancel, M.wt_zero, one_mul]
    rw [e1, ← mul_assoc (M.U s), M.U_comm, mul_assoc, ← mul_assoc (exp _) (exp _ * _),
      ← mul_assoc (exp _) (exp _), exp_neg_mul_exp, one_mul]
  have e2 : Q.P (M.U s (B Φ)) = (Q.P * exp (-(l • M.H))) (M.U s
      ((exp (l • M.H) * M.wt (-(l * M.W))) (B (M.wt (l * M.W) Φ)))) :=
    congrArg (fun X : E →L[ℂ] E => X Φ) e
  rw [e2]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1 ?_ (norm_nonneg _)
    (Real.exp_pos _).le)
  rw [M.norm_U_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (M.weighted_up hl) ?_
    (norm_nonneg _) (Real.exp_pos _).le)
  exact (B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hB)

/-- The ground state has few excitations. -/
theorem ground_weight {Φ : E} {e₀ : ℝ} (hΦ : M.H Φ = (e₀ : ℂ) • Φ) (he : e₀ ≤ 0) {a : ℝ}
    (ha : 0 ≤ a) : ‖M.wt a Φ‖ ≤ Real.exp (M.v / M.Δ * Real.sinh a) * ‖Φ‖ := by
  have hΔ := M.Δ_pos
  set l := a / M.Δ with hl
  have hla : l * M.Δ = a := by rw [hl]; field_simp
  have hl0 : 0 ≤ l := by positivity
  -- `e^{-lH} Φ = e^{-l e₀} Φ`
  have h1 : exp (-(l • M.H)) Φ = (Real.exp (-(l * e₀)) : ℂ) • Φ := by
    have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-(l • M.H))).mapL
      (ContinuousLinearMap.apply ℂ E Φ)
    have hp : ∀ n : ℕ, ((-(l • M.H)) ^ n) Φ = ((-(l * e₀) : ℝ) : ℂ) ^ n • Φ := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        show ((-(l • M.H)) ^ n) (-(l • M.H Φ)) = _
        rw [hΦ]
        have : -(l • (e₀ : ℂ) • Φ) = ((-(l * e₀) : ℝ) : ℂ) • Φ := by
          rw [← Complex.coe_smul, smul_smul, ← neg_smul]; congr 1; push_cast; ring
        rw [this, map_smul, ih, smul_smul, pow_succ, mul_comm]
    have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-(l * e₀) : ℝ) : ℂ)).smul_const Φ
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at h3
    refine h2.unique ?_
    convert h3 using 2 with n
    show ((n.factorial : ℂ))⁻¹ • ((-(l • M.H)) ^ n) Φ = _
    rw [hp, smul_smul, smul_eq_mul]
  have h2 : M.wt a Φ = (Real.exp (l * e₀) : ℂ) • (M.wt (l * M.Δ) * exp (-(l • M.H))) Φ := by
    show _ = (Real.exp (l * e₀) : ℂ) • M.wt (l * M.Δ) (exp (-(l • M.H)) Φ)
    rw [h1, map_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, hla]; simp
  rw [h2, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h3 : Real.exp (l * e₀) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hl0 he)
  refine (mul_le_of_le_one_left (norm_nonneg _) h3).trans ?_
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have := M.weighted_down hl0
  rw [hla] at this ⊢
  gcongr

/-- **Lemma 5(a).** Excitation tail of the correlated ground state. -/
theorem ground_tail (Q : M.Cutoff) (hv : 0 < M.v) {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1)
    (hBN : Commute M.N B) {Φ : E} (hΦ1 : ‖Φ‖ = 1) {e₀ : ℝ} (hΦ : M.H Φ = (e₀ : ℂ) • Φ)
    (he : e₀ ≤ 0) (hK1 : 2 * M.Λ / M.Δ ≤ Q.K) (hK2 : 2 * M.v * M.W / M.Δ ^ 2 ≤ Q.K) (s : ℝ) :
    ‖Q.P (M.U s (B Φ))‖ ≤ Real.exp (-(M.Δ * Q.K / (2 * M.W) *
      Real.log (M.Δ ^ 2 * Q.K / (2 * Real.exp 1 ^ 2 * M.v * M.W)))) := by
  have hΔ := M.Δ_pos
  have hW := M.W_pos
  have hK : 0 < Q.K := lt_of_lt_of_le (by positivity) hK2
  set r := M.Δ ^ 2 * Q.K / (2 * M.v * M.W) with hr
  have hr1 : 1 ≤ r := by
    rw [hr, one_le_div (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hK2; linarith
  set x := Real.log r with hx
  have hx0 : 0 ≤ x := Real.log_nonneg hr1
  have hlog : Real.log (M.Δ ^ 2 * Q.K / (2 * Real.exp 1 ^ 2 * M.v * M.W)) = x - 2 := by
    have : M.Δ ^ 2 * Q.K / (2 * Real.exp 1 ^ 2 * M.v * M.W) = r / Real.exp 1 ^ 2 := by
      rw [hr]; field_simp
    rw [this, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp, ← hx]; norm_num
  set l := x / M.W with hl
  have hl0 : 0 ≤ l := by positivity
  have hlW : l * M.W = x := by rw [hl]; field_simp
  have h := general_tail Q hB hBN Φ s hl0
  have hg := ground_weight hΦ he hx0
  rw [hΦ1, mul_one] at hg
  rw [hlW] at h
  refine h.trans ?_
  calc _ ≤ Real.exp (-(l * M.Δ * Q.K) + M.v / M.Δ * Real.sinh (l * M.Δ)) *
        (Real.exp (l * M.Λ + M.v / M.W * Real.sinh x) *
          Real.exp (M.v / M.Δ * Real.sinh x)) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, hlog]
      refine Real.exp_le_exp.mpr ?_
      have hs0 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx0
      have hs : Real.sinh x ≤ r / 2 := by
        rw [Real.sinh_eq, hx, Real.exp_log (by linarith)]
        have := Real.exp_pos (-Real.log r); linarith
      have hs1 : Real.sinh (l * M.Δ) ≤ Real.sinh x := Real.sinh_le_sinh.mpr (by
        rw [← hlW]; exact mul_le_mul_of_nonneg_left M.Δ_le hl0)
      have hvW : M.v / M.W ≤ M.v / M.Δ := by have := M.Δ_le; gcongr
      have hvr : M.v / M.Δ * r = M.Δ * Q.K / (2 * M.W) := by rw [hr]; field_simp
      have h1 : M.v / M.Δ * Real.sinh (l * M.Δ) ≤ M.v / M.Δ * (r / 2) := by
        gcongr; exact hs1.trans hs
      have h2 : M.v / M.W * Real.sinh x ≤ M.v / M.Δ * (r / 2) :=
        mul_le_mul hvW hs hs0 (by positivity)
      have h3 : M.v / M.Δ * Real.sinh x ≤ M.v / M.Δ * (r / 2) := by gcongr
      have h4 : l * M.Λ ≤ l * (M.Δ * Q.K / 2) := by
        gcongr; rw [div_le_iff₀ hΔ] at hK1; linarith
      have h5 : l * (M.Δ * Q.K / 2) = M.Δ * Q.K / (2 * M.W) * x := by rw [hl]; field_simp
      have h6 : 0 ≤ M.Δ * Q.K / (2 * M.W) := by positivity
      nlinarith

/-- A state evolved from the bath vacuum has few excitations. -/
theorem quench_weight {φ : E} (hφ : ‖φ‖ = 1) (hN : M.N φ = 0) (s : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ‖M.wt (μ * M.Δ) (M.U s φ)‖ ≤ Real.exp (M.v / M.Δ * Real.sinh (μ * M.Δ)) *
      Real.exp (μ * M.Λ + M.v / M.W * Real.sinh (μ * M.W)) := by
  have hw : ∀ a : ℝ, M.wt a φ = φ := by
    intro a
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (a • M.N)).mapL
      (ContinuousLinearMap.apply ℂ E φ)
    refine h.unique ?_
    have h2 := hasSum_ite_eq (0 : ℕ) φ
    convert h2 using 2 with n
    show ((n.factorial : ℂ))⁻¹ • ((a • M.N) ^ n) φ = _
    rcases n with _ | n
    · simp
    · rw [pow_succ]
      show _ • ((a • M.N) ^ n) (a • M.N φ) = _
      rw [hN]; simp
  have e : M.wt (μ * M.Δ) * M.U s * M.wt 0 = (M.wt (μ * M.Δ) * exp (-(μ • M.H))) * M.U s *
      (exp (μ • M.H) * M.wt (-(μ * M.W))) * M.wt (μ * M.W) := by
    rw [mul_assoc _ (exp (μ • M.H) * _), mul_assoc (exp (μ • M.H)), ← M.wt_add, neg_add_cancel,
      M.wt_zero, mul_one, mul_one, mul_assoc _ (M.U s), M.U_comm, mul_assoc, ← mul_assoc (exp _),
      exp_neg_mul_exp, one_mul]
  have e1 : M.wt (μ * M.Δ) (M.U s φ) = (M.wt (μ * M.Δ) * exp (-(μ • M.H))) (M.U s
      ((exp (μ • M.H) * M.wt (-(μ * M.W))) φ)) := by
    have := congrArg (fun X : E →L[ℂ] E => X φ) e
    have h2 : M.wt (μ * M.Δ) (M.U s (M.wt 0 φ)) = (M.wt (μ * M.Δ) * exp (-(μ • M.H))) (M.U s
      ((exp (μ • M.H) * M.wt (-(μ * M.W))) (M.wt (μ * M.W) φ))) := this
    rwa [hw, hw] at h2
  rw [e1]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (M.weighted_down hμ) ?_
    (norm_nonneg _) (Real.exp_pos _).le)
  rw [M.norm_U_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [hφ, mul_one]; exact M.weighted_up hμ

/-- **Lemma 5(b).** Excitation tail after a quench: the state starts in the bath vacuum, evolves for
    a time `s'`, is hit by an impurity operator and evolves for a time `s`. -/
theorem quench_tail (Q : M.Cutoff) (hv : 0 < M.v) (hΛ : 0 ≤ M.Λ) {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1)
    (hBN : Commute M.N B) {φ : E} (hφ : ‖φ‖ = 1) (hN : M.N φ = 0) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ M.Δ ^ 3 / (2 * M.v * M.W ^ 2)) (hK1 : 1 ≤ κ * Q.K)
    (hK2 : 4 * M.Λ * M.W / M.Δ ^ 2 ≤ Q.K) (s s' : ℝ) :
    ‖Q.P (M.U s (B (M.U s' φ)))‖ ≤
      Real.exp (-(M.Δ ^ 2 / M.W ^ 2 * Q.K * (Real.log (κ * Q.K) / 2 - 1))) := by
  have hΔ := M.Δ_pos
  have hW := M.W_pos
  have hK : 0 < Q.K := by
    by_contra h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hκ.le (not_lt.mp h)]
  set x := Real.log (κ * Q.K) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg hK1
  set μ := x / M.W with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμW : μ * M.W = x := by rw [hμ]; field_simp
  set l := μ * M.Δ / M.W with hl
  have hl0 : 0 ≤ l := by positivity
  have hlW : l * M.W = μ * M.Δ := by rw [hl]; field_simp
  have hlμ : l ≤ μ := by
    rw [hl, div_le_iff₀ hW]; exact mul_le_mul_of_nonneg_left M.Δ_le hμ0
  have h := general_tail Q hB hBN (M.U s' φ) s hl0
  have hg := M.quench_weight hφ hN s' hμ0
  rw [hlW] at h
  rw [hμW] at hg
  refine h.trans ?_
  calc _ ≤ Real.exp (-(l * M.Δ * Q.K) + M.v / M.Δ * Real.sinh (l * M.Δ)) *
        (Real.exp (l * M.Λ + M.v / M.W * Real.sinh (μ * M.Δ)) *
          (Real.exp (M.v / M.Δ * Real.sinh (μ * M.Δ)) *
            Real.exp (μ * M.Λ + M.v / M.W * Real.sinh x))) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hs : Real.sinh x ≤ κ * Q.K / 2 := by
        rw [Real.sinh_eq, hx, Real.exp_log (by linarith)]
        have := Real.exp_pos (-Real.log (κ * Q.K)); linarith
      have hx1 : μ * M.Δ ≤ x := by rw [← hμW]; exact mul_le_mul_of_nonneg_left M.Δ_le hμ0
      have hs1 : Real.sinh (μ * M.Δ) ≤ κ * Q.K / 2 := (Real.sinh_le_sinh.mpr hx1).trans hs
      have hs2 : Real.sinh (l * M.Δ) ≤ κ * Q.K / 2 :=
        (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_right hlμ hΔ.le)).trans hs1
      have hvW : M.v / M.W ≤ M.v / M.Δ := by have := M.Δ_le; gcongr
      have h0 : 0 ≤ κ * Q.K / 2 := by positivity
      have hvΔ : 0 ≤ M.v / M.Δ := by positivity
      have hvW0 : 0 ≤ M.v / M.W := by positivity
      have a1 := mul_le_mul_of_nonneg_left hs2 hvΔ
      have a2 := (mul_le_mul_of_nonneg_left hs1 hvW0).trans (mul_le_mul_of_nonneg_right hvW h0)
      have a3 := mul_le_mul_of_nonneg_left hs1 hvΔ
      have a4 := (mul_le_mul_of_nonneg_left hs hvW0).trans (mul_le_mul_of_nonneg_right hvW h0)
      have a5 : l * M.Λ ≤ μ * M.Λ := mul_le_mul_of_nonneg_right hlμ hΛ
      have a6 : 2 * (μ * M.Λ) ≤ M.Δ ^ 2 / M.W ^ 2 * Q.K * (x / 2) := by
        rw [div_le_iff₀ (by positivity)] at hK2
        have e : M.Δ ^ 2 / M.W ^ 2 * Q.K * (x / 2) = (Q.K * M.Δ ^ 2) * (x / (2 * M.W ^ 2)) := by
          field_simp
        have e' : 2 * (μ * M.Λ) = (4 * M.Λ * M.W) * (x / (2 * M.W ^ 2)) := by
          rw [hμ]; field_simp; ring
        rw [e, e']; exact mul_le_mul_of_nonneg_right hK2 (by positivity)
      have a7 : 4 * (M.v / M.Δ * (κ * Q.K / 2)) ≤ M.Δ ^ 2 / M.W ^ 2 * Q.K := by
        have e : 4 * (M.v / M.Δ * (κ * Q.K / 2)) = κ * (2 * M.v * Q.K / M.Δ) := by field_simp; ring
        have e' : M.Δ ^ 2 / M.W ^ 2 * Q.K =
            M.Δ ^ 3 / (2 * M.v * M.W ^ 2) * (2 * M.v * Q.K / M.Δ) := by field_simp
        rw [e, e']; exact mul_le_mul_of_nonneg_right hκ1 (by positivity)
      have a8 : l * M.Δ * Q.K = M.Δ ^ 2 / M.W ^ 2 * Q.K * x := by rw [hl, hμ]; field_simp
      linarith

end ImpurityComplexity.GappedHam
