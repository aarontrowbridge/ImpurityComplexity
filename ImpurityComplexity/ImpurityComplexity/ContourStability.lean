import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Contour stability

Around the exact, positive point the normalized correlators are bounded by one
(`thermal_correlator_le`). Hence the perturbation series in the kernel error `δK` is dominated by
`exp ‖δK‖_ℓ¹ - 1`, for the numerator and the denominator alike, and the ratio moves by at most
`4 ‖δK‖_ℓ¹` once `‖δK‖_ℓ¹ ≤ 1/4`. The approximate kernel need not be physical.
-/

namespace ImpurityComplexity

/-- Elementary exponential bound: for `0 ≤ x ≤ 1/4`, `exp x - 1 ≤ (4/3) * x`. -/
lemma exp_sub_one_le_four_thirds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ (1 : ℝ) / 4) :
    Real.exp x - 1 ≤ (4 : ℝ) / 3 * x := by
  have h1 : Real.exp x ≤ 1 + x + x ^ 2 := by
    have h := Real.exp_bound' hx0 (by linarith : x ≤ 1) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ] at h
    nlinarith [sq_nonneg x]
  nlinarith

/-- Ratio step, for complex `N, N_tilde, Z_tilde` and a positive exact `Z`. -/
theorem ratio_stability
    {N N_tilde Z_tilde : ℂ} {Z ε : ℝ}
    (hZ : 0 < Z) (hε0 : 0 ≤ ε) (hε1 : ε ≤ (1 : ℝ) / 4)
    (hG : ‖N / (Z : ℂ)‖ ≤ 1)
    (hN : ‖N_tilde - N‖ / Z ≤ Real.exp ε - 1)
    (hD : ‖Z_tilde - (Z : ℂ)‖ / Z ≤ Real.exp ε - 1) :
    Z_tilde ≠ 0 ∧ ‖N_tilde / Z_tilde - N / (Z : ℂ)‖ ≤ 4 * ε := by
  have hexp := exp_sub_one_le_four_thirds hε0 hε1
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hZn : ‖(Z : ℂ)‖ = Z := by simp [abs_of_pos hZ]
  rw [div_le_iff₀ hZ] at hN hD
  have hlow : (2 : ℝ) / 3 * Z ≤ ‖Z_tilde‖ := by
    have h := norm_sub_norm_le (Z : ℂ) Z_tilde
    rw [norm_sub_rev, hZn] at h
    nlinarith
  have hpos : 0 < ‖Z_tilde‖ := by linarith
  have hne : Z_tilde ≠ 0 := norm_pos_iff.mp hpos
  refine ⟨hne, ?_⟩
  have hdiff : N_tilde / Z_tilde - N / (Z : ℂ) =
      ((N_tilde - N) - N / (Z : ℂ) * (Z_tilde - Z)) / Z_tilde := by
    field_simp
    ring
  rw [hdiff, norm_div, div_le_iff₀ hpos]
  have h1 : ‖(N_tilde - N) - N / (Z : ℂ) * (Z_tilde - Z)‖
      ≤ ‖N_tilde - N‖ + ‖N / (Z : ℂ)‖ * ‖Z_tilde - Z‖ := by
    rw [← norm_mul]; exact norm_sub_le _ _
  have h2 : ‖N / (Z : ℂ)‖ * ‖Z_tilde - Z‖ ≤ ‖Z_tilde - Z‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hG
  nlinarith

/-- The `n`-th term of the expansion of the correlator in `δK`: `ι` indexes slice pairs `(a, b)`,
    `c n p` is the normalized correlator with the `n` insertions `p`. -/
noncomputable def taylorTerm {ι : Type*} [Fintype ι] (δK : ι → ℂ)
    (c : (n : ℕ) → (Fin n → ι) → ℂ) (n : ℕ) : ℂ :=
  ((n.factorial : ℂ))⁻¹ * ∑ p : Fin n → ι, (∏ j, δK (p j)) * c n p

lemma norm_taylorTerm_le {ι : Type*} [Fintype ι] (δK : ι → ℂ)
    (c : (n : ℕ) → (Fin n → ι) → ℂ) (hc : ∀ n p, ‖c n p‖ ≤ 1) (n : ℕ) :
    ‖taylorTerm δK c n‖ ≤ (∑ i, ‖δK i‖) ^ n / n.factorial := by
  classical
  have h : ‖∑ p : Fin n → ι, (∏ j, δK (p j)) * c n p‖ ≤ (∑ i, ‖δK i‖) ^ n := by
    rw [Fintype.sum_pow]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, norm_prod]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hc n p)
  rw [taylorTerm, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  gcongr

/-- If every normalized correlator is bounded by `1`, the `n ≥ 1` part of the expansion converges
    and is bounded by `exp ‖δK‖_ℓ¹ - 1`. -/
theorem taylor_series_bound {ι : Type*} [Fintype ι] (δK : ι → ℂ)
    (c : (n : ℕ) → (Fin n → ι) → ℂ) (hc : ∀ n p, ‖c n p‖ ≤ 1) :
    Summable (fun n => taylorTerm δK c (n + 1)) ∧
      ‖∑' n, taylorTerm δK c (n + 1)‖ ≤ Real.exp (∑ i, ‖δK i‖) - 1 := by
  set ε := ∑ i, ‖δK i‖
  have hs : HasSum (fun n : ℕ => ε ^ n / n.factorial) (Real.exp ε) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial ε).hasSum
  have hs1 : HasSum (fun n : ℕ => ε ^ (n + 1) / (n + 1).factorial) (Real.exp ε - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hs
  have hb := fun n => norm_taylorTerm_le δK c hc (n + 1)
  exact ⟨Summable.of_norm_bounded hs1.summable hb, tsum_of_norm_bounded hs1 hb⟩

/-- **Contour stability.** If `N_tilde`, `Z_tilde` are the perturbed numerator and denominator,
    expanded in `δK` around the exact point, and all exact normalized correlators have modulus at
    most `1` (`thermal_correlator_le`), then the correlator moves by at most `4 ‖δK‖_ℓ¹`. -/
theorem contour_stability {ι : Type*} [Fintype ι] (δK : ι → ℂ)
    (cN cD : (n : ℕ) → (Fin n → ι) → ℂ)
    (hcN : ∀ n p, ‖cN n p‖ ≤ 1) (hcD : ∀ n p, ‖cD n p‖ ≤ 1)
    {N N_tilde Z_tilde : ℂ} {Z : ℝ} (hZ : 0 < Z) (hG : ‖N / (Z : ℂ)‖ ≤ 1)
    (hN : N_tilde = N + Z * ∑' n, taylorTerm δK cN (n + 1))
    (hD : Z_tilde = Z + Z * ∑' n, taylorTerm δK cD (n + 1))
    (hε : ∑ i, ‖δK i‖ ≤ (1 : ℝ) / 4) :
    Z_tilde ≠ 0 ∧ ‖N_tilde / Z_tilde - N / (Z : ℂ)‖ ≤ 4 * ∑ i, ‖δK i‖ := by
  have h0 : 0 ≤ ∑ i, ‖δK i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hZn : ‖(Z : ℂ)‖ = Z := by simp [abs_of_pos hZ]
  have key : ∀ x : ℂ, ‖(Z : ℂ) * x‖ / Z = ‖x‖ := fun x => by
    rw [norm_mul, hZn]; field_simp
  exact ratio_stability (N := N) (N_tilde := N_tilde)
    (Z_tilde := Z_tilde) hZ h0 hε hG
    (by rw [hN, add_sub_cancel_left, key]; exact (taylor_series_bound δK cN hcN).2)
    (by rw [hD, add_sub_cancel_left, key]; exact (taylor_series_bound δK cD hcD).2)

end ImpurityComplexity
