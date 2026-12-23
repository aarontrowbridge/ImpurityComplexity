import ImpurityComplexity.DMFTModesNorm

/-!
# Bounds on the norm of the kernel of modes

`norm_modeL_sup`: the norm of the kernel in `L¹(C × C)` is at most `(2T + β)²` times the supremum of
`|J(s, u)|` over `0 ≤ s ≤ T`, `0 ≤ u ≤ β`, the values at the pairs with the first point later.
`norm_modeL_le`: for energies in the lower sector it is at most `(2T + β)² · 2 ∑ |w_k|`.
-/

namespace ImpurityComplexity.Hyb

noncomputable section

open Matrix MeasureTheory Complex Sectorial
open scoped ENNReal

variable {M : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) (z w : Fin M → ℂ)

/-- **The norm of the kernel of modes is at most the area times the supremum of `J`.** -/
theorem norm_modeL_sup {C : ℝ} (hC : ∀ s u, 0 ≤ s → s ≤ T → 0 ≤ u → u ≤ β → ‖modeJ z w β s u‖ ≤ C) :
    ‖modeL hT hβ z w‖ ≤ (2 * T + β) ^ 2 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0 le_rfl hT.le le_rfl hβ)
  have hr : ∀ s, 0 ≤ (kz T β s).re ∧ (kz T β s).re ≤ T := fun s => by
    rw [kz_re]
    refine ⟨le_max_left _ _, max_le hT.le ?_⟩
    rcases le_total s T with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hi : ∀ s, -β ≤ (kz T β s).im ∧ (kz T β s).im ≤ 0 := fun s => by
    rw [kz_im]
    exact ⟨neg_le_neg (min_le_left _ _), neg_nonpos.mpr (le_min hβ (le_max_left _ _))⟩
  have ha : ∀ s s', s ≤ s' → (kz T β s').im ≤ (kz T β s).im := fun s s' h => (kel hT hβ).anti h
  have h1 : ‖modeB hT hβ z w‖ ≤ C := lp.norm_le_of_forall_le hC0 fun q => by
    refine (norm_modeF T β z w (q.1.1, q.2.1)).trans_le (hC _ _ (abs_nonneg _) ?_ ?_ ?_)
    · refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [(hr q.1.1).1, (hr q.2.1).2]
      · linarith [(hr q.1.1).2, (hr q.2.1).1]
    · unfold pU; split_ifs with h
      · linarith [(hi q.1.1).1, (hi q.2.1).2]
      · linarith [ha _ _ (le_of_not_ge h)]
    · unfold pU; split_ifs with h
      · linarith [ha _ _ h]
      · linarith [(hi q.1.1).2, (hi q.2.1).1]
  have h2 := norm_inc_le (kel hT hβ) (modeB hT hβ z w)
  rw [arcLen_kel] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))

/-- **The norm is at most `(2T + β)² · 2 ∑ |w_k|`** for energies in the lower sector. -/
theorem norm_modeL_le (hz : ∀ k, (z k).im ≤ 0 ∧ |(z k).im| ≤ |(z k).re|) :
    ‖modeL hT hβ z w‖ ≤ (2 * T + β) ^ 2 * (2 * ∑ k, ‖w k‖) := by
  refine norm_modeL_sup hT hβ z w fun s u hs _ hu huβ => ?_
  rw [modeJ, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun k _ => ?_
  have h1 := norm_gu_le hu huβ (hz k).2
  have h2 : ‖exp (-I * z k * s)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (-I * z k * s).re = (z k).im * s := by simp
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg (hz k).1 hs
  rw [norm_mul, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc _ ≤ (2 : ℝ) * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_two
    _ = 2 := mul_one 2

end

end ImpurityComplexity.Hyb
