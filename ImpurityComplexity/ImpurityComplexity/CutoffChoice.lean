import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Choice of the cutoff

`K = ⌈C ℓ / log ℓ⌉` excitations make the tail `exp (-(K/a) log (K/c))` smaller than `e^{-ℓ}`.
-/

namespace ImpurityComplexity

/-- `log ℓ ≤ ℓ` in the form used below. -/
lemma one_le_div_log {l : ℝ} (hl : 4 ≤ l) : 1 ≤ l / Real.log l := by
  have h0 : 0 < Real.log l := Real.log_pos (by linarith)
  rw [one_le_div h0]
  linarith [Real.log_le_sub_one_of_pos (show 0 < l by linarith)]

theorem cutoff_choice {a c C l K : ℝ} (ha : 0 < a) (hc : 0 < c) (hCa : 2 * a ≤ C) (hCc : c ≤ C)
    (hl : 4 ≤ l) (hK : C * (l / Real.log l) ≤ K) : l ≤ K / a * Real.log (K / c) := by
  have hlog : 0 < Real.log l := Real.log_pos (by linarith)
  have hC : 0 < C := by linarith
  have h1 := one_le_div_log hl
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have h2 : Real.log l / 2 ≤ Real.log (K / c) := by
    have h3 : l / Real.log l ≤ K / c := by
      rw [le_div_iff₀ hc]
      calc l / Real.log l * c ≤ l / Real.log l * C := by gcongr
        _ ≤ K := by linarith
    have h4 : Real.log (l / Real.log l) ≤ Real.log (K / c) := Real.log_le_log (by positivity) h3
    rw [Real.log_div (by linarith) hlog.ne'] at h4
    have h5 := Real.log_le_sub_one_of_pos (show 0 < Real.log l / 2 by positivity)
    rw [Real.log_div hlog.ne' two_ne_zero] at h5
    have h6 := Real.log_two_lt_d9
    linarith
  calc l = (2 * a * (l / Real.log l)) / a * (Real.log l / 2) := by field_simp
    _ ≤ K / a * Real.log (K / c) := by
      gcongr
      exact (mul_le_mul_of_nonneg_right hCa (by positivity)).trans hK

/-- The number of subsets of an `L`-element set with at most `k` elements. -/
theorem card_small_subsets_le (L k : ℕ) : ∑ j ∈ Finset.range (k + 1), L.choose j ≤ (L + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : L.choose (k + 1) ≤ L * (L + 1) ^ k := by
      calc L.choose (k + 1) ≤ L ^ (k + 1) := Nat.choose_le_pow _ _
        _ = L * L ^ k := by ring
        _ ≤ _ := by gcongr; omega
    calc _ ≤ (L + 1) ^ k + L * (L + 1) ^ k := add_le_add ih h
      _ = _ := by ring

end ImpurityComplexity
