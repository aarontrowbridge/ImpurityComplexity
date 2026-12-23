import ImpurityComplexity.QuenchExists

/-!
# Choice of the rule and of the cutoff

With `x = log ((2+T)/δ)`: `rule_size` chooses a quadrature rule with `O(x²)` nodes whose error is
small enough for the times up to `T`, `cut_size` compares the logarithm in the cutoff with `x`.
-/

namespace ImpurityComplexity.Quench

open Sectorial MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

variable {T δ : ℝ}

/-- The logarithm that measures all sizes. -/
noncomputable def lx (T δ : ℝ) : ℝ := Real.log ((2 + T) / δ)

lemma one_le_lx (hT : 0 ≤ T) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) : 1 ≤ lx T δ := by
  refine (one_le_log_of le_rfl).trans (Real.log_le_log (by norm_num) ?_)
  rw [le_div_iff₀ hδ]; linarith

/-- The logarithm in the cutoff for the error `δ/4` is comparable to `x`. -/
lemma cut_size {v : ℝ} (hv : 1 ≤ v) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    4 ≤ ellQ v T (δ / 4) ∧ lx T δ ≤ ellQ v T (δ / 4) ∧
      ellQ v T (δ / 4) ≤ (5 + Real.log (4 * v)) * lx T δ := by
  have hX : 0 < (2 + T) / δ := by positivity
  have hx1 := one_le_lx hT hδ hδ2
  have hvT := mul_nonneg (zero_le_one.trans hv) hT
  have hvT' : T ≤ v * T := le_mul_of_one_le_left hT hv
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ Real.log ((1 + v * T) / (δ / 4)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
    rw [ellQ]; linarith
  · have : lx T δ ≤ Real.log ((1 + v * T) / (δ / 4)) := by
      refine Real.log_le_log hX ?_
      rw [div_le_div_iff₀ hδ (by positivity)]
      nlinarith
    rw [ellQ]; linarith
  · have h1 : Real.log ((1 + v * T) / (δ / 4)) ≤ Real.log (4 * v) + lx T δ := by
      rw [lx, ← Real.log_mul (by positivity) hX.ne']
      refine Real.log_le_log (by positivity) ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hδ]
      nlinarith [mul_nonneg hvT hδ.le]
    have h2 : 0 ≤ Real.log (4 * v) := Real.log_nonneg (by linarith)
    rw [ellQ]
    nlinarith [mul_le_mul_of_nonneg_left hx1 (show 0 ≤ 4 + Real.log (4 * v) by linarith)]

/-- The error of the rule. -/
noncomputable def epsQ (n T δ : ℝ) : ℝ := δ / 4 / (16 * (1 + (4 * n * T) ^ 2))

lemma epsQ_pos {n : ℝ} (hδ : 0 < δ) : 0 < epsQ n T δ := by unfold epsQ; positivity

lemma epsQ_mul {n : ℝ} (hδ : 0 < δ) : epsQ n T δ * (4 * n * T) ^ 2 ≤ δ / 4 / 16 := by
  rw [epsQ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (4 * n * T)]

lemma epsQ_lt {n : ℝ} (hδ2 : δ < 1 / 2) : epsQ n T δ < 1 / 2 := by
  rw [epsQ, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (4 * n * T)]

lemma log_epsQ {n : ℝ} (hn : 0 ≤ n) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Real.log (1 / epsQ n T δ) ≤ (Real.log (64 * (1 + 4 * n) ^ 2) + 2) * lx T δ := by
  have h1 : 1 / epsQ n T δ ≤ 64 * (1 + 4 * n) ^ 2 * ((2 + T) / δ) ^ 2 := by
    have e : 1 / epsQ n T δ = 64 * (1 + (4 * n * T) ^ 2) / δ := by rw [epsQ]; field_simp; ring
    rw [e, div_pow, mul_div_assoc', div_le_div_iff₀ hδ (by positivity)]
    have h2 : 1 + (4 * n * T) ^ 2 ≤ (1 + 4 * n) ^ 2 * (2 + T) ^ 2 := by
      have h3 : 0 ≤ n * T := by positivity
      rw [← mul_pow]
      nlinarith
    have h5 : δ ^ 2 ≤ δ := by nlinarith
    calc 64 * (1 + (4 * n * T) ^ 2) * δ ^ 2 ≤ 64 * ((1 + 4 * n) ^ 2 * (2 + T) ^ 2) * δ := by gcongr
      _ = _ := by ring
  have h6 := Real.log_le_log (one_div_pos.mpr (epsQ_pos hδ)) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h6
  have h7 : 0 ≤ Real.log (64 * (1 + 4 * n) ^ 2) := Real.log_nonneg (by nlinarith)
  have hx1 := one_le_lx hT hδ hδ2
  push_cast at h6
  rw [lx] at hx1 ⊢; nlinarith

/-- The rule: `O(x²)` nodes of modulus `e^{O(x)}` and mass `O(x)`. -/
lemma rule_size {m : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {s C r a : ℝ}
    (G : IsSectorial Γ S s C r a) {n : ℝ} (hn : 0 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ T δ : ℝ, 0 ≤ T → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ),
      GoodNodes S s (Real.exp (K * lx T δ)) q ∧ mass Γ q ≤ K * lx T δ ∧
      (q.length : ℝ) ≤ K * lx T δ ^ 2 ∧ ∀ F, Adm F →
        ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤ epsQ n T δ := by
  obtain ⟨Kq, hKq, hq⟩ := quadrature G
  set c₁ := Real.log (64 * (1 + 4 * n) ^ 2) + 2 with hc₁
  have hc₁0 : 2 ≤ c₁ := by
    have : 0 ≤ Real.log (64 * (1 + 4 * n) ^ 2) := Real.log_nonneg (by nlinarith)
    linarith
  have hle : Kq * c₁ ≤ Kq * c₁ ^ 2 := by gcongr; nlinarith
  refine ⟨Kq * c₁ ^ 2, by positivity, fun T δ hT hδ hδ2 => ?_⟩
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := hq _ (epsQ_pos hδ) (epsQ_lt (n := n) (T := T) hδ2)
  have hlog := log_epsQ hn hT hδ hδ2
  rw [← hc₁] at hlog
  have hx1 := one_le_lx hT hδ hδ2
  have hlog0 : 0 ≤ Real.log (1 / epsQ n T δ) :=
    Real.log_nonneg ((one_le_div (epsQ_pos hδ)).mpr (by linarith [epsQ_lt (n := n) (T := T) hδ2]))
  have h1 : Kq * Real.log (1 / epsQ n T δ) ≤ Kq * c₁ ^ 2 * lx T δ :=
    calc _ ≤ Kq * (c₁ * lx T δ) := by gcongr
      _ = Kq * c₁ * lx T δ := by ring
      _ ≤ _ := by gcongr
  refine ⟨q, fun p hp => ⟨(hq2 p hp).1, (hq2 p hp).2.1, (hq2 p hp).2.2.trans
    (Real.exp_le_exp.mpr h1)⟩, hq3.trans h1, hq1.trans ?_, fun F hF => (hq4 F hF).2⟩
  calc _ ≤ Kq * (c₁ * lx T δ) ^ 2 := by gcongr
    _ = _ := by ring

end ImpurityComplexity.Quench
