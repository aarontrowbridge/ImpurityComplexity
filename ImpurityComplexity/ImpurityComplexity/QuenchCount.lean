import ImpurityComplexity.QuenchError

/-!
# Size of the auxiliary model after a quench

With `x = log ((2+T)/δ)` the model has `O(x²)` modes and a counter below `O(ℓ / log ℓ)`, `ℓ = O(x)`.
So its invariant sector has dimension `e^{O(x)}` (`poly_count`), a power of `(2+T)/δ`, and the
generator has norm `e^{O(x)}` (`gen_count`).
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Thermofield Exchange DiscreteModel Sectorial MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

lemma one_le_log_of {l : ℝ} (hl : 4 ≤ l) : 1 ≤ Real.log l := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- `d² k² (M+1)^{2k} = e^{O(x)}` for `M = O(x²)` modes and the cutoff `k = ⌈C ℓ/log ℓ⌉`. -/
lemma poly_count (d : ℕ) (hd : 1 ≤ d) {a C b : ℝ} (ha : 0 ≤ a) (hC : 1 ≤ C) (hb : 1 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x l : ℝ, 1 ≤ x → 4 ≤ l → x ≤ l → l ≤ b * x → ∀ M : ℕ, (M : ℝ) ≤ a * x ^ 2 →
      ((d ^ 2 * ⌈C * (l / Real.log l)⌉₊ ^ 2 * (M + 1) ^ (2 * ⌈C * (l / Real.log l)⌉₊) : ℕ) : ℝ) ≤
        Real.exp (K * x) := by
  have hd0 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hd)
  set y := Real.log (a + 1) + 2 with hy
  have hy0 : 2 ≤ y := by have := Real.log_nonneg (show 1 ≤ a + 1 by linarith); linarith
  refine ⟨Real.log ((d : ℝ) ^ 2) + (2 * (C + 1) + 2 * (C + 1) * y) * b, ?_, ?_⟩
  · have := Real.log_nonneg hd0; positivity
  intro x l hx hl hxl hlb M hM
  have hlog := one_le_log_of hl
  set k := ⌈C * (l / Real.log l)⌉₊
  have hk : (k : ℝ) ≤ (C + 1) * (l / Real.log l) := by
    have h1 := one_le_div_log hl
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ C * (l / Real.log l) by positivity)
    linarith
  have hkl : (k : ℝ) ≤ (C + 1) * l := by
    refine hk.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact div_le_self (by linarith) hlog
  have h1 : (d : ℝ) ^ 2 ≤ Real.exp (Real.log ((d : ℝ) ^ 2) * x) := by
    calc (d : ℝ) ^ 2 = Real.exp (Real.log ((d : ℝ) ^ 2)) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_right (Real.log_nonneg hd0) hx)
  have h2 : (k : ℝ) ^ 2 ≤ Real.exp (2 * (C + 1) * l) := by
    have h3 : (k : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
    calc (k : ℝ) ^ 2 ≤ Real.exp k ^ 2 := by gcongr
      _ = Real.exp (2 * k) := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h4 : ((M : ℝ) + 1) ^ (2 * k) ≤ Real.exp (2 * (C + 1) * y * l) := by
    have hM1 : (M : ℝ) + 1 ≤ (a + 1) * l ^ 2 := by
      have : x ^ 2 ≤ l ^ 2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left this ha]
    have h5 : Real.log ((M : ℝ) + 1) ≤ y * Real.log l := by
      have h6 := Real.log_le_log (by positivity) hM1
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h6
      have h7 : Real.log (a + 1) ≤ Real.log (a + 1) * Real.log l :=
        le_mul_of_one_le_right (Real.log_nonneg (by linarith)) hlog
      rw [hy]; push_cast at h6; linarith
    have h8 : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
    calc ((M : ℝ) + 1) ^ (2 * k) = Real.exp (((2 * k : ℕ) : ℝ) * Real.log ((M : ℝ) + 1)) := by
          rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          push_cast
          have h9 : (k : ℝ) * Real.log ((M : ℝ) + 1) ≤ (C + 1) * (l / Real.log l) * (y * Real.log l) :=
            mul_le_mul hk h5 h8 (by positivity)
          have e : (C + 1) * (l / Real.log l) * (y * Real.log l) = (C + 1) * y * l := by field_simp
          linarith
  push_cast
  calc (d : ℝ) ^ 2 * (k : ℝ) ^ 2 * ((M : ℝ) + 1) ^ (2 * k) ≤
      Real.exp (Real.log ((d : ℝ) ^ 2) * x) * Real.exp (2 * (C + 1) * l) *
        Real.exp (2 * (C + 1) * y * l) := by gcongr
    _ = Real.exp (Real.log ((d : ℝ) ^ 2) * x + (2 * (C + 1) + 2 * (C + 1) * y) * l) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hlb (show 0 ≤ 2 * (C + 1) + 2 * (C + 1) * y by positivity)
        linarith

lemma gen_count {Λ a r s n : ℝ} (hΛ : 0 ≤ Λ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hs : 0 ≤ s) (hn : 0 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      2 * Λ + a * x ^ 2 * (2 * Real.exp (r * x) + 4 * n * (1 + s * x)) ≤ Real.exp (K * x) := by
  set c := 2 * Λ + 2 * a + 4 * n * a * (1 + s) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c + 3 + r, by positivity, fun x hx => ?_⟩
  have h1 : c ≤ Real.exp (c * x) := by
    have : c ≤ c * x := le_mul_of_one_le_right hc0 hx
    linarith [Real.add_one_le_exp (c * x)]
  have h2 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  set w := Real.exp (r * x)
  have hw : 1 ≤ w := Real.one_le_exp (by positivity)
  have hx2 : 1 ≤ x ^ 3 * w := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) hw
  have a1 : 2 * Λ ≤ 2 * Λ * (x ^ 3 * w) := le_mul_of_one_le_right (by positivity) hx2
  have a2 : a * x ^ 2 * (2 * w) ≤ 2 * a * (x ^ 3 * w) := by
    have : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx (by norm_num)
    calc a * x ^ 2 * (2 * w) = 2 * a * (x ^ 2 * w) := by ring
      _ ≤ _ := by gcongr
  have a3 : a * x ^ 2 * (4 * n * (1 + s * x)) ≤ 4 * n * a * (1 + s) * (x ^ 3 * w) := by
    have h3 : 1 + s * x ≤ (1 + s) * x := by nlinarith
    calc a * x ^ 2 * (4 * n * (1 + s * x)) ≤ a * x ^ 2 * (4 * n * ((1 + s) * x)) := by gcongr
      _ = 4 * n * a * (1 + s) * (x ^ 3 * 1) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ c * (x ^ 3 * w) := by rw [hc]; linarith
    _ ≤ Real.exp (c * x) * (Real.exp x ^ 3 * w) := by gcongr
    _ = _ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring

section fam
variable {m : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)}

lemma ruleQ_w_le {R : ℝ} (hR : ∀ p ∈ q, ‖p.1‖ ≤ R) (k) : ‖(ruleQ Γ q).w k‖ ≤ R := by
  have h1 : ‖(ruleQ Γ q).w k‖ = ‖(q.get (ofLex k).1).1‖ := by
    show ‖qw _‖ = _
    unfold qw; split_ifs <;> simp
  rw [h1]; exact hR _ (List.get_mem _ _)

lemma qmul_one_le (t : Bool) (z : ℂ) : ‖qmul t (1 : ℂ → ℂ) 1 z‖ ≤ 1 := by
  unfold qmul; split_ifs <;> simp

lemma ruleQ_a_le (c k) : ‖(ruleQ Γ q).a c k‖ ≤ 1 := by
  show ‖if _ then qmul _ (fun _ => 1) (fun _ => 1) _ else 0‖ ≤ 1
  split_ifs
  · exact qmul_one_le _ _
  · simp

lemma ruleQ_b_le (c k) : ‖(ruleQ Γ q).b c k‖ ≤ mass Γ q := by
  set p := q.get (ofLex k).1
  have h1 : ‖(ruleQ Γ q).b c k‖ ≤ ‖p.2‖ * ‖Γ p.1‖ := by
    show ‖qconj _ (p.2 * Γ p.1 _ _) * qmul _ (fun _ => 1) (fun _ => 1) _‖ ≤ _
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (qmul_one_le _ _)).trans ?_
    have : ∀ t (x : ℂ), ‖qconj t x‖ = ‖x‖ := fun t x => by unfold qconj; split_ifs <;> simp
    rw [this, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_l2_opNorm _ _ _) (norm_nonneg _)
  refine h1.trans (List.single_le_sum ?_ _ (List.mem_map.mpr ⟨p, List.get_mem _ _, rfl⟩))
  intro x hx; obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; positivity

end fam

end ImpurityComplexity.Quench
