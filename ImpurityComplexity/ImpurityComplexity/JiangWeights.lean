import ImpurityComplexity.StripContinuation
import ImpurityComplexity.OrbCompute

/-!
# Computing the weights of the continuation

The weights `weight b ϑ t N k` of `StripContinuation` are the numbers
`∑_{n ≤ N} [ζ^n] strip(ζ)^k · point^n`. The Taylor coefficients of `strip` are
`(b / iπ) (1 - e^{-2inϑ}) / n` (`coeff_strip`), and those of its powers follow by Cauchy products
(`coeff_strip_pow`). So all `N + 1` weights take at most `weightCost N ≤ 40 (N + 1)^3` arithmetic
operations from `b`, `π`, `e^{-2iϑ}` and `e^{-πt/b}` (`cost_weight`).
-/

namespace ImpurityComplexity

open Complex Metric Set

/-! ## Taylor coefficients -/

/-- Taylor coefficients on the unit disk are unique. -/
lemma coeff_unique {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {a : ℕ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) (f z)) (n : ℕ) : coeff n f = a n := by
  have h1 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have := h z (by simpa using hz)
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using this
  have h2 := (hasPowerSeries hf (R := 1 / 6) (by norm_num) (by norm_num)).hasFPowerSeriesAt
  rw [coeff, h2.eq_formalMultilinearSeries h1, FormalMultilinearSeries.coeff_ofScalars]

/-- The Taylor coefficients `(b / iπ) (1 - e^{-2inϑ}) / n` of `strip`. -/
noncomputable def stripCoef (b ϑ : ℝ) (n : ℕ) : ℂ :=
  b / (Real.pi * I) * ((1 - exp (-(2 * ϑ : ℝ) * I) ^ n) * ((1 / n : ℚ) : ℂ))

lemma hasSum_strip (b ϑ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => stripCoef b ϑ n * z ^ n) (strip b ϑ z) := by
  set q := exp (-(2 * ϑ : ℝ) * I) with hq
  have h1 := hasSum_taylorSeries_neg_log hz
  have h2 := hasSum_taylorSeries_neg_log (z := q * z) (by rwa [hq, norm_phase_mul])
  have h3 := (h1.sub h2).mul_left ((b : ℂ) / (Real.pi * I))
  have e : strip b ϑ z = (b : ℂ) / (Real.pi * I) * (-log (1 - z) - -log (1 - q * z)) := by
    rw [strip, ← hq]; ring
  rw [e]
  refine h3.congr_fun fun n => ?_
  rw [stripCoef, ← hq, mul_pow]; push_cast; ring

/-- The Taylor coefficients of the powers of `strip`. -/
noncomputable def powCoef (b ϑ : ℝ) : ℕ → ℕ → ℂ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ i ∈ Finset.range (n + 1), powCoef b ϑ k i * stripCoef b ϑ (n - i)

lemma hasSum_strip_pow (b ϑ : ℝ) (k : ℕ) : ∀ {z : ℂ}, ‖z‖ < 1 →
    HasSum (fun n => powCoef b ϑ k n * z ^ n) (strip b ϑ z ^ k) := by
  induction k with
  | zero =>
    intro z _
    have := hasSum_ite_eq (0 : ℕ) (1 : ℂ)
    rw [pow_zero]
    refine this.congr_fun fun n => ?_
    by_cases h : n = 0
    · simp [powCoef, h]
    · simp [powCoef, h]
  | succ k ih =>
    intro z hz
    have h1 := ih hz
    have h2 := hasSum_strip b ϑ hz
    have h3 := hasSum_sum_range_mul_of_summable_norm (summable_norm_iff.mpr h1.summable)
      (summable_norm_iff.mpr h2.summable)
    rw [h1.tsum_eq, h2.tsum_eq] at h3
    rw [pow_succ]
    refine h3.congr_fun fun n => ?_
    rw [powCoef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show z ^ n = z ^ i * z ^ (n - i) by rw [← pow_add, Nat.add_sub_cancel' hi']]
    ring

/-- **The Taylor coefficients of the powers of the strip map**, by Cauchy products. -/
theorem coeff_strip_pow (b ϑ : ℝ) (k n : ℕ) :
    coeff n (fun ζ => strip b ϑ ζ ^ k) = powCoef b ϑ k n :=
  coeff_unique (differentiableOn_strip.pow k) (fun _ hz => hasSum_strip_pow b ϑ k hz) n

/-- The weights in terms of the coefficients. -/
theorem weight_eq (b ϑ t : ℝ) (N k : ℕ) : weight b ϑ t N k =
    ∑ n ∈ Finset.range (N + 1), powCoef b ϑ k n * point b ϑ t ^ n := by
  simp only [weight, coeff_strip_pow]

/-! ## The program -/

namespace Arith

open Quench

variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-- The first powers of a number. -/
lemma cost_powers {x : Ω → ℂ} (hx : x ∈ S) (N : ℕ) :
    Computes S {z | ∃ n ≤ N, z = fun ω => x ω ^ n} (1 + N) := by
  have h1 : Computes S {fun _ : Ω => (1 : ℂ)} 1 := by simpa using cost_rat (S := S) 1
  refine h1.bind fun S₁ s1 g1 => ?_
  have := Computes.loop (S := S₁) (k := 1) (T := fun j => {z | ∃ n ≤ j, z = fun ω => x ω ^ n}) N
    (by
      rintro _ ⟨n, hn, rfl⟩
      obtain rfl : n = 0 := by omega
      simpa using sub_single.mp g1)
    fun j _ S' hS' hT => by
      have h2 := (cost_mul (hT ⟨j, le_rfl, rfl⟩) (hS' (s1 hx))).union
        (Computes.of_subset (T := {z | ∃ n ≤ j, z = fun ω => x ω ^ n}) hT 0)
      refine h2.mono subset_rfl ?_ le_rfl
      rintro _ ⟨n, hn, rfl⟩
      rcases Nat.lt_or_ge j n with h | h
      · obtain rfl : n = j + 1 := by omega
        exact .inl (by simp [pow_succ])
      · exact .inr ⟨n, h, rfl⟩
  rwa [mul_one] at this

/-- The operation count of the weights. -/
def weightCost (N : ℕ) : ℕ :=
  3 + ((1 + N) + ((N + 1) * 5 + ((N + 1) + (N * ((N + 1) * (2 * N + 3)) + (4 + ((1 + N) +
    (N + 1) * (2 * N + 3)))))))

lemma weightCost_le (N : ℕ) : weightCost N ≤ 40 * (N + 1) ^ 3 := by
  unfold weightCost; nlinarith [sq_nonneg (N : ℤ)]

/-- **Operation count of the weights of the continuation.** For families `b, ϑ, t` with `b > 0` and
    `0 < ϑ ≤ π/2`, the weights `weight b ϑ t N k`, `k ≤ N`, take at most `weightCost N` arithmetic
    operations from `b`, `π`, `e^{-2iϑ}` and `e^{-πt/b}`. -/
theorem cost_weight {b ϑ t : Ω → ℝ} (hb : ∀ ω, 0 < b ω) (h0 : ∀ ω, 0 < ϑ ω)
    (h1 : ∀ ω, ϑ ω ≤ Real.pi / 2) (N : ℕ) (hbS : (fun ω => (b ω : ℂ)) ∈ S)
    (hπ : (fun _ => (Real.pi : ℂ)) ∈ S) (hq : (fun ω => exp (-(2 * ϑ ω : ℝ) * I)) ∈ S)
    (hr : (fun ω => ((Real.exp (-(Real.pi * t ω / b ω)) : ℝ) : ℂ)) ∈ S) :
    Computes S {z | ∃ k ≤ N, z = fun ω => weight (b ω) (ϑ ω) (t ω) N k} (weightCost N) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hne : ∀ ω, ((Real.exp (-(Real.pi * t ω / b ω)) : ℝ) : ℂ) - exp (-(2 * ϑ ω : ℝ) * I) ≠ 0 := by
    intro ω h
    have h2 := (point_spec (hb ω) (h0 ω) (h1 ω) (t ω)).1
    have h3 := one_le_kappa (b := b ω) (ϑ := ϑ ω) (t ω)
    rw [point, h, div_zero, norm_zero] at h2
    have h4 : kappa (b ω) (ϑ ω) (t ω) = 1 := by
      have h5 : 1 / kappa (b ω) (ϑ ω) (t ω) = 1 := by linarith
      rw [one_div, inv_eq_one] at h5; exact h5
    have h6 := congrArg re (sub_eq_zero.mp h)
    have h7 := congrArg im (sub_eq_zero.mp h)
    have hs : 0 < Real.sin (ϑ ω) :=
      Real.sin_pos_of_pos_of_lt_pi (h0 ω) (by linarith [h1 ω, Real.pi_pos])
    have h8 : (exp (-(2 * ϑ ω : ℝ) * I)).re = 1 - 2 * Real.sin (ϑ ω) ^ 2 := by
      rw [exp_re]; simp [Real.cos_two_mul, Real.cos_sq']; ring
    have h9 : t ω = 0 := by
      have h10 : Real.sinh (Real.pi * t ω / (2 * b ω)) ^ 2 / Real.sin (ϑ ω) ^ 2 = 0 := by
        unfold kappa at h4; linarith
      have h11 := (div_eq_zero_iff.mp h10).resolve_right (pow_ne_zero 2 hs.ne')
      have h12 := Real.sinh_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h11)
      rcases div_eq_zero_iff.mp h12 with h13 | h13
      · exact (mul_eq_zero.mp h13).resolve_left Real.pi_ne_zero
      · exact absurd h13 (by linarith [hb ω])
    rw [h8, h9] at h6
    simp at h6
    linarith [pow_pos hs 2]
  unfold weightCost
  -- `b / (iπ)`
  have c1 : Computes S {fun ω => (b ω : ℂ) / (Real.pi * I)} 3 := by
    have hI : Computes S {fun _ : Ω => I} 1 := by simpa using cost_const (S := S) 0 1
    exact hI.bind fun S₁ s1 g1 => (cost_mul (s1 hπ) (sub_single.mp g1)).bind fun S₂ s2 g2 =>
      .op (.div (s2 (s1 hbS)) (sub_single.mp g2) fun _ => mul_ne_zero hpi I_ne_zero)
  refine c1.bind fun S₁ s1 g1 => ?_
  refine (cost_powers (s1 hq) N).bind fun S₂ s2 g2 => ?_
  -- the coefficients of the strip map
  have c3 := Computes.biUnion (S := S₂) (k := 5) (Finset.range (N + 1))
    (T := fun n => {fun ω => stripCoef (b ω) (ϑ ω) n}) fun n hn => by
      have h2 : Computes S₂ {fun _ : Ω => (1 : ℂ)} 1 := by simpa using cost_rat (S := S₂) 1
      have h3 := g2 ⟨n, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), rfl⟩
      exact ((comp_mem (s2 (sub_single.mp g1))).mul
        ((h2.bind fun S' s' g' => Computes.op (.sub (sub_single.mp g') (s' h3))).mul
          (cost_rat (1 / n : ℚ)))).le (by omega)
  rw [Finset.card_range] at c3
  refine c3.bind fun S₃ s3 g3 => ?_
  have hsc : ∀ n ≤ N, (fun ω => stripCoef (b ω) (ϑ ω) n) ∈ S₃ := fun n hn =>
    g3 (mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) rfl)
  -- the coefficients of its powers
  have c4 := Computes.biUnion (S := S₃) (k := 1) (Finset.range (N + 1))
    (T := fun n => {fun ω => powCoef (b ω) (ϑ ω) 0 n}) fun n _ => by
      by_cases h : n = 0
      · simpa [powCoef, h] using cost_rat (S := S₃) 1
      · simpa [powCoef, h] using cost_zero (S := S₃)
  rw [Finset.card_range, mul_one] at c4
  refine c4.bind fun S₄ s4 g4 => ?_
  have c5 := Computes.loop (S := S₄) (k := (N + 1) * (2 * N + 3))
    (T := fun j => {z | ∃ k ≤ j, ∃ n ≤ N, z = fun ω => powCoef (b ω) (ϑ ω) k n}) N
    (by
      rintro _ ⟨k, hk, n, hn, rfl⟩
      obtain rfl : k = 0 := by omega
      exact g4 (mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) rfl))
    fun j _ S' hS' hT => by
      have h2 := Computes.biUnion (S := S') (k := 2 * N + 3) (Finset.range (N + 1))
        (T := fun n => {fun ω => powCoef (b ω) (ϑ ω) (j + 1) n}) fun n hn => by
          have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          have h3 := cost_sum (S := S') (k := 1) (Finset.range (n + 1))
            (f := fun i ω => powCoef (b ω) (ϑ ω) j i * stripCoef (b ω) (ϑ ω) (n - i)) fun i hi =>
              cost_mul (hT ⟨j, le_rfl, i, (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn',
                rfl⟩) (hS' (s4 (hsc (n - i) ((Nat.sub_le _ _).trans hn'))))
          rw [Finset.card_range] at h3
          exact h3.le (by omega)
      rw [Finset.card_range] at h2
      refine (h2.union (Computes.of_subset
        (T := {z | ∃ k ≤ j, ∃ n ≤ N, z = fun ω => powCoef (b ω) (ϑ ω) k n}) hT 0)).mono
          subset_rfl ?_ le_rfl
      rintro _ ⟨k, hk, n, hn, rfl⟩
      rcases Nat.lt_or_ge j k with h | h
      · obtain rfl : k = j + 1 := by omega
        exact .inl (mem_biUnion
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) rfl)
      · exact .inr ⟨k, h, n, hn, rfl⟩
  refine c5.bind fun S₅ s5 g5 => ?_
  have s05 : S ⊆ S₅ := s1.trans (s2.trans (s3.trans (s4.trans s5)))
  -- the point
  have c6 : Computes S₅ {fun ω => point (b ω) (ϑ ω) (t ω)} 4 := by
    have h2 : Computes S₅ {fun _ : Ω => (1 : ℂ)} 1 := by simpa using cost_rat (S := S₅) 1
    exact h2.bind fun S' s' g' =>
      (Computes.op (.sub (s' (s05 hr)) (sub_single.mp g'))).bind fun S'' s'' g'' =>
        (Computes.op (.sub (s'' (s' (s05 hr))) (s'' (s' (s05 hq))))).bind fun S3 t3 u3 =>
          .op (.div (t3 (sub_single.mp g'')) (sub_single.mp u3) hne)
  refine c6.bind fun S₆ s6 g6 => ?_
  refine (cost_powers (sub_single.mp g6) N).bind fun S₇ s7 g7 => ?_
  have c8 := Computes.biUnion (S := S₇) (k := 2 * N + 3) (Finset.range (N + 1))
    (T := fun k => {fun ω => weight (b ω) (ϑ ω) (t ω) N k}) fun k hk => by
      simp only [weight_eq]
      have h3 := cost_sum (S := S₇) (k := 1) (Finset.range (N + 1))
        (f := fun n ω => powCoef (b ω) (ϑ ω) k n * point (b ω) (ϑ ω) (t ω) ^ n) fun n hn =>
          cost_mul (s7 (s6 (g5 ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), n,
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), rfl⟩)))
            (g7 ⟨n, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), rfl⟩)
      rw [Finset.card_range] at h3
      exact h3.le (by omega)
  rw [Finset.card_range] at c8
  refine c8.mono subset_rfl ?_ le_rfl
  rintro _ ⟨k, hk, rfl⟩
  exact mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) rfl

end Arith

end ImpurityComplexity
