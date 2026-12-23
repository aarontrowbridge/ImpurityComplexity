import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# Approximation of the resolvent by powers of one pole

Lemma `lem:resolvent` of the paper. With `ξ(ω) = 1 / (ω + iE)` and `μ = √(1 - Δ²/E²)`, the
function `1 / (ω + x)`, `x ≥ 0`, is approximated on the band `[Δ, E]` by a polynomial of degree
`n` in `ξ(ω)`, with error `(4/Δ) μ^(n+1)` uniformly in `x`. The polynomial is bounded on the whole
real line and its coefficients are bounded and continuous in `x`.
-/

namespace ImpurityComplexity

open Complex Finset

/-- The pole function `ξ(ω) = 1 / (ω + iE)`. -/
noncomputable def poleFun (E ω : ℝ) : ℂ := ((ω : ℂ) + I * E)⁻¹

/-- The centre `c = 1/(2Δ) - i/(2E)` of the Taylor expansion. -/
noncomputable def poleCentre (Δ E : ℝ) : ℂ := ((1 / (2 * Δ) : ℝ) : ℂ) - I * ((1 / (2 * E) : ℝ) : ℂ)

/-- The coefficient of `ξ^k` in the polynomial `p_x`. -/
noncomputable def resolventCoeff (Δ E : ℝ) (n k : ℕ) (x : ℝ) : ℂ :=
  (if k = 0 then -poleFun E (-x) else 0) + poleFun E (-x) ^ 2 *
    ∑ j ∈ range (n + 1), (-poleCentre Δ E) ^ (j - k) * (j.choose k : ℂ) *
      ((poleFun E (-x) - poleCentre Δ E)⁻¹) ^ (j + 1)

section
variable {Δ E : ℝ}

lemma pole_ne (hE : 0 < E) (ω : ℝ) : (ω : ℂ) + I * E ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hE.ne' this

lemma poleFun_re (ω : ℝ) : (poleFun E ω).re = ω / (ω ^ 2 + E ^ 2) := by
  simp [poleFun, Complex.inv_re, Complex.normSq_apply]; ring

lemma poleFun_im (ω : ℝ) : (poleFun E ω).im = -E / (ω ^ 2 + E ^ 2) := by
  simp [poleFun, Complex.inv_im, Complex.normSq_apply]; ring

lemma norm_poleFun_le (hE : 0 < E) (ω : ℝ) : ‖poleFun E ω‖ ≤ 1 / E := by
  rw [poleFun, norm_inv, one_div]
  apply inv_anti₀ hE
  have := Complex.abs_im_le_norm ((ω : ℂ) + I * E)
  simpa [abs_of_pos hE] using this

/-- The distance to the centre: the values `ξ(ω)` lie on a circle through the origin. -/
lemma normSq_poleFun_sub (hE : 0 < E) (hΔ : 0 < Δ) (ω : ℝ) :
    ‖poleFun E ω - poleCentre Δ E‖ ^ 2 =
      (1 / (2 * Δ)) ^ 2 + (1 / (2 * E)) ^ 2 - (1 / Δ) * (ω / (ω ^ 2 + E ^ 2)) := by
  have h1 : 0 < ω ^ 2 + E ^ 2 := by positivity
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hr : (poleFun E ω - poleCentre Δ E).re = ω / (ω ^ 2 + E ^ 2) - 1 / (2 * Δ) := by
    rw [Complex.sub_re, poleFun_re]; simp [poleCentre]
  have hi : (poleFun E ω - poleCentre Δ E).im = -E / (ω ^ 2 + E ^ 2) + 1 / (2 * E) := by
    rw [Complex.sub_im, poleFun_im]; simp [poleCentre]
  rw [hr, hi]
  field_simp
  ring

/-- For `x ≥ 0` the point `ξ_x = ξ(-x)` has distance at least `1/(2Δ)` from the centre. -/
lemma le_norm_poleFun_neg_sub (hE : 0 < E) (hΔ : 0 < Δ) {x : ℝ} (hx : 0 ≤ x) :
    1 / (2 * Δ) ≤ ‖poleFun E (-x) - poleCentre Δ E‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [normSq_poleFun_sub hE hΔ]
  have h : (1 / Δ) * (-x / ((-x) ^ 2 + E ^ 2)) ≤ 0 := by
    rw [neg_div, mul_neg]
    exact neg_nonpos.2 (by positivity)
  nlinarith [sq_nonneg (1 / (2 * E))]

/-- On the real line the distance is at most `1/Δ`. -/
lemma norm_poleFun_sub_le (hΔ : 0 < Δ) (hΔE : Δ ≤ E) (ω : ℝ) :
    ‖poleFun E ω - poleCentre Δ E‖ ≤ 1 / Δ := by
  have hE := hΔ.trans_le hΔE
  apply le_of_sq_le_sq _ (by positivity)
  rw [normSq_poleFun_sub hE hΔ]
  have h1 : 0 < ω ^ 2 + E ^ 2 := by positivity
  have h2 : -(1 / (2 * E)) ≤ ω / (ω ^ 2 + E ^ 2) := by
    rw [neg_le, ← neg_div, div_le_div_iff₀ h1 (by positivity)]
    nlinarith [sq_nonneg (ω + E)]
  have h3 : 1 / (2 * E) ≤ 1 / (2 * Δ) := by
    apply one_div_le_one_div_of_le <;> linarith
  have h4 : 0 < 1 / (2 * E) := by positivity
  have h5 : 1 / Δ = 2 * (1 / (2 * Δ)) := by field_simp
  rw [h5]
  nlinarith

/-- On the band the distance is at most `μ/(2Δ)`. -/
lemma norm_poleFun_sub_le_band (hΔ : 0 < Δ) {ω : ℝ} (h1 : Δ ≤ ω) (h2 : ω ≤ E) :
    ‖poleFun E ω - poleCentre Δ E‖ ≤ Real.sqrt (1 - Δ ^ 2 / E ^ 2) * (1 / (2 * Δ)) := by
  have hω := hΔ.trans_le h1
  have hE := hω.trans_le h2
  have hm : 0 ≤ 1 - Δ ^ 2 / E ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hΔ.le (h1.trans h2) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [normSq_poleFun_sub hE hΔ, mul_pow, Real.sq_sqrt hm]
  have h3 : Δ / (2 * E ^ 2) ≤ ω / (ω ^ 2 + E ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : Δ * ω ≤ E * E := mul_le_mul (h1.trans h2) h2 hω.le hE.le
    nlinarith [mul_le_mul_of_nonneg_right h hω.le, mul_le_mul_of_nonneg_right h1 (sq_nonneg E)]
  have h4 := mul_le_mul_of_nonneg_left h3 (one_div_pos.2 hΔ).le
  have h5 : (1 / Δ) * (Δ / (2 * E ^ 2)) = 2 * (1 / (2 * E)) ^ 2 := by field_simp
  have h6 : (1 - Δ ^ 2 / E ^ 2) * (1 / (2 * Δ)) ^ 2 =
      (1 / (2 * Δ)) ^ 2 - (1 / (2 * E)) ^ 2 := by field_simp
  rw [h6]; linarith

/-- Expanding the binomials: the polynomial in `ξ` is a truncated Taylor series at the centre. -/
lemma sum_resolventCoeff (n : ℕ) (x : ℝ) (z : ℂ) :
    ∑ k ∈ range (n + 1), resolventCoeff Δ E n k x * z ^ k =
      -poleFun E (-x) + poleFun E (-x) ^ 2 * ∑ j ∈ range (n + 1),
        (z - poleCentre Δ E) ^ j * ((poleFun E (-x) - poleCentre Δ E)⁻¹) ^ (j + 1) := by
  simp only [resolventCoeff, add_mul, sum_add_distrib]
  congr 1
  · simp
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sub_eq_add_neg z, add_pow, sum_mul]
  symm
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · exact range_mono (by have := mem_range.1 hj; omega)
  · intro k hk
    have : j < k := by simp at hk; omega
    simp [Nat.choose_eq_zero_of_lt this]
  · intro k _; ring

/-- The resolvent as a function of `ξ`. -/
lemma one_div_add_eq (hE : 0 < E) {ω x : ℝ} (h : (ω : ℂ) + x ≠ 0)
    (h2 : poleFun E (-x) - poleFun E ω ≠ 0) :
    (1 : ℂ) / ((ω : ℂ) + x) =
      -poleFun E (-x) + poleFun E (-x) ^ 2 / (poleFun E (-x) - poleFun E ω) := by
  have e : poleFun E (-x) - poleFun E ω =
      ((ω : ℂ) + x) * (poleFun E (-x) * poleFun E ω) := by
    have ha := pole_ne hE ω
    have hb := pole_ne hE (-x)
    unfold poleFun
    rw [inv_sub_inv hb ha, div_eq_mul_inv, mul_inv]
    push_cast; ring
  have e3 : -poleFun E (-x) + poleFun E (-x) ^ 2 / (poleFun E (-x) - poleFun E ω) =
      poleFun E (-x) * poleFun E ω / (poleFun E (-x) - poleFun E ω) := by
    field_simp; ring
  rw [e3, div_eq_div_iff h h2, one_mul, e]; ring

/-- The remainder of the geometric series of `1/(w - a)` in `a`. -/
lemma geom_remainder {w a : ℂ} (hw : w ≠ 0) (hwa : w - a ≠ 0) (m : ℕ) :
    (w - a)⁻¹ - ∑ j ∈ range m, a ^ j * (w⁻¹) ^ (j + 1) = (a * w⁻¹) ^ m * (w - a)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← sub_sub, ih]
    have h : (w - a)⁻¹ - w⁻¹ = a * w⁻¹ * (w - a)⁻¹ := by field_simp; ring
    calc _ = (a * w⁻¹) ^ m * ((w - a)⁻¹ - w⁻¹) := by rw [mul_pow]; ring
      _ = _ := by rw [h]; ring

end

/-- **Resolvent lemma** (`lem:resolvent`). For `0 < Δ ≤ E` and every `n` there are functions
`c_0, …, c_n`, bounded and continuous on `[0, ∞)`, such that `p_x(ω) = ∑_{j ≤ n} c_j(x) ξ(ω)^j`
with `ξ(ω) = 1/(ω + iE)` approximates `1/(ω + x)` on the band `[Δ, E]` up to `(4/Δ) μ^(n+1)`,
`μ = √(1 - Δ²/E²)`, and is at most `2^(n+3)/E` on the real line, for all `x ≥ 0`. -/
theorem resolvent_approximation {Δ E : ℝ} (hΔ : 0 < Δ) (hΔE : Δ ≤ E) (n : ℕ) :
    ∃ c : ℕ → ℝ → ℂ,
      (∀ j, ContinuousOn (c j) (Set.Ici 0)) ∧
      (∀ j, ∃ B : ℝ, ∀ x, 0 ≤ x → ‖c j x‖ ≤ B) ∧
      (∀ x, 0 ≤ x → ∀ ω, Δ ≤ ω → ω ≤ E →
        ‖(1 : ℂ) / ((ω : ℂ) + x) - ∑ j ∈ range (n + 1), c j x * (1 / ((ω : ℂ) + I * E)) ^ j‖ ≤
          4 / Δ * Real.sqrt (1 - Δ ^ 2 / E ^ 2) ^ (n + 1)) ∧
      (∀ x, 0 ≤ x → ∀ ω : ℝ,
        ‖∑ j ∈ range (n + 1), c j x * (1 / ((ω : ℂ) + I * E)) ^ j‖ ≤ 2 ^ (n + 3) / E) := by
  have hE := hΔ.trans_le hΔE
  have hρ : 0 < 1 / (2 * Δ) := by positivity
  have hne : ∀ x : ℝ, 0 ≤ x → poleFun E (-x) - poleCentre Δ E ≠ 0 := fun x hx =>
    norm_pos_iff.1 (hρ.trans_le (le_norm_poleFun_neg_sub hE hΔ hx))
  have hinv : ∀ x : ℝ, 0 ≤ x → ‖(poleFun E (-x) - poleCentre Δ E)⁻¹‖ ≤ 2 * Δ := by
    intro x hx
    rw [norm_inv]
    have := inv_anti₀ hρ (le_norm_poleFun_neg_sub hE hΔ hx)
    simpa using this
  have hξ : ∀ x : ℝ, ‖poleFun E x‖ ≤ 1 / E := norm_poleFun_le hE
  refine ⟨resolventCoeff Δ E n, ?_, ?_, ?_, ?_⟩
  · intro k
    have hc : Continuous fun x : ℝ => poleFun E (-x) := by
      unfold poleFun
      exact Continuous.inv₀ (by fun_prop) fun x => pole_ne hE (-x)
    have hd : ContinuousOn (fun x : ℝ => (poleFun E (-x) - poleCentre Δ E)⁻¹) (Set.Ici 0) :=
      (hc.continuousOn.sub continuousOn_const).inv₀ fun x hx => hne x hx
    unfold resolventCoeff
    refine ContinuousOn.add ?_ ((hc.pow 2).continuousOn.mul ?_)
    · split_ifs
      · exact hc.neg.continuousOn
      · exact continuousOn_const
    · exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hd.pow _)
  · intro k
    refine ⟨1 / E + (1 / E) ^ 2 * ∑ j ∈ range (n + 1),
      ‖(-poleCentre Δ E) ^ (j - k) * (j.choose k : ℂ)‖ * (2 * Δ) ^ (j + 1), fun x hx => ?_⟩
    unfold resolventCoeff
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs
      · rw [norm_neg]; exact hξ _
      · rw [norm_zero]; positivity
    · rw [norm_mul, norm_pow]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hξ _) 2) ?_ (norm_nonneg _)
        (by positivity)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul _ (_ ^ (j + 1)), norm_pow _ (j + 1)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hinv x hx) _)
        (norm_nonneg _)
  · intro x hx ω h1 h2
    simp only [one_div ((ω : ℂ) + I * E)]
    change ‖_ - ∑ j ∈ range (n + 1), _ * poleFun E ω ^ j‖ ≤ _
    rw [sum_resolventCoeff]
    set μ := Real.sqrt (1 - Δ ^ 2 / E ^ 2) with hμ
    have hm : 0 ≤ 1 - Δ ^ 2 / E ^ 2 := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact pow_le_pow_left₀ hΔ.le hΔE 2
    have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
    have hμ1 : Δ ^ 2 / (2 * E ^ 2) ≤ 1 - μ := by
      have hs : μ ^ 2 = 1 - Δ ^ 2 / E ^ 2 := Real.sq_sqrt hm
      have h3 : Δ ^ 2 / (2 * E ^ 2) = Δ ^ 2 / E ^ 2 / 2 := by field_simp
      rw [h3]; nlinarith [sq_nonneg (1 - μ)]
    have hb := norm_poleFun_sub_le_band hΔ h1 h2
    have hl := le_norm_poleFun_neg_sub (Δ := Δ) hE hΔ hx
    have hgap : Δ / (4 * E ^ 2) ≤ ‖poleFun E (-x) - poleFun E ω‖ := by
      have h4 := norm_sub_norm_le (poleFun E (-x) - poleCentre Δ E)
        (poleFun E ω - poleCentre Δ E)
      rw [sub_sub_sub_cancel_right] at h4
      have h5 := mul_le_mul_of_nonneg_right hμ1 hρ.le
      have h6 : Δ ^ 2 / (2 * E ^ 2) * (1 / (2 * Δ)) = Δ / (4 * E ^ 2) := by field_simp; ring
      rw [h6] at h5
      linarith
    have hgap0 : 0 < Δ / (4 * E ^ 2) := by positivity
    have hne2 : poleFun E (-x) - poleFun E ω ≠ 0 := norm_pos_iff.1 (hgap0.trans_le hgap)
    have hωx : (ω : ℂ) + x ≠ 0 := by
      have : (0 : ℝ) < ω + x := by linarith [hΔ.trans_le h1]
      exact_mod_cast this.ne'
    rw [one_div_add_eq hE hωx hne2]
    -- the remainder of the geometric series
    have hrem := geom_remainder (hne x hx) (a := poleFun E ω - poleCentre Δ E)
      (by rwa [sub_sub_sub_cancel_right]) (n + 1)
    rw [sub_sub_sub_cancel_right] at hrem
    rw [add_sub_add_left_eq_sub, div_eq_mul_inv, ← mul_sub, hrem, norm_mul, norm_mul, norm_pow,
      norm_pow, norm_mul, norm_inv (_ - poleFun E ω)]
    have hr1 : ‖poleFun E ω - poleCentre Δ E‖ * ‖(poleFun E (-x) - poleCentre Δ E)⁻¹‖ ≤ μ := by
      calc _ ≤ μ * (1 / (2 * Δ)) * (2 * Δ) :=
            mul_le_mul hb (hinv x hx) (norm_nonneg _) (by positivity)
        _ = μ := by field_simp
    calc _ ≤ (1 / E) ^ 2 * (μ ^ (n + 1) * (Δ / (4 * E ^ 2))⁻¹) := by
          gcongr
          exact hξ _
      _ = 4 / Δ * μ ^ (n + 1) := by field_simp
  · intro x hx ω
    simp only [one_div ((ω : ℂ) + I * E)]
    change ‖∑ j ∈ range (n + 1), _ * poleFun E ω ^ j‖ ≤ _
    rw [sum_resolventCoeff]
    have hsum : ‖∑ j ∈ range (n + 1), (poleFun E ω - poleCentre Δ E) ^ j *
        ((poleFun E (-x) - poleCentre Δ E)⁻¹) ^ (j + 1)‖ ≤ 2 * Δ * 2 ^ (n + 1) := by
      have h2 : ∑ j ∈ range (n + 1), (2 : ℝ) ^ j ≤ 2 ^ (n + 1) := by
        rw [geom_sum_eq (by norm_num)]; norm_num
      refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => ?_).trans
        ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left h2 (by positivity))))
      rw [norm_mul, norm_pow, norm_pow]
      calc _ ≤ (1 / Δ) ^ j * (2 * Δ) ^ (j + 1) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_poleFun_sub_le hΔ hΔE ω) _)
              (pow_le_pow_left₀ (norm_nonneg _) (hinv x hx) _) (by positivity) (by positivity)
        _ = 2 * Δ * 2 ^ j := by
            rw [pow_succ, mul_pow, div_pow, one_pow]; field_simp
    calc _ ≤ 1 / E + (1 / E) ^ 2 * (2 * Δ * 2 ^ (n + 1)) := by
          refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hξ _) ?_)
          rw [norm_mul, norm_pow]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hξ _) 2) hsum (norm_nonneg _)
            (by positivity)
      _ ≤ 1 / E + (1 / E) ^ 2 * (2 * E * 2 ^ (n + 1)) := by gcongr
      _ = (1 + 2 ^ (n + 2)) / E := by field_simp; ring
      _ ≤ 2 ^ (n + 3) / E := by
          apply div_le_div_of_nonneg_right _ hE.le
          have : (1 : ℝ) ≤ 2 ^ (n + 2) := one_le_pow₀ (by norm_num)
          rw [pow_succ _ (n + 2)]; linarith

end ImpurityComplexity
