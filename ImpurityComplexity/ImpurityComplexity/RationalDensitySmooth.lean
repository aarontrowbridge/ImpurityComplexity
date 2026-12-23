import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Poisson smoothing in `L¹`

`smoothing`: if `|g u - g v| ≤ H |u - v|^θ (w u + w v)` off a finite set, with `w` integrable, then
the Poisson integral of `g` at height `η` differs from `g` by `O(η^θ)` in `L¹`.
-/

namespace ImpurityComplexity.Rational

open MeasureTheory Real

/-- The Poisson kernel times `|y|^θ`, up to the factor `1/π`. -/
noncomputable def ker (θ η y : ℝ) : ℝ := η * |y| ^ θ / (y ^ 2 + η ^ 2)

lemma ker_neg (θ η y : ℝ) : ker θ η (-y) = ker θ η y := by simp [ker]

lemma ker_nonneg {η : ℝ} (hη : 0 < η) (θ y : ℝ) : 0 ≤ ker θ η y := by unfold ker; positivity

lemma ker_one_integrable {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : Integrable (ker θ 1) := by
  have h := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2 - θ)
    (by simp; linarith)).const_mul 2
  refine h.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    unfold ker; fun_prop
  · rw [Real.norm_of_nonneg (ker_nonneg one_pos θ y), ker, Real.norm_eq_abs]
    have h2 : (1 + |y|) ^ (-(2 - θ)) = (1 + |y|) ^ θ / (1 + |y|) ^ 2 := by
      rw [neg_sub, Real.rpow_sub (by positivity)]; norm_cast
    have h3 : |y| ^ θ ≤ (1 + |y|) ^ θ := by gcongr; linarith
    have h4 : 0 ≤ (1 + |y|) ^ θ := by positivity
    have h5 : (1 + |y|) ^ 2 ≤ 2 * (y ^ 2 + 1) := by
      have := sq_abs y; nlinarith [sq_nonneg (|y| - 1)]
    rw [h2, one_mul, one_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc |y| ^ θ * (1 + |y|) ^ 2 ≤ (1 + |y|) ^ θ * (2 * (y ^ 2 + 1)) := by gcongr
      _ = _ := by ring

lemma ker_integral {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {η : ℝ} (hη : 0 < η) :
    Integrable (ker θ η) ∧ ∫ y, ker θ η y = (∫ y, ker θ 1 y) * η ^ θ := by
  have e : ker θ η = fun y => η ^ (θ - 1) * ker θ 1 (y / η) := by
    funext y
    rw [ker, ker, abs_div, abs_of_pos hη, Real.div_rpow (abs_nonneg _) hη.le,
      Real.rpow_sub_one hη.ne']
    have : 0 < η ^ θ := by positivity
    field_simp
  constructor
  · rw [e]; exact ((ker_one_integrable h0 h1).comp_div hη.ne').const_mul _
  · rw [e, integral_const_mul, Measure.integral_comp_div (ker θ 1), abs_of_pos hη, smul_eq_mul,
      Real.rpow_sub_one hη.ne']
    field_simp

/-- The Poisson kernel, up to the factor `1/π`. -/
noncomputable def poi (η y : ℝ) : ℝ := η / (y ^ 2 + η ^ 2)

lemma poi_integral {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    Integrable (fun x => poi η (x - ω)) ∧ ∫ x, poi η (x - ω) = π := by
  have e : poi η = fun y => η⁻¹ * (1 + (y / η) ^ 2)⁻¹ := by
    funext y; rw [poi]; field_simp; ring
  have hi : Integrable (poi η) := by
    rw [e]; exact (integrable_inv_one_add_sq.comp_div hη.ne').const_mul _
  refine ⟨hi.comp_sub_right ω, ?_⟩
  rw [integral_sub_right_eq_self (poi η) ω, e, integral_const_mul,
    Measure.integral_comp_div (fun y => (1 + y ^ 2)⁻¹), integral_univ_inv_one_add_sq,
    abs_of_pos hη, smul_eq_mul]
  field_simp

lemma poi_nonneg {η : ℝ} (hη : 0 < η) (y : ℝ) : 0 ≤ poi η y := by unfold poi; positivity

lemma poi_le {η : ℝ} (hη : 0 < η) (y : ℝ) : poi η y ≤ η⁻¹ := by
  rw [poi, div_le_iff₀ (by positivity)]
  have : η⁻¹ * (y ^ 2 + η ^ 2) = η⁻¹ * y ^ 2 + η := by field_simp
  rw [this]; linarith [show 0 ≤ η⁻¹ * y ^ 2 by positivity]

lemma poi_mul_integrable {η : ℝ} (hη : 0 < η) (ω : ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun x => poi η (x - ω) * g x) := by
  refine hg.bdd_mul (c := η⁻¹) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (by unfold poi; fun_prop : Measurable fun x => poi η (x - ω)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (poi_nonneg hη _)]; exact poi_le hη _

/-- **Smoothing in `L¹`.** -/
theorem smoothing {θ H : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hH : 0 ≤ H) {g w : ℝ → ℝ} {T : Set ℝ}
    (hT : T.Finite) (hg : Integrable g) (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x)
    (hh : ∀ u ∉ T, ∀ v ∉ T, |g u - g v| ≤ H * |u - v| ^ θ * (w u + w v)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ η : ℝ, 0 < η → ∃ b : ℝ → ℝ, Integrable b ∧ ∫ ω, b ω ≤ A * η ^ θ ∧
      ∀ᵐ ω, |(∫ x, poi η (x - ω) * g x) / π - g ω| ≤ b ω := by
  set k1 := ∫ y, ker θ 1 y with hk1
  have hk10 : 0 ≤ k1 := integral_nonneg fun y => ker_nonneg one_pos θ y
  have hW : 0 ≤ ∫ x, w x := integral_nonneg hw0
  refine ⟨2 * H * (∫ x, w x) * k1, by positivity, fun η hη => ?_⟩
  obtain ⟨hk, hki⟩ := ker_integral h0 h1 hη
  let L := ContinuousLinearMap.mul ℝ ℝ
  let c : ℝ → ℝ := convolution w (ker θ η) L volume
  have hc : ∀ ω, c ω = ∫ x, w x * ker θ η (ω - x) := fun ω => rfl
  have hci : Integrable c := hw.integrable_convolution L hk
  have hcI : ∫ ω, c ω = (∫ x, w x) * ∫ y, ker θ η y := integral_convolution L hw hk
  refine ⟨fun ω => H * (c ω + w ω * ∫ y, ker θ η y), (hci.add (hw.mul_const _)).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_add hci (hw.mul_const _), integral_mul_const, hcI, hki]
    apply le_of_eq; ring
  filter_upwards [hw.ae_convolution_exists L hk, hT.countable.ae_notMem volume] with ω hω hωT
  have hω' : Integrable fun x => w x * ker θ η (ω - x) := hω
  obtain ⟨p1, p2⟩ := poi_integral hη ω
  have p3 := poi_mul_integrable hη ω hg
  have hkω : Integrable fun x => ker θ η (x - ω) := hk.comp_sub_right ω
  have e1 : (∫ x, poi η (x - ω) * g x) / π - g ω =
      (∫ x, poi η (x - ω) * (g x - g ω)) / π := by
    simp only [mul_sub]
    rw [integral_sub p3 (p1.mul_const _), integral_mul_const, p2, sub_div,
      mul_div_cancel_left₀ _ pi_ne_zero]
  have e2 : ∫ x, H * (w x * ker θ η (ω - x) + w ω * ker θ η (x - ω)) =
      H * (c ω + w ω * ∫ y, ker θ η y) := by
    rw [integral_const_mul, integral_add hω' (hkω.const_mul _), integral_const_mul,
      integral_sub_right_eq_self (ker θ η) ω, hc]
  have e3 : |∫ x, poi η (x - ω) * (g x - g ω)| ≤ H * (c ω + w ω * ∫ y, ker θ η y) := by
    rw [← e2, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hω'.add (hkω.const_mul _)).const_mul H) ?_
    filter_upwards [hT.countable.ae_notMem volume] with x hx
    rw [norm_mul, Real.norm_of_nonneg (poi_nonneg hη _), Real.norm_eq_abs]
    calc _ ≤ poi η (x - ω) * (H * |x - ω| ^ θ * (w x + w ω)) :=
          mul_le_mul_of_nonneg_left (hh x hx ω hωT) (poi_nonneg hη _)
      _ = H * (w x * ker θ η (ω - x) + w ω * ker θ η (x - ω)) := by
          rw [← neg_sub x ω, ker_neg, ker, poi]; ring
  rw [e1, abs_div, abs_of_pos pi_pos]
  refine (div_le_self (abs_nonneg _) (by linarith [pi_gt_three])).trans e3

/-- Powers `|x - s|^p`, `p > -1`, are integrable on bounded intervals. -/
lemma abs_rpow_integrable {p : ℝ} (hp : -1 < p) (s M : ℝ) :
    Integrable ((Set.Icc (-M) M).indicator fun x => |x - s| ^ p) := by
  have h1 : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ => |x| ^ p) volume 0 c := by
    intro c hc
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hp).congr ?_
    intro x hx
    rw [Set.uIoc_of_le hc] at hx
    show x ^ p = |x| ^ p
    rw [abs_of_pos hx.1]
  have h2 : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => |x| ^ p) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact h1 c hc
    · rw [IntervalIntegrable.iff_comp_neg]
      simpa using h1 (-c) (by linarith)
  have h3 : IntervalIntegrable (fun x : ℝ => |x - s| ^ p) volume (-M) M := by
    have := ((h2 (-M - s)).symm.trans (h2 (M - s))).comp_sub_right s
    simpa using this
  rw [integrable_indicator_iff measurableSet_Icc]
  rcases le_or_gt (-M) M with h | h
  · rwa [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le h]
  · rw [Set.Icc_eq_empty (not_le.mpr h)]; exact integrableOn_empty

end ImpurityComplexity.Rational
