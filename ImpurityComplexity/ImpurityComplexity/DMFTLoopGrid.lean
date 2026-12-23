import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Complex.Basic

/-!
# Grids and weighted least squares

`grid_L1`: the integral of a function that varies by at most `ω` in each cell of a partition is at
most the measure of the space times `ω` plus the weighted sum of its values at one point per cell,
with the shares of the cells as weights. No constant is lost, also for cells of different sizes.
`fit_mass`: a weighted, regularized least-squares fit is close to its data in the weighted mean, and
the mass of its coefficients is bounded.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology

section general

variable {α ι E : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] [Fintype ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [NormedAddCommGroup E]

/-- The weight of a cell: its share of the measure of the space. -/
def cellWeight (ν : Measure α) (lab : α → ι) (j : ι) : ℝ := ν.real (lab ⁻¹' {j}) / ν.real Set.univ

lemma cellWeight_nonneg (lab : α → ι) (j : ι) : 0 ≤ cellWeight ν lab j := by
  unfold cellWeight; positivity

/-- The measures of the cells add up to the measure of the space. -/
lemma sum_cells {lab : α → ι} (hlab : Measurable lab) :
    ∑ j, ν.real (lab ⁻¹' {j}) = ν.real Set.univ := by
  have h := measureReal_biUnion_finset (μ := ν) (s := Finset.univ) (f := fun j => lab ⁻¹' {j})
    (fun i _ j _ hij => Set.disjoint_left.mpr fun a ha hb => hij (by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb; rw [← ha, ← hb]))
    (fun j _ => hlab (measurableSet_singleton j))
  rw [← h]
  congr 1
  ext a
  simp

lemma sum_cellWeight {lab : α → ι} (hlab : Measurable lab) : ∑ j, cellWeight ν lab j ≤ 1 := by
  simp only [cellWeight]
  rw [← Finset.sum_div, sum_cells hlab]
  exact div_self_le_one _

/-- **The grid lemma.** `lab` divides a space of finite measure into finitely many measurable cells,
    `x j` is a point of the cell `j`, and the norm of `f` at a point exceeds the one at the point of
    its cell by at most `ω`. Then `∫ ‖f‖` is at most the measure of the space times
    `ω + ∑_j v_j ‖f (x j)‖`, with the shares `v_j` of the cells as weights. The hypothesis holds if
    `f` varies by at most `ω` in each cell, and also if some cells are images of others under a
    symmetry that preserves `‖f‖`. -/
theorem grid_L1 {lab : α → ι} (hlab : Measurable lab) {x : ι → α} {f : α → E} {ω : ℝ}
    (hf : ∀ p, ‖f p‖ ≤ ω + ‖f (x (lab p))‖) :
    ∫ p, ‖f p‖ ∂ν ≤ ν.real Set.univ * (ω + ∑ j, cellWeight ν lab j * ‖f (x j)‖) := by
  have hi : Integrable (fun p => ‖f (x (lab p))‖) ν := by
    refine Integrable.of_bound (C := ∑ j, ‖f (x j)‖)
      ((measurable_of_finite fun j => ‖f (x j)‖).comp hlab).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [norm_norm]
    exact Finset.single_le_sum (f := fun j => ‖f (x j)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (lab p))
  have h1 : ∫ p, ‖f (x (lab p))‖ ∂ν = ∑ j, ν.real (lab ⁻¹' {j}) * ‖f (x j)‖ := by
    have h2 := integral_map (μ := ν) hlab.aemeasurable (f := fun j => ‖f (x j)‖)
      (measurable_of_finite _).aestronglyMeasurable
    rw [← h2, integral_fintype (Integrable.of_finite)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_measureReal_apply hlab (measurableSet_singleton j), smul_eq_mul]
  have h3 : ∀ j, ν.real Set.univ * cellWeight ν lab j = ν.real (lab ⁻¹' {j}) := fun j => by
    rcases eq_or_ne (ν.real Set.univ) 0 with h | h
    · have h4 : ν.real (lab ⁻¹' {j}) ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
      rw [h, zero_mul]
      exact le_antisymm measureReal_nonneg (h4.trans h.le)
    · rw [cellWeight]; field_simp
  calc ∫ p, ‖f p‖ ∂ν ≤ ∫ p, (ω + ‖f (x (lab p))‖) ∂ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_const ω).add hi) (Eventually.of_forall hf)
    _ = ν.real Set.univ * ω + ∑ j, ν.real (lab ⁻¹' {j}) * ‖f (x j)‖ := by
        rw [integral_add (integrable_const ω) hi, h1, integral_const, smul_eq_mul]
    _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [← h3 j]; ring

end general

/-- A weighted mean is at most the weighted root mean square. -/
lemma sum_le_rms {ι : Type*} [Fintype ι] {v a : ι → ℝ} (hv : ∀ j, 0 ≤ v j) (hv1 : ∑ j, v j ≤ 1) :
    ∑ j, v j * a j ≤ √(∑ j, v j * a j ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(v j)) fun j => √(v j) * a j
  have e1 : ∀ j, √(v j) * (√(v j) * a j) = v j * a j := fun j => by
    rw [← mul_assoc, Real.mul_self_sqrt (hv j)]
  have e2 : ∀ j, (√(v j) * a j) ^ 2 = v j * a j ^ 2 := fun j => by
    rw [mul_pow, Real.sq_sqrt (hv j)]
  simp only [e1, e2, Real.sq_sqrt (hv _)] at h
  have h0 : 0 ≤ ∑ j, v j * a j ^ 2 := Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (sq_nonneg _)
  exact h.trans (by nlinarith)

/-- **The regularized fit.** On a grid with weights `v_j`, `∑ v_j ≤ 1`, the values `w_j` of a model
    with coefficients of mass `P` are within `ε` of the exact values `d_j`, and the data `y_j` are
    within `E` of them. The fitted model, with values `u_j` and mass `P'`, has a regularized error
    at most the one of the first model. Then `P' ≤ (ε + E)/√μ + P`, and the weighted mean of
    `|u_j - y_j|` is at most `ε + E + √μ P`. -/
theorem fit_mass {ι : Type*} [Fintype ι] {v : ι → ℝ} {u w y d : ι → ℂ} {ε E μ P P' : ℝ}
    (hv : ∀ j, 0 ≤ v j) (hv1 : ∑ j, v j ≤ 1) (hε : 0 ≤ ε) (hE : 0 ≤ E) (hμ : 0 < μ)
    (hP : 0 ≤ P) (hw : ∀ j, ‖w j - d j‖ ≤ ε) (hy : ∀ j, ‖y j - d j‖ ≤ E)
    (hfit : ∑ j, v j * ‖u j - y j‖ ^ 2 + μ * P' ^ 2 ≤ ∑ j, v j * ‖w j - y j‖ ^ 2 + μ * P ^ 2) :
    P' ≤ (ε + E) / √μ + P ∧ ∑ j, v j * ‖u j - y j‖ ≤ ε + E + √μ * P := by
  have hsμ : 0 < √μ := Real.sqrt_pos.mpr hμ
  have h1 : ∑ j, v j * ‖w j - y j‖ ^ 2 ≤ (ε + E) ^ 2 := by
    calc _ ≤ ∑ j, v j * (ε + E) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hv j)
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have h2 := norm_sub_le_norm_sub_add_norm_sub (w j) (d j) (y j)
          rw [norm_sub_rev (d j)] at h2
          linarith [hw j, hy j]
      _ = (∑ j, v j) * (ε + E) ^ 2 := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hv1
  have h2 : (ε + E) ^ 2 + μ * P ^ 2 ≤ (ε + E + √μ * P) ^ 2 := by
    have h3 : (√μ * P) ^ 2 = μ * P ^ 2 := by rw [mul_pow, Real.sq_sqrt hμ.le]
    have h4 : 0 ≤ (ε + E) * (√μ * P) := by positivity
    nlinarith
  have h0 : 0 ≤ ∑ j, v j * ‖u j - y j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (sq_nonneg _)
  have hB : 0 ≤ ε + E + √μ * P := by positivity
  constructor
  · have h3 : (√μ * P') ^ 2 ≤ (ε + E + √μ * P) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hμ.le]; linarith
    have h4 : √μ * P' ≤ ε + E + √μ * P := le_of_abs_le (abs_le_of_sq_le_sq h3 hB)
    calc P' = √μ * P' / √μ := by field_simp
      _ ≤ (ε + E + √μ * P) / √μ := by gcongr
      _ = _ := by field_simp
  · refine (sum_le_rms hv hv1).trans (Real.sqrt_le_iff.mpr ⟨hB, ?_⟩)
    have : 0 ≤ μ * P' ^ 2 := by positivity
    linarith

end

end ImpurityComplexity.Hyb
