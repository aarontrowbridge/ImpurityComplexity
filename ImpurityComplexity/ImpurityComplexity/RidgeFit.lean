import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Regularized least squares

`fit A v P mu y = (Aᴴ V A + μ P²)⁻¹ Aᴴ V y`, for a matrix `A` with rows `j`, row weights
`v_j ≥ 0`, `V = diag v`, `P_k > 0`, `μ > 0` and data `y`, minimizes
`∑_j v_j |(A w - y)_j|² + μ ∑_k (P_k |w_k|)²`
(`fit_min`); `fit_excess` is the exact difference to any other `w`. `fit_bounds` compares
the fit with a vector `w` that reproduces the data up to `E`, in the weighted root mean square
over the rows and in the norm with the weights `P`. `fit_perturb` bounds the change of the fit
when the data change.
-/

namespace ImpurityComplexity.Ridge

set_option linter.unusedSectionVars false

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The matrix `Aᴴ V A + μ P²` of the normal equations. -/
noncomputable def normalM (A : Matrix ι κ ℂ) (v : ι → ℝ) (P : κ → ℝ) (mu : ℝ) : Matrix κ κ ℂ :=
  Aᴴ * ((diagonal fun j => (v j : ℂ)) * A) + diagonal fun k => ((mu * P k ^ 2 : ℝ) : ℂ)

/-- The right-hand side `Aᴴ V y` of the normal equations. -/
noncomputable def normalV (A : Matrix ι κ ℂ) (v : ι → ℝ) (y : ι → ℂ) : κ → ℂ :=
  Aᴴ *ᵥ fun j => (v j : ℂ) * y j

/-- The regularized fit `(Aᴴ V A + μ P²)⁻¹ Aᴴ V y`. -/
noncomputable def fit (A : Matrix ι κ ℂ) (v : ι → ℝ) (P : κ → ℝ) (mu : ℝ) (y : ι → ℂ) : κ → ℂ :=
  (normalM A v P mu)⁻¹ *ᵥ normalV A v y

variable {A : Matrix ι κ ℂ} {v : ι → ℝ} {P : κ → ℝ} {mu : ℝ}

/-! ## The normal equations -/

lemma star_dot_self (u : ι → ℂ) : star u ⬝ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-- The rows multiplied by `√v_j`. -/
noncomputable def rowsM (A : Matrix ι κ ℂ) (v : ι → ℝ) : Matrix ι κ ℂ :=
  (diagonal fun j => (Real.sqrt (v j) : ℂ)) * A

lemma sqrt_diag (hv : ∀ j, 0 ≤ v j) : (rowsM A v)ᴴ * rowsM A v =
    Aᴴ * ((diagonal fun j => (v j : ℂ)) * A) := by
  rw [rowsM, conjTranspose_mul, diagonal_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ A,
    diagonal_mul_diagonal]
  congr 3
  ext j
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hv j)]

lemma sqrt_vec (hv : ∀ j, 0 ≤ v j) (y : ι → ℂ) :
    (rowsM A v)ᴴ *ᵥ (fun j => (Real.sqrt (v j) : ℂ) * y j) = normalV A v y := by
  rw [rowsM, conjTranspose_mul, diagonal_conjTranspose, ← mulVec_mulVec, normalV]
  congr 1
  ext j
  rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (hv j)]

lemma rowsM_mulVec (w : κ → ℂ) (j : ι) :
    (rowsM A v *ᵥ w) j = (Real.sqrt (v j) : ℂ) * (A *ᵥ w) j := by
  rw [rowsM, ← mulVec_mulVec, mulVec_diagonal]

lemma norm_sqrt_mul (hv : ∀ j, 0 ≤ v j) (j : ι) (z : ℂ) :
    ‖(Real.sqrt (v j) : ℂ) * z‖ ^ 2 = v j * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hv j)]

lemma normalM_isHermitian (A : Matrix ι κ ℂ) (hv : ∀ j, 0 ≤ v j) (P : κ → ℝ) (mu : ℝ) :
    (normalM A v P mu).IsHermitian := by
  rw [normalM, ← sqrt_diag hv]
  refine (isHermitian_conjTranspose_mul_self _).add ?_
  refine isHermitian_diagonal_of_self_adjoint _ ?_
  ext k
  simp

/-- The quadratic form of the normal equations. -/
lemma normalM_form (A : Matrix ι κ ℂ) (hv : ∀ j, 0 ≤ v j) (P : κ → ℝ) (mu : ℝ) (w : κ → ℂ) :
    star w ⬝ᵥ (normalM A v P mu *ᵥ w) =
      ((∑ j, v j * ‖(A *ᵥ w) j‖ ^ 2 + mu * ∑ k, (P k * ‖w k‖) ^ 2 : ℝ) : ℂ) := by
  rw [normalM, ← sqrt_diag hv, add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec,
    ← star_mulVec, star_dot_self, Complex.ofReal_add]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [rowsM_mulVec, norm_sqrt_mul hv]
  rw [dotProduct, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul']
  push_cast
  ring

lemma form_nonneg (hv : ∀ j, 0 ≤ v j) (hm : 0 < mu) (d : κ → ℂ) :
    0 ≤ ∑ j, v j * ‖(A *ᵥ d) j‖ ^ 2 ∧ 0 ≤ mu * ∑ k, (P k * ‖d k‖) ^ 2 :=
  ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (sq_nonneg _),
    mul_nonneg hm.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩

lemma normalM_isUnit (hv : ∀ j, 0 ≤ v j) (hP : ∀ k, 0 < P k) (hm : 0 < mu) :
    IsUnit (normalM A v P mu).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨u, hu, h0⟩ := exists_mulVec_eq_zero_iff.mpr h
  have h1 := normalM_form A hv P mu u
  rw [h0, dotProduct_zero] at h1
  have h2 : ∑ j, v j * ‖(A *ᵥ u) j‖ ^ 2 + mu * ∑ k, (P k * ‖u k‖) ^ 2 = 0 := by
    exact_mod_cast h1.symm
  have h3 := form_nonneg (A := A) (P := P) hv hm u
  have h5 : ∑ k, (P k * ‖u k‖) ^ 2 = 0 := by
    have : mu * ∑ k, (P k * ‖u k‖) ^ 2 = 0 := by linarith [h3.1, h3.2]
    exact (mul_eq_zero.mp this).resolve_left hm.ne'
  refine hu (funext fun k => ?_)
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h5 k (Finset.mem_univ k)
  have h7 : P k * ‖u k‖ = 0 := by simpa using h6
  exact norm_eq_zero.mp ((mul_eq_zero.mp h7).resolve_left (hP k).ne')

/-- The fit solves the normal equations. -/
lemma normalM_mulVec_fit (hv : ∀ j, 0 ≤ v j) (hP : ∀ k, 0 < P k) (hm : 0 < mu) (y : ι → ℂ) :
    normalM A v P mu *ᵥ fit A v P mu y = normalV A v y := by
  rw [fit, mulVec_mulVec, mul_nonsing_inv _ (normalM_isUnit hv hP hm), one_mulVec]

/-! ## Minimality -/

/-- The squares of a sum. -/
lemma sum_norm_add_sq (a b : ι → ℂ) :
    ∑ i, ‖a i + b i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 + ∑ i, ‖b i‖ ^ 2 + 2 * (star b ⬝ᵥ a).re := by
  rw [dotProduct, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add, Pi.star_apply, Complex.star_def, mul_comm (a i)]

/-- **The excess over the minimum.** The value of the functional at `w` exceeds its value at the fit
    `w'` by the quadratic form of `w - w'`. -/
theorem fit_excess (hv : ∀ j, 0 ≤ v j) (hP : ∀ k, 0 < P k) (hm : 0 < mu) (y : ι → ℂ) (w : κ → ℂ) :
    ∑ j, v j * ‖(A *ᵥ w) j - y j‖ ^ 2 + mu * ∑ k, (P k * ‖w k‖) ^ 2 =
      (∑ j, v j * ‖(A *ᵥ fit A v P mu y) j - y j‖ ^ 2 +
          mu * ∑ k, (P k * ‖fit A v P mu y k‖) ^ 2) +
        (∑ j, v j * ‖(A *ᵥ (w - fit A v P mu y)) j‖ ^ 2 +
          mu * ∑ k, (P k * ‖(w - fit A v P mu y) k‖) ^ 2) := by
  set w' := fit A v P mu y with hw'
  set d := w - w' with hd
  set B := rowsM A v with hB
  set z : ι → ℂ := fun j => (Real.sqrt (v j) : ℂ) * y j with hz
  have hw : w = w' + d := by rw [hd]; abel
  have hD : ∀ u : κ → ℂ, mu * ∑ k, (P k * ‖u k‖) ^ 2 =
      ∑ k, ‖((Real.sqrt mu * P k : ℝ) : ℂ) * u k‖ ^ 2 := fun u => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := hP k; positivity), mul_pow,
      mul_pow, mul_pow, Real.sq_sqrt hm.le]
    ring
  have hR : ∀ u : κ → ℂ, ∑ j, v j * ‖(A *ᵥ u) j - y j‖ ^ 2 = ∑ j, ‖(B *ᵥ u - z) j‖ ^ 2 :=
    fun u => Finset.sum_congr rfl fun j _ => by
      rw [Pi.sub_apply, hB, rowsM_mulVec, hz, ← mul_sub, norm_sqrt_mul hv]
  have hR' : ∑ j, v j * ‖(A *ᵥ d) j‖ ^ 2 = ∑ j, ‖(B *ᵥ d) j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [hB, rowsM_mulVec, norm_sqrt_mul hv]
  have h1 : ∑ j, ‖(B *ᵥ w - z) j‖ ^ 2 = ∑ j, ‖(B *ᵥ w' - z) j‖ ^ 2 +
      ∑ j, ‖(B *ᵥ d) j‖ ^ 2 + 2 * (star (B *ᵥ d) ⬝ᵥ (B *ᵥ w' - z)).re := by
    rw [← sum_norm_add_sq (B *ᵥ w' - z) (B *ᵥ d)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw, mulVec_add, Pi.sub_apply, Pi.add_apply, Pi.sub_apply]
    congr 2; ring
  have h2 : mu * ∑ k, (P k * ‖w k‖) ^ 2 = mu * ∑ k, (P k * ‖w' k‖) ^ 2 +
      mu * ∑ k, (P k * ‖d k‖) ^ 2 +
        2 * (star d ⬝ᵥ ((diagonal fun k => ((mu * P k ^ 2 : ℝ) : ℂ)) *ᵥ w')).re := by
    rw [hD, hD, hD]
    have h3 : star (fun k => ((Real.sqrt mu * P k : ℝ) : ℂ) * d k) ⬝ᵥ
        (fun k => ((Real.sqrt mu * P k : ℝ) : ℂ) * w' k) =
          star d ⬝ᵥ ((diagonal fun k => ((mu * P k ^ 2 : ℝ) : ℂ)) *ᵥ w') := by
      rw [dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mulVec_diagonal, Pi.star_apply, Pi.star_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      have h4 : ((mu * P k ^ 2 : ℝ) : ℂ) =
          ((Real.sqrt mu * P k : ℝ) : ℂ) * ((Real.sqrt mu * P k : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hm.le]; ring
      rw [h4]; ring
    rw [← h3, ← sum_norm_add_sq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hw, Pi.add_apply, mul_add]
  have h3 : star (B *ᵥ d) ⬝ᵥ (B *ᵥ w' - z) +
      star d ⬝ᵥ ((diagonal fun k => ((mu * P k ^ 2 : ℝ) : ℂ)) *ᵥ w') = 0 := by
    have h4 := normalM_mulVec_fit (A := A) hv hP hm y
    rw [← hw', normalM, ← sqrt_diag hv, ← hB, add_mulVec, ← mulVec_mulVec, ← sqrt_vec hv, ← hB,
      ← hz] at h4
    rw [star_mulVec, ← dotProduct_mulVec, ← dotProduct_add, mulVec_sub, sub_add_eq_add_sub, h4,
      sub_self, dotProduct_zero]
  have h5 := congrArg Complex.re h3
  rw [Complex.add_re, Complex.zero_re] at h5
  rw [hR, hR, hR', h1, h2]
  linarith

/-- **Minimality.** The fit minimizes `∑_j v_j |(A w - y)_j|² + μ ∑_k (P_k |w_k|)²`. -/
theorem fit_min (hv : ∀ j, 0 ≤ v j) (hP : ∀ k, 0 < P k) (hm : 0 < mu) (y : ι → ℂ) (w : κ → ℂ) :
    ∑ j, v j * ‖(A *ᵥ fit A v P mu y) j - y j‖ ^ 2 + mu * ∑ k, (P k * ‖fit A v P mu y k‖) ^ 2 ≤
      ∑ j, v j * ‖(A *ᵥ w) j - y j‖ ^ 2 + mu * ∑ k, (P k * ‖w k‖) ^ 2 := by
  have h1 := fit_excess (A := A) hv hP hm y w
  have h2 := form_nonneg (A := A) (P := P) hv hm (w - fit A v P mu y)
  linarith [h2.1, h2.2]

/-! ## Comparison with a vector that reproduces the data -/

/-- The `ℓ¹` norm is at most `√M` times the `ℓ²` norm. -/
lemma sum_le_sqrt_card (a : κ → ℝ) :
    ∑ k, a k ≤ Real.sqrt (Fintype.card κ) * Real.sqrt (∑ k, a k ^ 2) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)

/-- A weighted mean of squares. -/
lemma mean_sq_le (hv : ∀ j, 0 ≤ v j) (hv1 : ∑ j, v j ≤ 1) {u : ι → ℂ} {E : ℝ}
    (hE : ∀ j, ‖u j‖ ≤ E) : ∑ j, v j * ‖u j‖ ^ 2 ≤ E ^ 2 := by
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hE j) 2) (hv j)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) hv1

/-- **Bounds for the fit.** Let the row weights satisfy `v_j ≥ 0` and `∑_j v_j ≤ 1`. If a vector `w`
    satisfies `|(A w - y)_j| ≤ E` for all rows `j` and `(∑_k (P_k |w_k|)²)^{1/2} ≤ C`, then the fit
    `w'` satisfies, in the root mean square over the rows with the weights `v`,
    `|A w' - y| ≤ E + √μ C` and `|A w' - A w| ≤ E + √μ C`, and in the norm with the weights `P`,
    `(∑_k (P_k |w'_k|)²)^{1/2} ≤ E/√μ + C` and `∑_k P_k |w'_k| ≤ √M (E/√μ + C)`, `M` the number of
    columns. The constant in front of `E` in the second bound is `1`, not the `2` of the triangle
    inequality, because the squares of `A w' - y` and `A w' - A w` add up (`fit_excess`). -/
theorem fit_bounds (hv : ∀ j, 0 ≤ v j) (hv1 : ∑ j, v j ≤ 1) (hP : ∀ k, 0 < P k) (hm : 0 < mu)
    {y : ι → ℂ} {w : κ → ℂ} {E C : ℝ} (hE0 : 0 ≤ E) (hE : ∀ j, ‖(A *ᵥ w) j - y j‖ ≤ E)
    (hC : Real.sqrt (∑ k, (P k * ‖w k‖) ^ 2) ≤ C) :
    Real.sqrt (∑ j, v j * ‖(A *ᵥ fit A v P mu y) j - y j‖ ^ 2) ≤ E + Real.sqrt mu * C ∧
      Real.sqrt (∑ j, v j * ‖(A *ᵥ fit A v P mu y) j - (A *ᵥ w) j‖ ^ 2) ≤ E + Real.sqrt mu * C ∧
      Real.sqrt (∑ k, (P k * ‖fit A v P mu y k‖) ^ 2) ≤ E / Real.sqrt mu + C ∧
      ∑ k, P k * ‖fit A v P mu y k‖ ≤
        Real.sqrt (Fintype.card κ) * (E / Real.sqrt mu + C) := by
  have hsμ : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hm
  have hsq : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt hm.le
  have hC0 : 0 ≤ C := (Real.sqrt_nonneg _).trans hC
  have hC2 : ∑ k, (P k * ‖w k‖) ^ 2 ≤ C ^ 2 := (Real.sqrt_le_left hC0).mp hC
  have hE2 : ∑ j, v j * ‖(A *ᵥ w) j - y j‖ ^ 2 ≤ E ^ 2 := mean_sq_le hv hv1 hE
  have h1 := fit_excess (A := A) hv hP hm y w
  have h2 := form_nonneg (A := A) (P := P) hv hm (w - fit A v P mu y)
  have h3 := form_nonneg (A := A) (P := P) hv hm (fit A v P mu y)
  have h4 : 0 ≤ ∑ j, v j * ‖(A *ᵥ fit A v P mu y) j - y j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (sq_nonneg _)
  have h5 : mu * ∑ k, (P k * ‖w k‖) ^ 2 ≤ mu * C ^ 2 := mul_le_mul_of_nonneg_left hC2 hm.le
  have h6 : ∑ j, v j * ‖(A *ᵥ (w - fit A v P mu y)) j‖ ^ 2 =
      ∑ j, v j * ‖(A *ᵥ fit A v P mu y) j - (A *ᵥ w) j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_sub, Pi.sub_apply, norm_sub_rev]
  have h7 : ∀ s : ℝ, s ≤ E ^ 2 + mu * C ^ 2 → Real.sqrt s ≤ E + Real.sqrt mu * C := fun s hs => by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    have h9 : 0 ≤ E * (Real.sqrt mu * C) := by positivity
    calc _ ≤ E ^ 2 + Real.sqrt mu ^ 2 * C ^ 2 := by rw [hsq]; exact hs
      _ ≤ _ := by nlinarith
  have h8 : Real.sqrt (∑ k, (P k * ‖fit A v P mu y k‖) ^ 2) ≤ E / Real.sqrt mu + C := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    have h9 : ∑ k, (P k * ‖fit A v P mu y k‖) ^ 2 ≤ E ^ 2 / mu + C ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hm
      have : mu * (E ^ 2 / mu + C ^ 2) = E ^ 2 + mu * C ^ 2 := by field_simp
      rw [this]; linarith [h2.1, h2.2]
    have h10 : 0 ≤ E / Real.sqrt mu * C := by positivity
    calc _ ≤ (E / Real.sqrt mu) ^ 2 + C ^ 2 := by rw [div_pow, hsq]; exact h9
      _ ≤ _ := by nlinarith
  refine ⟨h7 _ (by linarith [h2.1, h2.2, h3.2]), h7 _ ?_, h8, ?_⟩
  · rw [← h6]; linarith [h2.2, h3.2]
  · exact (sum_le_sqrt_card _).trans (mul_le_mul_of_nonneg_left h8 (Real.sqrt_nonneg _))

/-! ## Perturbed data -/

/-- The fit is additive in the data. -/
lemma fit_sub (y y' : ι → ℂ) : fit A v P mu (y - y') = fit A v P mu y - fit A v P mu y' := by
  have h : normalV A v (y - y') = normalV A v y - normalV A v y' := by
    rw [normalV, normalV, normalV, ← mulVec_sub]
    congr 1
    ext j
    simp [mul_sub]
  rw [fit, h, mulVec_sub, fit, fit]

/-- **Perturbed data.** Let the row weights satisfy `v_j ≥ 0` and `∑_j v_j ≤ 1`. If the data change
    by at most `η` in each row, the values `A w'` of the fit change by at most `η` in the root mean
    square with the weights `v`, and the change of the fit satisfies
    `(∑_k (P_k |δw'_k|)²)^{1/2} ≤ η/√μ` and `∑_k P_k |δw'_k| ≤ √M η/√μ`. -/
theorem fit_perturb (hv : ∀ j, 0 ≤ v j) (hv1 : ∑ j, v j ≤ 1) (hP : ∀ k, 0 < P k) (hm : 0 < mu)
    {y y' : ι → ℂ} {η : ℝ} (hη : 0 ≤ η) (hy : ∀ j, ‖y j - y' j‖ ≤ η) :
    Real.sqrt (∑ j, v j * ‖(A *ᵥ fit A v P mu y) j - (A *ᵥ fit A v P mu y') j‖ ^ 2) ≤ η ∧
      Real.sqrt (∑ k, (P k * ‖fit A v P mu y k - fit A v P mu y' k‖) ^ 2) ≤ η / Real.sqrt mu ∧
      ∑ k, P k * ‖fit A v P mu y k - fit A v P mu y' k‖ ≤
        Real.sqrt (Fintype.card κ) * (η / Real.sqrt mu) := by
  have h := fit_bounds (A := A) (y := y - y') (w := 0) hv hv1 hP hm hη
    (fun j => by simpa [norm_sub_rev] using hy j) (C := 0) (by simp)
  rw [fit_sub] at h
  simpa [mulVec_sub] using h.2

end ImpurityComplexity.Ridge
