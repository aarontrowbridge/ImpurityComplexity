import ImpurityComplexity.GaussianPolyBits
import ImpurityComplexity.ThermalZeroBetaTheorem

/-!
# The shifted trapezoidal rule is a quadrature rule for the correlators of a Gaussian bath

`gaussΓ m Γ₀ w` is `Γ(ω)/π` for the spectral density `Γ(ω) = Γ₀ e^{-ω²/w²} 1`; it is integrable and
positive. Its kernel at `β = 0` is `Γ₀ w/(2√π) e^{-w² s²/4}` (`KΓ_gauss`). The rule `gaussRule w ε`
has the `2 M₀ + 1` nodes `w (j h - i α)` and the weight `w h` for `Γ/π`, with `h`, `α`, `M₀` of
`GaussianPolyBits`. `isQuad_gauss`: it reproduces the kernel for all times up to `5 ε Γ₀ w/(2√π)`,
in the sense `IsQuad` of the correlator theorems, with at most `(3/π) log(1/ε) + 3` nodes
(`length_gaussRule_le`). The values of `Γ/π` at the nodes are `(Γ₀/π) e^{α²} i^j e^{-j² h²}`
(`gaussΓ_node`).
-/

namespace ImpurityComplexity.GaussianBath

open Matrix MeasureTheory Exchange Sectorial Folds GaussianPoisson
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {m : ℕ} {Γ₀ w ε : ℝ}

/-- `Γ(ω)/π` for the Gaussian density `Γ(ω) = Γ₀ e^{-ω²/w²} 1` on `m` spin-orbitals. The kernels
    `KΓ` integrate over `ω` with this function. -/
noncomputable def gaussΓ (m : ℕ) (Γ₀ w : ℝ) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (((Γ₀ / Real.pi : ℝ) : ℂ) * Complex.exp (-(z / w) ^ 2)) • 1

lemma gaussΓ_ofReal (m : ℕ) (Γ₀ w x : ℝ) :
    gaussΓ m Γ₀ w x = ((Γ₀ / Real.pi * Real.exp (-(x / w) ^ 2) : ℝ) : ℂ) • 1 := by
  rw [gaussΓ]; push_cast; rfl

/-- The Gaussian density is positive on the real axis. -/
lemma gaussΓ_posSemidef (hΓ : 0 ≤ Γ₀) (x : ℝ) : (gaussΓ m Γ₀ w x).PosSemidef := by
  rw [gaussΓ_ofReal]
  refine PosSemidef.one.smul ?_
  exact_mod_cast mul_nonneg (div_nonneg hΓ Real.pi_pos.le) (Real.exp_pos _).le

lemma neg_div_sq (w x : ℝ) : -(x / w) ^ 2 = -(1 / w ^ 2) * x ^ 2 := by ring

/-- The Gaussian density is integrable. -/
lemma gaussΓ_integrable (hw : 0 < w) : Integrable fun x : ℝ => gaussΓ m Γ₀ w x := by
  have h1 : Integrable fun x : ℝ => Γ₀ / Real.pi * Real.exp (-(x / w) ^ 2) := by
    simp only [neg_div_sq]
    exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  simp only [gaussΓ_ofReal]
  exact h1.ofReal.smul_const _

/-- **The kernel of the Gaussian bath at `β = 0`** is `Γ₀ w/(2√π) e^{-w² s²/4}`. -/
lemma KΓ_gauss (m : ℕ) (Γ₀ : ℝ) (hw : 0 < w) (s : ℝ) : KΓ (gaussΓ m Γ₀ w) 0 s 0 =
    (((Γ₀ * w / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
      Complex.exp (-((w * s) ^ 2 / 4 : ℝ))) • 1 := by
  have hb : 0 < (((1 / w ^ 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  have h := fourierIntegral_gaussian hb (-(s : ℂ))
  have e1 : ∀ x : ℝ, (gu 0 0 x * Complex.exp (-Complex.I * x * s)) • gaussΓ m Γ₀ w x =
      ((((Γ₀ / Real.pi / 2 : ℝ) : ℂ)) * (Complex.exp (Complex.I * (-(s : ℂ)) * x) *
        Complex.exp (-((1 / w ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2))) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    intro x
    have e3 : -((x : ℂ) / w) ^ 2 = -((1 / w ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 := by push_cast; ring
    have e4 : -Complex.I * (x : ℂ) * s = Complex.I * (-(s : ℂ)) * x := by ring
    rw [gu_zero, gaussΓ, smul_smul, e3, e4]
    congr 1; push_cast; ring
  have e2 : ((Real.pi : ℂ) / ((1 / w ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt Real.pi * w : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) / ((1 / w ^ 2 : ℝ) : ℂ) = ((Real.pi * w ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hw.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [KΓ]
  simp only [e1]
  rw [integral_smul_const, integral_const_mul, h, e2, ← mul_assoc]
  congr 2
  · rw [← Complex.ofReal_mul]
    congr 1
    field_simp
    rw [hsq]
  · congr 1
    push_cast
    have : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp

/-! ## The rule -/

/-- **The shifted trapezoidal rule** for `gaussΓ`: nodes `w (j h - i α)`, `|j| ≤ M₀`, and the weight
    `w h`. -/
noncomputable def gaussRule (w ε : ℝ) : List (ℂ × ℂ) :=
  (List.range (2 * gaussM0 ε + 1)).map fun j : ℕ =>
    ((w : ℂ) * gaussNode ε ((j : ℤ) - gaussM0 ε), ((w * gaussH ε : ℝ) : ℂ))

lemma length_gaussRule (w ε : ℝ) : (gaussRule w ε).length = 2 * gaussM0 ε + 1 := by
  rw [gaussRule, List.length_map, List.length_range]

/-- **Number of nodes**: at most `(3/π) log(1/ε) + 3`. -/
lemma length_gaussRule_le (w : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ((gaussRule w ε).length : ℝ) ≤ 3 / Real.pi * Real.log (1 / ε) + 3 := by
  rw [length_gaussRule]
  push_cast
  exact gaussian_beta0_mode_count hε hε1

lemma mem_gaussRule {p : ℂ × ℂ} : p ∈ gaussRule w ε ↔ ∃ j : ℤ, j.natAbs ≤ gaussM0 ε ∧
    p = ((w : ℂ) * gaussNode ε j, ((w * gaussH ε : ℝ) : ℂ)) := by
  rw [gaussRule, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(i : ℤ) - gaussM0 ε, by have := List.mem_range.mp hi; omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(j + gaussM0 ε).toNat, List.mem_range.mpr (by omega), ?_⟩
    have : (((j + gaussM0 ε).toNat : ℕ) : ℤ) - gaussM0 ε = j := by omega
    rw [this]

lemma ruleSum_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (g : ℕ → ℂ × ℂ) (f : ℂ → E) :
    ruleSum ((List.range n).map g) f = ∑ j ∈ Finset.range n, (g j).2 • f (g j).1 := by
  rw [ruleSum, List.map_map]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The sum of `GaussianPolyBits` over `j = 0, …, 2 M₀`. -/
lemma gaussSum_range (ε s : ℝ) : GaussianPoisson.gaussSum ε s =
    ∑ j ∈ Finset.range (2 * gaussM0 ε + 1),
      gaussWeight ε ((j : ℤ) - gaussM0 ε) * gaussPhase ε ((j : ℤ) - gaussM0 ε) s := by
  rw [GaussianPoisson.gaussSum]
  refine (Finset.sum_nbij' (fun j : ℕ => (j : ℤ) - gaussM0 ε)
    (fun j : ℤ => (j + gaussM0 ε).toNat) ?_ ?_ ?_ ?_ ?_).symm
  · intro j hj
    have := Finset.mem_range.mp hj
    rw [Finset.mem_Icc]; omega
  · intro j hj
    have := Finset.mem_Icc.mp hj
    rw [Finset.mem_range]; omega
  · intro j _; simp
  · intro j hj
    have := Finset.mem_Icc.mp hj
    show ((((j + gaussM0 ε).toNat : ℕ) : ℤ) - gaussM0 ε) = j
    omega
  · intro j _; rfl

/-- One term of the rule. -/
lemma term_gauss (Γ₀ : ℝ) (hw : 0 < w) (s : ℝ) (j : ℤ) :
    ((w * gaussH ε : ℝ) : ℂ) * (gu 0 0 ((w : ℂ) * gaussNode ε j) *
        Complex.exp (-Complex.I * ((w : ℂ) * gaussNode ε j) * s) *
      (((Γ₀ / Real.pi : ℝ) : ℂ) * Complex.exp (-((w : ℂ) * gaussNode ε j / w) ^ 2))) =
    ((Γ₀ * w / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
      (gaussWeight ε j * gaussPhase ε j (w * s)) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have e1 : -Complex.I * ((w : ℂ) * gaussNode ε j) * s =
      -Complex.I * gaussNode ε j * ((w * s : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((w * gaussH ε : ℝ) : ℂ) * (1 / 2 * ((Γ₀ / Real.pi : ℝ) : ℂ)) =
      ((Γ₀ * w / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        ((gaussH ε / Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
    rw [hsq]
  rw [gu_zero, gaussWeight, gaussPhase, mul_div_cancel_left₀ _ hwC, e1]
  generalize Complex.exp (-Complex.I * gaussNode ε j * ((w * s : ℝ) : ℂ)) = a
  generalize Complex.exp (-gaussNode ε j ^ 2) = b
  linear_combination a * b * e2

/-- The rule applied to the kernel is the trapezoidal sum of `GaussianPolyBits` at the time `w s`.
    -/
lemma ruleSum_gauss (m : ℕ) (Γ₀ : ℝ) (hw : 0 < w) (s : ℝ) :
    ruleSum (gaussRule w ε) (fun z => (gu 0 0 z * Complex.exp (-Complex.I * z * s)) •
      gaussΓ m Γ₀ w z) =
      (((Γ₀ * w / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * GaussianPoisson.gaussSum ε (w * s)) • 1 := by
  rw [gaussRule, ruleSum_range, gaussSum_range, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← term_gauss Γ₀ hw s, gaussΓ, smul_smul, smul_smul]
  exact congrArg (· • (1 : Matrix (Fin m) (Fin m) ℂ)) (mul_assoc _ _ _)

/-- **The shifted trapezoidal rule is a quadrature rule for the correlators**: for all `Γ₀, w > 0`
    and `ε ≤ 1/4` it reproduces the kernel of the Gaussian bath at `β = 0` up to `5 ε Γ₀ w/(2√π)`,
    for all times. -/
theorem isQuad_gauss (m : ℕ) (hΓ : 0 ≤ Γ₀) (hw : 0 < w) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (T : ℝ) :
    IsQuad (gaussΓ m Γ₀ w) 0 T (Γ₀ * w / (2 * Real.sqrt Real.pi) * (5 * ε)) (gaussRule w ε) := by
  intro s u hs _ hu hu0
  obtain rfl : u = 0 := le_antisymm hu0 hu
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h := gaussian_beta0_quadrature_bound hε hε1 (w * s) (by positivity)
  have h1 : ‖Complex.exp (-((w * s) ^ 2 / 4 : ℝ)) -
      GaussianPoisson.gaussSum ε (w * s)‖ ≤ 5 * ε := by
    simpa only [GaussianPoisson.gaussSum, gaussWeight, gaussPhase, gaussNode, gaussM0, gaussH,
      gaussAlpha, gaussL] using h
  rw [KΓ_gauss m Γ₀ hw, ruleSum_gauss m Γ₀ hw, ← sub_smul, ← mul_sub, norm_smul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ Γ₀ * w / (2 * Real.sqrt Real.pi) * (5 * ε) * 1 := by
        gcongr
        exact norm_one_matrix_le
    _ = _ := mul_one _

/-! ## Sizes -/

section sizes
variable (hε : 0 < ε) (hε1 : ε ≤ 1 / 4)
include hε hε1

lemma gaussL_ge : 1 ≤ gaussL ε := by
  have h1 : Real.log 4 ≤ gaussL ε := Real.log_le_log (by norm_num) (by
    rw [le_div_iff₀ hε]; linarith)
  have h2 : (1 : ℝ) < Real.log 4 := by
    have : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
  linarith

lemma gaussL_le : gaussL ε ≤ 1 / ε := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 / ε by positivity)
  unfold gaussL; linarith

lemma gauss_params : 0 < gaussH ε ∧ gaussH ε ≤ 4 ∧ 0 < gaussAlpha ε ∧
    gaussAlpha ε ^ 2 = gaussL ε / 8 ∧ 2 * gaussH ε * gaussAlpha ε = Real.pi / 2 := by
  have hL := gaussL_ge hε hε1
  have hs : 0 < Real.sqrt (2 * gaussL ε) := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 1 ≤ Real.sqrt (2 * gaussL ε) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hh : 0 < gaussH ε := div_pos Real.pi_pos hs
  have hα : gaussAlpha ε = Real.sqrt (2 * gaussL ε) / 4 := by
    unfold gaussAlpha gaussH
    have := Real.pi_ne_zero
    field_simp
  refine ⟨hh, ?_, by rw [hα]; positivity, ?_, ?_⟩
  · rw [gaussH, div_le_iff₀ hs]
    linarith [Real.pi_lt_four]
  · rw [hα, div_pow, Real.sq_sqrt (by linarith)]; ring
  · unfold gaussAlpha; field_simp; norm_num

/-- The value of `gaussΓ` at a node. -/
lemma gaussΓ_node (m : ℕ) (Γ₀ : ℝ) (hw : 0 < w) (j : ℤ) :
    gaussΓ m Γ₀ w ((w : ℂ) * gaussNode ε j) =
      (((Γ₀ / Real.pi * Real.exp (gaussAlpha ε ^ 2) : ℝ) : ℂ) *
        (Complex.I ^ j * ((Real.exp (-gaussH ε ^ 2) : ℝ) : ℂ) ^ (j.natAbs ^ 2))) • 1 := by
  obtain ⟨-, -, -, -, h5⟩ := gauss_params hε hε1
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have h6 : (2 * gaussH ε * gaussAlpha ε : ℂ) = Real.pi / 2 := by exact_mod_cast h5
  have h7 : (j : ℂ) ^ 2 = ((j.natAbs ^ 2 : ℕ) : ℂ) := by
    have : (j : ℤ) ^ 2 = ((j.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow]; exact (Int.natAbs_sq j).symm
    have h8 := congrArg (Int.cast : ℤ → ℂ) this
    rwa [Int.cast_pow, Int.cast_natCast] at h8
  have e : Complex.exp (-gaussNode ε j ^ 2) = Complex.exp ((gaussAlpha ε : ℂ) ^ 2) *
      (Complex.I ^ j * Complex.exp (-(gaussH ε : ℂ) ^ 2) ^ (j.natAbs ^ 2)) := by
    rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_intCast_mul, ← Complex.exp_natCast_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [gaussNode, ← h7]
    linear_combination (-(gaussAlpha ε : ℂ) ^ 2) * Complex.I_sq + (j : ℂ) * Complex.I * h6
  rw [gaussΓ, mul_div_cancel_left₀ _ hwC, e]
  push_cast
  congr 1; ring

/-- Bounds for the nodes, with `L = log(1/ε)`. -/
lemma norm_gaussNode_le {j : ℤ} (hj : j.natAbs ≤ gaussM0 ε) :
    ‖gaussNode ε j‖ ≤ 7 * gaussL ε ∧ |(j : ℝ)| * gaussH ε ≤ ‖gaussNode ε j‖ ∧
      gaussAlpha ε ≤ ‖gaussNode ε j‖ ∧ (gaussNode ε j).im = -gaussAlpha ε := by
  obtain ⟨h1, h2, h3, h4, -⟩ := gauss_params hε hε1
  have hL := gaussL_ge hε hε1
  have hre : (gaussNode ε j).re = j * gaussH ε := by simp [gaussNode]
  have him : (gaussNode ε j).im = -gaussAlpha ε := by simp [gaussNode]
  have a1 := Complex.norm_le_abs_re_add_abs_im (gaussNode ε j)
  have a2 := Complex.abs_re_le_norm (gaussNode ε j)
  have a3 := Complex.abs_im_le_norm (gaussNode ε j)
  rw [hre, abs_mul, abs_of_pos h1] at a1 a2
  rw [him, abs_neg, abs_of_pos h3] at a1 a3
  refine ⟨a1.trans ?_, a2, a3, him⟩
  have b1 : |(j : ℝ)| ≤ gaussM0 ε := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hj
  have b2 : (gaussM0 ε : ℝ) ≤ Real.sqrt (9 * gaussL ε / 8) / gaussH ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have b3 : Real.sqrt (9 * gaussL ε / 8) ≤ 2 * gaussL ε :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have b4 : gaussAlpha ε ≤ gaussL ε := by
    by_contra h
    push Not at h
    nlinarith
  have b5 : (gaussM0 ε : ℝ) * gaussH ε ≤ Real.sqrt (9 * gaussL ε / 8) + gaussH ε := by
    calc _ ≤ (Real.sqrt (9 * gaussL ε / 8) / gaussH ε + 1) * gaussH ε := by gcongr
      _ = _ := by field_simp
  have b6 := mul_le_mul_of_nonneg_right b1 h1.le
  linarith

/-- `e^{α²} ≤ 1/ε`. -/
lemma exp_gaussAlpha_le : Real.exp (gaussAlpha ε ^ 2) ≤ 1 / ε := by
  obtain ⟨-, -, -, h4, -⟩ := gauss_params hε hε1
  have hL := gaussL_ge hε hε1
  rw [h4]
  calc Real.exp (gaussL ε / 8) ≤ Real.exp (gaussL ε) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / ε := Real.exp_log (by positivity)

/-- The values of `gaussΓ` at the nodes are at most `Γ₀/ε`. -/
lemma norm_gaussΓ_node_le (hΓ : 0 ≤ Γ₀) (hw : 0 < w) (j : ℤ) :
    ‖gaussΓ m Γ₀ w ((w : ℂ) * gaussNode ε j)‖ ≤ Γ₀ * (1 / ε) := by
  have h1 : ‖Complex.I ^ j‖ = 1 := by rw [norm_zpow, Complex.norm_I, _root_.one_zpow]
  have h2 : ‖((Real.exp (-gaussH ε ^ 2) : ℝ) : ℂ) ^ (j.natAbs ^ 2)‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith))
  have h3 : ‖((Γ₀ / Real.pi * Real.exp (gaussAlpha ε ^ 2) : ℝ) : ℂ)‖ ≤ Γ₀ * (1 / ε) := by
    rw [Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (div_nonneg hΓ Real.pi_pos.le) (Real.exp_pos _).le)]
    refine mul_le_mul ?_ (exp_gaussAlpha_le hε hε1) (Real.exp_pos _).le hΓ
    exact div_le_self hΓ (by linarith [Real.pi_gt_three])
  have h0 : 0 ≤ Γ₀ * (1 / ε) := by positivity
  rw [gaussΓ_node hε hε1 m Γ₀ hw, norm_smul, norm_mul, norm_mul, h1, one_mul]
  calc _ ≤ Γ₀ * (1 / ε) * 1 * 1 := by
        gcongr
        exact norm_one_matrix_le
    _ = _ := by ring

/-- At most `4 log(1/ε)` nodes. -/
lemma length_le_four_L (w : ℝ) : ((gaussRule w ε).length : ℝ) ≤ 4 * gaussL ε := by
  have h1 := length_gaussRule_le w hε hε1
  have hL := gaussL_ge hε hε1
  have h2 : 3 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have h3 : 3 / Real.pi * Real.log (1 / ε) ≤ 1 * gaussL ε :=
    mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hL)
  linarith

/-- The total mass of the weights is at most `16 Γ₀ w/ε²`. -/
lemma mass_gauss_le (m : ℕ) (hΓ : 0 ≤ Γ₀) (hw : 0 < w) :
    mass (gaussΓ m Γ₀ w) (gaussRule w ε) ≤ 16 * Γ₀ * w * (1 / ε) ^ 2 := by
  obtain ⟨h1, h2, -⟩ := gauss_params hε hε1
  have h3 := length_le_four_L hε hε1 w
  have h4 := gaussL_le hε hε1
  have h5 : ∀ x ∈ (gaussRule w ε).map (fun p => ‖p.2‖ * ‖gaussΓ m Γ₀ w p.1‖),
      x ≤ 4 * w * (Γ₀ * (1 / ε)) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := mem_gaussRule.mp hp
    refine mul_le_mul ?_ (norm_gaussΓ_node_le hε hε1 hΓ hw j) (norm_nonneg _) (by positivity)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have h6 := List.sum_le_length_nsmul _ _ h5
  rw [List.length_map, nsmul_eq_mul] at h6
  refine h6.trans ?_
  calc _ ≤ 4 * (1 / ε) * (4 * w * (Γ₀ * (1 / ε))) := by gcongr; linarith
    _ = _ := by ring

end sizes

end ImpurityComplexity.GaussianBath
