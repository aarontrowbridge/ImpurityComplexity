import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Polynomial-Time Quadrature for Gapless Gaussian Baths at β = 0

Using Mathlib's `Complex.tsum_exp_neg_quadratic` (Jacobi theta / Poisson summation), we prove
that the exact `β = 0` Gaussian bath correlation function `K(s) = exp(-s^2 / 4)` is approximated
uniformly on `s ∈ [0, ∞)` to error `≤ 5 ε` by an explicit finite sum of
`M = 2 M₀ + 1 ≤ (3 / π) log(1 / ε) + 3 = O(log(1 / ε))` complex exponentials
`∑_{m=-M₀}^{M₀} W_m exp(-i ω_m s)` with `ω_m = m h - i α` (`Im ω_m = -α < 0`).

Combined with Proposition 1 (`4^{O(M)}`), this places real-time correlators of a gapless
Gaussian bath at `β = 0` (with arbitrary interacting `H_imp` and arbitrary impurity drives)
in `P` (`poly(t, 1/δ)`).
-/

namespace ImpurityComplexity

open Complex Real

section GaussianPoisson

/-- Helper: split a summable `ℤ`-indexed series into `0`, positive, and negative parts. -/
lemma tsum_int_split {f : ℤ → ℂ} (hf : Summable f) :
    ∑' k : ℤ, f k = f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  have hpos : Summable (fun n : ℕ => f (n : ℤ)) :=
    hf.comp_injective (fun a b h => by omega)
  have hneg : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    hf.comp_injective (fun a b h => by omega)
  rw [tsum_of_nat_of_neg_add_one hpos hneg, hpos.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]

/-- Exact Poisson summation identity for the shifted-line Gaussian trapezoidal rule:
    `(h / √π) ∑'_{m : ℤ} exp(-(m h - i α)^2 - i (m h - i α) s)
      = ∑'_{k : ℤ} exp(-(s + 2 π k / h)^2 / 4 + 2 π k α / h)`. -/
theorem gaussian_shifted_poisson (h α s : ℝ) (hh : 0 < h) :
    ((h / Real.sqrt Real.pi : ℝ) : ℂ) *
      (∑' m : ℤ, Complex.exp (-((m : ℂ) * h - I * α) ^ 2 - I * ((m : ℂ) * h - I * α) * s)) =
    ∑' k : ℤ, Complex.exp ((-(s + 2 * Real.pi * k / h) ^ 2 / 4 + 2 * Real.pi * k * α / h : ℝ)) := by
  have ha_real : 0 < h ^ 2 / Real.pi := div_pos (sq_pos_of_pos hh) Real.pi_pos
  have ha : 0 < ((h ^ 2 / Real.pi : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact ha_real
  set a : ℂ := ((h ^ 2 / Real.pi : ℝ) : ℂ)
  set b : ℂ := I * (h : ℂ) * (2 * (α : ℂ) - (s : ℂ)) / (2 * (Real.pi : ℂ))
  have hpoiss := Complex.tsum_exp_neg_quadratic ha b
  have hsqrt : a ^ (1 / 2 : ℂ) = ((h / Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h1 : a ^ (1 / 2 : ℂ) = (((h ^ 2 / Real.pi : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ha_real.le]; simp [a]
    rw [h1]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg h), Real.sqrt_sq hh.le]
  have hsqrt_ne : ((h / Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos hh (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  have hpoiss' :
      ((h / Real.sqrt Real.pi : ℝ) : ℂ) * (∑' m : ℤ, Complex.exp (-↑Real.pi * a * (m : ℂ) ^ 2 + 2 * ↑Real.pi * b * (m : ℂ))) =
      ∑' k : ℤ, Complex.exp (-↑Real.pi / a * ((k : ℂ) + I * b) ^ 2) := by
    rw [hpoiss, hsqrt, one_div, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  have hmul := congrArg (fun z : ℂ => Complex.exp (((α ^ 2 - α * s : ℝ) : ℂ)) * z) hpoiss'
  have hL :
      Complex.exp (((α ^ 2 - α * s : ℝ) : ℂ)) *
        (((h / Real.sqrt Real.pi : ℝ) : ℂ) *
          (∑' m : ℤ, Complex.exp (-↑Real.pi * a * (m : ℂ) ^ 2 + 2 * ↑Real.pi * b * (m : ℂ)))) =
      ((h / Real.sqrt Real.pi : ℝ) : ℂ) *
        (∑' m : ℤ, Complex.exp (-((m : ℂ) * h - I * α) ^ 2 - I * ((m : ℂ) * h - I * α) * s)) := by
    rw [mul_left_comm, ← tsum_mul_left]
    congr 1; apply tsum_congr; intro m
    rw [← Complex.exp_add]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [a, b]
    push_cast
    field_simp [hpi]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hR :
      Complex.exp (((α ^ 2 - α * s : ℝ) : ℂ)) *
        (∑' k : ℤ, Complex.exp (-↑Real.pi / a * ((k : ℂ) + I * b) ^ 2)) =
      ∑' k : ℤ, Complex.exp ((-(s + 2 * Real.pi * k / h) ^ 2 / 4 + 2 * Real.pi * k * α / h : ℝ)) := by
    rw [← tsum_mul_left]
    apply tsum_congr; intro k
    rw [← Complex.exp_add]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hI4 : (I : ℂ) ^ 4 = 1 := by
      calc (I : ℂ) ^ 4 = (I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    simp only [a, b]
    push_cast
    field_simp [hpi, hhC]
    ring_nf
    rw [hI4, Complex.I_sq]
    ring
  rw [hL, hR] at hmul
  exact hmul

/-- Helper: geometric-series bound `∑'_{j : ℕ} r^(j+1) = r / (1 - r)` for `0 ≤ r < 1`. -/
lemma tsum_geom_succ_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' j : ℕ, r ^ (j + 1)) = r / (1 - r) := by
  have h1 : (fun j : ℕ => r ^ (j + 1)) = fun j : ℕ => r * r ^ j := by
    funext j; rw [pow_succ']
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

set_option maxHeartbeats 400000 in
/-- **Polynomial-time explicit quadrature for gapless Gaussian baths at β = 0:**
    For any `ε ∈ (0, 1/4]`, setting `L = log(1/ε)`, `h = π / √(2 L)`, `α = π / (4 h)`,
    and `M₀ = ⌈√(9 L / 8) / h⌉`, the explicit `2 M₀ + 1` complex modes
    `ω_m = m h - i α`, `W_m = (h / √π) exp(-ω_m^2)` approximate `exp(-s^2 / 4)` uniformly
    for all `s ≥ 0` to error `≤ 5 ε`, with mode count `2 M₀ + 1 ≤ (3 / π) log(1/ε) + 3`. -/
theorem gaussian_beta0_quadrature_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (s : ℝ) (hs : 0 ≤ s) :
    let L := Real.log (1 / ε)
    let h := Real.pi / Real.sqrt (2 * L)
    let α := Real.pi / (4 * h)
    let M₀ : ℕ := Nat.ceil (Real.sqrt (9 * L / 8) / h)
    ‖Complex.exp (-(s ^ 2 / 4 : ℝ)) -
      ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ),
        ((h / Real.sqrt Real.pi : ℝ) : ℂ) *
          Complex.exp (-((m : ℂ) * h - I * α) ^ 2) *
          Complex.exp (-I * ((m : ℂ) * h - I * α) * s)‖ ≤ 5 * ε := by
  intro L h α M₀
  have hL_ge : Real.log 4 ≤ L := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε0]; linarith
  have hlog4_gt : (1 : ℝ) < Real.log 4 := by
    have : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
  have hL_pos : 0 < L := lt_trans (by norm_num) (lt_of_lt_of_le hlog4_gt hL_ge)
  have hsqrt2L_pos : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by linarith)
  have hh_pos : 0 < h := div_pos Real.pi_pos hsqrt2L_pos
  have hα_pos : 0 < α := div_pos Real.pi_pos (by linarith)
  have hpi2_h2 : Real.pi ^ 2 / (2 * h ^ 2) = L := by
    simp only [h]
    rw [div_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * L)]
    field_simp [Real.pi_ne_zero]
  have hα_sq : α ^ 2 = L / 8 := by
    simp only [α, h]
    have : Real.pi / (4 * (Real.pi / Real.sqrt (2 * L))) = Real.sqrt (2 * L) / 4 := by
      field_simp [Real.pi_ne_zero]
    rw [this, div_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * L)]
    ring
  have hexp_negL : Real.exp (-L) = ε := by
    simp only [L, one_div, Real.log_inv, neg_neg]
    exact Real.exp_log hε0
  have hpoiss := gaussian_shifted_poisson h α s hh_pos
  let f : ℤ → ℂ := fun m =>
    ((h / Real.sqrt Real.pi : ℝ) : ℂ) *
      Complex.exp (-((m : ℂ) * h - I * α) ^ 2 - I * ((m : ℂ) * h - I * α) * s)
  let g : ℤ → ℂ := fun k =>
    Complex.exp ((-(s + 2 * Real.pi * k / h) ^ 2 / 4 + 2 * Real.pi * k * α / h : ℝ))
  have hpoiss_fg : ∑' m : ℤ, f m = ∑' k : ℤ, g k := by
    simpa [f, g, tsum_mul_left] using hpoiss
  have hg_norm : ∀ k : ℤ, k ≠ 0 → ‖g k‖ ≤ ε ^ k.natAbs := by
    intro k hk
    simp only [g, Complex.norm_exp, Complex.ofReal_re]
    rw [← hexp_negL, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have h2pi_a : 2 * Real.pi * α / h = L := by
      have : 2 * Real.pi * α / h = Real.pi ^ 2 / (2 * h ^ 2) := by
        simp only [α]; field_simp [hh_pos.ne']; ring
      rw [this, hpi2_h2]
    rcases Int.lt_or_gt_of_ne hk with hkneg | hkpos
    · have hk_eq : (k : ℝ) = -(k.natAbs : ℝ) := by
        have : k = -(k.natAbs : ℤ) := by omega
        exact_mod_cast this
      have hsq_nonneg : 0 ≤ (s + 2 * Real.pi * (k : ℝ) / h) ^ 2 / 4 := by positivity
      have hterm : 2 * Real.pi * (k : ℝ) * α / h = -((k.natAbs : ℝ) * L) := by
        rw [hk_eq]
        calc 2 * Real.pi * -(k.natAbs : ℝ) * α / h
            = -(k.natAbs : ℝ) * (2 * Real.pi * α / h) := by ring
          _ = -((k.natAbs : ℝ) * L) := by rw [h2pi_a]; ring
      linarith
    · have hk_eq : (k : ℝ) = (k.natAbs : ℝ) := by
        have hk' : k = (k.natAbs : ℤ) := by omega
        rw [hk', Int.cast_natCast, Int.natAbs_natCast]
      have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
      have hcross : 0 ≤ s * (2 * Real.pi * (k : ℝ) / h) := by
        rw [hk_eq]; positivity
      have hpi_sq : (2 * Real.pi * (k : ℝ) / h) ^ 2 / 4 = (k.natAbs : ℝ) ^ 2 * (2 * L) := by
        rw [hk_eq]
        have : (2 * Real.pi * (k.natAbs : ℝ) / h) ^ 2 / 4 = (k.natAbs : ℝ) ^ 2 * (2 * (Real.pi ^ 2 / (2 * h ^ 2))) := by
          field_simp [hh_pos.ne']; ring
        rw [this, hpi2_h2]
      have hlin : 2 * Real.pi * (k : ℝ) * α / h = (k.natAbs : ℝ) * L := by
        rw [hk_eq]
        calc 2 * Real.pi * (k.natAbs : ℝ) * α / h
            = (k.natAbs : ℝ) * (2 * Real.pi * α / h) := by ring
          _ = (k.natAbs : ℝ) * L := by rw [h2pi_a]
      have hsq_ge : (k.natAbs : ℝ) ≤ (k.natAbs : ℝ) ^ 2 := by nlinarith
      have hquad : (s + 2 * Real.pi * (k : ℝ) / h) ^ 2 / 4 ≥ (2 * Real.pi * (k : ℝ) / h) ^ 2 / 4 := by
        nlinarith [sq_nonneg s]
      nlinarith
  have hg_summable : Summable g := by
    refine Summable.of_norm ?_
    have hpos : Summable (fun j : ℕ => ε ^ (j + 1)) := by
      simpa [pow_succ'] using (summable_geometric_of_lt_one hε0.le (by linarith)).mul_left ε
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · rw [← summable_nat_add_iff 1]
      exact hpos.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        have h1 := hg_norm ((n + 1 : ℕ) : ℤ) (by omega)
        have habs : ((n + 1 : ℕ) : ℤ).natAbs = n + 1 := by omega
        rw [habs] at h1; exact h1)
    · rw [← summable_nat_add_iff 1]
      exact hpos.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        have h1 := hg_norm (-((n + 1 : ℕ) : ℤ)) (by omega)
        have habs : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
        rw [habs] at h1; exact h1)
  have halias : ‖g 0 - ∑' k : ℤ, g k‖ ≤ 4 * ε := by
    rw [tsum_int_split hg_summable]
    have heq : g 0 - (g 0 + (∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ))) =
        -((∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ))) := by ring
    rw [heq, norm_neg]
    have hgeom : Summable (fun j : ℕ => ε ^ (j + 1)) := by
      simpa [pow_succ'] using (summable_geometric_of_lt_one hε0.le (by linarith)).mul_left ε
    have hp1 : ‖∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)‖ ≤ ε / (1 - ε) := by
      calc ‖∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)‖
          ≤ ∑' n : ℕ, ‖g ((n + 1 : ℕ) : ℤ)‖ :=
            norm_tsum_le_tsum_norm (hg_summable.norm.comp_injective (fun a b h => by omega))
        _ ≤ ∑' n : ℕ, ε ^ (n + 1) := Summable.tsum_le_tsum (fun n => by
            have h1 := hg_norm ((n + 1 : ℕ) : ℤ) (by omega)
            have habs : ((n + 1 : ℕ) : ℤ).natAbs = n + 1 := by omega
            rw [habs] at h1; exact h1)
            (hg_summable.norm.comp_injective (fun a b h => by omega)) hgeom
        _ = ε / (1 - ε) := tsum_geom_succ_le hε0.le (by linarith)
    have hp2 : ‖∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ))‖ ≤ ε / (1 - ε) := by
      calc ‖∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ))‖
          ≤ ∑' n : ℕ, ‖g (-((n + 1 : ℕ) : ℤ))‖ :=
            norm_tsum_le_tsum_norm (hg_summable.norm.comp_injective (fun a b h => by omega))
        _ ≤ ∑' n : ℕ, ε ^ (n + 1) := Summable.tsum_le_tsum (fun n => by
            have h1 := hg_norm (-((n + 1 : ℕ) : ℤ)) (by omega)
            have habs : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
            rw [habs] at h1; exact h1)
            (hg_summable.norm.comp_injective (fun a b h => by omega)) hgeom
        _ = ε / (1 - ε) := tsum_geom_succ_le hε0.le (by linarith)
    have h4 : 2 * (ε / (1 - ε)) ≤ 4 * ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 - ε)]
      nlinarith
    calc ‖(∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ))‖
        ≤ ‖∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)‖ + ‖∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ))‖ := norm_add_le _ _
      _ ≤ ε / (1 - ε) + ε / (1 - ε) := add_le_add hp1 hp2
      _ ≤ 4 * ε := by linarith
  have hf_norm : ∀ m : ℤ, ‖f m‖ = (h / Real.sqrt Real.pi) * Real.exp (α ^ 2 - α * s - ((m : ℝ) * h) ^ 2) := by
    intro m
    simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hh_pos (Real.sqrt_pos.mpr Real.pi_pos)).le]
    rw [Complex.norm_exp]
    congr 2
    have hre : (-((m : ℂ) * h - I * α) ^ 2 - I * ((m : ℂ) * h - I * α) * s).re =
        α ^ 2 - α * s - ((m : ℝ) * h) ^ 2 := by
      simp only [sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.neg_re]; ring
    exact hre
  have hR_le : Real.sqrt (9 * L / 8) ≤ (M₀ : ℝ) * h := by
    have hceil : Real.sqrt (9 * L / 8) / h ≤ (M₀ : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hh_pos).mp hceil
  have h2Rh : 4 ≤ 2 * ((M₀ : ℝ) * h) * h := by
    have h1 : 2 * Real.sqrt (9 * L / 8) * h = 3 * Real.pi / 2 := by
      simp only [h]
      have hsq : Real.sqrt (9 * L / 8) / Real.sqrt (2 * L) = 3 / 4 := by
        rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ 9 * L / 8)]
        have : (9 * L / 8) / (2 * L) = (3 / 4) ^ 2 := by field_simp [hL_pos.ne']; ring
        rw [this, Real.sqrt_sq (by norm_num)]
      calc 2 * Real.sqrt (9 * L / 8) * (Real.pi / Real.sqrt (2 * L))
          = 2 * Real.pi * (Real.sqrt (9 * L / 8) / Real.sqrt (2 * L)) := by ring
        _ = 2 * Real.pi * (3 / 4) := by rw [hsq]
        _ = 3 * Real.pi / 2 := by ring
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2 : 2 * Real.sqrt (9 * L / 8) * h ≤ 2 * ((M₀ : ℝ) * h) * h := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (by norm_num : (0 : ℝ) ≤ 2)) hh_pos.le
      linarith
    linarith
  have htail_pt : ∀ m : ℤ, M₀ < m.natAbs →
      ‖f m‖ ≤ (h / Real.sqrt Real.pi) * ε * Real.exp (-4) ^ (m.natAbs - M₀) := by
    intro m hm
    rw [hf_norm m]
    have hM0_sq : 9 * L / 8 ≤ ((M₀ : ℝ) * h) ^ 2 := by
      have hsq : Real.sqrt (9 * L / 8) ^ 2 = 9 * L / 8 := Real.sq_sqrt (by positivity)
      calc 9 * L / 8 = Real.sqrt (9 * L / 8) ^ 2 := hsq.symm
        _ ≤ ((M₀ : ℝ) * h) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_le 2
    have hm_abs : (m : ℝ) ^ 2 = (m.natAbs : ℝ) ^ 2 := by
      have hm' : (m : ℤ) ^ 2 = ((m.natAbs : ℤ) ^ 2) := (Int.natAbs_sq m).symm
      rw [← Int.cast_pow, hm', Int.cast_pow, Int.cast_natCast]
    have hdiff : (m.natAbs : ℝ) = (M₀ : ℝ) + ((m.natAbs - M₀ : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_cancel' hm.le).symm
    have hmh_sq : ((m : ℝ) * h) ^ 2 ≥ 9 * L / 8 + ((m.natAbs - M₀ : ℕ) : ℝ) * 4 := by
      have hstep : ((m : ℝ) * h) ^ 2 = ((M₀ : ℝ) * h) ^ 2 +
          ((m.natAbs - M₀ : ℕ) : ℝ) * (2 * ((M₀ : ℝ) * h) * h) +
          (((m.natAbs - M₀ : ℕ) : ℝ) * h) ^ 2 := by
        rw [mul_pow, hm_abs, hdiff]; ring
      have hd_nonneg : (0 : ℝ) ≤ ((m.natAbs - M₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      have hterm2 : ((m.natAbs - M₀ : ℕ) : ℝ) * 4 ≤ ((m.natAbs - M₀ : ℕ) : ℝ) * (2 * ((M₀ : ℝ) * h) * h) :=
        mul_le_mul_of_nonneg_left h2Rh hd_nonneg
      have hterm3 : 0 ≤ (((m.natAbs - M₀ : ℕ) : ℝ) * h) ^ 2 := sq_nonneg _
      linarith
    rw [mul_assoc, ← hexp_negL, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_pos hh_pos (Real.sqrt_pos.mpr Real.pi_pos)).le
    have hαs : 0 ≤ α * s := mul_nonneg hα_pos.le hs
    linarith [hα_sq]
  have hf_summable : Summable f := by
    refine Summable.of_norm ?_
    have hgeom : Summable (fun j : ℕ => (h / Real.sqrt Real.pi) * ε * Real.exp (-4) ^ (j + 1)) := by
      have hr : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      simpa [pow_succ'] using
        ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (Real.exp (-4))).mul_left ((h / Real.sqrt Real.pi) * ε)
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · rw [← summable_nat_add_iff (M₀ + 1)]
      exact hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        have h1 := htail_pt ((n + (M₀ + 1) : ℕ) : ℤ) (by omega)
        have hsub : ((n + (M₀ + 1) : ℕ) : ℤ).natAbs - M₀ = n + 1 := by omega
        rw [hsub] at h1; exact h1)
    · rw [← summable_nat_add_iff (M₀ + 1)]
      exact hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        have h1 := htail_pt (-((n + (M₀ + 1) : ℕ) : ℤ)) (by omega)
        have hsub : (-((n + (M₀ + 1) : ℕ) : ℤ)).natAbs - M₀ = n + 1 := by omega
        rw [hsub] at h1; exact h1)
  have htail : ‖(∑' m : ℤ, f m) - ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), f m‖ ≤ ε := by
    have hsplit : ∑' m : ℤ, f m =
        (∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), f m) +
        (∑' n : ℕ, f ((M₀ + 1 + n : ℕ) : ℤ)) +
        (∑' n : ℕ, f (-((M₀ + 1 + n : ℕ) : ℤ))) := by
      rw [tsum_int_split hf_summable]
      have hp : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) :=
        hf_summable.comp_injective (fun a b h => by omega)
      have hn : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
        hf_summable.comp_injective (fun a b h => by omega)
      rw [← hp.sum_add_tsum_nat_add M₀, ← hn.sum_add_tsum_nat_add M₀]
      have hIcc : ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), f m =
          f 0 + (∑ i ∈ Finset.range M₀, f ((i + 1 : ℕ) : ℤ)) +
          ∑ i ∈ Finset.range M₀, f (-((i + 1 : ℕ) : ℤ)) := by
        induction M₀ with
        | zero => simp
        | succ k ih =>
          have h1 : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
              insert ((k + 1 : ℕ) : ℤ) (insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
              Finset.sum_range_succ, Finset.sum_range_succ]
          ring
      rw [hIcc]
      have hcongr1 : ∑' n : ℕ, f ((n + M₀ + 1 : ℕ) : ℤ) = ∑' n : ℕ, f ((M₀ + 1 + n : ℕ) : ℤ) := by
        apply tsum_congr; intro n; congr 1; omega
      have hcongr2 : ∑' n : ℕ, f (-((n + M₀ + 1 : ℕ) : ℤ)) = ∑' n : ℕ, f (-((M₀ + 1 + n : ℕ) : ℤ)) := by
        apply tsum_congr; intro n; congr 1; omega
      rw [hcongr1, hcongr2]
      ring
    rw [hsplit]
    have hsub_eq : (∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), f m) +
        (∑' n : ℕ, f ((M₀ + 1 + n : ℕ) : ℤ)) +
        (∑' n : ℕ, f (-((M₀ + 1 + n : ℕ) : ℤ))) -
        (∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), f m) =
        (∑' n : ℕ, f ((M₀ + 1 + n : ℕ) : ℤ)) + (∑' n : ℕ, f (-((M₀ + 1 + n : ℕ) : ℤ))) := by ring
    rw [hsub_eq]
    have hr0 : 0 ≤ Real.exp (-4) := (Real.exp_pos _).le
    have hr1 : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hgeom : Summable (fun j : ℕ => (h / Real.sqrt Real.pi) * ε * Real.exp (-4) ^ (j + 1)) := by
      simpa [pow_succ'] using
        ((summable_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-4))).mul_left ((h / Real.sqrt Real.pi) * ε)
    have hsum_val : (∑' j : ℕ, (h / Real.sqrt Real.pi) * ε * Real.exp (-4) ^ (j + 1)) =
        (h / Real.sqrt Real.pi) * ε * (Real.exp (-4) / (1 - Real.exp (-4))) := by
      rw [tsum_mul_left, tsum_geom_succ_le hr0 hr1]
    have ht1 : ‖∑' n : ℕ, f ((M₀ + 1 + n : ℕ) : ℤ)‖ ≤
        (h / Real.sqrt Real.pi) * ε * (Real.exp (-4) / (1 - Real.exp (-4))) := by
      calc ‖∑' n : ℕ, f ((M₀ + 1 + n : ℕ) : ℤ)‖
          ≤ ∑' n : ℕ, ‖f ((M₀ + 1 + n : ℕ) : ℤ)‖ :=
            norm_tsum_le_tsum_norm (hf_summable.norm.comp_injective (fun a b h => by omega))
        _ ≤ ∑' n : ℕ, (h / Real.sqrt Real.pi) * ε * Real.exp (-4) ^ (n + 1) :=
            Summable.tsum_le_tsum (fun n => by
              have h1 := htail_pt ((M₀ + 1 + n : ℕ) : ℤ) (by omega)
              have hsub : ((M₀ + 1 + n : ℕ) : ℤ).natAbs - M₀ = n + 1 := by omega
              rw [hsub] at h1; exact h1)
              (hf_summable.norm.comp_injective (fun a b h => by omega)) hgeom
        _ = _ := hsum_val
    have ht2 : ‖∑' n : ℕ, f (-((M₀ + 1 + n : ℕ) : ℤ))‖ ≤
        (h / Real.sqrt Real.pi) * ε * (Real.exp (-4) / (1 - Real.exp (-4))) := by
      calc ‖∑' n : ℕ, f (-((M₀ + 1 + n : ℕ) : ℤ))‖
          ≤ ∑' n : ℕ, ‖f (-((M₀ + 1 + n : ℕ) : ℤ))‖ :=
            norm_tsum_le_tsum_norm (hf_summable.norm.comp_injective (fun a b h => by omega))
        _ ≤ ∑' n : ℕ, (h / Real.sqrt Real.pi) * ε * Real.exp (-4) ^ (n + 1) :=
            Summable.tsum_le_tsum (fun n => by
              have h1 := htail_pt (-((M₀ + 1 + n : ℕ) : ℤ)) (by omega)
              have hsub : (-((M₀ + 1 + n : ℕ) : ℤ)).natAbs - M₀ = n + 1 := by omega
              rw [hsub] at h1; exact h1)
              (hf_summable.norm.comp_injective (fun a b h => by omega)) hgeom
        _ = _ := hsum_val
    have hh_le : h / Real.sqrt Real.pi ≤ 2 := by
      have h1 : h / Real.sqrt Real.pi = Real.sqrt Real.pi / Real.sqrt (2 * L) := by
        simp only [h]
        rw [div_div]
        have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hsqrt2L_pos.ne']
        rw [Real.sq_sqrt Real.pi_pos.le]
      rw [h1, div_le_iff₀ hsqrt2L_pos]
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hsqrtpi : Real.sqrt Real.pi ≤ 2 := by
        calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hpi4.le
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt2L_ge1 : 1 ≤ Real.sqrt (2 * L) := by
        calc (1 : ℝ) = Real.sqrt 1 := by norm_num
          _ ≤ Real.sqrt (2 * L) := Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hexp4 : Real.exp (-4) ≤ 1 / 16 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h16 : (16 : ℝ) ≤ Real.exp 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
          _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h16
    have hfrac : Real.exp (-4) / (1 - Real.exp (-4)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hcoeff : 2 * ((h / Real.sqrt Real.pi) * (Real.exp (-4) / (1 - Real.exp (-4)))) ≤ 1 := by
      have : (h / Real.sqrt Real.pi) * (Real.exp (-4) / (1 - Real.exp (-4))) ≤ 2 * (1 / 4) :=
        mul_le_mul hh_le hfrac (div_nonneg hr0 (by linarith)) (by norm_num)
      linarith
    calc ‖(∑' n : ℕ, f ((M₀ + 1 + n : ℕ) : ℤ)) + ∑' n : ℕ, f (-((M₀ + 1 + n : ℕ) : ℤ))‖
        ≤ ‖∑' n : ℕ, f ((M₀ + 1 + n : ℕ) : ℤ)‖ + ‖∑' n : ℕ, f (-((M₀ + 1 + n : ℕ) : ℤ))‖ :=
          norm_add_le _ _
      _ ≤ 2 * ((h / Real.sqrt Real.pi) * ε * (Real.exp (-4) / (1 - Real.exp (-4)))) := by linarith
      _ = 2 * ((h / Real.sqrt Real.pi) * (Real.exp (-4) / (1 - Real.exp (-4)))) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hcoeff hε0.le
      _ = ε := one_mul ε
  have hg0 : g 0 = Complex.exp (-(s ^ 2 / 4 : ℝ)) := by
    simp only [g, Int.cast_zero, mul_zero, zero_div, add_zero, zero_mul]
    congr 1; push_cast; ring
  have hf_eq : ∀ m : ℤ,
      ((h / Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (-((m : ℂ) * h - I * α) ^ 2) *
        Complex.exp (-I * ((m : ℂ) * h - I * α) * s) = f m := by
    intro m; simp only [f, mul_assoc, ← Complex.exp_add]; congr 2; ring
  simp_rw [hf_eq]
  rw [← hg0]
  calc ‖g 0 - ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), f m‖
      = ‖(g 0 - ∑' k : ℤ, g k) + ((∑' m : ℤ, f m) - ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), f m)‖ := by
        rw [hpoiss_fg]; congr 1; ring
    _ ≤ ‖g 0 - ∑' k : ℤ, g k‖ + ‖(∑' m : ℤ, f m) - ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), f m‖ :=
        norm_add_le _ _
    _ ≤ 4 * ε + ε := add_le_add halias htail
    _ = 5 * ε := by ring

/-- **Linear logarithmic mode count:** `2 M₀ + 1 ≤ (3 / π) log(1 / ε) + 3`. -/
theorem gaussian_beta0_mode_count {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    let L := Real.log (1 / ε)
    let h := Real.pi / Real.sqrt (2 * L)
    let M₀ : ℕ := Nat.ceil (Real.sqrt (9 * L / 8) / h)
    (2 * M₀ + 1 : ℝ) ≤ (3 / Real.pi) * L + 3 := by
  intro L h M₀
  have hL_ge : Real.log 4 ≤ L := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε0]; linarith
  have hlog4_gt : (1 : ℝ) < Real.log 4 := by
    have : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
  have hL_pos : 0 < L := lt_trans (by norm_num) (lt_of_lt_of_le hlog4_gt hL_ge)
  have hh_pos : 0 < h := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by linarith))
  have hceil : (M₀ : ℝ) < Real.sqrt (9 * L / 8) / h + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.sqrt_nonneg _) hh_pos.le)
  have hratio : Real.sqrt (9 * L / 8) / h = (3 / (2 * Real.pi)) * L := by
    simp only [h]
    rw [div_div_eq_mul_div, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 9 * L / 8)]
    have hprod : (9 * L / 8) * (2 * L) = (3 * L / 2) ^ 2 := by ring
    rw [hprod, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 3 * L / 2)]
    ring
  rw [hratio] at hceil
  have h2 : 2 * ((3 / (2 * Real.pi)) * L) = (3 / Real.pi) * L := by ring
  linarith

end GaussianPoisson

end ImpurityComplexity
