import ImpurityComplexity.GaussianPolyTime
import ImpurityComplexity.BitCost

/-!
# Bit complexity of the $\beta = 0$ Gaussian quadrature rule (Proposition 4)

This module establishes explicit node/weight bounds and `BitComputes` bit-complexity
bounds for the shifted-line Poisson summation rule of `GaussianPolyTime.lean`:

- `gaussian_beta0_weight_le`: every quadrature weight $w_m = \frac{h}{\sqrt{\pi}} e^{-z_m^2}$
  satisfies $\|w_m\| \le 2 \varepsilon^{-1}$ (so $\log W = O(\log(1/\varepsilon))$), and
  every exponential factor $e^{-i z_m s}$ satisfies $\|e^{-i z_m s}\| \le 1$ for $s \ge 0$.
- `gaussian_beta0_bits`: for any family $s : \Omega \to \mathbb{R}_{\ge 0}$, evaluating the
  truncated Gaussian quadrature sum $\sum_{|m| \le M_0} w_m e^{-i z_m s(\omega)}$ takes
  $n = 2(2 M_0 + 1) + 1 \le \frac{6}{\pi}\ln(1/\varepsilon) + 7$ arithmetic operations at
  precision $b \le 60(\ln(1/\varepsilon) + 2)^2$ bits, with rounding error at most $\varepsilon$
  and total error at most $6\varepsilon$ uniformly for all $s \ge 0$.
-/

namespace ImpurityComplexity

namespace GaussianPoisson

open Complex ImpurityComplexity.Arith

noncomputable def gaussL (ε : ℝ) : ℝ := Real.log (1 / ε)
noncomputable def gaussH (ε : ℝ) : ℝ := Real.pi / Real.sqrt (2 * gaussL ε)
noncomputable def gaussAlpha (ε : ℝ) : ℝ := Real.pi / (4 * gaussH ε)
noncomputable def gaussM0 (ε : ℝ) : ℕ := Nat.ceil (Real.sqrt (9 * gaussL ε / 8) / gaussH ε)
noncomputable def gaussNode (ε : ℝ) (m : ℤ) : ℂ := (m : ℂ) * gaussH ε - I * gaussAlpha ε
noncomputable def gaussWeight (ε : ℝ) (m : ℤ) : ℂ :=
  ((gaussH ε / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (-(gaussNode ε m ^ 2))
noncomputable def gaussPhase (ε : ℝ) (m : ℤ) (s : ℝ) : ℂ :=
  Complex.exp (-I * gaussNode ε m * (s : ℂ))
noncomputable def gaussSum (ε : ℝ) (s : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(gaussM0 ε : ℤ)) (gaussM0 ε : ℤ), gaussWeight ε m * gaussPhase ε m s

/-- Input set for the $\beta = 0$ Gaussian quadrature sum: the $2 M_0 + 1$ weights $w_m$ and
    exponential factors $e^{-i z_m s(\omega)}$. -/
noncomputable def gaussIn {Ω : Type*} (ε : ℝ) (s : Ω → ℝ) : Set (Ω → ℂ) :=
  {f | ∃ m ∈ Finset.Icc (-(gaussM0 ε : ℤ)) (gaussM0 ε : ℤ),
    f = (fun _ => gaussWeight ε m) ∨ f = (fun ω => gaussPhase ε m (s ω))}

/-- Explicit weight bound `‖gaussWeight ε m‖ ≤ 2 * ε⁻¹` and exponential factor bound
    `‖gaussPhase ε m s‖ ≤ 1` for `s ≥ 0`. -/
theorem gaussian_beta0_weight_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (m : ℤ) :
    ‖gaussWeight ε m‖ ≤ 2 * (1 / ε) ∧ ∀ s : ℝ, 0 ≤ s → ‖gaussPhase ε m s‖ ≤ 1 := by
  have hL_ge : Real.log 4 ≤ gaussL ε := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε0]; linarith
  have hlog4_gt : (1 : ℝ) < Real.log 4 := by
    have : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
  have hL_pos : 0 < gaussL ε := lt_trans (by norm_num) (lt_of_lt_of_le hlog4_gt hL_ge)
  have hh_pos : 0 < gaussH ε := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by linarith))
  have hα_nn : 0 ≤ gaussAlpha ε := div_nonneg Real.pi_pos.le (by positivity)
  have hsqrtpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hh_le : gaussH ε / Real.sqrt Real.pi ≤ 2 := by
    have hsqrt2L : 1 ≤ Real.sqrt (2 * gaussL ε) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hpi_le : Real.pi ≤ 2 * Real.sqrt Real.pi := by
      have h1 : Real.pi < 4 := Real.pi_lt_four
      have h2 : Real.sqrt Real.pi ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      have h3 : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
        (Real.mul_self_sqrt Real.pi_pos.le).symm
      nlinarith
    have hdiv : gaussH ε / Real.sqrt Real.pi =
        Real.pi / (Real.sqrt (2 * gaussL ε) * Real.sqrt Real.pi) := by
      simp only [gaussH, div_div]
    rw [hdiv, div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by linarith)) hsqrtpi)]
    nlinarith
  constructor
  · unfold gaussWeight
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hh_pos hsqrtpi),
      Complex.norm_exp]
    have hre : (-(gaussNode ε m ^ 2)).re = gaussAlpha ε ^ 2 - ((m : ℝ) * gaussH ε) ^ 2 := by
      simp only [gaussNode, sq, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
        Complex.intCast_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    have hexp_le : Real.exp (gaussAlpha ε ^ 2 - ((m : ℝ) * gaussH ε) ^ 2) ≤ 1 / ε := by
      have hα_eq : gaussAlpha ε = Real.sqrt (2 * gaussL ε) / 4 := by
        unfold gaussAlpha gaussH
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hsq : Real.sqrt (2 * gaussL ε) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        field_simp
      have hα2 : gaussAlpha ε ^ 2 = gaussL ε / 8 := by
        rw [hα_eq, div_pow, Real.sq_sqrt (by linarith)]; ring
      have h1 : gaussAlpha ε ^ 2 - ((m : ℝ) * gaussH ε) ^ 2 ≤ gaussL ε := by
        have hsq : 0 ≤ ((m : ℝ) * gaussH ε) ^ 2 := sq_nonneg _
        linarith
      calc Real.exp (gaussAlpha ε ^ 2 - ((m : ℝ) * gaussH ε) ^ 2)
          ≤ Real.exp (gaussL ε) := Real.exp_le_exp.mpr h1
        _ = 1 / ε := Real.exp_log (by positivity)
    exact mul_le_mul hh_le hexp_le (Real.exp_nonneg _) (by norm_num)
  · intro s hs
    unfold gaussPhase
    rw [Complex.norm_exp]
    have hre : (-I * gaussNode ε m * (s : ℂ)).re = -(gaussAlpha ε * s) := by
      simp only [gaussNode, Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.sub_im,
        Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- **Bit complexity of Proposition 4 ($\beta = 0$ Gaussian quadrature).**
    The truncated shifted-line Poisson quadrature sum `gaussSum ε (s ω)` is computable in
    `n ≤ (6 / π) log(1/ε) + 7` operations at precision `b ≤ 60 * (log(1/ε) + 2)^2` bits
    (rounding error at most `ε`), yielding total error at most `6 * ε` against `exp(-s²/4)`
    uniformly for all `s ≥ 0`. -/
theorem gaussian_beta0_bits {Ω : Type*} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (s : Ω → ℝ) (hs : ∀ ω, 0 ≤ s ω) :
    ∃ (n b : ℕ), BitComputes (gaussIn ε s) {fun ω => gaussSum ε (s ω)} n b ε ∧
      (n : ℝ) ≤ (6 / Real.pi) * gaussL ε + 7 ∧
      (b : ℝ) ≤ 60 * (gaussL ε + 2) ^ 2 ∧
      (∀ x ∈ gaussIn ε s, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
      ∀ ω, ‖Complex.exp (-(s ω ^ 2 / 4 : ℝ)) - gaussSum ε (s ω)‖ ≤ 5 * ε := by
  have hL_ge : Real.log 4 ≤ gaussL ε := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε0]; linarith
  have hlog4_gt : (1 : ℝ) < Real.log 4 := by
    have : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
  have hL1 : 1 ≤ gaussL ε := by linarith
  have hcard : (Finset.Icc (-(gaussM0 ε : ℤ)) (gaussM0 ε : ℤ)).card = 2 * gaussM0 ε + 1 := by
    rw [Int.card_Icc]; omega
  have hM_le : (2 * (gaussM0 ε : ℝ) + 1) ≤ (3 / Real.pi) * gaussL ε + 3 := by
    simpa only [gaussM0, gaussH, gaussL] using gaussian_beta0_mode_count hε0 hε1
  set R : ℝ := ((2 * gaussM0 ε + 1 : ℕ) : ℝ) * (2 * (1 / ε)) + 1 with hRdef
  have hinv_ge : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hM1 : (1 : ℝ) ≤ (2 * gaussM0 ε + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hW_le_R : 2 * (1 / ε) ≤ R := by
    rw [hRdef]
    have h1 : 1 * (2 * (1 / ε)) ≤ ((2 * gaussM0 ε + 1 : ℕ) : ℝ) * (2 * (1 / ε)) :=
      mul_le_mul_of_nonneg_right hM1 (by positivity)
    linarith
  have hR1 : 1 ≤ R := by linarith
  have hterm : ∀ m ∈ Finset.Icc (-(gaussM0 ε : ℤ)) (gaussM0 ε : ℤ),
      BComputes R 1 (gaussIn ε s) {fun ω => gaussWeight ε m * gaussPhase ε m (s ω)} 1 := by
    intro m hm
    refine bcost_mul ⟨m, hm, Or.inl rfl⟩ ⟨m, hm, Or.inr rfl⟩ fun ω => ?_
    obtain ⟨hw, he⟩ := gaussian_beta0_weight_le hε0 hε1 m
    rw [norm_mul]
    calc ‖gaussWeight ε m‖ * ‖gaussPhase ε m (s ω)‖
        ≤ (2 * (1 / ε)) * 1 := mul_le_mul hw (he (s ω) (hs ω)) (norm_nonneg _) (by positivity)
      _ ≤ R := by linarith
  have hsum : BComputes R 1 (gaussIn ε s) {fun ω => gaussSum ε (s ω)}
      ((Finset.Icc (-(gaussM0 ε : ℤ)) (gaussM0 ε : ℤ)).card * (1 + 1) + 1) := by
    refine bcost_sum (Finset.Icc (-(gaussM0 ε : ℤ)) (gaussM0 ε : ℤ)) hterm fun ω => ?_
    calc ∑ m ∈ Finset.Icc (-(gaussM0 ε : ℤ)) (gaussM0 ε : ℤ),
          ‖gaussWeight ε m * gaussPhase ε m (s ω)‖
        ≤ ∑ _m ∈ Finset.Icc (-(gaussM0 ε : ℤ)) (gaussM0 ε : ℤ), (2 * (1 / ε)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          obtain ⟨hw, he⟩ := gaussian_beta0_weight_le hε0 hε1 m
          rw [norm_mul]
          calc _ ≤ (2 * (1 / ε)) * 1 :=
                mul_le_mul hw (he (s ω) (hs ω)) (norm_nonneg _) (by positivity)
            _ = 2 * (1 / ε) := mul_one _
      _ = ((Finset.Icc (-(gaussM0 ε : ℤ)) (gaussM0 ε : ℤ)).card : ℝ) * (2 * (1 / ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ R := by rw [hcard, hRdef]; linarith
  have hS : ∀ x ∈ gaussIn ε s, ∀ ω, ‖x ω‖ ≤ R := by
    rintro x ⟨m, _, rfl | rfl⟩ ω
    · exact (gaussian_beta0_weight_le hε0 hε1 m).1.trans hW_le_R
    · exact ((gaussian_beta0_weight_le hε0 hε1 m).2 (s ω) (hs ω)).trans hR1
  set n : ℕ := (Finset.Icc (-(gaussM0 ε : ℤ)) (gaussM0 ε : ℤ)).card * (1 + 1) + 1 with hndef
  have hn_pos : n ≠ 0 := by omega
  have hbit := hsum.bitComputes hS hR1 one_pos le_rfl hε0 (by linarith)
  have hb_le := bits_le n hR1 one_pos le_rfl hε0 (by linarith)
  have hb_spec := (bits_spec n hR1 one_pos le_rfl hε0 (by linarith)).2 hn_pos
  have hn_bound : (n : ℝ) ≤ (6 / Real.pi) * gaussL ε + 7 := by
    have h1 : (n : ℝ) = 2 * (2 * (gaussM0 ε : ℝ) + 1) + 1 := by
      rw [hndef, hcard]; push_cast; ring
    have h2 : 2 * ((3 / Real.pi) * gaussL ε) = (6 / Real.pi) * gaussL ε := by ring
    linarith
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h3pi : 3 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
  have h6pi : 6 / Real.pi ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
  have hn_simple : (n : ℝ) ≤ 2 * gaussL ε + 7 := by
    have hmul : (6 / Real.pi) * gaussL ε ≤ 2 * gaussL ε :=
      mul_le_mul_of_nonneg_right h6pi (by linarith)
    linarith
  have hR_le : 5 * R ≤ Real.exp (2 * gaussL ε + 6) := by
    have hM_s : ((2 * gaussM0 ε + 1 : ℕ) : ℝ) ≤ gaussL ε + 3 := by
      have hcast : ((2 * gaussM0 ε + 1 : ℕ) : ℝ) = 2 * (gaussM0 ε : ℝ) + 1 := by push_cast; ring
      have hmul : (3 / Real.pi) * gaussL ε ≤ 1 * gaussL ε :=
        mul_le_mul_of_nonneg_right h3pi (by linarith)
      linarith
    have h1 : 5 * R ≤ 10 * (gaussL ε + 3) * (1 / ε) + 5 := by
      rw [hRdef]
      have : ((2 * gaussM0 ε + 1 : ℕ) : ℝ) * (2 * (1 / ε)) ≤ (gaussL ε + 3) * (2 * (1 / ε)) :=
        mul_le_mul_of_nonneg_right hM_s (by positivity)
      linarith
    have h2 : 10 * (gaussL ε + 3) + 5 ≤ Real.exp (gaussL ε + 6) := by
      have h6 : (60 : ℝ) ≤ Real.exp 6 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (60 : ℝ) ≤ 2 ^ 6 := by norm_num
          _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he 6
          _ = Real.exp 6 := by rw [← Real.exp_natCast_mul]; norm_num
      have hL_exp : gaussL ε + 1 ≤ Real.exp (gaussL ε) := Real.add_one_le_exp (gaussL ε)
      have hprod : (gaussL ε + 1) * 60 ≤ Real.exp (gaussL ε) * Real.exp 6 :=
        mul_le_mul hL_exp h6 (by norm_num) (Real.exp_nonneg _)
      rw [← Real.exp_add] at hprod
      linarith
    have h3 : 5 * R ≤ (10 * (gaussL ε + 3) + 5) * (1 / ε) := by
      have h5 : (5 : ℝ) ≤ 5 * (1 / ε) := by linarith
      linarith
    have h4 : (10 * (gaussL ε + 3) + 5) * (1 / ε) ≤
        Real.exp (gaussL ε + 6) * Real.exp (gaussL ε) := by
      have hexpL : Real.exp (gaussL ε) = 1 / ε := Real.exp_log (by positivity)
      rw [hexpL]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [← Real.exp_add] at h4
    have h5 : gaussL ε + 6 + gaussL ε = 2 * gaussL ε + 6 := by ring
    rw [h5] at h4
    linarith
  have hlogR : Real.log (5 * R / 1 ^ 2) ≤ 2 * gaussL ε + 6 := by
    rw [one_pow, div_one]
    calc Real.log (5 * R) ≤ Real.log (Real.exp (2 * gaussL ε + 6)) :=
          Real.log_le_log (by positivity) hR_le
      _ = 2 * gaussL ε + 6 := Real.log_exp _
  have hlog2e : Real.log (2 / (1 * ε)) ≤ gaussL ε + 1 := by
    rw [one_mul, show 2 / ε = 2 * (1 / ε) by ring, Real.log_mul two_ne_zero (by positivity)]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
    change Real.log 2 + gaussL ε ≤ gaussL ε + 1
    linarith
  have hb_bound : (bits n R 1 ε : ℝ) ≤ 60 * (gaussL ε + 2) ^ 2 := by
    have h1 : (n : ℝ) * Real.log (5 * R / 1 ^ 2) ≤ (2 * gaussL ε + 7) * (2 * gaussL ε + 6) :=
      mul_le_mul hn_simple hlogR (Real.log_nonneg (by rw [one_pow, div_one]; linarith)) (by positivity)
    have h2 : 2 * ((2 * gaussL ε + 7) * (2 * gaussL ε + 6) + (gaussL ε + 1)) + 1 ≤
        60 * (gaussL ε + 2) ^ 2 := by
      have hsq : 0 ≤ (gaussL ε - 1) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  refine ⟨n, bits n R 1 ε, hbit, hn_bound, hb_bound,
    fun x hx ω => (hS x hx ω).trans hb_spec,
    fun ω => by
      simpa only [gaussSum, gaussWeight, gaussPhase, gaussNode, gaussM0, gaussH, gaussAlpha, gaussL]
        using gaussian_beta0_quadrature_bound hε0 hε1 (s ω) (hs ω)⟩

end GaussianPoisson

end ImpurityComplexity
