import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spin-Boson Linear-Coupling Fock Cutoff vs. Parametric Squeezing

This module formalizes the quantitative complexity contrast for a bounded
impurity (`‖S‖ ≤ 1`) coupled to a smooth bosonic bath:

1. **Damped Heisenberg displacement bound (`damped_displacement_norm_le_linear`,
   `damped_displacement_norm_le_inv_gamma`, `damped_displacement_norm_le_min`)**:
   Under linear coupling `g S (a + a†)` to a bosonic mode of frequency `ω` and
   damping `γ ≥ 0`, the exact displacement integral
   `α(t) = -i g ∫₀ᵗ exp(-(i ω + γ)(t - s)) f(s) ds` (with `‖f(s)‖ ≤ 1`)
   satisfies `‖α(t)‖ ≤ |g| min(t, 1/γ)`.
2. **Exponential Fock-tail bounds (`poisson_fock_tail_le`,
   `poisson_fock_tail_le_eps`, `thermal_boson_fock_tail_le`,
   `thermal_boson_fock_tail_le_eps`)**:
   Both coherent-state Poisson tails and thermal Bose-Einstein geometric tails
   decay exponentially above `N_max = O(n̄ + |α|² + log(1/ε))`.
3. **Quasipolynomial truncated Hilbert-space dimension
   (`bosonic_hilbert_dim_quasipoly`)**:
   With `M ≤ C_M (ln X)²` compressed bath modes and `N_max + 1 ≤ X^{C_N}`,
   the truncated bath dimension satisfies `(N_max + 1)^M ≤ exp(C_M C_N (ln X)³)`.
4. **Parametric two-photon squeezing contrast
   (`parametric_squeezing_photon_growth`)**:
   Under two-photon squeezing `H_sq = i g ((a†)² - a²)`, the mean photon
   number `sinh²(2 g t) ≥ (1/4) exp(4 g t) - 1/2` grows exponentially in `t`,
   breaking any polynomial-in-`t` Fock cutoff.
-/

namespace ImpurityComplexity

open Real Complex MeasureTheory Set

/-- Exact Heisenberg-picture displacement amplitude of a damped bosonic bath
mode `(ω, γ)` linearly driven by a bounded impurity trajectory `f : ℝ → ℂ`. -/
noncomputable def bosonicDisplacement (g ω γ t : ℝ) (f : ℝ → ℂ) : ℂ :=
  -(Complex.I * (g : ℂ)) *
    ∫ s in (0 : ℝ)..t, Complex.exp (-((Complex.I * (ω : ℂ) + (γ : ℂ)) * ((t - s : ℝ) : ℂ))) * f s

private lemma norm_exp_damped_osc (ω γ u : ℝ) :
    ‖Complex.exp (-((Complex.I * (ω : ℂ) + (γ : ℂ)) * (u : ℂ)))‖ = Real.exp (-(γ * u)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.add_re]

/-- Linear-in-time displacement bound: for any damping `γ ≥ 0` and bounded
impurity trajectory `‖f(s)‖ ≤ 1` on `[0, t]`, `‖α(t)‖ ≤ |g| t`. -/
theorem damped_displacement_norm_le_linear
    (g ω γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (f : ℝ → ℂ) (hf_bound : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖f s‖ ≤ 1) :
    ‖bosonicDisplacement g ω γ t f‖ ≤ |g| * t := by
  unfold bosonicDisplacement
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hint : ‖∫ s in (0 : ℝ)..t,
      Complex.exp (-((Complex.I * (ω : ℂ) + (γ : ℂ)) * ((t - s : ℝ) : ℂ))) * f s‖ ≤
      1 * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [norm_mul, norm_exp_damped_osc]
    have hts : 0 ≤ t - s := by
      rw [Set.uIoc_of_le ht] at hs
      linarith [hs.2]
    have hexp : Real.exp (-(γ * (t - s))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have hfs : ‖f s‖ ≤ 1 := hf_bound s hs
    have hfs0 : 0 ≤ ‖f s‖ := norm_nonneg _
    nlinarith [Real.exp_pos (-(γ * (t - s)))]
  rw [one_mul, sub_zero, abs_of_nonneg ht] at hint
  exact mul_le_mul_of_nonneg_left hint (abs_nonneg g)

/-- Damping-limited displacement bound: for `γ > 0`, `t ≥ 0`, and bounded
continuous (or integrable) impurity trajectory `‖f(s)‖ ≤ 1` on `[0, t]`,
`‖α(t)‖ ≤ (|g| / γ) (1 - exp(-γ t)) ≤ |g| / γ`. -/
theorem damped_displacement_norm_le_inv_gamma
    (g ω γ t : ℝ) (hγ : 0 < γ) (ht : 0 ≤ t)
    (f : ℝ → ℂ)
    (hf_bound : ∀ s ∈ Set.Ioc (0 : ℝ) t, ‖f s‖ ≤ 1) :
    ‖bosonicDisplacement g ω γ t f‖ ≤ |g| / γ := by
  unfold bosonicDisplacement
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcont : Continuous (fun s : ℝ => Real.exp (-(γ * (t - s)))) := by fun_prop
  have hint_exp : IntervalIntegrable (fun s : ℝ => Real.exp (-(γ * (t - s)))) volume 0 t :=
    hcont.intervalIntegrable 0 t
  have hle_int :
      ‖∫ s in (0 : ℝ)..t,
        Complex.exp (-((Complex.I * (ω : ℂ) + (γ : ℂ)) * ((t - s : ℝ) : ℂ))) * f s‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-(γ * (t - s))) := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht _ hint_exp
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [norm_mul, norm_exp_damped_osc]
    have hfs : ‖f s‖ ≤ 1 := hf_bound s hs
    have hpos : 0 ≤ Real.exp (-(γ * (t - s))) := le_of_lt (Real.exp_pos _)
    nlinarith
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => Real.exp (-(γ * (t - x))) / γ)
        (Real.exp (-(γ * (t - s)))) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => -(γ * (t - x))) γ s := by
      have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) s :=
        (hasDerivAt_id s).const_sub t
      have hmul : HasDerivAt (fun x : ℝ => γ * (t - x)) (γ * (-1)) s :=
        hsub.const_mul γ
      convert hmul.neg using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(γ * (t - x))))
        (Real.exp (-(γ * (t - s))) * γ) s := h1.exp
    convert h2.div_const γ using 1
    field_simp [ne_of_gt hγ]
  have heval : ∫ s in (0 : ℝ)..t, Real.exp (-(γ * (t - s))) =
      (1 - Real.exp (-(γ * t))) / γ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, sub_zero]
    ring
  have hbound_eval : (1 - Real.exp (-(γ * t))) / γ ≤ 1 / γ := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hγ)
    linarith [Real.exp_pos (-(γ * t))]
  have hfinal : ‖∫ s in (0 : ℝ)..t,
      Complex.exp (-((Complex.I * (ω : ℂ) + (γ : ℂ)) * ((t - s : ℝ) : ℂ))) * f s‖ ≤ 1 / γ :=
    le_trans hle_int (heval ▸ hbound_eval)
  calc |g| * ‖∫ s in (0 : ℝ)..t,
        Complex.exp (-((Complex.I * (ω : ℂ) + (γ : ℂ)) * ((t - s : ℝ) : ℂ))) * f s‖
      ≤ |g| * (1 / γ) := mul_le_mul_of_nonneg_left hfinal (abs_nonneg g)
    _ = |g| / γ := by ring

/-- Combined linear-coupling displacement bound:
`‖α(t)‖ ≤ |g| min(t, 1/γ)` for `γ > 0` and `t ≥ 0`. -/
theorem damped_displacement_norm_le_min
    (g ω γ t : ℝ) (hγ : 0 < γ) (ht : 0 ≤ t)
    (f : ℝ → ℂ)
    (hf_bound : ∀ s ∈ Set.Ioc (0 : ℝ) t, ‖f s‖ ≤ 1) :
    ‖bosonicDisplacement g ω γ t f‖ ≤ |g| * min t (γ⁻¹) := by
  rw [mul_min_of_nonneg _ _ (abs_nonneg g)]
  apply le_min
  · apply damped_displacement_norm_le_linear g ω γ t (le_of_lt hγ) ht f
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    exact hf_bound s hs
  · rw [← div_eq_mul_inv]
    exact damped_displacement_norm_le_inv_gamma g ω γ t hγ ht f hf_bound

/-- Coherent-state Poisson Fock-tail Chernoff bound: for any mean photon number
`μ = |α|² ≥ 0` and cutoff `N : ℕ`, the truncated Fock-space tail probability
satisfies `∑_{k=0}^∞ e^{-μ} μ^{N+k} / (N+k)! ≤ exp((e - 1) μ - N)`. -/
theorem poisson_fock_tail_le (μ : ℝ) (hμ : 0 ≤ μ) (N : ℕ) :
    (∑' k : ℕ, Real.exp (-μ) * μ ^ (N + k) / ((N + k).factorial : ℝ)) ≤
      Real.exp ((Real.exp 1 - 1) * μ - (N : ℝ)) := by
  set e1 : ℝ := Real.exp 1
  have he1_pos : 0 < e1 := Real.exp_pos 1
  have hsum_e : Summable (fun n : ℕ => (e1 * μ) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (e1 * μ)
  have hsum_shift : Summable (fun k : ℕ => (e1 * μ) ^ (N + k) / ((N + k).factorial : ℝ)) := by
    have hcomp := (summable_nat_add_iff N).mpr hsum_e
    simpa [add_comm] using hcomp
  have hsum_rhs : Summable (fun k : ℕ =>
      Real.exp (-μ) * Real.exp (-(N : ℝ)) * ((e1 * μ) ^ (N + k) / ((N + k).factorial : ℝ))) :=
    hsum_shift.mul_left _
  have hterm : ∀ k : ℕ,
      Real.exp (-μ) * μ ^ (N + k) / ((N + k).factorial : ℝ) ≤
      Real.exp (-μ) * Real.exp (-(N : ℝ)) * ((e1 * μ) ^ (N + k) / ((N + k).factorial : ℝ)) := by
    intro k
    have hfac_pos : (0 : ℝ) < ((N + k).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (N + k))
    have hpow_nonneg : 0 ≤ μ ^ (N + k) := pow_nonneg hμ (N + k)
    have hexp_ge : (1 : ℝ) ≤ Real.exp (-(N : ℝ)) * e1 ^ (N + k) := by
      have he_pow : e1 ^ (N + k) = Real.exp ((N + k : ℕ) : ℝ) := by
        rw [← Real.exp_natCast_mul]
        simp
      rw [he_pow, ← Real.exp_add, Real.one_le_exp_iff]
      push_cast
      linarith
    have h1 : μ ^ (N + k) ≤ Real.exp (-(N : ℝ)) * (e1 * μ) ^ (N + k) := by
      rw [mul_pow]
      calc μ ^ (N + k) = 1 * μ ^ (N + k) := (one_mul _).symm
        _ ≤ (Real.exp (-(N : ℝ)) * e1 ^ (N + k)) * μ ^ (N + k) :=
            mul_le_mul_of_nonneg_right hexp_ge hpow_nonneg
        _ = Real.exp (-(N : ℝ)) * (e1 ^ (N + k) * μ ^ (N + k)) := by ring
    have h2 : Real.exp (-μ) * μ ^ (N + k) ≤
        Real.exp (-μ) * (Real.exp (-(N : ℝ)) * (e1 * μ) ^ (N + k)) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-μ)))
    calc Real.exp (-μ) * μ ^ (N + k) / ((N + k).factorial : ℝ)
        ≤ Real.exp (-μ) * (Real.exp (-(N : ℝ)) * (e1 * μ) ^ (N + k)) / ((N + k).factorial : ℝ) :=
          div_le_div_of_nonneg_right h2 (le_of_lt hfac_pos)
      _ = Real.exp (-μ) * Real.exp (-(N : ℝ)) * ((e1 * μ) ^ (N + k) / ((N + k).factorial : ℝ)) := by
          ring
  have hsum_lhs : Summable (fun k : ℕ => Real.exp (-μ) * μ ^ (N + k) / ((N + k).factorial : ℝ)) := by
    apply Summable.of_nonneg_of_le _ hterm hsum_rhs
    intro k
    exact div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg hμ _))
      (Nat.cast_nonneg _)
  have htsum_le :
      (∑' k : ℕ, Real.exp (-μ) * μ ^ (N + k) / ((N + k).factorial : ℝ)) ≤
      (∑' k : ℕ, Real.exp (-μ) * Real.exp (-(N : ℝ)) *
        ((e1 * μ) ^ (N + k) / ((N + k).factorial : ℝ))) :=
    hsum_lhs.tsum_le_tsum hterm hsum_rhs
  have hshift_le_all :
      (∑' k : ℕ, (e1 * μ) ^ (N + k) / ((N + k).factorial : ℝ)) ≤
      (∑' n : ℕ, (e1 * μ) ^ n / (n.factorial : ℝ)) := by
    have hsplit := hsum_e.sum_add_tsum_nat_add N
    have hnonneg_fin : 0 ≤ ∑ i ∈ Finset.range N, (e1 * μ) ^ i / (i.factorial : ℝ) :=
      Finset.sum_nonneg fun i _ =>
        div_nonneg (pow_nonneg (mul_nonneg (le_of_lt he1_pos) hμ) i) (Nat.cast_nonneg _)
    have hrew : (∑' k : ℕ, (e1 * μ) ^ (N + k) / ((N + k).factorial : ℝ)) =
        (∑' k : ℕ, (e1 * μ) ^ (k + N) / ((k + N).factorial : ℝ)) := by
      congr 1; ext k; rw [add_comm]
    rw [hrew]
    linarith
  have hexp_eq : (∑' n : ℕ, (e1 * μ) ^ n / (n.factorial : ℝ)) = Real.exp (e1 * μ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc (∑' k : ℕ, Real.exp (-μ) * μ ^ (N + k) / ((N + k).factorial : ℝ))
      ≤ ∑' k : ℕ, Real.exp (-μ) * Real.exp (-(N : ℝ)) *
          ((e1 * μ) ^ (N + k) / ((N + k).factorial : ℝ)) := htsum_le
    _ = Real.exp (-μ) * Real.exp (-(N : ℝ)) *
          ∑' k : ℕ, (e1 * μ) ^ (N + k) / ((N + k).factorial : ℝ) := tsum_mul_left
    _ ≤ Real.exp (-μ) * Real.exp (-(N : ℝ)) *
          ∑' n : ℕ, (e1 * μ) ^ n / (n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left hshift_le_all
          (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
    _ = Real.exp (-μ) * Real.exp (-(N : ℝ)) * Real.exp (e1 * μ) := by rw [hexp_eq]
    _ = Real.exp ((e1 - 1) * μ - (N : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring

/-- Threshold corollary for coherent-state Fock truncation: whenever
`N ≥ (e - 1) μ + ln(1/ε)`, the Poisson Fock tail is at most `ε`. -/
theorem poisson_fock_tail_le_eps (μ ε : ℝ) (hμ : 0 ≤ μ) (hε : 0 < ε) (N : ℕ)
    (hN : (Real.exp 1 - 1) * μ + Real.log (1 / ε) ≤ (N : ℝ)) :
    (∑' k : ℕ, Real.exp (-μ) * μ ^ (N + k) / ((N + k).factorial : ℝ)) ≤ ε := by
  refine le_trans (poisson_fock_tail_le μ hμ N) ?_
  have h1 : (Real.exp 1 - 1) * μ - (N : ℝ) ≤ -Real.log (1 / ε) := by linarith
  calc Real.exp ((Real.exp 1 - 1) * μ - (N : ℝ))
      ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr h1
    _ = ε := by
        rw [Real.log_div one_ne_zero (ne_of_gt hε), Real.log_one, zero_sub, neg_neg,
          Real.exp_log hε]

/-- Thermal Bose-Einstein Fock-tail bound: for a mode of frequency `ω > 0` at
inverse temperature `β > 0` with `q = exp(-β ω)` and mean occupation
`n̄ = q / (1 - q)`, the thermal tail probability above cutoff `N` equals
`exp(-β ω N)` and is bounded by `exp(-N / (n̄ + 1))`. -/
theorem thermal_boson_fock_tail_le (β ω : ℝ) (hβ : 0 < β) (hω : 0 < ω) (N : ℕ) :
    let q := Real.exp (-(β * ω))
    let nbar := q / (1 - q)
    (∑' k : ℕ, (1 - q) * q ^ (N + k)) ≤ Real.exp (-(N : ℝ) / (nbar + 1)) := by
  intro q nbar
  have hβω : 0 < β * ω := mul_pos hβ hω
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have hgeom : (∑' k : ℕ, (1 - q) * q ^ (N + k)) = q ^ N := by
    have hrew : (fun k : ℕ => (1 - q) * q ^ (N + k)) =
        fun k : ℕ => ((1 - q) * q ^ N) * q ^ k := by
      ext k; rw [pow_add]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hq_pos) hq_lt1]
    field_simp [ne_of_gt h1mq_pos]
  rw [hgeom]
  have hpow : q ^ N = Real.exp (-((N : ℝ) * (β * ω))) := by
    change (Real.exp (-(β * ω))) ^ N = _
    rw [← Real.exp_natCast_mul]
    congr 1; ring
  rw [hpow]
  apply Real.exp_le_exp.mpr
  have hnbar1 : nbar + 1 = 1 / (1 - q) := by
    change q / (1 - q) + 1 = 1 / (1 - q)
    field_simp [ne_of_gt h1mq_pos]
    ring
  rw [hnbar1]
  have hdiv : -(N : ℝ) / (1 / (1 - q)) = -(N : ℝ) * (1 - q) := by
    field_simp [ne_of_gt h1mq_pos]
  rw [hdiv]
  have hineq : 1 - q ≤ β * ω := by
    have h := Real.add_one_le_exp (-(β * ω))
    change 1 - Real.exp (-(β * ω)) ≤ β * ω
    linarith
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

/-- Threshold corollary for thermal bosonic Fock truncation: whenever
`N ≥ (n̄ + 1) ln(1/ε)`, the thermal Bose-Einstein Fock tail is at most `ε`. -/
theorem thermal_boson_fock_tail_le_eps (β ω ε : ℝ) (hβ : 0 < β) (hω : 0 < ω) (hε : 0 < ε) (N : ℕ)
    (hN : (Real.exp (-(β * ω)) / (1 - Real.exp (-(β * ω))) + 1) * Real.log (1 / ε) ≤ (N : ℝ)) :
    (∑' k : ℕ, (1 - Real.exp (-(β * ω))) * (Real.exp (-(β * ω))) ^ (N + k)) ≤ ε := by
  refine le_trans (thermal_boson_fock_tail_le β ω hβ hω N) ?_
  set q := Real.exp (-(β * ω))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have hnbar1_pos : 0 < q / (1 - q) + 1 := by positivity
  have hdiv_le : -(N : ℝ) / (q / (1 - q) + 1) ≤ -Real.log (1 / ε) := by
    rw [div_le_iff₀ hnbar1_pos]
    nlinarith
  calc Real.exp (-(N : ℝ) / (q / (1 - q) + 1))
      ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr hdiv_le
    _ = ε := by
        rw [Real.log_div one_ne_zero (ne_of_gt hε), Real.log_one, zero_sub, neg_neg,
          Real.exp_log hε]

/-- Quasipolynomial truncated bath Hilbert-space dimension bound:
with `M ≤ C_M (ln X)²` compressed bosonic modes and per-mode Fock cutoff
`N_max + 1 ≤ X^{C_N}`, the total truncated bath Hilbert-space dimension
`(N_max + 1)^M` is bounded by `exp(C_M C_N (ln X)³)`. -/
theorem bosonic_hilbert_dim_quasipoly
    (X C_M C_N : ℝ) (M N_max : ℕ)
    (hX : 1 ≤ X) (hCN : 0 ≤ C_N)
    (hM : (M : ℝ) ≤ C_M * (Real.log X) ^ 2)
    (hN : ((N_max + 1 : ℕ) : ℝ) ≤ Real.exp (C_N * Real.log X)) :
    (((N_max + 1 : ℕ) : ℝ) ^ M) ≤ Real.exp (C_M * C_N * (Real.log X) ^ 3) := by
  have hbase_pos : (0 : ℝ) < ((N_max + 1 : ℕ) : ℝ) := by positivity
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hpow_le : (((N_max + 1 : ℕ) : ℝ) ^ M) ≤ (Real.exp (C_N * Real.log X)) ^ M :=
    pow_le_pow_left₀ (le_of_lt hbase_pos) hN M
  refine le_trans hpow_le ?_
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have h1 : (M : ℝ) * (C_N * Real.log X) ≤ (C_M * (Real.log X) ^ 2) * (C_N * Real.log X) :=
    mul_le_mul_of_nonneg_right hM (mul_nonneg hCN hlogX)
  linarith [show (C_M * (Real.log X) ^ 2) * (C_N * Real.log X) = C_M * C_N * (Real.log X) ^ 3 by ring]

/-- Parametric two-photon squeezing exponential growth contrast:
for a single bosonic mode under parametric squeezing `H_sq = i g ((a†)² - a²)`,
the exact Bogoliubov mean photon number `sinh²(2 g t)` grows exponentially as
`sinh²(2 g t) ≥ (1/4) exp(4 g t) - 1/2`, violating any polynomial-in-`t`
Fock cutoff. -/
theorem parametric_squeezing_photon_growth (g t : ℝ) :
    (Real.sinh (2 * g * t)) ^ 2 ≥ (1 / 4 : ℝ) * Real.exp (4 * g * t) - 1 / 2 := by
  rw [Real.sinh_eq]
  have h1 : ((Real.exp (2 * g * t) - Real.exp (-(2 * g * t))) / 2) ^ 2 =
      (1 / 4 : ℝ) * (Real.exp (2 * g * t) ^ 2 - 2 * (Real.exp (2 * g * t) * Real.exp (-(2 * g * t)))
        + Real.exp (-(2 * g * t)) ^ 2) := by ring
  rw [h1]
  have hprod : Real.exp (2 * g * t) * Real.exp (-(2 * g * t)) = 1 := by
    rw [← Real.exp_add]; simp
  have hsq : Real.exp (2 * g * t) ^ 2 = Real.exp (4 * g * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hprod, hsq]
  have hnonneg : 0 ≤ Real.exp (-(2 * g * t)) ^ 2 := sq_nonneg _
  linarith

end ImpurityComplexity
