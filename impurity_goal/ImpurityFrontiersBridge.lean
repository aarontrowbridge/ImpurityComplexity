import CausalSpectralClosures

set_option autoImplicit false

/-!
# Impurity Frontiers Analytic Bridge (`ImpurityFrontiersBridge`)

Standalone, `0 sorry`, warning-clean Lean 4 proofs machine-checking the exact
analytic theorems uncovered by **IF-1 / IF-1b**, **IF-3**, and **IF-4**:

1. `brownian_oscillator_zero_cusp_vs_lorentzian_cusp` (IF-1 / IF-1b):
   - Single-pole Lorentzian damped exponential `f_L(s) = exp(-γ s)` has a strict
     negative cusp `f_L'(0) = -γ < 0`.
   - Underdamped Brownian oscillator
     `f_B(s) = exp(-γ s) (cos(Ω s) + (γ / Ω) sin(Ω s))` has exact zero cusp
     `f_B'(0) = 0`.
   - Brownian spectral density `J_B(ω) = ω γ / ((ω² - Ω²)² + 4 γ² ω²)` satisfies
     `0 < J_B(ω)` for all `ω > 0` and the UV tail bound `J_B(ω) ≤ 4 γ / ω³` for all
     `ω > 0` with `2 Ω² ≤ ω²` (i.e. `√2 Ω ≤ ω`).

2. `liouville_z_trail_and_closed_ring_dispersion` (IF-3):
   - Exact `(1/4)^k` Liouville-space `Z`-trail survival: positivity, strict
     geometric decay `(1/4)^(k+1) < (1/4)^k`, and convergence to `0`.
   - Exact closed-ring dispersion bound `|2 cos((2 π q + θ) / d)| ≤ 2`.
   - Exact closed-ring `t = Ω(d)` phase positivity `0 < sin(π / (2 d))` for `d ≥ 1`
     with exact `1 / d` scaling `π / (2 d) = (π / 2) * d⁻¹`.

3. `dmft_u0_herglotz_damping_quarter_threshold` (IF-4):
   - Defines `dmftU0Radius t_star γ := ((√(γ² + 4 t_*²) - γ) / (2 t_*))²`.
   - Exact analytical threshold `dmftU0Radius t_star (3 / 2 * t_star) = 1 / 4`.
   - Strict positivity and unit bound `0 < dmftU0Radius t_star γ ≤ 1` for `γ ≥ 0`
     (strictly `< 1` for `γ > 0`).
   - Monotone stabilization `dmftU0Radius t_star γ ≤ 1 / 4` for all
     `γ ≥ (3 / 2) * t_star`.
   - Chains directly with `CausalSpectralClosures.dmft_frg_banach_iteration_complexity`
     to obtain both the exact `γ`-dependent and uniform `q = 1 / 4`
     `O(log(1/ε))` Banach iteration bounds for every `γ ≥ (3 / 2) * t_star`.
-/

namespace ImpurityFrontiersBridge

open Filter Topology

/-- **Theorem 1 (IF-1 / IF-1b): Brownian Oscillator Zero Cusp vs. Lorentzian Cusp.**
    For damping `γ > 0` and natural frequency `Ω > 0`:
    1. the single-pole damped exponential `f_L(s) = exp(-γ s)` has `HasDerivAt f_L (-γ) 0`
       with strict negative slope `-γ < 0`;
    2. the underdamped Brownian oscillator
       `f_B(s) = exp(-γ s) * (cos(Ω s) + (γ / Ω) * sin(Ω s))` has `HasDerivAt f_B 0 0`;
    3. the Brownian spectral density `J_B(ω) = ω γ / ((ω² - Ω²)² + 4 γ² ω²)` is strictly
       positive for all `ω > 0` and satisfies `J_B(ω) ≤ 4 γ / ω³` whenever `2 Ω² ≤ ω²`. -/
theorem brownian_oscillator_zero_cusp_vs_lorentzian_cusp
    (γ Ω : ℝ) (hγ : 0 < γ) (hΩ : 0 < Ω) :
    let f_L : ℝ → ℝ := fun s => Real.exp (-γ * s)
    let f_B : ℝ → ℝ :=
      fun s => Real.exp (-γ * s) * (Real.cos (Ω * s) + (γ / Ω) * Real.sin (Ω * s))
    let J_B : ℝ → ℝ :=
      fun ω => ω * γ / ((ω ^ 2 - Ω ^ 2) ^ 2 + 4 * γ ^ 2 * ω ^ 2)
    (HasDerivAt f_L (-γ) 0 ∧ -γ < 0) ∧
    HasDerivAt f_B 0 0 ∧
    (∀ ω : ℝ, 0 < ω → 0 < J_B ω) ∧
    (∀ ω : ℝ, 0 < ω → 2 * Ω ^ 2 ≤ ω ^ 2 → J_B ω ≤ 4 * γ / ω ^ 3) := by
  dsimp only
  have h_lin_γ : HasDerivAt (fun s : ℝ => -γ * s) (-γ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-γ)
  have h_exp : HasDerivAt (fun s : ℝ => Real.exp (-γ * s)) (-γ) 0 := by
    simpa [mul_zero, Real.exp_zero, one_mul] using h_lin_γ.exp
  have h_lin_Ω : HasDerivAt (fun s : ℝ => Ω * s) Ω 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul Ω
  have h_cos : HasDerivAt (fun s : ℝ => Real.cos (Ω * s)) 0 0 := by
    simpa [mul_zero, Real.sin_zero] using h_lin_Ω.cos
  have h_sin : HasDerivAt (fun s : ℝ => Real.sin (Ω * s)) Ω 0 := by
    simpa [mul_zero, Real.cos_zero] using h_lin_Ω.sin
  have h_osc :
      HasDerivAt (fun s : ℝ => Real.cos (Ω * s) + (γ / Ω) * Real.sin (Ω * s)) γ 0 := by
    have h_scaled : HasDerivAt (fun s : ℝ => (γ / Ω) * Real.sin (Ω * s)) ((γ / Ω) * Ω) 0 :=
      h_sin.const_mul (γ / Ω)
    have h_sum := h_cos.add h_scaled
    have h_val : 0 + (γ / Ω) * Ω = γ := by
      field_simp [ne_of_gt hΩ]
      ring
    rwa [h_val] at h_sum
  have h_B :
      HasDerivAt
        (fun s : ℝ => Real.exp (-γ * s) * (Real.cos (Ω * s) + (γ / Ω) * Real.sin (Ω * s)))
        0 0 := by
    have h_mul := h_exp.mul h_osc
    have h_val :
        -γ * (Real.cos (Ω * 0) + (γ / Ω) * Real.sin (Ω * 0)) + Real.exp (-γ * 0) * γ = 0 := by
      simp [mul_zero, Real.cos_zero, Real.sin_zero, Real.exp_zero]
    rwa [h_val] at h_mul
  refine ⟨⟨h_exp, by linarith⟩, h_B, ?_, ?_⟩
  · intro ω hω
    have hdenom_pos : 0 < (ω ^ 2 - Ω ^ 2) ^ 2 + 4 * γ ^ 2 * ω ^ 2 := by
      have hsq : 0 ≤ (ω ^ 2 - Ω ^ 2) ^ 2 := sq_nonneg _
      have hpos : 0 < 4 * γ ^ 2 * ω ^ 2 := by positivity
      linarith
    exact div_pos (mul_pos hω hγ) hdenom_pos
  · intro ω hω hωΩ
    have hdiff : ω ^ 2 / 2 ≤ ω ^ 2 - Ω ^ 2 := by linarith
    have hdiff_nonneg : 0 ≤ ω ^ 2 / 2 := by positivity
    have hsq : (ω ^ 2 / 2) ^ 2 ≤ (ω ^ 2 - Ω ^ 2) ^ 2 :=
      pow_le_pow_left₀ hdiff_nonneg hdiff 2
    have hdenom_lb : ω ^ 4 / 4 ≤ (ω ^ 2 - Ω ^ 2) ^ 2 + 4 * γ ^ 2 * ω ^ 2 := by
      have hterm : 0 ≤ 4 * γ ^ 2 * ω ^ 2 := by positivity
      linarith [show (ω ^ 2 / 2) ^ 2 = ω ^ 4 / 4 by ring]
    have hnum_nonneg : 0 ≤ ω * γ := by positivity
    have hlhs_pos : 0 < ω ^ 4 / 4 := by positivity
    calc
      ω * γ / ((ω ^ 2 - Ω ^ 2) ^ 2 + 4 * γ ^ 2 * ω ^ 2)
          ≤ ω * γ / (ω ^ 4 / 4) := div_le_div_of_nonneg_left hnum_nonneg hlhs_pos hdenom_lb
      _ = 4 * γ / ω ^ 3 := by
            field_simp [ne_of_gt hω]

/-- **Theorem 2 (IF-3): Liouville `Z`-Trail Survival and Closed-Ring Dispersion.**
    1. Exact `(1 / 4)^k` survival: strictly positive, strictly decreasing, and converging
       to `0` as `k → ∞`.
    2. Exact closed-ring dispersion bound `|2 cos((2 π q + θ) / d)| ≤ 2`.
    3. Exact closed-ring `t = Ω(d)` phase positivity `0 < sin(π / (2 d))` for all `d ≥ 1`
       with exact `1 / d` scaling `π / (2 d) = (π / 2) * d⁻¹`. -/
theorem liouville_z_trail_and_closed_ring_dispersion :
    (∀ k : ℕ, 0 < (1 / 4 : ℝ) ^ k ∧ (1 / 4 : ℝ) ^ (k + 1) < (1 / 4 : ℝ) ^ k) ∧
    Filter.Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ k) Filter.atTop (nhds 0) ∧
    (∀ q θ d : ℝ, |2 * Real.cos ((2 * Real.pi * q + θ) / d)| ≤ 2) ∧
    (∀ d : ℝ, 1 ≤ d →
      0 < Real.sin (Real.pi / (2 * d)) ∧ Real.pi / (2 * d) = (Real.pi / 2) * d⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hpos : 0 < (1 / 4 : ℝ) ^ k := pow_pos (by norm_num) k
    refine ⟨hpos, ?_⟩
    rw [pow_succ]
    linarith
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro q θ d
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_cos_le_one ((2 * Real.pi * q + θ) / d)]
  · intro d hd
    have h2d_pos : 0 < 2 * d := by linarith
    have harg_pos : 0 < Real.pi / (2 * d) := div_pos Real.pi_pos h2d_pos
    have harg_lt : Real.pi / (2 * d) < Real.pi := by
      have h1_lt : (1 : ℝ) < 2 * d := by linarith
      exact div_lt_self Real.pi_pos h1_lt
    refine ⟨Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt, ?_⟩
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < d)]

/-- Spectral contraction radius at `U = 0` for the Bethe-lattice DMFT self-consistency
    map with hopping `t_star` and Herglotz damping `γ`. -/
noncomputable def dmftU0Radius (t_star γ : ℝ) : ℝ :=
  ((Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) - γ) / (2 * t_star)) ^ 2

/-- **Theorem 3 (IF-4): `U = 0` DMFT Herglotz Damping `1/4` Threshold.**
    For every hopping scale `t_star > 0`:
    1. Exact analytical threshold: `dmftU0Radius t_star (3 / 2 * t_star) = 1 / 4`.
    2. Strict positivity and unit bound: `0 < dmftU0Radius t_star γ ≤ 1` for all `γ ≥ 0`,
       and strictly `dmftU0Radius t_star γ < 1` for all `γ > 0`.
    3. Monotone stabilization: `dmftU0Radius t_star γ ≤ 1 / 4` for all
       `γ ≥ (3 / 2) * t_star`.
    4. Exact `O(log(1/ε))` Banach iteration bound chained from
       `CausalSpectralClosures.dmft_frg_banach_iteration_complexity`, both at the exact
       radius `q = dmftU0Radius t_star γ` and uniformly at `q = 1 / 4`. -/
theorem dmft_u0_herglotz_damping_quarter_threshold
    (t_star : ℝ) (ht : 0 < t_star) :
    dmftU0Radius t_star ((3 / 2) * t_star) = 1 / 4 ∧
    (∀ γ : ℝ, 0 ≤ γ → 0 < dmftU0Radius t_star γ ∧ dmftU0Radius t_star γ ≤ 1) ∧
    (∀ γ : ℝ, 0 < γ → dmftU0Radius t_star γ < 1) ∧
    (∀ γ : ℝ, (3 / 2) * t_star ≤ γ → dmftU0Radius t_star γ ≤ 1 / 4) ∧
    (∀ (γ d₀ ε : ℝ) (n : ℕ),
      (3 / 2) * t_star ≤ γ → 0 < d₀ → 0 < ε →
      Real.log (d₀ / ((1 - dmftU0Radius t_star γ) * ε)) /
        Real.log (1 / dmftU0Radius t_star γ) ≤ (n : ℝ) →
      d₀ * dmftU0Radius t_star γ ^ n / (1 - dmftU0Radius t_star γ) ≤ ε) ∧
    (∀ (γ d₀ ε : ℝ) (n : ℕ),
      (3 / 2) * t_star ≤ γ → 0 < d₀ → 0 < ε →
      Real.log (d₀ / ((1 - (1 / 4 : ℝ)) * ε)) / Real.log (1 / (1 / 4 : ℝ)) ≤ (n : ℝ) →
      d₀ * dmftU0Radius t_star γ ^ n / (1 - dmftU0Radius t_star γ) ≤ ε) := by
  have h2t_pos : 0 < 2 * t_star := by linarith
  have hrad_pos : ∀ γ : ℝ, 0 < dmftU0Radius t_star γ := by
    intro γ
    unfold dmftU0Radius
    have hsqrt_gt : γ < Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) := by
      have hsq : γ ^ 2 < γ ^ 2 + 4 * t_star ^ 2 := by nlinarith
      calc
        γ ≤ |γ| := le_abs_self γ
        _ = Real.sqrt (γ ^ 2) := (Real.sqrt_sq_eq_abs γ).symm
        _ < Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) :=
              Real.sqrt_lt_sqrt (sq_nonneg γ) hsq
    have hnum_pos : 0 < Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) - γ := by linarith
    exact sq_pos_of_pos (div_pos hnum_pos h2t_pos)
  have hthresh : dmftU0Radius t_star ((3 / 2) * t_star) = 1 / 4 := by
    unfold dmftU0Radius
    have hrad :
        ((3 / 2) * t_star) ^ 2 + 4 * t_star ^ 2 = ((5 / 2) * t_star) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq (by linarith : 0 ≤ (5 / 2) * t_star)]
    field_simp [ne_of_gt ht]
    ring
  have hle_one : ∀ γ : ℝ, 0 ≤ γ → dmftU0Radius t_star γ ≤ 1 := by
    intro γ hγ
    unfold dmftU0Radius
    have hsq_le : γ ^ 2 + 4 * t_star ^ 2 ≤ (γ + 2 * t_star) ^ 2 := by
      nlinarith
    have hsqrt_le : Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) ≤ γ + 2 * t_star := by
      calc
        Real.sqrt (γ ^ 2 + 4 * t_star ^ 2)
            ≤ Real.sqrt ((γ + 2 * t_star) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = γ + 2 * t_star := Real.sqrt_sq (by linarith)
    have hq_nonneg : 0 ≤ (Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) - γ) / (2 * t_star) := by
      apply div_nonneg _ h2t_pos.le
      have hsq : γ ^ 2 ≤ γ ^ 2 + 4 * t_star ^ 2 := by nlinarith
      calc
        0 = Real.sqrt (γ ^ 2) - γ := by rw [Real.sqrt_sq hγ]; ring
        _ ≤ Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) - γ := by
              linarith [Real.sqrt_le_sqrt hsq]
    have hq_le : (Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) - γ) / (2 * t_star) ≤ 1 :=
      (div_le_one h2t_pos).mpr (by linarith)
    nlinarith
  have hlt_one : ∀ γ : ℝ, 0 < γ → dmftU0Radius t_star γ < 1 := by
    intro γ hγ
    unfold dmftU0Radius
    have hsq_lt : γ ^ 2 + 4 * t_star ^ 2 < (γ + 2 * t_star) ^ 2 := by
      nlinarith
    have hsqrt_lt : Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) < γ + 2 * t_star := by
      calc
        Real.sqrt (γ ^ 2 + 4 * t_star ^ 2)
            < Real.sqrt ((γ + 2 * t_star) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
        _ = γ + 2 * t_star := Real.sqrt_sq (by linarith)
    have hq_nonneg : 0 ≤ (Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) - γ) / (2 * t_star) := by
      apply div_nonneg _ h2t_pos.le
      have hsq : γ ^ 2 ≤ γ ^ 2 + 4 * t_star ^ 2 := by nlinarith
      calc
        0 = Real.sqrt (γ ^ 2) - γ := by rw [Real.sqrt_sq hγ.le]; ring
        _ ≤ Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) - γ := by
              linarith [Real.sqrt_le_sqrt hsq]
    have hq_lt : (Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) - γ) / (2 * t_star) < 1 :=
      (div_lt_one h2t_pos).mpr (by linarith)
    nlinarith
  have hstab : ∀ γ : ℝ, (3 / 2) * t_star ≤ γ → dmftU0Radius t_star γ ≤ 1 / 4 := by
    intro γ hγ
    unfold dmftU0Radius
    have hγ_nonneg : 0 ≤ γ := by linarith
    have hsq_le : γ ^ 2 + 4 * t_star ^ 2 ≤ (γ + t_star) ^ 2 := by
      nlinarith
    have hsqrt_le : Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) ≤ γ + t_star := by
      calc
        Real.sqrt (γ ^ 2 + 4 * t_star ^ 2)
            ≤ Real.sqrt ((γ + t_star) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = γ + t_star := Real.sqrt_sq (by linarith)
    have hq_nonneg : 0 ≤ (Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) - γ) / (2 * t_star) := by
      apply div_nonneg _ h2t_pos.le
      have hsq : γ ^ 2 ≤ γ ^ 2 + 4 * t_star ^ 2 := by nlinarith
      calc
        0 = Real.sqrt (γ ^ 2) - γ := by rw [Real.sqrt_sq hγ_nonneg]; ring
        _ ≤ Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) - γ := by
              linarith [Real.sqrt_le_sqrt hsq]
    have hq_le : (Real.sqrt (γ ^ 2 + 4 * t_star ^ 2) - γ) / (2 * t_star) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2t_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    nlinarith
  refine ⟨hthresh, fun γ hγ => ⟨hrad_pos γ, hle_one γ hγ⟩, hlt_one, hstab, ?_, ?_⟩
  · intro γ d₀ ε n hγ hd₀ hε hn
    have hq_mem : dmftU0Radius t_star γ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hrad_pos γ, lt_of_le_of_lt (hstab γ hγ) (by norm_num)⟩
    exact CausalSpectralClosures.dmft_frg_banach_iteration_complexity
      (dmftU0Radius t_star γ) d₀ ε n hq_mem hd₀ hε hn
  · intro γ d₀ ε n hγ hd₀ hε hn
    have hq_le : dmftU0Radius t_star γ ≤ 1 / 4 := hstab γ hγ
    have hq_nonneg : 0 ≤ dmftU0Radius t_star γ := (hrad_pos γ).le
    have hpow_le : dmftU0Radius t_star γ ^ n ≤ (1 / 4 : ℝ) ^ n :=
      pow_le_pow_left₀ hq_nonneg hq_le n
    have hdenom_le : 1 - (1 / 4 : ℝ) ≤ 1 - dmftU0Radius t_star γ := by linarith
    have hdenom_pos : 0 < 1 - (1 / 4 : ℝ) := by norm_num
    have hmono :
        d₀ * dmftU0Radius t_star γ ^ n / (1 - dmftU0Radius t_star γ) ≤
          d₀ * (1 / 4 : ℝ) ^ n / (1 - (1 / 4 : ℝ)) := by
      have hnum_le : d₀ * dmftU0Radius t_star γ ^ n ≤ d₀ * (1 / 4 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hpow_le hd₀.le
      have hnum_nonneg : 0 ≤ d₀ * (1 / 4 : ℝ) ^ n := by positivity
      calc
        d₀ * dmftU0Radius t_star γ ^ n / (1 - dmftU0Radius t_star γ)
            ≤ d₀ * (1 / 4 : ℝ) ^ n / (1 - dmftU0Radius t_star γ) :=
                div_le_div_of_nonneg_right hnum_le (by linarith)
        _ ≤ d₀ * (1 / 4 : ℝ) ^ n / (1 - (1 / 4 : ℝ)) :=
              div_le_div_of_nonneg_left hnum_nonneg hdenom_pos hdenom_le
    have hbanach :=
      CausalSpectralClosures.dmft_frg_banach_iteration_complexity
        (1 / 4 : ℝ) d₀ ε n ⟨by norm_num, by norm_num⟩ hd₀ hε hn
    exact le_trans hmono hbanach

/-! ## Axiom Audit -/

#print axioms ImpurityFrontiersBridge.brownian_oscillator_zero_cusp_vs_lorentzian_cusp
#print axioms ImpurityFrontiersBridge.liouville_z_trail_and_closed_ring_dispersion
#print axioms ImpurityFrontiersBridge.dmft_u0_herglotz_damping_quarter_threshold

end ImpurityFrontiersBridge
