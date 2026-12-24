import CausalSpectralClosures

set_option autoImplicit false

/-!
# Impurity Frontiers Deep Proofs (`ImpurityFrontiersDeepProofs`)

Standalone, `0 sorry`, warning-clean Lean 4 proofs establishing four deep
frontier theorems across **IF-1b**, **IF-2**, **IF-4**, and **IF-5**:

1. `if1b_brownian_oscillator_strict_positivity_and_uv_omega_neg3_envelope` (IF-1b):
   For any `c, γ, ω₀ > 0`, the underdamped Brownian oscillator spectral density
   `J_B(ω) = 4 c γ ω₀² ω / ((ω² - ω₀²)² + (2 γ ω)²)` satisfies:
   - exact zero-cusp IR vanishing `J_B 0 = 0`;
   - strict positivity `0 < J_B ω` for all `ω > 0` (inside the Herglotz/CPTP cone);
   - exact UV envelope `J_B ω ≤ 16 c γ ω₀² / ω³` for all `ω ≥ √2 ω₀`;
   - exact UV integrability envelope `ω J_B ω ≤ 16 c γ ω₀² / ω²` for all `ω ≥ √2 ω₀`.

2. `if2_positive_pseudomode_convex_cone_cptp_and_log_t_tail` (IF-2):
   - Convex-cone closure preserving CPTP: nonnegative linear combinations of
     nonnegative kernels remain nonnegative (strictly positive when at least one
     term has positive weight and value), and nonnegative linear combinations of
     positive semidefinite real matrices remain positive semidefinite.
   - Explicit negative-weight CPTP failure counterexample: for every `ε > 0`,
     combining two diagonal PSD modes with weights `(1, -ε)` produces a Hermitian
     matrix with explicit unit eigenvector `e₁` and exact eigenvalue `-ε < 0`,
     violating `Matrix.PosSemidef`.
   - Logarithmic mode-count tail bound matching IF-2's `O(log t)` metallic
     excitation tail: positivity, strict monotonicity, exact power-law dominance
     `c₀ + A log(1 + t) ≤ c₀ + (A / α) (1 + t)^α` for every `α > 0`, and explicit
     exponential tail suppression `(1 + t) exp(-(K - c₀) / A) ≤ δ` whenever
     `K ≥ c₀ + A log((1 + t) / δ)`.

3. `if4_dmft_herglotz_volterra_uniform_l1_and_q_quarter_threshold` (IF-4):
   Matches `ImpurityFrontiersBridge.lean` verbatim (`dmftU0Radius t_star γ`) and
   chains directly with `CausalSpectralClosures`:
   - exact threshold `dmftU0Radius t_star ((3 / 2) * t_star) = 1 / 4` and uniform
     stabilization `0 < dmftU0Radius t_star γ_env ≤ 1 / 4` for all `γ_env ≥ (3 / 2) * t_star`;
   - exact Volterra `L¹` bound, Neumann resolvent `∑' n, q^n = (1 - q)⁻¹` (equals
     `4 / 3` at `q = 1 / 4`), and uniform contraction error recurrence via
     `herglotz_damped_volterra_uniform_in_time_dmft_frg_contraction`;
   - strict dominance of the uniform resolvent `(1 - q)⁻¹` over Gaussian Gronwall
     growth `exp(t_star² t²)` beyond the explicit threshold
     `log (1 - q)⁻¹ < (t_star * t)²` (and for all `t ≥ 1 / t_star` at `q = 1 / 4`),
     plus vanishing ratio `(1 - q)⁻¹ / exp(t_star² t²) → 0` as `t → ∞`;
   - uniform `O(log(1/ε))` Banach iteration bound via
     `dmft_frg_banach_iteration_complexity`.

4. `if5_lieb_bipartite_singlet_uniqueness_vs_frustrated_degeneracy` (IF-5):
   - Unique-ground-state 2-level thermal entropy (`E₀ = 0, E₁ = Δ₀ > 0`) satisfies
     `p₀(β) + p₁(β) = 1`, `0 < p₀(β), p₁(β)`, `0 ≤ S_unique(β)`, and
     `S_unique(β) → 0` as `β → ∞`.
   - General two-fold degenerate frustrated spectrum (`E : Fin (n + 2) → ℝ` with
     `E 0 = E 1 = 0` and `∀ i, 0 ≤ E i`) satisfies `p 0 = p 1` symmetry and the
     exact entropy floor `Real.log 2 ≤ S_degen(β)` for every `β ≥ 0` (via Gibbs
     probability bound `p i ≤ 1 / 2`).
   - Exact 3-level frustrated control (`E = ![0, 0, Δ]`, `Δ > 0`) satisfies the
     strict floor `Real.log 2 < S_degen₃(β)` for every `β ≥ 0` and
     `S_degen₃(β) → Real.log 2` as `β → ∞`.
-/

namespace ImpurityFrontiersDeepProofs

open Filter Topology MeasureTheory

/-- Underdamped Brownian oscillator spectral density with coupling weight `c`,
    damping `γ`, and natural frequency `ω₀`. -/
noncomputable def brownianSpectralDensity (c γ ω₀ ω : ℝ) : ℝ :=
  4 * c * γ * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ * ω) ^ 2)

/-- **Theorem 1 (IF-1b): Brownian Oscillator Strict Positivity and UV `ω⁻³` Envelope.**
    For any `c, γ, ω₀ > 0`:
    1. exact zero-cusp IR vanishing `J_B(0) = 0`;
    2. strict positivity `0 < J_B(ω)` for all `ω > 0`;
    3. UV tail bound `J_B(ω) ≤ 16 c γ ω₀² / ω³` for all `ω ≥ √2 ω₀`;
    4. UV integrability bound `ω J_B(ω) ≤ 16 c γ ω₀² / ω²` for all `ω ≥ √2 ω₀`. -/
theorem if1b_brownian_oscillator_strict_positivity_and_uv_omega_neg3_envelope
    (c γ ω₀ : ℝ) (hc : 0 < c) (hγ : 0 < γ) (hω₀ : 0 < ω₀) :
    let J_B := brownianSpectralDensity c γ ω₀
    J_B 0 = 0 ∧
    (∀ ω : ℝ, 0 < ω → 0 < J_B ω) ∧
    (∀ ω : ℝ, Real.sqrt 2 * ω₀ ≤ ω → J_B ω ≤ 16 * c * γ * ω₀ ^ 2 / ω ^ 3) ∧
    (∀ ω : ℝ, Real.sqrt 2 * ω₀ ≤ ω → ω * J_B ω ≤ 16 * c * γ * ω₀ ^ 2 / ω ^ 2) := by
  dsimp only [brownianSpectralDensity]
  have hω_pos_of_lb : ∀ ω : ℝ, Real.sqrt 2 * ω₀ ≤ ω → 0 < ω := by
    intro ω hω
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact lt_of_lt_of_le (mul_pos hsqrt_pos hω₀) hω
  have h_uv_bound :
      ∀ ω : ℝ, Real.sqrt 2 * ω₀ ≤ ω →
        4 * c * γ * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ * ω) ^ 2) ≤
          16 * c * γ * ω₀ ^ 2 / ω ^ 3 := by
    intro ω hω
    have hω_pos : 0 < ω := hω_pos_of_lb ω hω
    have hsqrt_nn : 0 ≤ Real.sqrt 2 * ω₀ := by positivity
    have hsq_le : 2 * ω₀ ^ 2 ≤ ω ^ 2 := by
      have hpow : (Real.sqrt 2 * ω₀) ^ 2 ≤ ω ^ 2 :=
        pow_le_pow_left₀ hsqrt_nn hω 2
      have hlhs : (Real.sqrt 2 * ω₀) ^ 2 = 2 * ω₀ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hdiff : ω ^ 2 / 2 ≤ ω ^ 2 - ω₀ ^ 2 := by linarith
    have hdiff_sq : (ω ^ 2 / 2) ^ 2 ≤ (ω ^ 2 - ω₀ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff 2
    have hdenom_lb : ω ^ 4 / 4 ≤ (ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ * ω) ^ 2 := by
      have hdamp_nn : 0 ≤ (2 * γ * ω) ^ 2 := sq_nonneg _
      have heq : (ω ^ 2 / 2) ^ 2 = ω ^ 4 / 4 := by ring
      linarith
    have hnum_nn : 0 ≤ 4 * c * γ * ω₀ ^ 2 * ω := by positivity
    have hlhs_pos : 0 < ω ^ 4 / 4 := by positivity
    calc
      4 * c * γ * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ * ω) ^ 2)
          ≤ 4 * c * γ * ω₀ ^ 2 * ω / (ω ^ 4 / 4) :=
            div_le_div_of_nonneg_left hnum_nn hlhs_pos hdenom_lb
      _ = 16 * c * γ * ω₀ ^ 2 / ω ^ 3 := by
            field_simp [ne_of_gt hω_pos]
            ring
  refine ⟨?_, ?_, h_uv_bound, ?_⟩
  · simp
  · intro ω hω
    have hnum_pos : 0 < 4 * c * γ * ω₀ ^ 2 * ω := by positivity
    have hdenom_pos : 0 < (ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ * ω) ^ 2 := by
      have hsq_nn : 0 ≤ (ω ^ 2 - ω₀ ^ 2) ^ 2 := sq_nonneg _
      have hdamp_pos : 0 < (2 * γ * ω) ^ 2 := by positivity
      linarith
    exact div_pos hnum_pos hdenom_pos
  · intro ω hω
    have hω_pos : 0 < ω := hω_pos_of_lb ω hω
    have hbound := h_uv_bound ω hω
    calc
      ω * (4 * c * γ * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ * ω) ^ 2))
          ≤ ω * (16 * c * γ * ω₀ ^ 2 / ω ^ 3) :=
            mul_le_mul_of_nonneg_left hbound hω_pos.le
      _ = 16 * c * γ * ω₀ ^ 2 / ω ^ 2 := by
            field_simp [ne_of_gt hω_pos]

/-- Logarithmic pseudomode / excitation-number growth envelope matching IF-2's
    `O(log t)` metallic excitation tail. -/
noncomputable def logModeCount (A c₀ t : ℝ) : ℝ :=
  c₀ + A * Real.log (1 + t)

/-- **Theorem 2 (IF-2): Positive Pseudomode Convex Cone (CPTP), Negative-Weight
    Counterexample, and `O(log t)` Excitation Tail.**
    1. Positive-weight finite sums of nonnegative kernels remain nonnegative,
       and strictly positive whenever at least one term has positive weight and
       kernel value.
    2. Positive-weight finite sums of positive semidefinite real matrices remain
       positive semidefinite (convex cone closure preserving CPTP).
    3. Explicit negative-weight counterexample: for every `ε > 0`, the two
       diagonal PSD matrices `A₀ = diag(1, 0)` and `A₁ = diag(0, 1)` combined with
       weights `(1, -ε)` produce a matrix with unit eigenvector `e₁ = (0, 1)` and
       exact eigenvalue `-ε < 0`, violating `Matrix.PosSemidef`.
    4. Logarithmic mode-count tail bound for any `A > 0`, `c₀ ≥ 0`: nonnegativity,
       strict monotonicity on `[0, ∞)`, dominance by every positive power
       `c₀ + (A / α) (1 + t)^α`, and explicit tail bound
       `(1 + t) exp(-(K - c₀) / A) ≤ δ` whenever `K ≥ c₀ + A log((1 + t) / δ)`. -/
theorem if2_positive_pseudomode_convex_cone_cptp_and_log_t_tail :
    (∀ {M : ℕ} (w : Fin M → ℝ) (K : Fin M → ℝ → ℝ),
      (∀ m, 0 ≤ w m) → (∀ m x, 0 ≤ K m x) →
      (∀ x, 0 ≤ ∑ m : Fin M, w m * K m x) ∧
      (∀ x, (∃ m, 0 < w m ∧ 0 < K m x) → 0 < ∑ m : Fin M, w m * K m x)) ∧
    (∀ {M n : ℕ} (w : Fin M → ℝ) (A : Fin M → Matrix (Fin n) (Fin n) ℝ),
      (∀ m, 0 ≤ w m) →
      (∀ m, (A m).PosSemidef) →
      (∑ m : Fin M, w m • A m).PosSemidef) ∧
    (∀ ε : ℝ, 0 < ε →
      let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
      let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
      let B : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • A₀ + (-ε) • A₁
      let e₁ : Fin 2 → ℝ := ![0, 1]
      A₀.PosSemidef ∧ A₁.PosSemidef ∧
      dotProduct e₁ e₁ = 1 ∧
      B.mulVec e₁ = (-ε) • e₁ ∧
      dotProduct e₁ (B.mulVec e₁) = -ε ∧
      -ε < 0 ∧
      ¬ B.PosSemidef) ∧
    (∀ (A c₀ : ℝ), 0 < A → 0 ≤ c₀ →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ logModeCount A c₀ t) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → logModeCount A c₀ t₁ < logModeCount A c₀ t₂) ∧
      (∀ (α t : ℝ), 0 < α → 0 ≤ t →
        logModeCount A c₀ t ≤ c₀ + (A / α) * (1 + t) ^ α) ∧
      (∀ (t δ K : ℝ), 0 ≤ t → 0 < δ →
        c₀ + A * Real.log ((1 + t) / δ) ≤ K →
        (1 + t) * Real.exp (-(K - c₀) / A) ≤ δ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M w K hw hK
    refine ⟨?_, ?_⟩
    · intro x
      exact Finset.sum_nonneg (fun m _ => mul_nonneg (hw m) (hK m x))
    · intro x ⟨m₀, hwm₀, hKm₀⟩
      exact Finset.sum_pos'
        (fun m _ => mul_nonneg (hw m) (hK m x))
        ⟨m₀, Finset.mem_univ m₀, mul_pos hwm₀ hKm₀⟩
  · intro M n w A hw hA
    exact Finset.sum_induction (fun i => w i • A i) (fun X => X.PosSemidef)
      (fun X Y hX hY => hX.add hY)
      Matrix.PosSemidef.zero
      (fun m _ => (hA m).smul (hw m))
  · intro ε hε
    dsimp only
    have hA₀ : (Matrix.diagonal ![(1 : ℝ), 0]).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      fin_cases i <;> norm_num
    have hA₁ : (Matrix.diagonal ![(0 : ℝ), 1]).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      fin_cases i <;> norm_num
    have he₁_norm : dotProduct ![(0 : ℝ), 1] ![0, 1] = 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    have hmul :
        ((1 : ℝ) • Matrix.diagonal ![(1 : ℝ), 0] +
          (-ε) • Matrix.diagonal ![(0 : ℝ), 1]).mulVec ![0, 1] =
        (-ε) • ![0, 1] := by
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
    have hquad :
        dotProduct ![(0 : ℝ), 1]
          (((1 : ℝ) • Matrix.diagonal ![(1 : ℝ), 0] +
            (-ε) • Matrix.diagonal ![(0 : ℝ), 1]).mulVec ![0, 1]) = -ε := by
      rw [hmul]
      simp [dotProduct, Fin.sum_univ_two]
    have hnot_psd :
        ¬ ((1 : ℝ) • Matrix.diagonal ![(1 : ℝ), 0] +
          (-ε) • Matrix.diagonal ![(0 : ℝ), 1]).PosSemidef := by
      intro hpsd
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
      have hnn := hpsd.2 ![(0 : ℝ), 1]
      simp only [star_trivial] at hnn
      linarith
    exact ⟨hA₀, hA₁, he₁_norm, hmul, hquad, by linarith, hnot_psd⟩
  · intro A c₀ hA hc₀
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      unfold logModeCount
      have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
      nlinarith
    · intro t₁ t₂ ht₁ hlt
      unfold logModeCount
      have hlog_lt : Real.log (1 + t₁) < Real.log (1 + t₂) :=
        Real.log_lt_log (by linarith) (by linarith)
      nlinarith
    · intro α t hα ht
      unfold logModeCount
      have hx_pos : 0 < 1 + t := by linarith
      have hlog_rpow : Real.log ((1 + t) ^ α) = α * Real.log (1 + t) :=
        Real.log_rpow hx_pos α
      have hle_exp : Real.log ((1 + t) ^ α) ≤ (1 + t) ^ α - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos α)
      have hlog_le : Real.log (1 + t) ≤ (1 + t) ^ α / α := by
        rw [le_div_iff₀ hα]
        linarith
      calc
        c₀ + A * Real.log (1 + t)
            ≤ c₀ + A * ((1 + t) ^ α / α) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_le hA.le)
        _ = c₀ + (A / α) * (1 + t) ^ α := by ring
    · intro t δ K ht hδ hK
      have h1t_pos : 0 < 1 + t := by linarith
      have hlog_le : Real.log ((1 + t) / δ) ≤ (K - c₀) / A := by
        rw [le_div_iff₀ hA]
        linarith
      have hneg_le : -(K - c₀) / A ≤ Real.log (δ / (1 + t)) := by
        have hinv : Real.log (δ / (1 + t)) = -Real.log ((1 + t) / δ) := by
          rw [← Real.log_inv, inv_div]
        rw [hinv, neg_div]
        linarith
      have hexp_le : Real.exp (-(K - c₀) / A) ≤ δ / (1 + t) := by
        calc
          Real.exp (-(K - c₀) / A)
              ≤ Real.exp (Real.log (δ / (1 + t))) := Real.exp_le_exp.mpr hneg_le
          _ = δ / (1 + t) := Real.exp_log (div_pos hδ h1t_pos)
      calc
        (1 + t) * Real.exp (-(K - c₀) / A)
            ≤ (1 + t) * (δ / (1 + t)) :=
              mul_le_mul_of_nonneg_left hexp_le h1t_pos.le
        _ = δ := by field_simp [ne_of_gt h1t_pos]

/-- Spectral contraction radius at `U = 0` for the Bethe-lattice DMFT self-consistency
    map with hopping `t_star` and Herglotz damping `γ_env`, matching
    `ImpurityFrontiersBridge.dmftU0Radius` verbatim. -/
noncomputable def dmftU0Radius (t_star γ_env : ℝ) : ℝ :=
  ((Real.sqrt (γ_env ^ 2 + 4 * t_star ^ 2) - γ_env) / (2 * t_star)) ^ 2

/-- **Theorem 3 (IF-4): DMFT Herglotz-Volterra Uniform `L¹` Stability and
    Exact `q = 1 / 4` Threshold.**
    For every hopping scale `t_star > 0`:
    1. Exact analytical threshold `dmftU0Radius t_star ((3 / 2) * t_star) = 1 / 4`,
       and uniform stabilization `0 < dmftU0Radius t_star γ_env ≤ 1 / 4` for all
       `γ_env ≥ (3 / 2) * t_star`.
    2. Exact `q = 1 / 4` Neumann resolvent sum `∑' n, (1 / 4)^n = 4 / 3`, and
       uniform-in-time `L¹` Volterra bound `∫_(0, t] C e^{-γ s} ds ≤ q` with
       resolvent `(1 - q)⁻¹` and contraction error recurrence for any `0 ≤ C`,
       `0 < γ`, `q := C / γ < 1` (chained directly from
       `CausalSpectralClosures.herglotz_damped_volterra_uniform_in_time_dmft_frg_contraction`).
    3. Strict dominance of the uniform resolvent `(1 - q)⁻¹` over Gaussian
       Gronwall growth `exp(t_star² t²)` beyond the explicit threshold
       `log (1 - q)⁻¹ < (t_star * t)²` (in particular, `4 / 3 < exp(t_star² t²)`
       for all `t ≥ 1 / t_star`), and asymptotic ratio decay
       `(1 - q)⁻¹ / exp(t_star² t²) → 0` as `t → ∞`.
    4. Uniform `O(log(1/ε))` Banach iteration bound chained from
       `CausalSpectralClosures.dmft_frg_banach_iteration_complexity` for every
       `γ_env ≥ (3 / 2) * t_star`. -/
theorem if4_dmft_herglotz_volterra_uniform_l1_and_q_quarter_threshold
    (t_star : ℝ) (ht : 0 < t_star) :
    dmftU0Radius t_star ((3 / 2) * t_star) = 1 / 4 ∧
    (∀ γ_env : ℝ, (3 / 2) * t_star ≤ γ_env →
      0 < dmftU0Radius t_star γ_env ∧ dmftU0Radius t_star γ_env ≤ 1 / 4) ∧
    (HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ n) (4 / 3) ∧
      (∑' n : ℕ, (1 / 4 : ℝ) ^ n) = 4 / 3) ∧
    (∀ (C γ : ℝ), 0 ≤ C → 0 < γ → C / γ < 1 →
      let q : ℝ := C / γ
      (∀ t : ℝ, 0 ≤ t →
        (∫ s in Set.Ioc (0 : ℝ) t, C * Real.exp (-γ * s)) = q * (1 - Real.exp (-γ * t)) ∧
        q * (1 - Real.exp (-γ * t)) ≤ q) ∧
      (HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ ∧
        (∑' n : ℕ, q ^ n) = (1 - q)⁻¹ ∧
        0 < (1 - q)⁻¹) ∧
      (∀ (e : ℕ → ℝ) (δ : ℝ),
        0 ≤ δ → (∀ n : ℕ, 0 ≤ e n) → (∀ n : ℕ, e (n + 1) ≤ q * e n + δ) →
        ∀ n : ℕ, e n ≤ q ^ n * e 0 + δ / (1 - q)) ∧
      (∀ t : ℝ, Real.log (1 - q)⁻¹ < (t_star * t) ^ 2 →
        (1 - q)⁻¹ < Real.exp (t_star ^ 2 * t ^ 2)) ∧
      Filter.Tendsto
        (fun t : ℝ => (1 - q)⁻¹ / Real.exp (t_star ^ 2 * t ^ 2))
        Filter.atTop (nhds 0)) ∧
    (∀ t : ℝ, 1 / t_star ≤ t → (4 / 3 : ℝ) < Real.exp (t_star ^ 2 * t ^ 2)) ∧
    (∀ (γ_env d₀ ε : ℝ) (n : ℕ),
      (3 / 2) * t_star ≤ γ_env → 0 < d₀ → 0 < ε →
      Real.log (d₀ / ((1 - (1 / 4 : ℝ)) * ε)) / Real.log (1 / (1 / 4 : ℝ)) ≤ (n : ℝ) →
      d₀ * dmftU0Radius t_star γ_env ^ n / (1 - dmftU0Radius t_star γ_env) ≤ ε) := by
  have h2t_pos : 0 < 2 * t_star := by linarith
  have hthresh : dmftU0Radius t_star ((3 / 2) * t_star) = 1 / 4 := by
    unfold dmftU0Radius
    have hrad :
        ((3 / 2) * t_star) ^ 2 + 4 * t_star ^ 2 = ((5 / 2) * t_star) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq (by linarith : 0 ≤ (5 / 2) * t_star)]
    field_simp [ne_of_gt ht]
    ring
  have hstab :
      ∀ γ_env : ℝ, (3 / 2) * t_star ≤ γ_env →
        0 < dmftU0Radius t_star γ_env ∧ dmftU0Radius t_star γ_env ≤ 1 / 4 := by
    intro γ_env hγ
    unfold dmftU0Radius
    have hγ_nn : 0 ≤ γ_env := by linarith
    have hpos : 0 < ((Real.sqrt (γ_env ^ 2 + 4 * t_star ^ 2) - γ_env) / (2 * t_star)) ^ 2 := by
      have hsq : γ_env ^ 2 < γ_env ^ 2 + 4 * t_star ^ 2 := by nlinarith
      have hsqrt_gt : γ_env < Real.sqrt (γ_env ^ 2 + 4 * t_star ^ 2) := by
        calc
          γ_env = Real.sqrt (γ_env ^ 2) := (Real.sqrt_sq hγ_nn).symm
          _ < Real.sqrt (γ_env ^ 2 + 4 * t_star ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg γ_env) hsq
      exact sq_pos_of_pos (div_pos (by linarith) h2t_pos)
    have hle : ((Real.sqrt (γ_env ^ 2 + 4 * t_star ^ 2) - γ_env) / (2 * t_star)) ^ 2 ≤ 1 / 4 := by
      have hsq_le : γ_env ^ 2 + 4 * t_star ^ 2 ≤ (γ_env + t_star) ^ 2 := by nlinarith
      have hsqrt_le : Real.sqrt (γ_env ^ 2 + 4 * t_star ^ 2) ≤ γ_env + t_star := by
        calc
          Real.sqrt (γ_env ^ 2 + 4 * t_star ^ 2)
              ≤ Real.sqrt ((γ_env + t_star) ^ 2) := Real.sqrt_le_sqrt hsq_le
          _ = γ_env + t_star := Real.sqrt_sq (by linarith)
      have hq_nn : 0 ≤ (Real.sqrt (γ_env ^ 2 + 4 * t_star ^ 2) - γ_env) / (2 * t_star) := by
        apply div_nonneg _ h2t_pos.le
        have hsq : γ_env ^ 2 ≤ γ_env ^ 2 + 4 * t_star ^ 2 := by nlinarith
        calc
          0 = Real.sqrt (γ_env ^ 2) - γ_env := by rw [Real.sqrt_sq hγ_nn]; ring
          _ ≤ Real.sqrt (γ_env ^ 2 + 4 * t_star ^ 2) - γ_env := by
                linarith [Real.sqrt_le_sqrt hsq]
      have hq_le : (Real.sqrt (γ_env ^ 2 + 4 * t_star ^ 2) - γ_env) / (2 * t_star) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h2t_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      nlinarith
    exact ⟨hpos, hle⟩
  have hgeom_quarter :
      HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ n) (4 / 3) ∧
      (∑' n : ℕ, (1 / 4 : ℝ) ^ n) = 4 / 3 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)
    have hval : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
    rw [hval] at h
    exact ⟨h, h.tsum_eq⟩
  refine ⟨hthresh, hstab, hgeom_quarter, ?_, ?_, ?_⟩
  · intro C γ hC hγ hq_lt
    dsimp only
    set q : ℝ := C / γ
    obtain ⟨hvol, hsum, hrec⟩ :=
      CausalSpectralClosures.herglotz_damped_volterra_uniform_in_time_dmft_frg_contraction
        C γ hC hγ hq_lt
    have hres_pos : 0 < (1 - q)⁻¹ := hsum.2.2
    refine ⟨fun t ht' => ⟨(hvol t ht').1, (hvol t ht').2.1⟩, hsum, hrec, ?_, ?_⟩
    · intro t htlog
      have hpow_eq : (t_star * t) ^ 2 = t_star ^ 2 * t ^ 2 := by ring
      rw [hpow_eq] at htlog
      calc
        (1 - q)⁻¹ = Real.exp (Real.log (1 - q)⁻¹) := (Real.exp_log hres_pos).symm
        _ < Real.exp (t_star ^ 2 * t ^ 2) := Real.exp_lt_exp.mpr htlog
    · have harg_tendsto :
          Filter.Tendsto (fun t : ℝ => t_star ^ 2 * t ^ 2) Filter.atTop Filter.atTop := by
        have hsq : Filter.Tendsto (fun t : ℝ => t ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        exact Filter.Tendsto.const_mul_atTop (sq_pos_of_pos ht) hsq
      have hexp_tendsto :
          Filter.Tendsto (fun t : ℝ => Real.exp (t_star ^ 2 * t ^ 2))
            Filter.atTop Filter.atTop :=
        Real.tendsto_exp_atTop.comp harg_tendsto
      have hinv_tendsto :
          Filter.Tendsto (fun t : ℝ => (Real.exp (t_star ^ 2 * t ^ 2))⁻¹)
            Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hexp_tendsto
      simpa [div_eq_mul_inv] using hinv_tendsto.const_mul (1 - q)⁻¹
  · intro t ht_lb
    have hmul : 1 ≤ t_star * t := by
      have := mul_le_mul_of_nonneg_left ht_lb ht.le
      rwa [mul_one_div_cancel (ne_of_gt ht)] at this
    have hsq : 1 ≤ t_star ^ 2 * t ^ 2 := by nlinarith
    have hexp_lb : 2 ≤ Real.exp (t_star ^ 2 * t ^ 2) := by
      linarith [Real.add_one_le_exp (t_star ^ 2 * t ^ 2)]
    linarith
  · intro γ_env d₀ ε n hγ hd₀ hε hn
    obtain ⟨hpos, hle⟩ := hstab γ_env hγ
    have hpow_le : dmftU0Radius t_star γ_env ^ n ≤ (1 / 4 : ℝ) ^ n :=
      pow_le_pow_left₀ hpos.le hle n
    have hmono :
        d₀ * dmftU0Radius t_star γ_env ^ n / (1 - dmftU0Radius t_star γ_env) ≤
          d₀ * (1 / 4 : ℝ) ^ n / (1 - (1 / 4 : ℝ)) := by
      have hnum_le : d₀ * dmftU0Radius t_star γ_env ^ n ≤ d₀ * (1 / 4 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hpow_le hd₀.le
      have hnum_nn : 0 ≤ d₀ * (1 / 4 : ℝ) ^ n := by positivity
      calc
        d₀ * dmftU0Radius t_star γ_env ^ n / (1 - dmftU0Radius t_star γ_env)
            ≤ d₀ * (1 / 4 : ℝ) ^ n / (1 - dmftU0Radius t_star γ_env) :=
              div_le_div_of_nonneg_right hnum_le (by linarith)
        _ ≤ d₀ * (1 / 4 : ℝ) ^ n / (1 - (1 / 4 : ℝ)) :=
              div_le_div_of_nonneg_left hnum_nn (by norm_num) (by linarith)
    exact le_trans hmono
      (CausalSpectralClosures.dmft_frg_banach_iteration_complexity
        (1 / 4 : ℝ) d₀ ε n ⟨by norm_num, by norm_num⟩ hd₀ hε hn)

/-- Thermal von Neumann / Gibbs entropy of a finite energy spectrum `E : Fin n → ℝ`
    at inverse temperature `β`. -/
noncomputable def gibbsEntropy {n : ℕ} (E : Fin n → ℝ) (β : ℝ) : ℝ :=
  let Z : ℝ := ∑ i : Fin n, Real.exp (-β * E i)
  ∑ i : Fin n, -(Real.exp (-β * E i) / Z) * Real.log (Real.exp (-β * E i) / Z)

/-- **Theorem 4 (IF-5): Lieb Bipartite Singlet Uniqueness vs. Frustrated
    Ground-State Degeneracy.**
    1. Unique-ground-state 2-level model (`E₀ = 0`, `E₁ = Δ₀ > 0`):
       exact Gibbs probabilities `p₀(β) = 1 / (1 + e^{-βΔ₀})`,
       `p₁(β) = e^{-βΔ₀} / (1 + e^{-βΔ₀})` are strictly positive, sum to `1`,
       have nonnegative entropy `0 ≤ S_unique(β)`, and satisfy
       `S_unique(β) → 0` as `β → ∞`.
    2. General two-fold degenerate frustrated spectrum (`E : Fin (n + 2) → ℝ` with
       `E 0 = E 1 = 0` and `∀ i, 0 ≤ E i`):
       exact ground-state probability symmetry `p 0 = p 1` and universal entropy
       floor `Real.log 2 ≤ gibbsEntropy E β` for every `β ≥ 0`.
    3. Exact 3-level frustrated control (`E = ![0, 0, Δ]` with `Δ > 0`):
       strict entropy floor `Real.log 2 < gibbsEntropy E β` for every `β ≥ 0`
       and exact zero-temperature residual entropy limit
       `gibbsEntropy E β → Real.log 2` as `β → ∞`. -/
theorem if5_lieb_bipartite_singlet_uniqueness_vs_frustrated_degeneracy :
    (∀ Δ₀ : ℝ, 0 < Δ₀ →
      let p₀ : ℝ → ℝ := fun β => 1 / (1 + Real.exp (-β * Δ₀))
      let p₁ : ℝ → ℝ := fun β => Real.exp (-β * Δ₀) / (1 + Real.exp (-β * Δ₀))
      let S_unique : ℝ → ℝ := fun β => -p₀ β * Real.log (p₀ β) - p₁ β * Real.log (p₁ β)
      (∀ β : ℝ, 0 < p₀ β ∧ 0 < p₁ β ∧ p₀ β + p₁ β = 1 ∧ 0 ≤ S_unique β) ∧
      Filter.Tendsto S_unique Filter.atTop (nhds 0)) ∧
    (∀ {n : ℕ} (E : Fin (n + 2) → ℝ),
      E 0 = 0 → E 1 = 0 → (∀ i : Fin (n + 2), 0 ≤ E i) →
      ∀ β : ℝ, 0 ≤ β →
      let Z : ℝ := ∑ i : Fin (n + 2), Real.exp (-β * E i)
      let p : Fin (n + 2) → ℝ := fun i => Real.exp (-β * E i) / Z
      p 0 = p 1 ∧ Real.log 2 ≤ gibbsEntropy E β) ∧
    (∀ Δ : ℝ, 0 < Δ →
      let E : Fin 3 → ℝ := ![0, 0, Δ]
      (∀ β : ℝ, 0 ≤ β → Real.log 2 < gibbsEntropy E β) ∧
      Filter.Tendsto (gibbsEntropy E) Filter.atTop (nhds (Real.log 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Δ₀ hΔ₀
    dsimp only
    refine ⟨?_, ?_⟩
    · intro β
      have hexp_pos : 0 < Real.exp (-β * Δ₀) := Real.exp_pos _
      have hdenom_pos : 0 < 1 + Real.exp (-β * Δ₀) := by linarith
      have hp₀_pos : 0 < 1 / (1 + Real.exp (-β * Δ₀)) := div_pos one_pos hdenom_pos
      have hp₁_pos : 0 < Real.exp (-β * Δ₀) / (1 + Real.exp (-β * Δ₀)) :=
        div_pos hexp_pos hdenom_pos
      have hsum :
          1 / (1 + Real.exp (-β * Δ₀)) + Real.exp (-β * Δ₀) / (1 + Real.exp (-β * Δ₀)) = 1 := by
        field_simp [ne_of_gt hdenom_pos]
      have hp₀_le : 1 / (1 + Real.exp (-β * Δ₀)) ≤ 1 := by linarith
      have hp₁_le : Real.exp (-β * Δ₀) / (1 + Real.exp (-β * Δ₀)) ≤ 1 := by linarith
      have hlog₀ : Real.log (1 / (1 + Real.exp (-β * Δ₀))) ≤ 0 :=
        Real.log_nonpos hp₀_pos.le hp₀_le
      have hlog₁ : Real.log (Real.exp (-β * Δ₀) / (1 + Real.exp (-β * Δ₀))) ≤ 0 :=
        Real.log_nonpos hp₁_pos.le hp₁_le
      refine ⟨hp₀_pos, hp₁_pos, hsum, ?_⟩
      nlinarith
    · have hlin : Filter.Tendsto (fun β : ℝ => -β * Δ₀) Filter.atTop Filter.atBot := by
        have hpos : Filter.Tendsto (fun β : ℝ => β * Δ₀) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_const hΔ₀ tendsto_id
        exact (Filter.tendsto_neg_atTop_atBot.comp hpos).congr (fun β => by
          dsimp only [Function.comp_apply]
          ring)
      have hexp0 : Filter.Tendsto (fun β : ℝ => Real.exp (-β * Δ₀)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlin
      have hdenom1 :
          Filter.Tendsto (fun β : ℝ => 1 + Real.exp (-β * Δ₀)) Filter.atTop (nhds 1) := by
        simpa using hexp0.const_add 1
      have hp₀_1 :
          Filter.Tendsto (fun β : ℝ => 1 / (1 + Real.exp (-β * Δ₀))) Filter.atTop (nhds 1) := by
        have h : Filter.Tendsto (fun β : ℝ => (1 : ℝ) / (1 + Real.exp (-β * Δ₀)))
            Filter.atTop (nhds ((1 : ℝ) / 1)) :=
          Filter.Tendsto.div tendsto_const_nhds hdenom1 (by norm_num : (1 : ℝ) ≠ 0)
        simpa only [div_one] using h
      have hp₁_0 :
          Filter.Tendsto (fun β : ℝ => Real.exp (-β * Δ₀) / (1 + Real.exp (-β * Δ₀)))
            Filter.atTop (nhds 0) := by
        have h : Filter.Tendsto
            (fun β : ℝ => Real.exp (-β * Δ₀) / (1 + Real.exp (-β * Δ₀)))
            Filter.atTop (nhds ((0 : ℝ) / 1)) :=
          Filter.Tendsto.div hexp0 hdenom1 (by norm_num : (1 : ℝ) ≠ 0)
        simpa only [zero_div] using h
      have hml₀ :
          Filter.Tendsto
            (fun β : ℝ =>
              (1 / (1 + Real.exp (-β * Δ₀))) *
                Real.log (1 / (1 + Real.exp (-β * Δ₀))))
            Filter.atTop (nhds ((1 : ℝ) * Real.log 1)) :=
        (Real.continuous_mul_log.tendsto 1).comp hp₀_1
      have hml₁ :
          Filter.Tendsto
            (fun β : ℝ =>
              (Real.exp (-β * Δ₀) / (1 + Real.exp (-β * Δ₀))) *
                Real.log (Real.exp (-β * Δ₀) / (1 + Real.exp (-β * Δ₀))))
            Filter.atTop (nhds ((0 : ℝ) * Real.log 0)) :=
        (Real.continuous_mul_log.tendsto 0).comp hp₁_0
      have hcomb := hml₀.neg.sub hml₁
      simpa [Real.log_one, neg_mul] using hcomb
  · intro n E hE0 hE1 hEnn β hβ
    dsimp only
    set Z : ℝ := ∑ i : Fin (n + 2), Real.exp (-β * E i)
    set p : Fin (n + 2) → ℝ := fun i => Real.exp (-β * E i) / Z
    have hZ_ge_two : 2 ≤ Z := by
      have h01 : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := by
        intro h
        have hv : (0 : ℕ) = 1 := congrArg Fin.val h
        omega
      have hsub : ({0, 1} : Finset (Fin (n + 2))) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le :
          ∑ i ∈ ({0, 1} : Finset (Fin (n + 2))), Real.exp (-β * E i) ≤ Z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (Real.exp_pos _).le)
      have hpair :
          ∑ i ∈ ({0, 1} : Finset (Fin (n + 2))), Real.exp (-β * E i) = 2 := by
        rw [Finset.sum_pair h01, hE0, hE1]
        norm_num
      linarith
    have hZ_pos : 0 < Z := by linarith
    have hp_sym : p 0 = p 1 := by
      simp [p, hE0, hE1]
    have hp_pos : ∀ i : Fin (n + 2), 0 < p i := fun i => div_pos (Real.exp_pos _) hZ_pos
    have hp_le_half : ∀ i : Fin (n + 2), p i ≤ 1 / 2 := by
      intro i
      have hw_le_one : Real.exp (-β * E i) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [hEnn i])
      calc
        Real.exp (-β * E i) / Z ≤ 1 / Z :=
          div_le_div_of_nonneg_right hw_le_one hZ_pos.le
        _ ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hZ_ge_two
    have hp_sum : ∑ i : Fin (n + 2), p i = 1 := by
      simp only [p, ← Finset.sum_div]
      exact div_self (ne_of_gt hZ_pos)
    have hlog_bound : ∀ i : Fin (n + 2), p i * Real.log 2 ≤ -p i * Real.log (p i) := by
      intro i
      have hlog_le : Real.log (p i) ≤ -Real.log 2 := by
        have h := Real.log_le_log (hp_pos i) (hp_le_half i)
        simpa [one_div, Real.log_inv] using h
      nlinarith [hp_pos i]
    refine ⟨hp_sym, ?_⟩
    unfold gibbsEntropy
    calc
      Real.log 2 = (∑ i : Fin (n + 2), p i) * Real.log 2 := by rw [hp_sum, one_mul]
      _ = ∑ i : Fin (n + 2), p i * Real.log 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin (n + 2), -p i * Real.log (p i) :=
            Finset.sum_le_sum (fun i _ => hlog_bound i)
  · intro Δ hΔ
    dsimp only
    have h_eq :
        ∀ β : ℝ,
          gibbsEntropy ![0, 0, Δ] β =
            -(1 / (2 + Real.exp (-β * Δ))) * Real.log (1 / (2 + Real.exp (-β * Δ))) * 2 -
            (Real.exp (-β * Δ) / (2 + Real.exp (-β * Δ))) *
              Real.log (Real.exp (-β * Δ) / (2 + Real.exp (-β * Δ))) := by
      intro β
      unfold gibbsEntropy
      simp [Fin.sum_univ_three, one_add_one_eq_two]
      ring
    refine ⟨?_, ?_⟩
    · intro β hβ
      rw [h_eq β]
      set x : ℝ := Real.exp (-β * Δ)
      have hx_pos : 0 < x := Real.exp_pos _
      have hx_le_one : x ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hdenom_pos : 0 < 2 + x := by linarith
      have hp0_pos : 0 < 1 / (2 + x) := div_pos one_pos hdenom_pos
      have hp2_pos : 0 < x / (2 + x) := div_pos hx_pos hdenom_pos
      have hp0_lt_half : 1 / (2 + x) < 1 / 2 :=
        div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
      have hp2_lt_half : x / (2 + x) < 1 / 2 := by
        rw [div_lt_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hlog0 : Real.log (1 / (2 + x)) < -Real.log 2 := by
        have h := Real.log_lt_log hp0_pos hp0_lt_half
        simpa [one_div, Real.log_inv] using h
      have hlog2 : Real.log (x / (2 + x)) < -Real.log 2 := by
        have h := Real.log_lt_log hp2_pos hp2_lt_half
        simpa [one_div, Real.log_inv] using h
      have hsum : 2 * (1 / (2 + x)) + x / (2 + x) = 1 := by
        field_simp [ne_of_gt hdenom_pos]
      have h1 : (1 / (2 + x)) * Real.log (1 / (2 + x)) < (1 / (2 + x)) * (-Real.log 2) :=
        mul_lt_mul_of_pos_left hlog0 hp0_pos
      have h2 : (x / (2 + x)) * Real.log (x / (2 + x)) < (x / (2 + x)) * (-Real.log 2) :=
        mul_lt_mul_of_pos_left hlog2 hp2_pos
      have hsum_log : (2 * (1 / (2 + x)) + x / (2 + x)) * Real.log 2 = Real.log 2 := by
        rw [hsum, one_mul]
      linarith
    · have hlin : Filter.Tendsto (fun β : ℝ => -β * Δ) Filter.atTop Filter.atBot := by
        have hpos : Filter.Tendsto (fun β : ℝ => β * Δ) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_const hΔ tendsto_id
        exact (Filter.tendsto_neg_atTop_atBot.comp hpos).congr (fun β => by
          dsimp only [Function.comp_apply]
          ring)
      have hexp0 : Filter.Tendsto (fun β : ℝ => Real.exp (-β * Δ)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlin
      have hdenom2 :
          Filter.Tendsto (fun β : ℝ => 2 + Real.exp (-β * Δ)) Filter.atTop (nhds 2) := by
        simpa using hexp0.const_add 2
      have hp0_half :
          Filter.Tendsto (fun β : ℝ => 1 / (2 + Real.exp (-β * Δ)))
            Filter.atTop (nhds (1 / 2 : ℝ)) :=
        Filter.Tendsto.div tendsto_const_nhds hdenom2 (by norm_num : (2 : ℝ) ≠ 0)
      have hp2_0 :
          Filter.Tendsto (fun β : ℝ => Real.exp (-β * Δ) / (2 + Real.exp (-β * Δ)))
            Filter.atTop (nhds 0) := by
        have h : Filter.Tendsto
            (fun β : ℝ => Real.exp (-β * Δ) / (2 + Real.exp (-β * Δ)))
            Filter.atTop (nhds ((0 : ℝ) / 2)) :=
          Filter.Tendsto.div hexp0 hdenom2 (by norm_num : (2 : ℝ) ≠ 0)
        simpa only [zero_div] using h
      have hml0 :
          Filter.Tendsto
            (fun β : ℝ =>
              (1 / (2 + Real.exp (-β * Δ))) *
                Real.log (1 / (2 + Real.exp (-β * Δ))))
            Filter.atTop (nhds ((1 / 2 : ℝ) * Real.log (1 / 2))) :=
        (Real.continuous_mul_log.tendsto (1 / 2)).comp hp0_half
      have hml2 :
          Filter.Tendsto
            (fun β : ℝ =>
              (Real.exp (-β * Δ) / (2 + Real.exp (-β * Δ))) *
                Real.log (Real.exp (-β * Δ) / (2 + Real.exp (-β * Δ))))
            Filter.atTop (nhds ((0 : ℝ) * Real.log 0)) :=
        (Real.continuous_mul_log.tendsto 0).comp hp2_0
      have hlim :
          Filter.Tendsto
            (fun β : ℝ =>
              -(1 / (2 + Real.exp (-β * Δ))) * Real.log (1 / (2 + Real.exp (-β * Δ))) * 2 -
              (Real.exp (-β * Δ) / (2 + Real.exp (-β * Δ))) *
                Real.log (Real.exp (-β * Δ) / (2 + Real.exp (-β * Δ))))
            Filter.atTop (nhds (Real.log 2)) := by
        have hcomb := ((hml0.neg).mul_const 2).sub hml2
        have hval : -((1 / 2 : ℝ) * Real.log (1 / 2)) * 2 - (0 : ℝ) * Real.log 0 = Real.log 2 := by
          rw [one_div, Real.log_inv]
          ring
        rw [hval] at hcomb
        exact hcomb.congr (fun β => by ring)
      exact hlim.congr (fun β => (h_eq β).symm)

/-! ## Axiom Audit -/

#print axioms ImpurityFrontiersDeepProofs.if1b_brownian_oscillator_strict_positivity_and_uv_omega_neg3_envelope
#print axioms ImpurityFrontiersDeepProofs.if2_positive_pseudomode_convex_cone_cptp_and_log_t_tail
#print axioms ImpurityFrontiersDeepProofs.if4_dmft_herglotz_volterra_uniform_l1_and_q_quarter_threshold
#print axioms ImpurityFrontiersDeepProofs.if5_lieb_bipartite_singlet_uniqueness_vs_frustrated_degeneracy

end ImpurityFrontiersDeepProofs
