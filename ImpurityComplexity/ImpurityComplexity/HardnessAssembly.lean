import ImpurityComplexity.HardnessPerturbative
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Star-graph Newton/Banach inversion and multi-plateau reflection bounds (Theorems 7 & 8)

This module proves:
1. `star_graph_id_sub_J_norm_le`: for any Hellmann–Feynman Jacobian `J` with `J_{pq} ≥ 0`,
   `∑_q J_{pq} ≤ 1`, and `J_{pp} ≥ 1 - η` (`η < 1/2`), `‖(1 - J) *ᵥ v‖ ≤ (2 * η) * ‖v‖`
   in the `ℓ∞` norm, giving contraction constant `L = 2 * η < 1`.
2. `star_graph_newton_convergence`: if the star-graph dressed-eigenvalue map `F` satisfies
   the uniform contraction bound `‖(x - y) - (F x - F y)‖ ≤ L * ‖x - y‖` (`L < 1`) on the
   closed ball `B(ε₀, r)` and `‖F ε₀ - target‖ ≤ (1 - L) * r`, then the modified-Newton
   iteration `ε_{k+1} = ε_k - (F ε_k - target)` converges geometrically (`L^k * r`) to a
   unique bare-energy vector `ε* ∈ B(ε₀, r)` solving `F ε* = target`.
3. `single_step_reflection_le` & `multi_plateau_reflection_bound`: exact transfer-matrix
   reflection amplitude bound at a 1D tight-binding potential step at `k₀ = π/2` and total
   reflection bound across `M` piecewise-constant gate plateaus.
4. `dqc1_assembled_readout_bound` & `bqp_assembled_decision_gap`: end-to-end error budget
   assembly for Theorems 7 and 8 combining the verified constituent bounds.
-/

namespace ImpurityComplexity

open Matrix

/-! ## Section 1: Star-graph Newton / Banach contraction convergence (Theorem 8) -/

section StarGraphNewton

/-- **Contraction bound for `I - J`:** for a substochastic Hellmann–Feynman Jacobian
    `J_{pq} ≥ 0`, `∑_q J_{pq} ≤ 1` with diagonal dominance `J_{pp} ≥ 1 - η` (`0 ≤ η`),
    every vector `v : Fin m → ℝ` satisfies `‖(1 - J) *ᵥ v‖ ≤ (2 * η) * ‖v‖` in the
    supremum (`ℓ∞`) norm. When `η < 1/2`, `L = 2 * η < 1`. -/
theorem star_graph_id_sub_J_norm_le {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ)
    {η : ℝ} (hη : 0 ≤ η)
    (hnonneg : ∀ p q, 0 ≤ J p q)
    (hrow_le : ∀ p, ∑ q : Fin m, J p q ≤ 1)
    (hdiag : ∀ p, 1 - η ≤ J p p)
    (v : Fin m → ℝ) :
    ‖((1 : Matrix (Fin m) (Fin m) ℝ) - J) *ᵥ v‖ ≤ (2 * η) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro p
  rw [Real.norm_eq_abs]
  have hrow : (((1 : Matrix (Fin m) (Fin m) ℝ) - J) *ᵥ v) p =
      (1 - J p p) * v p - ∑ q ∈ Finset.univ.erase p, J p q * v q := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    ring
  rw [hrow]
  have h1mJ : 0 ≤ 1 - J p p := by
    have h1 : J p p ≤ ∑ q : Fin m, J p q :=
      Finset.single_le_sum (fun q _ => hnonneg p q) (Finset.mem_univ p)
    linarith [hrow_le p]
  have h1mJ_le : 1 - J p p ≤ η := by linarith [hdiag p]
  have hoff_sum : ∑ q ∈ Finset.univ.erase p, J p q ≤ η := by
    have h2 := Finset.add_sum_erase Finset.univ (fun q => J p q) (Finset.mem_univ p)
    linarith [hrow_le p, hdiag p]
  have hv_le : ∀ q, |v q| ≤ ‖v‖ := fun q => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v q
  have hsum_abs : |∑ q ∈ Finset.univ.erase p, J p q * v q| ≤ η * ‖v‖ := by
    calc |∑ q ∈ Finset.univ.erase p, J p q * v q|
        ≤ ∑ q ∈ Finset.univ.erase p, |J p q * v q| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q ∈ Finset.univ.erase p, J p q * |v q| := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [abs_mul, abs_of_nonneg (hnonneg p q)]
      _ ≤ ∑ q ∈ Finset.univ.erase p, J p q * ‖v‖ := by
          refine Finset.sum_le_sum fun q _ =>
            mul_le_mul_of_nonneg_left (hv_le q) (hnonneg p q)
      _ = (∑ q ∈ Finset.univ.erase p, J p q) * ‖v‖ := by rw [← Finset.sum_mul]
      _ ≤ η * ‖v‖ := mul_le_mul_of_nonneg_right hoff_sum (norm_nonneg v)
  have hdiag_abs : |(1 - J p p) * v p| ≤ η * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg h1mJ]
    exact mul_le_mul h1mJ_le (hv_le p) (abs_nonneg _) hη
  calc |(1 - J p p) * v p - ∑ q ∈ Finset.univ.erase p, J p q * v q|
      ≤ |(1 - J p p) * v p| + |∑ q ∈ Finset.univ.erase p, J p q * v q| := abs_sub _ _
    _ ≤ η * ‖v‖ + η * ‖v‖ := add_le_add hdiag_abs hsum_abs
    _ = 2 * η * ‖v‖ := by ring

/-- **Theorem 8 (Star-graph Newton / Banach inversion convergence):**
    Let `F : (Fin m → ℝ) → (Fin m → ℝ)` be the star-graph dressed-eigenvalue map and
    `target : Fin m → ℝ` the desired dressed frequencies. If on the closed `ℓ∞` ball
    `B = Metric.closedBall ε₀ r` (`r ≥ 0`) the residual map `G(x) = x - (F x - target)`
    is a contraction with constant `L ∈ [0, 1)` (following from `‖I - DF(x)‖_∞ ≤ 2η < 1`
    via `star_graph_id_sub_J_norm_le`) and the initial residual satisfies
    `‖F ε₀ - target‖ ≤ (1 - L) * r`, then:
    1. There exists a **unique** bare-energy vector `ε* ∈ B` such that `F ε* = target`;
    2. The modified-Newton iterates `ε_{k+1} = ε_k - (F ε_k - target)` stay in `B` and
       converge geometrically: `‖ε_k - ε*‖ ≤ L^k * r` for all `k : ℕ`. -/
theorem star_graph_newton_convergence {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (ε₀ target : Fin m → ℝ) {r L : ℝ}
    (hr : 0 ≤ r) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hinit : ‖F ε₀ - target‖ ≤ (1 - L) * r)
    (hcontr : ∀ x ∈ Metric.closedBall ε₀ r, ∀ y ∈ Metric.closedBall ε₀ r,
      ‖(x - y) - (F x - F y)‖ ≤ L * ‖x - y‖) :
    let G : (Fin m → ℝ) → (Fin m → ℝ) := fun x => x - (F x - target)
    ∃! ε_star, ε_star ∈ Metric.closedBall ε₀ r ∧ F ε_star = target ∧
      ∀ k : ℕ, (G^[k] ε₀) ∈ Metric.closedBall ε₀ r ∧ ‖G^[k] ε₀ - ε_star‖ ≤ L ^ k * r := by
  intro G
  -- Step 1: G maps the closed ball B = closedBall ε₀ r into itself.
  have hmaps : ∀ x ∈ Metric.closedBall ε₀ r, G x ∈ Metric.closedBall ε₀ r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    have hsplit : G x - ε₀ = ((x - ε₀) - (F x - F ε₀)) - (F ε₀ - target) := by
      simp only [G]; abel
    rw [hsplit]
    have h1 := hcontr x (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx)
      ε₀ (Metric.mem_closedBall_self hr)
    calc ‖((x - ε₀) - (F x - F ε₀)) - (F ε₀ - target)‖
        ≤ ‖(x - ε₀) - (F x - F ε₀)‖ + ‖F ε₀ - target‖ := norm_sub_le _ _
      _ ≤ L * ‖x - ε₀‖ + (1 - L) * r := add_le_add h1 hinit
      _ ≤ L * r + (1 - L) * r := by linarith [mul_le_mul_of_nonneg_left hx hL0]
      _ = r := by ring
  -- Step 2: Every iterate G^[k] ε₀ stays in B.
  have hiter_mem : ∀ k : ℕ, G^[k] ε₀ ∈ Metric.closedBall ε₀ r := by
    intro k
    induction k with
    | zero => exact Metric.mem_closedBall_self hr
    | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
  -- Step 3: Direct Banach fixed-point proof via Cauchy sequence `G^[k] ε₀` in the complete space `Fin m → ℝ`.
  have hstep : ∀ k : ℕ, dist (G^[k] ε₀) (G^[k + 1] ε₀) ≤ (1 - L) * r * L ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, Function.iterate_zero_apply, Function.iterate_one, pow_zero, mul_one,
        dist_eq_norm, G]
      have : ε₀ - (ε₀ - (F ε₀ - target)) = F ε₀ - target := by abel
      rw [this]; exact hinit
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dist_eq_norm]
      have hdiff : G (G^[k] ε₀) - G (G^[k + 1] ε₀) =
          (G^[k] ε₀ - G^[k + 1] ε₀) - (F (G^[k] ε₀) - F (G^[k + 1] ε₀)) := by
        simp only [G]; abel
      rw [hdiff]
      calc ‖(G^[k] ε₀ - G^[k + 1] ε₀) - (F (G^[k] ε₀) - F (G^[k + 1] ε₀))‖
          ≤ L * ‖G^[k] ε₀ - G^[k + 1] ε₀‖ := hcontr _ (hiter_mem k) _ (hiter_mem (k + 1))
        _ = L * dist (G^[k] ε₀) (G^[k + 1] ε₀) := by rw [dist_eq_norm]
        _ ≤ L * ((1 - L) * r * L ^ k) := mul_le_mul_of_nonneg_left ih hL0
        _ = (1 - L) * r * L ^ (k + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq (fun k => G^[k] ε₀) :=
    cauchySeq_of_le_geometric L ((1 - L) * r) hL1 hstep
  obtain ⟨y, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hyB : y ∈ Metric.closedBall ε₀ r :=
    Metric.isClosed_closedBall.mem_of_tendsto hy_lim (Filter.Eventually.of_forall hiter_mem)
  -- Continuity of G on B gives G y = y, hence F y = target.
  have hy_lim_shift : Filter.Tendsto (fun k => G (G^[k] ε₀)) Filter.atTop (nhds y) := by
    have h1 := hy_lim.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Function.iterate_succ_apply'] using h1
  have hGy_lim : Filter.Tendsto (fun k => G (G^[k] ε₀)) Filter.atTop (nhds (G y)) := by
    rw [Metric.tendsto_atTop] at hy_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hy_lim ε hε
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hdiff : G (G^[k] ε₀) - G y = (G^[k] ε₀ - y) - (F (G^[k] ε₀) - F y) := by
      simp only [G]; abel
    rw [hdiff]
    have h1 := hcontr _ (hiter_mem k) y hyB
    have h2 : ‖G^[k] ε₀ - y‖ < ε := by simpa [dist_eq_norm] using hN k hk
    have h3 : L * ‖G^[k] ε₀ - y‖ ≤ 1 * ‖G^[k] ε₀ - y‖ :=
      mul_le_mul_of_nonneg_right hL1.le (norm_nonneg _)
    linarith
  have hy_fp : G y = y := tendsto_nhds_unique hGy_lim hy_lim_shift
  have hFy : F y = target := by
    have h1 : G y = y := hy_fp
    simp only [G] at h1
    have h2 : F y - target = 0 := by
      have := sub_eq_zero.mpr h1.symm
      simpa using this
    exact sub_eq_zero.mp h2
  have hgeom : ∀ k : ℕ, ‖G^[k] ε₀ - y‖ ≤ L ^ k * r := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, one_mul]
      have hyB' := hyB
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hyB'
      exact hyB'
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc ‖G (G^[k] ε₀) - y‖
          = ‖G (G^[k] ε₀) - G y‖ := by rw [hy_fp]
        _ = ‖(G^[k] ε₀ - y) - (F (G^[k] ε₀) - F y)‖ := by simp only [G]; congr 1; abel
        _ ≤ L * ‖G^[k] ε₀ - y‖ := hcontr _ (hiter_mem k) y hyB
        _ ≤ L * (L ^ k * r) := mul_le_mul_of_nonneg_left ih hL0
        _ = L * L ^ k * r := by ring
  refine ⟨y, ⟨hyB, hFy, fun k => ⟨hiter_mem k, hgeom k⟩⟩, ?_⟩
  rintro z ⟨hzB, hzF, -⟩
  have hle : ‖z - y‖ ≤ L * ‖z - y‖ := by
    have h1 := hcontr z hzB y hyB
    rwa [hzF, hFy, sub_self, sub_zero] at h1
  have h0 : ‖z - y‖ = 0 := by nlinarith [norm_nonneg (z - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end StarGraphNewton

/-! ## Section 2: Multi-plateau gate-edge reflection bound (Theorem 7) -/

section MultiPlateauReflection

/-- **Single-step tight-binding reflection bound at `k₀ = π/2`:**
    For a 1D tight-binding chain with hopping `J > 0` and group velocity `v_g = 2 J` at
    `k₀ = π/2`, a step change `δV` in the on-site potential induces a transfer-matrix
    reflection amplitude `r = δV / (2 * J + √(4 J² - δV²))` satisfying
    `|r| ≤ |δV| / (2 * J)` whenever `|δV| ≤ 2 * J`. -/
theorem single_step_reflection_le {J δV : ℝ} (hJ : 0 < J) (hstep : |δV| ≤ 2 * J) :
    |δV / (2 * J + Real.sqrt (4 * J ^ 2 - δV ^ 2))| ≤ |δV| / (2 * J) := by
  have hsq : 0 ≤ 4 * J ^ 2 - δV ^ 2 := by
    have h1 : δV ^ 2 ≤ (2 * J) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hstep 2
    linarith
  have hden_ge : 2 * J ≤ 2 * J + Real.sqrt (4 * J ^ 2 - δV ^ 2) := by
    linarith [Real.sqrt_nonneg (4 * J ^ 2 - δV ^ 2)]
  have hden_pos : 0 < 2 * J + Real.sqrt (4 * J ^ 2 - δV ^ 2) := by linarith
  rw [abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg δV) (by positivity) hden_ge

/-- **Theorem 7 (Multi-plateau gate-edge reflection bound):**
    Across `M` piecewise-constant gate plateaus with on-site potentials `V : Fin (M + 1) → ℝ`
    satisfying `|V (j+1) - V j| ≤ 2 * J` at each interface `j`, the cumulative reflection
    amplitude `∑ j, |r_j|` is bounded by the total variation divided by the group velocity:
    `∑ j, |r_j| ≤ (∑ j, |V (j+1) - V j|) / (2 * J)`.
    In particular, when each step has height `≤ Δ_step`, total reflection is at most
    `M * Δ_step / (2 * J)`. -/
theorem multi_plateau_reflection_bound {M : ℕ} {J : ℝ} (hJ : 0 < J)
    (V : Fin (M + 1) → ℝ)
    (hsteps : ∀ j : Fin M, |V j.succ - V j.castSucc| ≤ 2 * J) :
    ∑ j : Fin M,
        |(V j.succ - V j.castSucc) /
          (2 * J + Real.sqrt (4 * J ^ 2 - (V j.succ - V j.castSucc) ^ 2))| ≤
      (∑ j : Fin M, |V j.succ - V j.castSucc|) / (2 * J) := by
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => single_step_reflection_le hJ (hsteps j)

end MultiPlateauReflection

/-! ## Section 3: End-to-end error budget assembly (Theorems 7 & 8) -/

section AssemblyBudgets

/-- **Theorem 7 (DQC1 assembled readout error budget):**
    If the exact impurity correlator `c_exact` differs from the ideal DQC1 normalized trace
    `τ_ideal` by the sum of four verified error sources—multi-plateau reflection `ε_refl`,
    wavepacket cubic dispersion `ε_disp`, off-resonant Basel leakage `ε_leak`, and
    2nd-order RWA/Schrieffer–Wolff gate error `ε_rwa`—then the DQC1 readout probability
    `(1 + Re c_exact) / 2` stays within `(ε_refl + ε_disp + ε_leak + ε_rwa) / 2` of
    `(1 + Re τ_ideal) / 2`. -/
theorem dqc1_assembled_readout_bound {c_exact τ_ideal : ℂ}
    {ε_refl ε_disp ε_leak ε_rwa : ℝ}
    (herr : ‖c_exact - τ_ideal‖ ≤ ε_refl + ε_disp + ε_leak + ε_rwa) :
    |(1 + c_exact.re) / 2 - (1 + τ_ideal.re) / 2| ≤
      (ε_refl + ε_disp + ε_leak + ε_rwa) / 2 := by
  have hre : |c_exact.re - τ_ideal.re| ≤ ‖c_exact - τ_ideal‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (c_exact - τ_ideal)
  have heq : (1 + c_exact.re) / 2 - (1 + τ_ideal.re) / 2 = (c_exact.re - τ_ideal.re) / 2 := by ring
  rw [heq, abs_div, abs_two]
  linarith

/-- **Theorem 8 (BQP assembled decision gap):**
    Combining the finite-`β` Gibbs fidelity error `ε_gibbs`, star-graph inversion error
    `ε_inv`, dynamical RWA/Krawtchouk gate error `ε_dyn`, and continuous Lorentzian bath
    truncation error `ε_bath`: whenever `ε_gibbs + ε_inv + ε_dyn + ε_bath ≤ 1/10`, any
    measured Green's function amplitude `A_meas` within that total error of the ideal
    circuit amplitude `A_ideal` (with `|A_ideal| ≥ 2/3` on YES instances and `|A_ideal| ≤ 1/3`
    on NO instances) maintains a strict `≥ 2/15` decision gap (`|A_meas| ≥ 17/30` vs
    `|A_meas| ≤ 13/30`). -/
theorem bqp_assembled_decision_gap {A_meas A_ideal : ℂ}
    {ε_gibbs ε_inv ε_dyn ε_bath : ℝ}
    (herr : ‖A_meas - A_ideal‖ ≤ ε_gibbs + ε_inv + ε_dyn + ε_bath)
    (htot : ε_gibbs + ε_inv + ε_dyn + ε_bath ≤ 1 / 10) :
    (2 / 3 ≤ ‖A_ideal‖ → 17 / 30 ≤ ‖A_meas‖) ∧
    (‖A_ideal‖ ≤ 1 / 3 → ‖A_meas‖ ≤ 13 / 30) := by
  have h1 : ‖A_meas - A_ideal‖ ≤ 1 / 10 := herr.trans htot
  constructor
  · intro hY
    have htri : ‖A_ideal‖ - ‖A_meas‖ ≤ ‖A_meas - A_ideal‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le A_ideal A_meas
    linarith
  · intro hN
    have htri : ‖A_meas‖ - ‖A_ideal‖ ≤ ‖A_meas - A_ideal‖ := norm_sub_norm_le A_meas A_ideal
    linarith

end AssemblyBudgets

end ImpurityComplexity
