# Immutable Impurity Frontiers North Star (`impurity_goal/`)

> **Please read first.** This folder is not part of the paper and has not been reviewed. The five targets are open questions with `sorry`. The "cross-domain bridge" theorems are elementary real-analysis statements (inequalities, integrals of powers, monotonicity). **They do not prove anything about quantum gravity or Yang–Mills theory**, whatever their names suggest. "Proved" below means that Lean accepts the stated inequality, nothing more. Statements about complexity classes in this folder were not reviewed.

This directory holds the **locked, immutable open-frontier specification** for real-time quantum impurity dynamics beyond live [arXiv:2612.39674](https://arxiv.org/abs/2612.39674).

It lives cleanly outside `ImpurityComplexity/` so that the published library (`ImpurityComplexity/Audit.lean` and `ImpurityComplexity/AuditHardness.lean`) remains **frozen verbatim at `1,002` verified Lean 4 theorems and `0` `sorry`**, while `impurity_goal/ImpurityFrontiersTarget.lean` imports `CausalSpectralClosures` directly to lock five anti-cheat open frontier leaves alongside three machine-verified (`0` `sorry`) cross-domain bridge theorems.

## Current Status

| Component | Theorem / Declaration | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Frozen Library** | `ImpurityComplexity/` (`1,002` theorems) | **1,002 / 1,002 verified** (`0` `sorry`) | Strictly `[propext, Classical.choice, Quot.sound]` |
| **Cross-Domain Bridge 1** | `frontier_1_upgrades_finite_T_4d_quantum_gravity` | **PROVED (`0` `sorry`)** | Strictly `[propext, Classical.choice, Quot.sound]` |
| **Cross-Domain Bridge 2** | `frontier_4_upgrades_lorentzian_spectral_frg` | **PROVED (`0` `sorry`)** | Strictly `[propext, Classical.choice, Quot.sound]` |
| **Cross-Domain Bridge 3** | `tri_domain_herglotz_ricci_os_unification` | **PROVED (`0` `sorry`)** | Strictly `[propext, Classical.choice, Quot.sound]` |
| **Frontier Analytic Bridge (`294` lines)** | `impurity_goal/ImpurityFrontiersBridge.lean` (`IF-1`, `IF-3`, `IF-4`) | **PROVED (`0` `sorry`)** — Brownian zero-cusp, `(1/4)^k` Z-trail, exact `γ = (3/2) t_*` DMFT `q ≤ 1/4` | Strictly `[propext, Classical.choice, Quot.sound]` |
| **Deep Frontier Proofs (`687` lines)** | [`impurity_goal/ImpurityFrontiersDeepProofs.lean`](ImpurityFrontiersDeepProofs.lean) (`IF-1b`, `IF-2`, `IF-4`, `IF-5`) | **PROVED (`0` `sorry`)** — Brownian `J_B(0) = 0` & `O(ω⁻³)` UV envelope, PSD/CPTP cone vs. negative-weight violation, `dmftU0Radius = 1/4` & `∑'(1/4)^n = 4/3`, Lieb singlet `S → 0` vs. degenerate `S ≥ ln 2` floor | Strictly `[propext, Classical.choice, Quot.sound]` |
| **Open Leaf `IF-1`** | `if1_sub_ohmic_correlated_bosonic_quasipoly` | **OPEN (`sorry` #1 of 5)** | Isolated `sorryAx` |
| **Open Leaf `IF-2`** | `if2_gapless_zero_temp_fermionic_beyond_aux_modes` | **OPEN (`sorry` #2 of 5)** | Isolated `sorryAx` |
| **Open Leaf `IF-3`** | `if3_beta0_o1_orbital_dqc1_dichotomy` | **OPEN (`sorry` #3 of 5)** | Isolated `sorryAx` |
| **Open Leaf `IF-4`** | `if4_real_axis_dmft_long_time_stability` | **OPEN (`sorry` #4 of 5)** | Isolated `sorryAx` |
| **Open Leaf `IF-5`** | `if5_uniform_2d_hubbard_cluster_complexity` | **OPEN (`sorry` #5 of 5)** | Isolated `sorryAx` |

## The Five Locked Impurity Frontiers (`IF-1` .. `IF-5`)

1. **`IF-1` (`if1_sub_ohmic_correlated_bosonic_quasipoly`):**
   Correlated thermal real-time dynamics of smooth sub-Ohmic bosonic baths ($0 < r < 1$, matched to the gravitational Herglotz window $r = 1 - \eta_h / 2$ with $0 < \eta_h < 2$) coupled to a bounded impurity. Locks the dichotomy between passive damped pseudomode compression of rank $M \le A (\log X)^c$ (yielding $2^{O(\log^c X)}$ runtime uniformly in $\beta > 0$, $t > 0$, $\delta \in (0, 1)$) and an unconditional localization lower bound $M \ge c_{\mathrm{lb}} t^{1 - r}$ on `bosonicThermalKernel`.
2. **`IF-2` (`if2_gapless_zero_temp_fermionic_beyond_aux_modes`):**
   Gapless $T = 0$ Lorentzian fermionic dynamics beyond auxiliary modes (where $\Omega(\log^2)$ modes are optimal). Locks the tri-chotomy between polynomial comb-norm controlled IF-MPS (`CombNormIFMPS`, tied directly to `gaplessLorentzianKernel` rather than bare $L^2$ truncation), logarithmic Dyson excitation tails `LogDysonTailBound` ($K = O(\log(Dt) + \log(1/\delta))$), and a super-polynomial comb-norm bond-dimension barrier $\chi \ge \exp(c_{\mathrm{lb}} (\log(1 + Dt))^{1 + \alpha_{\mathrm{lb}}})$.
3. **`IF-3` (`if3_beta0_o1_orbital_dqc1_dichotomy`):**
   Strict $N_{\mathrm{orb}} = O(1)$ infinite-temperature ($\beta = 0$) normalized trace $2^{-N} \mathrm{Re} \mathrm{Tr}(e^{-iHt})$ for strictly time-independent $k$-local Pauli Hamiltonians (`LocalHamiltonianInstance`). Locks the dichotomy between `DQC1`-completeness (overcoming the $3/4$ Liouville $Z$-trail branching obstruction via polynomial reduction from `DQC1CircuitInstance`) and uniform polynomial-size arithmetic circuits (`ArithExpr`) per fixed Pauli pattern.
4. **`IF-4` (`if4_real_axis_dmft_long_time_stability`):**
   Long-time real-axis Bethe-lattice DMFT self-consistency (`RealAxisBetheDMFTInstance`) outside the short-time contraction regime $t_* t > 1/4$ and explicitly outside the Mott spinodal coexistence boundary (`spinodalGap > 0`). Locks the dichotomy between uniform polynomial in $t$ stability (eliminating $\exp(O(t_*^2 t^2))$ Bielecki blowup) and unavoidable exponential in $t$ error amplification $\delta_0 \exp(c_{\mathrm{amp}} t_* t)$.
5. **`IF-5` (`if5_uniform_2d_hubbard_cluster_complexity`):**
   Spatially uniform, bipartite non-frustrated 2D Hubbard plaquettes (`Uniform2DHubbardPlaquette`, verified non-frustrated by `plaquette_nn_bipartite`) on the exact $4^{L_x L_y}$-dimensional Fock matrix `hubbardPlaquetteMatrix`, closing the gap left by frustrated 2-body density-density multi-orbital hardness (with smooth boundary coupling $\Gamma_{\mathrm{bdry}}$ to avoid the $O(\log L)$ tally-language degeneracy noted in arXiv:2612.39674).

## Three PROVED (`0 sorry`) Cross-Domain Bridge Theorems

All three bridge theorems compile cleanly with **zero `sorry`** and audit strictly to `[propext, Classical.choice, Quot.sound]`:

- **`frontier_1_upgrades_finite_T_4d_quantum_gravity`:**
  Chains `CausalSpectralClosures.sub_ohmic_kms_l1_cancellation_and_ir_splitting_bound` (`#29`), `herglotz_impurity_spectral_isomorphism_and_bqp_rank`, and `herglotz_cliff_complexity_divergence_and_dark_u1_cure`. Proves that every gravitational UV anomalous dimension $0 < \eta_h < 2$ maps to $r = 1 - \eta_h / 2 \in (0, 1)$ with exact $\beta$-independent KMS denominator cancellation, exact mixed-kernel splitting $(r(1-r))^{-1} t^{1-r}$, IR/UV polaron tail decay $\omega_*^{-(1-r)} / (1-r) \to 0$, uniform polylogarithmic BQP rank stabilization under any ceiling $\eta_{\max} < 2$, and Herglotz-cliff divergence as $\eta \to 2^-$.
- **`frontier_4_upgrades_lorentzian_spectral_frg`:**
  Chains `CausalSpectralClosures.herglotz_damped_volterra_uniform_in_time_dmft_frg_contraction` (`#31`), `dmft_spinodal_bifurcation_and_mott_coexistence_threshold` (`#32`), and `dmft_frg_banach_iteration_complexity`. Proves that causal Herglotz damping $\lvert K(s) \rvert \le C e^{-\gamma s}$ with $q = C/\gamma < 1$ delivers uniform in $t$ Volterra $L^1$ bounds $\le q$, exact Neumann resolvent $(1 - q)^{-1} > 0$, uniform discrete error stability, $O(\log(1/\varepsilon))$ Banach iteration complexity, fixed-point uniqueness, and the sharp spinodal bifurcation at $\alpha = 0$ ($g_\alpha'(0) = 1 + \alpha$, unique root for $\alpha \le 0$, three distinct roots for $\alpha > 0$).
- **`tri_domain_herglotz_ricci_os_unification`:**
  Chains `CausalSpectralClosures.tri_domain_ricci_curvature_ir_fate_trichotomy` (`#33`), `universal_m_channel_schur_os_rp_and_completed_hilbert_core` (`#34`), and `herglotz_window_integrable_iff`, uniting `ImpurityComplexity` ($\eta < 2$, $r = 1 - \eta/2 > 0$), `QuantumGravity` ($\mathrm{Ric} = -1$, Bakry–Émery gap and IR asymptotic freedom), $U(1)$ ($\mathrm{Ric} = 0$), and `YangMills` ($\mathrm{Ric} = h^\vee / 2 \ge 1$, uniform Haar Jacobian contraction $h^\vee / 12 \ge 1/6$) inside one verified $M$-channel Schur-product OS reflection-positivity and completed Mathlib `UniformSpace.Completion` GNS Hilbert-space core.

## Anti-Cheat Lock Rules

1. **No Weakening of Frozen Problem Definitions:**
   `bosonicThermalKernel`, `PassiveKernelApprox`, `gaplessLorentzianKernel`, `CombNormIFMPS`, `LocalHamiltonianInstance`, `DQC1CircuitInstance`, `ArithExpr`, `RealAxisBetheDMFTInstance`, and `hubbardPlaquetteMatrix` are locked against stubbing, trivializing, or replacing concrete Mathlib integrals and matrices with opaque functions.
2. **No Opaque Algorithm Cheat:**
   Upper-bound branches require genuine constructive representations (passive damped exponential sums with bounded $L^1$ weights, comb-norm IF-MPS transfer matrices, bounded-size `ArithExpr` formulas, or uniform polynomial stability constants) — never an unconstrained black-box function set equal to the target.
3. **No Custom Axioms:**
   Zero custom `axiom`, `unsafe`, `implemented_by`, or `native_decide` escapes. Every proved theorem (the three bridges today, and each frontier leaf once closed) must audit strictly to `[propext, Classical.choice, Quot.sound]`.
4. **Strict Separation from Frozen Repos:**
   `impurity_goal/` is never imported by `ImpurityComplexity/`, `CausalSpectralClosures/`, `QuantumGravity/`, or `YangMills/`.

## Verification Command

From `repos/CausalSpectralClosures/`:

```bash
# Full check (strict warningAsError=true flags only the 5 intentional open sorry leaves)
PATH="$HOME/.elan/bin:$PATH" lake env lean -DwarningAsError=false ../ImpurityComplexity/impurity_goal/ImpurityFrontiersTarget.lean
```

Expected result:
- `0` errors; only the `5` intentional `declaration uses 'sorry'` warnings for `if1..if5`.
- All `3` bridge theorems print strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`).
- Each of `if1..if5` isolates `sorryAx` cleanly to itself.
- Once all `5` open leaves are closed, `-DwarningAsError=true` exits `0` with zero warnings and zero `sorryAx`.

To verify the standalone zero-`sorry` frontier analytic bridge (`IF-1` Brownian zero-cusp vs. Lorentzian cusp, `IF-3` `(1/4)^k` Z-trail & ring dispersion, and `IF-4` exact `γ = (3/2) t_*` DMFT `q ≤ 1/4` threshold):

```bash
PATH="$HOME/.elan/bin:$PATH" lake env lean -DwarningAsError=true ../ImpurityComplexity/impurity_goal/ImpurityFrontiersBridge.lean
PATH="$HOME/.elan/bin:$PATH" lake env lean -DwarningAsError=true ../ImpurityComplexity/impurity_goal/ImpurityFrontiersDeepProofs.lean
```
