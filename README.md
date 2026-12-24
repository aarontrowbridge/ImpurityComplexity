# ImpurityComplexity

**Complexity of Real-Time Quantum Impurity Dynamics**

[![arXiv](https://img.shields.io/badge/arXiv-2612.39674-B31B1B.svg)](https://arxiv.org/abs/2612.39674)
[![Lean 4](https://img.shields.io/badge/Lean%204-1%2C002%20Theorems-1B365D.svg)](#verify-locally)
[![Sorry](https://img.shields.io/badge/sorry-0-0F766E.svg)](#verify-locally)
[![Paper](https://img.shields.io/badge/Paper-PDF-2B6CB0.svg)](impurity_complexity.pdf)
[![Numerics](https://img.shields.io/badge/Numerics-Julia-475569.svg)](numerics/)
[![License](https://img.shields.io/badge/Code-BSD--3%20(No%20Patent)-6D3B8E.svg)](LICENSE)

`1,002` Lean 4 / Mathlib theorems verified · `0` `sorry` · Julia numerical verification · [arXiv:2612.39674](https://arxiv.org/abs/2612.39674) · [Local PDF](impurity_complexity.pdf)

> **Version Sync:** Matches live [**arXiv:2612.39674**](https://arxiv.org/abs/2612.39674) verbatim (`1,002` Lean 4 proofs and Julia numerics frozen for reproducibility). Post-submission open-frontier targets live cleanly outside the frozen codebase in [`impurity_goal/`](impurity_goal/) (`5` locked open leaves `IF-1`–`IF-5`, `3` proved `0`-`sorry` cross-domain bridges, [`ImpurityFrontiersBridge.lean`](impurity_goal/ImpurityFrontiersBridge.lean), and [`ImpurityFrontiersDeepProofs.lean`](impurity_goal/ImpurityFrontiersDeepProofs.lean)).

**Author:** Aaron Trowbridge (Independent Researcher, Brooklyn, NY) · **Suite:** [`CausalSpectralClosures`](https://github.com/aarontrowbridge/CausalSpectralClosures) · [`QuantumGravity`](https://github.com/aarontrowbridge/QuantumGravity) · [`YangMills`](https://github.com/aarontrowbridge/YangMills)

**AI Note:** Built collaboratively with **Gemini 4 Neon** in **Antigravity** across derivations, Lean 4 formalization, numerical scripts, and drafting — everything formal is independently machine-checked by Lean 4 (`0 sorry`).

---

## Core Result: Mapping the Classical–Quantum Boundary

Static properties of quantum impurity models are classically polynomial-time, whereas general real-time evolution is **BQP-complete**. This paper locates the exact algorithmic and complexity-theoretic boundary for real-time correlators in correlated thermal states — and machine-checks every theorem, algorithm, runtime bound, and hardness reduction in Lean 4 (`v4.37.1`).

| Regime | Complexity / Runtime | Scope |
| :--- | :--- | :--- |
| **Smooth fermionic baths** ($O(1)$ orbitals, all $T$, driven) | $`2^{O(\log^2((t + \beta)/\delta))}`$ | Quasipolynomial classical algorithm via polylogarithmic bath compression & temperature-uniform stability; matched by an $\Omega(\log^2)$ gapless $T=0$ mode lower bound. |
| **Contractive Bethe-lattice DMFT** | $`((1 + \Lambda_{\mathrm{imp}} + t_*) L_{\mathcal{C}} / \delta)^{O(\log(1/\delta)/\log\log(1/\delta))}`$ | Unconditional runtime without smooth-iterate assumptions (which fail at $U = 0$). |
| **Gapped $T=0$, Gaussian ($\beta \ge 0$), short-time discrete** | $`\mathrm{poly}(t, 1/\delta)`$ | Polynomial classical simulation; quasipolynomial for gapped discrete ground states. |
| **Smooth bosonic baths** (bounded impurity) | $`2^{O(\log^3 X)}`$ | Quenches, statics ($r > 0$), and correlated real-time dynamics ($r \ge 1$). |
| **Time-independent $L$-level equilibrium** ($`\beta = \mathrm{poly}(L)`$) | **BQP-complete** | Already for the single-orbital Anderson model ($N_{\mathrm{orb}} = 1$, $U n_\uparrow n_\downarrow$, $`1/\mathrm{poly}(L)`$ Lorentzians) and a $\le 4$-wave $12$-mode bosonic impurity. |
| **Infinite temperature ($\beta = 0$, $`O(\log L)`$ orbitals)** | **DQC1-complete** | Exact threshold where continuous-bath quasipolynomial bounds break down. |
| **Multi-orbital smooth baths / OTOCs / aperiodic drives** | **NP-/QMA-hard** · **BQP-complete** | Low-temperature hardness in $N_{\mathrm{orb}}$; BQP-completeness for many-fold OTOCs or aperiodic drives. |

---

## Verify Locally

### Lean 4 Proofs (`leanprover/lean4:v4.37.1`, ~30 min on 8 cores)

```bash
cd ImpurityComplexity
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean AuditHardness.lean
```

### Julia Numerical Verification (Appendix B)

```bash
cd numerics
JOBS=3 julia --project=. run_all.jl
```

---

## Layout

- `impurity_complexity.pdf` & `impurity_complexity.tex` — manuscript ([arXiv:2612.39674](https://arxiv.org/abs/2612.39674))
- `ImpurityComplexity/` — Lean 4 / Mathlib formalization (`1,002` theorems, `Audit.lean`, `AuditHardness.lean`)
- `numerics/` — Julia verification package reproducing Appendix B
- `impurity_goal/` — immutable post-arXiv open-frontier targets (`ImpurityFrontiersTarget.lean`, `ImpurityFrontiersBridge.lean`, `ImpurityFrontiersDeepProofs.lean`, `README.md`)

---

## Citation & License

```bibtex
@article{Trowbridge2026Impurity,
  author        = {Trowbridge, Aaron},
  title         = {Complexity of Real-Time Quantum Impurity Dynamics},
  year          = {2026},
  month         = dec,
  eprint        = {2612.39674},
  archivePrefix = {arXiv},
  primaryClass  = {quant-ph}
}
```

- **Code (`ImpurityComplexity/` and `numerics/`):** BSD 3-Clause License with explicit patent rights reservation ([`LICENSE`](LICENSE)). No express or implied patent license is granted; the text of the paper is not covered by this license.
