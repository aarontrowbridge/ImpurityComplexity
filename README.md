# ImpurityComplexity

**Complexity of Real-Time Quantum Impurity Dynamics**

[![arXiv](https://img.shields.io/badge/arXiv-2612.39674-B31B1B.svg)](https://arxiv.org/abs/2612.39674)
[![Lean 4](https://img.shields.io/badge/Lean%204-1%2C002%20Theorems-1B365D.svg)](#build-and-check)
[![Sorry](https://img.shields.io/badge/sorry-0-0F766E.svg)](#build-and-check)
[![Paper](https://img.shields.io/badge/Paper-PDF-2B6CB0.svg)](impurity_complexity.pdf)
[![Numerics](https://img.shields.io/badge/Numerics-Julia-475569.svg)](numerics/)
[![License](https://img.shields.io/badge/Code-BSD--3%20(No%20Patent)-6D3B8E.svg)](LICENSE)

The paper, its Lean 4 / Mathlib formalization, and a Julia package with numerical tests. [arXiv:2612.39674](https://arxiv.org/abs/2612.39674) · [local PDF](impurity_complexity.pdf). A preprint, **not peer reviewed**.

**Author:** Aaron Trowbridge (Independent Researcher, Brooklyn, NY).

**Use of language models:** derivations, Lean files, scripts and text were produced with Gemini (Google) and Claude (Anthropic).

## What the formalization does and does not say

- The library compiles without `sorry`, and its 1,002 audited theorems use only Lean's three standard axioms. **An axiom check does not show what a theorem assumes.** The appendix "Formal verification" of the paper states, result by result, what is verified and how.
- Complexity classes are not defined in Lean. Lean proves the quantitative statements from which the paper argues membership and hardness.
- The version here matches the arXiv version. It is kept as published.
- [`impurity_goal/`](impurity_goal/) is not part of the paper. It holds open questions written as Lean targets (with `sorry`) and some elementary lemmas. See the note at the top of its README.

---

## Main statements of the paper

Summary of what the paper claims; see the paper for hypotheses and proofs.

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

## Build and check

### Lean 4 Proofs (`leanprover/lean4:v4.37.1`, ~30 min on 8 cores)

```bash
cd ImpurityComplexity
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean AuditHardness.lean
```

### Numerical tests (Appendix B)

```bash
cd numerics
JOBS=3 julia --project=. run_all.jl
```

---

## Layout

- `impurity_complexity.pdf` & `impurity_complexity.tex` — manuscript ([arXiv:2612.39674](https://arxiv.org/abs/2612.39674))
- `ImpurityComplexity/` — Lean 4 / Mathlib formalization (`1,002` theorems, `Audit.lean`, `AuditHardness.lean`)
- `numerics/` — Julia package that reproduces Appendix B
- `impurity_goal/` — open questions as Lean targets, and elementary lemmas; not part of the paper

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

## Related repositories

[`CausalSpectralClosures`](https://github.com/aarontrowbridge/CausalSpectralClosures) (small Lean library), [`QuantumGravity`](https://github.com/aarontrowbridge/QuantumGravity) (an exploratory project on positivity and gravity), [`YangMills`](https://github.com/aarontrowbridge/YangMills) (an exploratory project around the mass gap; the problem is not solved there). The paper here does not depend on them.
