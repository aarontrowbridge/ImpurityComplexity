# Complexity of Real-Time Quantum Impurity Dynamics

Paper, Lean 4 proofs and numerical tests, by Aaron Trowbridge.

- [`impurity_complexity.pdf`](impurity_complexity.pdf) and [`impurity_complexity.tex`](impurity_complexity.tex): the paper.
- [`ImpurityComplexity/`](ImpurityComplexity): the Lean 4 / Mathlib project. The appendix "Formal
  verification" of the paper says for every result what is verified and what is not.
- [`numerics/`](numerics): numerical tests, a small Julia package that reproduces Appendix B.

## Check the proofs

```bash
cd ImpurityComplexity
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean AuditHardness.lean
```

This needs [elan](https://github.com/leanprover/elan), which installs the right Lean version
(`v4.37.1`). The build takes about 30 minutes on 8 cores.

## Run the numerics

```bash
cd numerics
JOBS=3 julia --project=. run_all.jl
```

## License

The verification code in `ImpurityComplexity/` and `numerics/` is released under the BSD 3-Clause License with an explicit patent rights reservation, see [`LICENSE`](LICENSE). No express or implied patent license is granted; the text of the paper is not covered by this license.
