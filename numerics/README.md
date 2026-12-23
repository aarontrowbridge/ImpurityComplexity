# Numerical tests

A small Julia package that checks the identities and inequalities of the paper on systems small enough
for exact diagonalization. The results are those of Appendix B.

```bash
julia --project=. run_all.jl                  # everything, writes results/*.log
JOBS=3 julia --project=. run_all.jl           # three scripts at a time (about 2 minutes on an Apple M4)
julia --project=. scripts/auxiliary_bath.jl   # one script, prints to the terminal
julia --project=. -e 'using Pkg; Pkg.test()'  # quick tests, about 1 minute
```

It needs Julia 1.10 or later and only the standard library.

| Script | Checks | Paper |
|---|---|---|
| `vacuum_identity.jl` | the time-slice identity behind the auxiliary bath | Prop. 3 |
| `auxiliary_bath.jl` | the auxiliary bath is exact for a discrete bath; convergence in the number of complex nodes for a box bath, against the bound of Lemma 2 | Prop. 3, Lemmas 2 and 3, Table 2 |
| `driven_impurity.jl` | the same with a driven impurity and a complex time-dependent coupling | Prop. 3 |
| `driven_levels.jl` | the same with driven bath levels | Prop. 4 |
| `peierls_band.jl` | one complex-momentum contour for a Peierls-driven band at all times up to 3000 | Prop. 4(c) |
| `gaussian_bath.jl` | the shifted trapezoidal rule with O(log 1/ε) nodes at β = 0, and correlators from its nodes | Prop. 2 |
| `kernel_ranks.jl` | the rank of the bath kernel across a cut, with and without folding the contour | Section 3.3 |
| `gapped_discrete.jl` | weighted propagators, excitation tails and truncation errors for the ground state | Theorem 2, Lemmas 6–8 |
| `pseudomodes.jl` | the positive rational density; damped modes with an emission counter | Appendix A, Lemmas 8 and 9 |
| `correlated_ground_state.jl` | the resolvent polynomials, the orbitals of the ground state, and the full method | Theorem 4, Lemmas 11 and 12 |
| `static_continuation.jl` | continuation from static expectation values | Theorem 5 |

`src/` holds the shared code: `fermions.jl` (operators, quadrature, matrix exponentials), `auxiliary.jl`
(the auxiliary bath and exact diagonalization), `nodes.jl` (complex nodes), `floquet.jl`,
`gapped_discrete.jl`, `fock.jl` (spaces with few bath quanta), `damped_modes.jl`, `ground_state.jl`,
`continuation.jl` and `identities.jl`.

`hardness/` holds the checks for the lower bounds, Theorems 7 and 8.
