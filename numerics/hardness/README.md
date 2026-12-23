# Checks of the hardness constructions (Julia)

Zero-dependency exact-diagonalization checks (Julia standard library only: `LinearAlgebra`, `SparseArrays`, `Random`, `Printf`) for the lower bounds, Theorems 7 and 8.

```bash
julia dqc1_correlator_check.jl      # Theorem 7: clock and controlled rotation at β = 0
julia bqp_finite_beta_check.jl      # Theorem 8 and the Gibbs-state Lipschitz bound
julia bqp_sidon_check.jl            # Theorem 8 with O(1) orbitals
```

Each script runs standalone without additional packages.
