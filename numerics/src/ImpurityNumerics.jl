"""
Numerical tests for *Complexity of Real-Time Quantum Impurity Dynamics*.

All systems are small enough for exact diagonalization. The scripts in `scripts/` use the
functions below; `run_all.jl` runs them and writes the logs in `results/`.
"""
module ImpurityNumerics

using LinearAlgebra, Printf, Random, SparseArrays

export gauss_legendre, gauss_hermite, trapezoid, annihilator, expmv, impurity_hamiltonian
export Protocol, EQUILIBRIUM, exact_correlators, auxiliary_correlators
export thermal_kernel, BoxBath, box_kernel, graded_nodes, select_nodes, contour_norm, gaussian_rule
export PeierlsBand, bessel_j0, momentum_contour, peierls_errors
export TwoLevelModel, weighted_propagator_ratios, tail_ratios, truncation_errors
export FockSpace, fock_space, lowering, quanta, hybridization, quench_reference
export butterworth_poles, cascade, damped_correlators, coupling_error
export rational_density_errors, resolvent_ratios, ground_state_reference, orbital_weights
export static_and_dynamic_errors, continuation_errors, kernel_ranks, vacuum_identity_error

include("fermions.jl")
include("auxiliary.jl")
include("nodes.jl")
include("floquet.jl")
include("gapped_discrete.jl")
include("fock.jl")
include("damped_modes.jl")
include("ground_state.jl")
include("continuation.jl")
include("identities.jl")

end
