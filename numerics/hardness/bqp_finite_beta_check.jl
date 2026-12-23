# Numerical verification of Theorem 8 (finite-beta equilibrium BQP-completeness)
# and Lemma 14 (unconditional Gibbs-state Lipschitz bound):
# 1. ||rho_beta(H0 + W) - rho_beta(H0)||_1 <= 2 beta ||W||_infty on random
#    non-commuting Hermitian matrices.
# 2. Exact parked-site ground state & thermal preparation (dense ED, dim = 400).
# 3. Full continuous-time ballistic-clock uncomputation U = V^dag Z_1 V with
#    V = exp(-i (theta/2) X_1) on a clean bath qubit |00>.

using LinearAlgebra
using SparseArrays
using Random
using Printf

function expmv(α::ComplexF64, H::AbstractMatrix{ComplexF64}, v0::Vector{ComplexF64})
    nrm = abs(α) * opnorm(H, 1)
    s = max(1, ceil(Int, nrm / 2.0))
    dt = α / s
    v = copy(v0)
    term = similar(v)
    tmp = similar(v)
    for _ in 1:s
        copyto!(term, v)
        nv = norm(v)
        for k in 1:40
            mul!(tmp, H, term)
            @. term = (dt / k) * tmp
            @. v += term
            if norm(term) <= 1e-15 * nv
                break
            end
        end
    end
    return v
end

function fermionic_ops(n_modes::Int)
    dim = 1 << n_modes
    ops = Matrix{ComplexF64}[]
    for j in 0:(n_modes - 1)
        c = zeros(ComplexF64, dim, dim)
        for s in 0:(dim - 1)
            if ((s >> j) & 1) == 1
                parity = count_ones(s & ((1 << j) - 1))
                c[(s ⊻ (1 << j)) + 1, s + 1] = isodd(parity) ? -1.0 : 1.0
            end
        end
        push!(ops, c)
    end
    return ops
end

function gibbs_state(H::Matrix{ComplexF64}, beta::Float64)
    F = eigen(Hermitian(H))
    shift = F.values[1]
    w = exp.(-beta .* (F.values .- shift))
    w ./= sum(w)
    return F.vectors * Diagonal(w) * F.vectors'
end

trace_norm(M::AbstractMatrix) = sum(svdvals(Matrix(M)))

function verify_gibbs_lipschitz_bound()
    rng = MersenneTwister(42)
    max_ratio = 0.0
    for dim in (4, 8, 16)
        for beta in (0.05, 0.3, 1.5, 4.0)
            A = randn(rng, dim, dim) .+ im .* randn(rng, dim, dim)
            H0 = 0.5 .* (A .+ A')
            B = randn(rng, dim, dim) .+ im .* randn(rng, dim, dim)
            W = 0.05 .* (B .+ B')
            lhs = trace_norm(gibbs_state(H0 + W, beta) - gibbs_state(H0, beta))
            rhs = 2.0 * beta * opnorm(W, 2)
            max_ratio = max(max_ratio, lhs / rhs)
            @assert lhs <= rhs + 1e-12
        end
    end
    println("=== Part 1: Unconditional Gibbs-State Lipschitz Bound ===")
    @printf("  max (||rho(H0+W)-rho(H0)||_1 / (2 beta ||W||)) = %.4f <= 1.0\n", max_ratio)
end

function build_pair_paulis(c_a::Matrix{ComplexF64}, c_b::Matrix{ComplexF64})
    ga1 = c_a + c_a'
    ga2 = im * (c_a' - c_a)
    gb1 = c_b + c_b'
    I_f = Matrix{ComplexF64}(I, size(c_a, 1), size(c_a, 2))
    X = im * (ga2 * gb1)
    Y = im * (gb1 * ga1)
    Z = I_f - 2.0 * (c_a' * c_a)
    return X, Y, Z
end

function verify_parked_ground_state_thermal()
    ops = fermionic_ops(4) # ba, bb, ca, cb
    ba, bb, ca, cb = ops
    nb = ba' * ba + bb' * bb
    nc = ca' * ca + cb' * cb
    I_f = Matrix{ComplexF64}(I, 16, 16)

    V = 1.0
    dw = 50.0
    J = 150.0
    E_park = -3.0 * J
    L_clk = 24
    n_sites = L_clk + 1 # site 1 is x_park; sites 2..n_sites are the clock chain

    H_clk_mat = zeros(ComplexF64, n_sites, n_sites)
    H_clk_mat[1, 1] = E_park
    for x in 2:(n_sites - 1)
        H_clk_mat[x, x + 1] = -J
        H_clk_mat[x + 1, x] = -J
    end

    P_park = zeros(ComplexF64, n_sites, n_sites)
    P_park[1, 1] = 1.0
    I_sites = Matrix{ComplexF64}(I, n_sites, n_sites)
    P_chain = I_sites - P_park

    H_imp = kron(H_clk_mat, I_f) + kron(P_park, J * nb) + kron(P_chain, dw * nb)
    H_bath = kron(I_sites, dw * nc)
    H_hyb_f = V * (ba' * ca + bb' * cb + ca' * ba + cb' * bb)
    H_hyb = kron(I_sites, H_hyb_f)
    H_full = H_imp + H_bath + H_hyb

    gs = zeros(ComplexF64, n_sites * 16)
    gs[1] = 1.0

    hyb_gs_norm = norm(H_hyb * gs)
    eig_err = norm(H_full * gs - E_park * gs)

    delta = 1e-3
    beta = log(2.0 / delta) / dw
    rho = gibbs_state(H_full, beta)
    rho_gs = gs * gs'
    td_exact = trace_norm(rho - rho_gs)
    holder_bound = 2.0 * beta * opnorm(H_hyb, 2) + 2.0 * delta

    println("\n=== Part 2: Parked Ground State & Finite-beta Thermal Preparation ===")
    @printf("  ||H_hyb |gs>||               = %.3e\n", hyb_gs_norm)
    @printf("  ||H |gs> - E_park |gs>||     = %.3e\n", eig_err)
    @printf("  ||rho_beta(H) - |gs><gs|||_1 = %.3e  (bound <= %.3e)\n", td_exact, holder_bound)
    @assert hyb_gs_norm == 0.0
    @assert eig_err == 0.0
    @assert td_exact <= holder_bound
end

function verify_ballistic_uncomputation_correlator()
    ops = fermionic_ops(4) # ba, bb, ca, cb
    ba, bb, ca, cb = ops
    nb = sparse(ba' * ba + bb' * bb)
    nc = sparse(ca' * ca + cb' * cb)
    I_f = sparse(ComplexF64(1.0) * I, 16, 16)
    X_b_d, _, Z_b_d = build_pair_paulis(ba, bb)
    X_b = sparse(X_b_d)
    Z_b = sparse(Z_b_d)

    V_hyb = 1.0
    J = 200.0
    g = 25.0
    omega1 = 0.2
    E_park = -3.0 * J

    M_swap = round(Int, pi * J / V_hyb)
    sigma0 = 10.0
    x0 = 50
    pad_right = 120

    H_hyb_f = sparse(V_hyb * (ba' * ca + bb' * cb + ca' * ba + cb' * bb))

    println("\n=== Part 3: Full Ballistic-Clock Uncomputation (Finite-beta BQP Correlator) ===")
    for theta in (pi / 3.0, 2.0 * pi / 3.0)
        M_V = round(Int, 2.0 * J * (0.5 * theta) / g)
        M_Z = round(Int, 2.0 * J * (0.5 * pi) / g)

        s_in_0 = x0 + 40
        s_in_1 = s_in_0 + M_swap
        s_v_1 = s_in_1 + M_V
        s_z_1 = s_v_1 + M_Z
        s_vd_1 = s_z_1 + M_V
        s_out_1 = s_vd_1 + M_swap
        L_clk = s_out_1 + pad_right
        n_sites = L_clk + 1 # site 1 = x_park; sites 2..n_sites = chain

        diag_clk = zeros(ComplexF64, n_sites)
        diag_clk[1] = E_park
        off_clk = ComplexF64[x == 1 ? 0.0 : -J for x in 1:(n_sites - 1)]
        H_clk = spdiagm(0 => diag_clk, -1 => off_clk, 1 => off_clk)
        I_sites = sparse(ComplexF64(1.0) * I, n_sites, n_sites)

        H = kron(H_clk, I_f) + kron(I_sites, omega1 * nc) + kron(I_sites, H_hyb_f)

        diag_park = zeros(ComplexF64, n_sites)
        diag_park[1] = 1.0
        diag_plat = zeros(ComplexF64, n_sites)
        diag_plat[(2 + s_in_0):(1 + s_out_1)] .= 1.0
        diag_off = ones(ComplexF64, n_sites) .- diag_park .- diag_plat

        H = (
            H
            + kron(spdiagm(0 => diag_park), J * nb)
            + kron(spdiagm(0 => diag_plat), omega1 * nb)
            + kron(spdiagm(0 => diag_off), (omega1 + 25.0) * nb)
        )

        diag_V = zeros(ComplexF64, n_sites)
        diag_V[(2 + s_in_1):(1 + s_v_1)] .= 1.0
        diag_Z = zeros(ComplexF64, n_sites)
        diag_Z[(2 + s_v_1):(1 + s_z_1)] .= 1.0
        diag_Vd = zeros(ComplexF64, n_sites)
        diag_Vd[(2 + s_z_1):(1 + s_vd_1)] .= 1.0

        H = (
            H
            + kron(spdiagm(0 => diag_V), g * X_b)
            + kron(spdiagm(0 => diag_Z), -g * Z_b)
            + kron(spdiagm(0 => diag_Vd), -g * X_b)
        )

        xs = collect(0:(L_clk - 1))
        psi_clk = ComplexF64[exp(-0.5 * ((x - x0) / sigma0)^2) * cis(0.5 * pi * x) for x in xs]
        psi_clk ./= norm(psi_clk)

        psi0 = zeros(ComplexF64, n_sites * 16)
        for idx in 0:(L_clk - 1)
            psi0[(1 + idx) * 16 + 1] = psi_clk[idx + 1]
        end

        x_out = s_out_1 + 50
        t_final = (x_out - x0) / (2.0 * J)

        psi_t = expmv(-im * t_final, H, psi0)

        off_free = fill(ComplexF64(-J), L_clk - 1)
        H_free_clk = spdiagm(-1 => off_free, 1 => off_free)
        psi_out_clk = expmv(-im * t_final, H_free_clk, psi_clk)

        bra_out = zeros(ComplexF64, n_sites * 16)
        for idx in 0:(L_clk - 1)
            bra_out[(1 + idx) * 16 + 1] = psi_out_clk[idx + 1]
        end

        amp_corr = -im * dot(bra_out, psi_t)
        exact_val = cos(theta)
        probs_00 = sum(abs2, @view psi_t[17:16:end])
        @printf("  theta=%.2f*pi | exact cos(theta)=%+.4f | Re(e^{-iE_park t} C_AB)=%+.4f | err=%.3e | P(00_b,00_bath)=%.4f\n",
                theta / pi, exact_val, real(amp_corr), abs(amp_corr - exact_val), probs_00)
        @assert abs(amp_corr - exact_val) < 0.05
    end
end

verify_gibbs_lipschitz_bound()
verify_parked_ground_state_thermal()
verify_ballistic_uncomputation_correlator()
println("\nAll Theorem 8 finite-beta BQP checks passed.")
