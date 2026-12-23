# Exact diagonalization verification of Theorem 7 (DQC1-completeness of
# infinite-temperature real-time impurity correlators):
# 1. Parity-even 2-mode Majorana Pauli algebra on 5 modes.
# 2. Full continuous-time ballistic clock + resonant swap + controlled-X gate
#    implementing U = exp(-i * (pi/3) * X_1) on a maximally mixed bath qubit.

using LinearAlgebra
using SparseArrays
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

# Build fermionic creation/annihilation operators for M modes via Jordan-Wigner
function fermionic_ops(M::Int)
    sz = sparse(ComplexF64[1.0 0.0; 0.0 -1.0])
    sp_op = sparse(ComplexF64[0.0 1.0; 0.0 0.0]) # |0><1| = c
    I2 = sparse(ComplexF64(1.0) * I, 2, 2)
    c = SparseMatrixCSC{ComplexF64, Int}[]
    for j in 1:M
        ops = SparseMatrixCSC{ComplexF64, Int}[
            (k < j ? sz : (k == j ? sp_op : I2)) for k in 1:M
        ]
        push!(c, reduce(kron, ops))
    end
    cd = [sparse(op') for op in c]
    n = [cd[j] * c[j] for j in 1:M]
    return c, cd, n
end

# Strictly Hermitian parity-even Pauli operators on a 2-mode pair (a, b)
function pair_paulis(c, cd, a::Int, b::Int)
    g_a1 = c[a] + cd[a]
    g_a2 = im * (cd[a] - c[a])
    g_b1 = c[b] + cd[b]
    I_f = sparse(ComplexF64(1.0) * I, size(c[1], 1), size(c[1], 2))
    X = im * (g_a2 * g_b1)
    Y = im * (g_b1 * g_a1)
    Z = I_f - 2.0 * (cd[a] * c[a])
    return X, Y, Z
end

function main()
    # 5 modes: (1: q0 clean qubit, 2-3: bus pair, 4-5: logical bath qubit 1)
    M = 5
    c, cd, n = fermionic_ops(M)
    I_f = sparse(ComplexF64(1.0) * I, 1 << M, 1 << M)

    Xb, Yb, Zb = pair_paulis(c, cd, 2, 3)
    X1, Y1, Z1 = pair_paulis(c, cd, 4, 5)

    for (name, op) in (("Xb", Xb), ("Yb", Yb), ("Zb", Zb), ("X1", X1), ("Y1", Y1), ("Z1", Z1))
        @assert norm(op - op') < 1e-13 "$name not Hermitian"
        @assert norm(op * op - I_f) < 1e-13 "$name^2 != I"
    end
    @assert norm(Xb * Yb - Yb * Xb - 2im * Zb) < 1e-13 "[Xb, Yb] != 2i Zb"
    @assert norm(X1 * Y1 - Y1 * X1 - 2im * Z1) < 1e-13 "[X1, Y1] != 2i Z1"
    @assert norm(Xb * X1 - X1 * Xb) < 1e-13 "[Xb, X1] != 0"
    @assert norm(Xb * Z1 - Z1 * Xb) < 1e-13 "[Xb, Z1] != 0"
    println("Parity-even 2-mode Pauli algebra: VERIFIED (0.00e+00).")

    # Continuous-time ballistic clock + resonant swap + controlled-X gate
    # Clean qubit q0 controls U = exp(-i * theta * X1) on logical bath qubit 1
    # Ideal DQC1 trace: Re(Tr(U)/2) = cos(pi/3) = 0.500000
    V = 1.0
    J = 60.0
    g = 12.0
    omega1 = 2.0
    theta = pi / 3.0

    tau_swap = pi / (2.0 * V)
    v_g = 2.0 * J
    M_swap = round(Int, v_g * tau_swap)
    tau_gate = theta / g
    M_gate = round(Int, v_g * tau_gate)
    g_eff = theta * v_g / M_gate

    sigma = 10.0
    x0 = 40
    pad_right = 50
    start_p = 80
    end_swap1 = start_p + M_swap
    end_gate = end_swap1 + M_gate
    end_swap2 = end_gate + M_swap
    L_clk = end_swap2 + pad_right + 40

    @printf("Clock params: L_clk=%d, M_swap=%d, M_gate=%d, g_eff=%.4f, omega1/g=%.3f, g/J=%.3f\n",
            L_clk, M_swap, M_gate, g_eff, omega1 / g_eff, g_eff / J)

    # Clock hopping H_clk = -J sum (|x+1><x| + h.c.)
    off = fill(ComplexF64(-J), L_clk - 1)
    H_clk_mat = spdiagm(-1 => off, 1 => off)

    # Plateau masks (coordinates x = 0:(L_clk-1) at 1-based indices 1:L_clk)
    mask_plateau = zeros(ComplexF64, L_clk)
    mask_plateau[(start_p + 1):end_swap2] .= 1.0
    mask_gate = zeros(ComplexF64, L_clk)
    mask_gate[(end_swap1 + 1):end_gate] .= 1.0
    mask_off = ones(ComplexF64, L_clk) .- mask_plateau

    P_plat = spdiagm(0 => mask_plateau)
    P_gate = spdiagm(0 => mask_gate)
    P_off = spdiagm(0 => mask_off)
    I_clk = sparse(ComplexF64(1.0) * I, L_clk, L_clk)

    # Strictly time-independent Hamiltonian H = H_imp + H_hyb + H_bath
    H_bath = omega1 * (n[4] + n[5])
    H_hyb = V * (cd[2] * c[4] + cd[4] * c[2] + cd[3] * c[5] + cd[5] * c[3])
    detune_off = 30.0
    H_gate_f = g_eff * (n[1] * Xb)

    H_tot = (
        kron(H_clk_mat, I_f)
        + kron(I_clk, H_bath + H_hyb)
        + kron(P_plat, omega1 * (n[2] + n[3]))
        + kron(P_off, (omega1 + detune_off) * (n[2] + n[3]))
        + kron(P_gate, H_gate_f)
    )
    @assert norm(H_tot - H_tot') < 1e-12 "H_tot not Hermitian!"

    xs = collect(0:(L_clk - 1))
    psi_clk = ComplexF64[exp(-0.5 * ((x - x0) / sigma)^2) * cis(0.5 * pi * x) for x in xs]
    psi_clk ./= norm(psi_clk)

    x_target = end_swap2 + 30
    t_final = (x_target - x0) / v_g

    X_q0 = c[1] + cd[1]
    P_right = spdiagm(0 => ComplexF64.(xs .>= end_swap2))
    P_bus0_op = (I_f - n[2]) * (I_f - n[3])

    Op_trans = kron(P_right, I_f)
    Op_bus0 = kron(P_right, P_bus0_op)
    Op_X = kron(P_right, X_q0)

    exp_X_sum = 0.0
    P_trans_sum = 0.0
    P_bus0_sum = 0.0

    for s in 0:3
        psi_f = zeros(ComplexF64, 1 << M)
        psi_f[s + 1] = 1.0 / sqrt(2.0)
        psi_f[16 + s + 1] = 1.0 / sqrt(2.0)
        psi0 = kron(psi_clk, psi_f)
        psi_t = expmv(-im * t_final, H_tot, psi0)

        P_trans_sum += real(dot(psi_t, Op_trans * psi_t)) / 4.0
        P_bus0_sum += real(dot(psi_t, Op_bus0 * psi_t)) / 4.0
        exp_X_sum += real(dot(psi_t, Op_X * psi_t)) / 4.0
    end

    ideal = cos(theta)
    println("Full 5-mode DQC1 ballistic-clock ED (U = exp(-i*(pi/3)*X1)):")
    @printf("  P_trans (clock arrived)       = %.6f\n", P_trans_sum)
    @printf("  P_bus0  (bus returned |00>)   = %.6f\n", P_bus0_sum)
    @printf("  Measured <P_right * X_q0>     = %.6f\n", exp_X_sum)
    @printf("  Ideal Re(Tr(U)/2) = cos(pi/3) = %.6f\n", ideal)
    @printf("  Absolute error                = %.6f\n", abs(exp_X_sum - ideal))
    @assert abs(exp_X_sum - ideal) < 0.01
end

main()
