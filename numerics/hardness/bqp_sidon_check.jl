# Exact-diagonalization verification of the 7-orbital (14-mode) 4-bank
# off-diagonal CZ BQP impurity gadget (Theorem 8 / Section 7.2):
#   - Part 0:  Reproduces the old 2-bank diagonal CZ spectator-leakage bug on T
#              vs. the fixed 4-bank off-diagonal CZ (A×B <-> C×D).
#   - Part 1:  All 6 circuit 1-qubit gates (H, T, T†, XFER A->B, A->C, B->D)
#              x all 4 idle spectator banks (A, B, C, D) = 24 tests
#              (full 4x4 active ⊗ spectator block checked against I_sp ⊗ U).
#   - Part 1b: Init (h1 -> A0) and Un-init (A0 -> h1, A1 -> h1')
#              x all 5 idle spectator locations (d0 reservoir, A, B, C, D) = 10 tests.
#   - Part 2:  Both 4-bank off-diagonal CZ directions (A×B->C×D, C×D->A×B)
#              x all 4 idle spectator banks (A, B, C, D) = 8 tests
#              (full 8x8 active ⊗ spectator block checked against I_sp ⊗ CZ).
#   - Part 3:  Full symmetrized Krawtchouk Fermi-sea Green's function cascades:
#              (3a) 3-step Init -> H -> Un-init with filled reservoir spectator h2
#              (3b) 3-step XFER(A->B) -> T† -> XFER(B->A) with idle Bank-A spectator.
#
# Uses only Julia standard libraries (LinearAlgebra, Printf).

using LinearAlgebra
using Printf

function build_basis(n_modes::Int, n_part::Int)
    states = Int[]
    function rec(start_m::Int, rem::Int, acc::Int)
        if rem == 0
            push!(states, acc)
            return
        end
        for m in start_m:(n_modes - rem)
            rec(m + 1, rem - 1, acc | (1 << m))
        end
    end
    rec(0, n_part, 0)
    idx = Dict{Int, Int}()
    for (i, s) in enumerate(states)
        idx[s] = i
    end
    return states, idx
end

@inline function apply_cdag_c(state::Int, create_m::Int, annihilate_m::Int)
    if ((state >> annihilate_m) & 1) == 0
        return -1, 0.0
    end
    mask_a = (1 << annihilate_m) - 1
    sign_a = isodd(count_ones(state & mask_a)) ? -1.0 : 1.0
    s1 = state ⊻ (1 << annihilate_m)
    if ((s1 >> create_m) & 1) != 0
        return -1, 0.0
    end
    mask_c = (1 << create_m) - 1
    sign_c = isodd(count_ones(s1 & mask_c)) ? -1.0 : 1.0
    return s1 | (1 << create_m), sign_a * sign_c
end

function add_2body!(H::Matrix{ComplexF64}, states::Vector{Int}, idx::Dict{Int, Int},
                    coeff::ComplexF64, c1::Int, a1::Int, c2::Int, a2::Int)
    abs(coeff) == 0.0 && return
    for (col, s) in enumerate(states)
        s1, sgn1 = apply_cdag_c(s, c2, a2)
        s1 < 0 && continue
        s2, sgn2 = apply_cdag_c(s1, c1, a1)
        s2 < 0 && continue
        H[idx[s2], col] += coeff * sgn1 * sgn2
    end
end

function add_3body!(H::Matrix{ComplexF64}, states::Vector{Int}, idx::Dict{Int, Int},
                    coeff::ComplexF64, c1::Int, a1::Int, c2::Int, a2::Int, c3::Int, a3::Int)
    abs(coeff) == 0.0 && return
    for (col, s) in enumerate(states)
        s1, sgn1 = apply_cdag_c(s, c3, a3)
        s1 < 0 && continue
        s2, sgn2 = apply_cdag_c(s1, c2, a2)
        s2 < 0 && continue
        s3, sgn3 = apply_cdag_c(s2, c1, a1)
        s3 < 0 && continue
        H[idx[s3], col] += coeff * sgn1 * sgn2 * sgn3
    end
end

function build_H_diag(eps::Vector{Float64}, states::Vector{Int})
    n = length(states)
    H = zeros(ComplexF64, n, n)
    for (i, s) in enumerate(states)
        e = 0.0
        for (k, val) in enumerate(eps)
            if ((s >> (k - 1)) & 1) != 0
                e += val
            end
        end
        H[i, i] = e
    end
    return H
end

function effective_block_from_exact_H(H::Matrix{ComplexF64}, idx::Dict{Int, Int},
                                      left_states::Vector{Int}, right_states::Vector{Int},
                                      E_res::Float64)
    sub_idx = [idx[s] for s in vcat(left_states, right_states)]
    F = eigen(Hermitian(H))
    order = sortperm(abs.(F.values .- E_res))[1:length(sub_idx)]
    V = F.vectors[:, order]
    P = V[sub_idx, :]
    S = svd(P)
    U_polar = S.U * S.Vt
    H_eff = U_polar * Diagonal(F.values[order] .- E_res) * U_polar'
    nL = length(left_states)
    block = H_eff[(nL + 1):end, 1:nL]
    return block, maximum(abs.(diag(H_eff))), minimum(S.S)
end

function add_full_bulk_terms(states::Vector{Int}, idx::Dict{Int, Int},
                             bank_modes::Dict{String, Vector{Tuple{Int, Int}}},
                             clk_even::Int, clk_odd::Int, U2::Float64, U_CZ::Float64;
                             res_d0::Vector{Int}=Int[], res_d0p::Vector{Int}=Int[])
    n = length(states)
    H = zeros(ComplexF64, n, n)
    A_list = bank_modes["A"]
    B_list = bank_modes["B"]
    C_list = bank_modes["C"]
    D_list = bank_modes["D"]

    # O_init: d1^\dagger d0 + d0^\dagger d1 + d2^\dagger d0' + d0'^\dagger d2
    for h_m in res_d0
        for (a0, _) in A_list
            add_2body!(H, states, idx, ComplexF64(U2), clk_odd, clk_even, a0, h_m)
            add_2body!(H, states, idx, ComplexF64(U2), clk_odd, clk_even, h_m, a0)
        end
    end
    for hp_m in res_d0p
        for (_, a1) in A_list
            add_2body!(H, states, idx, ComplexF64(U2), clk_odd, clk_even, a1, hp_m)
            add_2body!(H, states, idx, ComplexF64(U2), clk_odd, clk_even, hp_m, a1)
        end
    end

    # O_H on Bank A (d1, d2)
    cH = ComplexF64(U2 / sqrt(2.0))
    for (a0, a1) in A_list, (a0p, a1p) in A_list
        add_2body!(H, states, idx, +cH, clk_odd, clk_even, a0p, a0)
        add_2body!(H, states, idx, -cH, clk_odd, clk_even, a1p, a1)
        add_2body!(H, states, idx, +cH, clk_odd, clk_even, a0p, a1)
        add_2body!(H, states, idx, +cH, clk_odd, clk_even, a1p, a0)
    end

    # O_T on Bank B (d3, d4)
    cT1 = ComplexF64(U2 * exp(im * pi / 4))
    for (b0, b1) in B_list, (b0p, b1p) in B_list
        add_2body!(H, states, idx, ComplexF64(U2), clk_odd, clk_even, b0p, b0)
        add_2body!(H, states, idx, cT1, clk_odd, clk_even, b1p, b1)
    end

    # O_xf: A<->B, A<->C, B<->D
    for (src_list, dst_list) in [(A_list, B_list), (B_list, A_list),
                                 (A_list, C_list), (C_list, A_list),
                                 (B_list, D_list), (D_list, B_list)]
        for (s0, s1) in src_list, (d0, d1) in dst_list
            add_2body!(H, states, idx, ComplexF64(U2), clk_odd, clk_even, d0, s0)
            add_2body!(H, states, idx, ComplexF64(U2), clk_odd, clk_even, d1, s1)
        end
    end

    # O_CZ: A x B -> C x D
    for (a0, a1) in A_list, (b0, b1) in B_list, (c0, c1) in C_list, (d0, d1) in D_list
        add_3body!(H, states, idx, ComplexF64(+U_CZ), clk_odd, clk_even, c0, a0, d0, b0)
        add_3body!(H, states, idx, ComplexF64(+U_CZ), clk_odd, clk_even, c0, a0, d1, b1)
        add_3body!(H, states, idx, ComplexF64(+U_CZ), clk_odd, clk_even, c1, a1, d0, b0)
        add_3body!(H, states, idx, ComplexF64(-U_CZ), clk_odd, clk_even, c1, a1, d1, b1)
    end

    return H + H'
end

function apply_cdag_vec(vec::Vector{ComplexF64}, st_in::Vector{Int},
                        ix_out::Dict{Int, Int}, m_create::Int)
    out = zeros(ComplexF64, length(ix_out))
    mask = (1 << m_create) - 1
    for (i, amp) in enumerate(vec)
        abs(amp) == 0.0 && continue
        s = st_in[i]
        ((s >> m_create) & 1) != 0 && continue
        sgn = isodd(count_ones(s & mask)) ? -1.0 : 1.0
        out[ix_out[s | (1 << m_create)]] += amp * sgn
    end
    return out
end

# ============================================================================
# PART 0: Old 2-bank diagonal CZ bug vs. New 4-bank off-diagonal CZ
# ============================================================================
function run_part0()
    println("="^76)
    println("PART 0: Old 2-bank diagonal CZ bug vs. New 4-bank off-diagonal CZ")
    println("="^76)
    U_T = 5e-5
    U_CZ = 5e-4
    target_full = kron(Matrix{ComplexF64}(I, 2, 2), Diagonal(ComplexF64[1.0, exp(im * pi / 4)]))

    eps_old = [11.0, 11.0, 29.0, 29.0, 53.0, 53.0, 100.0, 82.0]
    states, idx = build_basis(8, 3)
    H_off = zeros(ComplexF64, length(states), length(states))
    for b_in in [(0, 1), (2, 3)], b_out in [(0, 1), (2, 3)]
        add_2body!(H_off, states, idx, ComplexF64(U_T), 7, 6, b_out[1], b_in[1])
        add_2body!(H_off, states, idx, ComplexF64(U_T * exp(im * pi / 4)), 7, 6, b_out[2], b_in[2])
        for (a_m, b_i, b_o, sgn) in [
            (4, b_in[1], b_out[1], +1.0), (4, b_in[2], b_out[2], +1.0),
            (5, b_in[1], b_out[1], +1.0), (5, b_in[2], b_out[2], -1.0),
        ]
            add_3body!(H_off, states, idx, ComplexF64(sgn * U_CZ), 7, 6, a_m, a_m, b_o, b_i)
        end
    end
    H_old = build_H_diag(eps_old, states) + H_off + H_off'

    E_res = 11.0 + 53.0 + 100.0
    left = [(1 << 0) | (1 << 4) | (1 << 6), (1 << 1) | (1 << 4) | (1 << 6),
            (1 << 0) | (1 << 5) | (1 << 6), (1 << 1) | (1 << 5) | (1 << 6)]
    right = [(1 << 2) | (1 << 4) | (1 << 7), (1 << 3) | (1 << 4) | (1 << 7),
             (1 << 2) | (1 << 5) | (1 << 7), (1 << 3) | (1 << 5) | (1 << 7)]
    blk_old, _, _ = effective_block_from_exact_H(H_old, idx, left, right, E_res)
    err_old = norm(blk_old / U_T - target_full)
    @printf("  OLD 2-bank diagonal CZ  | ||H_eff/U_T - (I_A ⊗ T_B)|| = %.4e\n", err_old)

    eps_new = vcat(eps_old, [89.0, 89.0, 149.0, 149.0])
    states_n, idx_n = build_basis(12, 3)
    bank_modes = Dict("A" => [(4, 5)], "B" => [(0, 1), (2, 3)],
                      "C" => [(8, 9)], "D" => [(10, 11)])
    H_off_n = add_full_bulk_terms(states_n, idx_n, bank_modes, 6, 7, U_T, U_CZ)
    H_new = build_H_diag(eps_new, states_n) + H_off_n
    blk_new, _, _ = effective_block_from_exact_H(H_new, idx_n, left, right, E_res)
    err_new = norm(blk_new / U_T - target_full)
    @printf("  NEW 4-bank off-diag CZ  | ||H_eff/U_T - (I_A ⊗ T_B)|| = %.4e\n", err_new)
    @assert err_old > 1.0 && err_new < 1e-4
end

# ============================================================================
# PART 1: All 6 circuit 1-qubit gates x all 4 spectator banks = 24 tests
# ============================================================================
function run_part1()
    println("\n" * "="^76)
    println("PART 1: All 6 circuit 1-qubit gates x all 4 spectator banks (24 tests)")
    println("="^76)
    U2 = 5e-5
    U_CZ = 5e-4
    H_mat = ComplexF64[1 1; 1 -1] / sqrt(2.0)
    T_mat = ComplexF64[1 0; 0 exp(im * pi / 4)]
    Tdag_mat = ComplexF64[1 0; 0 exp(-im * pi / 4)]
    I2 = Matrix{ComplexF64}(I, 2, 2)

    gate_specs = [
        ("H (even->odd)",    "A", "A", "e->o", H_mat),
        ("T (even->odd)",    "B", "B", "e->o", T_mat),
        ("T† (odd->even)",   "B", "B", "o->e", Tdag_mat),
        ("XFER A->B (e->o)", "A", "B", "e->o", I2),
        ("XFER A->C (e->o)", "A", "C", "e->o", I2),
        ("XFER B->D (e->o)", "B", "D", "e->o", I2),
    ]
    max_err_all = 0.0
    for (gname, src_bank, dst_bank, direction, target_U) in gate_specs
        target_full = kron(I2, target_U)
        row_errs = Float64[]
        for spec_bank in ["A", "B", "C", "D"]
            bank_modes = Dict("A" => Tuple{Int,Int}[], "B" => Tuple{Int,Int}[],
                              "C" => Tuple{Int,Int}[], "D" => Tuple{Int,Int}[])
            eps = Float64[]
            m = 0
            act_in = (m, m + 1); push!(bank_modes[src_bank], act_in); E_in = 11.0; append!(eps, [E_in, E_in]); m += 2
            act_out = (m, m + 1); push!(bank_modes[dst_bank], act_out); E_out = 29.0; append!(eps, [E_out, E_out]); m += 2
            spec_pair = (m, m + 1); push!(bank_modes[spec_bank], spec_pair); E_spec = 53.0; append!(eps, [E_spec, E_spec]); m += 2
            dummy_Es = [89.0, 149.0, 233.0, 359.0]
            di = 1
            for b in ["A", "B", "C", "D"]
                if isempty(bank_modes[b])
                    push!(bank_modes[b], (m, m + 1))
                    append!(eps, [dummy_Es[di], dummy_Es[di]])
                    di += 1; m += 2
                end
            end
            clk_even, clk_odd = m, m + 1
            if direction == "e->o"
                E_clk_even = 100.0; E_clk_odd = E_clk_even + E_in - E_out
                clk_in, clk_out = clk_even, clk_odd
            else
                E_clk_odd = 100.0; E_clk_even = E_clk_odd + E_in - E_out
                clk_in, clk_out = clk_odd, clk_even
            end
            append!(eps, [E_clk_even, E_clk_odd])
            states, idx = build_basis(m + 2, 3)
            H_off = add_full_bulk_terms(states, idx, bank_modes, clk_even, clk_odd, U2, U_CZ)
            H = build_H_diag(eps, states) + H_off
            E_res = E_in + E_spec + (direction == "e->o" ? E_clk_even : E_clk_odd)
            left = [(1 << act_in[1]) | (1 << spec_pair[1]) | (1 << clk_in),
                    (1 << act_in[2]) | (1 << spec_pair[1]) | (1 << clk_in),
                    (1 << act_in[1]) | (1 << spec_pair[2]) | (1 << clk_in),
                    (1 << act_in[2]) | (1 << spec_pair[2]) | (1 << clk_in)]
            right = [(1 << act_out[1]) | (1 << spec_pair[1]) | (1 << clk_out),
                     (1 << act_out[2]) | (1 << spec_pair[1]) | (1 << clk_out),
                     (1 << act_out[1]) | (1 << spec_pair[2]) | (1 << clk_out),
                     (1 << act_out[2]) | (1 << spec_pair[2]) | (1 << clk_out)]
            blk, _, _ = effective_block_from_exact_H(H, idx, left, right, E_res)
            err = norm(blk / U2 - target_full)
            push!(row_errs, err)
            max_err_all = max(max_err_all, err)
        end
        @printf("  %-18s | spec A: %.2e | B: %.2e | C: %.2e | D: %.2e\n",
                gname, row_errs[1], row_errs[2], row_errs[3], row_errs[4])
    end
    @printf("  => Part 1 max error (24 tests): %.3e\n", max_err_all)
    @assert max_err_all < 1e-4
end

# ============================================================================
# PART 1b: Init & Un-init x all 5 idle spectator locations (d0, A, B, C, D)
# ============================================================================
function run_part1b()
    println("\n" * "="^76)
    println("PART 1b: Init & Un-init x all 5 idle spectator locations (d0, A, B, C, D)")
    println("="^76)
    U2 = 5e-5
    U_CZ = 5e-4
    max_err_all = 0.0
    for step_name in ["Init (h1->A0)", "Un-init (A->h1/h1')"]
        row_errs = Float64[]
        for spec_loc in ["d0", "A", "B", "C", "D"]
            bank_modes = Dict("A" => [(2, 3)], "B" => Tuple{Int,Int}[],
                              "C" => Tuple{Int,Int}[], "D" => Tuple{Int,Int}[])
            res_d0 = [0]
            res_d0p = [1]
            eps = [-13.0, +19.0, +29.0, +29.0]
            m = 4
            if spec_loc == "d0"
                spec_modes = [m]
                push!(res_d0, m)
                E_spec = -37.0
                push!(eps, E_spec)
                m += 1
            else
                spec_modes = [m, m + 1]
                push!(bank_modes[spec_loc], (m, m + 1))
                E_spec = 53.0
                append!(eps, [E_spec, E_spec])
                m += 2
            end
            dummy_Es = [89.0, 149.0, 233.0]
            di = 1
            for b in ["B", "C", "D"]
                if isempty(bank_modes[b])
                    push!(bank_modes[b], (m, m + 1))
                    append!(eps, [dummy_Es[di], dummy_Es[di]])
                    di += 1; m += 2
                end
            end
            clk_even = m
            clk_odd0 = m + 1
            E_clk_even = 200.0
            if startswith(step_name, "Init")
                E_clk_odd0 = E_clk_even + (-13.0) - 29.0
                append!(eps, [E_clk_even, E_clk_odd0])
                states, idx = build_basis(m + 2, 3)
                H_off = add_full_bulk_terms(states, idx, bank_modes, clk_even, clk_odd0, U2, U_CZ;
                                            res_d0=res_d0, res_d0p=res_d0p)
                H = build_H_diag(eps, states) + H_off
                E_res = -13.0 + E_spec + E_clk_even
                left = [(1 << 0) | (1 << sp) | (1 << clk_even) for sp in spec_modes]
                right = Int[]
                for sp in spec_modes
                    push!(right, (1 << 2) | (1 << sp) | (1 << clk_odd0))
                    push!(right, (1 << 3) | (1 << sp) | (1 << clk_odd0))
                end
                target = zeros(ComplexF64, 2 * length(spec_modes), length(spec_modes))
                for j in 1:length(spec_modes)
                    target[2j - 1, j] = 1.0
                end
            else
                clk_odd1 = m + 2
                E_clk_odd0 = E_clk_even + 29.0 - (-13.0)
                E_clk_odd1 = E_clk_even + 29.0 - (+19.0)
                append!(eps, [E_clk_even, E_clk_odd0, E_clk_odd1])
                states, idx = build_basis(m + 3, 3)
                H_off1 = add_full_bulk_terms(states, idx, bank_modes, clk_even, clk_odd0, U2, U_CZ;
                                             res_d0=res_d0, res_d0p=res_d0p)
                H_off2 = add_full_bulk_terms(states, idx, bank_modes, clk_even, clk_odd1, U2, U_CZ;
                                             res_d0=res_d0, res_d0p=res_d0p)
                H = build_H_diag(eps, states) + H_off1 + H_off2
                E_res = 29.0 + E_spec + E_clk_even
                left = Int[]
                right = Int[]
                for sp in spec_modes
                    push!(left, (1 << 2) | (1 << sp) | (1 << clk_even))
                    push!(left, (1 << 3) | (1 << sp) | (1 << clk_even))
                    push!(right, (1 << 0) | (1 << sp) | (1 << clk_odd0))
                    push!(right, (1 << 1) | (1 << sp) | (1 << clk_odd1))
                end
                target = Matrix{ComplexF64}(I, 2 * length(spec_modes), 2 * length(spec_modes))
            end
            blk, _, _ = effective_block_from_exact_H(H, idx, left, right, E_res)
            err = norm(blk / U2 - target)
            push!(row_errs, err)
            max_err_all = max(max_err_all, err)
        end
        @printf("  %-20s | d0: %.2e | A: %.2e | B: %.2e | C: %.2e | D: %.2e\n",
                step_name, row_errs[1], row_errs[2], row_errs[3], row_errs[4], row_errs[5])
    end
    @printf("  => Part 1b max error (10 Init/Un-init tests): %.3e\n", max_err_all)
    @assert max_err_all < 1e-4
end

# ============================================================================
# PART 2: 4-bank off-diagonal CZ (both directions) x all 4 spectator banks
# ============================================================================
function run_part2()
    println("\n" * "="^76)
    println("PART 2: 4-bank off-diagonal CZ (both directions) x all 4 spectator banks (8 tests)")
    println("="^76)
    U2 = 5e-5
    U_CZ = 5e-4
    target_full = kron(Matrix{ComplexF64}(I, 2, 2), Diagonal(ComplexF64[1.0, 1.0, 1.0, -1.0]))
    max_err_all = 0.0
    for (dirname, direction) in [("CZ A×B->C×D (e->o)", "e->o"), ("CZ C×D->A×B (o->e)", "o->e")]
        row_errs = Float64[]
        for spec_bank in ["A", "B", "C", "D"]
            bank_modes = Dict("A" => [(0, 1)], "B" => [(2, 3)],
                              "C" => [(4, 5)], "D" => [(6, 7)])
            push!(bank_modes[spec_bank], (8, 9))
            E_A, E_B, E_C, E_D, E_sp = 11.0, 29.0, 47.0, 73.0, 131.0
            E_clk_even = 200.0
            E_clk_odd = E_clk_even + (E_A + E_B) - (E_C + E_D)
            eps = [E_A, E_A, E_B, E_B, E_C, E_C, E_D, E_D, E_sp, E_sp, E_clk_even, E_clk_odd]
            states, idx = build_basis(12, 4)
            H_off = add_full_bulk_terms(states, idx, bank_modes, 10, 11, U2, U_CZ)
            H = build_H_diag(eps, states) + H_off
            E_res = E_A + E_B + E_sp + E_clk_even
            ab_states, cd_states = Int[], Int[]
            for sp_m in (8, 9)
                for a_m in (0, 1), b_m in (2, 3)
                    push!(ab_states, (1 << a_m) | (1 << b_m) | (1 << sp_m) | (1 << 10))
                end
                for c_m in (4, 5), d_m in (6, 7)
                    push!(cd_states, (1 << c_m) | (1 << d_m) | (1 << sp_m) | (1 << 11))
                end
            end
            left, right = (direction == "e->o") ? (ab_states, cd_states) : (cd_states, ab_states)
            blk, _, _ = effective_block_from_exact_H(H, idx, left, right, E_res)
            err = norm(blk / U_CZ - target_full)
            push!(row_errs, err)
            max_err_all = max(max_err_all, err)
        end
        @printf("  %-18s | spec A: %.2e | B: %.2e | C: %.2e | D: %.2e\n",
                dirname, row_errs[1], row_errs[2], row_errs[3], row_errs[4])
    end
    @printf("  => Part 2 max error (8 CZ tests): %.3e\n", max_err_all)
    @assert max_err_all < 1e-4
end

# ============================================================================
# PART 3: Full symmetrized Krawtchouk Fermi-sea Green's function cascades
# ============================================================================
function run_part3()
    println("\n" * "="^76)
    println("PART 3: Full symmetrized Krawtchouk Green's function cascades")
    println("="^76)
    U = 1e-4
    w3 = [sqrt((r + 1) * (3 - r)) / 2.0 for r in 0:2]
    lam3 = [1.0]
    for r in 1:3
        push!(lam3, w3[r] / lam3[end])
    end

    # 3a: 3-step Init -> H -> Un-init from equilibrium Fermi sea |h1, h2>
    E_h1, E_h1p, E_A1, E_A2, E_h2 = -13.0, +17.0, +23.0, +41.0, -37.0
    E_a0 = 100.0
    E_a1 = E_a0 + E_h1 - E_A1
    E_a2 = E_a1 + E_A1 - E_A2
    E_dout = E_a2 + E_A2 - E_h1
    E_a31 = E_a2 + E_A2 - E_h1p
    eps3 = [E_h1, E_h1p, E_A1, E_A1, E_A2, E_A2, E_h2, E_a0, E_a1, E_a2, E_dout, E_a31]

    function build_H_3a(n_part::Int)
        st, ix = build_basis(12, n_part)
        H = build_H_diag(eps3, st)
        H_off = zeros(ComplexF64, length(st), length(st))
        A_pairs = [(2, 3), (4, 5)]
        for (c_hi, c_lo, wt) in [(8, 7, lam3[1] * lam3[2] * U), (10, 9, lam3[3] * lam3[4] * U)]
            for (a0, a1) in A_pairs
                for h_m in (0, 6)
                    add_2body!(H_off, st, ix, ComplexF64(wt), c_hi, c_lo, a0, h_m)
                    add_2body!(H_off, st, ix, ComplexF64(wt), c_hi, c_lo, h_m, a0)
                end
                add_2body!(H_off, st, ix, ComplexF64(wt), c_hi, c_lo, a1, 1)
                add_2body!(H_off, st, ix, ComplexF64(wt), c_hi, c_lo, 1, a1)
            end
        end
        for (clk6, l6) in [(8, lam3[2]), (11, lam3[4])]
            wt = l6 * lam3[3] * U
            for (a0, a1) in A_pairs
                for h_m in (0, 6)
                    add_2body!(H_off, st, ix, ComplexF64(wt), clk6, 9, a0, h_m)
                    add_2body!(H_off, st, ix, ComplexF64(wt), clk6, 9, h_m, a0)
                end
                add_2body!(H_off, st, ix, ComplexF64(wt), clk6, 9, a1, 1)
                add_2body!(H_off, st, ix, ComplexF64(wt), clk6, 9, 1, a1)
            end
            cH = ComplexF64(wt / sqrt(2.0))
            for (a0, a1) in A_pairs, (a0p, a1p) in A_pairs
                add_2body!(H_off, st, ix, +cH, clk6, 9, a0p, a0)
                add_2body!(H_off, st, ix, -cH, clk6, 9, a1p, a1)
                add_2body!(H_off, st, ix, +cH, clk6, 9, a0p, a1)
                add_2body!(H_off, st, ix, +cH, clk6, 9, a1p, a0)
            end
        end
        return H + H_off + H_off', st, ix
    end

    H2, st2, ix2 = build_H_3a(2)
    F2 = eigen(Hermitian(H2))
    E_gs, gs2 = F2.values[1], F2.vectors[:, 1]
    fs_fid = abs2(gs2[ix2[(1 << 0) | (1 << 6)]])

    H3, st3, ix3 = build_H_3a(3)
    psi_in = apply_cdag_vec(gs2, st2, ix3, 7)
    psi_out = apply_cdag_vec(gs2, st2, ix3, 10)
    F3 = eigen(Hermitian(H3))
    t_star = pi / U
    G_val = dot(F3.vectors' * psi_out,
                exp.(-im .* (F3.values .- E_gs) .* t_star) .* (F3.vectors' * psi_in))
    err_3a = abs(abs(G_val) - 1.0 / sqrt(2.0))
    @printf("  3a. 3-step Init -> H -> Un-init (with filled reservoir spectator h2):\n")
    @printf("      |<FS|GS>|^2 = %.12f, |G^>_{out,in}(t*)| = %.8f (err = %.3e)\n",
            fs_fid, abs(G_val), err_3a)
    @assert err_3a < 1e-4

    # 3b: 3-step XFER(A->B) -> T† -> XFER(B->A) with idle Bank-A spectator
    E_A1, E_B1, E_B2, E_A2, E_sp = 11.0, 29.0, 53.0, 89.0, 149.0
    E_a0 = 300.0
    E_a1 = E_a0 + E_A1 - E_B1
    E_a2 = E_a1 + E_B1 - E_B2
    E_a3 = E_a2 + E_B2 - E_A2
    eps_t = [E_A1, E_A1, E_B1, E_B1, E_B2, E_B2, E_A2, E_A2, E_sp, E_sp, E_a0, E_a1, E_a2, E_a3]
    st_t, ix_t = build_basis(14, 3)
    H_t = build_H_diag(eps_t, st_t)
    H_off_t = zeros(ComplexF64, length(st_t), length(st_t))
    A_list = [(0, 1), (6, 7), (8, 9)]
    B_list = [(2, 3), (4, 5)]

    c0 = ComplexF64(lam3[1] * lam3[2] * U)
    for (a0, a1) in A_list, (b0, b1) in B_list
        add_2body!(H_off_t, st_t, ix_t, c0, 11, 10, b0, a0)
        add_2body!(H_off_t, st_t, ix_t, c0, 11, 10, b1, a1)
        add_2body!(H_off_t, st_t, ix_t, c0, 11, 10, a0, b0)
        add_2body!(H_off_t, st_t, ix_t, c0, 11, 10, a1, b1)
    end
    wt1 = lam3[2] * lam3[3] * U
    cH = ComplexF64(wt1 / sqrt(2.0))
    for (a0, a1) in A_list, (a0p, a1p) in A_list
        add_2body!(H_off_t, st_t, ix_t, +cH, 11, 12, a0p, a0)
        add_2body!(H_off_t, st_t, ix_t, -cH, 11, 12, a1p, a1)
        add_2body!(H_off_t, st_t, ix_t, +cH, 11, 12, a0p, a1)
        add_2body!(H_off_t, st_t, ix_t, +cH, 11, 12, a1p, a0)
    end
    for (b0, b1) in B_list, (b0p, b1p) in B_list
        add_2body!(H_off_t, st_t, ix_t, ComplexF64(wt1), 11, 12, b0p, b0)
        add_2body!(H_off_t, st_t, ix_t, ComplexF64(wt1 * exp(im * pi / 4)), 11, 12, b1p, b1)
    end
    for (a0, a1) in A_list, (b0, b1) in B_list
        add_2body!(H_off_t, st_t, ix_t, ComplexF64(wt1), 11, 12, b0, a0)
        add_2body!(H_off_t, st_t, ix_t, ComplexF64(wt1), 11, 12, b1, a1)
        add_2body!(H_off_t, st_t, ix_t, ComplexF64(wt1), 11, 12, a0, b0)
        add_2body!(H_off_t, st_t, ix_t, ComplexF64(wt1), 11, 12, a1, b1)
    end
    c2 = ComplexF64(lam3[3] * lam3[4] * U)
    for (a0, a1) in A_list, (b0, b1) in B_list
        add_2body!(H_off_t, st_t, ix_t, c2, 13, 12, b0, a0)
        add_2body!(H_off_t, st_t, ix_t, c2, 13, 12, b1, a1)
        add_2body!(H_off_t, st_t, ix_t, c2, 13, 12, a0, b0)
        add_2body!(H_off_t, st_t, ix_t, c2, 13, 12, a1, b1)
    end

    H_t = H_t + H_off_t + H_off_t'
    Ft = eigen(Hermitian(H_t))
    E_tot_t = E_A1 + E_sp + E_a0
    in_st = [(1 << 0) | (1 << 8) | (1 << 10), (1 << 1) | (1 << 8) | (1 << 10),
             (1 << 0) | (1 << 9) | (1 << 10), (1 << 1) | (1 << 9) | (1 << 10)]
    out_st = [(1 << 6) | (1 << 8) | (1 << 13), (1 << 7) | (1 << 8) | (1 << 13),
              (1 << 6) | (1 << 9) | (1 << 13), (1 << 7) | (1 << 9) | (1 << 13)]
    phases = exp.(-im .* (Ft.values .- E_tot_t) .* t_star)
    V_in = Ft.vectors[[ix_t[s] for s in in_st], :]
    V_out = Ft.vectors[[ix_t[s] for s in out_st], :]
    M_trans = (V_out .* transpose(phases)) * V_in'
    target_t = ((-im)^3) * kron(Matrix{ComplexF64}(I, 2, 2), Diagonal(ComplexF64[1.0, exp(-im * pi / 4)]))
    err_3b = norm(M_trans - target_t)
    @printf("  3b. 3-step XFER(A->B) -> T† -> XFER(B->A) (with idle Bank-A spectator):\n")
    @printf("      ||U_cascade(t*) - (-i)^3 (I_sp ⊗ T†)|| = %.3e\n", err_3b)
    @assert err_3b < 1e-4
end

run_part0()
run_part1()
run_part1b()
run_part2()
run_part3()
println("\nALL 44 EXACT-DIAGONALIZATION CHECKS PASSED (< 1e-4)!")
