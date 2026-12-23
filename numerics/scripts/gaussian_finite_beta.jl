# Finite-temperature Gaussian bath (Proposition 2, β > 0): pole-corrected shifted trapezoidal rule
# and interacting two-level impurity benchmark with Matsubara pole modes.
using ImpurityNumerics, Printf, LinearAlgebra

function round_down_cos(x::Float64)
    if x <= π / 2
        return x
    end
    N = floor(Int, (x + π / 2) / (2π))
    return min(x, 2π * N + π / 2)
end

function nearest_cos(y::Float64)
    if y <= π / 2
        return y
    end
    N = floor(Int, (y + π / 2) / (2π))
    if y <= 2π * N + π / 2
        return y
    elseif y <= 2π * N + π
        return 2π * N + π / 2
    else
        return 2π * N + 3π / 2
    end
end

function gaussian_finite_beta_rule(β::Float64, ε::Float64; Γ0::Float64 = 1.0, W::Float64 = 1.0)
    βt = β * W
    L = log(1 / ε)
    α_t = sqrt(3L / 32)
    α = round_down_cos(βt * α_t) / βt
    h = 2π * α / L
    ν_opt = π / h
    ν_s = nearest_cos(βt * ν_opt) / βt
    M0 = ceil(Int, sqrt(L + α^2) / h)

    ω_trap = ComplexF64[(m * h - im * α) * W for m in -M0:M0]
    W_trap = ComplexF64[(Γ0 * W * h / π) * exp(-(m * h - im * α)^2) for m in -M0:M0]

    ν_pole = Float64[]
    c_pole = ComplexF64[]
    j = 0
    while true
        ν = (2j + 1) * π / βt
        ν >= ν_s && break
        if ν < α
            cj = (2im * Γ0 * W / βt) * exp(ν^2) / (1 - exp(-2π * (α - ν) / h))
        else
            cj = -(2im * Γ0 * W / βt) * exp(ν^2) / (exp(2π * (ν - α) / h) - 1)
        end
        push!(ν_pole, ν * W)
        push!(c_pole, cj)
        j += 1
    end
    return ω_trap, W_trap, ν_pole, c_pole
end

function eval_approx_J(ω_trap, W_trap, ν_pole, c_pole, β::Float64, s::Float64, u::Float64)
    val = 0.0 + 0.0im
    for (ω, W_m) in zip(ω_trap, W_trap)
        val += W_m * (exp(u * ω) / (1 + exp(β * ω))) * exp(-im * ω * s)
    end
    for (ν, c_j) in zip(ν_pole, c_pole)
        val += c_j * exp(-im * u * ν) * exp(-ν * s)
    end
    return val
end

function exact_J_quad(β::Float64, s::Float64, u::Float64; Γ0::Float64 = 1.0, W::Float64 = 1.0)
    # High-accuracy composite trapezoidal rule on [-10W, 10W] along real axis
    N = 4000
    R = 10.0 * W
    dx = 2R / N
    acc = 0.0 + 0.0im
    for k in 0:N
        ω = -R + k * dx
        w = (k == 0 || k == N) ? 0.5 * dx : dx
        # numerically stable g_u(ω) = exp(u ω)/(1 + exp(β ω))
        if β * ω > 0
            gu = exp((u - β) * ω) / (1 + exp(-β * ω))
        else
            gu = exp(u * ω) / (1 + exp(β * ω))
        end
        acc += w * (Γ0 / π) * exp(-(ω / W)^2) * gu * exp(-im * ω * s)
    end
    return acc
end

println("Pole-corrected shifted trapezoidal rule for Gaussian bath Γ(ω) = exp(-ω²/W²), Γ0=1, W=1")
println("  βW        ε      M_trap  M_pole  M_tot   max_{s,u} err   err / (2ε)   bound 3.27L+1.17βW√L+4")
for (β, ε) in [(1.0, 1e-2), (1.0, 1e-6), (1.0, 1e-10),
               (5.0, 1e-2), (5.0, 1e-6), (5.0, 1e-10),
               (10.0, 1e-6), (10.0, 1e-10), (50.0, 1e-6), (50.0, 1e-10)]
    ω_trap, W_trap, ν_pole, c_pole = gaussian_finite_beta_rule(β, ε)
    s_grid = [0.0, 0.25, 1.0, 3.0, 8.0]
    u_grid = [0.0, 0.25 * β, 0.5 * β, 0.75 * β, β]
    max_err = 0.0
    for s in s_grid, u in u_grid
        ref = exact_J_quad(β, s, u)
        app = eval_approx_J(ω_trap, W_trap, ν_pole, c_pole, β, s, u)
        max_err = max(max_err, abs(ref - app))
    end
    L = log(1 / ε)
    bnd = 3.27 * L + 1.17 * β * sqrt(L) + 4
    @printf("%5.1f   %.1e    %3d     %3d    %3d     %.3e       %.4f         %6.1f\n",
        β, ε, length(ω_trap), length(ν_pole), length(ω_trap) + length(ν_pole),
        max_err, max_err / (2ε), bnd)
end

# Pole-mode auxiliary-bath check at β = 3.0 against 9-mode Gauss-Hermite ED
# (same two-level impurity as Appendix C: U=2, hopping 0.4, energies -0.7, -0.21, Γ0=0.3, W=1)
let β = 3.0, Γ0 = 0.3, W = 1.0, times = 0.0:0.5:3.0
    x, w = gauss_hermite(9)
    reference = exact_correlators(W .* x, Γ0 * W / π .* w, β, 0.0, times)
    println("\nInteracting two-level impurity at β = 3.0, Γ0 = 0.3, W = 1.0, t ≤ 3.0 (vs 9 Gauss-Hermite modes):")
    println("  M_trap  M_pole  M_tot   err <d(t)d†>   err <n(t)n>")
    for (M0, α_val) in [(1, 0.55), (2, 0.55)]
        # Use pole-corrected rule with fixed small M0 for direct ED comparison:
        # shift α = 0.55, h = 0.9, crossing first Matsubara pole ν_0 = π/3 ≈ 1.047? Use α = 1.3 > π/3 (crosses ν_0!)
        α = 1.35
        h = 1.25 / (M0 == 1 ? 1.0 : 1.35)
        ω_t = ComplexF64[m * h - im * α for m in -M0:M0]
        W_t = ComplexF64[(Γ0 * W * h / π) * exp(-(m * h - im * α)^2) for m in -M0:M0]
        ν0 = π / β
        c0 = (2im * Γ0 * W / β) * exp(ν0^2) / (1 - exp(-2π * (α - ν0) / h))
        # Realize Matsubara pole mode via the exact pole limit ω_δ = -i ν0 + δ, W_δ = -c0 * β * δ (δ = 1e-7)
        δp = 1e-7
        nodes = vcat(ω_t, [-im * ν0 + δp])
        weights = vcat(W_t, [-c0 * β * δp])
        auxiliary, _ = auxiliary_correlators(nodes, weights, β, 0.0, times)
        errs = maximum(abs, reference - auxiliary; dims = 1)
        @printf("    %2d      %2d     %2d     %.2e     %.2e\n",
            length(ω_t), 1, length(nodes), errs[1], errs[2])
    end
end
