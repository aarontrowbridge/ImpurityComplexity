# Kernels of continuous baths and the choice of complex nodes (Sections 3.1 and 3.3).

"The integrand `g_u(ω) exp(-iωs)` of the bath correlation function, with `g_u(ω) = exp(uω)/(1+exp(βω))`."
thermal_kernel(ω, s, u, β) = exp(u * ω) / (1 + exp(β * ω)) * cis(-ω * s)

"Box density Γ on `[-1, 1]`."
Base.@kwdef struct BoxBath
    Γ::Float64 = 0.3
    β::Float64 = 3.0
end

"The bath correlation function `J(s, u)` from `n` Gauss–Legendre points."
function box_kernel(bath::BoxBath; n = 60)
    x, w = gauss_legendre(n)
    return (s, u) -> sum(w .* bath.Γ ./ π .* thermal_kernel.(x, s, u, bath.β))
end

"""
Gauss points on dyadic panels along two tents below `[-1, 0]` and `[0, 1]`, graded toward the
singular points `-1, 0, 1`: the grid of Lemma 3 for the box bath.
"""
function graded_nodes(; points = 8, panels = 12, slope = 0.8)
    x, _ = gauss_legendre(points)
    nodes = ComplexF64[]
    for (a, b) in ((-1.0, 0.0), (0.0, 1.0)), corner in (a, b), k in 0:panels-1
        lo, hi = k == panels - 1 ? (0.0, 2.0^-k) : (2.0^-(k + 1), 2.0^-k)
        for y in x
            ξ = corner + ((a + b) / 2 - corner) * (lo + (hi - lo) * (y + 1) / 2)
            push!(nodes, ξ - slope * im * min(ξ - a, b - ξ))
        end
    end
    return nodes
end

"""
    select_nodes(candidates, kernel, β, T, M)

`M` of the candidates and least-squares weights that reproduce `kernel(s, u)` on a grid: pivoted QR,
then exchange refinement.
"""
function select_nodes(candidates, kernel, β, T, M; sweeps = 3, stride = 4)
    grid = [(s, u) for s in range(0, T, length = 41) for u in range(0, β, length = 21)]
    A = [thermal_kernel(ω, s, u, β) for (s, u) in grid, ω in candidates]
    b = [kernel(s, u) for (s, u) in grid]
    residual(z) = norm(A[:, z] * (A[:, z] \ b) - b)
    chosen = qr(A, ColumnNorm()).p[1:M]
    for _ in 1:sweeps, i in 1:M
        best = residual(chosen)
        for c in 1:stride:length(candidates)
            c in chosen && continue
            trial = copy(chosen)
            trial[i] = c
            r = residual(trial)
            if r < best
                best, chosen = r, trial
            end
        end
    end
    weights = A[:, chosen] \ b
    return candidates[chosen], weights, maximum(abs, A[:, chosen] * weights - b)
end

"The double integral `‖δK‖₁` over the contour, for a kernel error `δ(s, u)`, one fold of length `T`."
function contour_norm(δ, T, β)
    real_real = 4trapezoid(x -> (T - x) * (δ(x, β) + δ(x, 0.0)), 0, T, 200)
    real_imaginary = 4trapezoid(s -> trapezoid(u -> δ(s, u), 0, β, 30), 0, T, 60)
    imaginary = trapezoid(x -> (β - x) * (δ(0.0, x) + δ(0.0, β - x)), 0, β, 60)
    return real_real + real_imaginary + imaginary
end

"Nodes and weights of the shifted trapezoidal rule for `Γ₀ exp(-ω²/W²)` at β = 0, for the accuracy `ε`."
function gaussian_rule(ε; Γ0 = 1.0, W = 1.0)
    L = log(1 / ε)
    h = π * W / sqrt(2L)
    M0 = ceil(Int, sqrt(9L / 8) * W / h)
    nodes = [m * h - im * π * W^2 / 4h for m in -M0:M0]
    return nodes, Γ0 * h / π .* exp.(-(nodes ./ W) .^ 2)
end
