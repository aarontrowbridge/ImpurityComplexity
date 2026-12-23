# The correlated ground state of a gapped continuous bath (Section 4.4).
# Box density γ = 0.3 on 1 ≤ |ω| ≤ 2, one particle and one hole channel.

const DENSITY = 0.3
const SPEED = 2 * sqrt(DENSITY / π)      # v = Σ_α ‖V_α‖₂

"""
    resolvent_ratios(E, n)

The polynomial of degree `n` in `1/(ω+iE)` that approximates `1/(ω+x)`: largest error on `1 ≤ ω ≤ E` and
largest size on the real line, over all `x ≥ 0` of a grid, each divided by the bound of Lemma 11 (Δ = 1).
"""
function resolvent_ratios(E, n)
    Δ = 1.0
    center = 1 / (2Δ) - im / (2E)
    q = sqrt(1 - Δ^2 / E^2)
    ξ(ω) = 1 / (ω + im * E)
    function p(ω, x)
        η = 1 / (im * E - x)
        return -η + η^2 * sum((ξ(ω) - center)^j / (η - center)^(j + 1) for j in 0:n)
    end
    xs = vcat(0.0, 10.0 .^ (-3:0.1:5))
    band = range(Δ, E, length = 200)
    line = vcat(-10.0 .^ (4:-0.05:-3), 10.0 .^ (-3:0.05:4))
    return (; band = maximum(abs(p(ω, x) - 1 / (ω + x)) for ω in band, x in xs) / (4 / Δ * q^(n + 1)),
        line = maximum(abs(p(ω, x)) for ω in line, x in xs) / (2.0^(n + 3) / E))
end

"Lowest two eigenvalues, ground state and residual, by `m` Lanczos steps with reorthogonalization."
function lanczos(H, m; rng = Xoshiro(1))
    n = size(H, 1)
    V = zeros(ComplexF64, n, m + 1)
    V[:, 1] = normalize(randn(rng, ComplexF64, n))
    α, β = Float64[], Float64[]
    for k in 1:m
        w = H * V[:, k]
        push!(α, real(dot(V[:, k], w)))
        basis = view(V, :, 1:k)
        for _ in 1:2
            w -= basis * (basis' * w)
        end
        push!(β, norm(w))
        V[:, k+1] = w / β[end]
    end
    F = eigen(SymTridiagonal(α, β[1:m-1]))
    ψ = normalize(V[:, 1:m] * F.vectors[:, 1])
    return F.values[1:2], ψ, norm(H * ψ - F.values[1] * ψ)
end

"""
    ground_state_reference(; times)

Ground state and ground-state correlators with eight Gauss–Legendre modes per channel and at most five
quanta, the tails beyond `K = 1, …, 5` quanta and the one-particle matrices `<b_i† b_j>` of both channels.
"""
function ground_state_reference(; times = (1.0, 3.0, 6.0))
    x, w = gauss_legendre(8)
    energies = 1.5 .+ x ./ 2
    f = fock_space(16, 5)
    H, d = two_channel_hamiltonian(f, energies, sqrt.(DENSITY / π .* w ./ 2))
    E, ψ, residual = lanczos(H, 70)
    N = quanta(f)
    tails = [norm(ψ[N.>=K]) for K in 1:5]
    correlators = map(observables(d[1])) do (A, B)
        φ, now, values = B * ψ, 0.0, ComplexF64[]
        for t in times
            φ, now = expmv(-im * H, t - now, φ), t
            push!(values, cis(E[1] * t) * dot(ψ, A * φ))
            tails = max.(tails, [norm(φ[N.>=K]) for K in 1:5])
        end
        values
    end
    densities = map((0, 1)) do channel
        b = reduce(hcat, [lowering(f, 1 + 8channel + j) * ψ for j in 1:8])
        b' * b
    end
    return (; E0 = E[1], gap = E[2] - E[1], residual, times, correlators, tails, densities, energies, weights = w)
end

"Weight of the ground state outside the orthonormal columns of `O`."
outside(reference, O) = sqrt(max(0.0, sum(real(tr(r) - tr(O' * transpose(r) * O)) for r in reference.densities)))

"Weight outside the first `n + 1` orbitals `f ξʲ` per channel of Lemma 12, and its bound."
function orbital_weights(reference, n)
    columns = [sqrt(reference.weights[i] / 2) * (1 / (reference.energies[i] + im * EDGE))^j for i in 1:8, j in 0:n]
    q = sqrt(1 - GAP^2 / EDGE^2)
    return outside(reference, Matrix(qr(columns).Q)), 4 / GAP * SPEED * q^(n + 1)
end

"""
    static_and_dynamic_errors(reference, M, n, K; factorized)

The method of Section 4.4 with damped modes instead of undamped orbitals: `M` Butterworth poles and `n`
poles at `-iE` per channel, the ground state in these modes with fewer than `K` quanta, then the counter
flow. Returns energies, errors of both correlators, their bounds, and (if `factorized`) the errors when
the flow starts from the factorized state instead.
"""
function static_and_dynamic_errors(reference, M, n, K; factorized = false)
    g = box_coupling(M, DENSITY)
    poles = vcat(butterworth_poles(M, 1.5, 0.5), fill(-im * EDGE, n))
    modes = length(poles)
    A, l, y = cascade(poles, g)
    orbital(ω) = im / sqrt(2π) * (transpose(l) * inv(ω * I - A))
    x, w = gauss_legendre(60)
    W = EDGE * Matrix(1.0I, modes, modes) +
        sum(v / 2 * (1.5 + ξ / 2 - EDGE) * (orbital(1.5 + ξ / 2)' * orbital(1.5 + ξ / 2)) for (ξ, v) in zip(x, w))
    phase = [z / abs(z) for z in g.(reference.energies)]
    O = reduce(vcat, [conj(phase[j]) * sqrt(reference.weights[j] / 2) * orbital(reference.energies[j]) for j in 1:8])
    θ = outside(reference, O)

    f = fock_space(2modes, K - 1)
    d = [lowering(f, b) for b in 0:1]
    H = ComplexF64.(impurity_hamiltonian(d...))
    for (channel, particle) in ((0, true), (1, false))
        b = [lowering(f, 1 + channel * modes + j) for j in 1:modes]
        H += hybridization(d[1], b, conj.(y); particle) + sum(W[j, k] * b[j]'b[k] for j in 1:modes, k in 1:modes)
    end
    F = eigen(Hermitian(Matrix(H)))
    degeneracy = count(<(F.values[1] + reference.gap / 2), F.values)
    P = F.vectors[:, 1:degeneracy]
    flow(initial) = damped_correlators(poles, g, K, reference.times, 0.0; initial, step = 0.1, order = 9)
    errors(C) = map((a, b) -> abs.(a .- b), C, reference.correlators)

    τ, η = reference.tails[K], coupling_error(g, DENSITY)
    θ1 = τ + θ
    ζ = (5 + SPEED + EDGE * K) * θ1 + η
    bounds = [2(2τ + t * (η + SPEED * τ)) + 2(θ1 + 2ζ / reference.gap) for t in reference.times]
    return (; dimension = length(f), E0 = F.values[1], degeneracy, τ, θ, η, bounds,
        errors = errors(flow(_ -> P * P' / degeneracy)), from_factorized = factorized ? errors(flow(nothing)) : nothing)
end
