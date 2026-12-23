# Ground state of a gapped discrete bath (Theorem 2 and Lemmas 6 and 7), by full diagonalization.
#
# Two impurity levels, each coupled to four bath modes with energies 1, 1.7, -1.2, -2. After the
# particle–hole map of the negative levels the bath energy is Σ |ε_p| n_p and `N` counts the quanta.

struct TwoLevelModel
    H::Matrix{Float64}
    V::Matrix{Float64}        # hybridization
    quanta::Vector{Int}
    d::Matrix{Float64}
    v::Float64                # Σ_α ‖V_α‖₂
    Λ::Float64                # largest eigenvalue of the impurity Hamiltonian
    E::Vector{Float64}        # eigenvalues and eigenvectors of H
    Q::Matrix{Float64}
    degeneracy::Int
end

const GAP, EDGE = 1.0, 2.0   # Δ and E of the bath

"Coupling `g` to every bath mode; `doublet` replaces the hopping model by `(U/2)(n-1)²`."
function TwoLevelModel(; U, g, doublet = false)
    c = [annihilator(k, 10) for k in 1:10]
    d = c[1:2]
    if doublet
        n = d[1]'d[1] + d[2]'d[2] - I
        himp = U / 2 * n * n
    else
        himp = U * (d[1]'d[1]) * (d[2]'d[2]) + 0.5 * (d[1]' - d[2]') * (d[1] - d[2])
    end
    V, bath, number = spzeros(1024, 1024), spzeros(1024, 1024), zeros(1024)
    for level in 1:2, (j, (ε, particle)) in enumerate(((1.0, true), (1.7, true), (1.2, false), (2.0, false)))
        b = c[2+4(level-1)+j]
        x = particle ? b'd[level] : b'd[level]'
        V += g * (x + x')
        bath += ε * b'b
        number += diag(b'b)
    end
    H = Matrix(himp + V + bath)
    F = eigen(Symmetric(H))
    return TwoLevelModel(H, Matrix(V), round.(Int, number), Matrix(d[1]), 4g, eigmax(Symmetric(Matrix(himp))),
        F.values, F.vectors, count(<(F.values[1] + 1e-9), F.values))
end

largest_singular_value(M) = (G = Symmetric(M'M); sqrt(max(0.0, eigvals(G, size(G, 1):size(G, 1))[1])))

ground_space(m::TwoLevelModel) = m.Q[:, 1:m.degeneracy]
evolve(m::TwoLevelModel, t, X) = m.Q * (cis.(-t .* m.E) .* (m.Q' * X))

"Measured norm divided by the bound, for both inequalities of Lemma 6 (at most 1)."
function weighted_propagator_ratios(m::TwoLevelModel; λs = (0.2, 0.6, 1.2))
    N, Q, E = m.quanta, m.Q, m.E
    down = maximum(largest_singular_value(exp.(λ * GAP .* N) .* Q .* exp.(-λ .* E)') / exp(m.v * sinh(λ * GAP) / GAP) for λ in λs)
    up = maximum(largest_singular_value(exp.(-λ * EDGE .* N) .* Q .* exp.(λ .* E)') / exp(λ * m.Λ + m.v * sinh(λ * EDGE) / EDGE) for λ in λs)
    return down, up
end

tail(m, X, K) = opnorm((m.quanta .>= K) .* X)

"Tail beyond `K` quanta after an impurity operator, over the bound of Lemma 7 with the best λ, for `t ≤ 100`."
function tail_ratios(m::TwoLevelModel; Ks = 1:8)
    states = [evolve(m, t, m.d * ground_space(m)) for t in 0:2.0:100]
    bound(K) = minimum(exp(-λ * (GAP * K - m.Λ) + m.v * sinh(λ * GAP) / GAP + m.v * sinh(λ * EDGE) * (1 / EDGE + 1 / GAP)) for λ in 0:0.02:3)
    return [maximum(tail(m, x, K) for x in states) / bound(K) for K in Ks]
end

"Errors of the algorithm of Theorem 2 with cutoff `K`, and its error bounds with the measured tail."
function truncation_errors(m::TwoLevelModel, K; times = (5.0, 100.0))
    P = ground_space(m)
    gap = m.E[m.degeneracy+1] - m.E[1]
    τ = maximum(tail(m, evolve(m, t, X), K) for t in 0:2.0:100 for X in (P, m.d * P))
    keep = findall(<(K), m.quanta)
    F = eigen(Symmetric(m.H[keep, keep]))
    rank = count(<(F.values[1] + gap / 2), F.values)
    P̂ = F.vectors[:, 1:rank]
    difference = -P * P'
    difference[keep, keep] += P̂ * P̂'
    A, B = m.d', m.d
    exact(t) = dot(evolve(m, t, P), A * evolve(m, t, B * P)) / m.degeneracy
    U(t) = F.vectors * (cis.(-t .* F.values) .* F.vectors')
    truncated(t) = dot(U(t) * P̂, A[keep, keep] * (U(t) * (B[keep, keep] * P̂))) / rank
    errors = [abs(exact(t) - truncated(t)) for t in times]
    return (; dimension = length(keep), τ, rank, projector_error = largest_singular_value(difference),
        projector_bound = τ * (1 + 2m.v / gap), errors, bounds = [2τ * (2 + m.v * t + 2m.v / gap) for t in times])
end
