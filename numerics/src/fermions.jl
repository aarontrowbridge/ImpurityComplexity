# Quadrature rules, Jordan–Wigner operators and the action of a matrix exponential.

"Nodes and weights of the `n`-point Gauss–Legendre rule on `[-1, 1]` (Golub–Welsch)."
function gauss_legendre(n)
    F = eigen(SymTridiagonal(zeros(n), [k / sqrt(4k^2 - 1) for k in 1:n-1]))
    return F.values, 2 .* F.vectors[1, :] .^ 2
end

"Nodes and weights of the `n`-point Gauss–Hermite rule for the weight `exp(-x^2)`."
function gauss_hermite(n)
    F = eigen(SymTridiagonal(zeros(n), [sqrt(k / 2) for k in 1:n-1]))
    return F.values, sqrt(π) .* F.vectors[1, :] .^ 2
end

"Trapezoidal rule with `n` panels on `[a, b]`."
function trapezoid(f, a, b, n)
    h = (b - a) / n
    return h * (sum(f(a + k * h) for k in 1:n-1) + (f(a) + f(b)) / 2)
end

const LOWER = sparse([0.0 1.0; 0.0 0.0])
const SIGN = sparse([1.0 0.0; 0.0 -1.0])

eye(n) = sparse(1.0I, n, n)

"Annihilation operator of mode `k` among `n` fermionic modes (Jordan–Wigner)."
annihilator(k, n) = reduce(kron, [j < k ? SIGN : j == k ? LOWER : eye(2) for j in 1:n])

"`exp(t G) v` for a sparse `G`, by Taylor steps with `t ‖G‖₁ ≤ 2` each."
function expmv(G, t, v)
    steps = max(1, ceil(Int, t * opnorm(G, 1) / 2))
    h = t / steps
    for _ in 1:steps
        term, sum_ = v, copy(v)
        for k in 1:40
            term = (h / k) * (G * term)
            sum_ += term
            norm(term) < 1e-16 * norm(sum_) && break
        end
        v = sum_
    end
    return v
end

"Two interacting levels with annihilation operators `d1`, `d2`."
function impurity_hamiltonian(d1, d2; U = 2.0, hopping = 0.4, level = -0.7)
    n1, n2 = d1'd1, d2'd2
    return U * n1 * n2 + hopping * (d1'd2 + d2'd1) + level * n1 + 0.3 * level * n2
end
