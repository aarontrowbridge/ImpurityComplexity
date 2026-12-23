# Real-time correlators from the static Taylor data c_n = Tr(ρ ad_H^n(A) B)/n! (Theorem 5).

"""
    continuation_errors(times; β, Λ, N)

A spectral model `F(z) = Σ p_i M_ij exp(z(e_i - e_j))` with `|e_i - e_j| ≤ Λ`, continued from its first
`N + 1` Taylor coefficients to `z = it` through the conformal map of Section 5. For every time: `κ(t)`, the
error, and the bound `2|ζ|^{N+1}/(1-|ζ|)`.
"""
function continuation_errors(times; β = 1, Λ = 4, N = 200, rng = Xoshiro(3))
    setprecision(BigFloat, 1400) do
        η = 1 / (2 * big(Λ))
        b = big(β) + 2η
        θ = big(π) * η / b
        e = big.(Λ .* rand(rng, 6))
        p = exp.(-big(β) .* e)
        p ./= sum(p)
        M = (big.(randn(rng, 6, 6)) ./ 6) .^ 2
        F(z) = sum(p[i] * M[i, j] * exp(z * (e[i] - e[j])) for i in 1:6, j in 1:6)
        c = [sum(p[i] * M[i, j] * (e[i] - e[j])^n for i in 1:6, j in 1:6) / factorial(big(n)) for n in 0:N]

        # Taylor coefficients of F∘ψ by Horner's rule, ψ(ζ) = (b/iπ) Σ_k (1 - e^{-2iθk}) ζ^k / k
        ψ = [b / (im * big(π)) * (1 - exp(-2im * θ * k)) / k for k in 1:N]
        a = zeros(Complex{BigFloat}, N + 1)
        a[1] = c[N+1]
        for m in N:-1:1
            next = zeros(Complex{BigFloat}, N + 1)
            for i in 0:N-m, k in 1:N-i
                next[i+k+1] += a[i+1] * ψ[k]
            end
            next[1] += c[m]
            a = next
        end
        ζ(t) = (h = exp(im * big(π) * (im * t + η) / b); h0 = exp(im * θ); (h - h0) / (h - conj(h0)))
        κ(t) = 1 + (sinh(big(π) * t / 2b) / sin(θ))^2
        return map(times) do t
            z = ζ(big(t))
            error = abs(sum(a[n+1] * z^n for n in 0:N) - F(im * big(t)))
            (; t, κ = Float64(κ(t)), map_error = Float64(abs(1 - abs2(z) - 1 / κ(t))), error = Float64(error),
                bound = Float64(2abs(z)^(N + 1) / (1 - abs(z))))
        end
    end
end
