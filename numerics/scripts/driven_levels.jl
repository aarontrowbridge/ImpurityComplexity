# Auxiliary bath whose levels are driven as well (Proposition 3): the auxiliary frequencies follow the
# levels at s ≥ 0, while the Fermi factors and the imaginary leg keep their values at s = 0.
# Appendix B, "Driven baths".
using ImpurityNumerics, Printf

error_of(a, b) = maximum(abs, a - b; dims = 1)

function compare(name, levels, weights, β, t1, times, protocol)
    exact = exact_correlators(levels, weights, β, t1, times; protocol)
    auxiliary, info = auxiliary_correlators(s -> complex(levels(s)), complex(weights), β, t1, times; protocol)
    frozen = exact_correlators(levels(0.0), weights, β, t1, times; protocol)
    static, _ = auxiliary_correlators(complex(levels(0.0)), complex(weights), β, t1, times; protocol)
    println(name)
    @printf("  error in <d d†> %.1e, in <n n> %.1e, ‖<1,0|G_R‖ = %.1e\n", error_of(exact, auxiliary)..., info.leak)
    @printf("  driving the levels changes <d d†> by up to %.2f; frozen auxiliary frequencies are off by %.2f\n",
        maximum(abs, exact[:, 1] - frozen[:, 1]), maximum(abs, exact[:, 1] - static[:, 1]))
end

compare("two independent levels, the second crossing zero, β = 3, t ≤ 4",
    s -> [-0.6 + 0.5sin(1.1s), 0.2 + 0.9cos(0.8s)], [0.3, 0.2], 3.0, 1.0, [1.0, 1.5, 2.25, 3.0, 4.0],
    Protocol(s -> (; U = 2 + sin(2s), hopping = 0.4cos(0.9s), level = -0.7 + 0.8sin(1.7s)), s -> (0.6 + 0.4cos(1.3s)) * cis(0.7s), 0.25))

compare("a second set of drives, β = 2, t = 2",
    s -> s == 0 ? [-0.8, 1.1] : [-0.8 * (1 + 0.6sin(2.1s)) + 0.4cos(1.3s), 1.1cos(1.7s) - 0.3sin(0.9s)], [0.45^2, 0.55^2], 2.0, 0.0, [2.0],
    Protocol(s -> (; U = 2 + 0.5sin(1.8s), hopping = 0.4 + 0.2cos(1.2s), level = -0.7), s -> (0.7 + 0.25cos(1.5s)) * cis(0.4sin(2s)), 0.25))
