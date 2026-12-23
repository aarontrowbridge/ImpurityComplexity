# Gaussian bath at β = 0 (Proposition 2): the shifted trapezoidal rule with O(log(1/ε)) nodes against its
# bound, and correlators computed with its nodes. Appendix B, "Gaussian bath".
using ImpurityNumerics, Printf

const Γ0, W = 0.3, 1.0
kernel(s) = Γ0 * W / (2 * sqrt(π)) * exp(-W^2 * s^2 / 4)

println("   ε        M    3/π ln(1/ε)+3   sup error / bound")
for ε in (0.25, 1e-1, 1e-2, 1e-4, 1e-8, 1e-12)
    nodes, weights = gaussian_rule(ε; Γ0, W)
    error = maximum(abs(sum(weights ./ 2 .* cis.(-nodes .* s)) - kernel(s)) for s in vcat(0:0.01:40, 50:10:1000))
    @printf("%.1e   %3d      %5.1f          %.2f\n", ε, length(nodes), 3 / π * log(1 / ε) + 3, error / (5Γ0 * W / (2 * sqrt(π)) * ε))
end

let times = 0.0:0.5:4.0
    x, w = gauss_hermite(9)
    reference = exact_correlators(W .* x, Γ0 * W / π .* w, 0.0, 0.0, times)
    println("\ncorrelators of the two-level impurity for t ≤ 4, against 9 Gauss–Hermite modes")
    println("   ε        M   error <d d†>  error <n n>")
    for ε in (0.25, 1e-1, 1e-2)
        nodes, weights = gaussian_rule(ε; Γ0, W)
        auxiliary, _ = auxiliary_correlators(nodes, weights, 0.0, 0.0, times)
        @printf("%.1e   %3d   %.1e       %.1e\n", ε, length(nodes), maximum(abs, reference - auxiliary; dims = 1)...)
    end
end
