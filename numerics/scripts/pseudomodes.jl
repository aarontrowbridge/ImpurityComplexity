# Physical pseudomodes (Appendix A): the positive rational density, and damped modes with an emission
# counter against the exact truncated dynamics of a gapped box bath. Appendix B, "Physical pseudomodes".
using ImpurityNumerics, Printf

println("rational density on [1/2, 1]\ndensity          poles   constant   min r̃/T   L¹ error")
for (name, r, density) in (("box", 0.9, z -> 1.0 + 0im), ("square root", 0.9, z -> 4sqrt(z - 0.5) * sqrt(1 - z)),
    ("inverse root", 0.5, z -> 0.25 / (sqrt(z - 0.5) * sqrt(1 - z)))), n in (6, 10, 14, 18)
    e = rational_density_errors(density; r, n)
    @printf("%-15s  %5d   %.2f       %.2f      %.1e\n", name, e.poles, e.C, e.positivity, e.error)
end

println("\ndamped modes with counter = field on the whole line, truncated below K quanta")
let M = 3, γ = 0.3, times = (1.0, 2.0, 4.0), h = 0.25
    poles = butterworth_poles(M, 1.5, 1.0)
    g(ω) = sqrt(γ) / prod(ω .- poles)
    line = [1.5 - 6 + h * (j - 0.5) for j in 1:48]
    for K in (2, 3)
        exact = quench_reference(line, sqrt.(h / π .* abs2.(g.(line))), K - 1, times, 0.5)
        damped = damped_correlators(poles, g, K, times, 0.5)
        @printf("  K = %d: difference %.1e in <d d†>, %.1e in <n n>\n", K, maximum(abs, exact.green.values - damped.green), maximum(abs, exact.density.values - damped.density))
    end
end

println("\nquench into a box bath on 1 ≤ |ω| ≤ 2: error at t = 1, 3, 6 and its bound")
let γ = 0.3, times = (1.0, 3.0, 6.0), v = 2sqrt(γ / π)
    x, w = gauss_legendre(8)
    exact = quench_reference(1.5 .+ x ./ 2, sqrt.(γ / π .* w ./ 2), 5, times, 0.5)
    for (M, K) in ((1, 3), (2, 3), (3, 3), (4, 3), (2, 4), (3, 4))
        g = ω -> sqrt(γ) * 0.5^M / prod(ω .- butterworth_poles(M, 1.5, 0.5))
        η = coupling_error(g, γ)
        damped = damped_correlators(butterworth_poles(M, 1.5, 0.5), g, K, times, 0.5)
        for name in (:green, :density)
            errors, τ = abs.(damped[name] - exact[name].values), exact[name].tails[K]
            bounds = [2(τ + t * (η + v * τ)) for t in times]
            @printf("  M = %d, K = %d, %-8s errors %.1e %.1e %.1e   bounds %.1e %.1e %.1e   %s\n", M, K, name == :green ? "<d d†>" : "<n n>", errors..., bounds..., all(errors .<= bounds))
        end
    end
end
