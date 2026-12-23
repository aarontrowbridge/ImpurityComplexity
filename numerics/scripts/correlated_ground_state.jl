# Correlated ground state of a gapped continuous bath (Theorem 4): the resolvent polynomials of Lemma 11,
# the orbitals of Lemma 12, and the static step followed by the counter flow.
# Appendix B, "Correlated ground state".
using ImpurityNumerics, Printf

println("Lemma 11, error / bound\nE/Δ   n    on the band   on the line")
for E in (1.5, 2.0, 4.0), n in (5, 20, 60)
    r = resolvent_ratios(E, n)
    @printf("%.1f   %2d   %.1e       %.1e\n", E, n, r.band, r.line)
end

const reference = ground_state_reference()
@printf("\nreference: E₀ = %.6f (residual %.0e), gap %.4f, tails %s\n", reference.E0, reference.residual, reference.gap, join([@sprintf("%.1e", τ) for τ in reference.tails], " "))

println("\nLemma 12, weight of the ground state outside the orbitals\norbitals per channel   weight    bound")
for n in 0:5
    @printf("%d                      %.1e   %.1e\n", n + 1, orbital_weights(reference, n)...)
end

println("\nstatic step in M + n damped modes per channel, then the flow: errors at t = 1, 3, 6")
for (M, n, K) in ((2, 0, 3), (2, 2, 3), (4, 2, 3), (6, 2, 3), (3, 1, 4))
    r = static_and_dynamic_errors(reference, M, n, K; factorized = M == 2)
    @printf("M = %d, n = %d, K = %d: dimension %d, E₀ = %.5f, weight outside %.1e\n", M, n, K, r.dimension, r.E0, r.θ)
    for name in (:green, :density)
        @printf("  %-7s %.1e %.1e %.1e   within bound: %s\n", name == :green ? "<d d†>" : "<n n>", r.errors[name]..., all(r.errors[name] .<= r.bounds))
        r.from_factorized === nothing || @printf("          from the factorized state instead: %.1e %.1e %.1e\n", r.from_factorized[name]...)
    end
end
