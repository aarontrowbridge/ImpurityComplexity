# One complex-momentum contour for a Peierls-driven band at all times (Proposition 3(c)).
# Appendix B, "Driven baths".
using ImpurityNumerics, Printf

println("regime           J₀(A)    nodes   T      largest error in each quarter of [0, T]         max |Im ψ|")
for (name, A) in (("normal", 1.0), ("inverted", 3.0), ("flat", 2.404825557695773)), points in (16, 24), T in (400.0, 3000.0)
    band = PeierlsBand(; A)
    r = peierls_errors(band, T; points)
    @printf("%-15s  %+.3f   %5d   %4.0f   %.1e   %.1e   %.1e   %.1e      %.3f\n", name, bessel_j0(A), r.nodes, T, r.errors..., r.oscillation)
end
