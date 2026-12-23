# Ground state of a gapped discrete bath: the inequalities behind Theorem 2 against exact
# diagonalization with ten modes. Appendix B, "Gapped discrete baths".
using ImpurityNumerics, Printf

for (; U, g, doublet) in ((U = 4, g = 0.1, doublet = false), (U = 4, g = 0.3, doublet = false), (U = 0, g = 0.1, doublet = false),
    (U = 0, g = 0.3, doublet = false), (U = 4, g = 0.3, doublet = true))
    model = TwoLevelModel(; U, g, doublet)
    @printf("%s, v = %.1f, ground-space dimension %d\n", doublet ? "H_imp = 2(n-1)²" : "U = $U", model.v, model.degeneracy)
    @printf("  Lemma 6, norm / bound: %.3f and %.3f\n", weighted_propagator_ratios(model)...)
    println("  Lemma 7, tail / bound for K = 1..8: ", join([@sprintf("%.0e", r) for r in tail_ratios(model)], " "))
    println("  K   dim   tail      ‖P₀-P̂₀‖ (bound)      largest error of Ĉ   within bounds")
    for K in 3:7
        r = truncation_errors(model, K)
        ok = r.projector_error <= r.projector_bound && all(r.errors .<= r.bounds) && r.rank == model.degeneracy
        @printf("  %d  %4d   %.1e   %.1e (%.1e)   %.1e              %s\n", K, r.dimension, r.τ, r.projector_error, r.projector_bound, maximum(r.errors), ok)
    end
end
