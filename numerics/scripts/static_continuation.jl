# Analytic continuation from static expectation values (Theorem 5) for a random spectral model.
using ImpurityNumerics, Printf

println(" t      κ(t)    |1-|ζ|²-1/κ|   error with 200 coefficients   bound")
for r in continuation_errors((0.25, 0.5, 1.0))
    @printf("%.2f   %6.2f   %.0e         %.1e                       %.1e\n", r.t, r.κ, r.map_error, r.error, r.bound)
end
