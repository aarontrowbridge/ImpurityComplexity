# Auxiliary bath with a driven impurity and a complex time-dependent coupling, started from the
# correlated thermal state. Appendix B, "Auxiliary bath".
using ImpurityNumerics, Printf

const DRIVE = Protocol(s -> (; U = 2 + sin(2s), hopping = 0.4cos(0.9s), level = -0.7 + 0.8sin(1.7s)),
    s -> (0.6 + 0.4cos(1.3s)) * cis(0.7s), 0.25)
error_of(a, b) = maximum(abs, a - b; dims = 1)

let levels = [-0.6, 0.9], weights = [0.3, 0.2], β = 3.0, times = [1.0, 1.5, 3.0, 4.0]
    exact = exact_correlators(levels, weights, β, 1.0, times; protocol = DRIVE)
    auxiliary, info = auxiliary_correlators(complex(levels), complex(weights), β, 1.0, times; protocol = DRIVE)
    undriven = exact_correlators(levels, weights, β, 1.0, times)
    @printf("two-level bath: error in <d d†> %.1e, in <n n> %.1e, ‖<1,0|G_R‖ = %.1e\n", error_of(exact, auxiliary)..., info.leak)
    @printf("the drive changes <d d†> by up to %.2f\n", maximum(abs, exact[:, 1] - undriven[:, 1]))
end

let bath = BoxBath(), times = 1.0:1.0:6.0
    x, w = gauss_legendre(9)
    reference = exact_correlators(x, w .* bath.Γ ./ π, bath.β, 1.0, times; protocol = DRIVE)
    println("\nbox bath\n M   ‖δK‖_∞    error <d d†>  error <n n>")
    for M in 1:6
        nodes, W, sup = select_nodes(graded_nodes(), box_kernel(bath), bath.β, 6.0, M)
        auxiliary, _ = auxiliary_correlators(nodes, W, bath.β, 1.0, times; protocol = DRIVE)
        @printf("%2d   %.1e   %.1e       %.1e\n", M, sup, error_of(reference, auxiliary)...)
    end
end
