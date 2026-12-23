# Auxiliary bath in equilibrium: exact for a discrete bath, and convergence in the number M of complex
# nodes for a box bath. Appendix B, "Auxiliary bath", and its table.
using ImpurityNumerics, Printf

error_of(a, b) = maximum(abs, a - b; dims = 1)

let levels = [-0.6, 0.9], weights = [0.3, 0.2], β = 3.0, times = [0.0, 0.5, 1.5, 4.0]
    exact = exact_correlators(levels, weights, β, 0.0, times)
    auxiliary, info = auxiliary_correlators(complex(levels), complex(weights), β, 0.0, times)
    @printf("two-level bath, M = 2: error in <d d†> %.1e, in <n n> %.1e, ‖<1,0|G_R‖ = %.1e\n", error_of(exact, auxiliary)..., info.leak)
end

let bath = BoxBath(), T = 6.0, times = 0.0:1.0:6.0
    J = box_kernel(bath)
    x, w = gauss_legendre(9)
    weights = w .* bath.Γ ./ π
    reference = exact_correlators(x, weights, bath.β, 0.0, times)
    J9(s, u) = sum(weights .* thermal_kernel.(x, s, u, bath.β))
    @printf("box bath, reference with 9 Gauss–Legendre modes: kernel error %.1e\n\n", maximum(abs(J9(s, u) - J(s, u)) for s in range(0, T, 41), u in range(0, bath.β, 21)))
    println(" M   ‖δK‖_∞    4‖δK‖₁    error <d d†>  error <n n>  within 4‖δK‖₁")
    for M in 1:6
        nodes, W, sup = select_nodes(graded_nodes(), J, bath.β, T, M)
        δ(s, u) = abs(sum(W .* thermal_kernel.(nodes, s, u, bath.β)) - J(s, u))
        bound = 4contour_norm(δ, T, bath.β)
        auxiliary, _ = auxiliary_correlators(nodes, W, bath.β, 0.0, times)
        green, density = error_of(reference, auxiliary)
        @printf("%2d   %.1e   %.1e   %.1e       %.1e      %s\n", M, sup, bound, green, density, max(green, density) <= bound)
    end
end
