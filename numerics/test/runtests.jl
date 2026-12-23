using ImpurityNumerics, Test

distance(a, b) = maximum(abs, a - b)

@testset "auxiliary bath" begin
    levels, weights, times = [-0.6, 0.9], [0.3, 0.2], [0.5, 1.5]
    drive = Protocol(s -> (; U = 2 + sin(2s), hopping = 0.4cos(0.9s), level = -0.7), s -> 0.6cis(0.7s), 0.25)
    moving(s) = [-0.6 + 0.5sin(1.1s), 0.9 - 0.3sin(s)]
    for (bath, protocol) in ((levels, EQUILIBRIUM), (levels, drive), (moving, drive)), β in (0.0, 3.0)
        exact = exact_correlators(bath, weights, β, 0.5, times; protocol)
        nodes = bath isa Vector ? complex(bath) : s -> complex(bath(s))
        auxiliary, info = auxiliary_correlators(nodes, complex(weights), β, 0.5, times; protocol)
        @test distance(exact, auxiliary) < 1e-12
        @test info.leak < 1e-12
    end
end

@testset "box bath with three complex nodes" begin
    bath, T = BoxBath(), 2.0
    x, w = gauss_legendre(7)
    nodes, weights, sup = select_nodes(graded_nodes(), box_kernel(bath), bath.β, T, 3)
    reference = exact_correlators(x, w .* bath.Γ ./ π, bath.β, 0.0, [1.0, 2.0])
    auxiliary, _ = auxiliary_correlators(nodes, weights, bath.β, 0.0, [1.0, 2.0])
    J = box_kernel(bath)
    bound = 4contour_norm((s, u) -> abs(sum(weights .* thermal_kernel.(nodes, s, u, bath.β)) - J(s, u)), T, bath.β)
    @test all(imag.(nodes) .<= 0)
    @test distance(reference, auxiliary) < min(bound, 1e-2)
end

@testset "Gaussian bath at β = 0" begin
    for ε in (0.25, 1e-2, 1e-6)
        nodes, weights = gaussian_rule(ε)
        error = maximum(abs(sum(weights ./ 2 .* cis.(-nodes .* s)) - exp(-s^2 / 4) / (2sqrt(π))) for s in 0:0.05:50)
        @test length(nodes) <= 3 / π * log(1 / ε) + 3
        @test error <= 5ε / (2sqrt(π))
    end
end

@testset "Peierls band" begin
    for A in (1.0, 3.0, 2.404825557695773)
        r = peierls_errors(PeierlsBand(; A), 20.0; points = 8, panels = 9, samples = 40, reference = 2048)
        @test r.nodes == 576
        @test maximum(r.errors) < 1e-3
        @test r.oscillation <= 0.5
    end
end

@testset "gapped discrete bath" begin
    model = TwoLevelModel(; U = 4, g = 0.3)
    @test all(weighted_propagator_ratios(model) .<= 1)
    r = truncation_errors(model, 5)
    @test r.projector_error <= r.projector_bound
    @test all(r.errors .<= r.bounds)
end

@testset "damped modes" begin
    g(ω) = sqrt(0.3) / prod(ω .- butterworth_poles(3, 1.5, 1.0))
    line = [1.5 - 6 + 0.25 * (j - 0.5) for j in 1:48]
    exact = quench_reference(line, sqrt.(0.25 / π .* abs2.(g.(line))), 1, (1.0, 2.0), 0.5)
    damped = damped_correlators(butterworth_poles(3, 1.5, 1.0), g, 2, (1.0, 2.0), 0.5)
    @test distance(exact.green.values, damped.green) < 1e-4
    @test distance(exact.density.values, damped.density) < 1e-4
    e = rational_density_errors(z -> 1.0 + 0im; r = 0.9, n = 10)
    @test e.positivity > 0 && e.C < 0.3
end

@testset "resolvent, continuation, identities" begin
    r = resolvent_ratios(2.0, 20)
    @test r.band <= 1 && r.line <= 1
    @test all(c.error <= c.bound for c in continuation_errors((0.25, 0.5); N = 60))
    @test vacuum_identity_error(3) < 1e-14
    @test kernel_ranks(100; points = 200).folded[1] <= 8
end
