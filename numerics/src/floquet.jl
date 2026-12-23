# Periodically driven band ε_k(s) = -2J cos(k - A sin Ωs), Proposition 3(c).

"Peierls-driven band with hopping `J`, drive frequency `Ω`, amplitude `A`, at inverse temperature `β`."
Base.@kwdef struct PeierlsBand
    A::Float64
    J::Float64 = 1.0
    Ω::Float64 = 3.0
    β::Float64 = 4.0
end

"The Bessel function J₀ as a period average."
bessel_j0(A) = sum(cos.(A .* sin.((0:255) .* (2π / 256)))) / 256

"`(∫₀ˢ cos(A sin Ωu) du, ∫₀ˢ sin(A sin Ωu) du)`: whole periods by the trapezoidal rule, the rest by Gauss."
function drive_integrals(band, s, rule)
    T = 2π / band.Ω
    periods = floor(s / T)
    θ = (0:255) .* (T / 256)
    rest = (s - periods * T) / 2
    u, w = rest .* (rule[1] .+ 1), rest .* rule[2]
    integral(f) = periods * sum(f.(band.A .* sin.(band.Ω .* θ))) * T / 256 + sum(f.(band.A .* sin.(band.Ω .* u)) .* w)
    return integral(cos), integral(sin)
end

"""
    momentum_contour(band; points, panels)

Complex momenta and weights on tents over `[-π, π]`, graded toward the band edges and Fermi points,
on the side where the averaged level `-2J J₀(A) cos k` has nonpositive imaginary part.
"""
function momentum_contour(band; points = 16, panels = 25, cut = 1e-12)
    σ = min(0.5, band.Ω / (4 * band.J * π))
    x, w = gauss_legendre(points)
    corners = [-π, -π / 2, 0.0, π / 2, π]
    side = bessel_j0(band.A) >= -1e-12 ? 1 : -1
    k, weights = ComplexF64[], ComplexF64[]
    for i in 1:4
        a, b = corners[i], corners[i+1]
        slope = side * (i <= 2 ? 1 : -1) * σ / 2
        distances = [(b - a) / 2 * 2.0^-j for j in 0:panels-1]
        distances = vcat(filter(>=(cut), distances), 0.0)
        for (corner, direction) in ((a, 1), (b, -1)), j in 1:length(distances)-1
            hi, lo = distances[j], distances[j+1]
            for (y, v) in zip(x, w)
                t = (hi + lo) / 2 + (hi - lo) / 2 * y
                push!(k, corner + direction * t + im * slope * t)
                push!(weights, (hi - lo) / 2 * v * (1 + im * slope * direction))
            end
        end
    end
    return k, weights
end

"""
    peierls_errors(band, T; points, panels, samples)

Largest error of the contour rule for the driven kernel family at `samples` times `s ≤ T`, several
earlier times and `u ∈ {0, β/2, β}`, for each quarter of `[0, T]`. Reference: the trapezoidal rule with
`reference` real momenta.
"""
function peierls_errors(band, T; points = 16, panels = 25, samples = 1082, reference = 16384)
    k, w = momentum_contour(band; points, panels)
    q = range(-π, π, length = reference + 1)[1:end-1]
    v = 2π / reference
    rule = gauss_legendre(64)
    times = range(0, T, length = samples)
    integrals = [drive_integrals(band, s, rule) for s in times]
    phases(p) = [-2 * band.J .* (cos.(p) .* c .+ sin.(p) .* s) for (c, s) in integrals]
    Φk, Φq = phases(k), phases(q)
    occupation(u, p) = (ε = -2 * band.J .* cos.(p); exp.(u .* ε) ./ (1 .+ exp.(band.β .* ε)))
    errors = zeros(4)
    for u in (0.0, band.β / 2, band.β)
        gk, gq = w .* occupation(u, k), v .* occupation(u, q)
        for i in 1:samples, j in unique((1, 4, 19, 200, max(1, i - 3), max(1, i - 40)))
            j <= i || continue
            difference = sum(gk .* exp.(-im .* (Φk[i] .- Φk[j]))) - sum(gq .* exp.(-im .* (Φq[i] .- Φq[j])))
            quarter = min(4, 1 + floor(Int, 4 * (i - 1) / samples))
            errors[quarter] = max(errors[quarter], abs(difference) / 2π)
        end
    end
    oscillation = maximum(maximum(abs, imag.(Φk[i] .+ 2 * band.J * bessel_j0(band.A) .* cos.(k) .* times[i])) for i in 1:samples)
    return (; nodes = length(k), errors, oscillation)
end
