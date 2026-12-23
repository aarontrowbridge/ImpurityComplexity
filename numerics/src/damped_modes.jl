# Damped modes for a coupling function with known poles, and the counter flow of Section 4.3.

"Poles in the lower half plane with `|∏(ω-p)|² = (ω-center)^{2M} + width^{2M}`."
butterworth_poles(M, center, width) = [center + width * cis(-π * (2j - 1) / 2M) for j in 1:M]

"The coupling function on the box `[1, 2]` with `M` Butterworth poles; `|g|² → γ` inside the box."
box_coupling(M, γ) = ω -> sqrt(γ) * 0.5^M / prod(ω .- butterworth_poles(M, 1.5, 0.5))

"""
    cascade(poles, g)

Damped modes with one Lindblad jump `Σ l_j b_j` whose spectrum is `|g|²`: the matrix
`A = h - (i/2) l l†` in the cascade basis (upper triangular), `l`, and the coupling vector `y`, fitted on
sample points. `poles` must contain the poles of `g`.
"""
function cascade(poles, g)
    M = length(poles)
    l = sqrt.(-2 .* imag.(poles))
    A = diagm(ComplexF64.(poles))
    for j in 1:M, k in j+1:M
        A[j, k] = -im * l[j] * l[k]
    end
    samples = [2cos(j) + 0.1j for j in 1:4M]
    responses = reduce(vcat, [transpose(l) * inv(ω * I - A) for ω in samples]) ./ sqrt(2)
    return A, l, responses \ g.(samples)
end

"`2 (∫(√γ - |g|)² dω / π)^{1/2}`: the change of the hybridization when a box density `γ` on `[1, 2]` becomes `|g|²`."
function coupling_error(g, γ)
    inside = range(1, 2, length = 20001)[1:end-1] .+ 2.5e-5
    u = range(1e-6, 1 - 1e-6, length = 200001)
    outside = 2 * sum(abs2.(g.(1.5 .+ 0.5 ./ (1 .- u))) .* 0.5 ./ (1 .- u) .^ 2) * step(u)
    return 2 * sqrt((sum((sqrt(γ) .- abs.(g.(inside))) .^ 2) * 5e-5 + outside) / π)
end

"""
    damped_correlators(poles, g, K, times, t′; initial, step, order)

Correlators of the two-level impurity coupled to one particle and one hole channel of damped modes,
with a counter that keeps the emitted and present quanta below `K` in total. `initial(f)` gives the
initial density matrix on the space `f`; the default is level 2 filled and the modes empty.
"""
function damped_correlators(poles, g, K, times, t1; initial = nothing, step = 0.04, order = 5)
    A, l, y = cascade(poles, g)
    M = length(poles)
    f = fock_space(2M, K - 1)
    N = quanta(f)
    d = [lowering(f, b) for b in 0:1]
    H = ComplexF64.(impurity_hamiltonian(d...))
    jumps = SparseMatrixCSC{Float64,Int}[]
    for (channel, particle) in ((0, true), (1, false))
        b = [lowering(f, 1 + channel * M + j) for j in 1:M]
        H += hybridization(d[1], b, conj.(y); particle) + sum(A[j, k] * b[j]'b[k] for j in 1:M, k in 1:M)
        push!(jumps, sum(l[j] * b[j] for j in 1:M))
    end
    generators = [(P = spdiagm(Float64.(N .< K - n)); -im * P * H * P) for n in 0:K-1]
    flow(R) = [generators[n] * R[n] + R[n] * generators[n]' + (n > 1 ? sum(J * R[n-1] * J' for J in jumps) : zero(R[n])) for n in 1:K]
    function advance(R, t)
        t == 0 && return R
        steps = ceil(Int, t / step)
        for _ in 1:steps
            term = R
            for k in 1:order
                term = (t / steps / k) .* flow(term)
                R = R .+ term
            end
        end
        return R
    end

    R = [zeros(ComplexF64, length(f), length(f)) for _ in 1:K]
    if initial === nothing
        i = f.index[UInt128(2)]
        R[1][i, i] = 1
    else
        R[1] = initial(f)
    end
    R = advance(R, t1)
    correlators = map((green = (d[1], d[1]', -1), density = (d[1]'d[1], d[1]'d[1], 1))) do (Aop, Bop, sign)
        X, now = [sign^(n - 1) .* (Bop * R[n]) for n in 1:K], t1
        values = ComplexF64[]
        for t in times
            X, now = advance(X, t - now), t
            push!(values, sum(sign^(n - 1) * tr(Aop * X[n]) for n in 1:K))
        end
        values
    end
    return correlators
end

"""
    rational_density_errors(density; r, n)

The positive rational density of the appendix for `density` on `[1/2, 1]` at the scale `h = 2^{-n/r}/4`:
number of poles, the constant that the pointwise bound needs in front of `T`, the smallest value of the
rational density over `T`, and its L¹ error with twice that constant.
"""
function rational_density_errors(density; r, n)
    h = 2.0^(-n / r) / 4
    x, w = gauss_legendre(n)
    panels = ceil(Int, log2(1 / 4h))
    z, W = ComplexF64[], ComplexF64[]
    for (corner, direction, orientation) in ((0.5, 1.0 - 0.5im, 1), (1.0, -1.0 - 0.5im, -1)), j in 0:panels-1
        lo, hi = 0.25 * 2.0^-(j + 1), 0.25 * 2.0^-j
        for (y, v) in zip(x, w)
            ζ = corner + direction * ((lo + hi) / 2 + (hi - lo) / 2 * y)
            push!(z, ζ)
            push!(W, orientation * direction * (hi - lo) / 2 * v * (1 + ζ^2) * density(ζ))
        end
    end
    J = ceil(Int, log2(1 / h))
    R(ω) = imag(sum(W ./ (z .- ω))) / π
    T(ω) = h^r * (1 + sum(2 * (2.0^j * h) / ((2.0^j * h)^2 + (ω - s)^2) for s in (0.5, 1.0), j in 0:J))
    G(ω) = 0.5 < ω < 1 ? real(density(complex(ω))) * (1 + ω^2) : 0.0
    distance(ω) = min(abs(ω - 0.5), abs(ω - 1))

    # points and trapezoidal weights, logarithmic in the distance from each edge
    points = Tuple{Float64,Float64}[]
    near = range(log(h * 1e-6), log(0.25), length = 1500)
    far = range(0, log(1e4), length = 1500)
    for s in (0.5, 1.0), side in (-1, 1), u in near
        push!(points, (s + side * exp(u), exp(u) * Base.step(near)))
    end
    for (s, side) in ((0.25, -1), (1.25, 1)), u in far
        push!(points, (s + side * (exp(u) - 1), exp(u) * Base.step(far)))
    end
    values = [(R(ω), T(ω), G(ω), distance(ω) >= h, ω, v) for (ω, v) in points]
    C = maximum((outer ? abs(a - c) : abs(a)) / b for (a, b, c, outer, _, _) in values)
    positivity = minimum((a + 2C * b) / b for (a, b, _, _, _, _) in values)
    error = sum(abs(a + 2C * b - c) / (1 + ω^2) * v for (a, b, c, _, ω, v) in values)
    return (; poles = length(z) + 2(J + 1) + 1, C, positivity, error)
end
