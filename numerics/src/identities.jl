# Two small checks: the rank of the bath kernel across a time cut, and the time-slice vacuum identity.

"""
    kernel_ranks(t; β, tolerances)

Numerical ranks of the real-time blocks of the correlation function of a box bath on `[-1, 1]`:
`unfolded` for a cut at the turning point `t`, `folded` for a cut of the folded contour at `t/2` with
both branches and the imaginary leg.
"""
function kernel_ranks(t; β = 10.0, tolerances = (1e-3, 1e-6), points = 500)
    x, w = gauss_legendre(1200)
    greater, lesser = w ./ (1 .+ exp.(-β .* x)) ./ 2π, w ./ (1 .+ exp.(β .* x)) ./ 2π
    s = ((1:points) .- 0.5) .* t ./ points
    τ = ((1:100) .- 0.5) .* β / 100
    block(a, b, weight) = (cis.(-a * x') .* weight') * cis.(x * b')
    imaginary(a) = (cis.(-a * x') .* lesser') * exp.(x * τ')
    late, early = s[points÷2+1:end], s[1:points÷2]
    rank_of(B) = (σ = svdvals(B); [count(>(ε * maximum(abs, B) * size(B, 1)), σ) for ε in tolerances])
    folded = hcat(block(late, early, greater), block(late, early, lesser), imaginary(late))
    return (; unfolded = rank_of(block(s, s, greater)), folded = rank_of(folded))
end

"""
    vacuum_identity_error(N)

The identity `<0|T_N ⋯ T_1|0> = exp(-Σ_{b<a} x̄_a α_a λ^{a-b} β_b y_b)` for the time slices
`T_a = λ^{f†f} exp(-β_a f† y_a) exp(α_a x̄_a f)`, with Grassmann generators represented by fermionic
creation operators and random `α, β`.
"""
function vacuum_identity_error(N; λ = 0.7cis(0.4), rng = Xoshiro(1))
    modes = 2N + 1
    f = Matrix(annihilator(1, modes))
    x̄ = [Matrix(annihilator(1 + a, modes)') for a in 1:N]
    y = [Matrix(annihilator(1 + N + a, modes)') for a in 1:N]
    α, β = randn(rng, ComplexF64, N), randn(rng, ComplexF64, N)
    product = Matrix{ComplexF64}(I, 2^modes, 2^modes)
    for a in 1:N
        product = (I + (λ - 1) * f'f) * exp(-β[a] * f' * y[a]) * exp(α[a] * x̄[a] * f) * product
    end
    exponent = sum(-α[a] * λ^(a - b) * β[b] * x̄[a] * y[b] for a in 1:N for b in 1:a-1)
    P = f * f'
    return maximum(abs, P * product * P - exp(exponent) * P)
end
