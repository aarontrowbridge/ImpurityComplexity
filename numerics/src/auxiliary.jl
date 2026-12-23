# The auxiliary bath of Section 3.4 and its reference, exact diagonalization.
#
# The impurity has two levels, and the first one couples to the bath. The system starts in the
# thermal state of the undriven Hamiltonian. For s ≥ 0 the impurity, the coupling amplitude λ(s)
# and the bath levels may be driven, piecewise constant on steps of length `step`. Both functions
# return the correlators <d(t) d†(t')> and <n(t) n(t')> of the first level as the two columns of a
# matrix, one row per time t.

"A drive for `s ≥ 0`: `impurity(s)` gives the keywords of `impurity_hamiltonian`, `coupling(s)` is λ(s)."
struct Protocol{I,L}
    impurity::I
    coupling::L
    step::Float64
end

"No drive."
const EQUILIBRIUM = Protocol(s -> (; U = 2.0, hopping = 0.4, level = -0.7), s -> 1.0, 0.25)

at(x::AbstractVector, s) = x
at(x, s) = x(s)

step_index(p::Protocol, t) = round(Int, t / p.step)
midpoint(p::Protocol, k) = (k - 0.5) * p.step

fermi(ω, β) = 1 / (1 + exp(β * ω))

"""
    exact_correlators(levels, weights, β, t′, times; protocol)

Exact diagonalization, in blocks of fixed particle number. `levels` are the bath energies, a
vector or a function of time, and `weights` the squared couplings.
"""
function exact_correlators(levels, weights, β, t1, times; protocol = EQUILIBRIUM)
    modes = 2 + length(weights)
    d = [annihilator(k, modes) for k in 1:modes]
    bath = d[3:end]
    B = sum(sqrt(w) * b for (w, b) in zip(weights, bath))
    number = round.(Int, diag(sum(x'x for x in d)))
    blocks = [findall(==(n), number) for n in 0:modes]
    diagonalize(H) = [eigen(Hermitian(Matrix(H[I, I]))) for I in blocks]
    hamiltonian(himp, λ, ε) = himp + sum(e * b'b for (e, b) in zip(ε, bath)) + λ * d[1]'B + conj(λ) * B'd[1]

    F = diagonalize(hamiltonian(impurity_hamiltonian(d[1], d[2]), 1.0, at(levels, 0.0)))
    E0 = minimum(minimum(f.values) for f in F)
    Z = sum(sum(exp.(-β .* (f.values .- E0))) for f in F)
    ρ = [f.vectors * Diagonal(exp.(-β .* (f.values .- E0)) ./ Z) * f.vectors' for f in F]

    U = [[Matrix{ComplexF64}(I, length(b), length(b)) for b in blocks]]    # U[k + 1]: k steps
    for k in 1:step_index(protocol, maximum(times))
        s = midpoint(protocol, k)
        F = diagonalize(hamiltonian(impurity_hamiltonian(d[1], d[2]; protocol.impurity(s)...), protocol.coupling(s), at(levels, s)))
        push!(U, [f.vectors * (cis.(-protocol.step .* f.values) .* (f.vectors' * u)) for (f, u) in zip(F, U[end])])
    end

    # Tr(ρ U(t)† A U(t) U(t')† B U(t')), where B adds `shift` particles
    function correlator(A, B, shift, t)
        a, b = U[step_index(protocol, t)+1], U[step_index(protocol, t1)+1]
        value = 0.0im
        for n in 1:modes+1
            m = n + shift
            1 <= m <= modes + 1 || continue
            left = ρ[n] * (a[n]' * (A[blocks[n], blocks[m]] * a[m]))
            right = b[m]' * (B[blocks[m], blocks[n]] * b[n])
            value += sum(transpose(left) .* right)
        end
        return value
    end
    n1 = d[1]'d[1]
    return hcat([correlator(d[1], sparse(d[1]'), 1, t) for t in times], [correlator(n1, n1, 0, t) for t in times])
end

"""
    auxiliary_correlators(nodes, weights, β, t′, times; protocol)

The formula `<1,0| A V(t,t′) B V(t′,0) exp(β G_M) |1,0> / <1,0| exp(β G_M) |1,0>` with one pair of
auxiliary modes per node. `nodes` are complex frequencies in the closed lower half plane, a vector
or a function of time; the Fermi factors and the imaginary leg use their values at `s = 0`.
Also returns the dimension and the largest `‖<1,0| G_R(s)‖`, which should vanish.
"""
function auxiliary_correlators(nodes, weights, β, t1, times; protocol = EQUILIBRIUM)
    M = length(weights)
    ω0 = at(nodes, 0.0)
    d = [annihilator(k, 2) for k in 1:2]
    parity = kron(SIGN, SIGN)
    twist = kron(parity, parity)
    aux_dim = 2^(2M)
    lift(X) = kron(eye(aux_dim), X)
    left(X) = kron(eye(4), X)
    right(X) = kron(sparse(transpose(X)), eye(4))
    a = [kron(annihilator(k, 2M), twist) for k in 1:2M]

    o, o⁺ = d[1], sparse(d[1]')
    d₊, d̄₊ = lift(left(o)), lift(left(o⁺))
    d₋, d̄₋ = lift(twist * right(o)), lift(twist * right(o⁺))

    G_M = ComplexF64.(-lift(left(impurity_hamiltonian(d...))))
    for m in 1:M
        f, g, ω, W, n = a[m], a[M+m], ω0[m], weights[m], fermi(ω0[m], β)
        G_M += -ω * f'f - im * d̄₊ * f + im * W * (1 - n) * f' * d₊
        G_M += conj(ω) * g'g - im * d₊ * g + im * conj(W * n) * g' * d̄₊
    end
    function build(himp, λ, ω)
        H = impurity_hamiltonian(d...; himp...)
        G = -im * lift(left(H) - right(H))
        for m in 1:M
            f, g, W, n = a[m], a[M+m], weights[m], fermi(ω0[m], β)
            G += -im * ω[m] * f'f + λ * (d̄₊ - d̄₋) * f - conj(λ) * W * f' * ((1 - n) * d₊ + n * d₋)
            G += im * conj(ω[m]) * g'g + conj(λ) * (d₊ - d₋) * g - λ * conj(W) * g' * (conj(n) * d̄₊ + (1 - conj(n)) * d̄₋)
        end
        return G
    end
    cache = Dict{Any,Any}()
    function generator(k)
        s = midpoint(protocol, k)
        key = (protocol.impurity(s), protocol.coupling(s), at(nodes, s))
        return get!(() -> build(key...), cache, key)
    end

    vacuum = zeros(ComplexF64, aux_dim)
    vacuum[1] = 1
    bra = kron(vacuum, vec(Matrix{ComplexF64}(I, 4, 4)))
    state = expmv(G_M, β, bra)
    Z = dot(bra, state)
    leak = 0.0
    function advance(x, from, to)
        for k in from+1:to
            G = generator(k)
            leak = max(leak, norm(G' * bra))
            x = expmv(G, protocol.step, x)
        end
        return x
    end

    k1 = step_index(protocol, t1)
    state = advance(state, 0, k1)
    C = zeros(ComplexF64, length(times), 2)
    for (j, (A, B)) in enumerate(((o, o⁺), (o⁺ * o, o⁺ * o)))
        x, k = lift(left(B)) * state, k1
        for (i, t) in enumerate(times)
            x = advance(x, k, step_index(protocol, t))
            k = step_index(protocol, t)
            C[i, j] = dot(bra, lift(left(A)) * x) / Z
        end
    end
    return C, (; dimension = length(bra), leak)
end
