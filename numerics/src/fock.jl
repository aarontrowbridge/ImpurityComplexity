# Two impurity levels and a bath with a bounded number of quanta, in the hole picture.

"States of two impurity levels (bits 0, 1) and bath modes (bits 2, …), with their positions."
struct FockSpace
    states::Vector{UInt128}
    index::Dict{UInt128,Int}
end

"The space with `modes` bath modes and at most `cap` bath quanta."
function fock_space(modes, cap)
    states = UInt128.(0:3)
    layer = [(s, 0) for s in states]
    for _ in 1:cap
        layer = [(s | (UInt128(1) << (j + 1)), j) for (s, last) in layer for j in last+1:modes]
        append!(states, first.(layer))
    end
    return FockSpace(states, Dict(s => i for (i, s) in enumerate(states)))
end

Base.length(f::FockSpace) = length(f.states)

"Annihilation operator of `bit`."
function lowering(f::FockSpace, bit)
    rows, cols, values = Int[], Int[], Float64[]
    for (i, s) in enumerate(f.states)
        (s >> bit) & 1 == 1 || continue
        push!(rows, f.index[s⊻(UInt128(1)<<bit)])
        push!(cols, i)
        push!(values, isodd(count_ones(s & ((UInt128(1) << bit) - 1))) ? -1.0 : 1.0)
    end
    return sparse(rows, cols, values, length(f), length(f))
end

"Number of bath quanta of every state."
quanta(f::FockSpace) = [count_ones(s >> 2) for s in f.states]

"`Σ g_j d† b_j + h.c.` for particle modes, `Σ g_j d† b_j† + h.c.` for hole modes."
function hybridization(d, b, g; particle)
    B = sum(g[j] * b[j] for j in eachindex(b))
    X = particle ? d' * B : B * d
    return X + X'
end

"The two correlators used below: `<d(t) d†(t')>` and `<n(t) n(t')>` as pairs (A, B)."
observables(d) = (green = (d, sparse(d')), density = (d'd, d'd))

"Hamiltonian of the impurity with one particle and one hole channel of the same energies and couplings."
function two_channel_hamiltonian(f::FockSpace, energies, couplings)
    n = length(energies)
    d = [lowering(f, b) for b in 0:1]
    H = ComplexF64.(impurity_hamiltonian(d...))
    for (channel, particle) in ((0, true), (1, false))
        b = [lowering(f, 1 + channel * n + j) for j in 1:n]
        H += hybridization(d[1], b, couplings; particle) + sum(energies[j] * b[j]'b[j] for j in 1:n)
    end
    return H, d
end

"""
    quench_reference(energies, couplings, cap, times, t′)

Correlators after a quench from the empty bath with level 2 filled, in the space with at most `cap`
quanta, and the largest tails beyond `K = 1, …, cap` quanta along the way.
"""
function quench_reference(energies, couplings, cap, times, t1)
    f = fock_space(2length(energies), cap)
    H, d = two_channel_hamiltonian(f, energies, couplings)
    N = quanta(f)
    ψ = zeros(ComplexF64, length(f))
    ψ[f.index[UInt128(2)]] = 1
    ψ = expmv(-im * H, t1, ψ)
    return map(observables(d[1])) do (A, B)
        left, right, now = ψ, B * ψ, t1
        values, tails = ComplexF64[], zeros(cap)
        for t in times
            left, right = expmv(-im * H, t - now, left), expmv(-im * H, t - now, right)
            now = t
            push!(values, dot(left, A * right))
            tails = max.(tails, [max(norm(left[N.>=K]), norm(right[N.>=K])) for K in 1:cap])
        end
        (; values, tails)
    end
end
