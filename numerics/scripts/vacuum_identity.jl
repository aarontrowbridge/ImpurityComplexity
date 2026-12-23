# The time-slice vacuum identity behind Proposition 2 (exact auxiliary representation), with random
# parameters. It is proved in Lean as `AuxModes.vacuum_identity`.
using ImpurityNumerics, Printf

for N in 2:4
    @printf("N = %d time slices: error %.1e\n", N, vacuum_identity_error(N))
end
