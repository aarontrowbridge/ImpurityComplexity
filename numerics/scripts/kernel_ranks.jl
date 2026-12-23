# Numerical rank of the bath correlation function across a cut of the contour: it grows like Dt/π without
# folding and stays bounded on the folded contour. Box bath, βD = 10; remark after Lemma 3.
using ImpurityNumerics, Printf

println("  Dt    Dt/π   unfolded (tolerance 1e-3, 1e-6)   folded (1e-3, 1e-6)")
for t in (25, 50, 100, 200, 400)
    r = kernel_ranks(t)
    @printf("%4d   %5.1f   %3d  %3d                          %3d  %3d\n", t, t / π, r.unfolded..., r.folded...)
end
