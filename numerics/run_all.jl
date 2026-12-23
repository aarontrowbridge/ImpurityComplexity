# Runs every script and writes its output to results/NAME.log.
#   julia --project=. run_all.jl [names...]      all scripts, or only the named ones
#   JOBS=3 julia --project=. run_all.jl          three at a time
const ALL = ["vacuum_identity", "auxiliary_bath", "driven_impurity", "driven_levels", "peierls_band", "gaussian_bath",
    "gaussian_finite_beta", "kernel_ranks", "gapped_discrete", "pseudomodes", "correlated_ground_state", "static_continuation"]

names = isempty(ARGS) ? ALL : ARGS
unknown = setdiff(names, ALL)
isempty(unknown) || error("unknown script: $(join(unknown, ", ")); choose from $(join(ALL, ", "))")

using ImpurityNumerics    # precompile once
environment = ("OPENBLAS_NUM_THREADS" => "1", "JULIA_NUM_THREADS" => "1")
failed = String[]
asyncmap(names; ntasks = parse(Int, get(ENV, "JOBS", "1"))) do name
    log = joinpath(@__DIR__, "results", "$name.log")
    command = `$(Base.julia_cmd()) --startup-file=no --project=$(@__DIR__) $(joinpath(@__DIR__, "scripts", "$name.jl"))`
    seconds = @elapsed ok = success(pipeline(addenv(command, environment...); stdout = log, stderr = log))
    ok || push!(failed, name)
    println(rpad(name, 26), ok ? "done" : "FAILED", " in ", round(Int, seconds), " s")
end
isempty(failed) || exit(1)
