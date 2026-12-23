import Lake
open Lake DSL

package «ImpurityComplexity» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]
  -- Mathlib uses Lean's module system and this package does not; without this line Lake repeats a
  -- warning along every chain of imports, gigabytes of it, and runs out of memory
  allowNonModules := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

@[default_target]
lean_lib «ImpurityComplexity» where
  roots := #[`ImpurityComplexity]
