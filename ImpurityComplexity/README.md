# ImpurityComplexity (Lean 4)

Lean 4 / Mathlib proofs for *Complexity of Real-Time Quantum Impurity Dynamics*. The paper's appendix
"Formal verification" lists, for every theorem, proposition and lemma, the Lean theorems that prove it,
what they say, and what is not verified. This file explains how to check the proofs and how to find
your way around.

## Check it

```bash
lake exe cache get              # prebuilt Mathlib
lake build                      # all modules, about 30 minutes on 8 cores
lake env lean Audit.lean        # axioms used by the results of the paper, except Theorems 7 and 8
lake env lean AuditHardness.lean
```

Every line of the audits should read `[propext, Classical.choice, Quot.sound]`, Lean's three standard
axioms. There is no `sorry`. The axioms do not show what a theorem assumes: for that, read its
statement.

## Conventions

- `m = 2 N_orb` counts spin-orbitals, and `P + 1` is the number `p` of folds.
- A model with `L` bath levels is a `DiscreteModel m L`: the levels `ε`, the couplings `V` and the
  impurity Hamiltonian, as finite matrices on the occupation basis (Jordan–Wigner, impurity modes first).
- A continuous bath enters through discrete baths that reproduce the integrals of its density `Γ`
  against test functions up to `ε`; its correlator is their limit (`IsDrivenCorrF`, `IsGroundLimit`).
  The density in Lean is the paper's `Γ/π`.
- Operation counts are lengths of straight-line programs (`Computes`, in `ArithmeticCost`) for a whole
  family of instances. `ComputesRt` also allows square roots. `BitComputes` and `LevelBits` add
  rounding of every step to `2^-b`.
- Some names predate the numbering of the paper: `theorem_two*` is Theorem 4 and `theorem_three*` is
  Theorem 3. Theorem 2 is `gapped_*`.

## Where things are

| Result | Main theorems | Modules |
|---|---|---|
| Theorem 1 | `theorem_one_full`, `theorem_one_cost_smooth_exp`, `theorem_one_level_bits`, and the versions for the analytic class and for β ≥ 0 | `FoldsDrive`, `SmoothCost`, `AnalyticCost`, `ModesBits`, `ThermalZeroBeta*` |
| Theorem 2 | `gapped_closed_form`, `gapped_quasipoly` | `GappedSquaring*` |
| Theorem 3 | `theorem_three`, `theorem_three_cost`, `theorem_three_bits'` | `Quench*`, `BitQuenchThree`, `BitWeights` |
| Theorem 4 | `theorem_two_ground`, `theorem_two_ground_cost`, `theorem_two_ground_bits` | `GroundCluster*`; the continuous model in `ContinuousFock*`, `ContinuousGap*` and `ContinuousGround*` |
| Theorem 5 | `theorem_five_jiang`, `cost_theorem_five_total`, `bits_theorem_five_total` | `Jiang*`, `Statics*`, `CTQMC*` |
| Theorem 6 | `dmft_model_of_nonneg`, `dmft_iterations`, `dmft_converges_L1`, `dmft_full_runtime`, `dmft_unconditional_runtime_bound` | `DMFTFull*`, `DMFTMulti*`, `DMFTUnconditionalRuntime`, `OpenQuestionsDMFT` |
| Theorem 9 | `theorem_nine_boson_quench`, `theorem_nine_boson_static`, `theorem_nine_boson_correlated_ohmic`, `theorem_nine_boson_gapped_poly`, `theorem_nine_continuum_closure` | `OpenQuestionBosonicBath`, `BosonQuenchTheorem`, `BosonCorrelatedTheorem`, `BosonGappedAndBits`, `BosonSemigroupLimit` |
| Prop. 1 | `prop_modes`, `prop_modes_discrete`, `prop_modes_drop` | `ModesSparse*`, `ModesDense*`, `ModesZeroBeta*` |
| Prop. 2 | `gaussian_correlator_cost`, `gaussian_correlator_bits`, `gaussian_finite_beta_quadrature_bound`, `gaussian_finite_beta_correlator_bits` | `GaussianCorrelator*`, `GaussianFiniteBeta`, `GaussianFiniteBetaBits` |
| Prop. 3 (auxiliary) | `aux_representation_driven` | `AuxContinuous*`, `AuxDriven*` |
| Prop. 4 (driven) | `continuum_folds`, `band_folds`, `floquet_folds`, `shapesG_full` | `Driven*`, `Floquet*`, `Shapes*` |
| Prop. 5 (mode lower bound) | `gapless_lorentzian_mode_lower_bound`, `if_mps_poly_bond_dim` | `OpenQuestionsGaplessAndDQC1` |
| Prop. 6 (DMFT beyond) | `counterexampleA_deriv_and_weight`, `lorentzian_pole_pinching_exists`, `dmft_global_quench_quasipoly_beyond_q`, `hubbard_mott_matsubara_contraction_uniform_beta` | `OpenQuestionsDMFT`, `DMFTBeyondContractive` |
| Prop. 7 (DQC1) | `prop_dqc1_qubit` | `Dqc1*`, `PauliCompile`, `PauliHam` |
| Theorems 7 and 8, Props. 8--11 | see `README_HARDNESS.md` | `DQC1Hardness`, `BQPHardness`, `Hardness*`, `TheoremSeven*`, `TheoremEight*`, `ManyFoldClosure`, `MultiOrbitalQMA`, `Boson*`, `SpinBosonSqueezing` |

The lemmas of Sections 3 and 4 are in modules named after them: `ThermalCorrelator` (Lemma 1),
`ThermalContour`, `DMFTFullLemma` and `DMFTLengths` (Lemma 2), `AxisRule` and `ModesSparseMass` (Lemma 3), `QuenchValue`,
`QuenchRule` (Lemmas 4 and 5), `TruncationFull` (Lemma 8), `QuenchCounter`, `QuenchSector`,
`GroundOrbitals`, `ImpurityCommutator`, `RationalDensity`.
