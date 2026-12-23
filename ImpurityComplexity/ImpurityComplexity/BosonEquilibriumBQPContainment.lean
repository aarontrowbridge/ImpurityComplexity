import ImpurityComplexity.Dqc1Qubit
import ImpurityComplexity.BosonEquilibriumHardness

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Self-Contained BQP Containment for Bosonic Equilibrium Green's Functions (Proposition 11(c))

This module proves self-contained $\mathsf{BQP}$ containment — upgrading Proposition 11(c) from
$\mathsf{BQP}$-hardness (`BosonEquilibriumHardness.lean`) to **full $\mathsf{BQP}$-completeness**
— for the strictly time-independent equilibrium single-particle greater Green's function
`G^>_{out,in}(T) = Tr(ρ_β(H) e^{i H T} a_out e^{-i H T} a_in†)`
of positive-frequency gapped / Kerr-stabilized discrete bosonic impurity models, using explicit
`Qubit.Gate` Trotter circuits with `b`-bit rounded `R_z` angles and Born-rule Hadamard-test
measurements.

## Proof Architecture

1. **Part 1 — Unbounded Bosonic Fock Partition Tail & Finite-Dimensional Gibbs-to-Vacuum Bound**:
   - `boson_unbounded_gibbs_tail` and `boson_unbounded_gibbs_tail_of_beta`: exact geometric
     partition-function excess bound `((1 - exp (-β Δ))⁻¹)^N - 1 ≤ 2 N exp (-β Δ)` on the full
     infinite-dimensional bosonic Fock space.
   - `gibbs_vacuum_trace_bound` and `boson_gibbs_vacuum_approx`: operator-level trace-distance
     bound between the thermal Gibbs state `ρ_β(H)` and the vacuum projector `|0⟩⟨0|` for any
     Hermitian vacuum-gapped Hamiltonian (`H |0⟩ = 0`, spectral gap `≥ Δ > 0` on `|0⟩⊥`), plus
     exact reduction of the vacuum Green's function to `(e^{-i H T}) (singleBool out) (singleBool inp)`.

2. **Part 2 — Explicit Pauli-Sum `Qubit.Gate` Trotter Circuit with `b`-Bit Rounded `R_z`**:
   - `BosonPauliHam N`: Pauli-decomposed `N`-mode bosonic Hamiltonian on `Op 0 N`.
   - `bosonStepC`, `bosonMidC`, `bosonTrotterCirc`: explicit `List (Qubit.Gate 0 N)` Trotter
     circuit compiled from `Qubit.rotC` and `Qubit.Gate.rnd b`.
   - `bosonTrotterCirc_length` (`≤ 6 * r * S * N`) and `bosonTrotterCirc_error`
     (`≤ 2 * (lam * T)^2 / r + r * S / (4 * 2^b)`).

3. **Part 3 — Born-Rule Hadamard-Test Estimator & General Bosonic BQP Containment**:
   - `hadamardReProb`, `hadamardImProb`, `boson_hadamard_born_spec`: exact Born probabilities
     `(1 + Re ⟨0|W|0⟩) / 2` and `(1 + Im ⟨0|W|0⟩) / 2` in `[0, 1]` for any unitary `W : Op 0 N`.
   - `bosonHadamardMeasure`, `bosonGreenEst`: explicit `Measure.infinitePi` Bernoulli product law
     and complex Hadamard-test estimator tracking the scalar phase `e^{-i E₀ T}`.
   - `boson_equilibrium_bqp_containment_general` and `boson_equilibrium_bqp_containment_bool`:
     explicit polynomial `r, b, M, W_circ.length` achieving error `≤ ε` with probability `≥ 2 / 3`.

4. **Part 4 — Exact Bosonic Pauli Decompositions, Prop. 11(c) BQP-Completeness, & Witnesses**:
   - Exact Pauli decompositions of `n_p` (1 term), `a_p† a_q + h.c.` (2 terms), 3-wave mixing
     (4 terms), 4-wave mixing (8 terms), and arbitrary complex Pauli-string algebras `CPauliList N`.
   - Exact polynomial Pauli decomposition of `fixedBosonImpurity12` and `H_bos` from
     `BosonEquilibriumHardness` (`boson_pauli_decomp_exact`).
   - `boson_equilibrium_bqp_containment_for_hardness`,
     `prop_eleven_c_boson_bqp_completeness_pair`,
     `boson_equilibrium_bqp_containment_witness`, and
     `boson_equilibrium_bqp_completeness_witness`.
-/

namespace ImpurityComplexity.BosonEquilibriumBQPContainment

open Complex Matrix BigOperators MeasureTheory ProbabilityTheory NormedSpace
open ImpurityComplexity ImpurityComplexity.Qubit ImpurityComplexity.BosonEquilibrium
open ImpurityComplexity.DiscreteModel ImpurityComplexity.Exchange
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-! ## Part 1: Unbounded Bosonic Fock Tail & Finite-Dimensional Gibbs-to-Vacuum Bound -/

section Part1GibbsBounds

private lemma bernoulli_sub_pow (N : ℕ) {x : ℝ} (hx1 : x ≤ 1) :
    1 - (N : ℝ) * x ≤ (1 - x) ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hexp : (1 - (k : ℝ) * x) * (1 - x) = 1 - ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 := by ring
    have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    linarith

/-- **Part 1a — Full Infinite-Dimensional Unbounded Bosonic Fock Partition Bound**:
    For `N` bosonic modes with mode gap `Δ > 0` at inverse temperature `β > 0`, whenever
    `N * exp (-(β * Δ)) ≤ 1 / 2`, the exact unbounded bosonic partition-function excess
    `Z_∞(β) - 1 = (1 - exp (-β Δ))^{-N} - 1` satisfies
    `((1 - exp (-(β * Δ)))⁻¹) ^ N - 1 ≤ 2 * N * exp (-(β * Δ))`. -/
theorem boson_unbounded_gibbs_tail (N : ℕ) {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (hsmall : (N : ℝ) * Real.exp (-(β * Δ)) ≤ 1 / 2) :
    ((1 - Real.exp (-(β * Δ)))⁻¹) ^ N - 1 ≤ 2 * (N : ℝ) * Real.exp (-(β * Δ)) := by
  set x : ℝ := Real.exp (-(β * Δ))
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_lt1 : x < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hbern : 1 - (N : ℝ) * x ≤ (1 - x) ^ N := bernoulli_sub_pow N hx_lt1.le
  have hden_pos : 0 < 1 - (N : ℝ) * x := by linarith
  have hinv_le : ((1 - x) ^ N)⁻¹ ≤ (1 - (N : ℝ) * x)⁻¹ := inv_anti₀ hden_pos hbern
  have hstep : (1 - (N : ℝ) * x)⁻¹ - 1 ≤ 2 * (N : ℝ) * x := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hden_pos]
    nlinarith [mul_nonneg (Nat.cast_nonneg N) hx_pos.le]
  rw [inv_pow]
  linarith

/-- **Corollary — Logarithmic Inverse Temperature Suffices for Unbounded Bosonic Gibbs Tail**:
    For `1 ≤ N`, `Δ > 0`, `δ ∈ (0, 1]`, and `β ≥ Real.log (2 * N / δ) / Δ`, we have
    `((1 - exp (-(β * Δ)))⁻¹) ^ N - 1 ≤ δ`. -/
theorem boson_unbounded_gibbs_tail_of_beta {N : ℕ} (hN : 1 ≤ N) {β Δ δ : ℝ}
    (hΔ : 0 < Δ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : Real.log (2 * (N : ℝ) / δ) / Δ ≤ β) :
    ((1 - Real.exp (-(β * Δ)))⁻¹) ^ N - 1 ≤ δ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have harg : 1 < 2 * (N : ℝ) / δ := by
    rw [one_lt_div hδ0]; linarith
  have hlog_pos : 0 < Real.log (2 * (N : ℝ) / δ) := Real.log_pos harg
  have hβ_pos : 0 < β := lt_of_lt_of_le (div_pos hlog_pos hΔ) hβ
  have hβΔ : Real.log (2 * (N : ℝ) / δ) ≤ β * Δ := (div_le_iff₀ hΔ).mp hβ
  have hexp : Real.exp (-(β * Δ)) ≤ δ / (2 * (N : ℝ)) := by
    have h1 : 2 * (N : ℝ) / δ ≤ Real.exp (β * Δ) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (N : ℝ) / δ)]
      exact Real.exp_le_exp.mpr hβΔ
    rw [Real.exp_neg]
    calc (Real.exp (β * Δ))⁻¹ ≤ (2 * (N : ℝ) / δ)⁻¹ := inv_anti₀ (by positivity) h1
      _ = δ / (2 * (N : ℝ)) := by rw [inv_div]
  have hNx : (N : ℝ) * Real.exp (-(β * Δ)) ≤ δ / 2 := by
    calc (N : ℝ) * Real.exp (-(β * Δ))
        ≤ (N : ℝ) * (δ / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = δ / 2 := by field_simp
  have htail := boson_unbounded_gibbs_tail N hβ_pos hΔ (by linarith)
  linarith

section FiniteDimGibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectral_heat {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ V : Matrix ι ι ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      H = V * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Vᴴ ∧
      ∀ z : ℂ, heat H z = V * Matrix.diagonal (fun i => Complex.exp (-z * hH.eigenvalues i)) * Vᴴ := by
  set V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have h2 : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have h1 : Vᴴ * V = 1 := mul_eq_one_comm.mp h2
  have hinv : V⁻¹ = Vᴴ := Matrix.inv_eq_right_inv h2
  have hs : H = V * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Vᴴ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  refine ⟨V, h1, h2, hs, fun z => ?_⟩
  have he : z • -H = V * Matrix.diagonal (fun i => -z * hH.eigenvalues i) * V⁻¹ := by
    have hd : (Matrix.diagonal fun i => -z * (hH.eigenvalues i : ℂ)) =
        (-z) • Matrix.diagonal fun i => (hH.eigenvalues i : ℂ) := by
      rw [← Matrix.diagonal_smul]; rfl
    rw [hinv, hd, Matrix.mul_smul, Matrix.smul_mul, ← hs, smul_neg, neg_smul]
  rw [heat, he, Matrix.exp_conj _ _ ⟨⟨V, Vᴴ, h2, h1⟩, rfl⟩, Matrix.exp_diagonal, hinv]
  congr 3
  funext i
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

lemma heat_mulVec_vac_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i₀ : ι)
    (hvac : H *ᵥ (fockBasisVec i₀).ofLp = 0) (z : ℂ) :
    heat H z *ᵥ (fockBasisVec i₀).ofLp = (fockBasisVec i₀).ofLp := by
  obtain ⟨V, hV1, hV2, hH_eq, hheat_eq⟩ := spectral_heat hH
  have hDv : (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) *ᵥ (Vᴴ *ᵥ (fockBasisVec i₀).ofLp) = 0 := by
    have h1 : Vᴴ *ᵥ (H *ᵥ (fockBasisVec i₀).ofLp) = 0 := by rw [hvac, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec] at h1
    have hVH : Vᴴ * H = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Vᴴ := by
      conv_lhs => rw [hH_eq]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV1, Matrix.one_mul]
    rw [hVH, ← Matrix.mulVec_mulVec] at h1
    exact h1
  have hexp_v : Matrix.diagonal (fun i => Complex.exp (-z * (hH.eigenvalues i : ℂ))) *ᵥ
      (Vᴴ *ᵥ (fockBasisVec i₀).ofLp) = Vᴴ *ᵥ (fockBasisVec i₀).ofLp := by
    ext i
    have hi := congrFun hDv i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with hlam | hv
    · simp [hlam]
    · simp [hv]
  rw [hheat_eq z, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hexp_v,
    Matrix.mulVec_mulVec, hV2, Matrix.one_mulVec]

lemma fockEvol_mulVec_vac_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i₀ : ι)
    (hvac : H *ᵥ (fockBasisVec i₀).ofLp = 0) (T : ℝ) :
    fockEvol H T *ᵥ (fockBasisVec i₀).ofLp = (fockBasisVec i₀).ofLp :=
  heat_mulVec_vac_zero hH i₀ hvac (I * (T : ℂ))

private lemma heat_sub_rankOneProj_posSemidef {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (i₀ : ι) (hvac : H *ᵥ (fockBasisVec i₀).ofLp = 0) (β : ℝ) :
    (heat H (β : ℂ) - rankOneProj (fockBasisVec i₀)).PosSemidef := by
  have hheat_herm : (heat H (β : ℂ)).IsHermitian := heat_isHermitian H hH β
  have hP0_herm : (rankOneProj (fockBasisVec i₀)).IsHermitian := by
    rw [Matrix.IsHermitian, rankOneProj_fockBasisVec, Matrix.diagonal_conjTranspose]
    congr 1; funext a; by_cases ha : a = i₀ <;> simp [ha]
  have hheat_psd : (heat H (β : ℂ)).PosSemidef := by
    have hmul : heat H (β : ℂ) = (heat H ((β / 2 : ℝ) : ℂ))ᴴ * heat H ((β / 2 : ℝ) : ℂ) := by
      rw [heat_isHermitian H hH (β / 2), ← heat_mul_self_half]
    rw [hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hheat_herm.sub hP0_herm, fun x => ?_⟩
  let x_perp : ι → ℂ := Function.update x i₀ 0
  have hx_split : x = x i₀ • (fockBasisVec i₀).ofLp + x_perp := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [fockBasisVec, x_perp]
    · simp [fockBasisVec, x_perp, hi]
  have hP0_vac : rankOneProj (fockBasisVec i₀) *ᵥ (fockBasisVec i₀).ofLp = (fockBasisVec i₀).ofLp := by
    rw [rankOneProj_fockBasisVec]
    ext i; by_cases hi : i = i₀ <;> simp [Matrix.mulVec_diagonal, fockBasisVec, hi]
  have hP0_perp : rankOneProj (fockBasisVec i₀) *ᵥ x_perp = 0 := by
    rw [rankOneProj_fockBasisVec]
    ext i; by_cases hi : i = i₀ <;> simp [Matrix.mulVec_diagonal, x_perp, hi]
  have hdiff_vac : (heat H (β : ℂ) - rankOneProj (fockBasisVec i₀)) *ᵥ (fockBasisVec i₀).ofLp = 0 := by
    rw [Matrix.sub_mulVec, heat_mulVec_vac_zero hH i₀ hvac β, hP0_vac, sub_self]
  have hdiff_x : (heat H (β : ℂ) - rankOneProj (fockBasisVec i₀)) *ᵥ x =
      heat H (β : ℂ) *ᵥ x_perp := by
    rw [hx_split, Matrix.mulVec_add, Matrix.mulVec_smul, hdiff_vac, smul_zero, zero_add,
      Matrix.sub_mulVec, hP0_perp, sub_zero]
  have hstar_vac : star (fockBasisVec i₀).ofLp ⬝ᵥ (heat H (β : ℂ) *ᵥ x_perp) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    have hvecM : star (fockBasisVec i₀).ofLp ᵥ* heat H (β : ℂ) = star (fockBasisVec i₀).ofLp := by
      have h := congrArg star (heat_mulVec_vac_zero hH i₀ hvac β)
      rwa [Matrix.star_mulVec, hheat_herm.eq] at h
    rw [hvecM]
    simp only [dotProduct, Pi.star_apply, fockBasisVec, WithLp.ofLp_toLp]
    rw [Finset.sum_eq_single i₀]
    · simp [x_perp]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hquad : star x ⬝ᵥ ((heat H (β : ℂ) - rankOneProj (fockBasisVec i₀)) *ᵥ x) =
      star x_perp ⬝ᵥ (heat H (β : ℂ) *ᵥ x_perp) := by
    rw [hdiff_x]
    conv_lhs => rw [hx_split]
    rw [star_add, add_dotProduct, star_smul, smul_dotProduct, hstar_vac, smul_zero, zero_add]
  rw [hquad]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hheat_psd).2 x_perp

private lemma partitionFn_re_le_of_gap {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (i₀ : ι) {Δ β : ℝ} (hΔ : 0 ≤ Δ) (hβ : 0 ≤ β)
    (hvac : H *ᵥ (fockBasisVec i₀).ofLp = 0)
    (hgap : ∀ ψ : EuclideanSpace ℂ ι, ψ i₀ = 0 →
      Δ * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H ψ)).re) :
    (partitionFn H β).re ≤ 1 + ((Fintype.card ι - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) := by
  obtain ⟨V, hV1, _, hH_eq, hheat_eq⟩ := spectral_heat hH
  have htr : (partitionFn H β).re = ∑ k : ι, Real.exp (-(β * hH.eigenvalues k)) := by
    unfold partitionFn
    rw [hheat_eq (β : ℂ), Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV1, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show -(β : ℂ) * (hH.eigenvalues k : ℂ) = ((-(β * hH.eigenvalues k) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
  let e : ι → EuclideanSpace ℂ ι := fun k => WithLp.toLp 2 (fun j => V j k)
  have he_inner : ∀ a b : ι, @inner ℂ _ _ (e a) (e b) = if a = b then 1 else 0 := fun a b => by
    have h := congrFun (congrFun hV1 a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simpa [e, dotProduct, Matrix.conjTranspose_apply] using h
  have he_norm : ∀ k : ι, ‖e k‖ = 1 := fun k => by
    have h1 := he_inner k k
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖e k‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re h1
      simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using hre
    nlinarith [norm_nonneg (e k)]
  have he_eig : ∀ k : ι, Matrix.toEuclideanLin H (e k) = (hH.eigenvalues k : ℂ) • e k := fun k => by
    ext j
    change (H *ᵥ (e k).ofLp) j = (hH.eigenvalues k : ℂ) * V j k
    have hmul : H * V = V * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
      conv_lhs => rw [hH_eq]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hV1, Matrix.mul_one]
    have hj := congrFun (congrFun hmul j) k
    rw [Matrix.mul_diagonal] at hj
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, e, mul_comm] using hj
  have heig_nonneg : ∀ k : ι, 0 ≤ hH.eigenvalues k := by
    intro k
    let v_perp : EuclideanSpace ℂ ι := WithLp.toLp 2 (Function.update (e k).ofLp i₀ 0)
    have hvp0 : v_perp i₀ = 0 := by simp [v_perp]
    have hsplit : (e k).ofLp = (e k i₀) • (fockBasisVec i₀).ofLp + v_perp.ofLp := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [fockBasisVec, v_perp]
      · simp [fockBasisVec, v_perp, hj]
    have hHv : H *ᵥ (e k).ofLp = H *ᵥ v_perp.ofLp := by
      rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, hvac, smul_zero, zero_add]
    have hstar_vac : star (fockBasisVec i₀).ofLp ⬝ᵥ (H *ᵥ v_perp.ofLp) = 0 := by
      rw [Matrix.dotProduct_mulVec]
      have h0 : star (fockBasisVec i₀).ofLp ᵥ* H = 0 := by
        have := congrArg star hvac
        rwa [Matrix.star_mulVec, hH.eq, star_zero] at this
      rw [h0, zero_dotProduct]
    have hquad : @inner ℂ _ _ (e k) (Matrix.toEuclideanLin H (e k)) =
        @inner ℂ _ _ v_perp (Matrix.toEuclideanLin H v_perp) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      rw [dotProduct_comm _ (star (e k).ofLp), dotProduct_comm _ (star v_perp.ofLp)]
      change star (e k).ofLp ⬝ᵥ (H *ᵥ (e k).ofLp) = star v_perp.ofLp ⬝ᵥ (H *ᵥ v_perp.ofLp)
      rw [hHv]
      conv_lhs => rw [hsplit]
      rw [star_add, add_dotProduct, star_smul, smul_dotProduct, hstar_vac, smul_zero, zero_add]
    have hre1 : (@inner ℂ _ _ (e k) (Matrix.toEuclideanLin H (e k))).re = hH.eigenvalues k := by
      rw [he_eig k, inner_smul_right, he_inner k k, ite_eq_left rfl, mul_one, Complex.ofReal_re]
    rw [← hre1, hquad]
    exact le_trans (mul_nonneg hΔ (sq_nonneg _)) (hgap v_perp hvp0)
  have hat_most_one : ∀ k₁ k₂ : ι, hH.eigenvalues k₁ < Δ → hH.eigenvalues k₂ < Δ → k₁ = k₂ := by
    intro k₁ k₂ h1 h2
    by_contra hne
    have hne1 : e k₁ i₀ ≠ 0 := by
      intro hz
      have hg := hgap (e k₁) hz
      rw [he_norm k₁, one_pow, mul_one, he_eig k₁, inner_smul_right, he_inner k₁ k₁,
        ite_eq_left rfl, mul_one, Complex.ofReal_re] at hg
      linarith
    have hne2 : e k₂ i₀ ≠ 0 := by
      intro hz
      have hg := hgap (e k₂) hz
      rw [he_norm k₂, one_pow, mul_one, he_eig k₂, inner_smul_right, he_inner k₂ k₂,
        ite_eq_left rfl, mul_one, Complex.ofReal_re] at hg
      linarith
    set c₁ : ℂ := e k₂ i₀
    set c₂ : ℂ := e k₁ i₀
    let w : EuclideanSpace ℂ ι := c₁ • e k₁ - c₂ • e k₂
    have hw0 : w i₀ = 0 := by
      change c₁ * e k₁ i₀ - c₂ * e k₂ i₀ = 0
      dsimp only [c₁, c₂]; ring
    have hw_norm_sq : ‖w‖ ^ 2 = ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 := by
      have h12 : @inner ℂ _ _ (e k₁) (e k₂) = 0 := by rw [he_inner, ite_eq_right hne]
      have h21 : @inner ℂ _ _ (e k₂) (e k₁) = 0 := by rw [he_inner, ite_eq_right (Ne.symm hne)]
      have hww : @inner ℂ _ _ w w = ((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [w]
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          he_inner k₁ k₁, he_inner k₂ k₂, ite_eq_left rfl, ite_eq_left rfl, h12, h21]
        simp only [mul_one, mul_zero, sub_zero, zero_sub, sub_neg_eq_add,
          Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow]
      have hre := congrArg Complex.re hww
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_re] at hre
      exact_mod_cast hre
    have hw_H : (@inner ℂ _ _ w (Matrix.toEuclideanLin H w)).re =
        ‖c₁‖ ^ 2 * hH.eigenvalues k₁ + ‖c₂‖ ^ 2 * hH.eigenvalues k₂ := by
      have h12 : @inner ℂ _ _ (e k₁) (e k₂) = 0 := by rw [he_inner, ite_eq_right hne]
      have h21 : @inner ℂ _ _ (e k₂) (e k₁) = 0 := by rw [he_inner, ite_eq_right (Ne.symm hne)]
      have hHw : Matrix.toEuclideanLin H w =
          (c₁ * (hH.eigenvalues k₁ : ℂ)) • e k₁ - (c₂ * (hH.eigenvalues k₂ : ℂ)) • e k₂ := by
        dsimp only [w]
        rw [map_sub, map_smul, map_smul, he_eig k₁, he_eig k₂, smul_smul, smul_smul]
      rw [hHw]
      dsimp only [w]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        he_inner k₁ k₁, he_inner k₂ k₂, ite_eq_left rfl, ite_eq_left rfl, h12, h21]
      simp only [mul_one, mul_zero, sub_zero, zero_sub, sub_neg_eq_add]
      have hterm : ∀ (c : ℂ) (μ : ℝ),
          ((starRingEnd ℂ) c * (c * (μ : ℂ))).re = ‖c‖ ^ 2 * μ := fun c μ => by
        rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [Complex.add_re, hterm c₁ (hH.eigenvalues k₁), hterm c₂ (hH.eigenvalues k₂)]
    have hg := hgap w hw0
    rw [hw_norm_sq, hw_H] at hg
    have hc1_pos : 0 < ‖c₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne2)
    have hc2_pos : 0 < ‖c₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne1)
    nlinarith
  rw [htr]
  by_cases hex : ∃ k₀ : ι, hH.eigenvalues k₀ < Δ
  · obtain ⟨k₀, hk₀⟩ := hex
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have h0_le : Real.exp (-(β * hH.eigenvalues k₀)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hβ (heig_nonneg k₀))
    have hrest_le : ∑ k ∈ Finset.univ.erase k₀, Real.exp (-(β * hH.eigenvalues k)) ≤
        ((Fintype.card ι - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) := by
      calc ∑ k ∈ Finset.univ.erase k₀, Real.exp (-(β * hH.eigenvalues k))
          ≤ ∑ _k ∈ Finset.univ.erase k₀, Real.exp (-(β * Δ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
            have hge : Δ ≤ hH.eigenvalues k := by
              by_contra hlt; push Not at hlt
              exact hne (hat_most_one k k₀ hlt hk₀)
            exact Real.exp_le_exp.mpr (by nlinarith)
        _ = ((Finset.univ.erase k₀).card : ℝ) * Real.exp (-(β * Δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ]
    linarith
  · push Not at hex
    have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    have hexp_le1 : Real.exp (-(β * Δ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ hΔ))
    calc ∑ k : ι, Real.exp (-(β * hH.eigenvalues k))
        ≤ ∑ _k : ι, Real.exp (-(β * Δ)) :=
          Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr (by nlinarith [hex k])
      _ = (Fintype.card ι : ℝ) * Real.exp (-(β * Δ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Real.exp (-(β * Δ)) + ((Fintype.card ι - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) := by
          have hc : (Fintype.card ι : ℝ) = 1 + ((Fintype.card ι - 1 : ℕ) : ℝ) := by
            have hnat : Fintype.card ι = 1 + (Fintype.card ι - 1) := by omega
            exact_mod_cast hnat
          rw [hc]; ring
      _ ≤ 1 + ((Fintype.card ι - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) := by linarith

/-- **Part 1b — General Operator-Level Gibbs-to-Vacuum Trace Bound**:
    For any Hermitian matrix `H : Matrix ι ι ℂ` with exact zero-energy vacuum `H |i₀⟩ = 0` and
    spectral gap `≥ Δ ≥ 0` on `|i₀⟩⊥`, any `β ≥ 0`, and any observable `X : Matrix ι ι ℂ`:
    `‖Tr(ρ_β(H) X) - ⟨i₀ | X | i₀⟩‖ ≤ 2 * ‖X‖ * ((card ι - 1) * exp (-(β * Δ)))`. -/
theorem gibbs_vacuum_trace_bound {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (i₀ : ι) {Δ β : ℝ} (hΔ : 0 ≤ Δ) (hβ : 0 ≤ β)
    (hvac : H *ᵥ (fockBasisVec i₀).ofLp = 0)
    (hgap : ∀ ψ : EuclideanSpace ℂ ι, ψ i₀ = 0 →
      Δ * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H ψ)).re)
    (X : Matrix ι ι ℂ) :
    ‖(gibbs H β * X).trace -
        @inner ℂ _ _ (fockBasisVec i₀) (Matrix.toEuclideanLin X (fockBasisVec i₀))‖ ≤
      2 * ‖X‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ))) := by
  have : Nonempty ι := ⟨i₀⟩
  set Z : ℝ := (partitionFn H β).re
  have hZ_pos : 0 < Z := partitionFn_re_pos H hH β
  have hZ_eq : partitionFn H β = (Z : ℂ) := partitionFn_eq_re H hH β
  have hheat_psd := heat_sub_rankOneProj_posSemidef hH i₀ hvac β
  have hP0_tr : (rankOneProj (fockBasisVec i₀)).trace = 1 := by
    rw [rankOneProj_fockBasisVec, Matrix.trace_diagonal]
    simp
  have hZ_ge1 : 1 ≤ Z := by
    have htr_nn := (Complex.nonneg_iff.mp hheat_psd.trace_nonneg).1
    rw [Matrix.trace_sub, hP0_tr, Complex.sub_re, Complex.one_re] at htr_nn
    change 0 ≤ Z - 1 at htr_nn
    linarith
  have hZ_le := partitionFn_re_le_of_gap hH i₀ hΔ hβ hvac hgap
  have hdiff_psd : (gibbs H β - ((Z⁻¹ : ℝ) : ℂ) • rankOneProj (fockBasisVec i₀)).PosSemidef := by
    have hrew : gibbs H β - ((Z⁻¹ : ℝ) : ℂ) • rankOneProj (fockBasisVec i₀) =
        ((Z⁻¹ : ℝ) : ℂ) • (heat H (β : ℂ) - rankOneProj (fockBasisVec i₀)) := by
      unfold gibbs
      rw [hZ_eq, smul_sub, Complex.ofReal_inv]
    rw [hrew]
    exact hheat_psd.smul (Complex.le_def.mpr ⟨inv_nonneg.mpr hZ_pos.le, rfl⟩)
  have hρ_tr : (gibbs H β).trace = 1 := by
    unfold gibbs
    rw [Matrix.trace_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (by rw [hZ_eq]; exact Complex.ofReal_ne_zero.mpr hZ_pos.ne')
  have hZinv_le1 : Z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ_ge1
  have h1_sub_inv : 1 - Z⁻¹ ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) := by
    have h1 : 1 - Z⁻¹ = (Z - 1) / Z := by field_simp
    have h2 : (Z - 1) / Z ≤ Z - 1 := div_le_self (by linarith) hZ_ge1
    linarith
  have hrew_tr : (gibbs H β * X).trace -
      @inner ℂ _ _ (fockBasisVec i₀) (Matrix.toEuclideanLin X (fockBasisVec i₀)) =
      ((gibbs H β - rankOneProj (fockBasisVec i₀)) * X).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub, rankOneProj_trace_mul]
  rw [hrew_tr]
  by_cases hX0 : ‖X‖ = 0
  · have hXeq : X = 0 := norm_eq_zero.mp hX0
    simp [hXeq]
  · have hXpos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX0)
    set Y : Matrix ι ι ℂ := ((‖X‖ : ℝ) : ℂ)⁻¹ • X
    have hY_norm : ‖Y‖ ≤ 1 := by
      dsimp only [Y]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hXpos.le,
        inv_mul_cancel₀ hXpos.ne']
    have hY_bound := density_to_pure_state_trace_le (gibbs H β) Y (fockBasisVec i₀)
      (norm_fockBasisVec i₀) hY_norm hZinv_le1 hρ_tr hdiff_psd
    have hX_eq : X = ((‖X‖ : ℝ) : ℂ) • Y := by
      dsimp only [Y]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hXpos.ne'), one_smul]
    calc ‖((gibbs H β - rankOneProj (fockBasisVec i₀)) * X).trace‖
        = ‖((gibbs H β - rankOneProj (fockBasisVec i₀)) * (((‖X‖ : ℝ) : ℂ) • Y)).trace‖ := by
            rw [← hX_eq]
      _ = ‖X‖ * ‖((gibbs H β - rankOneProj (fockBasisVec i₀)) * Y).trace‖ := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hXpos.le]
      _ ≤ ‖X‖ * (2 * (1 - Z⁻¹)) := mul_le_mul_of_nonneg_left hY_bound hXpos.le
      _ ≤ ‖X‖ * (2 * (((Fintype.card ι - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)))) := by
            gcongr
      _ = 2 * ‖X‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ))) := by ring

end FiniteDimGibbs

/-- Single-particle configuration `|e_p⟩` in `Fin N → Bool`. -/
def singleBool {N : ℕ} (p : Fin N) : Fin N → Bool :=
  Function.update (fun _ => false) p true

/-- **Part 1c — Finite-Dimensional Bosonic Gibbs-to-Vacuum Approximation**:
    On the `2^N`-dimensional hard-core bosonic Hilbert space `Fin N → Bool`, for any Hermitian
    vacuum-gapped Hamiltonian `H` (`H |0⟩ = 0`, spectral gap `≥ Δ > 0` on `|0⟩⊥`), any `β > 0`,
    any `T : ℝ`, and any operators `A, B`:
    1. `‖Tr(ρ_β(H) e^{i H T} A e^{-i H T} B) - ⟨0 | e^{i H T} A e^{-i H T} B | 0⟩‖
        ≤ 2 * ‖A‖ * ‖B‖ * (2^N * exp (-β Δ))`,
    2. `e^{i H T} |0⟩ = |0⟩` and `e^{-i H T} |0⟩ = |0⟩`,
    3. For `A = bosonAnnih out`, `B = (bosonAnnih inp)ᴴ`:
       `⟨0 | e^{i H T} a_out e^{-i H T} a_in† | 0⟩ = (e^{-i H T}) (singleBool out) (singleBool inp)`. -/
theorem boson_gibbs_vacuum_approx {N : ℕ} {H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hH : H.IsHermitian) {Δ β : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β)
    (hvac : H *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0)
    (hgap : ∀ ψ : EuclideanSpace ℂ (Fin N → Bool), ψ (fun _ => false) = 0 →
      Δ * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H ψ)).re)
    (T : ℝ) (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (out inp : Fin N) :
    let vac := fockBasisVec (fun _ : Fin N => false)
    ‖(gibbs H β * ((fockEvol H T)ᴴ * A * fockEvol H T * B)).trace -
        @inner ℂ _ _ vac (Matrix.toEuclideanLin ((fockEvol H T)ᴴ * A * fockEvol H T * B) vac)‖ ≤
      2 * ‖A‖ * ‖B‖ * ((2 ^ N : ℝ) * Real.exp (-(β * Δ))) ∧
    fockEvol H T *ᵥ vac.ofLp = vac.ofLp ∧
    (fockEvol H T)ᴴ *ᵥ vac.ofLp = vac.ofLp ∧
    @inner ℂ _ _ vac
      (Matrix.toEuclideanLin
        ((fockEvol H T)ᴴ * bosonAnnih out * fockEvol H T * (bosonAnnih inp)ᴴ) vac) =
      fockEvol H T (singleBool out) (singleBool inp) := by
  intro vac
  have hU_norm : ‖fockEvol H T‖ ≤ 1 := norm_fockEvol_le_one H hH T
  have hUh_norm : ‖(fockEvol H T)ᴴ‖ ≤ 1 := by
    rw [fockEvol_conjTranspose H hH T]; exact norm_fockEvol_le_one H hH (-T)
  have hX_norm : ‖(fockEvol H T)ᴴ * A * fockEvol H T * B‖ ≤ ‖A‖ * ‖B‖ := by
    calc ‖(fockEvol H T)ᴴ * A * fockEvol H T * B‖
        ≤ ‖(fockEvol H T)ᴴ * A * fockEvol H T‖ * ‖B‖ := norm_mul_le _ _
      _ ≤ (‖(fockEvol H T)ᴴ * A‖ * ‖fockEvol H T‖) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖(fockEvol H T)ᴴ‖ * ‖A‖) * ‖fockEvol H T‖) * ‖B‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ((1 * ‖A‖) * 1) * ‖B‖ := by gcongr
      _ = ‖A‖ * ‖B‖ := by ring
  have hcard : ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) ≤ (2 ^ N : ℝ) := by
    have h1 : Fintype.card (Fin N → Bool) - 1 ≤ 2 ^ N := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.sub_le _ _
    exact_mod_cast h1
  have hbound := gibbs_vacuum_trace_bound hH (fun _ : Fin N => false) hΔ.le hβ.le hvac hgap
    ((fockEvol H T)ᴴ * A * fockEvol H T * B)
  have hbound' : ‖(gibbs H β * ((fockEvol H T)ᴴ * A * fockEvol H T * B)).trace -
      @inner ℂ _ _ vac (Matrix.toEuclideanLin ((fockEvol H T)ᴴ * A * fockEvol H T * B) vac)‖ ≤
      2 * ‖A‖ * ‖B‖ * ((2 ^ N : ℝ) * Real.exp (-(β * Δ))) := by
    refine hbound.trans ?_
    have hexp_nn : 0 ≤ Real.exp (-(β * Δ)) := (Real.exp_pos _).le
    have hsub_nn : 0 ≤ ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) :=
      by positivity
    calc 2 * ‖(fockEvol H T)ᴴ * A * fockEvol H T * B‖ *
            (((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)))
        ≤ 2 * (‖A‖ * ‖B‖) * ((2 ^ N : ℝ) * Real.exp (-(β * Δ))) := by
          gcongr
      _ = 2 * ‖A‖ * ‖B‖ * ((2 ^ N : ℝ) * Real.exp (-(β * Δ))) := by ring
  have hU_vac : fockEvol H T *ᵥ vac.ofLp = vac.ofLp := fockEvol_mulVec_vac_zero hH _ hvac T
  have hUh_vac : (fockEvol H T)ᴴ *ᵥ vac.ofLp = vac.ofLp := by
    rw [fockEvol_conjTranspose H hH T]; exact fockEvol_mulVec_vac_zero hH _ hvac (-T)
  have hmat_elem : @inner ℂ _ _ vac
      (Matrix.toEuclideanLin
        ((fockEvol H T)ᴴ * bosonAnnih out * fockEvol H T * (bosonAnnih inp)ᴴ) vac) =
      fockEvol H T (singleBool out) (singleBool inp) := by
    have hinp : (bosonAnnih inp)ᴴ *ᵥ vac.ofLp = (fockBasisVec (singleBool inp)).ofLp := by
      simpa [vac, singleBool] using bosonCreate_mulVec_basis inp (fun _ : Fin N => false)
    have hout : (bosonAnnih out)ᴴ *ᵥ vac.ofLp = (fockBasisVec (singleBool out)).ofLp := by
      simpa [vac, singleBool] using bosonCreate_mulVec_basis out (fun _ : Fin N => false)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star vac.ofLp ⬝ᵥ
      (((fockEvol H T)ᴴ * bosonAnnih out * fockEvol H T * (bosonAnnih inp)ᴴ) *ᵥ vac.ofLp) = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hinp, Matrix.dotProduct_mulVec]
    have hrow1 : star vac.ofLp ᵥ* (fockEvol H T)ᴴ = star vac.ofLp := by
      have h := congrArg star hU_vac
      rwa [Matrix.star_mulVec] at h
    rw [hrow1, Matrix.dotProduct_mulVec]
    have hrow2 : star vac.ofLp ᵥ* bosonAnnih out = star (fockBasisVec (singleBool out)).ofLp := by
      have h := congrArg star hout
      rwa [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose] at h
    rw [hrow2]
    simp only [dotProduct, Matrix.mulVec, fockBasisVec, WithLp.ofLp_toLp, Pi.star_apply]
    rw [Finset.sum_eq_single (singleBool out)]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single (singleBool inp)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨hbound', hU_vac, hUh_vac, hmat_elem⟩

end Part1GibbsBounds

/-! ## Part 2: Bosonic-to-Qubit Isomorphism & Explicit `Qubit.Gate` Trotter Circuit -/

section Part2TrotterCirc

/-- Vacuum configuration `(∅, ∅)` in the `N`-qubit Fock basis `Occ 0 N`. -/
def vacOcc (N : ℕ) : Occ 0 N := (∅, ∅)

/-- Single-boson configuration `(∅, {p})` in `Occ 0 N`. -/
def singleOcc {N : ℕ} (p : Fin N) : Occ 0 N := (∅, {p})

/-- Hard-core bosonic annihilation operator `a_p = |0⟩⟨1|_p` directly in `Op 0 N`
    (zero Jordan–Wigner signs). -/
def bosonAnnihQ {N : ℕ} (p : Fin N) : Op 0 N := gate (.inr p) lo

/-- Canonical basis bijection `(Fin N → Bool) ≃ Occ 0 N`. -/
def bosonEquiv (N : ℕ) : (Fin N → Bool) ≃ Occ 0 N where
  toFun cfg := (∅, Finset.univ.filter fun p : Fin N => cfg p = true)
  invFun S := fun p : Fin N => decide (p ∈ S.2)
  left_inv cfg := by
    funext p
    by_cases h : cfg p = true <;> simp [h]
  right_inv S := by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · ext p; simp

lemma bosonEquiv_vac (N : ℕ) : bosonEquiv N (fun _ => false) = vacOcc N := by
  apply Prod.ext
  · rfl
  · ext p; simp [bosonEquiv, vacOcc]

lemma bosonEquiv_single {N : ℕ} (p : Fin N) :
    bosonEquiv N (singleBool p) = singleOcc p := by
  apply Prod.ext
  · rfl
  · ext q
    by_cases hqp : q = p
    · subst hqp; simp [bosonEquiv, singleBool, singleOcc]
    · simp [bosonEquiv, singleBool, singleOcc, hqp]

/-- Canonical `⋆`-algebra isomorphism `Matrix (Fin N → Bool) (Fin N → Bool) ℂ → Op 0 N`. -/
def reindexBoson {N : ℕ} (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : Op 0 N :=
  Matrix.reindex (bosonEquiv N) (bosonEquiv N) M

lemma reindexBoson_add {N : ℕ} (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    reindexBoson (A + B) = reindexBoson A + reindexBoson B := rfl

lemma reindexBoson_sub {N : ℕ} (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    reindexBoson (A - B) = reindexBoson A - reindexBoson B := rfl

lemma reindexBoson_smul {N : ℕ} (c : ℂ) (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    reindexBoson (c • A) = c • reindexBoson A := rfl

lemma reindexBoson_one (N : ℕ) :
    reindexBoson (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = 1 := by
  ext a b
  simp [reindexBoson, Matrix.one_apply]

lemma reindexBoson_mul {N : ℕ} (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    reindexBoson (A * B) = reindexBoson A * reindexBoson B := by
  unfold reindexBoson
  exact (Matrix.submatrix_mul_equiv A B _ (bosonEquiv N).symm _).symm

lemma reindexBoson_conjTranspose {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    reindexBoson Aᴴ = (reindexBoson A)ᴴ := by
  ext a b; rfl

lemma reindexBoson_isHermitian {N : ℕ} {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hA : A.IsHermitian) : (reindexBoson A).IsHermitian := by
  rw [Matrix.IsHermitian, ← reindexBoson_conjTranspose, hA.eq]

lemma reindexBoson_trace {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (reindexBoson A).trace = A.trace := by
  unfold reindexBoson Matrix.trace
  exact Fintype.sum_equiv (bosonEquiv N).symm _ _ fun _ => rfl

/-- `reindexBoson` packaged as a `ℂ`-algebra isomorphism. -/
def reindexBosonAlgEquiv (N : ℕ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ ≃ₐ[ℂ] Op 0 N :=
  Matrix.reindexAlgEquiv ℂ ℂ (bosonEquiv N)

noncomputable local instance {N : ℕ} :
    NormedAlgebra ℚ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
  { (inferInstance : Algebra ℚ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) with
    norm_smul_le := fun q x => by
      rw [← algebraMap_smul ℂ q x, norm_smul]
      simp [← Rat.norm_cast_real] }

lemma reindexBoson_exp {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    reindexBoson (NormedSpace.exp A) = NormedSpace.exp (reindexBoson A) := by
  have hc : Continuous (reindexBosonAlgEquiv N).toAlgHom :=
    LinearMap.continuous_of_finiteDimensional (reindexBosonAlgEquiv N).toLinearMap
  exact NormedSpace.map_exp (reindexBosonAlgEquiv N).toAlgHom hc A

lemma reindexBoson_heat {N : ℕ} (H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (z : ℂ) :
    reindexBoson (heat H z) = heat (reindexBoson H) z := by
  unfold heat
  rw [reindexBoson_exp, reindexBoson_smul]
  rfl

lemma reindexBoson_fockEvol {N : ℕ} (H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (T : ℝ) :
    reindexBoson (fockEvol H T) = fockEvol (reindexBoson H) T :=
  reindexBoson_heat H (I * (T : ℂ))

lemma reindexBoson_gibbs {N : ℕ} (H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (β : ℝ) :
    reindexBoson (gibbs H β) = gibbs (reindexBoson H) β := by
  unfold gibbs partitionFn
  rw [reindexBoson_smul, reindexBoson_heat, ← reindexBoson_trace, reindexBoson_heat]

lemma reindexBoson_bosonAnnih {N : ℕ} (p : Fin N) :
    reindexBoson (bosonAnnih p) = bosonAnnihQ p := by
  ext ⟨S0, S⟩ ⟨T0, T⟩
  have hS0 : S0 = ∅ := Subsingleton.elim _ _
  have hT0 : T0 = ∅ := Subsingleton.elim _ _
  subst hS0; subst hT0
  simp only [reindexBoson, Matrix.reindex_apply, Matrix.submatrix_apply, bosonEquiv,
    Equiv.coe_fn_symm_mk, bosonAnnih, Matrix.of_apply, bosonAnnihQ, gate, tensO,
    Matrix.kroneckerMap_apply]
  have h0 : tens ((Function.update (1 : Mode 0 N → M2) (.inr p) lo) ∘ Sum.inl) ∅ ∅ = 1 := by
    simp [tens]
  rw [h0, one_mul, upd_inr_inr, tens_update_apply]
  have hcond : (decide (p ∈ T) = true ∧
      (fun q => decide (q ∈ S)) = Function.update (fun q => decide (q ∈ T)) p false) ↔
      (p ∉ S ∧ p ∈ T ∧ ∀ q ∈ Finset.univ.erase p, bit q S = bit q T) := by
    constructor
    · rintro ⟨hpT, heq⟩
      have hpT' : p ∈ T := by simpa using hpT
      have hpS : p ∉ S := by
        have := congrFun heq p
        simp at this
        exact this
      refine ⟨hpS, hpT', fun q hq => ?_⟩
      have hqp := Finset.ne_of_mem_erase hq
      have := congrFun heq q
      simp [Function.update_of_ne hqp] at this
      by_cases hqT : q ∈ T <;> simp [bit, hqT, this]
    · rintro ⟨hpS, hpT, hrest⟩
      refine ⟨by simpa using hpT, ?_⟩
      funext q
      by_cases hqp : q = p
      · subst hqp; simp [hpS]
      · have hbit := hrest q (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩)
        rw [Function.update_of_ne hqp]
        by_cases hqS : q ∈ S <;> by_cases hqT : q ∈ T <;> simp [bit, hqS, hqT] at hbit ⊢
  by_cases hL : p ∉ S ∧ p ∈ T ∧ ∀ q ∈ Finset.univ.erase p, bit q S = bit q T
  · rw [ite_eq_left (hcond.mpr hL)]
    have hlo : lo (bit p S) (bit p T) = 1 := by simp [bit, hL.1, hL.2.1, lo]
    rw [hlo, one_mul]
    exact (Finset.prod_eq_one fun q hq => by
      simp [hL.2.2 q hq]).symm
  · rw [ite_eq_right (fun h => hL (hcond.mp h))]
    by_cases hlo : p ∉ S ∧ p ∈ T
    · have hex : ∃ q ∈ Finset.univ.erase p, bit q S ≠ bit q T := by
        by_contra hall; push Not at hall
        exact hL ⟨hlo.1, hlo.2, hall⟩
      obtain ⟨q, hq, hqne⟩ := hex
      have hprod : ∏ r ∈ Finset.univ.erase p, ((1 : Mode 0 N → M2) ∘ Sum.inr) r (bit r S) (bit r T) = 0 :=
        Finset.prod_eq_zero hq (by simp [hqne])
      rw [hprod, mul_zero]
    · have hlo0 : lo (bit p S) (bit p T) = 0 := by
        by_cases hpS : p ∈ S <;> by_cases hpT : p ∈ T
        · simp [bit, hpS, hpT, lo]
        · simp [bit, hpS, hpT, lo]
        · exact absurd ⟨hpS, hpT⟩ hlo
        · simp [bit, hpS, hpT, lo]
      rw [hlo0, zero_mul]

lemma reindexBoson_mulVec_vac {N : ℕ} {H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hvac : H *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0) :
    reindexBoson H *ᵥ (fockBasisVec (vacOcc N)).ofLp = 0 := by
  have hvac_symm : (bosonEquiv N).symm (vacOcc N) = fun _ => false := by
    rw [← bosonEquiv_vac, Equiv.symm_apply_apply]
  ext S
  have hS := congrFun hvac ((bosonEquiv N).symm S)
  simp only [Matrix.mulVec, dotProduct, fockBasisVec, WithLp.ofLp_toLp, Pi.zero_apply] at hS ⊢
  rw [Finset.sum_eq_single (vacOcc N)]
  · rw [Finset.sum_eq_single (fun _ : Fin N => false)] at hS
    · simpa [reindexBoson, hvac_symm] using hS
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma reindexBoson_gap {N : ℕ} {H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {Δ : ℝ}
    (hgap : ∀ ψ : EuclideanSpace ℂ (Fin N → Bool), ψ (fun _ => false) = 0 →
      Δ * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H ψ)).re) :
    ∀ φ : EuclideanSpace ℂ (Occ 0 N), φ (vacOcc N) = 0 →
      Δ * ‖φ‖ ^ 2 ≤ (@inner ℂ _ _ φ (Matrix.toEuclideanLin (reindexBoson H) φ)).re := by
  intro φ hφ0
  let ψ : EuclideanSpace ℂ (Fin N → Bool) := WithLp.toLp 2 (fun c => φ (bosonEquiv N c))
  have hψ0 : ψ (fun _ => false) = 0 := by
    change φ (bosonEquiv N (fun _ => false)) = 0
    rw [bosonEquiv_vac, hφ0]
  have hnorm : ‖ψ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (bosonEquiv N) _ _ fun _ => rfl
  have hinner : @inner ℂ _ _ ψ (Matrix.toEuclideanLin H ψ) =
      @inner ℂ _ _ φ (Matrix.toEuclideanLin (reindexBoson H) φ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (H *ᵥ ψ.ofLp) ⬝ᵥ star ψ.ofLp = (reindexBoson H *ᵥ φ.ofLp) ⬝ᵥ star φ.ofLp
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, reindexBoson, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    refine Fintype.sum_equiv (bosonEquiv N) _ _ fun c => ?_
    congr 1
    refine Fintype.sum_equiv (bosonEquiv N) _ _ fun d => ?_
    simp [ψ]
  have hg := hgap ψ hψ0
  rwa [hnorm, hinner] at hg

lemma bosonX_mulVec_vac {N : ℕ} (p : Fin N) :
    gate (m := 0) (L := N) (.inr p) sx *ᵥ (fockBasisVec (vacOcc N)).ofLp =
      (fockBasisVec (singleOcc p)).ofLp := by
  ext ⟨S0, S⟩
  have hS0 : S0 = ∅ := Subsingleton.elim _ _
  subst hS0
  simp only [Matrix.mulVec, dotProduct, fockBasisVec, WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single (vacOcc N)]
  · simp only [↓reduceIte, mul_one, gate, tensO, Matrix.kroneckerMap_apply, vacOcc]
    have h0 : tens ((Function.update (1 : Mode 0 N → M2) (.inr p) sx) ∘ Sum.inl) ∅ ∅ = 1 := by
      simp [tens]
    rw [h0, one_mul, upd_inr_inr, tens_update_apply]
    by_cases hS : (∅, S) = singleOcc p
    · rw [ite_eq_left hS]
      have hSeq : S = {p} := congrArg Prod.snd hS
      subst hSeq
      have hsx : sx (bit p ({p} : Finset (Fin N))) (bit p (∅ : Finset (Fin N))) = 1 := by
        simp [bit, sx]
      rw [hsx, one_mul]
      exact Finset.prod_eq_one fun q hq => by
        have hqp := Finset.ne_of_mem_erase hq
        simp [bit, hqp]
    · rw [ite_eq_right hS]
      have hSne : S ≠ {p} := fun h => hS (Prod.ext rfl h)
      by_cases hpS : p ∈ S
      · have hex : ∃ q ∈ Finset.univ.erase p, q ∈ S := by
          by_contra hall; push Not at hall
          apply hSne; ext q
          by_cases hqp : q = p
          · subst hqp; simp [hpS]
          · simp [hqp, hall q (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩)]
        obtain ⟨q, hq, hqS⟩ := hex
        have hprod : ∏ r ∈ Finset.univ.erase p,
            ((1 : Mode 0 N → M2) ∘ Sum.inr) r (bit r S) (bit r (∅ : Finset (Fin N))) = 0 :=
          Finset.prod_eq_zero hq (by simp [bit, hqS])
        rw [hprod, mul_zero]
      · have hsx : sx (bit p S) (bit p (∅ : Finset (Fin N))) = 0 := by simp [bit, hpS, sx]
        rw [hsx, zero_mul]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma bosonAnnihQ_create_vac {N : ℕ} (p : Fin N) :
    (bosonAnnihQ p)ᴴ *ᵥ (fockBasisVec (vacOcc N)).ofLp =
      (fockBasisVec (singleOcc p)).ofLp := by
  have hvac_symm : (bosonEquiv N).symm (vacOcc N) = fun _ => false := by
    rw [← bosonEquiv_vac, Equiv.symm_apply_apply]
  have h := bosonCreate_mulVec_basis p (fun _ : Fin N => false)
  simp only [↓reduceIte] at h
  ext S
  have hS := congrFun h ((bosonEquiv N).symm S)
  rw [← reindexBoson_bosonAnnih p, ← reindexBoson_conjTranspose]
  simp only [Matrix.mulVec, dotProduct, fockBasisVec, WithLp.ofLp_toLp] at hS ⊢
  rw [Finset.sum_eq_single (vacOcc N)]
  · rw [Finset.sum_eq_single (fun _ : Fin N => false)] at hS
    · simp only [↓reduceIte, mul_one, reindexBoson, Matrix.reindex_apply, Matrix.submatrix_apply,
        hvac_symm] at hS ⊢
      rw [hS]
      by_cases hEq : S = singleOcc p
      · subst hEq; simp [← bosonEquiv_single, singleBool]
      · have hne : (bosonEquiv N).symm S ≠ singleBool p := by
          intro heq
          apply hEq
          calc S = bosonEquiv N ((bosonEquiv N).symm S) := ((bosonEquiv N).apply_symm_apply S).symm
            _ = bosonEquiv N (singleBool p) := congrArg (bosonEquiv N) heq
            _ = singleOcc p := bosonEquiv_single p
        simp [hEq, singleBool] at hne ⊢
        exact hne
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma norm_bosonAnnihQ_le_one {N : ℕ} (p : Fin N) : ‖bosonAnnihQ p‖ ≤ 1 := by
  have hsq : (bosonAnnihQ p)ᴴ * bosonAnnihQ p = gate (.inr p) p1 := by
    rw [bosonAnnihQ, gate_conj, gate_mul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [lo, p1, Matrix.mul_apply, Fin.sum_univ_two]
  have hp1_eq : (gate (m := 0) (L := N) (.inr p) p1) =
      (2⁻¹ : ℂ) • ((1 : Op 0 N) - gate (.inr p) sz) := by
    have h1 : p1 = (2⁻¹ : ℂ) • ((1 : M2) - sz) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [p1, sz]; norm_num
    rw [h1, gate_smul, sub_eq_add_neg, gate_add, gate_one, ← neg_one_smul ℂ sz, gate_smul,
      neg_one_smul, ← sub_eq_add_neg]
  have hz_u : (gate (m := 0) (L := N) (.inr p) sz)ᴴ * gate (.inr p) sz = 1 :=
    gate_unitary (.inr p) (by rw [sz_herm, sz_sq])
  have hz_n : ‖gate (m := 0) (L := N) (.inr p) sz‖ ≤ 1 := norm_unitary_le_one _ hz_u
  have hp1_n : ‖gate (m := 0) (L := N) (.inr p) p1‖ ≤ 1 := by
    rw [hp1_eq, norm_smul, norm_inv, Complex.norm_ofNat]
    have h1n : ‖(1 : Op 0 N)‖ ≤ 1 := norm_unitary_le_one 1 (by simp)
    have hsub := norm_sub_le (1 : Op 0 N) (gate (.inr p) sz)
    linarith
  have hnorm_sq : ‖bosonAnnihQ p‖ * ‖bosonAnnihQ p‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hsq]
    exact hp1_n
  nlinarith [norm_nonneg (bosonAnnihQ p)]

lemma norm_bosonCreateQ_le_one {N : ℕ} (p : Fin N) : ‖(bosonAnnihQ p)ᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]
  exact norm_bosonAnnihQ_le_one p

/-! ### Bosonic Pauli-Sum Hamiltonian & Explicit `Qubit.Gate` Trotter Circuit -/

/-- A Pauli-decomposed `N`-mode bosonic Hamiltonian on `Op 0 N`:
    `H = E0 • 1 + ∑_{(c, a) ∈ terms} c • pstr a`, where every term has nontrivial Pauli support. -/
structure BosonPauliHam (N : ℕ) where
  E0 : ℝ
  terms : List (ℝ × (Mode 0 N → Fin 4))
  supp_nonempty : ∀ t ∈ terms, (supp t.2).Nonempty

namespace BosonPauliHam

variable {N : ℕ}

/-- The list of Hermitian Pauli operators `(c : ℂ) • pstr a`. -/
noncomputable def opList (H : BosonPauliHam N) : List (Op 0 N) :=
  H.terms.map fun t => (t.1 : ℂ) • pstr t.2

/-- The traceless Pauli sum `∑_{(c, a) ∈ terms} c • pstr a`. -/
noncomputable def HamPauli (H : BosonPauliHam N) : Op 0 N :=
  H.opList.sum

/-- The full Hamiltonian `H = E0 • 1 + HamPauli`. -/
noncomputable def Ham (H : BosonPauliHam N) : Op 0 N :=
  (H.E0 : ℂ) • 1 + H.HamPauli

/-- The `ℓ¹` weight `Λ = ∑_{(c, a) ∈ terms} |c|`. -/
def lam (H : BosonPauliHam N) : ℝ :=
  (H.terms.map fun t => |t.1|).sum

lemma lam_nonneg (H : BosonPauliHam N) : 0 ≤ H.lam :=
  List.sum_nonneg fun x hx => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg t.1

lemma opList_herm (H : BosonPauliHam N) : ∀ K ∈ H.opList, K.IsHermitian := by
  intro K hK
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hK
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, pstr_herm]
  simp

lemma hamPauli_herm (H : BosonPauliHam N) : H.HamPauli.IsHermitian :=
  isHermitian_list_sum H.opList_herm

lemma ham_herm (H : BosonPauliHam N) : H.Ham.IsHermitian := by
  unfold Ham
  have h1 : ((H.E0 : ℂ) • (1 : Op 0 N)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp
  exact h1.add H.hamPauli_herm

lemma norm_opList_sum_le (H : BosonPauliHam N) :
    (H.opList.map norm).sum ≤ H.lam := by
  unfold opList lam
  rw [List.map_map]
  induction H.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
    have hp : ‖pstr t.2‖ ≤ 1 :=
      norm_unitary_le_one (pstr t.2) (by rw [pstr_herm, pstr_sq])
    have ht : ‖(t.1 : ℂ) • pstr t.2‖ ≤ |t.1| := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg t.1) hp
    linarith

lemma fockEvol_eq_phase_mul_stepE (H : BosonPauliHam N) (T : ℝ) :
    fockEvol H.Ham T =
      Complex.exp (-(Complex.I * (H.E0 : ℂ) * (T : ℂ))) • stepE H.HamPauli T := by
  have hfock : fockEvol H.Ham T = stepE H.Ham T := by
    unfold fockEvol heat stepE
    rw [smul_neg, neg_smul]
  rw [hfock, Ham, stepE, smul_add, Matrix.exp_add_of_commute]
  · set φ : ℂ := Complex.exp (-(Complex.I * (H.E0 : ℂ) * (T : ℂ)))
    have h1 : NormedSpace.exp ((-(Complex.I * (T : ℂ))) • ((H.E0 : ℂ) • (1 : Op 0 N))) =
        φ • (1 : Op 0 N) := by
      rw [smul_smul, show -(Complex.I * (T : ℂ)) * (H.E0 : ℂ) =
        -(Complex.I * (H.E0 : ℂ) * (T : ℂ)) by ring]
      rw [show (-(Complex.I * (H.E0 : ℂ) * (T : ℂ))) • (1 : Op 0 N) =
        Matrix.diagonal (fun _ => -(Complex.I * (H.E0 : ℂ) * (T : ℂ))) by
        ext i j; by_cases hij : i = j <;> simp [hij]]
      rw [Matrix.exp_diagonal]
      ext i j; by_cases hij : i = j <;> simp [hij, φ, Complex.exp_eq_exp_ℂ]
    rw [h1, Matrix.smul_mul, Matrix.one_mul]; rfl
  · exact ((Commute.one_left _).smul_left _).smul_left _ |>.smul_right _

end BosonPauliHam

/-- One first-order Trotter step compiled to elementary `Qubit.Gate 0 N` gates. -/
noncomputable def bosonStepC {N : ℕ} (H : BosonPauliHam N) (τ : ℝ) : List (Gate 0 N) :=
  H.terms.flatMap fun t => rotC t.2 (t.1 * τ)

/-- `r` first-order Trotter steps of duration `T / r`. -/
noncomputable def bosonMidC {N : ℕ} (H : BosonPauliHam N) (T : ℝ) (r : ℕ) : List (Gate 0 N) :=
  (List.replicate r (bosonStepC H (T / r))).flatten

/-- `r`-step bosonic Trotter circuit with all `R_z` angles rounded to `b` binary bits. -/
noncomputable def bosonTrotterCirc {N : ℕ} (H : BosonPauliHam N) (T : ℝ) (r b : ℕ) :
    List (Gate 0 N) :=
  (bosonMidC H T r).map (Gate.rnd b)

private lemma circOp_bosonStepC_aux {N : ℕ} (τ : ℝ) (ts : List (ℝ × (Mode 0 N → Fin 4)))
    (hs : ∀ t ∈ ts, (supp t.2).Nonempty) :
    circOp (ts.flatMap fun t => rotC t.2 (t.1 * τ)) =
      trotterStep (ts.map fun t => (t.1 : ℂ) • pstr t.2) τ := by
  induction ts with
  | nil => simp [trotterStep]
  | cons t ts ih =>
    rw [List.flatMap_cons, circOp_append,
      ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)), List.map_cons]
    simp only [trotterStep, List.map_cons, List.prod_cons]
    rw [stepE_smul, (rotC_spec t.2 (hs t List.mem_cons_self) (t.1 * τ)).1]

lemma circOp_bosonStepC {N : ℕ} (H : BosonPauliHam N) (τ : ℝ) :
    circOp (bosonStepC H τ) = trotterStep H.opList τ :=
  circOp_bosonStepC_aux τ H.terms H.supp_nonempty

lemma circOp_bosonMidC {N : ℕ} (H : BosonPauliHam N) (T : ℝ) (r : ℕ) :
    circOp (bosonMidC H T r) = trotter H.opList T r := by
  unfold bosonMidC trotter
  have hrep : ∀ k : ℕ, circOp (List.replicate k (bosonStepC H (T / r))).flatten =
      trotterStep H.opList (T / r) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, circOp_append, ih, circOp_bosonStepC, pow_succ']
  exact hrep r

/-- **Part 2a — Exact Gate-Count Bound for Bosonic Trotter Circuit**:
    `(bosonTrotterCirc H T r b).length ≤ 6 * r * H.terms.length * N`. -/
theorem bosonTrotterCirc_length {N : ℕ} (H : BosonPauliHam N) (T : ℝ) (r b : ℕ) :
    (bosonTrotterCirc H T r b).length ≤ 6 * r * H.terms.length * N := by
  have hstep : (bosonStepC H (T / r)).length ≤ 6 * H.terms.length * N := by
    unfold bosonStepC
    rw [List.length_flatMap]
    have hmap : ∀ t ∈ H.terms, (rotC t.2 (t.1 * (T / r))).length ≤ 6 * N := fun t ht => by
      have hrot := (rotC_spec t.2 (H.supp_nonempty t ht) (t.1 * (T / r))).2.1
      have hcard : (supp t.2).card ≤ N := by
        calc (supp t.2).card ≤ Fintype.card (Mode 0 N) := Finset.card_le_univ _
          _ = N := by simp [Mode]
      omega
    have hsum := List.sum_le_length_nsmul
      (H.terms.map fun t => (rotC t.2 (t.1 * (T / r))).length) (6 * N) (fun a ha => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
        exact hmap t ht)
    simp only [List.length_map, smul_eq_mul] at hsum
    calc (H.terms.map fun t => (rotC t.2 (t.1 * (T / r))).length).sum
        ≤ H.terms.length * (6 * N) := hsum
      _ = 6 * H.terms.length * N := by ring
  unfold bosonTrotterCirc bosonMidC
  rw [List.length_map, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  calc r * (bosonStepC H (T / r)).length
      ≤ r * (6 * H.terms.length * N) := Nat.mul_le_mul_left r hstep
    _ = 6 * r * H.terms.length * N := by ring

lemma bosonMidC_countP_isRz {N : ℕ} (H : BosonPauliHam N) (T : ℝ) (r : ℕ) :
    (bosonMidC H T r).countP Gate.isRz = r * H.terms.length := by
  have hstep : (bosonStepC H (T / r)).countP Gate.isRz = H.terms.length := by
    unfold bosonStepC
    have hflat : ∀ ts : List (ℝ × (Mode 0 N → Fin 4)),
        (∀ t ∈ ts, (supp t.2).Nonempty) →
        (ts.flatMap fun t => rotC t.2 (t.1 * (T / r))).countP Gate.isRz = ts.length := by
      intro ts hs
      induction ts with
      | nil => simp
      | cons t ts ih =>
        rw [List.flatMap_cons, List.countP_append,
          ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)),
          (rotC_spec t.2 (hs t List.mem_cons_self) (t.1 * (T / r))).2.2.2,
          List.length_cons, add_comm]
    exact hflat H.terms H.supp_nonempty
  unfold bosonMidC
  have hrep : ∀ k : ℕ, (List.replicate k (bosonStepC H (T / r))).flatten.countP Gate.isRz =
      k * (bosonStepC H (T / r)).countP Gate.isRz := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih, Nat.succ_mul, add_comm]
  rw [hrep, hstep]

/-- **Part 2b — Trotter + `b`-Bit `R_z` Rounding Operator-Norm Error Bound**:
    For any `r ≠ 0` with `H.lam * |T| ≤ r`:
    `‖circOp (bosonTrotterCirc H T r b) - stepE H.HamPauli T‖
      ≤ 2 * (H.lam * T) ^ 2 / r + (r * H.terms.length : ℝ) / (4 * 2 ^ b)`. -/
theorem bosonTrotterCirc_error {N : ℕ} (H : BosonPauliHam N) (T : ℝ) {r b : ℕ}
    (hr0 : r ≠ 0) (hr : H.lam * |T| ≤ r) :
    ‖circOp (bosonTrotterCirc H T r b) - stepE H.HamPauli T‖ ≤
      2 * (H.lam * T) ^ 2 / r + (r * H.terms.length : ℝ) / (4 * (2 : ℝ) ^ b) := by
  set U := circOp (bosonTrotterCirc H T r b)
  set V := trotter H.opList T r
  set E := stepE H.HamPauli T
  have hTrot : ‖V - E‖ ≤ 2 * (H.lam * T) ^ 2 / r := by
    have hlam_le := H.norm_opList_sum_le
    have hhr : (H.opList.map norm).sum * |T| ≤ r :=
      (mul_le_mul_of_nonneg_right hlam_le (abs_nonneg T)).trans hr
    have h1 := trotter_error H.opList_herm T hr0 hhr
    refine h1.trans ?_
    have hnn : 0 ≤ (H.opList.map norm).sum := List.sum_nonneg (by simp)
    rw [mul_pow, mul_pow]
    gcongr
  have hRnd : ‖U - V‖ ≤ (r * H.terms.length : ℝ) / (4 * (2 : ℝ) ^ b) := by
    rw [norm_sub_rev]
    change ‖trotter H.opList T r - circOp ((bosonMidC H T r).map (Gate.rnd b))‖ ≤ _
    rw [← circOp_bosonMidC H T r]
    refine (norm_round_le b (bosonMidC H T r)).trans ?_
    rw [bosonMidC_countP_isRz H T r]
    push_cast
    exact le_rfl
  calc ‖U - E‖ = ‖(U - V) + (V - E)‖ := by abel_nf
    _ ≤ ‖U - V‖ + ‖V - E‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end Part2TrotterCirc

/-! ## Part 3: Born-Rule Hadamard-Test Estimator & General Bosonic BQP Containment -/

section Part3HadamardBQP

/-- Controlled-`W` unitary on ancilla `Fin 2` and `N`-qubit bosonic register `Occ 0 N`. -/
noncomputable def hadamardCtrl0 {N : ℕ} (W : Op 0 N) :
    Matrix (Fin 2 × Occ 0 N) (Fin 2 × Occ 0 N) ℂ :=
  p0 ⊗ₖ W + p1 ⊗ₖ (1 : Op 0 N)

/-- Initial Hadamard-test product state `|+⟩ ⊗ |vac0⟩`. -/
noncomputable def hadamardVacInit (N : ℕ) : Fin 2 × Occ 0 N → ℂ := fun q =>
  if q.2 = vacOcc N then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

/-- Born probability of measuring `0` on the ancilla in the real-part Hadamard test
    `(H ⊗ I) c-W (|+⟩|0⟩)`. -/
noncomputable def hadamardReProb {N : ℕ} (W : Op 0 N) : ℝ :=
  ∑ x : Occ 0 N,
    ‖(((hd ⊗ₖ (1 : Op 0 N)) * hadamardCtrl0 W) *ᵥ hadamardVacInit N) (0, x)‖ ^ 2

/-- Born probability of measuring `0` on the ancilla in the imaginary-part Hadamard test
    `(H S ⊗ I) c-W (|+⟩|0⟩)`. -/
noncomputable def hadamardImProb {N : ℕ} (W : Op 0 N) : ℝ :=
  ∑ x : Occ 0 N,
    ‖((((hd * sgate) ⊗ₖ (1 : Op 0 N)) * hadamardCtrl0 W) *ᵥ hadamardVacInit N) (0, x)‖ ^ 2

private lemma hadamardReState_eval {N : ℕ} (W : Op 0 N) (x : Occ 0 N) :
    (((hd ⊗ₖ (1 : Op 0 N)) * hadamardCtrl0 W) *ᵥ hadamardVacInit N) (0, x) =
      (2⁻¹ : ℂ) * (W x (vacOcc N) + if x = vacOcc N then 1 else 0) := by
  have hmul : (hd ⊗ₖ (1 : Op 0 N)) * hadamardCtrl0 W = (hd * p0) ⊗ₖ W + (hd * p1) ⊗ₖ 1 := by
    rw [hadamardCtrl0, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul]
  rw [hmul, Matrix.add_mulVec]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, kroneckerMap_apply, hadamardVacInit,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : (hd * p0) 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [hd, p0, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (hd * p0) 0 1 = 0 := by simp [hd, p0, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (hd * p1) 0 0 = 0 := by simp [hd, p1, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (hd * p1) 0 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [hd, p1, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h00, h01, h10, h11, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have h1 : ∑ y : Occ 0 N, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * W x y *
      (if y = vacOcc N then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) = (2⁻¹ : ℂ) * W x (vacOcc N) := by
    rw [Finset.sum_eq_single (vacOcc N)]
    · simp only [↓reduceIte]
      calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * W x (vacOcc N) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * W x (vacOcc N) := by ring
        _ = (2⁻¹ : ℂ) * W x (vacOcc N) := by rw [s2]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ y : Occ 0 N, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if x = y then (1 : ℂ) else 0) *
      (if y = vacOcc N then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) =
      (2⁻¹ : ℂ) * (if x = vacOcc N then 1 else 0) := by
    rw [Finset.sum_eq_single (vacOcc N)]
    · simp only [↓reduceIte]
      by_cases hx : x = vacOcc N
      · subst hx; simp [s2]
      · simp [hx]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, ← mul_add]

private lemma hadamardImState_eval {N : ℕ} (W : Op 0 N) (x : Occ 0 N) :
    ((((hd * sgate) ⊗ₖ (1 : Op 0 N)) * hadamardCtrl0 W) *ᵥ hadamardVacInit N) (0, x) =
      (2⁻¹ : ℂ) * (W x (vacOcc N) + Complex.I * (if x = vacOcc N then 1 else 0)) := by
  have hmul : ((hd * sgate) ⊗ₖ (1 : Op 0 N)) * hadamardCtrl0 W =
      (hd * sgate * p0) ⊗ₖ W + (hd * sgate * p1) ⊗ₖ 1 := by
    rw [hadamardCtrl0, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul]
  rw [hmul, Matrix.add_mulVec]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, kroneckerMap_apply, hadamardVacInit,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : (hd * sgate * p0) 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [hd, sgate, p0, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (hd * sgate * p0) 0 1 = 0 := by simp [hd, sgate, p0, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (hd * sgate * p1) 0 0 = 0 := by simp [hd, sgate, p1, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (hd * sgate * p1) 0 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I := by
    simp [hd, sgate, p1, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h00, h01, h10, h11, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have h1 : ∑ y : Occ 0 N, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * W x y *
      (if y = vacOcc N then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) = (2⁻¹ : ℂ) * W x (vacOcc N) := by
    rw [Finset.sum_eq_single (vacOcc N)]
    · simp only [↓reduceIte]
      calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * W x (vacOcc N) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * W x (vacOcc N) := by ring
        _ = (2⁻¹ : ℂ) * W x (vacOcc N) := by rw [s2]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ y : Occ 0 N, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I * (if x = y then (1 : ℂ) else 0) *
      (if y = vacOcc N then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) =
      (2⁻¹ : ℂ) * (Complex.I * (if x = vacOcc N then 1 else 0)) := by
    rw [Finset.sum_eq_single (vacOcc N)]
    · simp only [↓reduceIte]
      by_cases hx : x = vacOcc N
      · subst hx
        simp only [↓reduceIte, mul_one]
        calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
            = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * Complex.I := by ring
          _ = (2⁻¹ : ℂ) * Complex.I := by rw [s2]
      · simp [hx]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, ← mul_add]

/-- **Part 3a — Exact Born-Rule Hadamard-Test Identities**:
    For any unitary `W : Op 0 N` (`Wᴴ * W = 1`), the real and imaginary Hadamard-test ancilla
    Born probabilities lie in `[0, 1]` and satisfy
    `hadamardReProb W = (1 + (W vac0 vac0).re) / 2`,
    `hadamardImProb W = (1 + (W vac0 vac0).im) / 2`, and
    `(2 * hadamardReProb W - 1) + I * (2 * hadamardImProb W - 1) = W vac0 vac0`. -/
theorem boson_hadamard_born_spec {N : ℕ} {W : Op 0 N} (hW : Wᴴ * W = 1) :
    hadamardReProb W = (1 + (W (vacOcc N) (vacOcc N)).re) / 2 ∧
    hadamardReProb W ∈ Set.Icc (0 : ℝ) 1 ∧
    hadamardImProb W = (1 + (W (vacOcc N) (vacOcc N)).im) / 2 ∧
    hadamardImProb W ∈ Set.Icc (0 : ℝ) 1 ∧
    ((2 * hadamardReProb W - 1 : ℝ) : ℂ) + Complex.I * ((2 * hadamardImProb W - 1 : ℝ) : ℂ) =
      W (vacOcc N) (vacOcc N) := by
  have hcol : ∑ x : Occ 0 N, ‖W x (vacOcc N)‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun hW (vacOcc N)) (vacOcc N)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hre : hadamardReProb W = (1 + (W (vacOcc N) (vacOcc N)).re) / 2 := by
    unfold hadamardReProb
    simp_rw [hadamardReState_eval, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow]
    rw [← Finset.mul_sum]
    have hpt : ∀ x : Occ 0 N,
        ‖W x (vacOcc N) + (if x = vacOcc N then (1 : ℂ) else 0)‖ ^ 2 =
          ‖W x (vacOcc N)‖ ^ 2 +
            (if x = vacOcc N then (1 : ℝ) + 2 * (W (vacOcc N) (vacOcc N)).re else 0) := fun x => by
      by_cases hx : x = vacOcc N
      · subst hx
        simp only [↓reduceIte, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.one_re, Complex.one_im]
        ring
      · simp [hx]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hcol, Finset.sum_ite_eq' Finset.univ (vacOcc N)]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have him : hadamardImProb W = (1 + (W (vacOcc N) (vacOcc N)).im) / 2 := by
    unfold hadamardImProb
    simp_rw [hadamardImState_eval, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow]
    rw [← Finset.mul_sum]
    have hpt : ∀ x : Occ 0 N,
        ‖W x (vacOcc N) + Complex.I * (if x = vacOcc N then (1 : ℂ) else 0)‖ ^ 2 =
          ‖W x (vacOcc N)‖ ^ 2 +
            (if x = vacOcc N then (1 : ℝ) + 2 * (W (vacOcc N) (vacOcc N)).im else 0) := fun x => by
      by_cases hx : x = vacOcc N
      · subst hx
        simp only [↓reduceIte, mul_one, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.I_re, Complex.I_im]
        ring
      · simp [hx]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hcol, Finset.sum_ite_eq' Finset.univ (vacOcc N)]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hdiag_norm : ‖W (vacOcc N) (vacOcc N)‖ ≤ 1 := by
    have hsq : ‖W (vacOcc N) (vacOcc N)‖ ^ 2 ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (f := fun x : Occ 0 N => ‖W x (vacOcc N)‖ ^ 2)
        (fun x _ => sq_nonneg _) (Finset.mem_univ (vacOcc N))
    nlinarith [norm_nonneg (W (vacOcc N) (vacOcc N))]
  have hre_abs : |(W (vacOcc N) (vacOcc N)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hdiag_norm
  have him_abs : |(W (vacOcc N) (vacOcc N)).im| ≤ 1 := (Complex.abs_im_le_norm _).trans hdiag_norm
  refine ⟨hre, ?_, him, ?_, ?_⟩
  · rw [hre]; constructor <;> linarith [(abs_le.mp hre_abs).1, (abs_le.mp hre_abs).2]
  · rw [him]; constructor <;> linarith [(abs_le.mp him_abs).1, (abs_le.mp him_abs).2]
  · rw [hre, him]
    apply Complex.ext <;> simp <;> ring

/-- Independent Born-rule measurement law for real (`true`) and imaginary (`false`) Hadamard tests
    of a unitary `W : Op 0 N`. -/
noncomputable def bosonHadamardMeasure {N : ℕ} (W : Op 0 N) : Measure (Bool × ℕ → Bool) :=
  Measure.infinitePi fun x => bern (if x.1 then hadamardReProb W else hadamardImProb W)

instance bosonHadamardMeasure_isProb {N : ℕ} (W : Op 0 N) :
    IsProbabilityMeasure (bosonHadamardMeasure W) := by
  unfold bosonHadamardMeasure; infer_instance

/-- Real-part Hadamard-test shot `i`. -/
def shotRe (i : ℕ) (ω : Bool × ℕ → Bool) : ℝ := if ω (true, i) then 1 else 0

/-- Imaginary-part Hadamard-test shot `i`. -/
def shotIm (i : ℕ) (ω : Bool × ℕ → Bool) : ℝ := if ω (false, i) then 1 else 0

/-- Complex Born-rule Hadamard-test estimator for `e^{-i E₀ T} ⟨0 | W | 0⟩` using `M` real shots
    and `M` imaginary shots. -/
noncomputable def bosonGreenEst (E0 T : ℝ) (M : ℕ) (ω : Bool × ℕ → Bool) : ℂ :=
  Complex.exp (-(Complex.I * (E0 : ℂ) * (T : ℂ))) *
    (((2 * sampleMean shotRe M ω - 1 : ℝ) : ℂ) +
      Complex.I * ((2 * sampleMean shotIm M ω - 1 : ℝ) : ℂ))

private lemma measurable_shotRe (i : ℕ) : Measurable (shotRe i) :=
  (measurable_of_countable fun b : Bool => if b then (1 : ℝ) else 0).comp
    (measurable_pi_apply (true, i))

private lemma measurable_shotIm (i : ℕ) : Measurable (shotIm i) :=
  (measurable_of_countable fun b : Bool => if b then (1 : ℝ) else 0).comp
    (measurable_pi_apply (false, i))

private lemma indep_shotRe {N : ℕ} (W : Op 0 N) :
    iIndepFun shotRe (bosonHadamardMeasure W) := by
  have h := iIndepFun_infinitePi
    (P := fun x : Bool × ℕ => bern (if x.1 then hadamardReProb W else hadamardImProb W))
    (X := fun _ b => if b then (1 : ℝ) else 0) fun _ => measurable_of_countable _
  exact h.precomp (g := fun i => (true, i)) fun _ _ h => (Prod.mk.inj h).2

private lemma indep_shotIm {N : ℕ} (W : Op 0 N) :
    iIndepFun shotIm (bosonHadamardMeasure W) := by
  have h := iIndepFun_infinitePi
    (P := fun x : Bool × ℕ => bern (if x.1 then hadamardReProb W else hadamardImProb W))
    (X := fun _ b => if b then (1 : ℝ) else 0) fun _ => measurable_of_countable _
  exact h.precomp (g := fun i => (false, i)) fun _ _ h => (Prod.mk.inj h).2

private lemma integral_shotRe {N : ℕ} {W : Op 0 N} (hW : Wᴴ * W = 1) (i : ℕ) :
    (bosonHadamardMeasure W)[shotRe i] = hadamardReProb W := by
  have hmap : (bosonHadamardMeasure W).map (fun ω => ω (true, i)) = bern (hadamardReProb W) := by
    simpa [bosonHadamardMeasure] using
      Measure.infinitePi_map_eval
        (fun x : Bool × ℕ => bern (if x.1 then hadamardReProb W else hadamardImProb W)) (true, i)
  have h : (bosonHadamardMeasure W)[shotRe i] =
      ∫ b, (if b then (1 : ℝ) else 0) ∂bern (hadamardReProb W) := by
    rw [← hmap, integral_map (measurable_pi_apply _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [h, integral_bern, clip_eq (boson_hadamard_born_spec hW).2.1]
  simp

private lemma integral_shotIm {N : ℕ} {W : Op 0 N} (hW : Wᴴ * W = 1) (i : ℕ) :
    (bosonHadamardMeasure W)[shotIm i] = hadamardImProb W := by
  have hmap : (bosonHadamardMeasure W).map (fun ω => ω (false, i)) = bern (hadamardImProb W) := by
    simpa [bosonHadamardMeasure] using
      Measure.infinitePi_map_eval
        (fun x : Bool × ℕ => bern (if x.1 then hadamardReProb W else hadamardImProb W)) (false, i)
  have h : (bosonHadamardMeasure W)[shotIm i] =
      ∫ b, (if b then (1 : ℝ) else 0) ∂bern (hadamardImProb W) := by
    rw [← hmap, integral_map (measurable_pi_apply _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [h, integral_bern, clip_eq (boson_hadamard_born_spec hW).2.2.2.1]
  simp

private lemma log_twelve_le_three : Real.log 12 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have he3 : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
  rw [← Real.exp_natCast_mul] at he3
  norm_num at he3 ⊢
  linarith

/-- **Part 3b — Hoeffding Concentration of the Complex Born-Rule Hadamard-Test Estimator**:
    With `M ≥ 32 * Real.log (4 / η) / δ^2` real shots and `M` imaginary shots, the complex
    estimator `bosonGreenEst E0 T M` is within `δ` of `e^{-i E₀ T} * W vac0 vac0` with
    probability at least `1 - η`. -/
theorem boson_hadamard_estimator_concentration {N : ℕ} {W : Op 0 N} (hW : Wᴴ * W = 1)
    (E0 T : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {M : ℕ}
    (hM : 32 * Real.log (4 / η) / δ ^ 2 ≤ M) :
    1 - η ≤ (bosonHadamardMeasure W).real
      {ω | ‖bosonGreenEst E0 T M ω -
        Complex.exp (-(Complex.I * (E0 : ℂ) * (T : ℂ))) * W (vacOcc N) (vacOcc N)‖ < δ} := by
  have hM' : Real.log (2 / (η / 2)) / (2 * (δ / 4) ^ 2) ≤ M := by
    have hrew : Real.log (2 / (η / 2)) / (2 * (δ / 4) ^ 2) = 8 * Real.log (4 / η) / δ ^ 2 := by
      have h4 : 2 / (η / 2) = 4 / η := by ring
      rw [h4]; ring
    rw [hrew]
    have hlog : 0 ≤ Real.log (4 / η) ∨ Real.log (4 / η) < 0 := le_or_gt 0 _
    rcases hlog with hlog | hlog
    · have : 8 * Real.log (4 / η) / δ ^ 2 ≤ 32 * Real.log (4 / η) / δ ^ 2 := by gcongr; norm_num
      linarith
    · have hneg : 8 * Real.log (4 / η) / δ ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg δ)
      linarith [Nat.cast_nonneg (α := ℝ) M]
  have hre_tail := (hoeffding_mean (indep_shotRe W) measurable_shotRe
    (fun i => ae_of_all _ fun ω => by unfold shotRe; split_ifs <;> simp)
    (integral_shotRe hW) M (by positivity : (0 : ℝ) ≤ δ / 4)).trans
    (two_exp_le (by positivity : (0 : ℝ) < δ / 4) (half_pos hη) hM')
  have him_tail := (hoeffding_mean (indep_shotIm W) measurable_shotIm
    (fun i => ae_of_all _ fun ω => by unfold shotIm; split_ifs <;> simp)
    (integral_shotIm hW) M (by positivity : (0 : ℝ) ≤ δ / 4)).trans
    (two_exp_le (by positivity : (0 : ℝ) < δ / 4) (half_pos hη) hM')
  set badRe := {ω | δ / 4 ≤ |sampleMean shotRe M ω - hadamardReProb W|}
  set badIm := {ω | δ / 4 ≤ |sampleMean shotIm M ω - hadamardImProb W|}
  have hbad : (bosonHadamardMeasure W).real (badRe ∪ badIm) ≤ η := by
    calc (bosonHadamardMeasure W).real (badRe ∪ badIm)
        ≤ (bosonHadamardMeasure W).real badRe + (bosonHadamardMeasure W).real badIm :=
          measureReal_union_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add hre_tail him_tail
      _ = η := add_halves η
  refine prob_ge_one_sub (t := badRe ∪ badIm) (fun ω => ?_) hbad
  by_cases hω : ω ∈ badRe ∪ badIm
  · exact Or.inr hω
  · left
    simp only [Set.mem_union, not_or, badRe, badIm, Set.mem_ofPred_eq, not_le] at hω
    obtain ⟨h1, h2⟩ := hω
    have hspec := (boson_hadamard_born_spec hW).2.2.2.2
    have hphase_norm : ‖Complex.exp (-(Complex.I * (E0 : ℂ) * (T : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (E0 : ℂ) * (T : ℂ)) = ((-(E0 * T) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    simp only [Set.mem_ofPred_eq, bosonGreenEst]
    rw [← mul_sub, norm_mul, hphase_norm, one_mul, ← hspec]
    have hsplit : (((2 * sampleMean shotRe M ω - 1 : ℝ) : ℂ) +
          Complex.I * ((2 * sampleMean shotIm M ω - 1 : ℝ) : ℂ)) -
        (((2 * hadamardReProb W - 1 : ℝ) : ℂ) +
          Complex.I * ((2 * hadamardImProb W - 1 : ℝ) : ℂ)) =
        (((2 * (sampleMean shotRe M ω - hadamardReProb W) : ℝ) : ℂ)) +
          Complex.I * (((2 * (sampleMean shotIm M ω - hadamardImProb W) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hsplit]
    calc ‖((2 * (sampleMean shotRe M ω - hadamardReProb W) : ℝ) : ℂ) +
            Complex.I * ((2 * (sampleMean shotIm M ω - hadamardImProb W) : ℝ) : ℂ)‖
        ≤ ‖((2 * (sampleMean shotRe M ω - hadamardReProb W) : ℝ) : ℂ)‖ +
          ‖Complex.I * ((2 * (sampleMean shotIm M ω - hadamardImProb W) : ℝ) : ℂ)‖ :=
            norm_add_le _ _
      _ = 2 * |sampleMean shotRe M ω - hadamardReProb W| +
          2 * |sampleMean shotIm M ω - hadamardImProb W| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      _ < 2 * (δ / 4) + 2 * (δ / 4) := by linarith
      _ = δ := by ring

/-- **Part 3c — General Bosonic Equilibrium BQP Containment Theorem (on `Op 0 N`)**:
    For ANY `N`, any Pauli-decomposed bosonic Hamiltonian `H : BosonPauliHam N` with exact
    vacuum ground state `H.Ham |0⟩ = 0` and spectral gap `≥ Δ > 0` on `|0⟩⊥`, any modes
    `out, inp : Fin N`, any real time `T`, any target accuracy `ε ∈ (0, 1]`, and any inverse
    temperature `β > 0` satisfying `(2 ^ N : ℝ) * exp (-(β * Δ)) ≤ ε / 8`
    (which holds for `β ≥ (N * log 2 + log (8 / ε)) / Δ = poly(N, 1/Δ, log(1/ε))`):
    There exist explicit polynomial parameters `r, b, M : ℕ` and explicit `Qubit.Gate 0 N`
    circuit `W_circ = [.x (.inr out)] ++ bosonTrotterCirc H T r b ++ [.x (.inr inp)]` such that
    the Born-rule Hadamard-test estimator satisfies
    `P.real {ω | ‖bosonGreenEst H.E0 T M ω - G^>_{out,in}(T)‖ ≤ ε} ≥ 2 / 3`,
    with all resource counts explicitly bounded by polynomials in `(N, H.terms.length, H.lam, |T|, 1/ε)`. -/
theorem boson_equilibrium_bqp_containment_general {N : ℕ} (H : BosonPauliHam N)
    {Δ β ε : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hε : 0 < ε) (_hε1 : ε ≤ 1)
    (hvac : H.Ham *ᵥ (fockBasisVec (vacOcc N)).ofLp = 0)
    (hgap : ∀ ψ : EuclideanSpace ℂ (Occ 0 N), ψ (vacOcc N) = 0 →
      Δ * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H.Ham ψ)).re)
    (hgibbs : (2 ^ N : ℝ) * Real.exp (-(β * Δ)) ≤ ε / 8)
    (out inp : Fin N) (T : ℝ) :
    let G_gt : ℂ :=
      (gibbs H.Ham β * ((fockEvol H.Ham T)ᴴ * bosonAnnihQ out * fockEvol H.Ham T *
        (bosonAnnihQ inp)ᴴ)).trace
    let S := H.terms.length
    let Λ := H.lam
    ∃ (r b M : ℕ),
      let W_circ : List (Gate 0 N) :=
        [.x (.inr out)] ++ bosonTrotterCirc H T r b ++ [.x (.inr inp)]
      (r : ℝ) ≤ Λ * |T| + 16 * (Λ * T) ^ 2 / ε + 3 ∧
      (b : ℝ) ≤ 2 * (r : ℝ) * (S : ℝ) / ε + 3 ∧
      (M : ℝ) ≤ 384 / ε ^ 2 + 2 ∧
      W_circ.length ≤ 6 * r * S * N + 2 ∧
      (2 / 3 : ℝ) ≤ (bosonHadamardMeasure (circOp W_circ)).real
        {ω | ‖bosonGreenEst H.E0 T M ω - G_gt‖ ≤ ε} := by
  intro G_gt S Λ
  set r : ℕ := Nat.ceil (Λ * |T|) + Nat.ceil (16 * (Λ * T) ^ 2 / ε) + 1
  set b : ℕ := Nat.log 2 (Nat.ceil (2 * (r : ℝ) * (S : ℝ) / ε) + 1) + 1
  set M : ℕ := Nat.ceil (384 / ε ^ 2) + 1
  refine ⟨r, b, M, ?_, ?_, ?_, ?_, ?_⟩
  · -- Polynomial bound on `r`
    have h1 : (Nat.ceil (Λ * |T|) : ℝ) < Λ * |T| + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg H.lam_nonneg (abs_nonneg T))
    have h2 : (Nat.ceil (16 * (Λ * T) ^ 2 / ε) : ℝ) < 16 * (Λ * T) ^ 2 / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hr_cast : (r : ℝ) = (Nat.ceil (Λ * |T|) : ℝ) + (Nat.ceil (16 * (Λ * T) ^ 2 / ε) : ℝ) + 1 := by
      dsimp only [r]; push_cast; ring
    linarith
  · -- Logarithmic/polynomial bound on `b`
    have hlog_le : Nat.log 2 (Nat.ceil (2 * (r : ℝ) * (S : ℝ) / ε) + 1) ≤
        Nat.ceil (2 * (r : ℝ) * (S : ℝ) / ε) + 1 := Nat.log_le_self 2 _
    have hceil : (Nat.ceil (2 * (r : ℝ) * (S : ℝ) / ε) : ℝ) < 2 * (r : ℝ) * (S : ℝ) / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hb_le : (b : ℝ) ≤ (Nat.ceil (2 * (r : ℝ) * (S : ℝ) / ε) : ℝ) + 2 := by
      have hnat : b ≤ Nat.ceil (2 * (r : ℝ) * (S : ℝ) / ε) + 2 := by
        dsimp only [b]; omega
      exact_mod_cast hnat
    linarith
  · -- Polynomial bound on `M`
    have hceil : (Nat.ceil (384 / ε ^ 2) : ℝ) < 384 / ε ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hM_cast : (M : ℝ) = (Nat.ceil (384 / ε ^ 2) : ℝ) + 1 := by
      dsimp only [M]; push_cast; ring
    linarith
  · -- Explicit gate-count bound on `W_circ`
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hlen := bosonTrotterCirc_length H T r b
    dsimp only [S]
    omega
  · -- Born-rule accuracy ≥ 2/3
    set W_circ : List (Gate 0 N) :=
      [.x (.inr out)] ++ bosonTrotterCirc H T r b ++ [.x (.inr inp)]
    set U : Op 0 N := circOp (bosonTrotterCirc H T r b)
    set E : Op 0 N := stepE H.HamPauli T
    set W : Op 0 N := circOp W_circ
    set φ : ℂ := Complex.exp (-(Complex.I * (H.E0 : ℂ) * (T : ℂ)))
    have hW_u : Wᴴ * W = 1 := circOp_unitary W_circ
    have hW_eq : W = gate (.inr out) sx * U * gate (.inr inp) sx := by
      simp only [W, W_circ, U, circOp_append, circOp_cons, circOp_nil, Matrix.mul_one, Gate.op]
    -- 1. Matrix-element identity: `W vac0 vac0 = U (singleOcc out) (singleOcc inp)`.
    have hW_vac : W (vacOcc N) (vacOcc N) = U (singleOcc out) (singleOcc inp) := by
      have hinner : W (vacOcc N) (vacOcc N) =
          @inner ℂ _ _ (fockBasisVec (vacOcc N))
            (Matrix.toEuclideanLin W (fockBasisVec (vacOcc N))) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        change _ = star (fockBasisVec (vacOcc N)).ofLp ⬝ᵥ (W *ᵥ (fockBasisVec (vacOcc N)).ofLp)
        simp only [dotProduct, Matrix.mulVec, fockBasisVec, WithLp.ofLp_toLp, Pi.star_apply]
        rw [Finset.sum_eq_single (vacOcc N)]
        · simp only [↓reduceIte, star_one, one_mul]
          rw [Finset.sum_eq_single (vacOcc N)]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner, hW_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star (fockBasisVec (vacOcc N)).ofLp ⬝ᵥ
        ((gate (.inr out) sx * U * gate (.inr inp) sx) *ᵥ (fockBasisVec (vacOcc N)).ofLp) = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        bosonX_mulVec_vac inp, Matrix.dotProduct_mulVec]
      have hrow : star (fockBasisVec (vacOcc N)).ofLp ᵥ* gate (.inr out) sx =
          star (fockBasisVec (singleOcc out)).ofLp := by
        have h := congrArg star (bosonX_mulVec_vac out)
        rwa [Matrix.star_mulVec, gate_conj, sx_herm] at h
      rw [hrow]
      simp only [dotProduct, Matrix.mulVec, fockBasisVec, WithLp.ofLp_toLp, Pi.star_apply]
      rw [Finset.sum_eq_single (singleOcc out)]
      · simp only [↓reduceIte, star_one, one_mul]
        rw [Finset.sum_eq_single (singleOcc inp)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- 2. Exact vacuum Green's function equals `φ * E (singleOcc out) (singleOcc inp)`.
    have hvac_G : @inner ℂ _ _ (fockBasisVec (vacOcc N))
        (Matrix.toEuclideanLin
          ((fockEvol H.Ham T)ᴴ * bosonAnnihQ out * fockEvol H.Ham T * (bosonAnnihQ inp)ᴴ)
          (fockBasisVec (vacOcc N))) =
        φ * E (singleOcc out) (singleOcc inp) := by
      have hU_vac : fockEvol H.Ham T *ᵥ (fockBasisVec (vacOcc N)).ofLp =
          (fockBasisVec (vacOcc N)).ofLp := fockEvol_mulVec_vac_zero H.ham_herm (vacOcc N) hvac T
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star (fockBasisVec (vacOcc N)).ofLp ⬝ᵥ
        (((fockEvol H.Ham T)ᴴ * bosonAnnihQ out * fockEvol H.Ham T * (bosonAnnihQ inp)ᴴ) *ᵥ
          (fockBasisVec (vacOcc N)).ofLp) = _
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, bosonAnnihQ_create_vac inp, Matrix.dotProduct_mulVec]
      have hrow1 : star (fockBasisVec (vacOcc N)).ofLp ᵥ* (fockEvol H.Ham T)ᴴ =
          star (fockBasisVec (vacOcc N)).ofLp := by
        have h := congrArg star hU_vac
        rwa [Matrix.star_mulVec] at h
      rw [hrow1, Matrix.dotProduct_mulVec]
      have hrow2 : star (fockBasisVec (vacOcc N)).ofLp ᵥ* bosonAnnihQ out =
          star (fockBasisVec (singleOcc out)).ofLp := by
        have h := congrArg star (bosonAnnihQ_create_vac out)
        rwa [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose] at h
      rw [hrow2]
      simp only [dotProduct, Matrix.mulVec, fockBasisVec, WithLp.ofLp_toLp, Pi.star_apply]
      rw [Finset.sum_eq_single (singleOcc out)]
      · simp only [↓reduceIte, star_one, one_mul]
        rw [Finset.sum_eq_single (singleOcc inp)]
        · simp only [↓reduceIte, mul_one, H.fockEvol_eq_phase_mul_stepE T, Matrix.smul_apply,
            smul_eq_mul]
          rfl
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- 3. Gibbs-to-vacuum error `≤ ε / 4`.
    have hX_norm : ‖(fockEvol H.Ham T)ᴴ * bosonAnnihQ out * fockEvol H.Ham T *
        (bosonAnnihQ inp)ᴴ‖ ≤ 1 := by
      have h1 : ‖fockEvol H.Ham T‖ ≤ 1 := norm_fockEvol_le_one H.Ham H.ham_herm T
      have h2 : ‖(fockEvol H.Ham T)ᴴ‖ ≤ 1 := by
        rw [fockEvol_conjTranspose H.Ham H.ham_herm T]
        exact norm_fockEvol_le_one H.Ham H.ham_herm (-T)
      have h3 : ‖bosonAnnihQ out‖ ≤ 1 := norm_bosonAnnihQ_le_one out
      have h4 : ‖(bosonAnnihQ inp)ᴴ‖ ≤ 1 := norm_bosonCreateQ_le_one inp
      calc ‖(fockEvol H.Ham T)ᴴ * bosonAnnihQ out * fockEvol H.Ham T * (bosonAnnihQ inp)ᴴ‖
          ≤ ‖(fockEvol H.Ham T)ᴴ * bosonAnnihQ out * fockEvol H.Ham T‖ * ‖(bosonAnnihQ inp)ᴴ‖ :=
            norm_mul_le _ _
        _ ≤ (‖(fockEvol H.Ham T)ᴴ * bosonAnnihQ out‖ * ‖fockEvol H.Ham T‖) * ‖(bosonAnnihQ inp)ᴴ‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ((‖(fockEvol H.Ham T)ᴴ‖ * ‖bosonAnnihQ out‖) * ‖fockEvol H.Ham T‖) *
            ‖(bosonAnnihQ inp)ᴴ‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ((1 * 1) * 1) * 1 := by gcongr
        _ = 1 := by norm_num
    have hcard_occ : ((Fintype.card (Occ 0 N) - 1 : ℕ) : ℝ) ≤ (2 ^ N : ℝ) := by
      have hle : Fintype.card (Occ 0 N) - 1 ≤ 2 ^ N := by
        have hc : Fintype.card (Occ 0 N) = 2 ^ N := by simp [Occ]
        omega
      exact_mod_cast hle
    have herr_gibbs : ‖G_gt - φ * E (singleOcc out) (singleOcc inp)‖ ≤ ε / 4 := by
      rw [← hvac_G]
      have hg := gibbs_vacuum_trace_bound H.ham_herm (vacOcc N) hΔ.le hβ.le hvac hgap
        ((fockEvol H.Ham T)ᴴ * bosonAnnihQ out * fockEvol H.Ham T * (bosonAnnihQ inp)ᴴ)
      refine hg.trans ?_
      have hexp_nn : 0 ≤ Real.exp (-(β * Δ)) := (Real.exp_pos _).le
      calc 2 * ‖(fockEvol H.Ham T)ᴴ * bosonAnnihQ out * fockEvol H.Ham T * (bosonAnnihQ inp)ᴴ‖ *
              (((Fintype.card (Occ 0 N) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)))
          ≤ 2 * 1 * ((2 ^ N : ℝ) * Real.exp (-(β * Δ))) := by gcongr
        _ ≤ 2 * 1 * (ε / 8) := by gcongr
        _ = ε / 4 := by ring
    -- 4. Trotter + rounding error `≤ ε / 4`.
    have hr0 : r ≠ 0 := by dsimp only [r]; omega
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have hr_lam : Λ * |T| ≤ r := by
      have h1 : Λ * |T| ≤ (Nat.ceil (Λ * |T|) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Λ * |T|) : ℝ) ≤ (r : ℝ) := by dsimp only [r]; exact_mod_cast (by omega : Nat.ceil (Λ * |T|) ≤ _)
      linarith
    have hr_trot : 2 * (Λ * T) ^ 2 / r ≤ ε / 8 := by
      have h1 : 16 * (Λ * T) ^ 2 / ε ≤ (r : ℝ) := by
        have hc : 16 * (Λ * T) ^ 2 / ε ≤ (Nat.ceil (16 * (Λ * T) ^ 2 / ε) : ℝ) := Nat.le_ceil _
        have hle : (Nat.ceil (16 * (Λ * T) ^ 2 / ε) : ℝ) ≤ (r : ℝ) := by
          dsimp only [r]; exact_mod_cast (by omega : Nat.ceil (16 * (Λ * T) ^ 2 / ε) ≤ _)
        linarith
      rw [div_le_iff₀ hr_pos]
      have h2 : 16 * (Λ * T) ^ 2 ≤ (r : ℝ) * ε := (div_le_iff₀ hε).mp h1
      linarith
    have hb_rnd : (r * S : ℝ) / (4 * (2 : ℝ) ^ b) ≤ ε / 8 := by
      have hpow_nat : Nat.ceil (2 * (r : ℝ) * (S : ℝ) / ε) + 1 < 2 ^ b :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have hpow_r : 2 * (r : ℝ) * (S : ℝ) / ε ≤ (2 : ℝ) ^ b := by
        have h1 : 2 * (r : ℝ) * (S : ℝ) / ε ≤ (Nat.ceil (2 * (r : ℝ) * (S : ℝ) / ε) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (2 * (r : ℝ) * (S : ℝ) / ε) : ℝ) ≤ (2 : ℝ) ^ b := by
          have : Nat.ceil (2 * (r : ℝ) * (S : ℝ) / ε) ≤ 2 ^ b := by omega
          exact_mod_cast this
        linarith
      rw [div_le_iff₀ (by positivity)]
      have h3 : 2 * (r : ℝ) * (S : ℝ) ≤ (2 : ℝ) ^ b * ε := (div_le_iff₀ hε).mp hpow_r
      linarith
    have hUE : ‖U - E‖ ≤ ε / 4 := by
      have h := bosonTrotterCirc_error H T hr0 hr_lam (b := b)
      linarith
    have hphase_norm : ‖φ‖ = 1 := by
      dsimp only [φ]
      rw [show -(Complex.I * (H.E0 : ℂ) * (T : ℂ)) = ((-(H.E0 * T) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have herr_circ : ‖φ * W (vacOcc N) (vacOcc N) - φ * E (singleOcc out) (singleOcc inp)‖ ≤ ε / 4 := by
      rw [hW_vac, ← mul_sub, norm_mul, hphase_norm, one_mul]
      have hentry : ‖(U - E) (singleOcc out) (singleOcc inp)‖ ≤ ‖U - E‖ := by
        have h1 : (U - E) (singleOcc out) (singleOcc inp) =
            @inner ℂ _ _ (fockBasisVec (singleOcc out))
              (Matrix.toEuclideanLin (U - E) (fockBasisVec (singleOcc inp))) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          change _ = star (fockBasisVec (singleOcc out)).ofLp ⬝ᵥ
            ((U - E) *ᵥ (fockBasisVec (singleOcc inp)).ofLp)
          simp only [dotProduct, Matrix.mulVec, fockBasisVec, WithLp.ofLp_toLp, Pi.star_apply]
          rw [Finset.sum_eq_single (singleOcc out)]
          · simp only [↓reduceIte, star_one, one_mul]
            rw [Finset.sum_eq_single (singleOcc inp)]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1]
        have hop : ‖Matrix.toEuclideanLin (U - E) (fockBasisVec (singleOcc inp))‖ ≤
            ‖U - E‖ * ‖fockBasisVec (singleOcc inp)‖ := by
          rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.le_opNorm _ _
        calc ‖@inner ℂ _ _ (fockBasisVec (singleOcc out))
                (Matrix.toEuclideanLin (U - E) (fockBasisVec (singleOcc inp)))‖
            ≤ ‖fockBasisVec (singleOcc out)‖ *
                ‖Matrix.toEuclideanLin (U - E) (fockBasisVec (singleOcc inp))‖ :=
              norm_inner_le_norm _ _
          _ ≤ ‖fockBasisVec (singleOcc out)‖ * (‖U - E‖ * ‖fockBasisVec (singleOcc inp)‖) :=
              mul_le_mul_of_nonneg_left hop (norm_nonneg _)
          _ = ‖U - E‖ := by rw [norm_fockBasisVec, norm_fockBasisVec]; ring
      exact hentry.trans hUE
    -- 5. Statistical concentration with `δ = ε / 2` and `η = 1 / 3` (`1 - η = 2 / 3`).
    have hM_bound : 32 * Real.log (4 / (1 / 3 : ℝ)) / (ε / 2) ^ 2 ≤ (M : ℝ) := by
      have h43 : (4 : ℝ) / (1 / 3 : ℝ) = 12 := by norm_num
      rw [h43]
      have h1 : 32 * Real.log 12 / (ε / 2) ^ 2 ≤ 384 / ε ^ 2 := by
        have hl := log_twelve_le_three
        have hrew : 32 * Real.log 12 / (ε / 2) ^ 2 = 128 * Real.log 12 / ε ^ 2 := by ring
        rw [hrew]
        gcongr
        linarith
      have h2 : 384 / ε ^ 2 ≤ (M : ℝ) := by
        have hc : 384 / ε ^ 2 ≤ (Nat.ceil (384 / ε ^ 2) : ℝ) := Nat.le_ceil _
        have hle : (Nat.ceil (384 / ε ^ 2) : ℝ) ≤ (M : ℝ) := by dsimp only [M]; push_cast; linarith
        linarith
      linarith
    have hconc := boson_hadamard_estimator_concentration hW_u H.E0 T
      (δ := ε / 2) (η := 1 / 3) (half_pos hε) (by norm_num) hM_bound
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hconc
    refine hconc.trans (measureReal_mono fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri1 : ‖bosonGreenEst H.E0 T M ω - G_gt‖ ≤
        ‖bosonGreenEst H.E0 T M ω - φ * W (vacOcc N) (vacOcc N)‖ +
        ‖φ * W (vacOcc N) (vacOcc N) - φ * E (singleOcc out) (singleOcc inp)‖ +
        ‖φ * E (singleOcc out) (singleOcc inp) - G_gt‖ := by
      calc ‖bosonGreenEst H.E0 T M ω - G_gt‖
          = ‖(bosonGreenEst H.E0 T M ω - φ * W (vacOcc N) (vacOcc N)) +
              ((φ * W (vacOcc N) (vacOcc N) - φ * E (singleOcc out) (singleOcc inp)) +
                (φ * E (singleOcc out) (singleOcc inp) - G_gt))‖ := by abel_nf
        _ ≤ ‖bosonGreenEst H.E0 T M ω - φ * W (vacOcc N) (vacOcc N)‖ +
            ‖(φ * W (vacOcc N) (vacOcc N) - φ * E (singleOcc out) (singleOcc inp)) +
              (φ * E (singleOcc out) (singleOcc inp) - G_gt)‖ := norm_add_le _ _
        _ ≤ _ := by
            have hna := norm_add_le
              (φ * W (vacOcc N) (vacOcc N) - φ * E (singleOcc out) (singleOcc inp))
              (φ * E (singleOcc out) (singleOcc inp) - G_gt)
            linarith
    rw [norm_sub_rev (φ * E (singleOcc out) (singleOcc inp)) G_gt] at htri1
    linarith

/-- **Part 3d — General Bosonic BQP Containment on `Fin N → Bool`**:
    Direct bridge to `BosonEquilibriumHardness`'s `Matrix (Fin N → Bool) (Fin N → Bool) ℂ`
    formulation via the canonical isomorphism `reindexBoson`. -/
theorem boson_equilibrium_bqp_containment_bool {N : ℕ}
    (H_bool : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (H : BosonPauliHam N) (hEq : reindexBoson H_bool = H.Ham)
    {Δ β ε : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hvac : H_bool *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0)
    (hgap : ∀ ψ : EuclideanSpace ℂ (Fin N → Bool), ψ (fun _ => false) = 0 →
      Δ * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H_bool ψ)).re)
    (hgibbs : (2 ^ N : ℝ) * Real.exp (-(β * Δ)) ≤ ε / 8)
    (out inp : Fin N) (T : ℝ) :
    let G_gt : ℂ :=
      (gibbs H_bool β * ((fockEvol H_bool T)ᴴ * bosonAnnih out * fockEvol H_bool T *
        (bosonAnnih inp)ᴴ)).trace
    let S := H.terms.length
    let Λ := H.lam
    ∃ (r b M : ℕ),
      let W_circ : List (Gate 0 N) :=
        [.x (.inr out)] ++ bosonTrotterCirc H T r b ++ [.x (.inr inp)]
      (r : ℝ) ≤ Λ * |T| + 16 * (Λ * T) ^ 2 / ε + 3 ∧
      (b : ℝ) ≤ 2 * (r : ℝ) * (S : ℝ) / ε + 3 ∧
      (M : ℝ) ≤ 384 / ε ^ 2 + 2 ∧
      W_circ.length ≤ 6 * r * S * N + 2 ∧
      (2 / 3 : ℝ) ≤ (bosonHadamardMeasure (circOp W_circ)).real
        {ω | ‖bosonGreenEst H.E0 T M ω - G_gt‖ ≤ ε} := by
  intro G_gt S Λ
  have hG_eq : G_gt =
      (gibbs H.Ham β * ((fockEvol H.Ham T)ᴴ * bosonAnnihQ out * fockEvol H.Ham T *
        (bosonAnnihQ inp)ᴴ)).trace := by
    dsimp only [G_gt]
    rw [← reindexBoson_trace, reindexBoson_mul, reindexBoson_mul, reindexBoson_mul,
      reindexBoson_mul, reindexBoson_gibbs, reindexBoson_conjTranspose, reindexBoson_fockEvol,
      reindexBoson_bosonAnnih, reindexBoson_conjTranspose, reindexBoson_bosonAnnih, hEq]
  rw [hG_eq]
  exact boson_equilibrium_bqp_containment_general H hΔ hβ hε hε1
    (hEq ▸ reindexBoson_mulVec_vac hvac) (hEq ▸ reindexBoson_gap hgap) hgibbs out inp T

end Part3HadamardBQP

/-! ## Part 4: Exact Bosonic Pauli Decompositions & Complex Pauli-String Algebra -/

section Part4PauliDecomp

/-- Single-site Pauli string `σ_a` on bosonic mode `p`. -/
def singleP {N : ℕ} (p : Fin N) (a : Fin 4) : Mode 0 N → Fin 4 :=
  Function.update 0 (.inr p) a

/-- Two-site Pauli string `σ_a` on `p` and `σ_b` on `q`. -/
def pairP {N : ℕ} (p q : Fin N) (a b : Fin 4) : Mode 0 N → Fin 4 :=
  Function.update (singleP p a) (.inr q) b

/-- Three-site Pauli string on `p, q, r`. -/
def tripleP {N : ℕ} (p q r : Fin N) (a b c : Fin 4) : Mode 0 N → Fin 4 :=
  Function.update (pairP p q a b) (.inr r) c

/-- Four-site Pauli string on `p, q, r, s`. -/
def quadP {N : ℕ} (p q r s : Fin N) (a b c d : Fin 4) : Mode 0 N → Fin 4 :=
  Function.update (tripleP p q r a b c) (.inr s) d

lemma supp_singleP {N : ℕ} (p : Fin N) {a : Fin 4} (ha : a ≠ 0) :
    (supp (singleP p a)).Nonempty :=
  ⟨.inr p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [singleP, ha]⟩⟩

lemma supp_pairP {N : ℕ} {p q : Fin N} {a b : Fin 4} (hb : b ≠ 0) :
    (supp (pairP p q a b)).Nonempty :=
  ⟨.inr q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pairP, hb]⟩⟩

lemma gate_pauli_eq_pstr {N : ℕ} (p : Fin N) (a : Fin 4) :
    gate (m := 0) (L := N) (.inr p) (pauli a) = pstr (singleP p a) := by
  rw [gate, singleP, pstr_update]
  rfl

lemma pstr_singleP_mul_ne {N : ℕ} {p q : Fin N} (hpq : p ≠ q) (a b : Fin 4) :
    pstr (singleP p a) * pstr (singleP q b) = pstr (pairP p q a b) := by
  rw [pstr, pstr, tensO_mul, pairP, singleP, pstr_update2]
  congr 1
  funext j
  by_cases hjq : j = .inr q
  · subst hjq
    have hne : (.inr q : Mode 0 N) ≠ .inr p := fun h => hpq (Sum.inr_injective h).symm
    simp [singleP, Function.update_of_ne hne, pauli]
  · by_cases hjp : j = .inr p
    · subst hjp
      simp [singleP, Function.update_of_ne hjq, pauli]
    · simp [singleP, Function.update_of_ne hjq, Function.update_of_ne hjp, pauli]

lemma pstr_pairP_mul_ne {N : ℕ} {p q r : Fin N} (hpr : p ≠ r) (hqr : q ≠ r) (a b c : Fin 4) :
    pstr (pairP p q a b) * pstr (singleP r c) = pstr (tripleP p q r a b c) := by
  rw [pstr, pstr, tensO_mul, tripleP, pstr]
  congr 1
  funext j
  by_cases hjr : j = .inr r
  · subst hjr
    have h1 : (.inr r : Mode 0 N) ≠ .inr q := fun h => hqr (Sum.inr_injective h).symm
    have h2 : (.inr r : Mode 0 N) ≠ .inr p := fun h => hpr (Sum.inr_injective h).symm
    simp [pairP, singleP, Function.update_of_ne h1, Function.update_of_ne h2, pauli]
  · simp [singleP, Function.update_of_ne hjr, pauli]

lemma pstr_tripleP_mul_ne {N : ℕ} {p q r s : Fin N} (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    (a b c d : Fin 4) :
    pstr (tripleP p q r a b c) * pstr (singleP s d) = pstr (quadP p q r s a b c d) := by
  rw [pstr, pstr, tensO_mul, quadP, pstr]
  congr 1
  funext j
  by_cases hjs : j = .inr s
  · subst hjs
    have h1 : (.inr s : Mode 0 N) ≠ .inr r := fun h => hrs (Sum.inr_injective h).symm
    have h2 : (.inr s : Mode 0 N) ≠ .inr q := fun h => hqs (Sum.inr_injective h).symm
    have h3 : (.inr s : Mode 0 N) ≠ .inr p := fun h => hps (Sum.inr_injective h).symm
    simp [tripleP, pairP, singleP, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, pauli]
  · simp [singleP, Function.update_of_ne hjs, pauli]

/-- Exact 2-Pauli decomposition of hard-core bosonic annihilation `a_p = (X_p + i Y_p) / 2`. -/
theorem bosonAnnihQ_pauli {N : ℕ} (p : Fin N) :
    bosonAnnihQ p = (2⁻¹ : ℂ) • pstr (singleP p 1) + (Complex.I / 2) • pstr (singleP p 2) := by
  have hlo : lo = (2⁻¹ : ℂ) • pauli 1 + (Complex.I / 2) • pauli 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lo, pauli, sx, sy] <;>
      first
      | linear_combination (-1 / 2 : ℂ) * Complex.I_sq
      | linear_combination (1 / 2 : ℂ) * Complex.I_sq
  rw [bosonAnnihQ, hlo, gate_add, gate_smul, gate_smul, gate_pauli_eq_pstr, gate_pauli_eq_pstr]

/-- Exact 2-Pauli decomposition of hard-core bosonic creation `a_p† = (X_p - i Y_p) / 2`. -/
theorem bosonCreateQ_pauli {N : ℕ} (p : Fin N) :
    (bosonAnnihQ p)ᴴ = (2⁻¹ : ℂ) • pstr (singleP p 1) - (Complex.I / 2) • pstr (singleP p 2) := by
  rw [bosonAnnihQ_pauli, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, pstr_herm, pstr_herm]
  simp only [star_inv₀, star_div₀, Complex.star_def, Complex.conj_ofNat, Complex.conj_I,
    neg_div, neg_smul, ← sub_eq_add_neg]

/-- Exact 1-Pauli decomposition of the bosonic number operator `n_p = a_p† a_p = (1 - Z_p) / 2`. -/
theorem bosonNumberQ_pauli {N : ℕ} (p : Fin N) :
    (bosonAnnihQ p)ᴴ * bosonAnnihQ p = (2⁻¹ : ℂ) • (1 : Op 0 N) - (2⁻¹ : ℂ) • pstr (singleP p 3) := by
  have h1 : loᴴ * lo = (2⁻¹ : ℂ) • (1 : M2) + (-(2⁻¹ : ℂ)) • pauli 3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lo, pauli, sz, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  rw [bosonAnnihQ, gate_conj, gate_mul, h1, gate_add, gate_smul, gate_smul, gate_one,
    gate_pauli_eq_pstr, neg_smul, ← sub_eq_add_neg]

/-- Exact 2-Pauli decomposition of bosonic hopping `a_p† a_q + a_q† a_p = (X_p X_q + Y_p Y_q) / 2`. -/
theorem bosonHopQ_pauli {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    (bosonAnnihQ p)ᴴ * bosonAnnihQ q + (bosonAnnihQ q)ᴴ * bosonAnnihQ p =
      (2⁻¹ : ℂ) • pstr (pairP p q 1 1) + (2⁻¹ : ℂ) • pstr (pairP p q 2 2) := by
  have hcomm : ∀ a b : Fin 4, pstr (singleP q b) * pstr (singleP p a) = pstr (pairP p q a b) := by
    intro a b
    rw [pstr_singleP_mul_ne hpq.symm, pairP, pairP, singleP, singleP]
    congr 1
    exact Function.update_comm (α := Mode 0 N) (fun h => hpq (Sum.inr_injective h).symm) _ _ _
  have hI2 : (Complex.I / 2 : ℂ) * (Complex.I / 2) = -(4⁻¹ : ℂ) := by
    calc (Complex.I / 2 : ℂ) * (Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
      _ = -(4⁻¹ : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [bosonCreateQ_pauli p, bosonCreateQ_pauli q, bosonAnnihQ_pauli q, bosonAnnihQ_pauli p]
  simp only [Matrix.sub_mul, Matrix.mul_add, smul_mul_smul_comm, pstr_singleP_mul_ne hpq, hcomm]
  rw [hI2]
  have h4 : (2⁻¹ : ℂ) * 2⁻¹ = 4⁻¹ := by norm_num
  have h4i : (2⁻¹ : ℂ) * (Complex.I / 2) = Complex.I / 4 := by ring
  have h4i' : (Complex.I / 2 : ℂ) * 2⁻¹ = Complex.I / 4 := by ring
  rw [h4, h4i, h4i']
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact 4-Pauli decomposition of bosonic 3-wave mixing `a_p† a_q† a_r + h.c.` on distinct modes. -/
theorem bosonThreeWaveQ_pauli {N : ℕ} {p q r : Fin N}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (bosonAnnihQ p)ᴴ * (bosonAnnihQ q)ᴴ * bosonAnnihQ r +
        ((bosonAnnihQ p)ᴴ * (bosonAnnihQ q)ᴴ * bosonAnnihQ r)ᴴ =
      (4⁻¹ : ℂ) • pstr (tripleP p q r 1 1 1) +
      (4⁻¹ : ℂ) • pstr (tripleP p q r 1 2 2) +
      (4⁻¹ : ℂ) • pstr (tripleP p q r 2 1 2) -
      (4⁻¹ : ℂ) • pstr (tripleP p q r 2 2 1) := by
  have hprod : (bosonAnnihQ p)ᴴ * (bosonAnnihQ q)ᴴ * bosonAnnihQ r =
      (8⁻¹ : ℂ) • pstr (tripleP p q r 1 1 1) +
      (Complex.I / 8) • pstr (tripleP p q r 1 1 2) -
      (Complex.I / 8) • pstr (tripleP p q r 1 2 1) +
      (8⁻¹ : ℂ) • pstr (tripleP p q r 1 2 2) -
      (Complex.I / 8) • pstr (tripleP p q r 2 1 1) +
      (8⁻¹ : ℂ) • pstr (tripleP p q r 2 1 2) -
      (8⁻¹ : ℂ) • pstr (tripleP p q r 2 2 1) -
      (Complex.I / 8) • pstr (tripleP p q r 2 2 2) := by
    rw [bosonCreateQ_pauli p, bosonCreateQ_pauli q, bosonAnnihQ_pauli r]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, smul_mul_smul_comm,
      pstr_singleP_mul_ne hpq, pstr_pairP_mul_ne hpr hqr]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    ring_nf
    simp only [hI2, hI3]
    ring
  rw [hprod]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    pstr_herm, Complex.star_def, map_inv₀, map_div₀, map_ofNat, Complex.conj_I]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact 8-Pauli decomposition of bosonic 4-wave mixing `a_p† a_q† a_r a_s + h.c.` on pairwise
    distinct modes. -/
theorem bosonFourWaveQ_pauli {N : ℕ} {p q r s : Fin N}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    (bosonAnnihQ p)ᴴ * (bosonAnnihQ q)ᴴ * bosonAnnihQ r * bosonAnnihQ s +
        ((bosonAnnihQ p)ᴴ * (bosonAnnihQ q)ᴴ * bosonAnnihQ r * bosonAnnihQ s)ᴴ =
      (8⁻¹ : ℂ) • pstr (quadP p q r s 1 1 1 1) +
      (8⁻¹ : ℂ) • pstr (quadP p q r s 1 2 1 2) +
      (8⁻¹ : ℂ) • pstr (quadP p q r s 1 2 2 1) +
      (8⁻¹ : ℂ) • pstr (quadP p q r s 2 1 1 2) +
      (8⁻¹ : ℂ) • pstr (quadP p q r s 2 1 2 1) +
      (8⁻¹ : ℂ) • pstr (quadP p q r s 2 2 2 2) -
      (8⁻¹ : ℂ) • pstr (quadP p q r s 1 1 2 2) -
      (8⁻¹ : ℂ) • pstr (quadP p q r s 2 2 1 1) := by
  have hprod : (bosonAnnihQ p)ᴴ * (bosonAnnihQ q)ᴴ * bosonAnnihQ r * bosonAnnihQ s =
      (16⁻¹ : ℂ) • pstr (quadP p q r s 1 1 1 1) +
      (Complex.I / 16) • pstr (quadP p q r s 1 1 1 2) +
      (Complex.I / 16) • pstr (quadP p q r s 1 1 2 1) -
      (16⁻¹ : ℂ) • pstr (quadP p q r s 1 1 2 2) -
      (Complex.I / 16) • pstr (quadP p q r s 1 2 1 1) +
      (16⁻¹ : ℂ) • pstr (quadP p q r s 1 2 1 2) +
      (16⁻¹ : ℂ) • pstr (quadP p q r s 1 2 2 1) +
      (Complex.I / 16) • pstr (quadP p q r s 1 2 2 2) -
      (Complex.I / 16) • pstr (quadP p q r s 2 1 1 1) +
      (16⁻¹ : ℂ) • pstr (quadP p q r s 2 1 1 2) +
      (16⁻¹ : ℂ) • pstr (quadP p q r s 2 1 2 1) +
      (Complex.I / 16) • pstr (quadP p q r s 2 1 2 2) -
      (16⁻¹ : ℂ) • pstr (quadP p q r s 2 2 1 1) -
      (Complex.I / 16) • pstr (quadP p q r s 2 2 1 2) -
      (Complex.I / 16) • pstr (quadP p q r s 2 2 2 1) +
      (16⁻¹ : ℂ) • pstr (quadP p q r s 2 2 2 2) := by
    rw [bosonCreateQ_pauli p, bosonCreateQ_pauli q, bosonAnnihQ_pauli r, bosonAnnihQ_pauli s]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, smul_mul_smul_comm,
      pstr_singleP_mul_ne hpq, pstr_pairP_mul_ne hpr hqr, pstr_tripleP_mul_ne hps hqs hrs]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; simp
    ring_nf
    simp only [hI2, hI3, hI4]
    ring
  rw [hprod]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    pstr_herm, Complex.star_def, map_inv₀, map_div₀, map_ofNat, Complex.conj_I]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### General Complex Pauli-String List Algebra (`CPauliList N`) -/

/-- A finite complex linear combination of Pauli strings on `Mode 0 N`. -/
abbrev CPauliList (N : ℕ) := List (ℂ × (Mode 0 N → Fin 4))

namespace CPauliList

variable {N : ℕ}

/-- Operator evaluation `∑_{(c, a) ∈ l} c • pstr a`. -/
noncomputable def eval (l : CPauliList N) : Op 0 N :=
  (l.map fun t => t.1 • pstr t.2).sum

/-- Coefficient `ℓ¹` norm `∑_{(c, a) ∈ l} ‖c‖`. -/
noncomputable def l1 (l : CPauliList N) : ℝ :=
  (l.map fun t => ‖t.1‖).sum

/-- Addition of Pauli lists. -/
def add (l₁ l₂ : CPauliList N) : CPauliList N := l₁ ++ l₂

/-- Scalar multiplication of a Pauli list. -/
def smul (c : ℂ) (l : CPauliList N) : CPauliList N :=
  l.map fun t => (c * t.1, t.2)

/-- Subtraction of Pauli lists. -/
def sub (l₁ l₂ : CPauliList N) : CPauliList N := l₁ ++ smul (-1) l₂

/-- Adjoint (conjugate transpose) of a Pauli list. -/
def conj (l : CPauliList N) : CPauliList N :=
  l.map fun t => (star t.1, t.2)

/-- Product of two Pauli lists via exact Pauli multiplication `pstr a * pstr b`. -/
def mul (l₁ l₂ : CPauliList N) : CPauliList N :=
  l₁.flatMap fun t₁ =>
    l₂.map fun t₂ =>
      (t₁.1 * t₂.1 * ∏ j : Mode 0 N, pph (t₁.2 j) (t₂.2 j), fun j => pmul (t₁.2 j) (t₂.2 j))

lemma pstr_mul_eq (a b : Mode 0 N → Fin 4) :
    pstr a * pstr b = (∏ j : Mode 0 N, pph (a j) (b j)) • pstr (fun j => pmul (a j) (b j)) := by
  rw [pstr, pstr, tensO_mul, pstr, ← tensO_smul]
  congr 1
  funext j
  exact pauli_mul (a j) (b j)

lemma norm_pph (x y : Fin 4) : ‖pph x y‖ = 1 := by
  fin_cases x <;> fin_cases y <;> simp [pph]

lemma eval_add (l₁ l₂ : CPauliList N) : eval (add l₁ l₂) = eval l₁ + eval l₂ := by
  simp [eval, add]

lemma eval_smul (c : ℂ) (l : CPauliList N) : eval (smul c l) = c • eval l := by
  induction l with
  | nil => simp [eval, smul]
  | cons t ts ih =>
    simp only [eval, smul, List.map_cons, List.sum_cons, smul_add, mul_smul] at ih ⊢
    rw [ih]

lemma eval_sub (l₁ l₂ : CPauliList N) : eval (sub l₁ l₂) = eval l₁ - eval l₂ := by
  rw [sub, ← add, eval_add, eval_smul, neg_one_smul, sub_eq_add_neg]

lemma eval_conj (l : CPauliList N) : eval (conj l) = (eval l)ᴴ := by
  induction l with
  | nil => simp [eval, conj]
  | cons t ts ih =>
    simp only [eval, conj, List.map_cons, List.sum_cons, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, pstr_herm] at ih ⊢
    rw [ih]

lemma eval_mul (l₁ l₂ : CPauliList N) : eval (mul l₁ l₂) = eval l₁ * eval l₂ := by
  induction l₁ with
  | nil => simp [eval, mul]
  | cons t₁ ts ih =>
    rw [mul, List.flatMap_cons, ← add, eval_add, ← mul, ih]
    simp only [eval, List.map_cons, List.sum_cons, Matrix.add_mul]
    congr 1
    clear ih
    induction l₂ with
    | nil => simp
    | cons t₂ ts₂ ih₂ =>
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add] at ih₂ ⊢
      rw [ih₂, smul_mul_smul_comm, pstr_mul_eq, smul_smul]

lemma length_add (l₁ l₂ : CPauliList N) : (add l₁ l₂).length = l₁.length + l₂.length :=
  List.length_append

lemma length_smul (c : ℂ) (l : CPauliList N) : (smul c l).length = l.length := by
  simp [smul]

lemma length_sub (l₁ l₂ : CPauliList N) : (sub l₁ l₂).length = l₁.length + l₂.length := by
  simp [sub, smul]

lemma length_conj (l : CPauliList N) : (conj l).length = l.length := by
  simp [conj]

lemma length_mul (l₁ l₂ : CPauliList N) : (mul l₁ l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [mul]
  | cons t₁ ts ih =>
    rw [mul, List.flatMap_cons, List.length_append, List.length_map, ← mul, ih,
      List.length_cons, Nat.succ_mul, add_comm]

lemma l1_nonneg (l : CPauliList N) : 0 ≤ l1 l :=
  List.sum_nonneg fun x hx => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact norm_nonneg _

lemma l1_add (l₁ l₂ : CPauliList N) : l1 (add l₁ l₂) = l1 l₁ + l1 l₂ := by
  simp [l1, add]

lemma l1_smul (c : ℂ) (l : CPauliList N) : l1 (smul c l) = ‖c‖ * l1 l := by
  induction l with
  | nil => simp [l1, smul]
  | cons t ts ih =>
    simp only [l1, smul, List.map_cons, List.sum_cons, norm_mul, mul_add] at ih ⊢
    rw [ih]

lemma l1_sub (l₁ l₂ : CPauliList N) : l1 (sub l₁ l₂) = l1 l₁ + l1 l₂ := by
  rw [sub, ← add, l1_add, l1_smul]; simp

lemma l1_conj (l : CPauliList N) : l1 (conj l) = l1 l := by
  induction l with
  | nil => simp [l1, conj]
  | cons t ts ih =>
    simp only [l1, conj, List.map_cons, List.sum_cons, norm_star] at ih ⊢
    rw [ih]

lemma l1_mul (l₁ l₂ : CPauliList N) : l1 (mul l₁ l₂) = l1 l₁ * l1 l₂ := by
  induction l₁ with
  | nil => simp [l1, mul]
  | cons t₁ ts ih =>
    rw [mul, List.flatMap_cons, ← add, l1_add, ← mul, ih]
    simp only [l1, List.map_cons, List.sum_cons, add_mul]
    congr 1
    clear ih
    induction l₂ with
    | nil => simp
    | cons t₂ ts₂ ih₂ =>
      simp only [List.map_cons, List.sum_cons, mul_add] at ih₂ ⊢
      rw [ih₂, norm_mul, norm_mul, norm_prod]
      have hprod1 : ∏ j : Mode 0 N, ‖pph (t₁.2 j) (t₂.2 j)‖ = 1 :=
        Finset.prod_eq_one fun j _ => norm_pph _ _
      rw [hprod1, mul_one]

/-- Extract a real `BosonPauliHam N` from any `CPauliList N` whose evaluation is Hermitian. -/
def toBosonPauliHam (l : CPauliList N) : BosonPauliHam N where
  E0 := ((l.filter fun t => decide (t.2 = 0)).map fun t => t.1.re).sum
  terms := (l.filter fun t => decide (t.2 ≠ 0)).map fun t => (t.1.re, t.2)
  supp_nonempty := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have hne : u.2 ≠ 0 := by simpa using (List.mem_filter.mp hu).2
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

/-- **Exact Hermitian Projection of `CPauliList N` into `BosonPauliHam N`**:
    Whenever `(eval l).IsHermitian`, `toBosonPauliHam l` represents `eval l` EXACTLY, with
    `terms.length ≤ l.length` and `lam ≤ l1 l`. -/
theorem toBosonPauliHam_spec (l : CPauliList N) (hH : (eval l).IsHermitian) :
    (toBosonPauliHam l).Ham = eval l ∧
    (toBosonPauliHam l).terms.length ≤ l.length ∧
    (toBosonPauliHam l).lam ≤ l1 l := by
  have hhalf : eval l = (2⁻¹ : ℂ) • (eval l + (eval l)ᴴ) := by
    rw [hH.eq, ← two_smul ℂ (eval l), smul_smul]; norm_num
  have hreal_part : ∀ xs : CPauliList N,
      (2⁻¹ : ℂ) • (eval xs + (eval xs)ᴴ) =
        (xs.map fun t => (t.1.re : ℂ) • pstr t.2).sum := by
    intro xs
    induction xs with
    | nil => simp [eval]
    | cons t ts ih =>
      simp only [eval, List.map_cons, List.sum_cons, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, pstr_herm] at ih ⊢
      rw [add_add_add_comm, smul_add, ih]
      congr 1
      rw [← add_smul, smul_smul, Complex.star_def, Complex.add_conj]
      congr 1
      push_cast; ring
  have hsplit_sum : ∀ xs : CPauliList N,
      (xs.map fun t => (t.1.re : ℂ) • pstr t.2).sum =
        (((xs.filter fun t => decide (t.2 = 0)).map fun t => t.1.re).sum : ℂ) • (1 : Op 0 N) +
        (((xs.filter fun t => decide (t.2 ≠ 0)).map fun t => (t.1.re, t.2)).map
          fun t => (t.1 : ℂ) • pstr t.2).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases h0 : t.2 = 0
      · have hp1 : pstr t.2 = (1 : Op 0 N) := by
          rw [h0, pstr, ← tensO_one]; rfl
        have htrue : decide (t.2 = 0) = true := decide_eq_true h0
        have hfalse : decide (t.2 ≠ 0) = false := decide_eq_false (not_not.mpr h0)
        rw [htrue, hfalse]
        simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons, add_smul, hp1]
        rw [ih]; abel
      · have hfalse : decide (t.2 = 0) = false := decide_eq_false h0
        have htrue : decide (t.2 ≠ 0) = true := decide_eq_true h0
        rw [hfalse, htrue]
        simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
        rw [ih]; abel
  have hcast : ∀ rs : List ℝ, ((rs.sum : ℝ) : ℂ) = (rs.map fun r : ℝ => (r : ℂ)).sum := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rs ih => simp [ih]
  have hHam_eq : (toBosonPauliHam l).Ham = eval l := by
    unfold BosonPauliHam.Ham BosonPauliHam.HamPauli BosonPauliHam.opList toBosonPauliHam
    rw [hhalf, hreal_part l, hsplit_sum l]
    dsimp only
    rw [hcast, List.map_map]
    rfl
  have hlen : (toBosonPauliHam l).terms.length ≤ l.length := by
    simp only [toBosonPauliHam, List.length_map]
    exact List.length_filter_le _ _
  have hlam : (toBosonPauliHam l).lam ≤ l1 l := by
    have hlam_aux : ∀ xs : CPauliList N,
        ((xs.filter fun t => decide (t.2 ≠ 0)).map fun t => |t.1.re|).sum ≤ l1 xs := by
      intro xs
      induction xs with
      | nil => simp [l1]
      | cons t ts ih =>
        dsimp only [l1] at ih
        simp only [List.filter_cons, l1, List.map_cons, List.sum_cons]
        by_cases h0 : t.2 ≠ 0
        · rw [decide_eq_true h0]
          simp only [↓reduceIte, List.map_cons, List.sum_cons]
          linarith [Complex.abs_re_le_norm t.1]
        · rw [decide_eq_false h0]
          simp only [Bool.false_eq_true, ↓reduceIte]
          linarith [norm_nonneg t.1]
    have heq : (toBosonPauliHam l).lam =
        ((l.filter fun t => decide (t.2 ≠ 0)).map fun t => |t.1.re|).sum := by
      simp [BosonPauliHam.lam, toBosonPauliHam, List.map_map, Function.comp_def]
    rw [heq]
    exact hlam_aux l
  exact ⟨hHam_eq, hlen, hlam⟩

end CPauliList

/-! ### Exact Pauli Decomposition of `BosonEquilibriumHardness`'s `H_bos` -/

/-- Exact 2-term `CPauliList` for `bosonAnnihQ p`. -/
noncomputable def bosonAnnihPL {N : ℕ} (p : Fin N) : CPauliList N :=
  [((2⁻¹ : ℂ), singleP p 1), ((Complex.I / 2), singleP p 2)]

lemma eval_bosonAnnihPL {N : ℕ} (p : Fin N) :
    CPauliList.eval (bosonAnnihPL p) = bosonAnnihQ p := by
  simp [CPauliList.eval, bosonAnnihPL, bosonAnnihQ_pauli]

lemma length_bosonAnnihPL {N : ℕ} (p : Fin N) : (bosonAnnihPL p).length = 2 := rfl

lemma l1_bosonAnnihPL {N : ℕ} (p : Fin N) : CPauliList.l1 (bosonAnnihPL p) = 1 := by
  simp [CPauliList.l1, bosonAnnihPL]
  norm_num

/-- Exact `CPauliList` for `reindexBoson (dressedBosonAnnih v)`. -/
noncomputable def dressedBosonAnnihPL {N : ℕ} (v : Fin N → ℂ) : CPauliList N :=
  (List.finRange N).flatMap fun p => CPauliList.smul (v p) (bosonAnnihPL p)

lemma eval_dressedBosonAnnihPL {N : ℕ} (v : Fin N → ℂ) :
    CPauliList.eval (dressedBosonAnnihPL v) = reindexBoson (dressedBosonAnnih v) := by
  have hsum : reindexBoson (dressedBosonAnnih v) = ∑ p : Fin N, v p • bosonAnnihQ p := by
    unfold dressedBosonAnnih
    have hre_sum : ∀ s : Finset (Fin N),
        reindexBoson (∑ p ∈ s, v p • bosonAnnih p) = ∑ p ∈ s, v p • bosonAnnihQ p := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        ext a b; simp [reindexBoson]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, reindexBoson_add, reindexBoson_smul,
          reindexBoson_bosonAnnih, ih]
    exact hre_sum Finset.univ
  rw [hsum]
  have hlist : ∀ l : List (Fin N),
      CPauliList.eval (l.flatMap fun p => CPauliList.smul (v p) (bosonAnnihPL p)) =
        (l.map fun p => v p • bosonAnnihQ p).sum := by
    intro l
    induction l with
    | nil => simp [CPauliList.eval]
    | cons p ps ih =>
      rw [List.flatMap_cons, ← CPauliList.add, CPauliList.eval_add, CPauliList.eval_smul,
        eval_bosonAnnihPL, ih, List.map_cons, List.sum_cons]
  rw [dressedBosonAnnihPL, hlist, ← Fin.sum_univ_def]

lemma length_dressedBosonAnnihPL {N : ℕ} (v : Fin N → ℂ) :
    (dressedBosonAnnihPL v).length = 2 * N := by
  unfold dressedBosonAnnihPL
  rw [List.length_flatMap]
  have hmap : ((List.finRange N).map fun p => (CPauliList.smul (v p) (bosonAnnihPL p)).length) =
      List.replicate N 2 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [CPauliList.length_smul, length_bosonAnnihPL]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

lemma l1_dressedBosonAnnihPL {N : ℕ} (v : Fin N → ℂ) :
    CPauliList.l1 (dressedBosonAnnihPL v) = ∑ p : Fin N, ‖v p‖ := by
  have hlist : ∀ l : List (Fin N),
      CPauliList.l1 (l.flatMap fun p => CPauliList.smul (v p) (bosonAnnihPL p)) =
        (l.map fun p => ‖v p‖).sum := by
    intro l
    induction l with
    | nil => simp [CPauliList.l1]
    | cons p ps ih =>
      rw [List.flatMap_cons, ← CPauliList.add, CPauliList.l1_add, CPauliList.l1_smul,
        l1_bosonAnnihPL, mul_one, ih, List.map_cons, List.sum_cons]
  rw [dressedBosonAnnihPL, hlist, ← Fin.sum_univ_def]

/-- Exact `CPauliList` for the diagonal quadratic Hamiltonian `diag (fermiSeaEnergy ε)`. -/
noncomputable def diagBosonPL {N : ℕ} (ε : Fin N → ℝ) : CPauliList N :=
  (List.finRange N).flatMap fun p =>
    [(((ε p / 2 : ℝ) : ℂ), (0 : Mode 0 N → Fin 4)),
     (((-(ε p / 2) : ℝ) : ℂ), singleP p 3)]

lemma eval_diagBosonPL {N : ℕ} (ε : Fin N → ℝ) :
    CPauliList.eval (diagBosonPL ε) =
      reindexBoson (Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))) := by
  have hdiag : Matrix.diagonal (fun c : Fin N → Bool => (fermiSeaEnergy ε c : ℂ)) =
      ∑ p : Fin N, (ε p : ℂ) • ((bosonAnnih p)ᴴ * bosonAnnih p) := by
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      bosonAnnih_number, fermiSeaEnergy, Complex.ofReal_sum]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : a p = true <;> simp [hp]
    · simp only [hab, ↓reduceIte]
      exact (Finset.sum_eq_zero fun p _ => by simp).symm
  have hre : reindexBoson (Matrix.diagonal (fun c : Fin N → Bool => (fermiSeaEnergy ε c : ℂ))) =
      ∑ p : Fin N, (ε p : ℂ) • ((bosonAnnihQ p)ᴴ * bosonAnnihQ p) := by
    rw [hdiag]
    have hsum : ∀ s : Finset (Fin N),
        reindexBoson (∑ p ∈ s, (ε p : ℂ) • ((bosonAnnih p)ᴴ * bosonAnnih p)) =
          ∑ p ∈ s, (ε p : ℂ) • ((bosonAnnihQ p)ᴴ * bosonAnnihQ p) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => ext a b; simp [reindexBoson]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, reindexBoson_add, reindexBoson_smul,
          reindexBoson_mul, reindexBoson_conjTranspose, reindexBoson_bosonAnnih, ih]
    exact hsum Finset.univ
  rw [hre]
  have hlist : ∀ l : List (Fin N),
      CPauliList.eval (l.flatMap fun p =>
        [(((ε p / 2 : ℝ) : ℂ), (0 : Mode 0 N → Fin 4)),
         (((-(ε p / 2) : ℝ) : ℂ), singleP p 3)]) =
        (l.map fun p => (ε p : ℂ) • ((bosonAnnihQ p)ᴴ * bosonAnnihQ p)).sum := by
    intro l
    induction l with
    | nil => simp [CPauliList.eval]
    | cons p ps ih =>
      rw [List.flatMap_cons, ← CPauliList.add, CPauliList.eval_add, ih, List.map_cons,
        List.sum_cons]
      congr 1
      rw [bosonNumberQ_pauli p, smul_sub, smul_smul, smul_smul]
      have hp0 : pstr (0 : Mode 0 N → Fin 4) = 1 := by rw [pstr, ← tensO_one]; rfl
      simp only [CPauliList.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, hp0, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]
      congr 2 <;> push_cast <;> ring
  rw [diagBosonPL, hlist, ← Fin.sum_univ_def]

lemma length_diagBosonPL {N : ℕ} (ε : Fin N → ℝ) :
    (diagBosonPL ε).length = 2 * N := by
  unfold diagBosonPL
  rw [List.length_flatMap]
  have hmap : ((List.finRange N).map fun p =>
      ([(((ε p / 2 : ℝ) : ℂ), (0 : Mode 0 N → Fin 4)),
        (((-(ε p / 2) : ℝ) : ℂ), singleP p 3)]).length) = List.replicate N 2 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

lemma l1_diagBosonPL {N : ℕ} (ε : Fin N → ℝ) :
    CPauliList.l1 (diagBosonPL ε) = ∑ p : Fin N, |ε p| := by
  have hlist : ∀ l : List (Fin N),
      CPauliList.l1 (l.flatMap fun p =>
        [(((ε p / 2 : ℝ) : ℂ), (0 : Mode 0 N → Fin 4)),
         (((-(ε p / 2) : ℝ) : ℂ), singleP p 3)]) =
        (l.map fun p => |ε p|).sum := by
    intro l
    induction l with
    | nil => simp [CPauliList.l1]
    | cons p ps ih =>
      rw [List.flatMap_cons, ← CPauliList.add, CPauliList.l1_add, ih, List.map_cons,
        List.sum_cons]
      congr 1
      simp only [CPauliList.l1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_two]
      ring
  rw [diagBosonPL, hlist, ← Fin.sum_univ_def]

/-- Exact `CPauliList` for `reindexBoson (fixedBosonImpurity12 u_in u_out η)`. -/
noncomputable def fixedBosonImpurity12PL {N : ℕ} (u_in u_out : ℝ) (η : Fin 12 → Fin N → ℂ) :
    CPauliList N :=
  let d1   := dressedBosonAnnihPL (η 0)
  let d2   := dressedBosonAnnihPL (η 1)
  let d3   := dressedBosonAnnihPL (η 2)
  let d4   := dressedBosonAnnihPL (η 3)
  let d5   := dressedBosonAnnihPL (η 4)
  let d6   := dressedBosonAnnihPL (η 5)
  let d7   := dressedBosonAnnihPL (η 6)
  let d8   := dressedBosonAnnihPL (η 7)
  let d9   := dressedBosonAnnihPL (η 8)
  let d10  := dressedBosonAnnihPL (η 9)
  let din  := dressedBosonAnnihPL (η 10)
  let dout := dressedBosonAnnihPL (η 11)
  let mul := CPauliList.mul
  let add := CPauliList.add
  let sub := CPauliList.sub
  let smul := CPauliList.smul
  let conj := CPauliList.conj
  let H_3w :=
    add (add (add (mul (mul (conj d6) (conj d1)) d5) (mul (mul (conj d6) d5) d1))
      (mul (mul (conj d6) (conj d3)) d5)) (mul (mul (conj d6) d5) d3)
  let opH := smul ((1 / Real.sqrt 2 : ℝ) : ℂ)
    (add (add (sub (mul (conj d7) d7) (mul (conj d8) d8)) (mul (conj d7) d8)) (mul (conj d8) d7))
  let opT := add (mul (conj d9) d9)
    (smul (Complex.exp (I * (Real.pi / 4 : ℂ))) (mul (conj d10) d10))
  let opXf :=
    add (add
      (add (add (add (mul (conj d9) d7) (mul (conj d10) d8)) (mul (conj d7) d9)) (mul (conj d8) d10))
      (add (add (add (mul (conj d1) d7) (mul (conj d2) d8)) (mul (conj d7) d1)) (mul (conj d8) d2)))
      (add (add (add (mul (conj d3) d9) (mul (conj d4) d10)) (mul (conj d9) d3)) (mul (conj d10) d4))
  let opCZ := add
    (mul (mul (conj d1) d7) (add (mul (conj d3) d9) (mul (conj d4) d10)))
    (mul (mul (conj d2) d8) (sub (mul (conj d3) d9) (mul (conj d4) d10)))
  let H_bulk_half := add H_3w (mul (mul (conj d6) d5) (add (add (add opH opT) opXf) opCZ))
  let H_end_half := add
    (smul (u_in : ℂ) (add (mul (mul (conj d6) (conj d1)) din) (mul (mul (conj d6) din) d1)))
    (smul (u_out : ℂ) (add (mul (mul (conj dout) d5) d1) (mul (mul (conj dout) (conj d1)) d5)))
  add (add H_bulk_half (conj H_bulk_half)) (add H_end_half (conj H_end_half))

lemma eval_fixedBosonImpurity12PL {N : ℕ} (u_in u_out : ℝ) (η : Fin 12 → Fin N → ℂ) :
    CPauliList.eval (fixedBosonImpurity12PL u_in u_out η) =
      reindexBoson (fixedBosonImpurity12 u_in u_out η) := by
  unfold fixedBosonImpurity12PL fixedBosonImpurity12
  simp only [CPauliList.eval_add, CPauliList.eval_sub, CPauliList.eval_smul, CPauliList.eval_conj,
    CPauliList.eval_mul, eval_dressedBosonAnnihPL,
    reindexBoson_add, reindexBoson_sub, reindexBoson_smul, reindexBoson_conjTranspose,
    reindexBoson_mul]

lemma length_fixedBosonImpurity12PL {N : ℕ} (u_in u_out : ℝ) (η : Fin 12 → Fin N → ℂ) :
    (fixedBosonImpurity12PL u_in u_out η).length =
      512 * N ^ 6 + 576 * N ^ 4 + 128 * N ^ 3 := by
  unfold fixedBosonImpurity12PL
  simp only [CPauliList.length_add, CPauliList.length_sub, CPauliList.length_smul,
    CPauliList.length_conj, CPauliList.length_mul, length_dressedBosonAnnihPL]
  ring

lemma l1_fixedBosonImpurity12PL_le {N : ℕ} {u_in u_out : ℝ}
    (huin : |u_in| ≤ 1) (huout : |u_out| ≤ 1)
    (η : Fin 12 → Fin N → ℂ) {S : ℝ} (hS : 0 ≤ S)
    (hη : ∀ α : Fin 12, ∑ p : Fin N, ‖η α p‖ ≤ S) :
    CPauliList.l1 (fixedBosonImpurity12PL u_in u_out η) ≤
      8 * S ^ 6 + 36 * S ^ 4 + 16 * S ^ 3 := by
  have hd : ∀ α : Fin 12, CPauliList.l1 (dressedBosonAnnihPL (η α)) ≤ S := fun α => by
    rw [l1_dressedBosonAnnihPL]; exact hη α
  have hsqrt2 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hexp_i : ‖Complex.exp (I * (Real.pi / 4 : ℂ))‖ = 1 := by
    rw [show I * (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have huin_n : ‖(u_in : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact huin
  have huout_n : ‖(u_out : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact huout
  have hd_nn : ∀ α : Fin 12, 0 ≤ CPauliList.l1 (dressedBosonAnnihPL (η α)) := fun α =>
    CPauliList.l1_nonneg _
  have h2 : ∀ α β : Fin 12,
      CPauliList.l1 (dressedBosonAnnihPL (η α)) * CPauliList.l1 (dressedBosonAnnihPL (η β)) ≤ S ^ 2 :=
    fun α β => by
      calc CPauliList.l1 (dressedBosonAnnihPL (η α)) * CPauliList.l1 (dressedBosonAnnihPL (η β))
          ≤ S * S := mul_le_mul (hd α) (hd β) (hd_nn β) hS
        _ = S ^ 2 := (sq S).symm
  have h3 : ∀ α β γ : Fin 12,
      CPauliList.l1 (dressedBosonAnnihPL (η α)) * CPauliList.l1 (dressedBosonAnnihPL (η β)) *
        CPauliList.l1 (dressedBosonAnnihPL (η γ)) ≤ S ^ 3 := fun α β γ => by
    calc CPauliList.l1 (dressedBosonAnnihPL (η α)) * CPauliList.l1 (dressedBosonAnnihPL (η β)) *
          CPauliList.l1 (dressedBosonAnnihPL (η γ))
        ≤ S ^ 2 * S := mul_le_mul (h2 α β) (hd γ) (hd_nn γ) (sq_nonneg S)
      _ = S ^ 3 := by ring
  unfold fixedBosonImpurity12PL
  simp only [CPauliList.l1_add, CPauliList.l1_sub, CPauliList.l1_smul, CPauliList.l1_conj,
    CPauliList.l1_mul, hexp_i, one_mul]
  have hH_3w :
      CPauliList.l1 (dressedBosonAnnihPL (η 5)) * CPauliList.l1 (dressedBosonAnnihPL (η 0)) *
        CPauliList.l1 (dressedBosonAnnihPL (η 4)) +
      CPauliList.l1 (dressedBosonAnnihPL (η 5)) * CPauliList.l1 (dressedBosonAnnihPL (η 4)) *
        CPauliList.l1 (dressedBosonAnnihPL (η 0)) +
      CPauliList.l1 (dressedBosonAnnihPL (η 5)) * CPauliList.l1 (dressedBosonAnnihPL (η 2)) *
        CPauliList.l1 (dressedBosonAnnihPL (η 4)) +
      CPauliList.l1 (dressedBosonAnnihPL (η 5)) * CPauliList.l1 (dressedBosonAnnihPL (η 4)) *
        CPauliList.l1 (dressedBosonAnnihPL (η 2)) ≤ 4 * S ^ 3 := by
    linarith [h3 5 0 4, h3 5 4 0, h3 5 2 4, h3 5 4 2]
  have hopH :
      ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ *
        (CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) +
         CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
         CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
         CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 6))) ≤
        4 * S ^ 2 := by
    have hsum : CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) +
        CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
        CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
        CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) ≤
        4 * S ^ 2 := by linarith [h2 6 6, h2 7 7, h2 6 7, h2 7 6]
    have hnn : 0 ≤ CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) +
        CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
        CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
        CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) := by
      have := hd_nn 6; have := hd_nn 7; positivity
    calc _ ≤ 1 * (4 * S ^ 2) := mul_le_mul hsqrt2 hsum hnn zero_le_one
      _ = 4 * S ^ 2 := one_mul _
  have hopT :
      CPauliList.l1 (dressedBosonAnnihPL (η 8)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
      CPauliList.l1 (dressedBosonAnnihPL (η 9)) * CPauliList.l1 (dressedBosonAnnihPL (η 9)) ≤
        2 * S ^ 2 := by linarith [h2 8 8, h2 9 9]
  have hopXf :
      (CPauliList.l1 (dressedBosonAnnihPL (η 8)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) +
       CPauliList.l1 (dressedBosonAnnihPL (η 9)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
       CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
       CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 9)) +
      (CPauliList.l1 (dressedBosonAnnihPL (η 0)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) +
       CPauliList.l1 (dressedBosonAnnihPL (η 1)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
       CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 0)) +
       CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 1)))) +
      (CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
       CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9)) +
       CPauliList.l1 (dressedBosonAnnihPL (η 8)) * CPauliList.l1 (dressedBosonAnnihPL (η 2)) +
       CPauliList.l1 (dressedBosonAnnihPL (η 9)) * CPauliList.l1 (dressedBosonAnnihPL (η 3))) ≤
      12 * S ^ 2 := by
    linarith [h2 8 6, h2 9 7, h2 6 8, h2 7 9, h2 0 6, h2 1 7, h2 6 0, h2 7 1,
      h2 2 8, h2 3 9, h2 8 2, h2 9 3]
  have hopCZ :
      CPauliList.l1 (dressedBosonAnnihPL (η 0)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) *
        (CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
         CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9))) +
      CPauliList.l1 (dressedBosonAnnihPL (η 1)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) *
        (CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
         CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9))) ≤
      4 * S ^ 4 := by
    have hA : CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
        CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9)) ≤
        2 * S ^ 2 := by linarith [h2 2 8, h2 3 9]
    have hAnn : 0 ≤ CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
        CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9)) := by
      have := hd_nn 2; have := hd_nn 8; have := hd_nn 3; have := hd_nn 9; positivity
    have hB1 : CPauliList.l1 (dressedBosonAnnihPL (η 0)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) *
        (CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
         CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9))) ≤
        2 * S ^ 4 := by
      calc _ ≤ S ^ 2 * (2 * S ^ 2) := mul_le_mul (h2 0 6) hA hAnn (sq_nonneg S)
        _ = 2 * S ^ 4 := by ring
    have hB2 : CPauliList.l1 (dressedBosonAnnihPL (η 1)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) *
        (CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
         CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9))) ≤
        2 * S ^ 4 := by
      calc _ ≤ S ^ 2 * (2 * S ^ 2) := mul_le_mul (h2 1 7) hA hAnn (sq_nonneg S)
        _ = 2 * S ^ 4 := by ring
    linarith
  have hgate_term :
      CPauliList.l1 (dressedBosonAnnihPL (η 5)) * CPauliList.l1 (dressedBosonAnnihPL (η 4)) *
        (‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ *
          (CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 6))) +
         (CPauliList.l1 (dressedBosonAnnihPL (η 8)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
          CPauliList.l1 (dressedBosonAnnihPL (η 9)) * CPauliList.l1 (dressedBosonAnnihPL (η 9))) +
         ((CPauliList.l1 (dressedBosonAnnihPL (η 8)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 9)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 9)) +
          (CPauliList.l1 (dressedBosonAnnihPL (η 0)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 1)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 0)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 1)))) +
          (CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 8)) * CPauliList.l1 (dressedBosonAnnihPL (η 2)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 9)) * CPauliList.l1 (dressedBosonAnnihPL (η 3)))) +
         (CPauliList.l1 (dressedBosonAnnihPL (η 0)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) *
           (CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
            CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9))) +
          CPauliList.l1 (dressedBosonAnnihPL (η 1)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) *
           (CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
            CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9))))) ≤
      18 * S ^ 4 + 4 * S ^ 6 := by
    have hinner_nn : 0 ≤
        ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ *
          (CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 6))) +
         (CPauliList.l1 (dressedBosonAnnihPL (η 8)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
          CPauliList.l1 (dressedBosonAnnihPL (η 9)) * CPauliList.l1 (dressedBosonAnnihPL (η 9))) +
         ((CPauliList.l1 (dressedBosonAnnihPL (η 8)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 9)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 9)) +
          (CPauliList.l1 (dressedBosonAnnihPL (η 0)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 1)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 6)) * CPauliList.l1 (dressedBosonAnnihPL (η 0)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 7)) * CPauliList.l1 (dressedBosonAnnihPL (η 1)))) +
          (CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 8)) * CPauliList.l1 (dressedBosonAnnihPL (η 2)) +
           CPauliList.l1 (dressedBosonAnnihPL (η 9)) * CPauliList.l1 (dressedBosonAnnihPL (η 3)))) +
         (CPauliList.l1 (dressedBosonAnnihPL (η 0)) * CPauliList.l1 (dressedBosonAnnihPL (η 6)) *
           (CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
            CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9))) +
          CPauliList.l1 (dressedBosonAnnihPL (η 1)) * CPauliList.l1 (dressedBosonAnnihPL (η 7)) *
           (CPauliList.l1 (dressedBosonAnnihPL (η 2)) * CPauliList.l1 (dressedBosonAnnihPL (η 8)) +
            CPauliList.l1 (dressedBosonAnnihPL (η 3)) * CPauliList.l1 (dressedBosonAnnihPL (η 9)))) := by
      have := hd_nn 0; have := hd_nn 1; have := hd_nn 2; have := hd_nn 3
      have := hd_nn 6; have := hd_nn 7; have := hd_nn 8; have := hd_nn 9
      positivity
    calc _ ≤ S ^ 2 * (18 * S ^ 2 + 4 * S ^ 4) :=
          mul_le_mul (h2 5 4) (by linarith) hinner_nn (sq_nonneg S)
      _ = 18 * S ^ 4 + 4 * S ^ 6 := by ring
  have hend1 :
      ‖(u_in : ℂ)‖ *
        (CPauliList.l1 (dressedBosonAnnihPL (η 5)) * CPauliList.l1 (dressedBosonAnnihPL (η 0)) *
          CPauliList.l1 (dressedBosonAnnihPL (η 10)) +
         CPauliList.l1 (dressedBosonAnnihPL (η 5)) * CPauliList.l1 (dressedBosonAnnihPL (η 10)) *
          CPauliList.l1 (dressedBosonAnnihPL (η 0))) ≤ 2 * S ^ 3 := by
    have hnn : 0 ≤ CPauliList.l1 (dressedBosonAnnihPL (η 5)) * CPauliList.l1 (dressedBosonAnnihPL (η 0)) *
        CPauliList.l1 (dressedBosonAnnihPL (η 10)) +
        CPauliList.l1 (dressedBosonAnnihPL (η 5)) * CPauliList.l1 (dressedBosonAnnihPL (η 10)) *
        CPauliList.l1 (dressedBosonAnnihPL (η 0)) := by
      have := hd_nn 5; have := hd_nn 0; have := hd_nn 10; positivity
    calc _ ≤ 1 * (2 * S ^ 3) := mul_le_mul huin_n (by linarith [h3 5 0 10, h3 5 10 0]) hnn zero_le_one
      _ = 2 * S ^ 3 := one_mul _
  have hend2 :
      ‖(u_out : ℂ)‖ *
        (CPauliList.l1 (dressedBosonAnnihPL (η 11)) * CPauliList.l1 (dressedBosonAnnihPL (η 4)) *
          CPauliList.l1 (dressedBosonAnnihPL (η 0)) +
         CPauliList.l1 (dressedBosonAnnihPL (η 11)) * CPauliList.l1 (dressedBosonAnnihPL (η 0)) *
          CPauliList.l1 (dressedBosonAnnihPL (η 4))) ≤ 2 * S ^ 3 := by
    have hnn : 0 ≤ CPauliList.l1 (dressedBosonAnnihPL (η 11)) * CPauliList.l1 (dressedBosonAnnihPL (η 4)) *
        CPauliList.l1 (dressedBosonAnnihPL (η 0)) +
        CPauliList.l1 (dressedBosonAnnihPL (η 11)) * CPauliList.l1 (dressedBosonAnnihPL (η 0)) *
        CPauliList.l1 (dressedBosonAnnihPL (η 4)) := by
      have := hd_nn 11; have := hd_nn 4; have := hd_nn 0; positivity
    calc _ ≤ 1 * (2 * S ^ 3) := mul_le_mul huout_n (by linarith [h3 11 4 0, h3 11 0 4]) hnn zero_le_one
      _ = 2 * S ^ 3 := one_mul _
  linarith

/-- Explicit `BosonPauliHam N` representing `H_bos = diag(fermiSeaEnergy ε) + g • fixedBosonImpurity12 u_in u_out η`. -/
noncomputable def bosonHardnessPauliHam {N : ℕ} (ε : Fin N → ℝ) (g u_in u_out : ℝ)
    (η : Fin 12 → Fin N → ℂ) : BosonPauliHam N :=
  CPauliList.toBosonPauliHam
    (CPauliList.add (diagBosonPL ε) (CPauliList.smul (g : ℂ) (fixedBosonImpurity12PL u_in u_out η)))

/-- **Part 4a — Exact Polynomial Pauli Decomposition of `BosonEquilibriumHardness`'s `H_bos`**:
    For ANY `N`, mode energies `ε : Fin N → ℝ`, coupling `g`, endpoint weights `|u_in|, |u_out| ≤ 1`,
    and mode overlaps `∑ p, ‖η α p‖ ≤ S`:
    `bosonHardnessPauliHam ε g u_in u_out η` equals `reindexBoson H_bos` identically, with
    - `terms.length ≤ 512 * N ^ 6 + 576 * N ^ 4 + 128 * N ^ 3 + 2 * N = poly(N)`,
    - `lam ≤ (∑ p, |ε p|) + |g| * (8 * S ^ 6 + 36 * S ^ 4 + 16 * S ^ 3)`. -/
theorem boson_pauli_decomp_exact {N : ℕ} (ε : Fin N → ℝ) (g : ℝ)
    {u_in u_out : ℝ} (huin : |u_in| ≤ 1) (huout : |u_out| ≤ 1)
    (η : Fin 12 → Fin N → ℂ) {S : ℝ} (hS : 0 ≤ S)
    (hη : ∀ α : Fin 12, ∑ p : Fin N, ‖η α p‖ ≤ S) :
    let H_bos : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ)) +
        (g : ℂ) • fixedBosonImpurity12 u_in u_out η
    let H_pauli := bosonHardnessPauliHam ε g u_in u_out η
    H_pauli.Ham = reindexBoson H_bos ∧
    H_pauli.terms.length ≤ 512 * N ^ 6 + 576 * N ^ 4 + 128 * N ^ 3 + 2 * N ∧
    H_pauli.lam ≤ (∑ p : Fin N, |ε p|) + |g| * (8 * S ^ 6 + 36 * S ^ 4 + 16 * S ^ 3) := by
  intro H_bos H_pauli
  set l : CPauliList N :=
    CPauliList.add (diagBosonPL ε) (CPauliList.smul (g : ℂ) (fixedBosonImpurity12PL u_in u_out η))
  have heval : CPauliList.eval l = reindexBoson H_bos := by
    dsimp only [l, H_bos]
    rw [CPauliList.eval_add, CPauliList.eval_smul, eval_diagBosonPL, eval_fixedBosonImpurity12PL,
      reindexBoson_add, reindexBoson_smul]
  have hH_bos_herm : H_bos.IsHermitian := by
    have hdiag : (Matrix.diagonal (fun c : Fin N → Bool => (fermiSeaEnergy ε c : ℂ))).IsHermitian := by
      simp [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    have himp : ((g : ℂ) • fixedBosonImpurity12 u_in u_out η).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (fixedBosonImpurity12_isHermitian u_in u_out η).eq]
      simp
    exact hdiag.add himp
  have hspec := CPauliList.toBosonPauliHam_spec l (heval ▸ reindexBoson_isHermitian hH_bos_herm)
  refine ⟨hspec.1.trans heval, ?_, ?_⟩
  · refine hspec.2.1.trans ?_
    dsimp only [l]
    rw [CPauliList.length_add, CPauliList.length_smul, length_diagBosonPL,
      length_fixedBosonImpurity12PL]
    omega
  · refine hspec.2.2.trans ?_
    dsimp only [l]
    rw [CPauliList.l1_add, CPauliList.l1_smul, l1_diagBosonPL, Complex.norm_real, Real.norm_eq_abs]
    have hl1 := l1_fixedBosonImpurity12PL_le huin huout η hS hη
    nlinarith [abs_nonneg g]

end Part4PauliDecomp

/-! ## Part 5: Proposition 11(c) Full BQP-Completeness Pair & Concrete Witnesses -/

section Part5CompletenessAndWitnesses

/-- Helper: `β ≥ (N * log 2 + log (8 / ε)) / Δ` implies `(2 ^ N : ℝ) * exp (-(β * Δ)) ≤ ε / 8`. -/
lemma exp_gibbs_bound_of_beta (N : ℕ) {Δ β ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hβ : ((N : ℝ) * Real.log 2 + Real.log (8 / ε)) / Δ ≤ β) :
    (2 ^ N : ℝ) * Real.exp (-(β * Δ)) ≤ ε / 8 := by
  have hβΔ : (N : ℝ) * Real.log 2 + Real.log (8 / ε) ≤ β * Δ := (div_le_iff₀ hΔ).mp hβ
  have hpos : 0 < (2 ^ N : ℝ) * (8 / ε) := by positivity
  have hlog : Real.log ((2 ^ N : ℝ) * (8 / ε)) = (N : ℝ) * Real.log 2 + Real.log (8 / ε) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h1 : (2 ^ N : ℝ) * (8 / ε) ≤ Real.exp (β * Δ) := by
    rw [← Real.exp_log hpos, hlog]
    exact Real.exp_le_exp.mpr hβΔ
  rw [Real.exp_neg]
  have h2 : (Real.exp (β * Δ))⁻¹ ≤ ((2 ^ N : ℝ) * (8 / ε))⁻¹ := inv_anti₀ hpos h1
  calc (2 ^ N : ℝ) * (Real.exp (β * Δ))⁻¹
      ≤ (2 ^ N : ℝ) * ((2 ^ N : ℝ) * (8 / ε))⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ε / 8 := by
        have h2N : (2 ^ N : ℝ) ≠ 0 := by positivity
        field_simp

/-- **Part 5a — Direct BQP Containment for the 12-Mode Bosonic Impurity Hardness Class**:
    For ANY `N`, mode energies `ε : Fin N → ℝ`, coupling `g`, endpoint weights `|u_in|, |u_out| ≤ 1`,
    mode overlaps `∑ p, ‖η α p‖ ≤ S`, spectral gap `Δ > 0` on `|0⟩⊥`, target accuracy `ε_acc ∈ (0, 1]`,
    and polynomial inverse temperature `β ≥ (N * log 2 + log (8 / ε_acc)) / Δ`:
    The equilibrium single-particle greater Green's function
    `G^>_{out,in}(T) = Tr(ρ_β(H_bos) e^{i H_bos T} a_out e^{-i H_bos T} a_in†)`
    is estimated to additive error `≤ ε_acc` with Born-rule probability `≥ 2 / 3` by an explicit
    polynomial-size `Qubit.Gate 0 N` Trotter + Hadamard-test circuit! -/
theorem boson_equilibrium_bqp_containment_for_hardness {N : ℕ}
    (ε : Fin N → ℝ) (g : ℝ) {u_in u_out : ℝ} (huin : |u_in| ≤ 1) (huout : |u_out| ≤ 1)
    (η : Fin 12 → Fin N → ℂ) {S : ℝ} (hS : 0 ≤ S)
    (hη : ∀ α : Fin 12, ∑ p : Fin N, ‖η α p‖ ≤ S)
    {Δ β ε_acc : ℝ} (hΔ : 0 < Δ) (hβ_pos : 0 < β) (hε0 : 0 < ε_acc) (hε1 : ε_acc ≤ 1)
    (hβ : ((N : ℝ) * Real.log 2 + Real.log (8 / ε_acc)) / Δ ≤ β)
    (out inp : Fin N) (T : ℝ)
    (hgap : let H_bos : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ)) +
          (g : ℂ) • fixedBosonImpurity12 u_in u_out η
      ∀ ψ : EuclideanSpace ℂ (Fin N → Bool), ψ (fun _ => false) = 0 →
        Δ * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H_bos ψ)).re) :
    let H_bos : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ)) +
        (g : ℂ) • fixedBosonImpurity12 u_in u_out η
    let H_pauli := bosonHardnessPauliHam ε g u_in u_out η
    let G_gt : ℂ :=
      (gibbs H_bos β * ((fockEvol H_bos T)ᴴ * bosonAnnih out * fockEvol H_bos T *
        (bosonAnnih inp)ᴴ)).trace
    let P_terms : ℕ := 512 * N ^ 6 + 576 * N ^ 4 + 128 * N ^ 3 + 2 * N
    let Λ_bnd : ℝ := (∑ p : Fin N, |ε p|) + |g| * (8 * S ^ 6 + 36 * S ^ 4 + 16 * S ^ 3)
    H_pauli.terms.length ≤ P_terms ∧
    H_pauli.lam ≤ Λ_bnd ∧
    ∃ (r b M : ℕ),
      let W_circ : List (Gate 0 N) :=
        [.x (.inr out)] ++ bosonTrotterCirc H_pauli T r b ++ [.x (.inr inp)]
      (r : ℝ) ≤ Λ_bnd * |T| + 16 * (Λ_bnd * T) ^ 2 / ε_acc + 3 ∧
      (b : ℝ) ≤ 2 * (r : ℝ) * (P_terms : ℝ) / ε_acc + 3 ∧
      (M : ℝ) ≤ 384 / ε_acc ^ 2 + 2 ∧
      W_circ.length ≤ 6 * r * P_terms * N + 2 ∧
      (2 / 3 : ℝ) ≤ (bosonHadamardMeasure (circOp W_circ)).real
        {ω | ‖bosonGreenEst H_pauli.E0 T M ω - G_gt‖ ≤ ε_acc} := by
  intro H_bos H_pauli G_gt P_terms Λ_bnd
  obtain ⟨hHam_eq, hlen_le, hlam_le⟩ := boson_pauli_decomp_exact ε g huin huout η hS hη
  have hvac : H_bos *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    dsimp only [H_bos]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, fixedBosonImpurity12_annihilates_vacuum,
      smul_zero, add_zero, diagonal_mulVec_fockBasisVec]
    have h0 : fermiSeaEnergy ε (fun _ => false) = 0 := by simp [fermiSeaEnergy]
    rw [h0, Complex.ofReal_zero, zero_smul]
  have hgibbs := exp_gibbs_bound_of_beta N hΔ hε0 hβ
  obtain ⟨r, b, M, hr, hb, hM, hWlen, hprob⟩ :=
    boson_equilibrium_bqp_containment_bool H_bos H_pauli hHam_eq.symm hΔ hβ_pos hε0 hε1
      hvac hgap hgibbs out inp T
  refine ⟨hlen_le, hlam_le, r, b, M, ?_, ?_, hM, ?_, hprob⟩
  · have hlam_nn : 0 ≤ H_pauli.lam := H_pauli.lam_nonneg
    have h1 : H_pauli.lam * |T| ≤ Λ_bnd * |T| :=
      mul_le_mul_of_nonneg_right hlam_le (abs_nonneg T)
    have h2 : (H_pauli.lam * T) ^ 2 ≤ (Λ_bnd * T) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hlam_nn hlam_le 2) (sq_nonneg T)
    have h3 : 16 * (H_pauli.lam * T) ^ 2 / ε_acc ≤ 16 * (Λ_bnd * T) ^ 2 / ε_acc := by gcongr
    linarith
  · have hP : (H_pauli.terms.length : ℝ) ≤ (P_terms : ℝ) := by exact_mod_cast hlen_le
    have h1 : 2 * (r : ℝ) * (H_pauli.terms.length : ℝ) / ε_acc ≤
        2 * (r : ℝ) * (P_terms : ℝ) / ε_acc := by gcongr
    linarith
  · calc ([Gate.x (.inr out)] ++ bosonTrotterCirc H_pauli T r b ++ [Gate.x (.inr inp)]).length
        ≤ 6 * r * H_pauli.terms.length * N + 2 := hWlen
      _ ≤ 6 * r * P_terms * N + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right N (Nat.mul_le_mul_left (6 * r) hlen_le)) 2

/-- **Part 5b — Proposition 11(c) Full $\mathsf{BQP}$-Completeness Pair**:
    For ANY universal quantum circuit `V : List (UnivGate n_log)`, output qubit `out : Fin n_log`,
    and detuning unit `Δ_det > 0`, establishes BOTH:
    1. **$\mathsf{BQP}$-Hardness** (`theorem_boson_equilibrium_bqp_universal`): constructs a
       strictly positive-frequency gapped 12-mode Kerr-stabilized bosonic impurity Hamiltonian
       `H_bos ⪰ 0` (`H_bos |0⟩ = 0`, spectral gap `≥ Δ_det / 2`) at polynomial `β, 1/g, T` whose
       single-particle greater Green's function `G^>_{out,in}(T)` separates YES/NO instances by
       `±7 / 30`.
    2. **$\mathsf{BQP}$-Containment** on that EXACT `H_bos`, `d_out`, `d_in`, `T`: at ANY
       polynomial inverse temperature `β' ≥ 2 * (N * log 2 + log (8 / ε_acc)) / Δ_det` and
       accuracy `ε_acc ∈ (0, 1]`, an explicit polynomial-size `Qubit.Gate 0 N` Trotter +
       Hadamard-test circuit estimates `G^>_{out,in}(T)` within `ε_acc` with Born-rule probability
       `≥ 2 / 3`, AND the full infinite-dimensional unbounded bosonic Fock partition excess is
       simultaneously bounded by `≤ δ` whenever `β' ≥ 2 * log (2 N / δ) / Δ_det`. -/
theorem prop_eleven_c_boson_bqp_completeness_pair
    {n_log : ℕ} (V : List (UnivGate n_log)) (out : Fin n_log)
    {Δ_det : ℝ} (hΔ : 0 < Δ_det) :
    let n_tot := bosQubits n_log
    let L_ext := bosCompiledLength V out
    let Vb := compileBosonCircuit V out
    let N := modesBos n_tot L_ext
    let M_steps := totalStepsBos n_tot L_ext
    L_ext ≤ 36 * V.length + 2 * n_tot + 81 ∧
    ∃ (k : Fin N → ℕ) (β g T : ℝ),
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
      let H_bos :=
        H₀_diag + (g : ℂ) • fixedBosonImpurity12 (uInBos Vb.circ) (uOutBos Vb.circ) (etaBosC Vb.circ)
      let d_in := dressedBosonAnnih (etaBosC Vb.circ 10)
      let d_out := dressedBosonAnnih (etaBosC Vb.circ 11)
      let G_gt := (gibbs H_bos β * ((fockEvol H_bos T)ᴴ * d_out * fockEvol H_bos T * d_inᴴ)).trace
      let r_val := (I ^ M_steps * Complex.exp (I * ((ε (mainClkModeBos 0) : ℂ) * (T : ℂ))) * G_gt).re
      -- (1) Hardness & positive-frequency spectral gap properties
      (∀ p : Fin N, 1 ≤ k p ∧ k p ≤ (2 * n_tot + 5) * (2 * N ^ 3 + N ^ 4 + N ^ 6 + 1) + 1) ∧
      0 < β ∧ β ≤ ((N : ℝ) + 7) / Δ_det ∧ 0 < g ∧ 0 < T ∧
      H_bos.IsHermitian ∧
      H_bos *ᵥ (fockBasisVec (fun _ => false)).ofLp = 0 ∧
      H_bos.PosSemidef ∧
      (∀ ψ : EuclideanSpace ℂ (Fin N → Bool), ψ (fun _ => false) = 0 →
        (Δ_det / 2) * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H_bos ψ)).re) ∧
      |r_val - (1 - 2 * acceptProb V out (fun _ => false))| ≤ 1 / 10 ∧
      (2 / 3 ≤ acceptProb V out (fun _ => false) → r_val ≤ -(7 / 30)) ∧
      (acceptProb V out (fun _ => false) ≤ 1 / 3 → 7 / 30 ≤ r_val) ∧
      -- (2) Self-contained BQP containment on the exact same `H_bos`, `d_out`, `d_in`, `T`
      (∀ {β' ε_acc : ℝ}, 0 < ε_acc → ε_acc ≤ 1 →
        ((N : ℝ) * Real.log 2 + Real.log (8 / ε_acc)) / (Δ_det / 2) ≤ β' →
        let H_pauli := bosonHardnessPauliHam ε g (uInBos Vb.circ) (uOutBos Vb.circ) (etaBosC Vb.circ)
        let G_gt' :=
          (gibbs H_bos β' * ((fockEvol H_bos T)ᴴ * d_out * fockEvol H_bos T * d_inᴴ)).trace
        let P_terms : ℕ := 512 * N ^ 6 + 576 * N ^ 4 + 128 * N ^ 3 + 2 * N
        let Λ_bnd : ℝ := (∑ p : Fin N, |ε p|) +
          |g| * (8 * (N : ℝ) ^ 6 + 36 * (N : ℝ) ^ 4 + 16 * (N : ℝ) ^ 3)
        H_pauli.terms.length ≤ P_terms ∧
        H_pauli.lam ≤ Λ_bnd ∧
        ∃ (r b M : ℕ),
          let W_circ : List (Gate 0 N) :=
            [.x (.inr (mainClkModeBos (Fin.last M_steps)))] ++
              bosonTrotterCirc H_pauli T r b ++
              [.x (.inr (mainClkModeBos 0))]
          (r : ℝ) ≤ Λ_bnd * |T| + 16 * (Λ_bnd * T) ^ 2 / ε_acc + 3 ∧
          (b : ℝ) ≤ 2 * (r : ℝ) * (P_terms : ℝ) / ε_acc + 3 ∧
          (M : ℝ) ≤ 384 / ε_acc ^ 2 + 2 ∧
          W_circ.length ≤ 6 * r * P_terms * N + 2 ∧
          (2 / 3 : ℝ) ≤ (bosonHadamardMeasure (circOp W_circ)).real
            {ω | ‖bosonGreenEst H_pauli.E0 T M ω - G_gt'‖ ≤ ε_acc}) ∧
      -- (3) Unbounded infinite-dimensional bosonic Fock partition tail bound
      (∀ {β' δ : ℝ}, 0 < δ → δ ≤ 1 →
        Real.log (2 * (N : ℝ) / δ) / (Δ_det / 2) ≤ β' →
        ((1 - Real.exp (-(β' * (Δ_det / 2))))⁻¹) ^ N - 1 ≤ δ) := by
  intro n_tot L_ext Vb N M_steps
  obtain ⟨hL_le, k, _, _, _, β, g, T,
    hk_bnd, _, _, _, _, _, _, _, _, _, _, hβ_pos, hβ_le, hg_pos, _, hT_pos, _,
    hH_herm, hH_vac, hH_psd, hH_gap, hr_err, hyes, hno⟩ :=
    theorem_boson_equilibrium_bqp_universal V out hΔ
  have hM_pos : 0 < M_steps := by
    dsimp [M_steps, totalStepsBos]; have := Vb.hn_ge; omega
  have hN_ge1 : 1 ≤ N := by dsimp [N, modesBos]; omega
  have hd_in : dressedBosonAnnih (etaBosC Vb.circ 10) = bosonAnnih (mainClkModeBos 0) :=
    dressedBosonAnnih_etaBosC_10 Vb.circ hM_pos
  have hd_out : dressedBosonAnnih (etaBosC Vb.circ 11) =
      bosonAnnih (mainClkModeBos (Fin.last M_steps)) :=
    dressedBosonAnnih_etaBosC_11 Vb.circ hM_pos
  -- Bound endpoint weights `|uInBos|, |uOutBos| ≤ 1` and mode overlaps `∑ p, ‖etaBosC α p‖ ≤ N`.
  have huin : |uInBos Vb.circ| ≤ 1 := by
    have hb := clkEtaBos_bounds Vb.circ 0
    unfold uInBos
    rw [abs_of_pos hb.1]
    exact hb.2
  have huout : |uOutBos Vb.circ| ≤ 1 := by
    have hb := clkEtaBos_bounds Vb.circ (Fin.last M_steps)
    unfold uOutBos
    rw [abs_of_pos hb.1]
    exact hb.2
  have hη_le : ∀ α : Fin 12, ∑ p : Fin N, ‖etaBosC Vb.circ α p‖ ≤ (N : ℝ) := by
    intro α
    have hunit : ∑ p : Fin N, (etaBos Vb.circ α p) ^ 2 = 1 := etaBos_unit Vb.circ hM_pos α
    calc ∑ p : Fin N, ‖etaBosC Vb.circ α p‖
        ≤ ∑ _p : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hsq : (etaBos Vb.circ α p) ^ 2 ≤ 1 := by
            rw [← hunit]
            exact Finset.single_le_sum (fun q _ => sq_nonneg (etaBos Vb.circ α q)) (Finset.mem_univ p)
          have habs : |etaBos Vb.circ α p| ≤ 1 := by
            have h1 : |etaBos Vb.circ α p| ^ 2 ≤ 1 := by simpa [sq_abs] using hsq
            nlinarith [abs_nonneg (etaBos Vb.circ α p)]
          simpa [etaBosC, Complex.norm_real, Real.norm_eq_abs] using habs
      _ = (N : ℝ) := by simp
  refine ⟨hL_le, k, β, g, T, hk_bnd, hβ_pos, hβ_le, hg_pos, hT_pos,
    hH_herm, hH_vac, hH_psd, hH_gap, hr_err, hyes, hno, ?_, ?_⟩
  · intro β' ε_acc hε0 hε1 hβ'
    have hlog_pos : 0 < (N : ℝ) * Real.log 2 + Real.log (8 / ε_acc) := by
      have h1 : 0 ≤ (N : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num))
      have h2 : 0 < Real.log (8 / ε_acc) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
      linarith
    have hβ'_pos : 0 < β' := lt_of_lt_of_le (div_pos hlog_pos (half_pos hΔ)) hβ'
    have hres := boson_equilibrium_bqp_containment_for_hardness
      (fun p => (k p : ℝ) * Δ_det) g huin huout (etaBosC Vb.circ) (Nat.cast_nonneg N) hη_le
      (half_pos hΔ) hβ'_pos hε0 hε1 hβ' (mainClkModeBos (Fin.last M_steps)) (mainClkModeBos 0) T hH_gap
    simpa only [hd_in, hd_out] using hres
  · intro β' δ hδ0 hδ1 hβ'
    exact boson_unbounded_gibbs_tail_of_beta hN_ge1 (half_pos hΔ) hδ0 hδ1 hβ'

/-! ### Concrete Zero-Hypothesis Witnesses -/

private lemma exp_neg_nine_le : Real.exp (-9 : ℝ) ≤ 1 / 400 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9) 5
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have h400 : (400 : ℝ) ≤ Real.exp 9 := by linarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h400

/-- Concrete 2-mode positive-frequency gapped bosonic impurity Hamiltonian:
    `H = 2 n_0 + 2 n_1 + (1/2) (a_0† a_1 + a_1† a_0)`
    `= 2 I - Z_0 - Z_1 + (1/4) X_0 X_1 + (1/4) Y_0 Y_1`
    with exact vacuum `H |00⟩ = 0` and spectral gap `≥ 1` on `|00⟩⊥`. -/
noncomputable def witnessBosonPauliHam : BosonPauliHam 2 where
  E0 := 2
  terms := [
    (-1, singleP (0 : Fin 2) 3),
    (-1, singleP (1 : Fin 2) 3),
    (1 / 4, pairP (0 : Fin 2) (1 : Fin 2) 1 1),
    (1 / 4, pairP (0 : Fin 2) (1 : Fin 2) 2 2)
  ]
  supp_nonempty := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact supp_singleP 0 (by decide)
    · exact supp_singleP 1 (by decide)
    · exact supp_pairP (by decide)
    · exact supp_pairP (by decide)

/-- **Concrete Zero-Hypothesis Bosonic BQP Containment Witness (`boson_equilibrium_bqp_containment_witness`)**:
    Instantiates BOTH `boson_equilibrium_bqp_containment_general` and `boson_unbounded_gibbs_tail`
    with ZERO hypotheses on the concrete 2-mode positive-frequency gapped bosonic impurity model
    `H = 2 n_0 + 2 n_1 + (1/2) (a_0† a_1 + a_1† a_0)` at `Δ = 1`, `T = 1`, `β = 9`, `ε = 1 / 10`. -/
theorem boson_equilibrium_bqp_containment_witness :
    let H := witnessBosonPauliHam
    let G_gt : ℂ :=
      (gibbs H.Ham 9 * ((fockEvol H.Ham 1)ᴴ * bosonAnnihQ 1 * fockEvol H.Ham 1 *
        (bosonAnnihQ 0)ᴴ)).trace
    H.terms.length = 4 ∧
    H.lam = 5 / 2 ∧
    H.Ham.IsHermitian ∧
    H.Ham *ᵥ (fockBasisVec (vacOcc 2)).ofLp = 0 ∧
    (∀ ψ : EuclideanSpace ℂ (Occ 0 2), ψ (vacOcc 2) = 0 →
      (1 : ℝ) * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H.Ham ψ)).re) ∧
    ((1 - Real.exp (-(9 * 1 : ℝ)))⁻¹) ^ 2 - 1 ≤ 1 / 100 ∧
    ∃ (r b M : ℕ),
      let W_circ : List (Gate 0 2) :=
        [.x (.inr 1)] ++ bosonTrotterCirc H 1 r b ++ [.x (.inr 0)]
      (r : ℝ) ≤ 1006 ∧
      (b : ℝ) ≤ 80 * (r : ℝ) + 3 ∧
      (M : ℝ) ≤ 38402 ∧
      W_circ.length ≤ 48 * r + 2 ∧
      (2 / 3 : ℝ) ≤ (bosonHadamardMeasure (circOp W_circ)).real
        {ω | ‖bosonGreenEst H.E0 1 M ω - G_gt‖ ≤ 1 / 10} := by
  intro H G_gt
  have hlen : H.terms.length = 4 := rfl
  have hlam : H.lam = 5 / 2 := by
    simp [H, witnessBosonPauliHam, BosonPauliHam.lam]
    norm_num
  -- Relate `H.Ham` to `2 n_0 + 2 n_1 + (1/2)(a_0† a_1 + a_1† a_0)`
  have hHam_eq : H.Ham =
      (2 : ℂ) • ((bosonAnnihQ (0 : Fin 2))ᴴ * bosonAnnihQ 0) +
      (2 : ℂ) • ((bosonAnnihQ (1 : Fin 2))ᴴ * bosonAnnihQ 1) +
      (2⁻¹ : ℂ) • ((bosonAnnihQ (0 : Fin 2))ᴴ * bosonAnnihQ 1 +
        (bosonAnnihQ (1 : Fin 2))ᴴ * bosonAnnihQ 0) := by
    rw [bosonNumberQ_pauli 0, bosonNumberQ_pauli 1, bosonHopQ_pauli (by decide : (0 : Fin 2) ≠ 1)]
    simp only [H, witnessBosonPauliHam, BosonPauliHam.Ham, BosonPauliHam.HamPauli,
      BosonPauliHam.opList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    generalize (1 : Op 0 2) a b = x1
    generalize pstr (singleP (0 : Fin 2) 3) a b = xz0
    generalize pstr (singleP (1 : Fin 2) 3) a b = xz1
    generalize pstr (pairP (0 : Fin 2) (1 : Fin 2) 1 1) a b = x11
    generalize pstr (pairP (0 : Fin 2) (1 : Fin 2) 2 2) a b = x22
    push_cast
    ring
  -- Express `H.Ham = reindexBoson (H₀ + W)` to invoke `boson_vacuum_exact_ground_state` cleanly
  let E_w : (Fin 2 → Bool) → ℝ := fermiSeaEnergy (fun _ : Fin 2 => (2 : ℝ))
  let H₀_w : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := Matrix.diagonal (fun c => (E_w c : ℂ))
  let W_w : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
    (2⁻¹ : ℂ) • ((bosonAnnih (0 : Fin 2))ᴴ * bosonAnnih 1 +
      (bosonAnnih (1 : Fin 2))ᴴ * bosonAnnih 0)
  have hH_bool : reindexBoson (H₀_w + W_w) = H.Ham := by
    rw [hHam_eq, reindexBoson_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hdiag : H₀_w =
          (2 : ℂ) • ((bosonAnnih (0 : Fin 2))ᴴ * bosonAnnih 0) +
          (2 : ℂ) • ((bosonAnnih (1 : Fin 2))ᴴ * bosonAnnih 1) := by
        ext a b
        simp only [H₀_w, E_w, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, bosonAnnih_number, fermiSeaEnergy, Fin.sum_univ_two, Complex.ofReal_add]
        by_cases hab : a = b
        · subst hab
          by_cases h0 : a 0 = true <;> by_cases h1 : a 1 = true <;> simp [h0, h1]
        · simp [hab]
      rw [hdiag, reindexBoson_add, reindexBoson_smul, reindexBoson_smul, reindexBoson_mul,
        reindexBoson_mul, reindexBoson_conjTranspose, reindexBoson_conjTranspose,
        reindexBoson_bosonAnnih, reindexBoson_bosonAnnih]
    · simp only [W_w, reindexBoson_smul, reindexBoson_add, reindexBoson_mul,
        reindexBoson_conjTranspose, reindexBoson_bosonAnnih]
  have hE0 : E_w (fun _ => false) = 0 := by simp [E_w, fermiSeaEnergy]
  have hEgap : ∀ c : Fin 2 → Bool, c ≠ (fun _ => false) → (2 : ℝ) ≤ E_w c := by
    intro c hc
    have hex : ∃ p : Fin 2, c p = true := by
      by_contra hall; push Not at hall
      apply hc; funext p
      cases hcp : c p
      · rfl
      · exact absurd hcp (hall p)
    obtain ⟨p₀, hp₀⟩ := hex
    dsimp only [E_w, fermiSeaEnergy]
    have hnn : ∀ p : Fin 2, 0 ≤ if c p then (2 : ℝ) else 0 := fun p => by split_ifs <;> norm_num
    have hsingle := Finset.single_le_sum (fun p _ => hnn p) (Finset.mem_univ p₀)
    simpa [hp₀] using hsingle
  have hW_herm : W_w.IsHermitian := by
    dsimp only [W_w]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, add_comm]
    simp
  have hW_vac : W_w *ᵥ (fockBasisVec (fun _ : Fin 2 => false)).ofLp = 0 := by
    have ha0 : bosonAnnih (0 : Fin 2) *ᵥ (fockBasisVec (fun _ : Fin 2 => false)).ofLp = 0 := by
      simpa using bosonAnnih_mulVec_basis (0 : Fin 2) (fun _ => false)
    have ha1 : bosonAnnih (1 : Fin 2) *ᵥ (fockBasisVec (fun _ : Fin 2 => false)).ofLp = 0 := by
      simpa using bosonAnnih_mulVec_basis (1 : Fin 2) (fun _ => false)
    dsimp only [W_w]
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ha0, ha1, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, smul_zero]
  have hW_norm : ‖W_w‖ ≤ (2 : ℝ) / 2 := by
    dsimp only [W_w]
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    have h1 : ‖(bosonAnnih (0 : Fin 2))ᴴ * bosonAnnih 1‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by
        calc ‖(bosonAnnih (0 : Fin 2))ᴴ‖ * ‖bosonAnnih (1 : Fin 2)‖ ≤ 1 * 1 :=
              mul_le_mul (norm_bosonCreate_le_one 0) (norm_bosonAnnih_le_one 1) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
    have h2 : ‖(bosonAnnih (1 : Fin 2))ᴴ * bosonAnnih 0‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by
        calc ‖(bosonAnnih (1 : Fin 2))ᴴ‖ * ‖bosonAnnih (0 : Fin 2)‖ ≤ 1 * 1 :=
              mul_le_mul (norm_bosonCreate_le_one 1) (norm_bosonAnnih_le_one 0) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
    have hadd := (norm_add_le _ _).trans (add_le_add h1 h2)
    linarith
  obtain ⟨_, hvac_bool, _, hgap_bool⟩ :=
    boson_vacuum_exact_ground_state E_w (fun _ => false) (Δ_det := 2) (by norm_num) hE0 hEgap
      W_w hW_herm hW_vac hW_norm
  have hvac : H.Ham *ᵥ (fockBasisVec (vacOcc 2)).ofLp = 0 :=
    hH_bool ▸ reindexBoson_mulVec_vac hvac_bool
  have hgap : ∀ ψ : EuclideanSpace ℂ (Occ 0 2), ψ (vacOcc 2) = 0 →
      (1 : ℝ) * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H.Ham ψ)).re := by
    have hg := reindexBoson_gap hgap_bool
    rw [hH_bool] at hg
    simpa [show (2 : ℝ) / 2 = 1 by norm_num] using hg
  have hgibbs : ((2 ^ 2 : ℝ) * Real.exp (-(9 * 1 : ℝ))) ≤ (1 / 10 : ℝ) / 8 := by
    have he := exp_neg_nine_le
    norm_num at he ⊢
    linarith
  have htail : ((1 - Real.exp (-(9 * 1 : ℝ)))⁻¹) ^ 2 - 1 ≤ 1 / 100 := by
    have he := exp_neg_nine_le
    have hsmall : (2 : ℝ) * Real.exp (-(9 * 1 : ℝ)) ≤ 1 / 2 := by norm_num at he ⊢; linarith
    have ht := boson_unbounded_gibbs_tail 2 (β := 9) (Δ := 1) (by norm_num) (by norm_num) hsmall
    norm_num at he ht ⊢
    linarith
  obtain ⟨r, b, M, hr, hb, hM, hWlen, hprob⟩ :=
    boson_equilibrium_bqp_containment_general H (Δ := 1) (β := 9) (ε := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hvac hgap hgibbs 1 0 1
  refine ⟨hlen, hlam, H.ham_herm, hvac, hgap, htail, r, b, M, ?_, ?_, ?_, ?_, hprob⟩
  · rw [hlam] at hr; norm_num at hr; linarith
  · rw [hlen] at hb; norm_num at hb ⊢; linarith
  · norm_num at hM ⊢; linarith
  · rw [hlen] at hWlen; omega

/-- **Concrete Zero-Hypothesis Proposition 11(c) BQP-Completeness Witness
    (`boson_equilibrium_bqp_completeness_witness`)**:
    Instantiates `prop_eleven_c_boson_bqp_completeness_pair` on the concrete 2-qubit universal
    circuit `witnessCircuit` (containing all 4 gates `H, T, T†, CZ`) at `Δ_det = 1`, certifying
    BOTH the hardness YES-instance readout `r_val ≤ -(7 / 30)` AND explicit polynomial BQP
    containment (`ε_acc = 1 / 10`, Born probability `≥ 2 / 3`) on the EXACT same `H_bos`,
    plus unbounded bosonic Fock tail `≤ 1 / 100` — with ZERO hypotheses! -/
theorem boson_equilibrium_bqp_completeness_witness :
    let n_tot := bosQubits 2
    let L_ext := bosCompiledLength witnessCircuit 0
    let Vb := compileBosonCircuit witnessCircuit 0
    let N := modesBos n_tot L_ext
    let M_steps := totalStepsBos n_tot L_ext
    ∃ (k : Fin N → ℕ) (β β' g T : ℝ),
      let ε : Fin N → ℝ := fun p => (k p : ℝ)
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
      let H_bos :=
        H₀_diag + (g : ℂ) • fixedBosonImpurity12 (uInBos Vb.circ) (uOutBos Vb.circ) (etaBosC Vb.circ)
      let d_in := dressedBosonAnnih (etaBosC Vb.circ 10)
      let d_out := dressedBosonAnnih (etaBosC Vb.circ 11)
      let G_gt := (gibbs H_bos β * ((fockEvol H_bos T)ᴴ * d_out * fockEvol H_bos T * d_inᴴ)).trace
      let r_val := (I ^ M_steps * Complex.exp (I * ((ε (mainClkModeBos 0) : ℂ) * (T : ℂ))) * G_gt).re
      let G_gt' := (gibbs H_bos β' * ((fockEvol H_bos T)ᴴ * d_out * fockEvol H_bos T * d_inᴴ)).trace
      let H_pauli := bosonHardnessPauliHam ε g (uInBos Vb.circ) (uOutBos Vb.circ) (etaBosC Vb.circ)
      (∀ p : Fin N, 1 ≤ k p) ∧
      0 < β ∧ 0 < β' ∧ 0 < g ∧ 0 < T ∧
      H_bos.IsHermitian ∧
      H_bos *ᵥ (fockBasisVec (fun _ => false)).ofLp = 0 ∧
      H_bos.PosSemidef ∧
      r_val ≤ -(7 / 30) ∧
      ((1 - Real.exp (-(β' * (1 / 2 : ℝ))))⁻¹) ^ N - 1 ≤ 1 / 100 ∧
      ∃ (r b M : ℕ),
        let W_circ : List (Gate 0 N) :=
          [.x (.inr (mainClkModeBos (Fin.last M_steps)))] ++
            bosonTrotterCirc H_pauli T r b ++
            [.x (.inr (mainClkModeBos 0))]
        (2 / 3 : ℝ) ≤ (bosonHadamardMeasure (circOp W_circ)).real
          {ω | ‖bosonGreenEst H_pauli.E0 T M ω - G_gt'‖ ≤ 1 / 10} := by
  intro n_tot L_ext Vb N M_steps
  obtain ⟨_, k, β, g, T, hk_bnd, hβ_pos, _, hg_pos, hT_pos,
    hH_herm, hH_vac, hH_psd, _, _, hyes, _, hcont, htail⟩ :=
    prop_eleven_c_boson_bqp_completeness_pair witnessCircuit 0 (Δ_det := 1) (by norm_num)
  have hacc : (2 / 3 : ℝ) ≤ acceptProb witnessCircuit 0 (fun _ => false) := by
    rw [witnessCircuit_acceptProb]; norm_num
  have hr_yes := hyes hacc
  set β' : ℝ :=
    max (((N : ℝ) * Real.log 2 + Real.log (8 / (1 / 10 : ℝ))) / ((1 : ℝ) / 2))
        (Real.log (2 * (N : ℝ) / (1 / 100 : ℝ)) / ((1 : ℝ) / 2))
  have hβ'_ge1 : ((N : ℝ) * Real.log 2 + Real.log (8 / (1 / 10 : ℝ))) / ((1 : ℝ) / 2) ≤ β' :=
    le_max_left _ _
  have hβ'_ge2 : Real.log (2 * (N : ℝ) / (1 / 100 : ℝ)) / ((1 : ℝ) / 2) ≤ β' :=
    le_max_right _ _
  have hβ'_pos : 0 < β' := by
    have h1 : 0 ≤ (N : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num))
    have h2 : 0 < Real.log (8 / (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
    have h3 : 0 < ((N : ℝ) * Real.log 2 + Real.log (8 / (1 / 10 : ℝ))) / ((1 : ℝ) / 2) := by
      positivity
    exact lt_of_lt_of_le h3 hβ'_ge1
  obtain ⟨_, _, r, b, M, _, _, _, _, hprob⟩ :=
    hcont (β' := β') (ε_acc := 1 / 10) (by norm_num) (by norm_num) hβ'_ge1
  have ht := htail (β' := β') (δ := 1 / 100) (by norm_num) (by norm_num) hβ'_ge2
  refine ⟨k, β, β', g, T, fun p => (hk_bnd p).1, hβ_pos, hβ'_pos, hg_pos, hT_pos,
    by simpa using hH_herm, by simpa using hH_vac, by simpa using hH_psd,
    by simpa using hr_yes, ht, r, b, M, by simpa using hprob⟩

end Part5CompletenessAndWitnesses

end ImpurityComplexity.BosonEquilibriumBQPContainment
