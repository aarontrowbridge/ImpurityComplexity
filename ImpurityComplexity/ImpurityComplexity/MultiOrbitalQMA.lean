import ImpurityComplexity.GibbsLipschitz
import ImpurityComplexity.MultiOrbitalHardness
import Mathlib.Analysis.Matrix.Spectrum

/-!
# General Quantum Multi-Orbital Low-Temperature QMA-Hardness Promise-Gap Preservation

This module generalizes Proposition 6 (`MultiOrbitalHardness.lean`, classical diagonal Ising
NP/ETH-hardness) to **arbitrary finite-dimensional Hermitian impurity Hamiltonians** `H_imp`
(e.g., general 2-body fermionic local Hamiltonians on `N_orb` spin-orbitals, dimension `4^N_orb`)
coupled to an arbitrary finite-dimensional Hermitian bath `H_bath` via weak smooth-bath
hybridization `H_hyb`.

Main results:
1. `quantum_gibbs_energy_concentration`:
   For ANY finite-dimensional Hermitian matrix `H : Matrix ι ι ℂ` (`[Fintype ι] [Nonempty ι]`)
   with minimum eigenvalue `E₀ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues` and
   dimension `d := Fintype.card ι`, for every `β > 0`:
     `E₀ ≤ (gibbs H β * H).trace.re ∧ (gibbs H β * H).trace.re ≤ E₀ + Real.log (d : ℝ) / β`.
   The proof uses the spectral decomposition (`Matrix.IsHermitian.spectral_theorem`) and an
   elementary entropy inequality (`Real.log_le_sub_one_of_pos`), yielding the sharp zero-loss
   constant `1`.
2. `multi_orbital_qma_gibbs_bounds` and `multi_orbital_qma_gibbs_promise_preservation`:
   Combining `quantum_gibbs_energy_concentration` with Lemma 14 (`gibbs_lipschitz`) for
   `O := ((Λ_imp⁻¹ : ℝ) : ℂ) • (H_imp ⊗ₖ 1)` (`‖O‖ ≤ 1`), at polynomial inverse temperature
   `β ≥ 4 * Real.log d_imp / Δ_prom` (`= 8 * N_orb * Real.log 2 / Δ_prom` for `d_imp = 4^N_orb`)
   and weak hybridization `‖H_hyb‖ ≤ Δ_prom / (24 * β * Λ_imp)`, any additive `Δ_prom / 12`
   estimate `E_est` of `Λ_imp * (gibbs H β * O).trace.re` (equivalently estimating the normalized
   contraction expectation `(gibbs H β * O).trace.re` to error `Δ_prom / (12 * Λ_imp) = 1 / poly`)
   unconditionally separates the QMA Local Hamiltonian promise `E₀ ≤ a` vs `E₀ ≥ b` (`b - a ≥ Δ_prom`)
   strictly across the midpoint `(a + b) / 2` with separation gap `≥ (5 / 12) * Δ_prom`.
   We also provide `multi_orbital_qma_gibbs_promise_preservation_sixth` allowing additive error
   `Δ_prom / 6` at `β ≥ 6 * Real.log d_imp / Δ_prom` (strict separation gap `≥ (1 / 3) * Δ_prom`).
3. `multi_orbital_qma_witness`:
   Concrete zero-hypothesis non-diagonal Hermitian witness (`2 × 2` Pauli-X impurity coupled via
   nonzero `X ⊗ Z` hybridization to a `2 × 2` Pauli-Z bath) verifying exact eigenvalue `E₀ = -1`
   and both YES and NO promise separation.
-/

namespace ImpurityComplexity

open Matrix Complex
open scoped Kronecker Matrix.Norms.L2Operator

/-! ## Section 1: Exact Spectral Gibbs Concentration for Arbitrary Hermitian Matrices -/

section QuantumGibbsConcentration

private lemma map_exp_complex_qma {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : A →ₐ[ℂ] B) (hf : Continuous f) (x : A) :
    NormedSpace.exp (f x) = f (NormedSpace.exp x) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ A
  let _ := NormedAlgebra.restrictScalars ℚ ℂ B
  exact (NormedSpace.map_exp (f.restrictScalars ℚ) hf x).symm

private lemma heat_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ev : ι → ℝ) (β : ℝ) :
    heat (Matrix.diagonal (fun i : ι => (ev i : ℂ))) (β : ℂ) =
    Matrix.diagonal (fun i : ι => ((Real.exp (-β * ev i) : ℝ) : ℂ)) := by
  unfold heat
  have hsmul : (β : ℂ) • (-Matrix.diagonal (fun i : ι => (ev i : ℂ))) =
      Matrix.diagonal (fun i : ι => ((-(β * ev i) : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  rw [hsmul, Matrix.exp_diagonal]
  congr 1
  funext i
  have hev := map_exp_complex_qma (Pi.evalAlgHom ℂ (fun _ : ι => ℂ) i) (continuous_apply i)
    (fun j : ι => ((-(β * ev j) : ℝ) : ℂ))
  have hce : Complex.exp (((-(β * ev i) : ℝ) : ℂ)) = ((Real.exp (-β * ev i) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]; ring_nf
  rw [← hce, Complex.exp_eq_exp_ℂ]
  exact hev.symm

/-- Spectral representation of the thermal energy expectation value for any finite-dimensional
    Hermitian matrix `H`: `(gibbs H β * H).trace` equals the exact Boltzmann average of the
    real eigenvalues `hH.eigenvalues`. -/
theorem quantum_gibbs_energy_eq_eigenvalue_avg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (β : ℝ) :
    (gibbs H β * H).trace =
      (((∑ i : ι, hH.eigenvalues i * Real.exp (-β * hH.eigenvalues i)) /
        (∑ i : ι, Real.exp (-β * hH.eigenvalues i)) : ℝ) : ℂ) := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i : ι => (hH.eigenvalues i : ℂ))
  let φ : Matrix ι ι ℂ →ₐ[ℂ] Matrix ι ι ℂ :=
    (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary).toAlgHom
  have hφ_apply : ∀ A : Matrix ι ι ℂ, φ A = U * A * star U := fun _ => rfl
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hH_eq : H = φ D := by
    have hspec := hH.spectral_theorem
    simpa [φ, D, Function.comp_def] using hspec
  have hφ_cont : Continuous φ := by
    have hfun : (φ : Matrix ι ι ℂ → Matrix ι ι ℂ) = fun A => U * A * star U := by
      funext A; exact hφ_apply A
    rw [hfun]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hheat : heat H (β : ℂ) = φ (heat D (β : ℂ)) := by
    rw [hH_eq]
    unfold heat
    have harg : (β : ℂ) • -(φ D) = φ ((β : ℂ) • -D) := by
      rw [map_smul, map_neg]
    rw [harg]
    exact map_exp_complex_qma φ hφ_cont ((β : ℂ) • -D)
  have htrace_φ : ∀ A : Matrix ι ι ℂ, (φ A).trace = A.trace := by
    intro A
    rw [hφ_apply, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
  have hZ : partitionFn H β = ((∑ i : ι, Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ) := by
    rw [partitionFn, hheat, htrace_φ, heat_diagonal_real, Matrix.trace_diagonal]
    push_cast
    rfl
  have hnum : (heat H (β : ℂ) * H).trace =
      ((∑ i : ι, hH.eigenvalues i * Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ) := by
    conv_lhs => rw [hheat, hH_eq]
    rw [← map_mul φ, htrace_φ, heat_diagonal_real]
    change (Matrix.diagonal (fun i : ι => ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)) *
        Matrix.diagonal (fun i : ι => (hH.eigenvalues i : ℂ))).trace = _
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    push_cast
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold gibbs
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hZ, hnum]
  rw [div_eq_inv_mul]
  push_cast
  rfl

/-- Elementary finite-distribution Shannon entropy upper bound:
    for any strictly positive probability distribution `p : ι → ℝ` (`∑ i, p i = 1`),
    `∑ i, p i * (-Real.log (p i)) ≤ Real.log (Fintype.card ι : ℝ)`. -/
private lemma finite_shannon_entropy_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → ℝ) (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : ι, p i = 1) :
    ∑ i : ι, p i * (-Real.log (p i)) ≤ Real.log (Fintype.card ι : ℝ) := by
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  have hpt : ∀ i : ι, p i * (-Real.log d - Real.log (p i)) ≤ 1 / d - p i := by
    intro i
    have hdp_pos : 0 < d * p i := mul_pos hd_pos (hp_pos i)
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos hdp_pos)
    have hlog_eq : Real.log (1 / (d * p i)) = -Real.log d - Real.log (p i) := by
      rw [one_div, Real.log_inv, Real.log_mul hd_pos.ne' (hp_pos i).ne']
      ring
    rw [hlog_eq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hp_pos i).le
    have hrhs : p i * (1 / (d * p i) - 1) = 1 / d - p i := by
      have hpne : p i ≠ 0 := (hp_pos i).ne'
      have hdne : d ≠ 0 := hd_pos.ne'
      field_simp
    rwa [hrhs] at hmul
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  have hlhs : ∑ i : ι, p i * (-Real.log d - Real.log (p i)) =
      -Real.log d * (∑ i : ι, p i) + ∑ i : ι, p i * (-Real.log (p i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hrhs : ∑ i : ι, (1 / d - p i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp_sum]
    have hdne : d ≠ 0 := hd_pos.ne'
    change d * (1 / d) - 1 = 0
    field_simp
    ring
  rw [hlhs, hp_sum, mul_one, hrhs] at hsum
  linarith

/-- **Sharp Quantum Gibbs Energy Concentration (General Hermitian Hamiltonians):**
    For ANY finite-dimensional Hermitian matrix `H : Matrix ι ι ℂ` (`[Fintype ι] [Nonempty ι]`)
    with exact ground-state energy `E₀ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues`
    and dimension `d := Fintype.card ι`, for every inverse temperature `β > 0`:
      `E₀ ≤ (gibbs H β * H).trace.re ≤ E₀ + Real.log (d : ℝ) / β`. -/
theorem quantum_gibbs_energy_concentration {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    let E₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    let d : ℕ := Fintype.card ι
    E₀ ≤ (gibbs H β * H).trace.re ∧
    (gibbs H β * H).trace.re ≤ E₀ + Real.log (d : ℝ) / β := by
  intro E₀ d
  let ev : ι → ℝ := hH.eigenvalues
  have htrace := quantum_gibbs_energy_eq_eigenvalue_avg H hH β
  have hre : (gibbs H β * H).trace.re =
      (∑ i : ι, ev i * Real.exp (-β * ev i)) / (∑ i : ι, Real.exp (-β * ev i)) := by
    rw [htrace, Complex.ofReal_re]
  rw [hre]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ev
  have hmin : ∀ i : ι, E₀ ≤ ev i := fun i => Finset.inf'_le ev (Finset.mem_univ i)
  let Z : ℝ := ∑ i : ι, Real.exp (-β * ev i)
  let x : ι → ℝ := fun i => β * (ev i - E₀)
  let Z₀ : ℝ := ∑ i : ι, Real.exp (-x i)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, Finset.mem_univ _⟩
  have hZ₀_pos : 0 < Z₀ := Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, Finset.mem_univ _⟩
  have hZ_eq : Z = Real.exp (-β * E₀) * Z₀ := by
    simp only [Z, Z₀, x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  let p : ι → ℝ := fun i => Real.exp (-x i) / Z₀
  have hp_pos : ∀ i : ι, 0 < p i := fun i => div_pos (Real.exp_pos _) hZ₀_pos
  have hp_sum : ∑ i : ι, p i = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hZ₀_pos.ne'
  have hdiff : (∑ i : ι, ev i * Real.exp (-β * ev i)) / Z - E₀ =
      (∑ i : ι, p i * x i) / β := by
    have hexp_ne : Real.exp (-β * E₀) ≠ 0 := (Real.exp_pos _).ne'
    have hnum_shift : ∑ i : ι, ev i * Real.exp (-β * ev i) - E₀ * Z =
        Real.exp (-β * E₀) * ∑ i : ι, (ev i - E₀) * Real.exp (-x i) := by
      simp only [Z, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hexp : Real.exp (-β * ev i) = Real.exp (-β * E₀) * Real.exp (-x i) := by
        rw [← Real.exp_add]; congr 1; simp only [x]; ring
      rw [hexp]
      ring
    have h1 : (∑ i : ι, ev i * Real.exp (-β * ev i)) / Z - E₀ =
        (∑ i : ι, (ev i - E₀) * Real.exp (-x i)) / Z₀ := by
      calc (∑ i : ι, ev i * Real.exp (-β * ev i)) / Z - E₀
          = (∑ i : ι, ev i * Real.exp (-β * ev i) - E₀ * Z) / Z := by
            rw [sub_div, mul_div_cancel_right₀ _ hZ_pos.ne']
        _ = (Real.exp (-β * E₀) * ∑ i : ι, (ev i - E₀) * Real.exp (-x i)) /
            (Real.exp (-β * E₀) * Z₀) := by rw [hnum_shift, hZ_eq]
        _ = (∑ i : ι, (ev i - E₀) * Real.exp (-x i)) / Z₀ := mul_div_mul_left _ _ hexp_ne
    rw [h1]
    have hpx : ∑ i : ι, p i * x i =
        β * ((∑ i : ι, (ev i - E₀) * Real.exp (-x i)) / Z₀) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [p, x]
      ring
    rw [hpx, mul_div_cancel_left₀ _ hβ.ne']
  have hpx_nn : 0 ≤ ∑ i : ι, p i * x i := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (hp_pos i).le (mul_nonneg hβ.le (sub_nonneg.mpr (hmin i)))
  have hZ₀_ge_one : 1 ≤ Z₀ := by
    have hx₀ : x i₀ = 0 := by
      have hev₀ : ev i₀ = E₀ := hi₀.symm
      simp [x, hev₀]
    have hterm : Real.exp (-x i₀) = 1 := by rw [hx₀]; simp
    calc (1 : ℝ) = Real.exp (-x i₀) := hterm.symm
      _ ≤ Z₀ := Finset.single_le_sum (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hlogZ₀_nn : 0 ≤ Real.log Z₀ := Real.log_nonneg hZ₀_ge_one
  have hpx_le : ∑ i : ι, p i * x i ≤ Real.log (d : ℝ) := by
    have hident : ∑ i : ι, p i * x i =
        (∑ i : ι, p i * (-Real.log (p i))) - Real.log Z₀ := by
      have hterm : ∀ i : ι, p i * x i = p i * (-Real.log (p i)) - p i * Real.log Z₀ := by
        intro i
        have hlp : Real.log (p i) = -x i - Real.log Z₀ := by
          simp only [p]
          rw [Real.log_div (Real.exp_pos _).ne' hZ₀_pos.ne', Real.log_exp]
        have hxi : x i = -Real.log (p i) - Real.log Z₀ := by linarith
        rw [hxi]
        ring
      calc ∑ i : ι, p i * x i
          = ∑ i : ι, (p i * (-Real.log (p i)) - p i * Real.log Z₀) :=
            Finset.sum_congr rfl fun i _ => hterm i
        _ = (∑ i : ι, p i * (-Real.log (p i))) - (∑ i : ι, p i) * Real.log Z₀ := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (∑ i : ι, p i * (-Real.log (p i))) - Real.log Z₀ := by rw [hp_sum, one_mul]
    rw [hident]
    have hent := finite_shannon_entropy_le p hp_pos hp_sum
    linarith
  constructor
  · have hnn : 0 ≤ (∑ i : ι, ev i * Real.exp (-β * ev i)) / Z - E₀ := by
      rw [hdiff]
      exact div_nonneg hpx_nn hβ.le
    linarith
  · have hub : (∑ i : ι, ev i * Real.exp (-β * ev i)) / Z - E₀ ≤ Real.log (d : ℝ) / β := by
      rw [hdiff]
      exact div_le_div_of_nonneg_right hpx_le hβ.le
    linarith

end QuantumGibbsConcentration

/-! ## Section 2: General Multi-Orbital QMA Promise-Gap Preservation in Any Smooth Bath -/

section MultiOrbitalQMA

/-- Operator-norm bound for embedding an impurity operator into an impurity-bath tensor product:
    `‖A ⊗ₖ 1‖ ≤ ‖A‖`. -/
lemma l2_opNorm_kronecker_one_le {ι_imp ι_bath : Type*}
    [Fintype ι_imp] [DecidableEq ι_imp] [Fintype ι_bath] [DecidableEq ι_bath]
    (A : Matrix ι_imp ι_imp ℂ) :
    ‖A ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  let y : EuclideanSpace ℂ (ι_imp × ι_bath) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) x
  change ‖y‖ ≤ ‖A‖ * ‖x‖
  have hsq : ‖y‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    have hy_apply : ∀ (i : ι_imp) (j : ι_bath),
        y.ofLp (i, j) = (A *ᵥ fun i' => x.ofLp (i', j)) i := by
      intro i j
      change ((A ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) *ᵥ x.ofLp) (i, j) = _
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rfl
    have hy_norm : ‖y‖ ^ 2 =
        ∑ j : ι_bath, ‖WithLp.toLp 2 (A *ᵥ fun i' => x.ofLp (i', j))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hy_apply i j]
    have hx_norm : ‖x‖ ^ 2 =
        ∑ j : ι_bath, ‖WithLp.toLp 2 (fun i' => x.ofLp (i', j))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
    rw [hy_norm, mul_pow, hx_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    let xj : EuclideanSpace ℂ ι_imp := WithLp.toLp 2 (fun i' => x.ofLp (i', j))
    have hmul : ‖WithLp.toLp 2 (A *ᵥ xj.ofLp)‖ ≤ ‖A‖ * ‖xj‖ := Matrix.l2_opNorm_mulVec A xj
    calc ‖WithLp.toLp 2 (A *ᵥ fun i' => x.ofLp (i', j))‖ ^ 2
        = ‖WithLp.toLp 2 (A *ᵥ xj.ofLp)‖ ^ 2 := rfl
      _ ≤ (‖A‖ * ‖xj‖) ^ 2 := by
          nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ xj.ofLp)), norm_nonneg A, norm_nonneg xj]
      _ = ‖A‖ ^ 2 * ‖WithLp.toLp 2 (fun i' => x.ofLp (i', j))‖ ^ 2 := by rw [mul_pow]
  nlinarith [norm_nonneg y, mul_nonneg (norm_nonneg A) (norm_nonneg x)]

private lemma kronecker_heat_add_qma {ι_imp ι_bath : Type*}
    [Fintype ι_imp] [DecidableEq ι_imp] [Fintype ι_bath] [DecidableEq ι_bath]
    (H₁ : Matrix ι_imp ι_imp ℂ) (H₂ : Matrix ι_bath ι_bath ℂ) (β : ℝ) :
    heat (H₁ ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ) + (1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ H₂) (β : ℂ) =
    heat H₁ (β : ℂ) ⊗ₖ heat H₂ (β : ℂ) := by
  have hcomm : Commute ((β : ℂ) • -(H₁ ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)))
      ((β : ℂ) • -((1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ H₂)) := by
    simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hsplit : heat (H₁ ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ) + (1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ H₂) (β : ℂ) =
      heat (H₁ ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) (β : ℂ) *
      heat ((1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ H₂) (β : ℂ) := by
    unfold heat
    rw [neg_add, smul_add, exp_add_commute hcomm]
  rw [hsplit]
  have hL : heat (H₁ ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) (β : ℂ) =
      heat H₁ (β : ℂ) ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ) := by
    unfold heat
    let f : Matrix ι_imp ι_imp ℂ →ₐ[ℂ] Matrix (ι_imp × ι_bath) (ι_imp × ι_bath) ℂ :=
      { toFun := fun A => A ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)
        map_one' := Matrix.one_kronecker_one
        map_mul' := fun A B => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        map_zero' := Matrix.zero_kronecker _
        map_add' := fun A B => Matrix.add_kronecker A B _
        commutes' := fun c => by
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one] }
    have hcont : Continuous f := by
      refine continuous_pi fun p => continuous_pi fun q => ?_
      change Continuous fun A : Matrix ι_imp ι_imp ℂ =>
        A p.1 q.1 * (1 : Matrix ι_bath ι_bath ℂ) p.2 q.2
      fun_prop
    have harg : (β : ℂ) • -(H₁ ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)) = f ((β : ℂ) • -H₁) := by
      ext p q; simp [f, Matrix.kroneckerMap_apply, mul_assoc]
    rw [harg]
    exact map_exp_complex_qma f hcont ((β : ℂ) • -H₁)
  have hR : heat ((1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ H₂) (β : ℂ) =
      (1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ heat H₂ (β : ℂ) := by
    unfold heat
    let g : Matrix ι_bath ι_bath ℂ →ₐ[ℂ] Matrix (ι_imp × ι_bath) (ι_imp × ι_bath) ℂ :=
      { toFun := fun B => (1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ B
        map_one' := Matrix.one_kronecker_one
        map_mul' := fun A B => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        map_zero' := Matrix.kronecker_zero _
        map_add' := fun A B => Matrix.kronecker_add _ A B
        commutes' := fun c => by
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul, Matrix.one_kronecker_one] }
    have hcont : Continuous g := by
      refine continuous_pi fun p => continuous_pi fun q => ?_
      change Continuous fun B : Matrix ι_bath ι_bath ℂ =>
        (1 : Matrix ι_imp ι_imp ℂ) p.1 q.1 * B p.2 q.2
      fun_prop
    have harg : (β : ℂ) • -((1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ H₂) = g ((β : ℂ) • -H₂) := by
      ext p q; simp [g, Matrix.kroneckerMap_apply]; ring
    rw [harg]
    exact map_exp_complex_qma g hcont ((β : ℂ) • -H₂)
  rw [hL, hR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Decoupled Gibbs expectation value of `H_imp ⊗ 1` cancels the bath partition function
    identically for any Hermitian impurity and bath. -/
theorem decoupled_gibbs_impurity_trace {ι_imp ι_bath : Type*}
    [Fintype ι_imp] [DecidableEq ι_imp] [Fintype ι_bath] [DecidableEq ι_bath] [Nonempty ι_bath]
    (H_imp : Matrix ι_imp ι_imp ℂ)
    (H_bath : Matrix ι_bath ι_bath ℂ) (hH_bath : H_bath.IsHermitian) (β : ℝ) :
    let H₀ := H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ) + (1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ H_bath
    (gibbs H₀ β * (H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ))).trace =
      (gibbs H_imp β * H_imp).trace := by
  intro H₀
  unfold gibbs partitionFn
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [kronecker_heat_add_qma H_imp H_bath β]
  rw [Matrix.trace_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker]
  have hZb_ne : (heat H_bath (β : ℂ)).trace ≠ 0 := by
    have hpos := partitionFn_re_pos H_bath hH_bath β
    intro hz; rw [partitionFn, hz] at hpos; simp at hpos
  rw [mul_inv]
  field_simp [hZb_ne]

/-- **Sharp General Interacting Gibbs Energy Bounds:**
    For any finite-dimensional Hermitian impurity Hamiltonian `H_imp` with `‖H_imp‖ ≤ Λ_imp`
    (`0 < Λ_imp`), any Hermitian bath `H_bath`, any Hermitian hybridization `H_hyb`, and `β > 0`,
    the normalized observable `O := ((Λ_imp⁻¹ : ℝ) : ℂ) • (H_imp ⊗ₖ 1)` is a contraction (`‖O‖ ≤ 1`)
    and the interacting thermal energy `Λ_imp * (gibbs (H₀ + H_hyb) β * O).trace.re` satisfies:
      `E₀ - 2 * β * ‖H_hyb‖ * Λ_imp ≤ Λ_imp * (gibbs (H₀ + H_hyb) β * O).trace.re`
      `≤ E₀ + Real.log (Fintype.card ι_imp : ℝ) / β + 2 * β * ‖H_hyb‖ * Λ_imp`. -/
theorem multi_orbital_qma_gibbs_bounds {ι_imp ι_bath : Type*}
    [Fintype ι_imp] [DecidableEq ι_imp] [Nonempty ι_imp]
    [Fintype ι_bath] [DecidableEq ι_bath] [Nonempty ι_bath]
    (H_imp : Matrix ι_imp ι_imp ℂ) (hH_imp : H_imp.IsHermitian)
    {Λ_imp : ℝ} (hΛ_pos : 0 < Λ_imp) (hH_imp_norm : ‖H_imp‖ ≤ Λ_imp)
    (H_bath : Matrix ι_bath ι_bath ℂ) (hH_bath : H_bath.IsHermitian)
    (H_hyb : Matrix (ι_imp × ι_bath) (ι_imp × ι_bath) ℂ) (hH_hyb : H_hyb.IsHermitian)
    {β : ℝ} (hβ_pos : 0 < β) :
    let E₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty hH_imp.eigenvalues
    let H₀ := H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ) + (1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ H_bath
    let H := H₀ + H_hyb
    let O : Matrix (ι_imp × ι_bath) (ι_imp × ι_bath) ℂ :=
      ((Λ_imp⁻¹ : ℝ) : ℂ) • (H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ))
    ‖O‖ ≤ 1 ∧
    E₀ - 2 * β * ‖H_hyb‖ * Λ_imp ≤ Λ_imp * (gibbs H β * O).trace.re ∧
    Λ_imp * (gibbs H β * O).trace.re ≤
      E₀ + Real.log (Fintype.card ι_imp : ℝ) / β + 2 * β * ‖H_hyb‖ * Λ_imp := by
  intro E₀ H₀ H O
  have hO_norm : ‖O‖ ≤ 1 := by
    simp only [O, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hΛ_pos.le)]
    calc Λ_imp⁻¹ * ‖H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ)‖
        ≤ Λ_imp⁻¹ * ‖H_imp‖ :=
          mul_le_mul_of_nonneg_left (l2_opNorm_kronecker_one_le H_imp) (inv_nonneg.mpr hΛ_pos.le)
      _ ≤ Λ_imp⁻¹ * Λ_imp := mul_le_mul_of_nonneg_left hH_imp_norm (inv_nonneg.mpr hΛ_pos.le)
      _ = 1 := inv_mul_cancel₀ hΛ_pos.ne'
  have hH₀ : H₀.IsHermitian := by
    change (H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ) +
      (1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ H_bath)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      hH_imp.eq, hH_bath.eq, Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  have hlip := gibbs_lipschitz H₀ H_hyb hH₀ hH_hyb hβ_pos.le O hO_norm
  have hre_diff :
      |(gibbs H β * O).trace.re - (gibbs H₀ β * O).trace.re| ≤ 2 * β * ‖H_hyb‖ := by
    have hsub : (gibbs H β * O).trace.re - (gibbs H₀ β * O).trace.re =
        (((gibbs H β - gibbs H₀ β) * O).trace).re := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    rw [hsub]
    exact (Complex.abs_re_le_norm _).trans hlip
  have hscale_dec : Λ_imp * (gibbs H₀ β * O).trace.re = (gibbs H_imp β * H_imp).trace.re := by
    have htr : (gibbs H₀ β * O).trace =
        ((Λ_imp⁻¹ : ℝ) : ℂ) * (gibbs H₀ β * (H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ))).trace := by
      simp only [O, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [htr, decoupled_gibbs_impurity_trace H_imp H_bath hH_bath β, Complex.re_ofReal_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hΛ_pos.ne', one_mul]
  have hpert : |Λ_imp * (gibbs H β * O).trace.re - (gibbs H_imp β * H_imp).trace.re| ≤
      2 * β * ‖H_hyb‖ * Λ_imp := by
    rw [← hscale_dec, ← mul_sub, abs_mul, _root_.abs_of_pos hΛ_pos]
    calc Λ_imp * |(gibbs H β * O).trace.re - (gibbs H₀ β * O).trace.re|
        ≤ Λ_imp * (2 * β * ‖H_hyb‖) := mul_le_mul_of_nonneg_left hre_diff hΛ_pos.le
      _ = 2 * β * ‖H_hyb‖ * Λ_imp := by ring
  have hconc := quantum_gibbs_energy_concentration H_imp hH_imp hβ_pos
  have ⟨hpert_lo, hpert_hi⟩ := abs_le.mp hpert
  exact ⟨hO_norm, by linarith [hconc.1], by linarith [hconc.2]⟩

/-- Polynomial inverse-temperature identity for `N_orb` fermionic spin-orbitals
    (Hilbert-space dimension `4 ^ N_orb`):
    `4 * Real.log (4 ^ N_orb) / Δ_prom = 8 * N_orb * Real.log 2 / Δ_prom`. -/
lemma four_pow_orbital_beta_eq (N_orb : ℕ) (Δ_prom : ℝ) :
    4 * Real.log ((4 ^ N_orb : ℕ) : ℝ) / Δ_prom =
      8 * (N_orb : ℝ) * Real.log 2 / Δ_prom := by
  have hlog : Real.log ((4 ^ N_orb : ℕ) : ℝ) = 2 * (N_orb : ℝ) * Real.log 2 := by
    have h4 : ((4 ^ N_orb : ℕ) : ℝ) = (2 : ℝ) ^ (2 * N_orb) := by
      push_cast
      rw [pow_mul]
      norm_num
    rw [h4, Real.log_pow]
    push_cast
    ring
  rw [hlog]
  ring

/-- **General Quantum Multi-Orbital Low-Temperature QMA-Hardness Promise-Gap Preservation:**
    For ANY finite-dimensional Hermitian impurity Hamiltonian `H_imp` with `‖H_imp‖ ≤ Λ_imp`
    (`0 < Λ_imp`), ANY Hermitian bath `H_bath`, ANY Hermitian hybridization `H_hyb`, and any
    promise gap `Δ_prom ≤ b - a` (`0 < Δ_prom`):
    at inverse temperature `β ≥ 4 * Real.log (Fintype.card ι_imp : ℝ) / Δ_prom` (`0 < β`)
    and weak smooth-bath coupling `‖H_hyb‖ ≤ Δ_prom / (24 * β * Λ_imp)`,
    letting `O := ((Λ_imp⁻¹ : ℝ) : ℂ) • (H_imp ⊗ₖ 1)` (`‖O‖ ≤ 1`), ANY additive `Δ_prom / 12`
    estimate `E_est` of `Λ_imp * (gibbs H β * O).trace.re` (equivalently estimating the
    contraction expectation `(gibbs H β * O).trace.re` to error `Δ_prom / (12 * Λ_imp)`)
    unconditionally separates YES (`E₀ ≤ a`) from NO (`b ≤ E₀`) strictly across `(a + b) / 2`
    with margin `≥ (5 / 12) * Δ_prom` between the YES upper bound and NO lower bound. -/
theorem multi_orbital_qma_gibbs_promise_preservation {ι_imp ι_bath : Type*}
    [Fintype ι_imp] [DecidableEq ι_imp] [Nonempty ι_imp]
    [Fintype ι_bath] [DecidableEq ι_bath] [Nonempty ι_bath]
    (H_imp : Matrix ι_imp ι_imp ℂ) (hH_imp : H_imp.IsHermitian)
    {Λ_imp a b Δ_prom β : ℝ}
    (hΛ_pos : 0 < Λ_imp) (hH_imp_norm : ‖H_imp‖ ≤ Λ_imp)
    (H_bath : Matrix ι_bath ι_bath ℂ) (hH_bath : H_bath.IsHermitian)
    (H_hyb : Matrix (ι_imp × ι_bath) (ι_imp × ι_bath) ℂ) (hH_hyb : H_hyb.IsHermitian)
    (hΔ_pos : 0 < Δ_prom) (hgap : Δ_prom ≤ b - a)
    (hβ_pos : 0 < β) (hβ_ge : 4 * Real.log (Fintype.card ι_imp : ℝ) / Δ_prom ≤ β)
    (hhyb : ‖H_hyb‖ ≤ Δ_prom / (24 * β * Λ_imp))
    (E_est : ℝ)
    (hE_est :
      let H₀ := H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ) + (1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ H_bath
      let O : Matrix (ι_imp × ι_bath) (ι_imp × ι_bath) ℂ :=
        ((Λ_imp⁻¹ : ℝ) : ℂ) • (H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ))
      |E_est - Λ_imp * (gibbs (H₀ + H_hyb) β * O).trace.re| ≤ Δ_prom / 12) :
    let E₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty hH_imp.eigenvalues
    let O : Matrix (ι_imp × ι_bath) (ι_imp × ι_bath) ℂ :=
      ((Λ_imp⁻¹ : ℝ) : ℂ) • (H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ))
    ‖O‖ ≤ 1 ∧
    (E₀ ≤ a → E_est ≤ a + (5 / 12) * Δ_prom ∧ E_est < (a + b) / 2) ∧
    (b ≤ E₀ → b - (1 / 6) * Δ_prom ≤ E_est ∧ (a + b) / 2 < E_est) ∧
    (a + (5 / 12) * Δ_prom) + (5 / 12) * Δ_prom ≤ b - (1 / 6) * Δ_prom := by
  intro E₀ O
  have hb := multi_orbital_qma_gibbs_bounds H_imp hH_imp hΛ_pos hH_imp_norm
    H_bath hH_bath H_hyb hH_hyb hβ_pos
  have hth : Real.log (Fintype.card ι_imp : ℝ) / β ≤ Δ_prom / 4 := by
    rw [div_le_iff₀ hΔ_pos] at hβ_ge
    rw [div_le_div_iff₀ hβ_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hhyb_err : 2 * β * ‖H_hyb‖ * Λ_imp ≤ Δ_prom / 12 := by
    have hden_pos : 0 < 24 * β * Λ_imp := by positivity
    rw [le_div_iff₀ hden_pos] at hhyb
    linarith
  have ⟨hest_lo, hest_hi⟩ := abs_le.mp hE_est
  refine ⟨hb.1, ?_, ?_, by linarith⟩
  · intro hYES
    refine ⟨by linarith [hb.2.2], by linarith [hb.2.2]⟩
  · intro hNO
    refine ⟨by linarith [hb.2.1], by linarith [hb.2.1]⟩

/-- Variant of `multi_orbital_qma_gibbs_promise_preservation` tolerating additive estimator error
    `Δ_prom / 6` at `β ≥ 6 * Real.log (Fintype.card ι_imp : ℝ) / Δ_prom` and
    `‖H_hyb‖ ≤ Δ_prom / (24 * β * Λ_imp)`, separating YES (`≤ a + (5/12) Δ_prom < (a + b)/2`)
    from NO (`≥ b - (1/4) Δ_prom > (a + b)/2`) with strict gap `≥ (1 / 3) * Δ_prom`. -/
theorem multi_orbital_qma_gibbs_promise_preservation_sixth {ι_imp ι_bath : Type*}
    [Fintype ι_imp] [DecidableEq ι_imp] [Nonempty ι_imp]
    [Fintype ι_bath] [DecidableEq ι_bath] [Nonempty ι_bath]
    (H_imp : Matrix ι_imp ι_imp ℂ) (hH_imp : H_imp.IsHermitian)
    {Λ_imp a b Δ_prom β : ℝ}
    (hΛ_pos : 0 < Λ_imp) (hH_imp_norm : ‖H_imp‖ ≤ Λ_imp)
    (H_bath : Matrix ι_bath ι_bath ℂ) (hH_bath : H_bath.IsHermitian)
    (H_hyb : Matrix (ι_imp × ι_bath) (ι_imp × ι_bath) ℂ) (hH_hyb : H_hyb.IsHermitian)
    (hΔ_pos : 0 < Δ_prom) (hgap : Δ_prom ≤ b - a)
    (hβ_pos : 0 < β) (hβ_ge : 6 * Real.log (Fintype.card ι_imp : ℝ) / Δ_prom ≤ β)
    (hhyb : ‖H_hyb‖ ≤ Δ_prom / (24 * β * Λ_imp))
    (E_est : ℝ)
    (hE_est :
      let H₀ := H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ) + (1 : Matrix ι_imp ι_imp ℂ) ⊗ₖ H_bath
      let O : Matrix (ι_imp × ι_bath) (ι_imp × ι_bath) ℂ :=
        ((Λ_imp⁻¹ : ℝ) : ℂ) • (H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ))
      |E_est - Λ_imp * (gibbs (H₀ + H_hyb) β * O).trace.re| ≤ Δ_prom / 6) :
    let E₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty hH_imp.eigenvalues
    let O : Matrix (ι_imp × ι_bath) (ι_imp × ι_bath) ℂ :=
      ((Λ_imp⁻¹ : ℝ) : ℂ) • (H_imp ⊗ₖ (1 : Matrix ι_bath ι_bath ℂ))
    ‖O‖ ≤ 1 ∧
    (E₀ ≤ a → E_est ≤ a + (5 / 12) * Δ_prom ∧ E_est < (a + b) / 2) ∧
    (b ≤ E₀ → b - (1 / 4) * Δ_prom ≤ E_est ∧ (a + b) / 2 < E_est) ∧
    (a + (5 / 12) * Δ_prom) + (1 / 3) * Δ_prom ≤ b - (1 / 4) * Δ_prom := by
  intro E₀ O
  have hb := multi_orbital_qma_gibbs_bounds H_imp hH_imp hΛ_pos hH_imp_norm
    H_bath hH_bath H_hyb hH_hyb hβ_pos
  have hth : Real.log (Fintype.card ι_imp : ℝ) / β ≤ Δ_prom / 6 := by
    rw [div_le_iff₀ hΔ_pos] at hβ_ge
    rw [div_le_div_iff₀ hβ_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  have hhyb_err : 2 * β * ‖H_hyb‖ * Λ_imp ≤ Δ_prom / 12 := by
    have hden_pos : 0 < 24 * β * Λ_imp := by positivity
    rw [le_div_iff₀ hden_pos] at hhyb
    linarith
  have ⟨hest_lo, hest_hi⟩ := abs_le.mp hE_est
  refine ⟨hb.1, ?_, ?_, by linarith⟩
  · intro hYES
    refine ⟨by linarith [hb.2.2], by linarith [hb.2.2]⟩
  · intro hNO
    refine ⟨by linarith [hb.2.1], by linarith [hb.2.1]⟩

end MultiOrbitalQMA

/-! ## Section 3: Concrete Non-Diagonal Hermitian Witness (`multi_orbital_qma_witness`) -/

section Witness

/-- Concrete non-diagonal `2 × 2` Pauli-X impurity Hamiltonian `!![0, 1; 1, 0]`. -/
def qmaPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]

/-- Concrete `2 × 2` Pauli-Z bath Hamiltonian `!![1, 0; 0, -1]`. -/
def qmaPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]

lemma qmaPauliX_isHermitian : qmaPauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmaPauliX]

lemma qmaPauliZ_isHermitian : qmaPauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmaPauliZ]

private lemma l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℂ)
    simp only [Matrix.conjTranspose_one, Matrix.mul_one] at h
    nlinarith [norm_nonneg (1 : Matrix ι ι ℂ)]
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA] at h2
  nlinarith [norm_nonneg A]

lemma qmaPauliX_norm_le_one : ‖qmaPauliX‖ ≤ 1 := by
  apply l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmaPauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every eigenvalue of a Hermitian matrix satisfies `|λ_i| ≤ ‖H‖`. -/
lemma abs_eigenvalue_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (i : ι) :
    |hH.eigenvalues i| ≤ ‖H‖ := by
  let u : EuclideanSpace ℂ ι := hH.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have heig : H *ᵥ u.ofLp = (hH.eigenvalues i : ℂ) • u.ofLp := by
    simpa [u, Complex.real_smul] using hH.mulVec_eigenvectorBasis i
  have hmul : ‖WithLp.toLp 2 (H *ᵥ u.ofLp)‖ ≤ ‖H‖ * ‖u‖ := Matrix.l2_opNorm_mulVec H u
  have hEq : WithLp.toLp 2 (H *ᵥ u.ofLp) = (hH.eigenvalues i : ℂ) • u := by
    ext j
    exact congrFun heig j
  rw [hEq, norm_smul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one, mul_one] at hmul
  exact hmul

/-- Rayleigh-Ritz lower bound: for any vector `v : EuclideanSpace ℂ ι`,
    `E₀ * ‖v‖^2 ≤ Re ⟪v, H v⟫`. -/
lemma min_eigenvalue_mul_norm_sq_le_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (v : EuclideanSpace ℂ ι) :
    (Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues) * ‖v‖ ^ 2 ≤
      (inner ℂ v (WithLp.toLp 2 (H *ᵥ v.ofLp))).re := by
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  let E₀ := Finset.univ.inf' Finset.univ_nonempty ev
  have hv_expand : v = ∑ i : ι, inner ℂ (b i) v • b i := (b.sum_repr' v).symm
  have hHv : WithLp.toLp 2 (H *ᵥ v.ofLp) = ∑ i : ι, (inner ℂ (b i) v * (ev i : ℂ)) • b i := by
    have hlin : WithLp.toLp 2 (H *ᵥ v.ofLp) =
        ∑ i : ι, inner ℂ (b i) v • WithLp.toLp 2 (H *ᵥ (b i).ofLp) := by
      conv_lhs => rw [hv_expand]
      ext j
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
        Finset.sum_apply, Pi.smul_apply]
    rw [hlin]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heig : WithLp.toLp 2 (H *ᵥ (b i).ofLp) = (ev i : ℂ) • b i := by
      ext j
      simpa [b, ev, Complex.real_smul] using congrFun (hH.mulVec_eigenvectorBasis i) j
    rw [heig, smul_smul]
  have hinner : inner ℂ v (WithLp.toLp 2 (H *ᵥ v.ofLp)) =
      ∑ i : ι, (ev i : ℂ) * (star (inner ℂ (b i) v) * inner ℂ (b i) v) := by
    rw [hHv, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, ← inner_conj_symm v (b i)]
    simp only [Complex.star_def]
    ring
  have hre_rayleigh : (inner ℂ v (WithLp.toLp 2 (H *ᵥ v.ofLp))).re =
      ∑ i : ι, ev i * ‖inner ℂ (b i) v‖ ^ 2 := by
    rw [hinner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul]
    have hnormsq : (star (inner ℂ (b i) v) * inner ℂ (b i) v).re = ‖inner ℂ (b i) v‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    rw [hnormsq]
  have hnorm_sq : ‖v‖ ^ 2 = ∑ i : ι, ‖inner ℂ (b i) v‖ ^ 2 :=
    (b.sum_sq_norm_inner_right v).symm
  rw [hre_rayleigh, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le ev (Finset.mem_univ i)) (sq_nonneg _)

/-- Exact ground-state eigenvalue of the non-diagonal Pauli-X impurity is `-1`. -/
lemma qmaPauliX_min_eigenvalue :
    Finset.univ.inf' Finset.univ_nonempty qmaPauliX_isHermitian.eigenvalues = -1 := by
  let E₀ := Finset.univ.inf' Finset.univ_nonempty qmaPauliX_isHermitian.eigenvalues
  have hge : -1 ≤ E₀ := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      qmaPauliX_isHermitian.eigenvalues
    have habs := (abs_eigenvalue_le_l2_opNorm qmaPauliX qmaPauliX_isHermitian i₀).trans qmaPauliX_norm_le_one
    have hlo := (abs_le.mp habs).1
    linarith
  have hle : E₀ ≤ -1 := by
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), -1]
    have hray := min_eigenvalue_mul_norm_sq_le_rayleigh qmaPauliX qmaPauliX_isHermitian v
    have hv_norm : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [v]
    have hv_inner : (inner ℂ v (WithLp.toLp 2 (qmaPauliX *ᵥ v.ofLp))).re = -2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [v, qmaPauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hv_norm, hv_inner] at hray
    linarith
  exact le_antisymm hle hge

/-- **Concrete Non-Diagonal Hermitian Witness (`multi_orbital_qma_witness`):**
    Zero-hypothesis witness instantiating `multi_orbital_qma_gibbs_promise_preservation` on the
    non-diagonal `2 × 2` Pauli-X impurity (`E₀ = -1`, `Λ_imp = 1`) coupled to a `2 × 2` Pauli-Z
    bath via the nonzero Hermitian hybridization `H_hyb = (1 / 100) • (X ⊗ Z)` at `β = 4`.
    Certifies non-diagonality, nonzero coupling, exact minimum eigenvalue `E₀ = -1`, contraction
    bound `‖O‖ ≤ 1`, and strict midpoint separation for both YES (`a = -1, b = 0`) and NO
    (`a = -2, b = -1`) promise instances. -/
theorem multi_orbital_qma_witness :
    let H_imp : Matrix (Fin 2) (Fin 2) ℂ := qmaPauliX
    let H_bath : Matrix (Fin 2) (Fin 2) ℂ := qmaPauliZ
    let H_hyb : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      ((1 / 100 : ℝ) : ℂ) • (qmaPauliX ⊗ₖ qmaPauliZ)
    let H₀ := H_imp ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ H_bath
    let H := H₀ + H_hyb
    let O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      H_imp ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let β : ℝ := 4
    H_imp 0 1 ≠ 0 ∧
    H_hyb (0, 0) (1, 0) ≠ 0 ∧
    Finset.univ.inf' Finset.univ_nonempty qmaPauliX_isHermitian.eigenvalues = -1 ∧
    ‖O‖ ≤ 1 ∧
    (∀ E_est : ℝ, |E_est - (gibbs H β * O).trace.re| ≤ 1 / 12 →
      -- YES promise instance (`a = -1, b = 0, Δ_prom = 1`): strictly below midpoint `-1/2`
      (E_est ≤ -7 / 12 ∧ E_est < (-1 + 0) / 2) ∧
      -- NO promise instance (`a = -2, b = -1, Δ_prom = 1`): strictly above midpoint `-3/2`
      (-7 / 6 ≤ E_est ∧ (-2 + -1) / 2 < E_est)) := by
  intro H_imp H_bath H_hyb H₀ H O β
  have hH_hyb : H_hyb.IsHermitian := by
    show (((1 / 100 : ℝ) : ℂ) • (qmaPauliX ⊗ₖ qmaPauliZ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, qmaPauliX_isHermitian.eq,
      qmaPauliZ_isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have hXZ_norm : ‖qmaPauliX ⊗ₖ qmaPauliZ‖ ≤ 1 := by
    apply l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have hXX : qmaPauliXᴴ * qmaPauliX = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qmaPauliX, Matrix.mul_apply, Fin.sum_univ_two]
    have hZZ : qmaPauliZᴴ * qmaPauliZ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qmaPauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hXX, hZZ, Matrix.one_kronecker_one]
  have hhyb_norm : ‖H_hyb‖ ≤ (1 : ℝ) / (24 * β * 1) := by
    have h1 : ‖H_hyb‖ ≤ 1 / 100 := by
      simp only [H_hyb, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
      calc (1 / 100 : ℝ) * ‖qmaPauliX ⊗ₖ qmaPauliZ‖ ≤ (1 / 100 : ℝ) * 1 := by gcongr
        _ = 1 / 100 := by ring
    have h2 : (1 / 100 : ℝ) ≤ 1 / (24 * β * 1) := by norm_num [β]
    exact h1.trans h2
  have hβ_ge : 4 * Real.log (Fintype.card (Fin 2) : ℝ) / 1 ≤ β := by
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    simp only [Fintype.card_fin, Nat.cast_ofNat, div_one, β]
    linarith
  have hO_eq : (((1 : ℝ)⁻¹ : ℝ) : ℂ) • (H_imp ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = O := by
    simp [O]
  have hX01 : H_imp 0 1 ≠ 0 := by simp [H_imp, qmaPauliX]
  have hW01 : H_hyb (0, 0) (1, 0) ≠ 0 := by
    simp [H_hyb, Matrix.kroneckerMap_apply, qmaPauliX, qmaPauliZ]
  have hE0 : Finset.univ.inf' Finset.univ_nonempty qmaPauliX_isHermitian.eigenvalues = -1 :=
    qmaPauliX_min_eigenvalue
  have hO_norm : ‖O‖ ≤ 1 := (l2_opNorm_kronecker_one_le H_imp).trans qmaPauliX_norm_le_one
  refine ⟨hX01, hW01, hE0, hO_norm, fun E_est hEst => ?_⟩
  have hEst' : |E_est - 1 * (gibbs (H₀ + H_hyb) β *
      ((((1 : ℝ)⁻¹ : ℝ) : ℂ) • (H_imp ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))).trace.re| ≤ 1 / 12 := by
    simpa [hO_eq, H] using hEst
  have hYES_thm := multi_orbital_qma_gibbs_promise_preservation
    H_imp qmaPauliX_isHermitian (Λ_imp := 1) (a := -1) (b := 0) (Δ_prom := 1) (β := β)
    zero_lt_one qmaPauliX_norm_le_one H_bath qmaPauliZ_isHermitian H_hyb hH_hyb
    zero_lt_one (by norm_num) (by norm_num [β]) hβ_ge hhyb_norm E_est hEst'
  have hNO_thm := multi_orbital_qma_gibbs_promise_preservation
    H_imp qmaPauliX_isHermitian (Λ_imp := 1) (a := -2) (b := -1) (Δ_prom := 1) (β := β)
    zero_lt_one qmaPauliX_norm_le_one H_bath qmaPauliZ_isHermitian H_hyb hH_hyb
    zero_lt_one (by norm_num) (by norm_num [β]) hβ_ge hhyb_norm E_est hEst'
  have hY := hYES_thm.2.1 (by linarith [hE0])
  have hN := hNO_thm.2.2.1 (by linarith [hE0])
  refine ⟨⟨by linarith [hY.1], hY.2⟩, ⟨by linarith [hN.1], hN.2⟩⟩

end Witness

end ImpurityComplexity
