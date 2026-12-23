import ImpurityComplexity.TheoremEightCompilationAndBareLink
import ImpurityComplexity.LorentzianStability
import ImpurityComplexity.KrawtchoukSidon
import ImpurityComplexity.BQPHardness
import ImpurityComplexity.HardnessEndToEnd

/-!
# Bosonic Equilibrium Exponential Quantum Speedup (Bosonic Theorem 8)

This module formalizes $\mathsf{BQP}$-hardness of the strictly time-independent equilibrium
single-particle greater Green's function
`G^>_{out,in}(T) = Tr(ρ_β(H_bos) e^{i H_bos T} d_out e^{-i H_bos T} d_in†)`
for a **fixed 12-mode Kerr-stabilized 3-wave-mixing bosonic impurity** coupled linearly to a
strictly positive-frequency discrete (or `1/poly(L)`-width Lorentzian) bosonic bath at
inverse temperature `β = poly(L)`:

1. **Part 1 — Strictly Positive Bosonic Energies & Kerr Stabilization**:
   - `boson_kerr_bounded_below`: Multi-mode bosonic Fock-occupation lower bound for
     `H_quad + H_Kerr + g * H_gate_bos` with strictly positive mode energies `ω_p ≥ Δ_det > 0`
     and quartic Kerr stabilizer `kerrEnergy χ n = χ * ∑ α, (n α * (n α - 1))^2` vanishing on
     `|0⟩` and on the entire single-occupancy-per-mode computational sector.
   - `boson_vacuum_exact_ground_state`: Operator-level positivity `H_bos.PosSemidef`, exact
     vacuum ground state `H_bos *ᵥ |0⟩ = 0`, and strict spectral gap `≥ Δ_det / 2`.
   - `exists_boson_positive_energies`: Constructive strictly positive polynomial integer energy
     assignment for all qubit, detour, main-clock, detour-clock, and localized bosonic modes.

2. **Part 2 — Bosonic Commuting Operators & Fixed 12-Mode Circuit-QED Impurity**:
   - `bosonAnnih`: Exact hard-core bosonic annihilation operator on `Fin N → Bool` with zero
     Jordan–Wigner signs and exact bosonic commutativity `[a_p, a_q] = 0`, `[a_p, a_q†] = 0` (`p ≠ q`).
   - `fixedBosonImpurity12`: Fixed 12-mode bosonic impurity interaction `H_bulk_bos + H_end_bos`,
     with `fixedBosonImpurity12_isHermitian`, `fixedBosonImpurity12_annihilates_vacuum`, and
     explicit row/column `ℓ¹` sparsity bound `fixedBosonImpurity12_row_col_l1`.

3. **Part 3 — Exact 3-Stage Krawtchouk Trajectory & Single-Particle Green's Function Readout**:
   - Constructive compiler `compileBosonCircuit` from arbitrary universal circuits
     `V : List (UnivGate n)` over `{H, T, T†, CZ}` into a balanced odd-length 3-step-distinct
     `ValidBosonCircuit` with strictly positive energies and polynomial Krawtchouk scale.
   - `boson_three_stage_krawtchouk_readout` and `theorem_boson_equilibrium_bqp_universal`:
     End-to-end RWA + Gibbs + Krawtchouk PST assembly for `G^>_{out,in}(T)` yielding the
     `±7/30` BQP decision separation with explicit polynomial bounds on `ω_p`, `β`, `1/g`, `T`.

4. **Part 4 — Continuous Lorentzian Bosonic Bath Extension (`boson_lorentzian_bqp_extension`)**:
   - Strictly positive continuous Lorentzian bosonic spectral density
     `J_γ(ω) = ∑_p V_p^2 γ / ((ω - ω_p)^2 + γ^2)` with `γ = 1 / poly(L)`, kernel error bound,
     exponential stability `exp(2 L_C^2 δC) - 1 ≤ 4 L_C^2 δC`, and `±7/30` BQP gap preservation.

5. **Part 5 — Concrete Nonvacuous Witness (`theorem_boson_equilibrium_bqp_witness`)**:
   - Zero-hypothesis witness instantiating `witnessCircuit` (all 4 gates `H, T, T†, CZ`) with
     strictly positive bosonic energies and verified `r ≤ -(7 / 30)`.
-/

namespace ImpurityComplexity.BosonEquilibrium

open Complex Matrix BigOperators ImpurityComplexity
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-! ## Part 1: Bosonic Kerr Stabilization & Unique Vacuum Ground State -/

section KerrStabilization

/-- Noninteracting multi-mode bosonic quadratic energy `∑ p, ω p * n p` on arbitrary
    unbounded bosonic Fock occupations `n : Fin N → ℕ`. -/
def quadEnergy {N : ℕ} (ω : Fin N → ℝ) (n : Fin N → ℕ) : ℝ :=
  ∑ p : Fin N, ω p * (n p : ℝ)

/-- Quartic on-site Kerr stabilizer `χ * ∑ α, (n α * (n α - 1))^2` on `m` bosonic impurity modes.
    Vanishes identically on the vacuum `n = 0` and on the entire single-occupancy-per-mode
    subspace `∀ α, n α ≤ 1`, while growing quartically (`≥ χ * M^4 / 4`) on any multiply
    occupied impurity mode `M ≥ 2`. -/
def kerrEnergy {m : ℕ} (χ : ℝ) (n : Fin m → ℕ) : ℝ :=
  χ * ∑ α : Fin m, ((n α : ℝ) * ((n α : ℝ) - 1)) ^ 2

/-- Total occupation number `∑ α, n α` of a mode register. -/
def totalOcc {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  ∑ α : Fin m, n α

lemma quadEnergy_zero {N : ℕ} (ω : Fin N → ℝ) :
    quadEnergy ω (fun _ => 0) = 0 := by
  simp [quadEnergy]

lemma kerrEnergy_zero {m : ℕ} (χ : ℝ) :
    kerrEnergy χ (fun _ : Fin m => 0) = 0 := by
  simp [kerrEnergy]

lemma kerrEnergy_vanishes_hardcore {m : ℕ} (χ : ℝ) (n : Fin m → ℕ)
    (hhc : ∀ α : Fin m, n α ≤ 1) :
    kerrEnergy χ n = 0 := by
  unfold kerrEnergy
  have hsum : ∑ α : Fin m, ((n α : ℝ) * ((n α : ℝ) - 1)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have hle := hhc α
    interval_cases h : n α <;> simp
  rw [hsum, mul_zero]

lemma kerrEnergy_nonneg {m : ℕ} {χ : ℝ} (hχ : 0 ≤ χ) (n : Fin m → ℕ) :
    0 ≤ kerrEnergy χ n := by
  unfold kerrEnergy
  exact mul_nonneg hχ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma quadEnergy_ge_of_ne_zero {N : ℕ} {ω : Fin N → ℝ} {Δ_det : ℝ}
    (hΔ : 0 ≤ Δ_det) (hω : ∀ p : Fin N, Δ_det ≤ ω p)
    {n : Fin N → ℕ} (hne : n ≠ fun _ => 0) :
    Δ_det ≤ quadEnergy ω n := by
  have hex : ∃ p : Fin N, 0 < n p := by
    by_contra hall
    push Not at hall
    apply hne
    funext p
    exact Nat.eq_zero_of_le_zero (hall p)
  obtain ⟨p₀, hp₀⟩ := hex
  have h1 : (1 : ℝ) ≤ (n p₀ : ℝ) := by exact_mod_cast hp₀
  have hterm : Δ_det ≤ ω p₀ * (n p₀ : ℝ) := by
    have hωp := hω p₀
    nlinarith
  have hnn : ∀ p : Fin N, 0 ≤ ω p * (n p : ℝ) := fun p =>
    mul_nonneg (le_trans hΔ (hω p)) (Nat.cast_nonneg _)
  exact le_trans hterm (Finset.single_le_sum (fun p _ => hnn p) (Finset.mem_univ p₀))

/-- **Part 1a — Bosonic Kerr Stabilization Bound (`boson_kerr_bounded_below`):**
    For any `N`-mode bosonic system with strictly positive energies `ω p ≥ Δ_det > 0`,
    any `m`-mode impurity subset `impIdx : Fin m → Fin N`, any cubic/3-body interaction
    growth bound `C_g * |g| * (N_imp + 1)^3` with `C_g * |g| * (m + 1)^3 ≤ Δ_det / 2`,
    and Kerr strength `χ ≥ Δ_det`:
    1. `quadEnergy ω 0 = 0` and `kerrEnergy χ 0 = 0`,
    2. `kerrEnergy χ` vanishes identically on every single-occupancy configuration `∀ α, n α ≤ 1`,
    3. For every nonzero bosonic Fock occupation `n : Fin N → ℕ`,
       `Δ_det / 2 ≤ quadEnergy ω n + kerrEnergy χ (n ∘ impIdx) - C_g * |g| * (N_imp + 1)^3`,
       so the full unbounded bosonic Hamiltonian is strictly bounded below with gap `≥ Δ_det / 2`
       above the vacuum energy `0`! -/
theorem boson_kerr_bounded_below {N m : ℕ} (ω : Fin N → ℝ) (impIdx : Fin m → Fin N)
    {Δ_det χ C_g g : ℝ} (hΔ : 0 < Δ_det) (hω : ∀ p : Fin N, Δ_det ≤ ω p)
    (hχ : Δ_det ≤ χ) (hCg : 0 ≤ C_g)
    (hg_small : C_g * |g| * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ Δ_det / 2) :
    quadEnergy ω (fun _ => 0) = 0 ∧
    kerrEnergy χ (fun _ : Fin m => 0) = 0 ∧
    (∀ n_imp : Fin m → ℕ, (∀ α, n_imp α ≤ 1) → kerrEnergy χ n_imp = 0) ∧
    (∀ n : Fin N → ℕ, n ≠ (fun _ => 0) →
      Δ_det / 2 ≤
        quadEnergy ω n + kerrEnergy χ (fun α => n (impIdx α)) -
          C_g * |g| * ((totalOcc (fun α => n (impIdx α)) : ℝ) + 1) ^ 3) := by
  refine ⟨quadEnergy_zero ω, kerrEnergy_zero χ, fun n_imp hhc => kerrEnergy_vanishes_hardcore χ n_imp hhc, ?_⟩
  intro n hne
  have hquad : Δ_det ≤ quadEnergy ω n := quadEnergy_ge_of_ne_zero (le_of_lt hΔ) hω hne
  set n_imp : Fin m → ℕ := fun α => n (impIdx α)
  by_cases hhc : ∀ α : Fin m, n_imp α ≤ 1
  · have hk0 : kerrEnergy χ n_imp = 0 := kerrEnergy_vanishes_hardcore χ n_imp hhc
    have hocc_le : totalOcc n_imp ≤ m := by
      unfold totalOcc
      calc ∑ α : Fin m, n_imp α ≤ ∑ _α : Fin m, 1 := Finset.sum_le_sum fun α _ => hhc α
        _ = m := by simp
    have hocc_r : (totalOcc n_imp : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right hocc_le 1
    have hpow : ((totalOcc n_imp : ℝ) + 1) ^ 3 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hocc_r 3
    have hint : C_g * |g| * ((totalOcc n_imp : ℝ) + 1) ^ 3 ≤ Δ_det / 2 :=
      le_trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCg (abs_nonneg g))) hg_small
    linarith
  · push Not at hhc
    obtain ⟨α₀, hα₀⟩ := hhc
    have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨α₀, Finset.mem_univ α₀⟩
    obtain ⟨α_max, _, hmax⟩ := Finset.exists_max_image Finset.univ n_imp hm_ne
    set M : ℕ := n_imp α_max
    have hM2 : 2 ≤ M := le_trans (Nat.succ_le_of_lt hα₀) (hmax α₀ (Finset.mem_univ α₀))
    have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hocc_le : totalOcc n_imp ≤ m * M := by
      unfold totalOcc
      calc ∑ α : Fin m, n_imp α ≤ ∑ _α : Fin m, M := Finset.sum_le_sum fun α _ => hmax α (Finset.mem_univ α)
        _ = m * M := by simp
    have hocc1 : (totalOcc n_imp : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) * (M : ℝ) := by
      have h1 : (totalOcc n_imp : ℝ) ≤ (m : ℝ) * (M : ℝ) := by exact_mod_cast hocc_le
      push_cast; nlinarith
    have hpow : ((totalOcc n_imp : ℝ) + 1) ^ 3 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * (M : ℝ) ^ 3 := by
      calc ((totalOcc n_imp : ℝ) + 1) ^ 3
          ≤ (((m + 1 : ℕ) : ℝ) * (M : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hocc1 3
        _ = ((m + 1 : ℕ) : ℝ) ^ 3 * (M : ℝ) ^ 3 := mul_pow _ _ 3
    have hint : C_g * |g| * ((totalOcc n_imp : ℝ) + 1) ^ 3 ≤ (Δ_det / 2) * (M : ℝ) ^ 3 := by
      calc C_g * |g| * ((totalOcc n_imp : ℝ) + 1) ^ 3
          ≤ C_g * |g| * (((m + 1 : ℕ) : ℝ) ^ 3 * (M : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hCg (abs_nonneg g))
        _ = (C_g * |g| * ((m + 1 : ℕ) : ℝ) ^ 3) * (M : ℝ) ^ 3 := by ring
        _ ≤ (Δ_det / 2) * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hg_small (by positivity)
    have hterm_ge : (M : ℝ) ^ 3 / 2 ≤ ((M : ℝ) * ((M : ℝ) - 1)) ^ 2 := by
      have h1 : (M : ℝ) / 2 ≤ (M : ℝ) - 1 := by linarith
      have h2 : (M : ℝ) ^ 2 / 2 ≤ (M : ℝ) * ((M : ℝ) - 1) := by nlinarith
      have h3 : ((M : ℝ) ^ 2 / 2) ^ 2 ≤ ((M : ℝ) * ((M : ℝ) - 1)) ^ 2 := by nlinarith
      have h4 : (M : ℝ) ^ 3 / 2 ≤ ((M : ℝ) ^ 2 / 2) ^ 2 := by
        have : ((M : ℝ) ^ 2 / 2) ^ 2 - (M : ℝ) ^ 3 / 2 = (M : ℝ) ^ 3 * ((M : ℝ) - 2) / 4 := by ring
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (M : ℝ)) 3]
      linarith
    have hkerr_ge : (Δ_det / 2) * (M : ℝ) ^ 3 ≤ kerrEnergy χ n_imp := by
      unfold kerrEnergy
      have hsingle : ((M : ℝ) * ((M : ℝ) - 1)) ^ 2 ≤
          ∑ α : Fin m, ((n_imp α : ℝ) * ((n_imp α : ℝ) - 1)) ^ 2 :=
        Finset.single_le_sum (f := fun α : Fin m => ((n_imp α : ℝ) * ((n_imp α : ℝ) - 1)) ^ 2)
          (fun α _ => sq_nonneg _) (Finset.mem_univ α_max)
      have hge1 : Δ_det * ((M : ℝ) ^ 3 / 2) ≤ χ * ((M : ℝ) * ((M : ℝ) - 1)) ^ 2 :=
        mul_le_mul hχ hterm_ge (by positivity) (le_trans (le_of_lt hΔ) hχ)
      have hge2 : χ * ((M : ℝ) * ((M : ℝ) - 1)) ^ 2 ≤
          χ * ∑ α : Fin m, ((n_imp α : ℝ) * ((n_imp α : ℝ) - 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsingle (le_trans (le_of_lt hΔ) hχ)
      linarith
    linarith

/-- **Part 1b — Operator-Level Bosonic Vacuum Ground State & Spectral Gap (`boson_vacuum_exact_ground_state`):**
    On any finite Fock Hilbert space indexed by `ι` with vacuum index `i₀`, if `H₀ = diagonal E`
    satisfies `E i₀ = 0` and `∀ i ≠ i₀, Δ_det ≤ E i` (`Δ_det > 0`), and `W` is Hermitian with
    `W *ᵥ |e_{i₀}⟩ = 0` and `‖W‖ ≤ Δ_det / 2`, then `H = H₀ + W` satisfies:
    1. `H.IsHermitian`,
    2. `H *ᵥ |e_{i₀}⟩ = 0` (exact zero-energy vacuum eigenstate),
    3. `H.PosSemidef` (`H ⪰ 0`, strictly nonnegative everywhere),
    4. `∀ ψ : EuclideanSpace ℂ ι, ψ i₀ = 0 → (Δ_det / 2) * ‖ψ‖^2 ≤ (inner ℂ ψ (H ψ)).re`
       (strict spectral gap `≥ Δ_det / 2`, so `|e_{i₀}⟩` is the unique ground state!). -/
theorem boson_vacuum_exact_ground_state {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (i₀ : ι) {Δ_det : ℝ} (hΔ : 0 < Δ_det)
    (hE0 : E i₀ = 0) (hgap : ∀ i : ι, i ≠ i₀ → Δ_det ≤ E i)
    (W : Matrix ι ι ℂ) (hW : W.IsHermitian)
    (hW_vac : W *ᵥ (fockBasisVec i₀).ofLp = 0)
    (hW_norm : ‖W‖ ≤ Δ_det / 2) :
    let H₀ : Matrix ι ι ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let H := H₀ + W
    H.IsHermitian ∧
    H *ᵥ (fockBasisVec i₀).ofLp = 0 ∧
    H.PosSemidef ∧
    (∀ ψ : EuclideanSpace ℂ ι, ψ i₀ = 0 →
      (Δ_det / 2) * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H ψ)).re) := by
  intro H₀ H
  have hH₀_herm : H₀.IsHermitian := by
    simp [H₀, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  have hH_herm : H.IsHermitian := hH₀_herm.add hW
  have hH_vac : H *ᵥ (fockBasisVec i₀).ofLp = 0 := by
    simp only [H, Matrix.add_mulVec, hW_vac, add_zero]
    rw [diagonal_mulVec_fockBasisVec E i₀, hE0, Complex.ofReal_zero, zero_smul]
  -- Core gap inequality on the orthogonal complement `{ψ | ψ i₀ = 0}`
  have hperp_gap : ∀ ψ : EuclideanSpace ℂ ι, ψ i₀ = 0 →
      (Δ_det / 2) * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H ψ)).re := by
    intro ψ hψ0
    have hsplit : (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H ψ)).re =
        (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H₀ ψ)).re +
        (@inner ℂ _ _ ψ (Matrix.toEuclideanLin W ψ)).re := by
      have hlin : Matrix.toEuclideanLin H ψ =
          Matrix.toEuclideanLin H₀ ψ + Matrix.toEuclideanLin W ψ := by
        ext i; change ((H₀ + W) *ᵥ ψ.ofLp) i = (H₀ *ᵥ ψ.ofLp) i + (W *ᵥ ψ.ofLp) i
        rw [Matrix.add_mulVec, Pi.add_apply]
      rw [hlin, inner_add_right, Complex.add_re]
    rw [hsplit]
    have hH0_re : Δ_det * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H₀ ψ)).re := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum,
          EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      change Δ_det * ‖ψ i‖ ^ 2 ≤ ((H₀ *ᵥ ψ.ofLp) i * star (ψ i)).re
      rw [Matrix.mulVec_diagonal]
      have hmul : (((E i : ℂ) * ψ.ofLp i) * star (ψ i)).re = E i * ‖ψ i‖ ^ 2 := by
        have h1 : ((E i : ℂ) * ψ.ofLp i) * star (ψ i) = (E i : ℂ) * (star (ψ i) * ψ i) := by ring
        have h2 : star (ψ i) * ψ i = ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hmul]
      by_cases hi : i = i₀
      · subst hi; simp [hψ0]
      · exact mul_le_mul_of_nonneg_right (hgap i hi) (sq_nonneg _)
    have hW_re : -((Δ_det / 2) * ‖ψ‖ ^ 2) ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin W ψ)).re := by
      have hcs := @norm_inner_le_norm ℂ _ _ _ _ ψ (Matrix.toEuclideanLin W ψ)
      have hop : ‖Matrix.toEuclideanLin W ψ‖ ≤ ‖W‖ * ‖ψ‖ := by
        simpa [Matrix.l2_opNorm_def] using
          ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin W).toContinuousLinearMap ψ
      have hre_abs : |(@inner ℂ _ _ ψ (Matrix.toEuclideanLin W ψ)).re| ≤ (Δ_det / 2) * ‖ψ‖ ^ 2 := by
        calc |(@inner ℂ _ _ ψ (Matrix.toEuclideanLin W ψ)).re|
            ≤ ‖@inner ℂ _ _ ψ (Matrix.toEuclideanLin W ψ)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖ψ‖ * ‖Matrix.toEuclideanLin W ψ‖ := hcs
          _ ≤ ‖ψ‖ * (‖W‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
          _ = ‖W‖ * ‖ψ‖ ^ 2 := by ring
          _ ≤ (Δ_det / 2) * ‖ψ‖ ^ 2 := mul_le_mul_of_nonneg_right hW_norm (sq_nonneg _)
      linarith [(abs_le.mp hre_abs).1]
    linarith
  -- Deduce `H.PosSemidef` by decomposing any vector `x = x i₀ • |e_{i₀}⟩ + x_⊥`
  have hH_psd : H.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH_herm, fun x => ?_⟩
    let x_perp : EuclideanSpace ℂ ι := WithLp.toLp 2 (Function.update x i₀ 0)
    have hxp0 : x_perp i₀ = 0 := by simp [x_perp]
    have hx_split : x = x i₀ • (fockBasisVec i₀).ofLp + x_perp.ofLp := by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [fockBasisVec, x_perp]
      · simp [fockBasisVec, x_perp, hi]
    have hHx : H *ᵥ x = H *ᵥ x_perp.ofLp := by
      rw [hx_split, Matrix.mulVec_add, Matrix.mulVec_smul, hH_vac, smul_zero, zero_add]
    have hquad_eq : star x ⬝ᵥ (H *ᵥ x) = star x_perp.ofLp ⬝ᵥ (H *ᵥ x_perp.ofLp) := by
      rw [hHx]
      conv_lhs => rw [hx_split]
      rw [star_add, add_dotProduct, star_smul, smul_dotProduct]
      have hzero : star (fockBasisVec i₀).ofLp ⬝ᵥ (H *ᵥ x_perp.ofLp) = 0 := by
        rw [Matrix.dotProduct_mulVec]
        have hvecM : star (fockBasisVec i₀).ofLp ᵥ* H = 0 := by
          have := congrArg star hH_vac
          rw [Matrix.star_mulVec, hH_herm.eq, star_zero] at this
          exact this
        rw [hvecM, zero_dotProduct]
      rw [hzero, smul_zero, zero_add]
    have hinner_eq : star x_perp.ofLp ⬝ᵥ (H *ᵥ x_perp.ofLp) =
        @inner ℂ _ _ x_perp (Matrix.toEuclideanLin H x_perp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    have hre_nn : 0 ≤ (star x ⬝ᵥ (H *ᵥ x)).re := by
      rw [hquad_eq, hinner_eq]
      exact le_trans (by positivity) (hperp_gap x_perp hxp0)
    have him_zero : (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
      have hself : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
        calc star (star x ⬝ᵥ (H *ᵥ x))
            = star (H *ᵥ x) ⬝ᵥ x := by rw [← star_dotProduct (H *ᵥ x) x]
          _ = (star x ᵥ* Hᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
          _ = (star x ᵥ* H) ⬝ᵥ x := by rw [hH_herm.eq]
          _ = star x ⬝ᵥ (H *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm
      have hconj := congrArg Complex.im hself
      simp only [Complex.star_def, Complex.conj_im] at hconj
      linarith
    rw [Complex.le_def]
    exact ⟨hre_nn, him_zero.symm⟩
  exact ⟨hH_herm, hH_vac, hH_psd, hperp_gap⟩

end KerrStabilization

/-! ## Part 2: Bosonic Commuting Operators & Fixed 12-Mode Impurity Interaction -/

section BosonOperators

variable {N : ℕ}

/-- Hard-core bosonic annihilation operator `a_p` on the single-occupancy-per-mode Fock space
    `Fin N → Bool` (ZERO Jordan–Wigner parity signs!). -/
def bosonAnnih (p : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun cfg' cfg =>
    if cfg p = true ∧ cfg' = Function.update cfg p false then 1 else 0

/-- Exact bosonic commutativity `[a_p, a_q] = 0` for all modes `p, q : Fin N`. -/
theorem bosonAnnih_comm (p q : Fin N) :
    bosonAnnih p * bosonAnnih q = bosonAnnih q * bosonAnnih p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  ext a b
  simp only [Matrix.mul_apply, bosonAnnih, Matrix.of_apply]
  have h1 : ∑ c : Fin N → Bool,
      (if c p = true ∧ a = Function.update c p false then (1 : ℂ) else 0) *
      (if b q = true ∧ c = Function.update b q false then (1 : ℂ) else 0) =
      if b q = true ∧ b p = true ∧ a = Function.update (Function.update b q false) p false
      then 1 else 0 := by
    by_cases hbq : b q = true
    · rw [Finset.sum_eq_single (Function.update b q false)]
      · have hupd : Function.update b q false p = b p := Function.update_of_ne hpq _ _
        simp [hbq, hupd]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hbq]
  have h2 : ∑ c : Fin N → Bool,
      (if c q = true ∧ a = Function.update c q false then (1 : ℂ) else 0) *
      (if b p = true ∧ c = Function.update b p false then (1 : ℂ) else 0) =
      if b q = true ∧ b p = true ∧ a = Function.update (Function.update b q false) p false
      then 1 else 0 := by
    by_cases hbp : b p = true
    · rw [Finset.sum_eq_single (Function.update b p false)]
      · have hupd : Function.update b p false q = b q := Function.update_of_ne (Ne.symm hpq) _ _
        have hcomm : Function.update (Function.update b p false) q false =
            Function.update (Function.update b q false) p false := Function.update_comm hpq _ _ b
        simp [hbp, hupd, hcomm]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hbp]
  rw [h1, h2]

/-- Exact bosonic commutativity `[a_p†, a_q†] = 0` for all modes `p, q : Fin N`. -/
theorem bosonCreate_comm (p q : Fin N) :
    (bosonAnnih p)ᴴ * (bosonAnnih q)ᴴ = (bosonAnnih q)ᴴ * (bosonAnnih p)ᴴ := by
  have h := congrArg Matrix.conjTranspose (bosonAnnih_comm q p)
  simpa [Matrix.conjTranspose_mul] using h

/-- Exact bosonic commutativity `[a_p†, a_q] = 0` for distinct modes `p ≠ q`. -/
theorem bosonCreate_annih_comm_ne {p q : Fin N} (hne : p ≠ q) :
    (bosonAnnih p)ᴴ * bosonAnnih q = bosonAnnih q * (bosonAnnih p)ᴴ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bosonAnnih, Matrix.of_apply]
  have h1 : ∑ c : Fin N → Bool,
      star (if a p = true ∧ c = Function.update a p false then (1 : ℂ) else 0) *
      (if b q = true ∧ c = Function.update b q false then (1 : ℂ) else 0) =
      if a p = true ∧ b q = true ∧ Function.update a p false = Function.update b q false
      then 1 else 0 := by
    by_cases hcond : a p = true ∧ b q = true
    · rw [Finset.sum_eq_single (Function.update b q false)]
      · simp only [hcond.1, hcond.2, true_and, ↓reduceIte]
        by_cases heq : Function.update b q false = Function.update a p false
        · rw [ite_eq_left heq, ite_eq_left heq.symm]; simp
        · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]; simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h1' : ¬(a p = true ∧ b q = true ∧ Function.update a p false = Function.update b q false) :=
        fun h => hcond ⟨h.1, h.2.1⟩
      rw [ite_eq_right h1']
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases ha : a p = true <;> by_cases hb : b q = true
      · exact absurd ⟨ha, hb⟩ hcond
      · simp [hb]
      · simp [ha]
      · simp [ha]
  have h2 : ∑ c : Fin N → Bool,
      (if c q = true ∧ a = Function.update c q false then (1 : ℂ) else 0) *
      star (if c p = true ∧ b = Function.update c p false then (1 : ℂ) else 0) =
      if a p = true ∧ b q = true ∧ Function.update a p false = Function.update b q false
      then 1 else 0 := by
    by_cases hcond : a p = true ∧ b q = true ∧ Function.update a p false = Function.update b q false
    · have hbp_f : b p = false := by
        have := congrFun hcond.2.2 p
        simp only [Function.update_self, Function.update_of_ne hne] at this
        exact this.symm
      have haq_f : a q = false := by
        have := congrFun hcond.2.2 q
        simp only [Function.update_of_ne hne.symm, Function.update_self] at this
        exact this
      set c₀ := Function.update b p true
      have hc₀_p : c₀ p = true := by simp [c₀]
      have hc₀_q : c₀ q = true := by simp [c₀, Function.update_of_ne hne.symm, hcond.2.1]
      have hc₀_b : b = Function.update c₀ p false := by
        funext k; by_cases hk : k = p
        · subst hk; simp [c₀, hbp_f]
        · simp [c₀, Function.update_of_ne hk]
      have hc₀_a : a = Function.update c₀ q false := by
        funext k; by_cases hkp : k = p
        · subst hkp; simp [c₀, Function.update_of_ne hne, hcond.1]
        · by_cases hkq : k = q
          · subst hkq; simp [c₀, haq_f]
          · have := congrFun hcond.2.2 k
            simp only [Function.update_of_ne hkp, Function.update_of_ne hkq] at this
            simp [c₀, Function.update_of_ne hkp, Function.update_of_ne hkq, this]
      rw [ite_eq_left hcond, Finset.sum_eq_single c₀]
      · simp [hc₀_p, hc₀_q, hc₀_a, hc₀_b]
      · intro c _ hcc₀
        by_cases hc : c p = true ∧ b = Function.update c p false
        · exfalso; apply hcc₀; funext k; by_cases hk : k = p
          · subst hk; simp [c₀, hc.1]
          · have := congrFun hc.2 k; simp [c₀, Function.update_of_ne hk, this]
        · simp [hc]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hca : c q = true ∧ a = Function.update c q false
      · by_cases hcb : c p = true ∧ b = Function.update c p false
        · exfalso; apply hcond
          refine ⟨?_, ?_, ?_⟩
          · rw [hca.2, Function.update_of_ne hne]; exact hcb.1
          · rw [hcb.2, Function.update_of_ne hne.symm]; exact hca.1
          · rw [hca.2, hcb.2]; exact Function.update_comm hne.symm _ _ c
        · simp [hcb]
      · simp [hca]
  rw [h1, h2]

/-- Exact bosonic number operator `a_p† a_p = diag(cfg p ? 1 : 0)`. -/
lemma bosonAnnih_number (p : Fin N) :
    (bosonAnnih p)ᴴ * bosonAnnih p =
      Matrix.diagonal (fun cfg : Fin N → Bool => if cfg p = true then (1 : ℂ) else 0) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bosonAnnih, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hb : b p = true
  · rw [Finset.sum_eq_single (Function.update b p false)]
    · simp only [hb, true_and, ↓reduceIte, mul_one]
      by_cases hab : a = b
      · subst hab; simp [hb]
      · have hne : ¬(a p = true ∧ Function.update b p false = Function.update a p false) := by
          rintro ⟨ha, hupd⟩
          apply hab; funext q
          by_cases hqp : q = p
          · subst hqp; rw [ha, hb]
          · have := congrFun hupd q
            simpa [Function.update_of_ne hqp] using this.symm
        simp [hab, hne]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hb]
    by_cases hab : a = b
    · subst hab; simp [hb]
    · simp [hab]

/-- Action of `bosonAnnih p` on a Fock basis vector `|cfg⟩`. -/
lemma bosonAnnih_mulVec_basis (p : Fin N) (cfg : Fin N → Bool) :
    bosonAnnih p *ᵥ (fockBasisVec cfg).ofLp =
      if cfg p = true then (fockBasisVec (Function.update cfg p false)).ofLp else 0 := by
  ext a
  simp only [Matrix.mulVec, dotProduct, bosonAnnih, Matrix.of_apply, fockBasisVec]
  rw [Finset.sum_eq_single cfg]
  · by_cases hp : cfg p = true
    · simp [hp]
    · simp [hp]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ cfg) h

/-- Action of `(bosonAnnih p)ᴴ` on a Fock basis vector `|cfg⟩`. -/
lemma bosonCreate_mulVec_basis (p : Fin N) (cfg : Fin N → Bool) :
    (bosonAnnih p)ᴴ *ᵥ (fockBasisVec cfg).ofLp =
      if cfg p = false then (fockBasisVec (Function.update cfg p true)).ofLp else 0 := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, bosonAnnih, Matrix.of_apply,
    fockBasisVec]
  rw [Finset.sum_eq_single cfg]
  · simp only [↓reduceIte, mul_one]
    by_cases hcf : cfg p = false
    · rw [ite_eq_left hcf]
      by_cases ha : a = Function.update cfg p true
      · subst ha
        have h1 : Function.update cfg p true p = true := by simp
        have h2 : cfg = Function.update (Function.update cfg p true) p false := by
          funext q; by_cases hqp : q = p
          · subst hqp; simp [hcf]
          · simp [Function.update_of_ne hqp]
        rw [ite_eq_left ⟨h1, h2⟩]; simp
      · have hnot : ¬(a p = true ∧ cfg = Function.update a p false) := by
          rintro ⟨hap, hcfg⟩
          apply ha; funext q; by_cases hqp : q = p
          · subst hqp; simp [hap]
          · have := congrFun hcfg q; simp [Function.update_of_ne hqp, this]
        simp [ha, hnot]
    · rw [ite_eq_right hcf]
      have hnot : ¬(a p = true ∧ cfg = Function.update a p false) := by
        rintro ⟨_, hcfg⟩; apply hcf; rw [hcfg]; simp
      simp [hnot]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ cfg) h

/-- Row and column `ℓ¹` norm of `bosonAnnih p` is `≤ 1`. -/
theorem bosonAnnih_row_col_l1 (p : Fin N) :
    (∀ i : Fin N → Bool, ∑ j : Fin N → Bool, ‖bosonAnnih p i j‖ ≤ 1) ∧
    (∀ j : Fin N → Bool, ∑ i : Fin N → Bool, ‖bosonAnnih p i j‖ ≤ 1) := by
  constructor
  · intro i
    by_cases hi : i p = false
    · rw [Finset.sum_eq_single (Function.update i p true)]
      · have h1 : Function.update i p true p = true := by simp
        have h2 : i = Function.update (Function.update i p true) p false := by
          funext q; by_cases hqp : q = p
          · subst hqp; simp [hi]
          · simp [Function.update_of_ne hqp]
        simp only [bosonAnnih, Matrix.of_apply]
        rw [ite_eq_left ⟨h1, h2⟩]; simp
      · intro j _ hj
        simp only [bosonAnnih, Matrix.of_apply]
        by_cases hc : j p = true ∧ i = Function.update j p false
        · exfalso; apply hj; funext q; by_cases hqp : q = p
          · subst hqp; simp [hc.1]
          · have := congrFun hc.2 q; simpa [Function.update_of_ne hqp] using this.symm
        · simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : ∀ j : Fin N → Bool, ‖bosonAnnih p i j‖ = 0 := by
        intro j; simp only [bosonAnnih, Matrix.of_apply]
        by_cases hc : j p = true ∧ i = Function.update j p false
        · exfalso; apply hi; rw [hc.2]; simp
        · simp [hc]
      simp [h0]
  · intro j
    rw [Finset.sum_eq_single (Function.update j p false)]
    · by_cases hj : j p = true <;> simp [bosonAnnih, hj]
    · intro i _ hi; simp [bosonAnnih, hi]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma norm_bosonAnnih_le_one (p : Fin N) : ‖bosonAnnih p‖ ≤ 1 := by
  have h := schur_test_opNorm_le (bosonAnnih p) (R := 1) (C := 1) (by norm_num) (by norm_num)
    (bosonAnnih_row_col_l1 p).1 (bosonAnnih_row_col_l1 p).2
  simpa using h

lemma norm_bosonCreate_le_one (p : Fin N) : ‖(bosonAnnih p)ᴴ‖ ≤ 1 := by
  have hrow : ∀ a, ∑ b, ‖(bosonAnnih p)ᴴ a b‖ ≤ 1 := fun a => by
    simpa [Matrix.conjTranspose_apply, norm_star] using (bosonAnnih_row_col_l1 p).2 a
  have hcol : ∀ b, ∑ a, ‖(bosonAnnih p)ᴴ a b‖ ≤ 1 := fun b => by
    simpa [Matrix.conjTranspose_apply, norm_star] using (bosonAnnih_row_col_l1 p).1 b
  have h := schur_test_opNorm_le (bosonAnnih p)ᴴ (R := 1) (C := 1) (by norm_num) (by norm_num) hrow hcol
  simpa using h

/-- Dressed bosonic annihilation operator `∑ p, v p • bosonAnnih p`. -/
noncomputable def dressedBosonAnnih (v : Fin N → ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ∑ p : Fin N, v p • bosonAnnih p

lemma dressedBosonAnnih_vac (v : Fin N → ℂ) :
    dressedBosonAnnih v *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
  unfold dressedBosonAnnih
  ext cfg
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b = fun _ => false
  · subst hb
    have h0 : ∀ p : Fin N, bosonAnnih p cfg (fun _ => false) = 0 := fun p => by
      unfold bosonAnnih; simp
    simp [h0]
  · simp [fockBasisVec, hb]

/-- **Fixed 12-Mode Bosonic Circuit-QED Impurity Interaction (`fixedBosonImpurity12`):**
    Modes `0..11`:
    - `0, 1`: Bank A (`d_1, d_2`) — 3-wave mixing init / un-init / detour + `CZ`/`Xfer`
    - `2, 3`: Bank B (`d_3, d_4`) — `CZ`/`Xfer`
    - `4, 5`: Clock even / odd (`d_5, d_6`)
    - `6, 7`: Bank C (`d_7, d_8`) — `H` + `CZ`/`Xfer`
    - `8, 9`: Bank D (`d_9, d_{10}`) — `T` + `CZ`/`Xfer`
    - `10`: unhybridized readout input `d_in`
    - `11`: unhybridized readout output `d_out`

    Notice the normal-ordered 3-wave terms `d_6† d_1† d_5` (which equal `d_6† d_5 d_1†` whenever
    clock and qubit channels are disjoint) guarantee unconditional vacuum annihilation! -/
noncomputable def fixedBosonImpurity12 (u_in u_out : ℝ) (η : Fin 12 → Fin N → ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let d1   := dressedBosonAnnih (η 0)
  let d2   := dressedBosonAnnih (η 1)
  let d3   := dressedBosonAnnih (η 2)
  let d4   := dressedBosonAnnih (η 3)
  let d5   := dressedBosonAnnih (η 4)
  let d6   := dressedBosonAnnih (η 5)
  let d7   := dressedBosonAnnih (η 6)
  let d8   := dressedBosonAnnih (η 7)
  let d9   := dressedBosonAnnih (η 8)
  let d10  := dressedBosonAnnih (η 9)
  let din  := dressedBosonAnnih (η 10)
  let dout := dressedBosonAnnih (η 11)
  let H_3w := d6ᴴ * d1ᴴ * d5 + d6ᴴ * d5 * d1 + d6ᴴ * d3ᴴ * d5 + d6ᴴ * d5 * d3
  let opH  := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (d7ᴴ * d7 - d8ᴴ * d8 + d7ᴴ * d8 + d8ᴴ * d7)
  let opT  := d9ᴴ * d9 + Complex.exp (I * (Real.pi / 4 : ℂ)) • (d10ᴴ * d10)
  let opXf := (d9ᴴ * d7 + d10ᴴ * d8 + d7ᴴ * d9 + d8ᴴ * d10) +
              (d1ᴴ * d7 + d2ᴴ * d8 + d7ᴴ * d1 + d8ᴴ * d2) +
              (d3ᴴ * d9 + d4ᴴ * d10 + d9ᴴ * d3 + d10ᴴ * d4)
  let opCZ := d1ᴴ * d7 * (d3ᴴ * d9 + d4ᴴ * d10) + d2ᴴ * d8 * (d3ᴴ * d9 - d4ᴴ * d10)
  let H_bulk_half := H_3w + d6ᴴ * d5 * (opH + opT + opXf + opCZ)
  let H_end_half  := (u_in : ℂ) • (d6ᴴ * d1ᴴ * din + d6ᴴ * din * d1) +
                     (u_out : ℂ) • (doutᴴ * d5 * d1 + doutᴴ * d1ᴴ * d5)
  (H_bulk_half + H_bulk_halfᴴ) + (H_end_half + H_end_halfᴴ)

/-- `fixedBosonImpurity12` is Hermitian for any real endpoint couplings `u_in, u_out` and overlaps `η`. -/
theorem fixedBosonImpurity12_isHermitian (u_in u_out : ℝ) (η : Fin 12 → Fin N → ℂ) :
    (fixedBosonImpurity12 u_in u_out η).IsHermitian := by
  have hadd_herm : ∀ A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      ((A + Aᴴ) + (B + Bᴴ)).IsHermitian := fun A B => by
    show ((A + Aᴴ) + (B + Bᴴ))ᴴ = (A + Aᴴ) + (B + Bᴴ)
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    abel
  unfold fixedBosonImpurity12
  exact hadd_herm _ _

/-- `fixedBosonImpurity12` annihilates the bosonic Fock vacuum `|0⟩` identically for ANY `u_in, u_out, η`! -/
theorem fixedBosonImpurity12_annihilates_vacuum (u_in u_out : ℝ) (η : Fin 12 → Fin N → ℂ) :
    fixedBosonImpurity12 u_in u_out η *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
  have hmul : ∀ A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      B *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 →
      (A * B) *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := fun A B hB => by
    rw [← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero]
  have hhop : ∀ α β : Fin 12,
      ((dressedBosonAnnih (η α))ᴴ * dressedBosonAnnih (η β)) *ᵥ
        (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 :=
    fun α β => hmul _ _ (dressedBosonAnnih_vac (η β))
  have h3a : ∀ α β γ : Fin 12,
      ((dressedBosonAnnih (η α))ᴴ * (dressedBosonAnnih (η β))ᴴ * dressedBosonAnnih (η γ)) *ᵥ
        (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 :=
    fun α β γ => hmul _ _ (dressedBosonAnnih_vac (η γ))
  have h3b : ∀ α β γ : Fin 12,
      ((dressedBosonAnnih (η α))ᴴ * dressedBosonAnnih (η β) * dressedBosonAnnih (η γ)) *ᵥ
        (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 :=
    fun α β γ => hmul _ _ (dressedBosonAnnih_vac (η γ))
  have h3a_adj : ∀ α β γ : Fin 12,
      ((dressedBosonAnnih (η α))ᴴ * (dressedBosonAnnih (η β))ᴴ * dressedBosonAnnih (η γ))ᴴ *ᵥ
        (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := fun α β γ => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
    exact hmul _ _ (hmul _ _ (dressedBosonAnnih_vac (η α)))
  have h3b_adj : ∀ α β γ : Fin 12,
      ((dressedBosonAnnih (η α))ᴴ * dressedBosonAnnih (η β) * dressedBosonAnnih (η γ))ᴴ *ᵥ
        (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := fun α β γ => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact hmul _ _ (hmul _ _ (dressedBosonAnnih_vac (η α)))
  have hgate_adj : ∀ X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      ((dressedBosonAnnih (η 5))ᴴ * dressedBosonAnnih (η 4) * X)ᴴ *ᵥ
        (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := fun X => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact hmul _ _ (hmul _ _ (dressedBosonAnnih_vac (η 5)))
  unfold fixedBosonImpurity12
  dsimp only
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mulVec,
    Matrix.smul_mulVec]
  rw [h3a 5 0 4, h3b 5 4 0, h3a 5 2 4, h3b 5 4 2,
      h3a_adj 5 0 4, h3b_adj 5 4 0, h3a_adj 5 2 4, h3b_adj 5 4 2,
      hgate_adj,
      h3a 5 0 10, h3b 5 10 0, h3b 11 4 0, h3a 11 0 4,
      h3a_adj 5 0 10, h3b_adj 5 10 0, h3b_adj 11 4 0, h3a_adj 11 0 4]
  have hgate :
      ((dressedBosonAnnih (η 5))ᴴ * dressedBosonAnnih (η 4) *
        ((((1 / Real.sqrt 2 : ℝ) : ℂ) •
          ((dressedBosonAnnih (η 6))ᴴ * dressedBosonAnnih (η 6) -
            (dressedBosonAnnih (η 7))ᴴ * dressedBosonAnnih (η 7) +
            (dressedBosonAnnih (η 6))ᴴ * dressedBosonAnnih (η 7) +
            (dressedBosonAnnih (η 7))ᴴ * dressedBosonAnnih (η 6)) +
          ((dressedBosonAnnih (η 8))ᴴ * dressedBosonAnnih (η 8) +
            Complex.exp (I * (Real.pi / 4 : ℂ)) •
              ((dressedBosonAnnih (η 9))ᴴ * dressedBosonAnnih (η 9))) +
          (((dressedBosonAnnih (η 8))ᴴ * dressedBosonAnnih (η 6) +
            (dressedBosonAnnih (η 9))ᴴ * dressedBosonAnnih (η 7) +
            (dressedBosonAnnih (η 6))ᴴ * dressedBosonAnnih (η 8) +
            (dressedBosonAnnih (η 7))ᴴ * dressedBosonAnnih (η 9)) +
           ((dressedBosonAnnih (η 0))ᴴ * dressedBosonAnnih (η 6) +
            (dressedBosonAnnih (η 1))ᴴ * dressedBosonAnnih (η 7) +
            (dressedBosonAnnih (η 6))ᴴ * dressedBosonAnnih (η 0) +
            (dressedBosonAnnih (η 7))ᴴ * dressedBosonAnnih (η 1)) +
           ((dressedBosonAnnih (η 2))ᴴ * dressedBosonAnnih (η 8) +
            (dressedBosonAnnih (η 3))ᴴ * dressedBosonAnnih (η 9) +
            (dressedBosonAnnih (η 8))ᴴ * dressedBosonAnnih (η 2) +
            (dressedBosonAnnih (η 9))ᴴ * dressedBosonAnnih (η 3)))) +
          ((dressedBosonAnnih (η 0))ᴴ * dressedBosonAnnih (η 6) *
              ((dressedBosonAnnih (η 2))ᴴ * dressedBosonAnnih (η 8) +
               (dressedBosonAnnih (η 3))ᴴ * dressedBosonAnnih (η 9)) +
            (dressedBosonAnnih (η 1))ᴴ * dressedBosonAnnih (η 7) *
              ((dressedBosonAnnih (η 2))ᴴ * dressedBosonAnnih (η 8) -
               (dressedBosonAnnih (η 3))ᴴ * dressedBosonAnnih (η 9))))) *ᵥ
      (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    apply hmul
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hhop, hmul,
      smul_zero, add_zero, sub_zero]
  rw [hgate]
  simp

/-- Row and column `ℓ¹` sparsity bound for `fixedBosonImpurity12 u_in u_out η`
    when `|u_in| ≤ 1`, `|u_out| ≤ 1`, and `∑ p, ‖η α p‖ ≤ S`. -/
lemma fixedBosonImpurity12_row_col_l1 {u_in u_out : ℝ}
    (huin : |u_in| ≤ 1) (huout : |u_out| ≤ 1)
    (η : Fin 12 → Fin N → ℂ) {S : ℝ} (hS : 0 ≤ S)
    (hη : ∀ α : Fin 12, ∑ p : Fin N, ‖η α p‖ ≤ S) :
    (∀ a, ∑ b, ‖fixedBosonImpurity12 u_in u_out η a b‖ ≤
      2 * S ^ 2 * (8 * S + 18 * S ^ 2 + 4 * S ^ 4)) ∧
    (∀ b, ∑ a, ‖fixedBosonImpurity12 u_in u_out η a b‖ ≤
      2 * S ^ 2 * (8 * S + 18 * S ^ 2 + 4 * S ^ 4)) := by
  have hd_l1 : ∀ α : Fin 12,
      (∀ a, ∑ b, ‖dressedBosonAnnih (η α) a b‖ ≤ S) ∧
      (∀ b, ∑ a, ‖dressedBosonAnnih (η α) a b‖ ≤ S) := fun α => by
    have h := dressed_op_row_col_l1 (η α) (fun p => bosonAnnih p)
      (fun p => (bosonAnnih_row_col_l1 p).1) (fun p => (bosonAnnih_row_col_l1 p).2)
    exact ⟨fun a => le_trans (h.1 a) (hη α), fun b => le_trans (h.2 b) (hη α)⟩
  have hadj : ∀ {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r : ℝ},
      ((∀ a, ∑ b, ‖A a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r)) →
      (∀ a, ∑ b, ‖Aᴴ a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖Aᴴ a b‖ ≤ r) := fun hA =>
    ⟨fun a => by simpa [Matrix.conjTranspose_apply, norm_star] using hA.2 a,
     fun b => by simpa [Matrix.conjTranspose_apply, norm_star] using hA.1 b⟩
  have hdh_l1 : ∀ α : Fin 12,
      (∀ a, ∑ b, ‖(dressedBosonAnnih (η α))ᴴ a b‖ ≤ S) ∧
      (∀ b, ∑ a, ‖(dressedBosonAnnih (η α))ᴴ a b‖ ≤ S) := fun α => hadj (hd_l1 α)
  have hadd : ∀ {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r1 r2 : ℝ},
      ((∀ a, ∑ b, ‖A a b‖ ≤ r1) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r1)) →
      ((∀ a, ∑ b, ‖B a b‖ ≤ r2) ∧ (∀ b, ∑ a, ‖B a b‖ ≤ r2)) →
      (∀ a, ∑ b, ‖(A + B) a b‖ ≤ r1 + r2) ∧ (∀ b, ∑ a, ‖(A + B) a b‖ ≤ r1 + r2) := fun hA hB =>
    ⟨fun a => (Finset.sum_le_sum fun b _ => norm_add_le _ _).trans
       ((Finset.sum_add_distrib).le.trans (add_le_add (hA.1 a) (hB.1 a))),
     fun b => (Finset.sum_le_sum fun a _ => norm_add_le _ _).trans
       ((Finset.sum_add_distrib).le.trans (add_le_add (hA.2 b) (hB.2 b)))⟩
  have hsub : ∀ {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r1 r2 : ℝ},
      ((∀ a, ∑ b, ‖A a b‖ ≤ r1) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r1)) →
      ((∀ a, ∑ b, ‖B a b‖ ≤ r2) ∧ (∀ b, ∑ a, ‖B a b‖ ≤ r2)) →
      (∀ a, ∑ b, ‖(A - B) a b‖ ≤ r1 + r2) ∧ (∀ b, ∑ a, ‖(A - B) a b‖ ≤ r1 + r2) := fun hA hB =>
    ⟨fun a => (Finset.sum_le_sum fun b _ => norm_sub_le _ _).trans
       ((Finset.sum_add_distrib).le.trans (add_le_add (hA.1 a) (hB.1 a))),
     fun b => (Finset.sum_le_sum fun a _ => norm_sub_le _ _).trans
       ((Finset.sum_add_distrib).le.trans (add_le_add (hA.2 b) (hB.2 b)))⟩
  have hsmul : ∀ {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {c : ℂ} {r : ℝ},
      ‖c‖ ≤ 1 →
      ((∀ a, ∑ b, ‖A a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r)) →
      (∀ a, ∑ b, ‖(c • A) a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖(c • A) a b‖ ≤ r) := by
    intro A c r hc hA
    exact ⟨fun a => by
       calc ∑ b, ‖(c • A) a b‖ = ‖c‖ * ∑ b, ‖A a b‖ := by
              simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]
         _ ≤ 1 * r := mul_le_mul hc (hA.1 a) (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
         _ = r := one_mul r,
     fun b => by
       calc ∑ a, ‖(c • A) a b‖ = ‖c‖ * ∑ a, ‖A a b‖ := by
              simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]
         _ ≤ 1 * r := mul_le_mul hc (hA.2 b) (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
         _ = r := one_mul r⟩
  have hmul : ∀ {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r1 r2 : ℝ},
      0 ≤ r1 → 0 ≤ r2 →
      ((∀ a, ∑ b, ‖A a b‖ ≤ r1) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r1)) →
      ((∀ a, ∑ b, ‖B a b‖ ≤ r2) ∧ (∀ b, ∑ a, ‖B a b‖ ≤ r2)) →
      (∀ a, ∑ b, ‖(A * B) a b‖ ≤ r1 * r2) ∧ (∀ b, ∑ a, ‖(A * B) a b‖ ≤ r1 * r2) :=
    fun hr1 _ hA hB => ⟨row_l1_mul_le _ _ hA.1 hB.1, col_l1_mul_le _ _ hr1 hA.2 hB.2⟩
  have hhop : ∀ α β : Fin 12,
      (∀ a, ∑ b, ‖((dressedBosonAnnih (η α))ᴴ * dressedBosonAnnih (η β)) a b‖ ≤ S ^ 2) ∧
      (∀ b, ∑ a, ‖((dressedBosonAnnih (η α))ᴴ * dressedBosonAnnih (η β)) a b‖ ≤ S ^ 2) := fun α β => by
    simpa [sq] using hmul hS hS (hdh_l1 α) (hd_l1 β)
  have h3a : ∀ α β γ : Fin 12,
      (∀ a, ∑ b, ‖((dressedBosonAnnih (η α))ᴴ * (dressedBosonAnnih (η β))ᴴ * dressedBosonAnnih (η γ)) a b‖ ≤ S ^ 3) ∧
      (∀ b, ∑ a, ‖((dressedBosonAnnih (η α))ᴴ * (dressedBosonAnnih (η β))ᴴ * dressedBosonAnnih (η γ)) a b‖ ≤ S ^ 3) := fun α β γ => by
    have h1 := hmul hS hS (hdh_l1 α) (hdh_l1 β)
    have h2 := hmul (mul_nonneg hS hS) hS h1 (hd_l1 γ)
    convert h2 using 3 <;> ring
  have h3b : ∀ α β γ : Fin 12,
      (∀ a, ∑ b, ‖((dressedBosonAnnih (η α))ᴴ * dressedBosonAnnih (η β) * dressedBosonAnnih (η γ)) a b‖ ≤ S ^ 3) ∧
      (∀ b, ∑ a, ‖((dressedBosonAnnih (η α))ᴴ * dressedBosonAnnih (η β) * dressedBosonAnnih (η γ)) a b‖ ≤ S ^ 3) := fun α β γ => by
    have h1 := hmul hS hS (hdh_l1 α) (hd_l1 β)
    have h2 := hmul (mul_nonneg hS hS) hS h1 (hd_l1 γ)
    convert h2 using 3 <;> ring
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  have hsqrt2 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    have h := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    rwa [Real.sqrt_one] at h
  have hexp : ‖Complex.exp (I * (Real.pi / 4 : ℂ))‖ ≤ 1 := by
    have : I * (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have huinC : ‖(u_in : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using huin
  have huoutC : ‖(u_out : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using huout
  have h3w := hadd (hadd (hadd (h3a 5 0 4) (h3b 5 4 0)) (h3a 5 2 4)) (h3b 5 4 2)
  have hopH := hsmul hsqrt2 (hadd (hadd (hsub (hhop 6 6) (hhop 7 7)) (hhop 6 7)) (hhop 7 6))
  have hopT := hadd (hhop 8 8) (hsmul hexp (hhop 9 9))
  have hopXf := hadd (hadd
    (hadd (hadd (hadd (hhop 8 6) (hhop 9 7)) (hhop 6 8)) (hhop 7 9))
    (hadd (hadd (hadd (hhop 0 6) (hhop 1 7)) (hhop 6 0)) (hhop 7 1)))
    (hadd (hadd (hadd (hhop 2 8) (hhop 3 9)) (hhop 8 2)) (hhop 9 3))
  have hopCZ := hadd
    (hmul hS2 (by positivity) (hhop 0 6) (hadd (hhop 2 8) (hhop 3 9)))
    (hmul hS2 (by positivity) (hhop 1 7) (hsub (hhop 2 8) (hhop 3 9)))
  have hbulk_half := hadd h3w (hmul hS2 (by positivity) (hhop 5 4) (hadd (hadd (hadd hopH hopT) hopXf) hopCZ))
  have hend_half := hadd
    (hsmul huinC (hadd (h3a 5 0 10) (h3b 5 10 0)))
    (hsmul huoutC (hadd (h3b 11 4 0) (h3a 11 0 4)))
  have htot := hadd (hadd hbulk_half (hadj hbulk_half)) (hadd hend_half (hadj hend_half))
  unfold fixedBosonImpurity12
  refine ⟨fun a => le_trans (htot.1 a) (le_of_eq (by ring)),
          fun b => le_trans (htot.2 b) (le_of_eq (by ring))⟩

end BosonOperators

/-! ## Part 3: Strictly Positive Bosonic Energies, 12-Channel Star-Graph & Circuit Compiler -/

section BosonModeLayoutAndEnergies

/-- Bank-to-orbital assignment in the fixed 12-mode bosonic impurity `fixedBosonImpurity12`:
    - `QBank.A` (`H` bank) → channels `6, 7` (`d_7, d_8`)
    - `QBank.B` (`T` bank) → channels `8, 9` (`d_9, d_{10}`)
    - `QBank.C` (`init / un-init / detour` bank, zero `C ↔ C` or `C×C ↔ C×C` gate terms) → channels `0, 1` (`d_1, d_2`)
    - `QBank.D` (`CZ` target bank) → channels `2, 3` (`d_3, d_4`)
    Channels `4, 5` are even/odd clock (`d_5, d_6`); channels `10, 11` are unhybridized `d_in, d_out`. -/
def bosBankOrb (b : QBank) (rail : Bool) : Fin 12 :=
  match b, rail with
  | .A, false => 6
  | .A, true  => 7
  | .B, false => 8
  | .B, true  => 9
  | .C, false => 0
  | .C, true  => 1
  | .D, false => 2
  | .D, true  => 3

lemma bosBankOrb_injective : Function.Injective (fun p : QBank × Bool => bosBankOrb p.1 p.2) := by
  rintro ⟨b1, r1⟩ ⟨b2, r2⟩ h
  cases b1 <;> cases r1 <;> cases b2 <;> cases r2 <;> simp [bosBankOrb] at h ⊢

lemma bosBankOrb_ne_clk (b : QBank) (r : Bool) :
    bosBankOrb b r ≠ 4 ∧ bosBankOrb b r ≠ 5 ∧ bosBankOrb b r ≠ 10 ∧ bosBankOrb b r ≠ 11 := by
  cases b <;> cases r <;> decide

/-- A valid bosonic 3-stage circuit: an odd-length 3-step-distinct banked circuit on `n` qubits
    (`n ≥ 4` even) starting and ending all qubits in `QBank.C` (channels `0, 1 = d_1, d_2`) with
    every qubit advancing at least once and clean Stage 1/2/3 boundary separation. -/
structure ValidBosonCircuit (n L_circ : ℕ) where
  circ : ValidBankedCircuit n L_circ
  hn_ge : 4 ≤ n
  hn_even : n % 2 = 0
  hL_odd : L_circ % 2 = 1
  hinit_C : ∀ j : Fin n, circ.initBank j = QBank.C
  hfin_C : ∀ j : Fin n, circ.bankOf (Fin.last L_circ) j = QBank.C
  hfin_pos : ∀ j : Fin n, 1 ≤ (circ.genOf (Fin.last L_circ) j).val
  hinit_circ_sep : ∀ t : Fin (L_circ + 1), 2 ≤ t.val →
    ∃ j : Fin n, j.val + 1 < n ∧ (circ.genOf t j).val ≠ 0
  hcirc_uninit_sep : ∀ t : Fin (L_circ + 1), t.val + 2 ≤ L_circ →
    ∃ j : Fin n, 0 < j.val ∧ circ.genOf t j ≠ circ.genOf (Fin.last L_circ) j
  hlast_adv : ∀ t : Fin (L_circ + 1), t.val < L_circ →
    circ.genOf t ⟨n - 1, by omega⟩ ≠ circ.genOf (Fin.last L_circ) ⟨n - 1, by omega⟩

/-- Total Krawtchouk chain length `M = 2 * n + L_circ` (always odd). -/
def totalStepsBos (n L_circ : ℕ) : ℕ := 2 * n + L_circ

/-- Total number of strictly positive-frequency bosonic eigenmodes:
    - `2 * n * (L_circ + 1)` generational dual-rail qubit modes `q_{j, rail}^{(m)}`,
    - `n * n` detour boson modes `p_{k, s}` (active for `k < s`, channel `1 = d_2`),
    - `totalStepsBos n L_circ + 1` main clock modes `a_0 = d_in, ..., a_{M, 0} = d_out`,
    - `n * n` detour clock modes `b_{k, s+1}` (active for `k ≤ s`),
    - `10` localized eigenmodes for the 10 hybridized impurity channels `0..9`. -/
def modesBos (n L_circ : ℕ) : ℕ :=
  2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n + 10

/-- Generational dual-rail qubit mode index `(j, m, rail)` in `Fin (modesBos n L_circ)`. -/
def qModeBos {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    Fin (modesBos n L_circ) :=
  ⟨2 * (j.val * (L_circ + 1) + m.val) + if rail then 1 else 0, by
    unfold modesBos
    have hj : j.val + 1 ≤ n := j.isLt
    have hm : m.val < L_circ + 1 := m.isLt
    have hmul : j.val * (L_circ + 1) + m.val + 1 ≤ n * (L_circ + 1) := by
      calc j.val * (L_circ + 1) + m.val + 1
          ≤ j.val * (L_circ + 1) + (L_circ + 1) := Nat.add_le_add_left hm _
        _ = (j.val + 1) * (L_circ + 1) := by ring
        _ ≤ n * (L_circ + 1) := Nat.mul_le_mul_right (L_circ + 1) hj
    have hmul2 : 2 * (j.val * (L_circ + 1) + m.val) + 2 ≤ 2 * n * (L_circ + 1) := by linarith
    cases rail <;> (simp; omega)⟩

/-- Detour boson mode index `p_{k, s}` in `Fin (modesBos n L_circ)`. -/
def detBosMode {n L_circ : ℕ} (k s : Fin n) : Fin (modesBos n L_circ) :=
  ⟨2 * n * (L_circ + 1) + k.val * n + s.val, by
    unfold modesBos
    have h1 : k.val * n + s.val < n * n := by
      have hk : k.val + 1 ≤ n := k.isLt
      have hs : s.val < n := s.isLt
      calc k.val * n + s.val < k.val * n + n := Nat.add_lt_add_left hs _
        _ = (k.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hk
    omega⟩

/-- Main clock mode index `a_r` (`r : Fin (totalStepsBos n L_circ + 1)`). -/
def mainClkModeBos {n L_circ : ℕ} (r : Fin (totalStepsBos n L_circ + 1)) :
    Fin (modesBos n L_circ) :=
  ⟨2 * n * (L_circ + 1) + n * n + r.val, by unfold modesBos; omega⟩

/-- Detour clock mode index `b_{k, s+1}` (at step `n + L_circ + s + 1`, active for `k ≤ s`). -/
def detClkModeBos {n L_circ : ℕ} (k s : Fin n) : Fin (modesBos n L_circ) :=
  ⟨2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + k.val * n + s.val, by
    unfold modesBos
    have h1 : k.val * n + s.val < n * n := by
      have hk : k.val + 1 ≤ n := k.isLt
      have hs : s.val < n := s.isLt
      calc k.val * n + s.val < k.val * n + n := Nat.add_lt_add_left hs _
        _ = (k.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hk
    omega⟩

/-- Localized impurity eigenmode index `α : Fin 10` for hybridized channels `0..9`. -/
def locModeBos {n L_circ : ℕ} (α : Fin 10) : Fin (modesBos n L_circ) :=
  ⟨2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n + α.val, by
    unfold modesBos; omega⟩

/-- Whether mode `p` is a clock mode (`mainClkModeBos` or `detClkModeBos`). -/
def isClkModeBos {n L_circ : ℕ} (p : Fin (modesBos n L_circ)) : Bool :=
  decide (2 * n * (L_circ + 1) + n * n ≤ p.val ∧
    p.val < 2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n)

lemma qModeBos_lt {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    (qModeBos j m rail).val < 2 * n * (L_circ + 1) := by
  simp only [qModeBos]
  have hj : j.val + 1 ≤ n := j.isLt
  have hm : m.val < L_circ + 1 := m.isLt
  have h1 : j.val * (L_circ + 1) + m.val + 1 ≤ n * (L_circ + 1) := by
    calc j.val * (L_circ + 1) + m.val + 1 ≤ j.val * (L_circ + 1) + (L_circ + 1) := Nat.add_le_add_left hm _
      _ = (j.val + 1) * (L_circ + 1) := by ring
      _ ≤ n * (L_circ + 1) := Nat.mul_le_mul_right (L_circ + 1) hj
  have hmul2 : 2 * (j.val * (L_circ + 1) + m.val) + 2 ≤ 2 * n * (L_circ + 1) := by linarith
  cases rail <;> (simp; omega)

lemma detBosMode_bounds {n L_circ : ℕ} (k s : Fin n) :
    2 * n * (L_circ + 1) ≤ (detBosMode (L_circ := L_circ) k s).val ∧
    (detBosMode (L_circ := L_circ) k s).val < 2 * n * (L_circ + 1) + n * n := by
  simp only [detBosMode]
  have h1 : k.val * n + s.val < n * n := by
    have hk : k.val + 1 ≤ n := k.isLt
    have hs : s.val < n := s.isLt
    calc k.val * n + s.val < k.val * n + n := Nat.add_lt_add_left hs _
      _ = (k.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hk
  omega

lemma mainClkModeBos_bounds {n L_circ : ℕ} (r : Fin (totalStepsBos n L_circ + 1)) :
    2 * n * (L_circ + 1) + n * n ≤ (mainClkModeBos r).val ∧
    (mainClkModeBos r).val < 2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) := by
  simp only [mainClkModeBos]; omega

lemma detClkModeBos_bounds {n L_circ : ℕ} (k s : Fin n) :
    2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) ≤ (detClkModeBos (L_circ := L_circ) k s).val ∧
    (detClkModeBos (L_circ := L_circ) k s).val <
      2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n := by
  simp only [detClkModeBos]
  have h1 : k.val * n + s.val < n * n := by
    have hk : k.val + 1 ≤ n := k.isLt
    have hs : s.val < n := s.isLt
    calc k.val * n + s.val < k.val * n + n := Nat.add_lt_add_left hs _
      _ = (k.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hk
  omega

lemma locModeBos_bounds {n L_circ : ℕ} (α : Fin 10) :
    2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n ≤
      (locModeBos (n := n) (L_circ := L_circ) α).val := by
  simp only [locModeBos]; omega

lemma modeBos_cases {n L_circ : ℕ} (p : Fin (modesBos n L_circ)) :
    (∃ j m rail, p = qModeBos j m rail) ∨
    (∃ k s, p = detBosMode k s) ∨
    (∃ r, p = mainClkModeBos r) ∨
    (∃ k s, p = detClkModeBos k s) ∨
    (∃ α, p = locModeBos α) := by
  by_cases h1 : p.val < 2 * n * (L_circ + 1)
  · left
    have h2n : 2 * n * (L_circ + 1) = 2 * (n * (L_circ + 1)) := by ring
    have hdiv2 : p.val / 2 < n * (L_circ + 1) := by omega
    have hj : (p.val / 2) / (L_circ + 1) < n := Nat.div_lt_of_lt_mul (by linarith)
    have hm : (p.val / 2) % (L_circ + 1) < L_circ + 1 := Nat.mod_lt _ (Nat.succ_pos L_circ)
    refine ⟨⟨(p.val / 2) / (L_circ + 1), hj⟩, ⟨(p.val / 2) % (L_circ + 1), hm⟩,
      decide (p.val % 2 = 1), Fin.ext ?_⟩
    simp only [qModeBos]
    have hdm := Nat.div_add_mod (p.val / 2) (L_circ + 1)
    have hdm' : (p.val / 2) / (L_circ + 1) * (L_circ + 1) + (p.val / 2) % (L_circ + 1) = p.val / 2 := by
      linarith [mul_comm ((p.val / 2) / (L_circ + 1)) (L_circ + 1)]
    rw [hdm']
    by_cases hodd : p.val % 2 = 1 <;> simp [hodd] <;> omega
  · by_cases h2 : p.val < 2 * n * (L_circ + 1) + n * n
    · right; left
      set idx := p.val - 2 * n * (L_circ + 1)
      have hidx : idx < n * n := by omega
      have hn_pos : 0 < n := by
        by_contra h0; push Not at h0; have : n = 0 := Nat.eq_zero_of_le_zero h0; subst this; simp at hidx
      have hk : idx / n < n := Nat.div_lt_of_lt_mul hidx
      have hs : idx % n < n := Nat.mod_lt _ hn_pos
      refine ⟨⟨idx / n, hk⟩, ⟨idx % n, hs⟩, Fin.ext ?_⟩
      simp only [detBosMode]
      have hdm := Nat.div_add_mod idx n
      have hdm' : idx / n * n + idx % n = idx := by linarith [mul_comm (idx / n) n]
      omega
    · by_cases h3 : p.val < 2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1)
      · right; right; left
        refine ⟨⟨p.val - (2 * n * (L_circ + 1) + n * n), by omega⟩, Fin.ext ?_⟩
        simp only [mainClkModeBos]; omega
      · by_cases h4 : p.val < 2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n
        · right; right; right; left
          set idx := p.val - (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1))
          have hidx : idx < n * n := by omega
          have hn_pos : 0 < n := by
            by_contra h0; push Not at h0; have : n = 0 := Nat.eq_zero_of_le_zero h0; subst this; simp at hidx
          have hk : idx / n < n := Nat.div_lt_of_lt_mul hidx
          have hs : idx % n < n := Nat.mod_lt _ hn_pos
          refine ⟨⟨idx / n, hk⟩, ⟨idx % n, hs⟩, Fin.ext ?_⟩
          simp only [detClkModeBos]
          have hdm := Nat.div_add_mod idx n
          have hdm' : idx / n * n + idx % n = idx := by linarith [mul_comm (idx / n) n]
          omega
        · right; right; right; right
          have hp := p.isLt; unfold modesBos at hp
          refine ⟨⟨p.val - (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n),
            by omega⟩, Fin.ext ?_⟩
          simp only [locModeBos]; omega

lemma qModeBos_inj {n L_circ : ℕ} {j1 j2 : Fin n} {m1 m2 : Fin (L_circ + 1)} {r1 r2 : Bool}
    (h : qModeBos j1 m1 r1 = qModeBos j2 m2 r2) : j1 = j2 ∧ m1 = m2 ∧ r1 = r2 := by
  have hv := congrArg Fin.val h; simp only [qModeBos] at hv
  have hd : j1.val * (L_circ + 1) + m1.val = j2.val * (L_circ + 1) + m2.val := by
    cases r1 <;> cases r2 <;> simp at hv <;> omega
  have hj : j1 = j2 := Fin.ext <| by
    have h1 : (j1.val * (L_circ + 1) + m1.val) / (L_circ + 1) = j1.val := by
      rw [mul_comm j1.val, Nat.mul_add_div (Nat.succ_pos L_circ), Nat.div_eq_of_lt m1.isLt, add_zero]
    have h2 : (j2.val * (L_circ + 1) + m2.val) / (L_circ + 1) = j2.val := by
      rw [mul_comm j2.val, Nat.mul_add_div (Nat.succ_pos L_circ), Nat.div_eq_of_lt m2.isLt, add_zero]
    rw [← h1, ← h2, hd]
  subst hj
  have hm : m1 = m2 := Fin.ext (by omega)
  subst hm
  have hr : r1 = r2 := by cases r1 <;> cases r2 <;> simp at hv ⊢
  exact ⟨rfl, rfl, hr⟩

lemma detBosMode_inj {n L_circ : ℕ} {k1 k2 s1 s2 : Fin n}
    (h : detBosMode (L_circ := L_circ) k1 s1 = detBosMode k2 s2) : k1 = k2 ∧ s1 = s2 := by
  have hv := congrArg Fin.val h; simp only [detBosMode] at hv
  have hd : k1.val * n + s1.val = k2.val * n + s2.val := by omega
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s1.isLt
  have hk : k1 = k2 := Fin.ext <| by
    have h1 : (k1.val * n + s1.val) / n = k1.val := by
      rw [mul_comm k1.val, Nat.mul_add_div hn, Nat.div_eq_of_lt s1.isLt, add_zero]
    have h2 : (k2.val * n + s2.val) / n = k2.val := by
      rw [mul_comm k2.val, Nat.mul_add_div hn, Nat.div_eq_of_lt s2.isLt, add_zero]
    rw [← h1, ← h2, hd]
  subst hk
  exact ⟨rfl, Fin.ext (by omega)⟩

lemma mainClkModeBos_inj {n L_circ : ℕ} {r1 r2 : Fin (totalStepsBos n L_circ + 1)}
    (h : mainClkModeBos r1 = mainClkModeBos r2) : r1 = r2 := by
  have hv := congrArg Fin.val h; simp only [mainClkModeBos] at hv; exact Fin.ext (by omega)

lemma detClkModeBos_inj {n L_circ : ℕ} {k1 k2 s1 s2 : Fin n}
    (h : detClkModeBos (L_circ := L_circ) k1 s1 = detClkModeBos k2 s2) : k1 = k2 ∧ s1 = s2 := by
  have hv := congrArg Fin.val h; simp only [detClkModeBos] at hv
  have hd : k1.val * n + s1.val = k2.val * n + s2.val := by omega
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s1.isLt
  have hk : k1 = k2 := Fin.ext <| by
    have h1 : (k1.val * n + s1.val) / n = k1.val := by
      rw [mul_comm k1.val, Nat.mul_add_div hn, Nat.div_eq_of_lt s1.isLt, add_zero]
    have h2 : (k2.val * n + s2.val) / n = k2.val := by
      rw [mul_comm k2.val, Nat.mul_add_div hn, Nat.div_eq_of_lt s2.isLt, add_zero]
    rw [← h1, ← h2, hd]
  subst hk
  exact ⟨rfl, Fin.ext (by omega)⟩

lemma locModeBos_inj {n L_circ : ℕ} {α1 α2 : Fin 10}
    (h : locModeBos (n := n) (L_circ := L_circ) α1 = locModeBos α2) : α1 = α2 := by
  have hv := congrArg Fin.val h; simp only [locModeBos] at hv; exact Fin.ext (by omega)

lemma isClkModeBos_qModeBos {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    isClkModeBos (qModeBos j m rail) = false := by
  unfold isClkModeBos; have := qModeBos_lt j m rail; simp; omega

lemma isClkModeBos_detBosMode {n L_circ : ℕ} (k s : Fin n) :
    isClkModeBos (detBosMode (L_circ := L_circ) k s) = false := by
  unfold isClkModeBos; have := (detBosMode_bounds (L_circ := L_circ) k s).2; simp; omega

lemma isClkModeBos_mainClkModeBos {n L_circ : ℕ} (r : Fin (totalStepsBos n L_circ + 1)) :
    isClkModeBos (mainClkModeBos r) = true := by
  unfold isClkModeBos; have := mainClkModeBos_bounds r; simp; omega

lemma isClkModeBos_detClkModeBos {n L_circ : ℕ} (k s : Fin n) :
    isClkModeBos (detClkModeBos (L_circ := L_circ) k s) = true := by
  unfold isClkModeBos; have := detClkModeBos_bounds (L_circ := L_circ) k s; simp; omega

lemma isClkModeBos_locModeBos {n L_circ : ℕ} (α : Fin 10) :
    isClkModeBos (locModeBos (n := n) (L_circ := L_circ) α) = false := by
  unfold isClkModeBos; have := locModeBos_bounds (n := n) (L_circ := L_circ) α; simp; omega

/-- Number of independent positive integer energy variables for the bosonic mode layout. -/
def numVarsBos (n L_circ : ℕ) : ℕ := n * (L_circ + 1) + n * n + 10

def qVarBos {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) : Fin (numVarsBos n L_circ) :=
  ⟨j.val * (L_circ + 1) + m.val, by
    unfold numVarsBos
    have hj : j.val + 1 ≤ n := j.isLt
    have hm : m.val < L_circ + 1 := m.isLt
    calc j.val * (L_circ + 1) + m.val < j.val * (L_circ + 1) + (L_circ + 1) := Nat.add_lt_add_left hm _
      _ = (j.val + 1) * (L_circ + 1) := by ring
      _ ≤ n * (L_circ + 1) := Nat.mul_le_mul_right (L_circ + 1) hj
      _ ≤ _ := by omega⟩

def detVarBos {n L_circ : ℕ} (k s : Fin n) : Fin (numVarsBos n L_circ) :=
  ⟨n * (L_circ + 1) + k.val * n + s.val, by
    unfold numVarsBos
    have h1 : k.val * n + s.val < n * n := by
      have hk : k.val + 1 ≤ n := k.isLt; have hs : s.val < n := s.isLt
      calc k.val * n + s.val < k.val * n + n := Nat.add_lt_add_left hs _
        _ = (k.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hk
    omega⟩

def locVarBos {n L_circ : ℕ} (α : Fin 10) : Fin (numVarsBos n L_circ) :=
  ⟨n * (L_circ + 1) + n * n + α.val, by unfold numVarsBos; omega⟩

lemma qVarBos_lt {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) :
    (qVarBos j m).val < n * (L_circ + 1) := by
  simp only [qVarBos]
  have hj : j.val + 1 ≤ n := j.isLt; have hm : m.val < L_circ + 1 := m.isLt
  calc j.val * (L_circ + 1) + m.val < j.val * (L_circ + 1) + (L_circ + 1) := Nat.add_lt_add_left hm _
    _ = (j.val + 1) * (L_circ + 1) := by ring
    _ ≤ n * (L_circ + 1) := Nat.mul_le_mul_right (L_circ + 1) hj

lemma qVarBos_inj {n L_circ : ℕ} {j1 j2 : Fin n} {m1 m2 : Fin (L_circ + 1)}
    (h : qVarBos j1 m1 = qVarBos j2 m2) : j1 = j2 ∧ m1 = m2 := by
  have hv := congrArg Fin.val h; simp only [qVarBos] at hv
  have hj : j1 = j2 := Fin.ext <| by
    have h1 : (j1.val * (L_circ + 1) + m1.val) / (L_circ + 1) = j1.val := by
      rw [mul_comm j1.val, Nat.mul_add_div (Nat.succ_pos L_circ), Nat.div_eq_of_lt m1.isLt, add_zero]
    have h2 : (j2.val * (L_circ + 1) + m2.val) / (L_circ + 1) = j2.val := by
      rw [mul_comm j2.val, Nat.mul_add_div (Nat.succ_pos L_circ), Nat.div_eq_of_lt m2.isLt, add_zero]
    rw [← h1, ← h2, hv]
  subst hj; exact ⟨rfl, Fin.ext (by omega)⟩

lemma detVarBos_bounds {n L_circ : ℕ} (k s : Fin n) :
    n * (L_circ + 1) ≤ (detVarBos (L_circ := L_circ) k s).val ∧
    (detVarBos (L_circ := L_circ) k s).val < n * (L_circ + 1) + n * n := by
  simp only [detVarBos]
  have h1 : k.val * n + s.val < n * n := by
    have hk : k.val + 1 ≤ n := k.isLt; have hs : s.val < n := s.isLt
    calc k.val * n + s.val < k.val * n + n := Nat.add_lt_add_left hs _
      _ = (k.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hk
  omega

lemma detVarBos_inj {n L_circ : ℕ} {k1 k2 s1 s2 : Fin n}
    (h : detVarBos (L_circ := L_circ) k1 s1 = detVarBos k2 s2) : k1 = k2 ∧ s1 = s2 := by
  have hv := congrArg Fin.val h; simp only [detVarBos] at hv
  have hd : k1.val * n + s1.val = k2.val * n + s2.val := by omega
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s1.isLt
  have hk : k1 = k2 := Fin.ext <| by
    have h1 : (k1.val * n + s1.val) / n = k1.val := by
      rw [mul_comm k1.val, Nat.mul_add_div hn, Nat.div_eq_of_lt s1.isLt, add_zero]
    have h2 : (k2.val * n + s2.val) / n = k2.val := by
      rw [mul_comm k2.val, Nat.mul_add_div hn, Nat.div_eq_of_lt s2.isLt, add_zero]
    rw [← h1, ← h2, hd]
  subst hk; exact ⟨rfl, Fin.ext (by omega)⟩

lemma locVarBos_ge {n L_circ : ℕ} (α : Fin 10) :
    n * (L_circ + 1) + n * n ≤ (locVarBos (n := n) (L_circ := L_circ) α).val := by
  simp only [locVarBos]; omega

lemma locVarBos_inj {n L_circ : ℕ} {α1 α2 : Fin 10}
    (h : locVarBos (n := n) (L_circ := L_circ) α1 = locVarBos α2) : α1 = α2 := by
  have hv := congrArg Fin.val h; simp only [locVarBos] at hv; exact Fin.ext (by omega)

lemma qVarBos_ne_detVarBos {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) (k s : Fin n) :
    qVarBos j m ≠ detVarBos (L_circ := L_circ) k s := by
  intro h; have h1 := qVarBos_lt j m; have h2 := (detVarBos_bounds (L_circ := L_circ) k s).1
  rw [h] at h1; omega

lemma qVarBos_ne_locVarBos {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) (α : Fin 10) :
    qVarBos j m ≠ locVarBos (n := n) (L_circ := L_circ) α := by
  intro h; have h1 := qVarBos_lt j m; have h2 := locVarBos_ge (n := n) (L_circ := L_circ) α
  rw [h] at h1; omega

lemma detVarBos_ne_locVarBos {n L_circ : ℕ} (k s : Fin n) (α : Fin 10) :
    detVarBos (L_circ := L_circ) k s ≠ locVarBos (n := n) (L_circ := L_circ) α := by
  intro h; have h1 := (detVarBos_bounds (L_circ := L_circ) k s).2
  have h2 := locVarBos_ge (n := n) (L_circ := L_circ) α; rw [h] at h1; omega

/-- Main clock linear form (relative to the conserved total energy `E_tot`):
    - Stage 1 (`r < n`): `-∑_{j < r} e(j, 0)`
    - Stage 2 (`n ≤ r ≤ n + L_circ`): `-∑_j e(j, genOf (r - n) j)`
    - Stage 3 main (`n + L_circ < r ≤ 2n + L_circ`): `-∑_{j ≥ r - (n + L_circ)} e(j, genOf L_circ j)` -/
def mainClkLinFormBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) : Fin (numVarsBos n L_circ) → ℤ :=
  fun i =>
    if r.val < n then
      -(∑ j : Fin n, if j.val < r.val then unitVec (qVarBos j 0) i else 0)
    else if h2 : r.val ≤ n + L_circ then
      -(∑ j : Fin n, unitVec (qVarBos j (C.genOf ⟨r.val - n, by omega⟩ j)) i)
    else
      -(∑ j : Fin n, if r.val - (n + L_circ) ≤ j.val then
          unitVec (qVarBos j (C.genOf (Fin.last L_circ) j)) i else 0)

/-- Detour clock linear form for `b_{k, s+1}` (active for `k ≤ s`):
    `-2 e(k, f_k) - ∑_{j > k} e(j, f_j) - ∑_{k < u ≤ s} d(k, u)`. -/
def detClkLinFormBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (k s : Fin n) : Fin (numVarsBos n L_circ) → ℤ :=
  fun i =>
    if k.val ≤ s.val then
      -(2 * unitVec (qVarBos k (C.genOf (Fin.last L_circ) k)) i)
      -(∑ j : Fin n, if k.val < j.val then
          unitVec (qVarBos j (C.genOf (Fin.last L_circ) j)) i else 0)
      -(∑ u : Fin n, if k.val < u.val ∧ u.val ≤ s.val then
          unitVec (detVarBos (L_circ := L_circ) k u) i else 0)
    else 0

/-- Linear form of every bosonic eigenmode `p : Fin (modesBos n L_circ)` in the independent
    positive integer variables `Fin (numVarsBos n L_circ)`. -/
def modeLinFormBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (p : Fin (modesBos n L_circ)) : Fin (numVarsBos n L_circ) → ℤ :=
  if h1 : p.val < 2 * n * (L_circ + 1) then
    let qIdx := (p.val / 2) / (L_circ + 1)
    let mIdx := (p.val / 2) % (L_circ + 1)
    if hq : qIdx < n then
      unitVec (qVarBos ⟨qIdx, hq⟩ ⟨mIdx, Nat.mod_lt _ (Nat.succ_pos L_circ)⟩)
    else 0
  else if h2 : p.val < 2 * n * (L_circ + 1) + n * n then
    let idx := p.val - 2 * n * (L_circ + 1)
    if hn : 0 < n then
      have hidx : idx < n * n := by omega
      unitVec (detVarBos (L_circ := L_circ) ⟨idx / n, Nat.div_lt_of_lt_mul hidx⟩ ⟨idx % n, Nat.mod_lt _ hn⟩)
    else 0
  else if h3 : p.val < 2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) then
    mainClkLinFormBos C ⟨p.val - (2 * n * (L_circ + 1) + n * n), by omega⟩
  else if h4 : p.val < 2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n then
    let idx := p.val - (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1))
    if hn : 0 < n then
      have hidx : idx < n * n := by omega
      detClkLinFormBos C ⟨idx / n, Nat.div_lt_of_lt_mul hidx⟩ ⟨idx % n, Nat.mod_lt _ hn⟩
    else 0
  else
    let αIdx := p.val - (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n)
    if hα : αIdx < 10 then unitVec (locVarBos (n := n) (L_circ := L_circ) ⟨αIdx, hα⟩) else 0

lemma modeLinFormBos_qModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    modeLinFormBos C (qModeBos j m rail) = unitVec (qVarBos j m) := by
  have hlt := qModeBos_lt j m rail
  unfold modeLinFormBos; rw [dite_eq_left hlt]
  have hdiv2 : (qModeBos j m rail).val / 2 = j.val * (L_circ + 1) + m.val := by
    simp only [qModeBos]; cases rail <;> simp; omega
  have hj : ((qModeBos j m rail).val / 2) / (L_circ + 1) = j.val := by
    rw [hdiv2, mul_comm j.val, Nat.mul_add_div (Nat.succ_pos L_circ), Nat.div_eq_of_lt m.isLt, add_zero]
  have hm : ((qModeBos j m rail).val / 2) % (L_circ + 1) = m.val := by
    rw [hdiv2, mul_comm j.val, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
  have hqn : ((qModeBos j m rail).val / 2) / (L_circ + 1) < n := by rw [hj]; exact j.isLt
  rw [dite_eq_left hqn]
  congr 1; exact congrArg₂ qVarBos (Fin.ext hj) (Fin.ext hm)

lemma modeLinFormBos_detBosMode {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (k s : Fin n) :
    modeLinFormBos C (detBosMode k s) = unitVec (detVarBos (L_circ := L_circ) k s) := by
  have hb := detBosMode_bounds (L_circ := L_circ) k s
  unfold modeLinFormBos; rw [dite_eq_right (by omega), dite_eq_left hb.2]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  rw [dite_eq_left hn]
  dsimp only
  have hsub : (detBosMode (L_circ := L_circ) k s).val - 2 * n * (L_circ + 1) = k.val * n + s.val := by
    simp only [detBosMode]; omega
  have hk : (k.val * n + s.val) / n = k.val := by
    rw [mul_comm k.val, Nat.mul_add_div hn, Nat.div_eq_of_lt s.isLt, add_zero]
  have hs : (k.val * n + s.val) % n = s.val := by
    rw [mul_comm k.val, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  congr 1
  exact congrArg₂ (detVarBos (L_circ := L_circ)) (Fin.ext (by simp [hsub, hk])) (Fin.ext (by simp [hsub, hs]))

lemma modeLinFormBos_mainClkModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) :
    modeLinFormBos C (mainClkModeBos r) = mainClkLinFormBos C r := by
  have hb := mainClkModeBos_bounds r
  unfold modeLinFormBos; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hb.2]
  congr 1; apply Fin.ext; simp only [mainClkModeBos]; omega

lemma modeLinFormBos_detClkModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (k s : Fin n) :
    modeLinFormBos C (detClkModeBos k s) = detClkLinFormBos C k s := by
  have hb := detClkModeBos_bounds (L_circ := L_circ) k s
  unfold modeLinFormBos; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hb.2]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  rw [dite_eq_left hn]
  dsimp only
  have hsub : (detClkModeBos (L_circ := L_circ) k s).val -
      (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1)) = k.val * n + s.val := by
    simp only [detClkModeBos]; omega
  have hk : (k.val * n + s.val) / n = k.val := by
    rw [mul_comm k.val, Nat.mul_add_div hn, Nat.div_eq_of_lt s.isLt, add_zero]
  have hs : (k.val * n + s.val) % n = s.val := by
    rw [mul_comm k.val, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  exact congrArg₂ (detClkLinFormBos C) (Fin.ext (by simp [hsub, hk])) (Fin.ext (by simp [hsub, hs]))

lemma modeLinFormBos_locModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (α : Fin 10) :
    modeLinFormBos C (locModeBos α) = unitVec (locVarBos (n := n) (L_circ := L_circ) α) := by
  have hb := locModeBos_bounds (n := n) (L_circ := L_circ) α
  unfold modeLinFormBos
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  have hsub : (locModeBos (n := n) (L_circ := L_circ) α).val -
      (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n) = α.val := by
    simp only [locModeBos]; omega
  rw [dite_eq_left (by rw [hsub]; exact α.isLt)]
  congr 1; exact congrArg locVarBos (Fin.ext hsub)

/-- **Part 1c — Constructive Strictly Positive Polynomial Non-Resonant Bosonic Energy Assignment
    (`exists_boson_positive_energies`):**
    For any `ValidBankedCircuit n L_circ`, there exist **strictly positive** integer energies
    `k : Fin N → ℕ` and conserved total trajectory energy `E_tot : ℕ` such that:
    1. Every mode has `1 ≤ k p ≤ (2 * n + 5) * (2 * N^3 + N^4 + N^6 + 1) + 1` (strictly positive
       and polynomially bounded in `n, L_circ`!),
    2. Clock–nonclock energy separation: every clock mode `c` strictly exceeds any 3-mode sum of
       non-clock modes (`k q1 + k q2 + k q3 < k c`), ruling out all localized-mode (`locModeBos`)
       resonances in 3-wave, 4-wave, and 6-wave terms!
    3. For every clock mode `c`, `k c` equals `E_tot + ∑ i, modeLinFormBos C c i * v i` (so all
       Stage 1, Stage 2, Stage 3 main, and Stage 3 detour transitions are exact-energy-conserving!),
    4. Every 3-wave (`k c1 - k c2 ± k q = 0`), 4-wave (`(k c1 - k c2) + (k q1 - k q2) = 0`), and
       6-wave (`(k c1 - k c2) + (k q1 - k q2) + (k q3 - k q4) = 0`) energy balance holds
       if and only if the corresponding integer linear form vanishes identically! -/
theorem exists_boson_positive_energies {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    let N := modesBos n L_circ
    ∃ (k : Fin N → ℕ) (E_tot : ℕ),
      (∀ p : Fin N, 1 ≤ k p ∧ k p ≤ (2 * n + 5) * (2 * N ^ 3 + N ^ 4 + N ^ 6 + 1) + 1) ∧
      (∀ c q1 q2 q3 : Fin N, isClkModeBos c = true →
        isClkModeBos q1 = false → isClkModeBos q2 = false → isClkModeBos q3 = false →
        k q1 + k q2 + k q3 < k c) ∧
      k (mainClkModeBos 0) = E_tot ∧
      k (mainClkModeBos (Fin.last (totalStepsBos n L_circ))) = E_tot ∧
      (∀ c1 c2 q : Fin N, isClkModeBos c1 = true → isClkModeBos c2 = true → isClkModeBos q = false →
        (((k c1 : ℤ) - k c2 + k q = 0 ↔
          ∀ i, modeLinFormBos C c1 i - modeLinFormBos C c2 i + modeLinFormBos C q i = 0) ∧
         ((k c1 : ℤ) - k c2 - k q = 0 ↔
          ∀ i, modeLinFormBos C c1 i - modeLinFormBos C c2 i - modeLinFormBos C q i = 0))) ∧
      (∀ c1 c2 q1 q2 : Fin N,
        isClkModeBos c1 = true → isClkModeBos c2 = true →
        isClkModeBos q1 = false → isClkModeBos q2 = false →
        (((k c1 : ℤ) - k c2) + ((k q1 : ℤ) - k q2) = 0 ↔
          ∀ i, (modeLinFormBos C c1 i - modeLinFormBos C c2 i) +
               (modeLinFormBos C q1 i - modeLinFormBos C q2 i) = 0)) ∧
      (∀ c1 c2 q1 q2 q3 q4 : Fin N,
        isClkModeBos c1 = true → isClkModeBos c2 = true →
        isClkModeBos q1 = false → isClkModeBos q2 = false →
        isClkModeBos q3 = false → isClkModeBos q4 = false →
        (((k c1 : ℤ) - k c2) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) = 0 ↔
          ∀ i, (modeLinFormBos C c1 i - modeLinFormBos C c2 i) +
               ((modeLinFormBos C q1 i - modeLinFormBos C q2 i) +
                (modeLinFormBos C q3 i - modeLinFormBos C q4 i)) = 0)) := by
  classical
  intro N
  let U : Finset (Fin N) := Finset.univ
  let F3p : Finset (Fin (numVarsBos n L_circ) → ℤ) :=
    ((U ×ˢ U ×ˢ U).image fun t => fun i =>
      modeLinFormBos C t.1 i - modeLinFormBos C t.2.1 i + modeLinFormBos C t.2.2 i).filter (· ≠ 0)
  let F3m : Finset (Fin (numVarsBos n L_circ) → ℤ) :=
    ((U ×ˢ U ×ˢ U).image fun t => fun i =>
      modeLinFormBos C t.1 i - modeLinFormBos C t.2.1 i - modeLinFormBos C t.2.2 i).filter (· ≠ 0)
  let F4 : Finset (Fin (numVarsBos n L_circ) → ℤ) :=
    ((U ×ˢ U ×ˢ U ×ˢ U).image fun t => fun i =>
      (modeLinFormBos C t.1 i - modeLinFormBos C t.2.1 i) +
      (modeLinFormBos C t.2.2.1 i - modeLinFormBos C t.2.2.2 i)).filter (· ≠ 0)
  let F6 : Finset (Fin (numVarsBos n L_circ) → ℤ) :=
    ((U ×ˢ U ×ˢ U ×ˢ U ×ˢ U ×ˢ U).image fun t => fun i =>
      (modeLinFormBos C t.1 i - modeLinFormBos C t.2.1 i) +
      ((modeLinFormBos C t.2.2.1 i - modeLinFormBos C t.2.2.2.1 i) +
       (modeLinFormBos C t.2.2.2.2.1 i - modeLinFormBos C t.2.2.2.2.2 i))).filter (· ≠ 0)
  let F := F3p ∪ F3m ∪ F4 ∪ F6
  have hF_nz : ∀ c ∈ F, ∃ i, c i ≠ 0 := by
    intro c hc
    have hne : c ≠ 0 := by
      simp only [F, F3p, F3m, F4, F6, Finset.mem_union, Finset.mem_filter] at hc
      rcases hc with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hF_card : F.card ≤ 2 * N ^ 3 + N ^ 4 + N ^ 6 := by
    have h3p : F3p.card ≤ N ^ 3 :=
      (Finset.card_filter_le _ _).trans <| (Finset.card_image_le).trans_eq <| by
        simp [U]; ring
    have h3m : F3m.card ≤ N ^ 3 :=
      (Finset.card_filter_le _ _).trans <| (Finset.card_image_le).trans_eq <| by
        simp [U]; ring
    have h4 : F4.card ≤ N ^ 4 :=
      (Finset.card_filter_le _ _).trans <| (Finset.card_image_le).trans_eq <| by
        simp [U]; ring
    have h6 : F6.card ≤ N ^ 6 :=
      (Finset.card_filter_le _ _).trans <| (Finset.card_image_le).trans_eq <| by
        simp [U]; ring
    have hu1 := Finset.card_union_le (F3p ∪ F3m ∪ F4) F6
    have hu2 := Finset.card_union_le (F3p ∪ F3m) F4
    have hu3 := Finset.card_union_le F3p F3m
    change (F3p ∪ F3m ∪ F4 ∪ F6).card ≤ _
    omega
  obtain ⟨v, hv_bnd, hv_nz⟩ := exists_nonresonant_integer_assignment (numVarsBos n L_circ) F hF_nz
  let E_max : ℕ := 2 * N ^ 3 + N ^ 4 + N ^ 6 + 1
  have hv_le : ∀ i, 1 ≤ v i ∧ v i ≤ E_max := fun i => ⟨(hv_bnd i).1, by have := (hv_bnd i).2; omega⟩
  let E_tot : ℕ := (2 * n + 5) * E_max + 1
  -- Evaluate each linear form against v
  let evalF : Fin N → ℤ := fun p => ∑ i : Fin (numVarsBos n L_circ), modeLinFormBos C p i * (v i : ℤ)
  have heval_unit : ∀ x : Fin (numVarsBos n L_circ),
      ∑ i : Fin (numVarsBos n L_circ), unitVec x i * (v i : ℤ) = (v x : ℤ) := fun x => by
    rw [Finset.sum_eq_single x]
    · simp [unitVec]
    · intro i _ hix; simp [unitVec, hix]
    · intro h; exact absurd (Finset.mem_univ x) h
  have heval_nonclk : ∀ p : Fin N, isClkModeBos p = false → 1 ≤ evalF p ∧ evalF p ≤ (E_max : ℤ) := by
    intro p hp
    rcases modeBos_cases p with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨r, rfl⟩ | ⟨k, s, rfl⟩ | ⟨α, rfl⟩
    · simp only [evalF, modeLinFormBos_qModeBos, heval_unit]
      exact ⟨by exact_mod_cast (hv_le (qVarBos j m)).1, by exact_mod_cast (hv_le (qVarBos j m)).2⟩
    · simp only [evalF, modeLinFormBos_detBosMode, heval_unit]
      exact ⟨by exact_mod_cast (hv_le (detVarBos k s)).1, by exact_mod_cast (hv_le (detVarBos k s)).2⟩
    · rw [isClkModeBos_mainClkModeBos] at hp; cases hp
    · rw [isClkModeBos_detClkModeBos] at hp; cases hp
    · simp only [evalF, modeLinFormBos_locModeBos, heval_unit]
      exact ⟨by exact_mod_cast (hv_le (locVarBos α)).1, by exact_mod_cast (hv_le (locVarBos α)).2⟩
  have heval_clk : ∀ p : Fin N, isClkModeBos p = true →
      -((2 * n + 1 : ℕ) : ℤ) * (E_max : ℤ) ≤ evalF p ∧ evalF p ≤ 0 := by
    intro p hp
    rcases modeBos_cases p with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨r, rfl⟩ | ⟨k, s, rfl⟩ | ⟨α, rfl⟩
    · rw [isClkModeBos_qModeBos] at hp; cases hp
    · rw [isClkModeBos_detBosMode] at hp; cases hp
    · simp only [evalF, modeLinFormBos_mainClkModeBos, mainClkLinFormBos]
      split_ifs with h1 h2
      · have hsum : ∑ i : Fin (numVarsBos n L_circ),
            -(∑ j : Fin n, if j.val < r.val then unitVec (qVarBos j 0) i else 0) * (v i : ℤ) =
            -(∑ j : Fin n, if j.val < r.val then (v (qVarBos j 0) : ℤ) else 0) := by
          simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · exact heval_unit _
          · simp
        rw [hsum]
        have hlo : ∑ j : Fin n, (if j.val < r.val then (v (qVarBos j 0) : ℤ) else 0) ≤ (n : ℤ) * (E_max : ℤ) := by
          calc ∑ j : Fin n, (if j.val < r.val then (v (qVarBos j 0) : ℤ) else 0)
              ≤ ∑ _j : Fin n, (E_max : ℤ) := Finset.sum_le_sum fun j _ => by
                split_ifs; exact_mod_cast (hv_le _).2; exact Nat.cast_nonneg _
            _ = (n : ℤ) * (E_max : ℤ) := by simp
        have hhi : 0 ≤ ∑ j : Fin n, (if j.val < r.val then (v (qVarBos j 0) : ℤ) else 0) :=
          Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
        have hE : (0 : ℤ) ≤ E_max := Nat.cast_nonneg _
        push_cast; constructor <;> nlinarith
      · have hsum : ∑ i : Fin (numVarsBos n L_circ),
            -(∑ j : Fin n, unitVec (qVarBos j (C.genOf ⟨r.val - n, by omega⟩ j)) i) * (v i : ℤ) =
            -(∑ j : Fin n, (v (qVarBos j (C.genOf ⟨r.val - n, by omega⟩ j)) : ℤ)) := by
          simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => heval_unit _
        rw [hsum]
        have hlo : ∑ j : Fin n, (v (qVarBos j (C.genOf ⟨r.val - n, by omega⟩ j)) : ℤ) ≤ (n : ℤ) * (E_max : ℤ) := by
          calc ∑ j : Fin n, (v (qVarBos j (C.genOf ⟨r.val - n, by omega⟩ j)) : ℤ)
              ≤ ∑ _j : Fin n, (E_max : ℤ) := Finset.sum_le_sum fun j _ => by exact_mod_cast (hv_le _).2
            _ = (n : ℤ) * (E_max : ℤ) := by simp
        have hhi : 0 ≤ ∑ j : Fin n, (v (qVarBos j (C.genOf ⟨r.val - n, by omega⟩ j)) : ℤ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hE : (0 : ℤ) ≤ E_max := Nat.cast_nonneg _
        push_cast; constructor <;> nlinarith
      · have hsum : ∑ i : Fin (numVarsBos n L_circ),
            -(∑ j : Fin n, if r.val - (n + L_circ) ≤ j.val then
                unitVec (qVarBos j (C.genOf (Fin.last L_circ) j)) i else 0) * (v i : ℤ) =
            -(∑ j : Fin n, if r.val - (n + L_circ) ≤ j.val then
                (v (qVarBos j (C.genOf (Fin.last L_circ) j)) : ℤ) else 0) := by
          simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · exact heval_unit _
          · simp
        rw [hsum]
        have hlo : ∑ j : Fin n, (if r.val - (n + L_circ) ≤ j.val then
            (v (qVarBos j (C.genOf (Fin.last L_circ) j)) : ℤ) else 0) ≤ (n : ℤ) * (E_max : ℤ) := by
          calc _ ≤ ∑ _j : Fin n, (E_max : ℤ) := Finset.sum_le_sum fun j _ => by
                split_ifs; exact_mod_cast (hv_le _).2; exact Nat.cast_nonneg _
            _ = (n : ℤ) * (E_max : ℤ) := by simp
        have hhi : 0 ≤ ∑ j : Fin n, (if r.val - (n + L_circ) ≤ j.val then
            (v (qVarBos j (C.genOf (Fin.last L_circ) j)) : ℤ) else 0) :=
          Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
        have hE : (0 : ℤ) ≤ E_max := Nat.cast_nonneg _
        push_cast; constructor <;> nlinarith
    · simp only [evalF, modeLinFormBos_detClkModeBos, detClkLinFormBos]
      split_ifs with hks
      · have hsum : ∑ i : Fin (numVarsBos n L_circ),
            (-(2 * unitVec (qVarBos k (C.genOf (Fin.last L_circ) k)) i)
             - (∑ j : Fin n, if k.val < j.val then unitVec (qVarBos j (C.genOf (Fin.last L_circ) j)) i else 0)
             - (∑ u : Fin n, if k.val < u.val ∧ u.val ≤ s.val then unitVec (detVarBos (L_circ := L_circ) k u) i else 0)) * (v i : ℤ) =
            -(2 * (v (qVarBos k (C.genOf (Fin.last L_circ) k)) : ℤ))
            - (∑ j : Fin n, if k.val < j.val then (v (qVarBos j (C.genOf (Fin.last L_circ) j)) : ℤ) else 0)
            - (∑ u : Fin n, if k.val < u.val ∧ u.val ≤ s.val then (v (detVarBos (L_circ := L_circ) k u) : ℤ) else 0) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib, mul_assoc,
            ← Finset.mul_sum, heval_unit]
          congr 1
          · congr 1
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs; exact heval_unit _; simp
          · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            split_ifs; exact heval_unit _; simp
        rw [hsum]
        have hv1 : (v (qVarBos k (C.genOf (Fin.last L_circ) k)) : ℤ) ≤ E_max := by exact_mod_cast (hv_le _).2
        have hlo1 : ∑ j : Fin n, (if k.val < j.val then (v (qVarBos j (C.genOf (Fin.last L_circ) j)) : ℤ) else 0) ≤
            ((n - 1 : ℕ) : ℤ) * (E_max : ℤ) := by
          have hk_out : ∑ j : Fin n, (if k.val < j.val then (v (qVarBos j (C.genOf (Fin.last L_circ) j)) : ℤ) else 0) =
              ∑ j ∈ Finset.univ.erase k, (if k.val < j.val then (v (qVarBos j (C.genOf (Fin.last L_circ) j)) : ℤ) else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; simp
          rw [hk_out]
          calc _ ≤ ∑ _j ∈ Finset.univ.erase k, (E_max : ℤ) := Finset.sum_le_sum fun j _ => by
                split_ifs; exact_mod_cast (hv_le _).2; exact Nat.cast_nonneg _
            _ = ((n - 1 : ℕ) : ℤ) * (E_max : ℤ) := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
        have hlo2 : ∑ u : Fin n, (if k.val < u.val ∧ u.val ≤ s.val then (v (detVarBos (L_circ := L_circ) k u) : ℤ) else 0) ≤
            ((n - 1 : ℕ) : ℤ) * (E_max : ℤ) := by
          have hk_out : ∑ u : Fin n, (if k.val < u.val ∧ u.val ≤ s.val then (v (detVarBos (L_circ := L_circ) k u) : ℤ) else 0) =
              ∑ u ∈ Finset.univ.erase k, (if k.val < u.val ∧ u.val ≤ s.val then (v (detVarBos (L_circ := L_circ) k u) : ℤ) else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; simp
          rw [hk_out]
          calc _ ≤ ∑ _u ∈ Finset.univ.erase k, (E_max : ℤ) := Finset.sum_le_sum fun u _ => by
                split_ifs; exact_mod_cast (hv_le _).2; exact Nat.cast_nonneg _
            _ = ((n - 1 : ℕ) : ℤ) * (E_max : ℤ) := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
        have hhi1 : 0 ≤ ∑ j : Fin n, (if k.val < j.val then (v (qVarBos j (C.genOf (Fin.last L_circ) j)) : ℤ) else 0) :=
          Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
        have hhi2 : 0 ≤ ∑ u : Fin n, (if k.val < u.val ∧ u.val ≤ s.val then (v (detVarBos (L_circ := L_circ) k u) : ℤ) else 0) :=
          Finset.sum_nonneg fun u _ => by split_ifs <;> positivity
        have hnn0 : (0 : ℤ) ≤ (v (qVarBos k (C.genOf (Fin.last L_circ) k)) : ℤ) := Nat.cast_nonneg _
        have hE : (0 : ℤ) ≤ E_max := Nat.cast_nonneg _
        have hn1 : ((n - 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.sub_le n 1
        have hnm : ((n - 1 : ℕ) : ℤ) * (E_max : ℤ) ≤ (n : ℤ) * (E_max : ℤ) :=
          mul_le_mul_of_nonneg_right hn1 hE
        have h2n : 2 * (E_max : ℤ) + ((n - 1 : ℕ) : ℤ) * (E_max : ℤ) + ((n - 1 : ℕ) : ℤ) * (E_max : ℤ) ≤
            ((2 * n + 1 : ℕ) : ℤ) * (E_max : ℤ) := by
          have hn_pos : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
          have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          rw [hsub]; push_cast; nlinarith
        constructor <;> linarith
      · simp only [zero_mul, Finset.sum_const_zero]
        have hnn : (0 : ℤ) ≤ ((2 * n + 1 : ℕ) : ℤ) * (E_max : ℤ) := by positivity
        exact ⟨by linarith, le_rfl⟩
    · rw [isClkModeBos_locModeBos] at hp; cases hp
  let kZ : Fin N → ℤ := fun p => if isClkModeBos p then (E_tot : ℤ) + evalF p else evalF p
  have hkZ_pos : ∀ p : Fin N, 1 ≤ kZ p ∧ kZ p ≤ (E_tot : ℤ) := by
    intro p
    dsimp only [kZ]
    cases hp : isClkModeBos p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨h1, h2⟩ := heval_nonclk p hp
      have hEt : (E_max : ℤ) ≤ (E_tot : ℤ) := by dsimp only [E_tot]; push_cast; nlinarith
      exact ⟨h1, le_trans h2 hEt⟩
    · simp only [↓reduceIte]
      have ⟨h1, h2⟩ := heval_clk p hp
      have hE : (0 : ℤ) ≤ E_max := Nat.cast_nonneg _
      have hEt : (E_tot : ℤ) = ((2 * n + 5 : ℕ) : ℤ) * (E_max : ℤ) + 1 := by dsimp only [E_tot]; push_cast; ring
      rw [hEt]; push_cast at h1 ⊢; constructor <;> nlinarith
  let k : Fin N → ℕ := fun p => (kZ p).toNat
  have hk_cast : ∀ p : Fin N, (k p : ℤ) = kZ p := fun p => Int.toNat_of_nonneg (by linarith [(hkZ_pos p).1])
  refine ⟨k, E_tot, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have ⟨h1, h2⟩ := hkZ_pos p
    rw [← hk_cast p] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · intro c q1 q2 q3 hc hq1 hq2 hq3
    have hq1_le : (k q1 : ℤ) ≤ (E_max : ℤ) := by rw [hk_cast]; simp [kZ, hq1]; exact (heval_nonclk q1 hq1).2
    have hq2_le : (k q2 : ℤ) ≤ (E_max : ℤ) := by rw [hk_cast]; simp [kZ, hq2]; exact (heval_nonclk q2 hq2).2
    have hq3_le : (k q3 : ℤ) ≤ (E_max : ℤ) := by rw [hk_cast]; simp [kZ, hq3]; exact (heval_nonclk q3 hq3).2
    have hc_ge : 4 * (E_max : ℤ) + 1 ≤ (k c : ℤ) := by
      rw [hk_cast]; simp only [kZ, hc, ↓reduceIte]
      have h1 := (heval_clk c hc).1
      have hEt : (E_tot : ℤ) = ((2 * n + 5 : ℕ) : ℤ) * (E_max : ℤ) + 1 := by dsimp only [E_tot]; push_cast; ring
      rw [hEt]; push_cast at h1 ⊢; linarith
    have hE : (0 : ℤ) ≤ (E_max : ℤ) := Nat.cast_nonneg _
    omega
  · have hlin0 : ∀ i, mainClkLinFormBos C 0 i = 0 := fun i => by
      unfold mainClkLinFormBos
      by_cases h1 : (0 : Fin (totalStepsBos n L_circ + 1)).val < n
      · rw [ite_eq_left h1]; simp
      · have hn0 : n = 0 := by simp at h1; omega
        subst hn0; simp
    have h0 : kZ (mainClkModeBos 0) = (E_tot : ℤ) := by
      dsimp only [kZ, evalF]
      rw [isClkModeBos_mainClkModeBos, ite_eq_left rfl, modeLinFormBos_mainClkModeBos]
      simp [hlin0]
    have h1 := hk_cast (mainClkModeBos 0); rw [h0] at h1; exact_mod_cast h1
  · have hlinM : ∀ i, mainClkLinFormBos C (Fin.last (totalStepsBos n L_circ)) i = 0 := fun i => by
      unfold mainClkLinFormBos
      by_cases hn0 : n = 0
      · subst hn0; simp [totalStepsBos]
      · have h1 : ¬((Fin.last (totalStepsBos n L_circ)).val < n) := by simp [totalStepsBos]; omega
        have h2 : ¬((Fin.last (totalStepsBos n L_circ)).val ≤ n + L_circ) := by simp [totalStepsBos]; omega
        rw [ite_eq_right h1, dite_eq_right h2]
        refine neg_eq_zero.mpr (Finset.sum_eq_zero fun j _ => ite_eq_right ?_)
        simp [totalStepsBos]; omega
    have hM : kZ (mainClkModeBos (Fin.last (totalStepsBos n L_circ))) = (E_tot : ℤ) := by
      dsimp only [kZ, evalF]
      rw [isClkModeBos_mainClkModeBos, ite_eq_left rfl, modeLinFormBos_mainClkModeBos]
      simp [hlinM]
    have h1 := hk_cast (mainClkModeBos (Fin.last (totalStepsBos n L_circ))); rw [hM] at h1; exact_mod_cast h1
  · intro c1 c2 q hc1 hc2 hq
    have hd1 : (k c1 : ℤ) - k c2 + k q =
        ∑ i : Fin (numVarsBos n L_circ), (modeLinFormBos C c1 i - modeLinFormBos C c2 i + modeLinFormBos C q i) * (v i : ℤ) := by
      rw [hk_cast, hk_cast, hk_cast]; simp only [kZ, hc1, hc2, hq, ↓reduceIte, Bool.false_eq_true, evalF]
      simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    have hd2 : (k c1 : ℤ) - k c2 - k q =
        ∑ i : Fin (numVarsBos n L_circ), (modeLinFormBos C c1 i - modeLinFormBos C c2 i - modeLinFormBos C q i) * (v i : ℤ) := by
      rw [hk_cast, hk_cast, hk_cast]; simp only [kZ, hc1, hc2, hq, ↓reduceIte, Bool.false_eq_true, evalF]
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    constructor
    · rw [hd1]; constructor
      · intro h0; by_contra hne
        have hfne : (fun i => modeLinFormBos C c1 i - modeLinFormBos C c2 i + modeLinFormBos C q i) ≠ 0 := by
          intro heq; apply hne; intro i; exact congrFun heq i
        have hmem : (fun i => modeLinFormBos C c1 i - modeLinFormBos C c2 i + modeLinFormBos C q i) ∈ F := by
          simp only [F, F3p, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
          left; left; left; exact ⟨⟨(c1, c2, q), by simp [U], rfl⟩, hfne⟩
        exact hv_nz _ hmem h0
      · intro hall; simp [hall]
    · rw [hd2]; constructor
      · intro h0; by_contra hne
        have hfne : (fun i => modeLinFormBos C c1 i - modeLinFormBos C c2 i - modeLinFormBos C q i) ≠ 0 := by
          intro heq; apply hne; intro i; exact congrFun heq i
        have hmem : (fun i => modeLinFormBos C c1 i - modeLinFormBos C c2 i - modeLinFormBos C q i) ∈ F := by
          simp only [F, F3m, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
          left; left; right; exact ⟨⟨(c1, c2, q), by simp [U], rfl⟩, hfne⟩
        exact hv_nz _ hmem h0
      · intro hall; simp [hall]
  · intro c1 c2 q1 q2 hc1 hc2 hq1 hq2
    have hd : ((k c1 : ℤ) - k c2) + ((k q1 : ℤ) - k q2) =
        ∑ i : Fin (numVarsBos n L_circ),
          ((modeLinFormBos C c1 i - modeLinFormBos C c2 i) +
           (modeLinFormBos C q1 i - modeLinFormBos C q2 i)) * (v i : ℤ) := by
      rw [hk_cast, hk_cast, hk_cast, hk_cast]
      simp only [kZ, hc1, hc2, hq1, hq2, ↓reduceIte, Bool.false_eq_true, evalF]
      simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    rw [hd]; constructor
    · intro h0; by_contra hne
      have hfne : (fun i => (modeLinFormBos C c1 i - modeLinFormBos C c2 i) +
          (modeLinFormBos C q1 i - modeLinFormBos C q2 i)) ≠ 0 := by
        intro heq; apply hne; intro i; exact congrFun heq i
      have hmem : (fun i => (modeLinFormBos C c1 i - modeLinFormBos C c2 i) +
          (modeLinFormBos C q1 i - modeLinFormBos C q2 i)) ∈ F := by
        simp only [F, F4, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
        left; right; exact ⟨⟨(c1, c2, q1, q2), by simp [U], rfl⟩, hfne⟩
      exact hv_nz _ hmem h0
    · intro hall; simp [hall]
  · intro c1 c2 q1 q2 q3 q4 hc1 hc2 hq1 hq2 hq3 hq4
    have hd : ((k c1 : ℤ) - k c2) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) =
        ∑ i : Fin (numVarsBos n L_circ),
          ((modeLinFormBos C c1 i - modeLinFormBos C c2 i) +
           ((modeLinFormBos C q1 i - modeLinFormBos C q2 i) +
            (modeLinFormBos C q3 i - modeLinFormBos C q4 i))) * (v i : ℤ) := by
      rw [hk_cast, hk_cast, hk_cast, hk_cast, hk_cast, hk_cast]
      simp only [kZ, hc1, hc2, hq1, hq2, hq3, hq4, ↓reduceIte, Bool.false_eq_true, evalF]
      simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    rw [hd]; constructor
    · intro h0; by_contra hne
      have hfne : (fun i => (modeLinFormBos C c1 i - modeLinFormBos C c2 i) +
          ((modeLinFormBos C q1 i - modeLinFormBos C q2 i) +
           (modeLinFormBos C q3 i - modeLinFormBos C q4 i))) ≠ 0 := by
        intro heq; apply hne; intro i; exact congrFun heq i
      have hmem : (fun i => (modeLinFormBos C c1 i - modeLinFormBos C c2 i) +
          ((modeLinFormBos C q1 i - modeLinFormBos C q2 i) +
           (modeLinFormBos C q3 i - modeLinFormBos C q4 i))) ∈ F := by
        simp only [F, F6, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
        right; exact ⟨⟨(c1, c2, q1, q2, q3, q4), by simp [U], rfl⟩, hfne⟩
      exact hv_nz _ hmem h0
    · intro hall; simp [hall]

/-- Exact 12-channel disjoint star-graph single-particle Hamiltonian realization with
    zero bath–bath couplings, zero inter-impurity couplings, and strictly unhybridized
    singleton channels (for `d_in` and `d_out`). -/
theorem exists_disjoint_star_graph_channels_12 {N : ℕ}
    (ε : Fin N → ℝ) (chan : Fin N → Fin 12) (η : Fin 12 → Fin N → ℝ)
    (hsupp : ∀ α p, chan p ≠ α → η α p = 0)
    (hunit : ∀ α, ∑ p : Fin N, (η α p) ^ 2 = 1)
    (hnonempty : ∀ α, ∃ p : Fin N, chan p = α) :
    ∃ (impIdx : Fin 12 → Fin N) (W h_quad : Matrix (Fin N) (Fin N) ℂ),
      Function.Injective impIdx ∧
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      h_quad = W * Matrix.diagonal (fun p => (ε p : ℂ)) * Wᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W (impIdx α) p = (η α p : ℂ)) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β, j ≠ impIdx β) → h_quad i j = 0) ∧
      (∀ α β : Fin 12, α ≠ β → h_quad (impIdx α) (impIdx β) = 0) ∧
      (∀ (α : Fin 12) (p₀ : Fin N), (∀ p, chan p = α ↔ p = p₀) →
        impIdx α = p₀ ∧ ∀ j : Fin N, j ≠ p₀ → h_quad p₀ j = 0) := by
  let S : Fin 12 → Finset (Fin N) := fun α => Finset.univ.filter fun p => chan p = α
  have hS_pos : ∀ α, 0 < (S α).card := fun α => by
    obtain ⟨p, hp⟩ := hnonempty α
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let m : Fin 12 → ℕ := fun α => (S α).card - 1
  have hm_eq : ∀ α, m α + 1 = (S α).card := fun α => Nat.sub_add_cancel (hS_pos α)
  let e : ∀ α : Fin 12, Fin (m α + 1) ≃ {p : Fin N // p ∈ S α} := fun α =>
    Classical.choice ⟨(Fintype.equivFinOfCardEq (by simp [hm_eq α])).symm⟩
  have he_chan : ∀ α (k : Fin (m α + 1)), chan (e α k).1 = α := fun α k =>
    (Finset.mem_filter.mp (e α k).2).2
  have hchan_star : ∀ α : Fin 12,
      ∃ (Wα hα : Matrix (Fin (m α + 1)) (Fin (m α + 1)) ℂ),
        Wα * Wαᴴ = 1 ∧ Wαᴴ * Wα = 1 ∧
        hα = Wα * Matrix.diagonal (fun k => (ε (e α k).1 : ℂ)) * Wαᴴ ∧
        (∀ k, Wα 0 k = (η α (e α k).1 : ℂ)) ∧
        (∀ i j : Fin (m α), i ≠ j → hα i.succ j.succ = 0) := fun α => by
    have hunitα : ∑ k : Fin (m α + 1), (η α (e α k).1) ^ 2 = 1 := by
      have h1 : ∑ k : Fin (m α + 1), (η α (e α k).1) ^ 2 = ∑ p : {p : Fin N // p ∈ S α}, (η α p.1) ^ 2 :=
        Equiv.sum_comp (e α) (fun p : {p : Fin N // p ∈ S α} => (η α p.1) ^ 2)
      have h2 : ∑ p : {p : Fin N // p ∈ S α}, (η α p.1) ^ 2 = ∑ p ∈ S α, (η α p) ^ 2 :=
        Finset.sum_coe_sort (S α) (fun p => (η α p) ^ 2)
      rw [h1, h2, ← hunit α]
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      have hne : chan p ≠ α := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
      simp [hsupp α p hne]
    obtain ⟨Wα, hα, hW2, hW1, _, hdiag, hrow0, hbath0⟩ :=
      exists_star_graph_channel (fun k => ε (e α k).1) (fun k => η α (e α k).1) hunitα
    exact ⟨Wα, hα, hW2, hW1, hdiag, hrow0, hbath0⟩
  choose Wα hα hW2 hW1 hdiag hrow0 hbath0 using hchan_star
  let W : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j =>
    ∑ α : Fin 12,
      if hi : i ∈ S α then
        if hj : j ∈ S α then Wα α ((e α).symm ⟨i, hi⟩) ((e α).symm ⟨j, hj⟩) else 0
      else 0
  have hW_block : ∀ α (k1 k2 : Fin (m α + 1)), W (e α k1).1 (e α k2).1 = Wα α k1 k2 := by
    intro α k1 k2; dsimp only [W, Matrix.of_apply]
    rw [Finset.sum_eq_single α]
    · rw [dite_eq_left (e α k1).2, dite_eq_left (e α k2).2]; simp
    · intro β _ hβα
      have hnot : (e α k1).1 ∉ S β := fun h => hβα ((Finset.mem_filter.mp h).2.symm.trans (he_chan α k1))
      rw [dite_eq_right hnot]
    · intro h; exact absurd (Finset.mem_univ α) h
  have hW_off : ∀ i j : Fin N, chan i ≠ chan j → W i j = 0 := by
    intro i j hne; dsimp only [W, Matrix.of_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hi : i ∈ S α
    · rw [dite_eq_left hi]
      have hj : j ∉ S α := fun h => hne ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp h).2.symm)
      rw [dite_eq_right hj]
    · rw [dite_eq_right hi]
  have hsum_split : ∀ (α : Fin 12) (f : Fin N → ℂ), (∀ p, chan p ≠ α → f p = 0) →
      ∑ p : Fin N, f p = ∑ k : Fin (m α + 1), f (e α k).1 := fun α f hf => by
    have h1 : ∑ p : Fin N, f p = ∑ p ∈ S α, f p := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp =>
        hf p fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
    rw [h1, ← Finset.sum_coe_sort (S α) f, ← Equiv.sum_comp (e α) (fun p : {p : Fin N // p ∈ S α} => f p.1)]
  have hW_unit1 : Wᴴ * W = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    set α := chan i
    have hiS : i ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    by_cases hch : chan j = α
    · have hjS : j ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hch⟩
      rw [hsum_split α _ (fun p hp => by
        simp only [Matrix.conjTranspose_apply, hW_off p i hp, star_zero, zero_mul])]
      set ki := (e α).symm ⟨i, hiS⟩; set kj := (e α).symm ⟨j, hjS⟩
      have hi_eq : (e α ki).1 = i := by simp [ki]
      have hj_eq : (e α kj).1 = j := by simp [kj]
      have hterm : ∑ k : Fin (m α + 1), Wᴴ i (e α k).1 * W (e α k).1 j = ((Wα α)ᴴ * Wα α) ki kj := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.conjTranspose_apply, ← hi_eq, ← hj_eq, hW_block]
      rw [hterm, hW1 α, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [ki, kj]
      · have hkne : ki ≠ kj := fun h => hij (by rw [← hi_eq, ← hj_eq, h])
        simp [hij, hkne]
    · have hne : i ≠ j := fun h => hch (h ▸ rfl)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : chan p = α
      · rw [hW_off p j (by rw [hp]; exact Ne.symm hch), mul_zero]
      · simp [Matrix.conjTranspose_apply, hW_off p i hp]
  have hW_unit2 : W * Wᴴ = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    set α := chan i
    have hiS : i ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    by_cases hch : chan j = α
    · have hjS : j ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hch⟩
      rw [hsum_split α _ (fun p hp => by rw [hW_off i p (Ne.symm hp), zero_mul])]
      set ki := (e α).symm ⟨i, hiS⟩; set kj := (e α).symm ⟨j, hjS⟩
      have hi_eq : (e α ki).1 = i := by simp [ki]
      have hj_eq : (e α kj).1 = j := by simp [kj]
      have hterm : ∑ k : Fin (m α + 1), W i (e α k).1 * Wᴴ (e α k).1 j = (Wα α * (Wα α)ᴴ) ki kj := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.conjTranspose_apply, ← hi_eq, ← hj_eq, hW_block]
      rw [hterm, hW2 α, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [ki, kj]
      · have hkne : ki ≠ kj := fun h => hij (by rw [← hi_eq, ← hj_eq, h])
        simp [hij, hkne]
    · have hne : i ≠ j := fun h => hch (h ▸ rfl)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : chan p = α
      · simp [Matrix.conjTranspose_apply, hW_off j p (by rw [hp]; exact hch)]
      · rw [hW_off i p (Ne.symm hp), zero_mul]
  let impIdx : Fin 12 → Fin N := fun α => (e α 0).1
  let h_quad : Matrix (Fin N) (Fin N) ℂ := W * Matrix.diagonal (fun p => (ε p : ℂ)) * Wᴴ
  have hquad_off : ∀ i j : Fin N, chan i ≠ chan j → h_quad i j = 0 := fun i j hne => by
    dsimp only [h_quad]; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Matrix.mul_diagonal]
    by_cases hp : chan p = chan i
    · simp [Matrix.conjTranspose_apply, hW_off j p (by rw [hp]; exact Ne.symm hne)]
    · rw [hW_off i p (Ne.symm hp), zero_mul, zero_mul]
  have hquad_block : ∀ α (k1 k2 : Fin (m α + 1)), h_quad (e α k1).1 (e α k2).1 = hα α k1 k2 := fun α k1 k2 => by
    dsimp only [h_quad]; rw [Matrix.mul_apply]
    rw [hsum_split α _ (fun p hp => by
      rw [Matrix.mul_diagonal, hW_off (e α k1).1 p (by rw [he_chan α k1]; exact Ne.symm hp), zero_mul, zero_mul])]
    rw [hdiag α, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hW_block]
  have hD_herm : (Matrix.diagonal (fun p : Fin N => (ε p : ℂ))).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  refine ⟨impIdx, W, h_quad, ?_, hW_unit1, hW_unit2, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β h
    have h1 := he_chan α 0; have h2 := he_chan β 0; rw [← h1, ← h2]; exact congrArg chan h
  · show (W * Matrix.diagonal (fun p => (ε p : ℂ)) * Wᴴ)ᴴ = W * Matrix.diagonal (fun p => (ε p : ℂ)) * Wᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm.eq, Matrix.mul_assoc]
  · intro α p
    by_cases hp : chan p = α
    · have hpS : p ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
      set kp := (e α).symm ⟨p, hpS⟩
      have hp_eq : (e α kp).1 = p := by simp [kp]
      dsimp only [impIdx]; rw [← hp_eq, hW_block, hrow0 α kp]
    · rw [hsupp α p hp, Complex.ofReal_zero]
      exact hW_off (impIdx α) p (by dsimp only [impIdx]; rw [he_chan α 0]; exact Ne.symm hp)
  · intro i j hij hi hj
    by_cases hch : chan i = chan j
    · set α := chan i
      have hiS : i ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hjS : j ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hch.symm⟩
      set ki := (e α).symm ⟨i, hiS⟩; set kj := (e α).symm ⟨j, hjS⟩
      have hi_eq : (e α ki).1 = i := by simp [ki]
      have hj_eq : (e α kj).1 = j := by simp [kj]
      have hki0 : ki ≠ 0 := fun h => hi α (by rw [← hi_eq, h])
      have hkj0 : kj ≠ 0 := fun h => hj α (by rw [← hj_eq, h])
      obtain ⟨ki', hki'⟩ := Fin.exists_succ_eq.mpr hki0
      obtain ⟨kj', hkj'⟩ := Fin.exists_succ_eq.mpr hkj0
      have hkne : ki' ≠ kj' := fun h => hij (by rw [← hi_eq, ← hj_eq, ← hki', ← hkj', h])
      rw [← hi_eq, ← hj_eq, ← hki', ← hkj', hquad_block α, hbath0 α ki' kj' hkne]
    · exact hquad_off i j hch
  · intro α β hαβ
    exact hquad_off (impIdx α) (impIdx β) (by dsimp only [impIdx]; rw [he_chan α 0, he_chan β 0]; exact hαβ)
  · intro α p₀ hsing
    have himp : impIdx α = p₀ := (hsing (impIdx α)).mp (he_chan α 0)
    refine ⟨himp, fun j hj => ?_⟩
    have hch_ne : chan p₀ ≠ chan j := by
      rw [(hsing p₀).mpr rfl]
      intro h; exact hj ((hsing j).mp h.symm)
    exact hquad_off p₀ j hch_ne

end BosonModeLayoutAndEnergies

/-! ## Part 3b: 12-Channel Assignment, Krawtchouk Overlaps & Polynomial Scale Bound -/

section BosonChannelsAndOverlaps

/-- 12-channel partition of all `modesBos n L_circ` bosonic eigenmodes:
    - `qModeBos j m rail` → `bosBankOrb (C.genBank j m) rail` (`0,1,2,3,6,7,8,9`)
    - `detBosMode k s` → `1` (`d_2`, Bank A rail 1)
    - `mainClkModeBos 0` → `10` (`d_in`, strictly unhybridized singleton)
    - `mainClkModeBos (Fin.last M)` → `11` (`d_out`, strictly unhybridized singleton)
    - `mainClkModeBos r` (`0 < r < M`) → `4` if `r` even, `5` if `r` odd
    - `detClkModeBos k s` → `4` if `(n + L_circ + s + 1)` even, `5` if odd
    - `locModeBos α` → `α` (`0..9`) -/
def chanBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (p : Fin (modesBos n L_circ)) : Fin 12 :=
  if h1 : p.val < 2 * n * (L_circ + 1) then
    let qIdx := (p.val / 2) / (L_circ + 1)
    let mIdx := (p.val / 2) % (L_circ + 1)
    let rail := decide (p.val % 2 = 1)
    if hq : qIdx < n then
      bosBankOrb (C.genBank ⟨qIdx, hq⟩ ⟨mIdx, Nat.mod_lt _ (Nat.succ_pos L_circ)⟩) rail
    else 0
  else if h2 : p.val < 2 * n * (L_circ + 1) + n * n then
    2
  else if h3 : p.val < 2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) then
    let rVal := p.val - (2 * n * (L_circ + 1) + n * n)
    if rVal = 0 then 10
    else if rVal = totalStepsBos n L_circ then 11
    else if rVal % 2 = 0 then 4 else 5
  else if h4 : p.val < 2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n then
    let idx := p.val - (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1))
    if 0 < n then
      let sVal := idx % n
      if (n + L_circ + sVal + 1) % 2 = 0 then 4 else 5
    else 4
  else
    let αIdx := p.val - (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n)
    if hα : αIdx < 10 then ⟨αIdx, by omega⟩ else 0

lemma chanBos_qModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    chanBos C (qModeBos j m rail) = bosBankOrb (C.genBank j m) rail := by
  have hlt := qModeBos_lt j m rail
  unfold chanBos; rw [dite_eq_left hlt]
  have hdiv2 : (qModeBos j m rail).val / 2 = j.val * (L_circ + 1) + m.val := by
    simp only [qModeBos]; cases rail <;> simp; omega
  have hj : ((qModeBos j m rail).val / 2) / (L_circ + 1) = j.val := by
    rw [hdiv2, mul_comm j.val, Nat.mul_add_div (Nat.succ_pos L_circ), Nat.div_eq_of_lt m.isLt, add_zero]
  have hm : ((qModeBos j m rail).val / 2) % (L_circ + 1) = m.val := by
    rw [hdiv2, mul_comm j.val, Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
  have hr : decide ((qModeBos j m rail).val % 2 = 1) = rail := by
    simp only [qModeBos]; cases rail <;> simp
  have hqn : ((qModeBos j m rail).val / 2) / (L_circ + 1) < n := by rw [hj]; exact j.isLt
  rw [dite_eq_left hqn, hr]
  congr 1; exact congrArg₂ C.genBank (Fin.ext hj) (Fin.ext hm)

lemma chanBos_detBosMode {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (k s : Fin n) :
    chanBos C (detBosMode k s) = 2 := by
  have hb := detBosMode_bounds (L_circ := L_circ) k s
  unfold chanBos; rw [dite_eq_right (by omega), dite_eq_left hb.2]

lemma chanBos_mainClkModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) :
    chanBos C (mainClkModeBos r) =
      if r.val = 0 then 10
      else if r.val = totalStepsBos n L_circ then 11
      else if r.val % 2 = 0 then 4 else 5 := by
  have hb := mainClkModeBos_bounds r
  unfold chanBos; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hb.2]
  have hsub : (mainClkModeBos r).val - (2 * n * (L_circ + 1) + n * n) = r.val := by
    simp only [mainClkModeBos]; omega
  rw [hsub]

lemma chanBos_detClkModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (k s : Fin n) :
    chanBos C (detClkModeBos k s) = if (n + L_circ + s.val + 1) % 2 = 0 then 4 else 5 := by
  have hb := detClkModeBos_bounds (L_circ := L_circ) k s
  unfold chanBos
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hb.2]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  rw [ite_eq_left hn]
  have hsub : (detClkModeBos (L_circ := L_circ) k s).val -
      (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1)) = k.val * n + s.val := by
    simp only [detClkModeBos]; omega
  have hs : (k.val * n + s.val) % n = s.val := by
    rw [mul_comm k.val, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  rw [hsub, hs]

lemma chanBos_locModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (α : Fin 10) :
    chanBos C (locModeBos α) = α.castLE (by omega) := by
  have hb := locModeBos_bounds (n := n) (L_circ := L_circ) α
  unfold chanBos
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  have hsub : (locModeBos (n := n) (L_circ := L_circ) α).val -
      (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n) = α.val := by
    simp only [locModeBos]; omega
  rw [dite_eq_left (by rw [hsub]; exact α.isLt)]
  exact Fin.ext hsub

lemma chanBos_eq_10_iff {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (p : Fin (modesBos n L_circ)) :
    chanBos C p = 10 ↔ p = mainClkModeBos 0 := by
  constructor
  · intro h
    rcases modeBos_cases p with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨r, rfl⟩ | ⟨k, s, rfl⟩ | ⟨α, rfl⟩
    · rw [chanBos_qModeBos] at h; exact absurd h (bosBankOrb_ne_clk _ _).2.2.1
    · rw [chanBos_detBosMode] at h; exact absurd h (by decide)
    · rw [chanBos_mainClkModeBos] at h
      by_cases hr0 : r.val = 0
      · exact congrArg mainClkModeBos (Fin.ext hr0)
      · rw [ite_eq_right hr0] at h
        split_ifs at h <;> exact absurd h (by decide)
    · rw [chanBos_detClkModeBos] at h; split_ifs at h <;> exact absurd h (by decide)
    · rw [chanBos_locModeBos] at h; have := congrArg Fin.val h; simp at this; omega
  · rintro rfl; rw [chanBos_mainClkModeBos]; simp

lemma chanBos_eq_11_iff {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (hM : 0 < totalStepsBos n L_circ) (p : Fin (modesBos n L_circ)) :
    chanBos C p = 11 ↔ p = mainClkModeBos (Fin.last (totalStepsBos n L_circ)) := by
  constructor
  · intro h
    rcases modeBos_cases p with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨r, rfl⟩ | ⟨k, s, rfl⟩ | ⟨α, rfl⟩
    · rw [chanBos_qModeBos] at h; exact absurd h (bosBankOrb_ne_clk _ _).2.2.2
    · rw [chanBos_detBosMode] at h; exact absurd h (by decide)
    · rw [chanBos_mainClkModeBos] at h
      by_cases hr0 : r.val = 0
      · rw [ite_eq_left hr0] at h; exact absurd h (by decide)
      · rw [ite_eq_right hr0] at h
        by_cases hrM : r.val = totalStepsBos n L_circ
        · exact congrArg mainClkModeBos (Fin.ext hrM)
        · rw [ite_eq_right hrM] at h; split_ifs at h <;> exact absurd h (by decide)
    · rw [chanBos_detClkModeBos] at h; split_ifs at h <;> exact absurd h (by decide)
    · rw [chanBos_locModeBos] at h; have := congrArg Fin.val h; simp at this; omega
  · rintro rfl; rw [chanBos_mainClkModeBos]
    have hne : (Fin.last (totalStepsBos n L_circ)).val ≠ 0 := by simp; omega
    rw [ite_eq_right hne, ite_eq_left (Fin.val_last _)]

lemma chanBos_nonempty {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (hM : 0 < totalStepsBos n L_circ) (α : Fin 12) :
    ∃ p : Fin (modesBos n L_circ), chanBos C p = α := by
  by_cases h10 : α.val < 10
  · refine ⟨locModeBos ⟨α.val, h10⟩, ?_⟩
    rw [chanBos_locModeBos]; exact Fin.ext rfl
  · by_cases ha : α = 10
    · subst ha; exact ⟨mainClkModeBos 0, (chanBos_eq_10_iff C _).mpr rfl⟩
    · have ha11 : α = 11 := by
        apply Fin.ext; have hlt := α.isLt; have hne10 : α.val ≠ 10 := fun h => ha (Fin.ext h); omega
      subst ha11; exact ⟨mainClkModeBos (Fin.last _), (chanBos_eq_11_iff C hM _).mpr rfl⟩

/-- Uniform qubit/detour mode overlap `η_q = 1 / √(4n(L+1) + 4n^2 + 4)`. -/
noncomputable def qubitEtaBos (n L_circ : ℕ) : ℝ :=
  1 / Real.sqrt (((4 * n * (L_circ + 1) + 4 * n * n + 4 : ℕ) : ℝ))

lemma qubitEtaBos_pos (n L_circ : ℕ) : 0 < qubitEtaBos n L_circ := by
  unfold qubitEtaBos; positivity

/-- Effective qubit overlap factor `stepAlphaBos C r` at step `r : Fin M`:
    - Stage 1 (`r < n`): `η_q` (3-wave mixing `d_1†`)
    - Stage 2 (`n ≤ r < n + L_circ`): `stepAlpha η_q (C.steps (r - n))` (`η_q^2` for `H,T,Xfer`; `η_q^4` for `CZ`)
    - Stage 3 (`n + L_circ ≤ r < M`): `η_q` (3-wave mixing `d_1 / d_1† / d_2†`) -/
noncomputable def stepAlphaBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ)) : ℝ :=
  let η := qubitEtaBos n L_circ
  if h1 : r.val < n then η
  else if h2 : r.val < n + L_circ then stepAlpha η (C.steps ⟨r.val - n, by omega⟩)
  else η

lemma stepAlphaBos_pos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ)) : 0 < stepAlphaBos C r := by
  unfold stepAlphaBos
  split_ifs
  · exact qubitEtaBos_pos n L_circ
  · exact stepAlpha_pos (qubitEtaBos_pos n L_circ) _
  · exact qubitEtaBos_pos n L_circ

/-- Unnormalized Krawtchouk clock overlap amplitudes `clkEtaRawBosNat C r` by recursion on `r : ℕ`. -/
noncomputable def clkEtaRawBosNat {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) : ℕ → ℝ
  | 0 => 1
  | r + 1 =>
      if hr : r < totalStepsBos n L_circ then
        Real.sqrt (((r + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r : ℕ) : ℝ)) /
          (clkEtaRawBosNat C r * stepAlphaBos C ⟨r, hr⟩)
      else 1

/-- Unnormalized Krawtchouk clock overlap amplitudes `clkEtaRawBos C r` for `r = 0..M`. -/
noncomputable def clkEtaRawBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) : ℝ :=
  clkEtaRawBosNat C r.val

lemma clkEtaRawBos_zero {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    clkEtaRawBos C 0 = 1 := rfl

lemma clkEtaRawBos_succ {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ)) :
    clkEtaRawBos C r.succ =
      Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r.val : ℕ) : ℝ)) /
        (clkEtaRawBos C r.castSucc * stepAlphaBos C r) := by
  simp only [clkEtaRawBos, Fin.val_succ, Fin.val_castSucc, clkEtaRawBosNat, dite_eq_left r.isLt]

lemma clkEtaRawBosNat_pos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (r : ℕ) :
    0 < clkEtaRawBosNat C r := by
  induction r with
  | zero => simp [clkEtaRawBosNat]
  | succ r ih =>
    unfold clkEtaRawBosNat
    by_cases hr : r < totalStepsBos n L_circ
    · rw [dite_eq_left hr]
      have hnum : 0 < Real.sqrt (((r + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r : ℕ) : ℝ)) := by
        apply Real.sqrt_pos.mpr; apply mul_pos
        · positivity
        · exact_mod_cast (by omega : 0 < totalStepsBos n L_circ - r)
      exact div_pos hnum (mul_pos ih (stepAlphaBos_pos C ⟨r, hr⟩))
    · rw [dite_eq_right hr]; norm_num

lemma clkEtaRawBos_pos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) : 0 < clkEtaRawBos C r :=
  clkEtaRawBosNat_pos C r.val

/-- Normalization denominator `clkNormSqBos C` covering all main and detour clock modes
    with headroom so localized modes `locModeBos 4` and `locModeBos 5` remain strictly positive. -/
noncomputable def clkNormSqBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) : ℝ :=
  4 * ((∑ r : Fin (totalStepsBos n L_circ + 1), (clkEtaRawBos C r) ^ 2) +
       (∑ _k : Fin n, ∑ s : Fin n, (clkEtaRawBos C ⟨n + L_circ + s.val + 1, by unfold totalStepsBos; omega⟩) ^ 2) + 1)

lemma clkNormSqBos_pos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    0 < clkNormSqBos C := by
  unfold clkNormSqBos
  have h1 : 0 ≤ ∑ r : Fin (totalStepsBos n L_circ + 1), (clkEtaRawBos C r) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ _k : Fin n, ∑ s : Fin n, (clkEtaRawBos C ⟨n + L_circ + s.val + 1, by unfold totalStepsBos; omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Normalized Krawtchouk clock overlap `clkEtaBos C r = clkEtaRawBos C r / √(clkNormSqBos C)`. -/
noncomputable def clkEtaBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) : ℝ :=
  clkEtaRawBos C r / Real.sqrt (clkNormSqBos C)

/-- Effective global Krawtchouk energy scale `effKrawtchoukScaleBos C = 1 / clkNormSqBos C`. -/
noncomputable def effKrawtchoukScaleBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) : ℝ :=
  1 / clkNormSqBos C

lemma effKrawtchoukScaleBos_pos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    0 < effKrawtchoukScaleBos C := div_pos zero_lt_one (clkNormSqBos_pos C)

/-- Exact Krawtchouk step product identity at every step `r : Fin M`. -/
lemma clkEtaBos_step_prod {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ)) :
    clkEtaBos C r.castSucc * clkEtaBos C r.succ * stepAlphaBos C r =
      effKrawtchoukScaleBos C *
        Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r.val : ℕ) : ℝ)) := by
  unfold clkEtaBos effKrawtchoukScaleBos
  have hsq : Real.sqrt (clkNormSqBos C) * Real.sqrt (clkNormSqBos C) = clkNormSqBos C :=
    Real.mul_self_sqrt (le_of_lt (clkNormSqBos_pos C))
  have hrec : clkEtaRawBos C r.succ =
      Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r.val : ℕ) : ℝ)) /
        (clkEtaRawBos C r.castSucc * stepAlphaBos C r) := clkEtaRawBos_succ C r
  rw [hrec]
  have h1 : clkEtaRawBos C r.castSucc ≠ 0 := ne_of_gt (clkEtaRawBos_pos C r.castSucc)
  have h2 : stepAlphaBos C r ≠ 0 := ne_of_gt (stepAlphaBos_pos C r)
  have h3 : Real.sqrt (clkNormSqBos C) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (clkNormSqBos_pos C))
  have h4 : clkNormSqBos C ≠ 0 := ne_of_gt (clkNormSqBos_pos C)
  calc (clkEtaRawBos C r.castSucc / Real.sqrt (clkNormSqBos C)) *
        ((Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r.val : ℕ) : ℝ)) /
          (clkEtaRawBos C r.castSucc * stepAlphaBos C r)) / Real.sqrt (clkNormSqBos C)) *
        stepAlphaBos C r
      = Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r.val : ℕ) : ℝ)) /
          (Real.sqrt (clkNormSqBos C) * Real.sqrt (clkNormSqBos C)) := by field_simp
    _ = 1 / clkNormSqBos C *
          Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r.val : ℕ) : ℝ)) := by
        rw [hsq, one_div, div_eq_inv_mul]

/-- Endpoint couplings `uInBos C = clkEtaBos C 0` and `uOutBos C = clkEtaBos C (Fin.last M)`,
    both strictly in `(0, 1 / 2]` so `|u_in| ≤ 1` and `|u_out| ≤ 1`. -/
noncomputable def uInBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) : ℝ :=
  clkEtaBos C 0

noncomputable def uOutBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) : ℝ :=
  clkEtaBos C (Fin.last (totalStepsBos n L_circ))

lemma clkEtaBos_bounds {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) :
    0 < clkEtaBos C r ∧ clkEtaBos C r ≤ 1 := by
  unfold clkEtaBos
  have hpos : 0 < clkEtaRawBos C r := clkEtaRawBos_pos C r
  have hden : 0 < Real.sqrt (clkNormSqBos C) := Real.sqrt_pos.mpr (clkNormSqBos_pos C)
  refine ⟨div_pos hpos hden, ?_⟩
  rw [div_le_one hden]
  have hsq_le : (clkEtaRawBos C r) ^ 2 ≤ clkNormSqBos C := by
    unfold clkNormSqBos
    have h1 : (clkEtaRawBos C r) ^ 2 ≤ ∑ r' : Fin (totalStepsBos n L_circ + 1), (clkEtaRawBos C r') ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    have h2 : 0 ≤ ∑ _k : Fin n, ∑ s : Fin n,
        (clkEtaRawBos C ⟨n + L_circ + s.val + 1, by unfold totalStepsBos; omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h0 : 0 ≤ (clkEtaRawBos C r) ^ 2 := sq_nonneg _
    linarith
  rw [← Real.sqrt_sq (le_of_lt hpos)]
  exact Real.sqrt_le_sqrt hsq_le

lemma uInBos_bounds {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    0 < uInBos C ∧ uInBos C ≤ 1 := clkEtaBos_bounds C 0

lemma uOutBos_bounds {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    0 < uOutBos C ∧ uOutBos C ≤ 1 := clkEtaBos_bounds C (Fin.last _)

/-- Non-localized overlap vector `bathEtaBos C α p` (`0` on `locModeBos`). -/
noncomputable def bathEtaBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 12) (p : Fin (modesBos n L_circ)) : ℝ :=
  if h1 : p.val < 2 * n * (L_circ + 1) then
    if chanBos C p = α then qubitEtaBos n L_circ else 0
  else if h2 : p.val < 2 * n * (L_circ + 1) + n * n then
    let idx := p.val - 2 * n * (L_circ + 1)
    if 0 < n then
      if idx / n < idx % n ∧ α = 2 then qubitEtaBos n L_circ else 0
    else 0
  else if h3 : p.val < 2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) then
    let rVal := p.val - (2 * n * (L_circ + 1) + n * n)
    if rVal = 0 then (if α = 10 then 1 else 0)
    else if rVal = totalStepsBos n L_circ then (if α = 11 then 1 else 0)
    else if chanBos C p = α then clkEtaBos C ⟨rVal, by omega⟩ else 0
  else if h4 : p.val < 2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1) + n * n then
    let idx := p.val - (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1))
    if hn : 0 < n then
      let kVal := idx / n
      let sVal := idx % n
      if kVal ≤ sVal ∧ chanBos C p = α then
        clkEtaBos C ⟨n + L_circ + sVal + 1, by
          have : sVal < n := Nat.mod_lt _ hn; unfold totalStepsBos; omega⟩
      else 0
    else 0
  else 0

lemma bathEtaBos_qModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 12) (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    bathEtaBos C α (qModeBos j m rail) =
      if bosBankOrb (C.genBank j m) rail = α then qubitEtaBos n L_circ else 0 := by
  unfold bathEtaBos
  rw [dite_eq_left (qModeBos_lt j m rail), chanBos_qModeBos]

lemma bathEtaBos_detBosMode {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 12) (k s : Fin n) :
    bathEtaBos C α (detBosMode k s) = if k.val < s.val ∧ α = 2 then qubitEtaBos n L_circ else 0 := by
  have hb := detBosMode_bounds (L_circ := L_circ) k s
  unfold bathEtaBos; rw [dite_eq_right (by omega), dite_eq_left hb.2]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  rw [ite_eq_left hn]
  have hsub : (detBosMode (L_circ := L_circ) k s).val - 2 * n * (L_circ + 1) = k.val * n + s.val := by
    simp only [detBosMode]; omega
  have hk : (k.val * n + s.val) / n = k.val := by
    rw [mul_comm k.val, Nat.mul_add_div hn, Nat.div_eq_of_lt s.isLt, add_zero]
  have hs : (k.val * n + s.val) % n = s.val := by
    rw [mul_comm k.val, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  rw [hsub, hk, hs]

lemma bathEtaBos_mainClkModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 12) (r : Fin (totalStepsBos n L_circ + 1)) :
    bathEtaBos C α (mainClkModeBos r) =
      if r.val = 0 then (if α = 10 then 1 else 0)
      else if r.val = totalStepsBos n L_circ then (if α = 11 then 1 else 0)
      else if chanBos C (mainClkModeBos r) = α then clkEtaBos C r else 0 := by
  have hb := mainClkModeBos_bounds r
  unfold bathEtaBos; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hb.2]
  have hsub : (mainClkModeBos r).val - (2 * n * (L_circ + 1) + n * n) = r.val := by
    simp only [mainClkModeBos]; omega
  simp only [hsub]

lemma bathEtaBos_detClkModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 12) (k s : Fin n) :
    bathEtaBos C α (detClkModeBos k s) =
      if k.val ≤ s.val ∧ chanBos C (detClkModeBos k s) = α then
        clkEtaBos C ⟨n + L_circ + s.val + 1, by unfold totalStepsBos; omega⟩
      else 0 := by
  have hb := detClkModeBos_bounds (L_circ := L_circ) k s
  unfold bathEtaBos
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hb.2]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  rw [dite_eq_left hn]
  have hsub : (detClkModeBos (L_circ := L_circ) k s).val -
      (2 * n * (L_circ + 1) + n * n + (totalStepsBos n L_circ + 1)) = k.val * n + s.val := by
    simp only [detClkModeBos]; omega
  have hk : (k.val * n + s.val) / n = k.val := by
    rw [mul_comm k.val, Nat.mul_add_div hn, Nat.div_eq_of_lt s.isLt, add_zero]
  have hs : (k.val * n + s.val) % n = s.val := by
    rw [mul_comm k.val, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  simp only [hsub, hk, hs]

lemma bathEtaBos_locModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 12) (β : Fin 10) :
    bathEtaBos C α (locModeBos β) = 0 := by
  have hb := locModeBos_bounds (n := n) (L_circ := L_circ) β
  unfold bathEtaBos
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

lemma bathEtaBos_supp {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (_hM : 0 < totalStepsBos n L_circ) (α : Fin 12) (p : Fin (modesBos n L_circ))
    (hne : chanBos C p ≠ α) :
    bathEtaBos C α p = 0 := by
  rcases modeBos_cases p with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨r, rfl⟩ | ⟨k, s, rfl⟩ | ⟨β, rfl⟩
  · rw [chanBos_qModeBos] at hne; rw [bathEtaBos_qModeBos, ite_eq_right hne]
  · rw [chanBos_detBosMode] at hne; rw [bathEtaBos_detBosMode]; simp [hne.symm]
  · rw [bathEtaBos_mainClkModeBos]
    by_cases hr0 : r.val = 0
    · rw [ite_eq_left hr0]; rw [chanBos_mainClkModeBos, ite_eq_left hr0] at hne; exact ite_eq_right hne.symm
    · rw [ite_eq_right hr0]
      by_cases hrM : r.val = totalStepsBos n L_circ
      · rw [ite_eq_left hrM]; rw [chanBos_mainClkModeBos, ite_eq_right hr0, ite_eq_left hrM] at hne
        exact ite_eq_right hne.symm
      · rw [ite_eq_right hrM, ite_eq_right hne]
  · rw [bathEtaBos_detClkModeBos]; simp [hne]
  · exact bathEtaBos_locModeBos C α β

lemma bathEtaBos_sum_sq_le {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (α : Fin 10) :
    ∑ p : Fin (modesBos n L_circ), (bathEtaBos C (α.castLE (by omega)) p) ^ 2 ≤ 1 := by
  set α12 : Fin 12 := α.castLE (by omega)
  by_cases hclk : α12 = 4 ∨ α12 = 5
  · -- Clock channels 4, 5: only mainClkModeBos (0 < r < M) and detClkModeBos contribute
    have hsplit : ∑ p : Fin (modesBos n L_circ), (bathEtaBos C α12 p) ^ 2 ≤
        (∑ r : Fin (totalStepsBos n L_circ + 1), (clkEtaBos C r) ^ 2) +
        (∑ k : Fin n, ∑ s : Fin n, (clkEtaBos C ⟨n + L_circ + s.val + 1, by unfold totalStepsBos; omega⟩) ^ 2) := by
      let S_main : Finset (Fin (modesBos n L_circ)) := Finset.univ.image mainClkModeBos
      let S_det : Finset (Fin (modesBos n L_circ)) := (Finset.univ ×ˢ Finset.univ).image fun ks => detClkModeBos ks.1 ks.2
      have hdisj : Disjoint S_main S_det := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨⟨k, s⟩, _, heq⟩ := Finset.mem_image.mp hp2
        have h1 := (mainClkModeBos_bounds r).2
        have h2 := (detClkModeBos_bounds (L_circ := L_circ) k s).1
        dsimp only at heq; rw [heq] at h2; omega
      have hsub : ∑ p : Fin (modesBos n L_circ), (bathEtaBos C α12 p) ^ 2 =
          ∑ p ∈ S_main ∪ S_det, (bathEtaBos C α12 p) ^ 2 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
        have hzero : bathEtaBos C α12 p = 0 := by
          rcases modeBos_cases p with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨r, rfl⟩ | ⟨k, s, rfl⟩ | ⟨β, rfl⟩
          · rw [bathEtaBos_qModeBos]; apply ite_eq_right
            rcases hclk with h4 | h5
            · rw [h4]; exact (bosBankOrb_ne_clk _ _).1
            · rw [h5]; exact (bosBankOrb_ne_clk _ _).2.1
          · rw [bathEtaBos_detBosMode]; apply ite_eq_right
            intro h
            rcases hclk with h4 | h5
            · rw [h.2] at h4; exact absurd h4 (by decide)
            · rw [h.2] at h5; exact absurd h5 (by decide)
          · exfalso; apply hp; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
          · exfalso; apply hp; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, s)))
          · exact bathEtaBos_locModeBos C α12 β
        simp [hzero]
      rw [hsub, Finset.sum_union hdisj]
      refine add_le_add ?_ ?_
      · rw [Finset.sum_image (fun r1 _ r2 _ h => mainClkModeBos_inj h)]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [bathEtaBos_mainClkModeBos]
        have hne10 : α12 ≠ 10 := by rcases hclk with h | h <;> rw [h] <;> decide
        have hne11 : α12 ≠ 11 := by rcases hclk with h | h <;> rw [h] <;> decide
        split_ifs <;> simp [sq_nonneg]
      · rw [Finset.sum_image (fun p1 _ p2 _ h => Prod.ext (detClkModeBos_inj h).1 (detClkModeBos_inj h).2),
            Finset.sum_product]
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun s _ => ?_
        rw [bathEtaBos_detClkModeBos]
        split_ifs <;> simp [sq_nonneg]
    refine le_trans hsplit ?_
    have hnorm : ∀ r : Fin (totalStepsBos n L_circ + 1),
        (clkEtaBos C r) ^ 2 = (clkEtaRawBos C r) ^ 2 / clkNormSqBos C := fun r => by
      unfold clkEtaBos; rw [div_pow, Real.sq_sqrt (le_of_lt (clkNormSqBos_pos C))]
    simp_rw [hnorm, ← Finset.sum_div, ← add_div]
    rw [div_le_one (clkNormSqBos_pos C)]
    unfold clkNormSqBos
    have h1 : 0 ≤ ∑ r : Fin (totalStepsBos n L_circ + 1), (clkEtaRawBos C r) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ _k : Fin n, ∑ s : Fin n,
        (clkEtaRawBos C ⟨n + L_circ + s.val + 1, by unfold totalStepsBos; omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · -- Qubit/detour channels: at most 2*n*(L+1) + n*n modes, each with (qubitEtaBos)^2
    push Not at hclk
    have hpt : ∀ p : Fin (modesBos n L_circ),
        (bathEtaBos C α12 p) ^ 2 ≤
          if p.val < 2 * n * (L_circ + 1) + n * n then (qubitEtaBos n L_circ) ^ 2 else 0 := by
      intro p
      rcases modeBos_cases p with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨r, rfl⟩ | ⟨k, s, rfl⟩ | ⟨β, rfl⟩
      · have hlt : (qModeBos j m rail).val < 2 * n * (L_circ + 1) + n * n :=
          lt_of_lt_of_le (qModeBos_lt j m rail) (Nat.le_add_right _ _)
        rw [ite_eq_left hlt, bathEtaBos_qModeBos]; split_ifs <;> simp [sq_nonneg]
      · have hlt := (detBosMode_bounds (L_circ := L_circ) k s).2
        rw [ite_eq_left hlt, bathEtaBos_detBosMode]; split_ifs <;> simp [sq_nonneg]
      · have hge := (mainClkModeBos_bounds r).1
        rw [ite_eq_right (by omega), bathEtaBos_mainClkModeBos]
        have hne10 : α12 ≠ 10 := by intro h; have := congrArg Fin.val h; simp [α12] at this; omega
        have hne11 : α12 ≠ 11 := by intro h; have := congrArg Fin.val h; simp [α12] at this; omega
        have hne_c : chanBos C (mainClkModeBos r) ≠ α12 := by
          rw [chanBos_mainClkModeBos]; split_ifs <;> simp [hne10.symm, hne11.symm, hclk.1.symm, hclk.2.symm]
        split_ifs <;> simp
      · have hge := (detClkModeBos_bounds (L_circ := L_circ) k s).1
        rw [ite_eq_right (by omega), bathEtaBos_detClkModeBos]
        have hne_c : chanBos C (detClkModeBos k s) ≠ α12 := by
          rw [chanBos_detClkModeBos]; split_ifs <;> simp [hclk.1.symm, hclk.2.symm]
        simp [hne_c]
      · have hge := locModeBos_bounds (n := n) (L_circ := L_circ) β
        rw [ite_eq_right (by omega), bathEtaBos_locModeBos]; simp
    have hcard_le : (Finset.univ.filter fun p : Fin (modesBos n L_circ) =>
        p.val < 2 * n * (L_circ + 1) + n * n).card ≤ 2 * n * (L_circ + 1) + n * n := by
      have hinj : ∀ a ∈ Finset.univ.filter (fun p : Fin (modesBos n L_circ) => p.val < 2 * n * (L_circ + 1) + n * n),
          a.val ∈ Finset.range (2 * n * (L_circ + 1) + n * n) := fun a ha =>
        Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
      calc (Finset.univ.filter fun p : Fin (modesBos n L_circ) => p.val < 2 * n * (L_circ + 1) + n * n).card
          ≤ (Finset.range (2 * n * (L_circ + 1) + n * n)).card :=
            Finset.card_le_card_of_injOn Fin.val hinj (fun _ _ _ _ h => Fin.ext h)
        _ = 2 * n * (L_circ + 1) + n * n := Finset.card_range _
    calc ∑ p : Fin (modesBos n L_circ), (bathEtaBos C α12 p) ^ 2
        ≤ ∑ p : Fin (modesBos n L_circ),
            (if p.val < 2 * n * (L_circ + 1) + n * n then (qubitEtaBos n L_circ) ^ 2 else 0) :=
          Finset.sum_le_sum fun p _ => hpt p
      _ = ((Finset.univ.filter fun p : Fin (modesBos n L_circ) =>
            p.val < 2 * n * (L_circ + 1) + n * n).card : ℝ) * (qubitEtaBos n L_circ) ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * n * (L_circ + 1) + n * n : ℕ) : ℝ) * (qubitEtaBos n L_circ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg _)
      _ ≤ 1 := by
          unfold qubitEtaBos
          have hpos : (0 : ℝ) < ((4 * n * (L_circ + 1) + 4 * n * n + 4 : ℕ) : ℝ) := by positivity
          rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt hpos), ← div_eq_mul_inv, div_le_one hpos]
          exact_mod_cast (by nlinarith : 2 * n * (L_circ + 1) + n * n ≤ 4 * n * (L_circ + 1) + 4 * n * n + 4)

/-- Full unit-normalized 12-channel real overlap vectors `etaBos C α p` (`∑ p, (etaBos C α p)^2 = 1`). -/
noncomputable def etaBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 12) (p : Fin (modesBos n L_circ)) : ℝ :=
  if h : ∃ β : Fin 10, p = locModeBos β then
    let β := Classical.choose h
    if α = β.castLE (by omega) then
      Real.sqrt (1 - ∑ q : Fin (modesBos n L_circ), (bathEtaBos C α q) ^ 2)
    else 0
  else bathEtaBos C α p

/-- Complex-valued 12-channel overlap vectors `etaBosC C α p`. -/
noncomputable def etaBosC {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 12) (p : Fin (modesBos n L_circ)) : ℂ :=
  (etaBos C α p : ℂ)

lemma etaBos_of_not_loc {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 12) {p : Fin (modesBos n L_circ)} (hnot : ∀ β : Fin 10, p ≠ locModeBos β) :
    etaBos C α p = bathEtaBos C α p := by
  unfold etaBos; rw [dite_eq_right (fun ⟨β, hβ⟩ => hnot β hβ)]

lemma etaBos_locModeBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 12) (β : Fin 10) :
    etaBos C α (locModeBos β) =
      if α = β.castLE (by omega) then
        Real.sqrt (1 - ∑ q : Fin (modesBos n L_circ), (bathEtaBos C α q) ^ 2)
      else 0 := by
  unfold etaBos
  have hex : ∃ β' : Fin 10, locModeBos (n := n) (L_circ := L_circ) β = locModeBos β' := ⟨β, rfl⟩
  rw [dite_eq_left hex]
  have hch : Classical.choose hex = β := (locModeBos_inj (Classical.choose_spec hex)).symm
  rw [hch]

lemma etaBos_supp {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (hM : 0 < totalStepsBos n L_circ) (α : Fin 12) (p : Fin (modesBos n L_circ))
    (hne : chanBos C p ≠ α) :
    etaBos C α p = 0 := by
  by_cases hloc : ∃ β : Fin 10, p = locModeBos β
  · obtain ⟨β, rfl⟩ := hloc
    rw [chanBos_locModeBos] at hne
    rw [etaBos_locModeBos, ite_eq_right hne.symm]
  · push Not at hloc
    rw [etaBos_of_not_loc C α hloc]
    exact bathEtaBos_supp C hM α p hne

lemma etaBos_unit {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (hM : 0 < totalStepsBos n L_circ) (α : Fin 12) :
    ∑ p : Fin (modesBos n L_circ), (etaBos C α p) ^ 2 = 1 := by
  by_cases h10 : α.val < 10
  · set β : Fin 10 := ⟨α.val, h10⟩
    have hα_eq : α = β.castLE (by omega) := Fin.ext rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (locModeBos (n := n) (L_circ := L_circ) β))]
    have hloc_sq : (etaBos C α (locModeBos β)) ^ 2 =
        1 - ∑ q : Fin (modesBos n L_circ), (bathEtaBos C α q) ^ 2 := by
      rw [etaBos_locModeBos, ite_eq_left hα_eq]
      exact Real.sq_sqrt (sub_nonneg.mpr (by rw [hα_eq]; exact bathEtaBos_sum_sq_le C β))
    have hrest : ∑ p ∈ Finset.univ.erase (locModeBos (n := n) (L_circ := L_circ) β), (etaBos C α p) ^ 2 =
        ∑ q : Fin (modesBos n L_circ), (bathEtaBos C α q) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (locModeBos (n := n) (L_circ := L_circ) β)),
          bathEtaBos_locModeBos, zero_pow (by norm_num), zero_add]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ locModeBos β := Finset.ne_of_mem_erase hp
      by_cases hloc : ∃ β' : Fin 10, p = locModeBos β'
      · obtain ⟨β', rfl⟩ := hloc
        have hne' : α ≠ β'.castLE (by omega) := by
          intro heq; apply hne; congr 1; apply Fin.ext
          have := congrArg Fin.val heq; simp only [Fin.val_castLE] at this; exact this.symm
        rw [etaBos_locModeBos, ite_eq_right hne', bathEtaBos_locModeBos]
      · push Not at hloc; rw [etaBos_of_not_loc C α hloc]
    rw [hloc_sq, hrest]; ring
  · by_cases ha : α = 10
    · subst ha
      rw [Finset.sum_eq_single (mainClkModeBos 0)]
      · rw [etaBos_of_not_loc _ _ (fun β h => by
          have h1 := (mainClkModeBos_bounds (n := n) (L_circ := L_circ) 0).2
          have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β
          rw [h] at h1; omega), bathEtaBos_mainClkModeBos]; simp
      · intro p _ hp
        have hch : chanBos C p ≠ 10 := fun h => hp ((chanBos_eq_10_iff C p).mp h)
        simp [etaBos_supp C hM 10 p hch]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have ha11 : α = 11 := Fin.ext (by have := α.isLt; have : α.val ≠ 10 := fun h => ha (Fin.ext h); omega)
      subst ha11
      rw [Finset.sum_eq_single (mainClkModeBos (Fin.last (totalStepsBos n L_circ)))]
      · rw [etaBos_of_not_loc _ _ (fun β h => by
          have h1 := (mainClkModeBos_bounds (n := n) (L_circ := L_circ) (Fin.last _)).2
          have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β
          rw [h] at h1; omega), bathEtaBos_mainClkModeBos]
        have hne0 : (Fin.last (totalStepsBos n L_circ)).val ≠ 0 := by simp; omega
        rw [ite_eq_right hne0, ite_eq_left rfl]; simp
      · intro p _ hp
        have hch : chanBos C p ≠ 11 := fun h => hp ((chanBos_eq_11_iff C hM p).mp h)
        simp [etaBos_supp C hM 11 p hch]
      · intro h; exact absurd (Finset.mem_univ _) h

lemma dressedBosonAnnih_etaBosC_10 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (hM : 0 < totalStepsBos n L_circ) :
    dressedBosonAnnih (etaBosC C 10) = bosonAnnih (mainClkModeBos 0) := by
  unfold dressedBosonAnnih
  rw [Finset.sum_eq_single (mainClkModeBos 0)]
  · have h1 : etaBos C 10 (mainClkModeBos 0) = 1 := by
      rw [etaBos_of_not_loc _ _ (fun β h => by
        have h1 := (mainClkModeBos_bounds (n := n) (L_circ := L_circ) 0).2
        have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β
        rw [h] at h1; omega), bathEtaBos_mainClkModeBos]; simp
    simp [etaBosC, h1]
  · intro p _ hp
    have hch : chanBos C p ≠ 10 := fun h => hp ((chanBos_eq_10_iff C p).mp h)
    simp [etaBosC, etaBos_supp C hM 10 p hch]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dressedBosonAnnih_etaBosC_11 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (hM : 0 < totalStepsBos n L_circ) :
    dressedBosonAnnih (etaBosC C 11) = bosonAnnih (mainClkModeBos (Fin.last (totalStepsBos n L_circ))) := by
  unfold dressedBosonAnnih
  rw [Finset.sum_eq_single (mainClkModeBos (Fin.last (totalStepsBos n L_circ)))]
  · have h1 : etaBos C 11 (mainClkModeBos (Fin.last (totalStepsBos n L_circ))) = 1 := by
      rw [etaBos_of_not_loc _ _ (fun β h => by
        have h1 := (mainClkModeBos_bounds (n := n) (L_circ := L_circ) (Fin.last _)).2
        have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β
        rw [h] at h1; omega), bathEtaBos_mainClkModeBos]
      have hne0 : (Fin.last (totalStepsBos n L_circ)).val ≠ 0 := by simp; omega
      rw [ite_eq_right hne0, ite_eq_left rfl]; simp
    simp [etaBosC, h1]
  · intro p _ hp
    have hch : chanBos C p ≠ 11 := fun h => hp ((chanBos_eq_11_iff C hM p).mp h)
    simp [etaBosC, etaBos_supp C hM 11 p hch]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Explicit Polynomial Bound on `1 / effKrawtchoukScaleBos` for Balanced 3-Stage Bosonic Circuits:**
    Whenever `|czImbalance V.circ k| ≤ 1` for all `2 * k ≤ L_circ`, the cumulative even–odd
    step-exponent imbalance across ALL 3 stages (`Stage 1: 0, Stage 2: ∈ [-2, 2], straddle: +1,
    Stage 3: 0`) stays in `[-2, 3]`, yielding an explicit polynomial bound on
    `1 / effKrawtchoukScaleBos V.circ` in `(n, L_circ)`! -/
theorem effKrawtchoukScaleBos_inv_poly_of_balanced {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (hbal : ∀ k : ℕ, 2 * k ≤ L_circ → |czImbalance V.circ k| ≤ 1) :
    let M := totalStepsBos n L_circ
    let D := 4 * n * (L_circ + 1) + 4 * n * n + 4
    1 / effKrawtchoukScaleBos V.circ ≤
      4 * ((M + n * n + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 3 * (D : ℝ) ^ 7 := by
  intro M D
  set D_r : ℝ := (D : ℝ)
  have hD_pos : 0 < D_r := by dsimp [D_r, D]; positivity
  have hD_ge1 : (1 : ℝ) ≤ D_r := by dsimp [D_r, D]; exact_mod_cast (by omega : 1 ≤ 4 * n * (L_circ + 1) + 4 * n * n + 4)
  have hη2 : (qubitEtaBos n L_circ) ^ 2 = D_r⁻¹ := by
    unfold qubitEtaBos; rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt hD_pos)]
  -- Integer exponent `stepExp r` such that `(stepAlphaBos V.circ r)^2 = D_r ^ (-(stepExp r))`
  let stepExp : Fin M → ℤ := fun r =>
    if h1 : r.val < n then 1
    else if h2 : r.val < n + L_circ then 2 * (1 + isCZStep (V.circ.steps ⟨r.val - n, by omega⟩))
    else 1
  have hstep_sq : ∀ r : Fin M, (stepAlphaBos V.circ r) ^ 2 = D_r ^ (-(stepExp r)) := by
    intro r; dsimp only [stepAlphaBos, stepExp]
    split_ifs with h1 h2
    · rw [hη2, _root_.zpow_neg_one]
    · cases h : V.circ.steps ⟨r.val - n, by omega⟩ <;> simp only [stepAlpha, isCZStep]
      · rw [← pow_mul, show 2 * 2 = 2 * 2 from rfl, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
      · rw [← pow_mul, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
      · rw [← pow_mul, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
      · rw [← pow_mul, show 4 * 2 = 2 * 4 from rfl, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
    · rw [hη2, _root_.zpow_neg_one]
  let imb : ℕ → ℤ := fun k =>
    ∑ j : Fin k, if hj : 2 * j.val + 1 < M then
      stepExp ⟨2 * j.val, by omega⟩ - stepExp ⟨2 * j.val + 1, hj⟩ else 0
  have himb_bnd : ∀ k : ℕ, 2 * k ≤ M → -2 ≤ imb k ∧ imb k ≤ 3 := by
    intro k hk
    have hn_even := V.hn_even
    have hL_odd := V.hL_odd
    -- Compute imb k explicitly by splitting at n/2 and (n + L_circ - 1)/2
    have hterm : ∀ j : Fin k,
        (if hj : 2 * j.val + 1 < M then stepExp ⟨2 * j.val, by omega⟩ - stepExp ⟨2 * j.val + 1, hj⟩ else 0) =
        if 2 * j.val < n then 0
        else if h2 : 2 * j.val + 1 < n + L_circ then
          2 * (isCZStep (V.circ.steps ⟨2 * j.val - n, by omega⟩) -
               isCZStep (V.circ.steps ⟨2 * j.val + 1 - n, by omega⟩))
        else if 2 * j.val = n + L_circ - 1 then 1
        else 0 := by
      intro j
      have hjM : 2 * j.val + 1 < M := by omega
      rw [dite_eq_left hjM]
      by_cases h1 : 2 * j.val < n
      · rw [ite_eq_left h1]
        have h1' : 2 * j.val + 1 < n := by omega
        simp [stepExp, h1, h1']
      · rw [ite_eq_right h1]
        by_cases h2 : 2 * j.val + 1 < n + L_circ
        · rw [dite_eq_left h2]
          have h2a : 2 * j.val < n + L_circ := by omega
          have h1' : ¬(2 * j.val + 1 < n) := by omega
          simp only [stepExp, dite_eq_right h1, dite_eq_right h1', dite_eq_left h2a, dite_eq_left h2]
          ring
        · rw [dite_eq_right h2]
          by_cases h3 : 2 * j.val = n + L_circ - 1
          · rw [ite_eq_left h3]
            have h3a : 2 * j.val < n + L_circ := by omega
            have h1' : ¬(2 * j.val + 1 < n) := by omega
            have hstep_last : isCZStep (V.circ.steps ⟨2 * j.val - n, by omega⟩) = 0 := by
              -- Step L_circ - 1 cannot be CZ because final bank of every qubit is QBank.C,
              -- whereas an even CZ outputs C × D (some qubit in QBank.D ≠ QBank.C)!
              have heven_last : ((2 * j.val - n) % 2 == 0) = true := by
                simp; omega
              have hval := V.circ.hvalid ⟨2 * j.val - n, by omega⟩
              have hstep_eq : (⟨2 * j.val - n, by omega⟩ : Fin L_circ).succ = Fin.last L_circ := by
                apply Fin.ext; simp; omega
              cases hg : V.circ.steps ⟨2 * j.val - n, by omega⟩ with
              | H _ => rfl
              | T _ => rfl
              | Xfer _ _ _ => rfl
              | CZ a b hne =>
                exfalso
                have hbk := V.circ.hbank_step ⟨2 * j.val - n, by omega⟩ b
                rw [hstep_eq, V.hfin_C b, hg, heven_last] at hbk
                simp [BankedGate.nextBank, hne.symm] at hbk
            simp only [stepExp, dite_eq_right h1, dite_eq_right h1', dite_eq_left h3a, dite_eq_right h2, hstep_last]
            ring
          · rw [ite_eq_right h3]
            have h1' : ¬(2 * j.val + 1 < n) := by omega
            have h2a : ¬(2 * j.val < n + L_circ) := by omega
            simp [stepExp, h1, h1', h2a, h2]
    -- Compare imb k against 2 * czImbalance V.circ k_circ + (0 or 1)
    let k_c : ℕ := min (k - n / 2) ((L_circ - 1) / 2)
    have hkc_le : 2 * k_c ≤ L_circ := by dsimp [k_c]; omega
    have hbal_kc := abs_le.mp (hbal k_c hkc_le)
    let bonus : ℤ := if (n + L_circ - 1) / 2 < k then 1 else 0
    have himb_eq : imb k = 2 * czImbalance V.circ k_c + bonus := by
      dsimp only [imb]
      simp_rw [hterm]
      -- Split each term into the Stage 2 CZ part and the straddle bonus part
      have hsplit : ∀ j : Fin k,
          (if 2 * j.val < n then (0 : ℤ)
           else if h2 : 2 * j.val + 1 < n + L_circ then
             2 * (isCZStep (V.circ.steps ⟨2 * j.val - n, by omega⟩) -
                  isCZStep (V.circ.steps ⟨2 * j.val + 1 - n, by omega⟩))
           else if 2 * j.val = n + L_circ - 1 then 1 else 0) =
          (if h2 : n ≤ 2 * j.val ∧ 2 * j.val + 1 < n + L_circ then
             2 * (isCZStep (V.circ.steps ⟨2 * j.val - n, by omega⟩) -
                  isCZStep (V.circ.steps ⟨2 * j.val + 1 - n, by omega⟩))
           else 0) +
          (if 2 * j.val = n + L_circ - 1 then 1 else 0) := by
        intro j
        by_cases h1 : 2 * j.val < n
        · have hne : 2 * j.val ≠ n + L_circ - 1 := by omega
          simp [h1, hne, show ¬(n ≤ 2 * j.val) by omega]
        · by_cases h2 : 2 * j.val + 1 < n + L_circ
          · have hne : 2 * j.val ≠ n + L_circ - 1 := by omega
            have hge : n ≤ 2 * j.val := by omega
            simp [h1, h2, hne, hge]
          · simp [h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · -- Stage 2 CZ sum equals 2 * czImbalance V.circ k_c
        unfold czImbalance
        rw [Finset.mul_sum]
        let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k => n ≤ 2 * j.val ∧ 2 * j.val + 1 < n + L_circ
        have hS_eq :
            ∑ j : Fin k, (if h2 : n ≤ 2 * j.val ∧ 2 * j.val + 1 < n + L_circ then
              2 * (isCZStep (V.circ.steps ⟨2 * j.val - n, by omega⟩) -
                   isCZStep (V.circ.steps ⟨2 * j.val + 1 - n, by omega⟩)) else 0) =
            ∑ j ∈ S, (if h2 : n ≤ 2 * j.val ∧ 2 * j.val + 1 < n + L_circ then
              2 * (isCZStep (V.circ.steps ⟨2 * j.val - n, by omega⟩) -
                   isCZStep (V.circ.steps ⟨2 * j.val + 1 - n, by omega⟩)) else 0) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hnot : ¬(n ≤ 2 * j.val ∧ 2 * j.val + 1 < n + L_circ) := fun h =>
            hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact dite_eq_right hnot
        rw [hS_eq]
        refine Finset.sum_bij'
          (fun j hj => ⟨j.val - n / 2, by
            have hcond := (Finset.mem_filter.mp hj).2; dsimp [k_c]; omega⟩)
          (fun j _ => ⟨j.val + n / 2, by dsimp [k_c] at j; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [k_c] at j; simp; omega⟩)
          (fun j hj => by
            have hcond := (Finset.mem_filter.mp hj).2
            apply Fin.ext; simp; omega)
          (fun j _ => by apply Fin.ext; simp)
          (fun j hj => by
            have hcond := (Finset.mem_filter.mp hj).2
            have h1 : 2 * (j.val - n / 2) + 1 < L_circ := by omega
            rw [dite_eq_left hcond, dite_eq_left h1]
            have ha : (⟨2 * j.val - n, by omega⟩ : Fin L_circ) = ⟨2 * (j.val - n / 2), by omega⟩ :=
              Fin.ext (by simp; omega)
            have hb : (⟨2 * j.val + 1 - n, by omega⟩ : Fin L_circ) = ⟨2 * (j.val - n / 2) + 1, h1⟩ :=
              Fin.ext (by simp; omega)
            rw [ha, hb])
      · -- Straddle bonus sum equals bonus
        by_cases hlt : (n + L_circ - 1) / 2 < k
        · rw [Finset.sum_eq_single ⟨(n + L_circ - 1) / 2, hlt⟩]
          · simp only [bonus, ite_eq_left hlt]
            have heq : 2 * ((n + L_circ - 1) / 2) = n + L_circ - 1 := by omega
            simp [heq]
          · intro j _ hj; apply ite_eq_right; intro heq; apply hj; apply Fin.ext; simp; omega
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [bonus, ite_eq_right hlt]
          refine Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
    have hbon : 0 ≤ bonus ∧ bonus ≤ 1 := by dsimp [bonus]; split_ifs <;> omega
    omega
  -- Exact closed form for `(clkEtaRawBos V.circ (2k))^2`
  have heven_rec : ∀ (k : ℕ) (hk : 2 * k ≤ M),
      (clkEtaRawBos V.circ ⟨2 * k, by omega⟩) ^ 2 =
        (∏ j : Fin k,
          (((2 * j.val + 2 : ℕ) : ℝ) * ((M - (2 * j.val + 1) : ℕ) : ℝ)) /
          (((2 * j.val + 1 : ℕ) : ℝ) * ((M - 2 * j.val : ℕ) : ℝ))) *
        D_r ^ (-(imb k)) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (⟨2 * 0, by omega⟩ : Fin (M + 1)) = 0 := Fin.ext rfl
      rw [h0, clkEtaRawBos_zero]; simp [imb]
    | succ k ih =>
      have hk_prev : 2 * k ≤ M := by omega
      have h2k_lt : 2 * k < M := by omega
      have h2k1_lt : 2 * k + 1 < M := by omega
      have hstep1 : clkEtaRawBos V.circ ⟨2 * k + 1, by omega⟩ =
          Real.sqrt (((2 * k + 1 : ℕ) : ℝ) * ((M - 2 * k : ℕ) : ℝ)) /
            (clkEtaRawBos V.circ ⟨2 * k, by omega⟩ * stepAlphaBos V.circ ⟨2 * k, h2k_lt⟩) :=
        clkEtaRawBos_succ V.circ ⟨2 * k, h2k_lt⟩
      have hstep2 : clkEtaRawBos V.circ ⟨2 * (k + 1), by omega⟩ =
          Real.sqrt (((2 * k + 2 : ℕ) : ℝ) * ((M - (2 * k + 1) : ℕ) : ℝ)) /
            (clkEtaRawBos V.circ ⟨2 * k + 1, by omega⟩ * stepAlphaBos V.circ ⟨2 * k + 1, h2k1_lt⟩) := by
        have heq : (⟨2 * (k + 1), by omega⟩ : Fin (M + 1)) = (⟨2 * k + 1, h2k1_lt⟩ : Fin M).succ :=
          Fin.ext (by simp; omega)
        rw [heq, clkEtaRawBos_succ]; rfl
      have hsq2 : (clkEtaRawBos V.circ ⟨2 * (k + 1), by omega⟩) ^ 2 =
          ((((2 * k + 2 : ℕ) : ℝ) * ((M - (2 * k + 1) : ℕ) : ℝ)) /
            (((2 * k + 1 : ℕ) : ℝ) * ((M - 2 * k : ℕ) : ℝ))) *
          ((stepAlphaBos V.circ ⟨2 * k, h2k_lt⟩) ^ 2 /
            (stepAlphaBos V.circ ⟨2 * k + 1, h2k1_lt⟩) ^ 2) *
          (clkEtaRawBos V.circ ⟨2 * k, by omega⟩) ^ 2 := by
        rw [hstep2, div_pow, Real.sq_sqrt (by positivity), mul_pow, hstep1, div_pow,
            Real.sq_sqrt (by positivity), mul_pow]
        have h1 : (clkEtaRawBos V.circ ⟨2 * k, by omega⟩) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (clkEtaRawBos_pos _ _))
        have h2 : (stepAlphaBos V.circ ⟨2 * k, h2k_lt⟩) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (stepAlphaBos_pos _ _))
        have h3 : (stepAlphaBos V.circ ⟨2 * k + 1, h2k1_lt⟩) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (stepAlphaBos_pos _ _))
        have h4 : (((2 * k + 1 : ℕ) : ℝ) * ((M - 2 * k : ℕ) : ℝ)) ≠ 0 :=
          mul_ne_zero (by positivity) (by exact_mod_cast (by omega : M - 2 * k ≠ 0))
        field_simp
      rw [hsq2, ih hk_prev, hstep_sq ⟨2 * k, h2k_lt⟩, hstep_sq ⟨2 * k + 1, h2k1_lt⟩,
          ← zpow_sub₀ (ne_of_gt hD_pos), Fin.prod_univ_castSucc]
      have himb_s : imb (k + 1) = imb k + (stepExp ⟨2 * k, h2k_lt⟩ - stepExp ⟨2 * k + 1, h2k1_lt⟩) := by
        dsimp only [imb]; rw [Fin.sum_univ_castSucc]; simp [Fin.last, h2k1_lt]
      have hpow_rhs : D_r ^ (-(imb (k + 1))) =
          D_r ^ (-(imb k)) * D_r ^ (-(stepExp ⟨2 * k, h2k_lt⟩ - stepExp ⟨2 * k + 1, h2k1_lt⟩)) := by
        rw [himb_s, neg_add, zpow_add₀ (ne_of_gt hD_pos)]
      have hexp : -(stepExp ⟨2 * k, h2k_lt⟩) - -(stepExp ⟨2 * k + 1, h2k1_lt⟩) =
          -(stepExp ⟨2 * k, h2k_lt⟩ - stepExp ⟨2 * k + 1, h2k1_lt⟩) := by ring
      rw [hpow_rhs, hexp]; simp only [Fin.val_last, Fin.val_castSucc]; ring
  -- Bound the Krawtchouk ratio product in [1/(M+1), M+1]
  have hprod_upper : ∀ (k : ℕ) (hk : 2 * k ≤ M),
      (∏ j : Fin k, (((2 * j.val + 2 : ℕ) : ℝ) * ((M - (2 * j.val + 1) : ℕ) : ℝ)) /
        (((2 * j.val + 1 : ℕ) : ℝ) * ((M - 2 * j.val : ℕ) : ℝ))) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      have hfactor : (((2 * k + 2 : ℕ) : ℝ) * ((M - (2 * k + 1) : ℕ) : ℝ)) /
          (((2 * k + 1 : ℕ) : ℝ) * ((M - 2 * k : ℕ) : ℝ)) ≤
          ((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((M - 2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 2 * k)
        rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) hpos1]
        have hle1 : ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * (k + 1) + 1)
        have hle2 : ((M - (2 * k + 1) : ℕ) : ℝ) ≤ ((M - 2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : M - (2 * k + 1) ≤ M - 2 * k)
        have hprod := mul_le_mul hle1 hle2 (by positivity) (by positivity)
        nlinarith
      calc _ ≤ ((2 * k + 1 : ℕ) : ℝ) * (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) :=
            mul_le_mul (ih (by omega)) hfactor (by positivity) (by positivity)
        _ = ((2 * (k + 1) + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ (by positivity)
  have hprod_lower : ∀ (k : ℕ) (hk : 2 * k ≤ M),
      ((M - 2 * k + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤
      (∏ j : Fin k, (((2 * j.val + 2 : ℕ) : ℝ) * ((M - (2 * j.val + 1) : ℕ) : ℝ)) /
        (((2 * j.val + 1 : ℕ) : ℝ) * ((M - 2 * j.val : ℕ) : ℝ))) := by
    intro k hk; induction k with
    | zero => simp; rw [div_self (by positivity)]
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      have hfactor : ((M - 2 * (k + 1) + 1 : ℕ) : ℝ) / ((M - 2 * k + 1 : ℕ) : ℝ) ≤
          (((2 * k + 2 : ℕ) : ℝ) * ((M - (2 * k + 1) : ℕ) : ℝ)) /
          (((2 * k + 1 : ℕ) : ℝ) * ((M - 2 * k : ℕ) : ℝ)) := by
        have hpos1 : (0 : ℝ) < ((M - 2 * k + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * ((M - 2 * k : ℕ) : ℝ) :=
          mul_pos (by positivity) (by exact_mod_cast (by omega : 0 < M - 2 * k))
        rw [div_le_div_iff₀ hpos1 hpos2]
        have h1 : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
        have h2 : ((M - 2 * (k + 1) + 1 : ℕ) : ℝ) * ((M - 2 * k : ℕ) : ℝ) ≤
            ((M - (2 * k + 1) : ℕ) : ℝ) * ((M - 2 * k + 1 : ℕ) : ℝ) := by
          have ha : M - 2 * (k + 1) + 1 = M - (2 * k + 1) := by omega
          rw [ha]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : M - 2 * k ≤ M - 2 * k + 1)) (by positivity)
        calc ((M - 2 * (k + 1) + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * ((M - 2 * k : ℕ) : ℝ))
            = ((2 * k + 1 : ℕ) : ℝ) * (((M - 2 * (k + 1) + 1 : ℕ) : ℝ) * ((M - 2 * k : ℕ) : ℝ)) := by ring
          _ ≤ ((2 * k + 2 : ℕ) : ℝ) * (((M - (2 * k + 1) : ℕ) : ℝ) * ((M - 2 * k + 1 : ℕ) : ℝ)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (((2 * k + 2 : ℕ) : ℝ) * ((M - (2 * k + 1) : ℕ) : ℝ)) * ((M - 2 * k + 1 : ℕ) : ℝ) := by ring
      calc ((M - 2 * (k + 1) + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)
          = (((M - 2 * k + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) *
            (((M - 2 * (k + 1) + 1 : ℕ) : ℝ) / ((M - 2 * k + 1 : ℕ) : ℝ)) := by
            have hne : ((M - 2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ _ := mul_le_mul (ih (by omega)) hfactor (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have hterm_le : ∀ r : Fin (M + 1), (clkEtaRawBos V.circ r) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7 := by
    intro r
    have hM1_ge1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
    by_cases heven : r.val % 2 = 0
    · let k := r.val / 2
      have hr_eq : r = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hr_eq, heven_rec k (by omega)]
      have hp_le : (∏ j : Fin k, (((2 * j.val + 2 : ℕ) : ℝ) * ((M - (2 * j.val + 1) : ℕ) : ℝ)) /
          (((2 * j.val + 1 : ℕ) : ℝ) * ((M - 2 * j.val : ℕ) : ℝ))) ≤ ((M + 1 : ℕ) : ℝ) :=
        le_trans (hprod_upper k (by omega)) (by exact_mod_cast (by omega : 2 * k + 1 ≤ M + 1))
      have hz : D_r ^ (-(imb k)) ≤ D_r ^ (2 : ℤ) := zpow_le_zpow_right₀ hD_ge1 (by linarith [(himb_bnd k (by omega)).1])
      calc _ ≤ ((M + 1 : ℕ) : ℝ) * D_r ^ (2 : ℤ) := mul_le_mul hp_le hz (by positivity) (by positivity)
        _ = ((M + 1 : ℕ) : ℝ) * D_r ^ 2 := by norm_cast
        _ ≤ ((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7 :=
            mul_le_mul (by calc ((M + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
                              _ ≤ ((M + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_right₀ hM1_ge1 (by norm_num))
              (pow_le_pow_right₀ hD_ge1 (by norm_num)) (by positivity) (by positivity)
    · let k := r.val / 2
      have h2k_lt : 2 * k < M := by omega
      have hr_eq : r = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hr_eq]
      have hstep1 : clkEtaRawBos V.circ ⟨2 * k + 1, by omega⟩ =
          Real.sqrt (((2 * k + 1 : ℕ) : ℝ) * ((M - 2 * k : ℕ) : ℝ)) /
            (clkEtaRawBos V.circ ⟨2 * k, by omega⟩ * stepAlphaBos V.circ ⟨2 * k, h2k_lt⟩) :=
        clkEtaRawBos_succ V.circ ⟨2 * k, h2k_lt⟩
      rw [hstep1, div_pow, Real.sq_sqrt (by positivity), mul_pow, heven_rec k (by omega), hstep_sq ⟨2 * k, h2k_lt⟩]
      have hnum_le : (((2 * k + 1 : ℕ) : ℝ) * ((M - 2 * k : ℕ) : ℝ)) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : ((2 * k + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ M + 1)
        have h2 : ((M - 2 * k : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M - 2 * k ≤ M + 1)
        nlinarith
      have hprod_ge : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤
          ∏ j : Fin k, (((2 * j.val + 2 : ℕ) : ℝ) * ((M - (2 * j.val + 1) : ℕ) : ℝ)) /
            (((2 * j.val + 1 : ℕ) : ℝ) * ((M - 2 * j.val : ℕ) : ℝ)) :=
        le_trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ M - 2 * k + 1)) (by positivity))
          (hprod_lower k (by omega))
      have hz1 : D_r ^ (-3 : ℤ) ≤ D_r ^ (-(imb k)) :=
        zpow_le_zpow_right₀ hD_ge1 (by linarith [(himb_bnd k (by omega)).2])
      have hz2 : D_r ^ (-4 : ℤ) ≤ D_r ^ (-(stepExp ⟨2 * k, h2k_lt⟩)) := by
        apply zpow_le_zpow_right₀ hD_ge1; dsimp only [stepExp]
        split_ifs
        · omega
        · cases V.circ.steps ⟨2 * k - n, by omega⟩ <;> simp [isCZStep]
        · omega
      have hden_ge : (1 / ((M + 1 : ℕ) : ℝ)) * D_r ^ (-7 : ℤ) ≤
          (∏ j : Fin k, (((2 * j.val + 2 : ℕ) : ℝ) * ((M - (2 * j.val + 1) : ℕ) : ℝ)) /
            (((2 * j.val + 1 : ℕ) : ℝ) * ((M - 2 * j.val : ℕ) : ℝ))) *
          D_r ^ (-(imb k)) * D_r ^ (-(stepExp ⟨2 * k, h2k_lt⟩)) := by
        have h1 := mul_le_mul hprod_ge hz1 (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
        calc (1 / ((M + 1 : ℕ) : ℝ)) * D_r ^ (-7 : ℤ)
            = ((1 / ((M + 1 : ℕ) : ℝ)) * D_r ^ (-3 : ℤ)) * D_r ^ (-4 : ℤ) := by
              rw [mul_assoc, ← zpow_add₀ (ne_of_gt hD_pos)]; norm_num
          _ ≤ _ := mul_le_mul h1 hz2 (by positivity) (by positivity)
      calc _ ≤ ((M + 1 : ℕ) : ℝ) ^ 2 / ((1 / ((M + 1 : ℕ) : ℝ)) * D_r ^ (-7 : ℤ)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = ((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7 := by
            have h7 : D_r ^ (-7 : ℤ) = (D_r ^ 7)⁻¹ := by
              rw [show (-7 : ℤ) = -((7 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
            rw [h7]; field_simp
  unfold effKrawtchoukScaleBos clkNormSqBos
  rw [one_div_one_div]
  have hs1 : ∑ r : Fin (M + 1), (clkEtaRawBos V.circ r) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7) := by
    calc _ ≤ ∑ _r : Fin (M + 1), (((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7) := Finset.sum_le_sum fun r _ => hterm_le r
      _ = ((M + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7) := by simp
  have hs2 : ∑ _k : Fin n, ∑ s : Fin n,
      (clkEtaRawBos V.circ ⟨n + L_circ + s.val + 1, by unfold totalStepsBos; omega⟩) ^ 2 ≤
      ((n * n : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7) := by
    calc _ ≤ ∑ _k : Fin n, ∑ _s : Fin n, (((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun s _ => hterm_le _
      _ = ((n * n : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7) := by simp; ring
  have h1_le : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7 := by
    have hM1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M + 1))
    have hD7 : (1 : ℝ) ≤ D_r ^ 7 := one_le_pow₀ hD_ge1
    nlinarith
  have hsum : (∑ r : Fin (M + 1), (clkEtaRawBos V.circ r) ^ 2) +
      (∑ _k : Fin n, ∑ s : Fin n, (clkEtaRawBos V.circ ⟨n + L_circ + s.val + 1, by unfold totalStepsBos; omega⟩) ^ 2) + 1 ≤
      ((M + n * n + 2 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7) := by
    push_cast at hs1 hs2 h1_le ⊢; linarith
  calc 4 * ((∑ r : Fin (M + 1), (clkEtaRawBos V.circ r) ^ 2) +
        (∑ _k : Fin n, ∑ s : Fin n, (clkEtaRawBos V.circ ⟨n + L_circ + s.val + 1, by unfold totalStepsBos; omega⟩) ^ 2) + 1)
      ≤ 4 * (((M + n * n + 2 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7)) := by linarith
    _ = 4 * ((M + n * n + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 3 * D_r ^ 7 := by ring

end BosonChannelsAndOverlaps

/-! ## Part 3c: Constructive Universal Bosonic Circuit Compiler (`compileBosonCircuit`) -/

section BosonCircuitCompiler

/-- Even total qubit count `n_tot ≥ 4` lifting `n_log + 3` qubits from `compileUnivCircuit`. -/
def bosQubits (n_log : ℕ) : ℕ := (n_log + 3) + (n_log + 3) % 2

lemma bosQubits_ge_four (n_log : ℕ) : 4 ≤ bosQubits n_log := by
  unfold bosQubits; omega

lemma bosQubits_even (n_log : ℕ) : bosQubits n_log % 2 = 0 := by
  unfold bosQubits; omega

lemma bosQubits_ge_add3 (n_log : ℕ) : n_log + 3 ≤ bosQubits n_log := by
  unfold bosQubits; omega

/-- Lift a `BankedGate m` to `BankedGate n` along `hmn : m ≤ n`. -/
def liftBankedGate {m n : ℕ} (hmn : m ≤ n) : BankedGate m → BankedGate n
  | .H j => .H (j.castLE hmn)
  | .T j => .T (j.castLE hmn)
  | .Xfer j src dst => .Xfer (j.castLE hmn) src dst
  | .CZ j k hne => .CZ (j.castLE hmn) (k.castLE hmn) (fun h => hne (Fin.castLE_injective hmn h))

lemma liftBankedGate_actsOn {m n : ℕ} (hmn : m ≤ n) (g : BankedGate m) (q : Fin n) :
    (liftBankedGate hmn g).actsOn q =
      if hq : q.val < m then g.actsOn ⟨q.val, hq⟩ else false := by
  cases g with
  | H j =>
    by_cases hq : q.val < m
    · rw [dite_eq_left hq]; simp [liftBankedGate, BankedGate.actsOn, Fin.ext_iff]
    · rw [dite_eq_right hq]; simp only [liftBankedGate, BankedGate.actsOn, beq_eq_false_iff_ne]
      intro h; apply hq; have := congrArg Fin.val h; simp at this; omega
  | T j =>
    by_cases hq : q.val < m
    · rw [dite_eq_left hq]; simp [liftBankedGate, BankedGate.actsOn, Fin.ext_iff]
    · rw [dite_eq_right hq]; simp only [liftBankedGate, BankedGate.actsOn, beq_eq_false_iff_ne]
      intro h; apply hq; have := congrArg Fin.val h; simp at this; omega
  | Xfer j src dst =>
    by_cases hq : q.val < m
    · rw [dite_eq_left hq]; simp [liftBankedGate, BankedGate.actsOn, Fin.ext_iff]
    · rw [dite_eq_right hq]; simp only [liftBankedGate, BankedGate.actsOn, beq_eq_false_iff_ne]
      intro h; apply hq; have := congrArg Fin.val h; simp at this; omega
  | CZ j k hne =>
    by_cases hq : q.val < m
    · rw [dite_eq_left hq]
      simp only [liftBankedGate, BankedGate.actsOn]
      have h1 : (q == j.castLE hmn) = (⟨q.val, hq⟩ == j) := by
        by_cases he : q.val = j.val
        · have he1 : q = j.castLE hmn := Fin.ext he
          have he2 : (⟨q.val, hq⟩ : Fin m) = j := Fin.ext he
          rw [beq_iff_eq.mpr he1, beq_iff_eq.mpr he2]
        · have he1 : q ≠ j.castLE hmn := fun h => he (congrArg Fin.val h)
          have he2 : (⟨q.val, hq⟩ : Fin m) ≠ j := fun h => he (congrArg Fin.val h)
          rw [beq_eq_false_iff_ne.mpr he1, beq_eq_false_iff_ne.mpr he2]
      have h2 : (q == k.castLE hmn) = (⟨q.val, hq⟩ == k) := by
        by_cases he : q.val = k.val
        · have he1 : q = k.castLE hmn := Fin.ext he
          have he2 : (⟨q.val, hq⟩ : Fin m) = k := Fin.ext he
          rw [beq_iff_eq.mpr he1, beq_iff_eq.mpr he2]
        · have he1 : q ≠ k.castLE hmn := fun h => he (congrArg Fin.val h)
          have he2 : (⟨q.val, hq⟩ : Fin m) ≠ k := fun h => he (congrArg Fin.val h)
          rw [beq_eq_false_iff_ne.mpr he1, beq_eq_false_iff_ne.mpr he2]
      rw [h1, h2]
    · rw [dite_eq_right hq]; simp only [liftBankedGate, BankedGate.actsOn, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne]
      constructor <;> (intro h; apply hq; have := congrArg Fin.val h; simp at this; omega)

lemma liftBankedGate_nextBank {m n : ℕ} (hmn : m ≤ n) (even : Bool) (g : BankedGate m)
    (cur : QBank) (q : Fin n) :
    (liftBankedGate hmn g).nextBank even cur q =
      if hq : q.val < m then g.nextBank even cur ⟨q.val, hq⟩ else cur := by
  cases g with
  | H j =>
    by_cases hq : q.val < m
    · rw [dite_eq_left hq]; simp [liftBankedGate, BankedGate.nextBank, Fin.ext_iff]
    · rw [dite_eq_right hq]; simp only [liftBankedGate, BankedGate.nextBank]
      exact ite_eq_right (fun h => hq (by have := congrArg Fin.val h; simp at this; omega))
  | T j =>
    by_cases hq : q.val < m
    · rw [dite_eq_left hq]; simp [liftBankedGate, BankedGate.nextBank, Fin.ext_iff]
    · rw [dite_eq_right hq]; simp only [liftBankedGate, BankedGate.nextBank]
      exact ite_eq_right (fun h => hq (by have := congrArg Fin.val h; simp at this; omega))
  | Xfer j src dst =>
    by_cases hq : q.val < m
    · rw [dite_eq_left hq]; simp [liftBankedGate, BankedGate.nextBank, Fin.ext_iff]
    · rw [dite_eq_right hq]; simp only [liftBankedGate, BankedGate.nextBank]
      exact ite_eq_right (fun h => hq (by have := congrArg Fin.val h; simp at this; omega))
  | CZ j k hne =>
    by_cases hq : q.val < m
    · rw [dite_eq_left hq]; simp [liftBankedGate, BankedGate.nextBank, Fin.ext_iff]
    · rw [dite_eq_right hq]; simp only [liftBankedGate, BankedGate.nextBank]
      rw [ite_eq_right (fun h => hq (by have := congrArg Fin.val h; simp at this; omega)),
          ite_eq_right (fun h => hq (by have := congrArg Fin.val h; simp at this; omega))]

lemma liftBankedGate_validAt {m n : ℕ} (hmn : m ≤ n) (even : Bool) (g : BankedGate m)
    (bk : Fin n → QBank) :
    (liftBankedGate hmn g).validAt even bk ↔ g.validAt even (fun q => bk (q.castLE hmn)) := by
  cases g <;> simp [liftBankedGate, BankedGate.validAt]

lemma liftBankedGate_isCZStep {m n : ℕ} (hmn : m ≤ n) (g : BankedGate m) :
    isCZStep (liftBankedGate hmn g) = isCZStep g := by
  cases g <;> rfl

lemma compileGateBlocks_a0B {n : ℕ} (a0B czP : Bool) (g : UnivGate n) :
    (compileGateBlocks a0B czP g).2.1 = !a0B := by
  cases g with
  | H _ => rfl
  | T _ => rfl
  | Tdg _ => rfl
  | CZ _ _ _ => dsimp [compileGateBlocks]; split_ifs <;> rfl

lemma compileBlocks_a0B {n : ℕ} (a0B czP : Bool) (W : List (UnivGate n)) :
    (compileBlocks a0B czP W).2.1 = if W.length % 2 = 0 then a0B else !a0B := by
  induction W generalizing a0B czP with
  | nil => simp [compileBlocks]
  | cons g gs ih =>
    simp only [compileBlocks, ih, compileGateBlocks_a0B, List.length_cons]
    by_cases h : gs.length % 2 = 0
    · have h1 : ¬((gs.length + 1) % 2 = 0) := by omega
      cases a0B <;> simp [h, h1]
    · have h1 : (gs.length + 1) % 2 = 0 := by omega
      cases a0B <;> simp [h, h1]

lemma compileUnivCircuit_uncompute_finalBank {n : ℕ} (V : List (UnivGate n)) (out : Fin n) :
    ∀ q : Fin (n + 3),
      (compileUnivCircuit (uncomputeCircuit V out)).bankOf
        (Fin.last (compiledLength (uncomputeCircuit V out))) q = QBank.A := by
  intro q
  set W := uncomputeCircuit V out
  set bs := (compileBlocks false false W).1
  have hspec := compileBlocks_spec false false W
  have ha0B : (compileBlocks false false W).2.1 = false := by
    rw [compileBlocks_a0B]
    have hlen : W.length % 2 = 0 := by dsimp [W]; rw [uncomputeCircuit_length]; omega
    simp [hlen]
  have hfin : blockListFinalBank (restBank n false) bs = fun _ => QBank.A := by
    rw [hspec.2.2.1, ha0B]; funext j; simp [restBank]
  have hbk := (expandBlocks_bank_and_valid (restBank n false) bs hspec.2.1).1 bs.length le_rfl
  rw [List.take_length, hfin] at hbk
  exact congrFun hbk q

/-- Compiled odd step count of the bosonic 3-stage Stage 2 circuit for `uncomputeCircuit V out`. -/
def bosCompiledLength {n_log : ℕ} (V : List (UnivGate n_log)) (out : Fin n_log) : ℕ :=
  bosQubits n_log + compiledLength (uncomputeCircuit V out) + 9 + bosQubits n_log

/-- Concrete step sequence of `compileBosonCircuit`:
    1. `n_tot` transfers `Xfer j .C .A`,
    2. lifted `compileUnivCircuit (uncomputeCircuit V out)` (`L₀` steps, multiple of 6),
    3. 9-step odd-parity identity-on-`|0⟩` gadget (`Xfer/T/Xfer` on `anc0, anc1, anc2`),
    4. `n_tot` transfers `Xfer j .A .C`. -/
noncomputable def bosCompiledSteps {n_log : ℕ} (V : List (UnivGate n_log)) (out : Fin n_log)
    (r : Fin (bosCompiledLength V out)) : BankedGate (bosQubits n_log) :=
  let n_tot := bosQubits n_log
  let C₀ := compileUnivCircuit (uncomputeCircuit V out)
  let L₀ := compiledLength (uncomputeCircuit V out)
  let a0 : Fin n_tot := ⟨n_log, by have := bosQubits_ge_add3 n_log; omega⟩
  let a1 : Fin n_tot := ⟨n_log + 1, by have := bosQubits_ge_add3 n_log; omega⟩
  let a2 : Fin n_tot := ⟨n_log + 2, by have := bosQubits_ge_add3 n_log; omega⟩
  if h1 : r.val < n_tot then
    BankedGate.Xfer ⟨r.val, h1⟩ .C .A
  else if h2 : r.val < n_tot + L₀ then
    liftBankedGate (bosQubits_ge_add3 n_log) (C₀.steps ⟨r.val - n_tot, by omega⟩)
  else if h3 : r.val < n_tot + L₀ + 9 then
    match r.val - (n_tot + L₀) with
    | 0 => BankedGate.Xfer a0 .A .B
    | 1 => BankedGate.Xfer a1 .A .B
    | 2 => BankedGate.Xfer a2 .A .B
    | 3 => BankedGate.T a0
    | 4 => BankedGate.T a1
    | 5 => BankedGate.T a2
    | 6 => BankedGate.Xfer a0 .B .A
    | 7 => BankedGate.Xfer a1 .B .A
    | _ => BankedGate.Xfer a2 .B .A
  else
    BankedGate.Xfer ⟨r.val - (n_tot + L₀ + 9), by
      have hr := r.isLt; unfold bosCompiledLength at hr; omega⟩ .A .C

/-- Helper: every step in `bosCompiledSteps` acts on a designated qubit `stepPrimaryQubit`,
    and any 3 consecutive steps have 3 distinct primary qubits. -/
private noncomputable def bosStepQubit {n_log : ℕ} (V : List (UnivGate n_log)) (out : Fin n_log)
    (r : Fin (bosCompiledLength V out)) : Fin (bosQubits n_log) :=
  let n_tot := bosQubits n_log
  let L₀ := compiledLength (uncomputeCircuit V out)
  let bs := (compileBlocks false false (uncomputeCircuit V out)).1
  let a0 : Fin n_tot := ⟨n_log, by have := bosQubits_ge_add3 n_log; omega⟩
  let a1 : Fin n_tot := ⟨n_log + 1, by have := bosQubits_ge_add3 n_log; omega⟩
  let a2 : Fin n_tot := ⟨n_log + 2, by have := bosQubits_ge_add3 n_log; omega⟩
  if h1 : r.val < n_tot then ⟨r.val, h1⟩
  else if h2 : r.val < n_tot + L₀ then
    let t := r.val - n_tot
    let b := t / 6
    have hb : b < bs.length := by
      have hL_eq : L₀ = 6 * bs.length := rfl
      have : t < 6 * bs.length := by omega
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hsp := blockListValid_at (compileBlocks_spec false false (uncomputeCircuit V out)).2.1 b hb
    match t % 6 with
    | 0 => (Classical.choose hsp.2.2.2.2.2.2.1).castLE (bosQubits_ge_add3 n_log)
    | 1 => a1
    | 2 => a2
    | 3 => (Classical.choose hsp.2.2.2.2.2.2.2.1).castLE (bosQubits_ge_add3 n_log)
    | 4 => a1
    | _ => a2
  else if h3 : r.val < n_tot + L₀ + 9 then
    match (r.val - (n_tot + L₀)) % 3 with
    | 0 => a0
    | 1 => a1
    | _ => a2
  else
    ⟨r.val - (n_tot + L₀ + 9), by
      have hr := r.isLt; unfold bosCompiledLength at hr; omega⟩

private lemma bosCompiledSteps_actsOn_bosStepQubit {n_log : ℕ} (V : List (UnivGate n_log))
    (out : Fin n_log) (r : Fin (bosCompiledLength V out)) :
    (bosCompiledSteps V out r).actsOn (bosStepQubit V out r) = true := by
  set n_tot := bosQubits n_log
  set L₀ := compiledLength (uncomputeCircuit V out)
  set bs := (compileBlocks false false (uncomputeCircuit V out)).1
  have hn3 := bosQubits_ge_add3 n_log
  unfold bosCompiledSteps bosStepQubit
  by_cases h1 : r.val < n_tot
  · rw [dite_eq_left h1, dite_eq_left h1]; simp [BankedGate.actsOn]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : r.val < n_tot + L₀
    · rw [dite_eq_left h2, dite_eq_left h2]
      dsimp only
      set t := r.val - n_tot
      have hL_eq : L₀ = 6 * bs.length := rfl
      have htL : t < 6 * bs.length := by omega
      set b := t / 6
      have hb : b < bs.length := Nat.div_lt_of_lt_mul (by linarith)
      have hsp := blockListValid_at (compileBlocks_spec false false (uncomputeCircuit V out)).2.1 b hb
      have hstep_eq : (compileUnivCircuit (uncomputeCircuit V out)).steps ⟨t, by omega⟩ =
          expandBlocks bs ⟨t, htL⟩ := rfl
      rw [hstep_eq, liftBankedGate_actsOn]
      have hmod : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
      rcases hmod with hm | hm | hm | hm | hm | hm
      · rw [hm]
        have hspec := Classical.choose_spec hsp.2.2.2.2.2.2.1
        have hlt : (Classical.choose hsp.2.2.2.2.2.2.1).val < n_log + 3 :=
          Fin.isLt (Classical.choose hsp.2.2.2.2.2.2.1)
        rw [dite_eq_left (by simp [hlt])]
        simp only [expandBlocks, hm]
        exact hspec.2
      · rw [hm]
        rw [dite_eq_left (by simp)]
        simp [expandBlocks, hm, BankedGate.actsOn, anc1]
      · rw [hm]
        rw [dite_eq_left (by simp)]
        simp [expandBlocks, hm, BankedGate.actsOn, anc2]
      · rw [hm]
        have hspec := Classical.choose_spec hsp.2.2.2.2.2.2.2.1
        have hlt : (Classical.choose hsp.2.2.2.2.2.2.2.1).val < n_log + 3 :=
          Fin.isLt (Classical.choose hsp.2.2.2.2.2.2.2.1)
        rw [dite_eq_left (by simp [hlt])]
        simp only [expandBlocks, hm]
        exact hspec.2
      · rw [hm]
        rw [dite_eq_left (by simp)]
        simp [expandBlocks, hm, BankedGate.actsOn, anc1]
      · rw [hm]
        rw [dite_eq_left (by simp)]
        simp [expandBlocks, hm, BankedGate.actsOn, anc2]
    · rw [dite_eq_right h2, dite_eq_right h2]
      by_cases h3 : r.val < n_tot + L₀ + 9
      · rw [dite_eq_left h3, dite_eq_left h3]
        set d := r.val - (n_tot + L₀)
        have hd : d < 9 := by omega
        interval_cases d <;> simp [BankedGate.actsOn]
      · rw [dite_eq_right h3, dite_eq_right h3]; simp [BankedGate.actsOn]

private lemma bosStepQubit_ne_of_dist_le_two {n_log : ℕ} (V : List (UnivGate n_log))
    (out : Fin n_log) (r1 r2 : Fin (bosCompiledLength V out))
    (hlt : r1.val < r2.val) (hdist : r2.val ≤ r1.val + 2) :
    bosStepQubit V out r1 ≠ bosStepQubit V out r2 := by
  set n_tot := bosQubits n_log
  set L₀ := compiledLength (uncomputeCircuit V out)
  set bs := (compileBlocks false false (uncomputeCircuit V out)).1
  have hn4 : 4 ≤ n_tot := bosQubits_ge_four n_log
  have hn3 : n_log + 3 ≤ n_tot := bosQubits_ge_add3 n_log
  have hn_cases : n_tot = n_log + 3 ∨ n_tot = n_log + 4 := by dsimp [n_tot, bosQubits]; omega
  have hL₀_mod : L₀ % 6 = 0 := by dsimp [L₀, compiledLength]; omega
  have hL₀_ge : 6 ≤ L₀ := by
    have hlen : (uncomputeCircuit V out).length = 2 * V.length + 4 := uncomputeCircuit_length V out
    cases hW : uncomputeCircuit V out with
    | nil => rw [hW] at hlen; simp at hlen
    | cons g gs =>
      have h1 : 1 ≤ (compileBlocks false false (g :: gs)).1.length := by
        simp only [compileBlocks, List.length_append]
        cases g with
        | H _ => simp [compileGateBlocks]
        | T _ => simp [compileGateBlocks]; omega
        | Tdg _ => simp [compileGateBlocks]; omega
        | CZ _ _ _ => simp [compileGateBlocks]; omega
      dsimp [L₀, compiledLength]; rw [hW]; omega
  -- Characterize the .val of bosStepQubit r in each of the 4 regions
  have hval_r : ∀ r : Fin (bosCompiledLength V out),
      (r.val < n_tot → (bosStepQubit V out r).val = r.val) ∧
      (n_tot ≤ r.val → r.val < n_tot + L₀ →
        ((r.val - n_tot) % 3 = 0 → (bosStepQubit V out r).val ≤ n_log) ∧
        ((r.val - n_tot) % 3 = 1 → (bosStepQubit V out r).val = n_log + 1) ∧
        ((r.val - n_tot) % 3 = 2 → (bosStepQubit V out r).val = n_log + 2)) ∧
      (n_tot + L₀ ≤ r.val → r.val < n_tot + L₀ + 9 →
        ((r.val - (n_tot + L₀)) % 3 = 0 → (bosStepQubit V out r).val = n_log) ∧
        ((r.val - (n_tot + L₀)) % 3 = 1 → (bosStepQubit V out r).val = n_log + 1) ∧
        ((r.val - (n_tot + L₀)) % 3 = 2 → (bosStepQubit V out r).val = n_log + 2)) ∧
      (n_tot + L₀ + 9 ≤ r.val → (bosStepQubit V out r).val = r.val - (n_tot + L₀ + 9)) := by
    intro r; refine ⟨?_, ?_, ?_, ?_⟩
    · intro h1; unfold bosStepQubit; rw [dite_eq_left h1]
    · intro h1 h2
      unfold bosStepQubit; rw [dite_eq_right (by omega), dite_eq_left h2]
      dsimp only
      set t := r.val - n_tot
      have hL_eq : L₀ = 6 * bs.length := rfl
      have htL : t < 6 * bs.length := by omega
      set b := t / 6
      have hb : b < bs.length := Nat.div_lt_of_lt_mul (by linarith)
      have hsp := blockListValid_at (compileBlocks_spec false false (uncomputeCircuit V out)).2.1 b hb
      have hmod : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
      rcases hmod with hm | hm | hm | hm | hm | hm <;>
        (rw [hm]; refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩)
      · exact (Classical.choose_spec hsp.2.2.2.2.2.2.1).1
      · omega
      · omega
      · omega
      · rfl
      · omega
      · omega
      · omega
      · rfl
      · exact (Classical.choose_spec hsp.2.2.2.2.2.2.2.1).1
      · omega
      · omega
      · omega
      · rfl
      · omega
      · omega
      · omega
      · rfl
    · intro h2 h3
      unfold bosStepQubit; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h3]
      set d := (r.val - (n_tot + L₀)) % 3
      have hd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hd with h | h | h <;> (rw [h]; refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> first | rfl | omega)
    · intro h3
      unfold bosStepQubit; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  intro heq
  have hv := congrArg Fin.val heq
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hval_r r1
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hval_r r2
  by_cases h1 : r1.val < n_tot
  · by_cases h2 : r2.val < n_tot
    · rw [ha1 h1, hb1 h2] at hv; omega
    · have hr2_lt : r2.val < n_tot + L₀ := by omega
      have hmod : (r2.val - n_tot) % 3 = 0 ∨ (r2.val - n_tot) % 3 = 1 := by omega
      rcases hmod with hm | hm
      · have hle := (hb2 (by omega) hr2_lt).1 hm
        rw [ha1 h1] at hv; rcases hn_cases with hn | hn <;> omega
      · have heq2 := (hb2 (by omega) hr2_lt).2.1 hm
        rw [ha1 h1, heq2] at hv; rcases hn_cases with hn | hn <;> omega
  · by_cases h1b : r1.val < n_tot + L₀
    · by_cases h2b : r2.val < n_tot + L₀
      · have hm1 : (r1.val - n_tot) % 3 = 0 ∨ (r1.val - n_tot) % 3 = 1 ∨ (r1.val - n_tot) % 3 = 2 := by omega
        have hm2 : (r2.val - n_tot) % 3 = 0 ∨ (r2.val - n_tot) % 3 = 1 ∨ (r2.val - n_tot) % 3 = 2 := by omega
        rcases hm1 with m1 | m1 | m1 <;> rcases hm2 with m2 | m2 | m2
        · omega
        · have := (ha2 (by omega) h1b).1 m1; have := (hb2 (by omega) h2b).2.1 m2; omega
        · have := (ha2 (by omega) h1b).1 m1; have := (hb2 (by omega) h2b).2.2 m2; omega
        · have := (ha2 (by omega) h1b).2.1 m1; have := (hb2 (by omega) h2b).1 m2; omega
        · omega
        · have := (ha2 (by omega) h1b).2.1 m1; have := (hb2 (by omega) h2b).2.2 m2; omega
        · have := (ha2 (by omega) h1b).2.2 m1; have := (hb2 (by omega) h2b).1 m2; omega
        · have := (ha2 (by omega) h1b).2.2 m1; have := (hb2 (by omega) h2b).2.1 m2; omega
        · omega
      · have hr2_lt : r2.val < n_tot + L₀ + 9 := by omega
        have hm1 : (r1.val - n_tot) % 3 = 1 ∨ (r1.val - n_tot) % 3 = 2 := by omega
        have hm2 : (r2.val - (n_tot + L₀)) % 3 = 0 ∨ (r2.val - (n_tot + L₀)) % 3 = 1 := by omega
        rcases hm1 with m1 | m1 <;> rcases hm2 with m2 | m2
        · have := (ha2 (by omega) h1b).2.1 m1; have := (hb3 (by omega) hr2_lt).1 m2; omega
        · omega
        · have := (ha2 (by omega) h1b).2.2 m1; have := (hb3 (by omega) hr2_lt).1 m2; omega
        · have := (ha2 (by omega) h1b).2.2 m1; have := (hb3 (by omega) hr2_lt).2.1 m2; omega
    · by_cases h1c : r1.val < n_tot + L₀ + 9
      · by_cases h2c : r2.val < n_tot + L₀ + 9
        · have hm1 : (r1.val - (n_tot + L₀)) % 3 = 0 ∨ (r1.val - (n_tot + L₀)) % 3 = 1 ∨ (r1.val - (n_tot + L₀)) % 3 = 2 := by omega
          have hm2 : (r2.val - (n_tot + L₀)) % 3 = 0 ∨ (r2.val - (n_tot + L₀)) % 3 = 1 ∨ (r2.val - (n_tot + L₀)) % 3 = 2 := by omega
          rcases hm1 with m1 | m1 | m1 <;> rcases hm2 with m2 | m2 | m2
          · omega
          · have := (ha3 (by omega) h1c).1 m1; have := (hb3 (by omega) h2c).2.1 m2; omega
          · have := (ha3 (by omega) h1c).1 m1; have := (hb3 (by omega) h2c).2.2 m2; omega
          · have := (ha3 (by omega) h1c).2.1 m1; have := (hb3 (by omega) h2c).1 m2; omega
          · omega
          · have := (ha3 (by omega) h1c).2.1 m1; have := (hb3 (by omega) h2c).2.2 m2; omega
          · have := (ha3 (by omega) h1c).2.2 m1; have := (hb3 (by omega) h2c).1 m2; omega
          · have := (ha3 (by omega) h1c).2.2 m1; have := (hb3 (by omega) h2c).2.1 m2; omega
          · omega
        · have hm1 : (r1.val - (n_tot + L₀)) % 3 = 1 ∨ (r1.val - (n_tot + L₀)) % 3 = 2 := by omega
          rcases hm1 with m1 | m1
          · have h1v := (ha3 (by omega) h1c).2.1 m1
            have h2v := hb4 (by omega)
            rw [h1v, h2v] at hv; omega
          · have h1v := (ha3 (by omega) h1c).2.2 m1
            have h2v := hb4 (by omega)
            rw [h1v, h2v] at hv; omega
      · rw [ha4 (by omega), hb4 (by omega)] at hv; omega

/-- **Constructive Bosonic Universal Circuit Compiler (`compileBosonCircuit`):**
    Compiles ANY universal quantum circuit `V : List (UnivGate n_log)` over `{H, T, T†, CZ}`
    and ANY output qubit `out : Fin n_log` into a balanced, odd-length, 3-step-distinct
    `ValidBosonCircuit (bosQubits n_log) (bosCompiledLength V out)`! -/
noncomputable def compileBosonCircuit {n_log : ℕ} (V : List (UnivGate n_log)) (out : Fin n_log) :
    ValidBosonCircuit (bosQubits n_log) (bosCompiledLength V out) := by
  let n_tot := bosQubits n_log
  let C₀ := compileUnivCircuit (uncomputeCircuit V out)
  let L₀ := compiledLength (uncomputeCircuit V out)
  let L_ext := bosCompiledLength V out
  let steps := bosCompiledSteps V out
  let initBk : Fin n_tot → QBank := fun _ => QBank.C
  have hn4 : 4 ≤ n_tot := bosQubits_ge_four n_log
  have hneven : n_tot % 2 = 0 := bosQubits_even n_log
  have hn3 : n_log + 3 ≤ n_tot := bosQubits_ge_add3 n_log
  have hL₀_even : L₀ % 2 = 0 := by dsimp [L₀, compiledLength]; omega
  -- Explicit bank tracking across all 4 regions
  have hbk_reg1 : ∀ t : ℕ, t ≤ n_tot →
      computeBank initBk steps t = fun q => if q.val < t then QBank.A else QBank.C := by
    intro t ht; induction t with
    | zero => funext q; simp [computeBank, initBk]
    | succ t ih =>
      funext q
      have htL : t < L_ext := by dsimp [L_ext, bosCompiledLength]; omega
      rw [computeBank, dite_eq_left htL, ih (by omega)]
      have hst : steps ⟨t, htL⟩ = BankedGate.Xfer ⟨t, by omega⟩ .C .A := by
        dsimp [steps, bosCompiledSteps]; rw [dite_eq_left (by omega)]
      rw [hst]; simp only [BankedGate.nextBank]
      by_cases hqt : q = ⟨t, by omega⟩
      · subst hqt; simp
      · have hne : q.val ≠ t := fun h => hqt (Fin.ext h)
        simp only [ite_eq_right hqt]
        by_cases hlt : q.val < t
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  have hbk_n : computeBank initBk steps n_tot = fun _ => QBank.A := by
    rw [hbk_reg1 n_tot le_rfl]; funext q; simp [q.isLt]
  have hL_def : L_ext = n_tot + L₀ + 9 + n_tot := rfl
  have hbk_reg2 : ∀ (t : ℕ) (ht : t ≤ L₀),
      computeBank initBk steps (n_tot + t) = fun q =>
        if hq : q.val < n_log + 3 then C₀.bankOf ⟨t, by show t < L₀ + 1; omega⟩ ⟨q.val, hq⟩ else QBank.A := by
    intro t ht; induction t with
    | zero =>
      rw [add_zero, hbk_n]; funext q
      by_cases hq : q.val < n_log + 3
      · rw [dite_eq_left hq]; symm
        have h0 := C₀.hbank0 ⟨q.val, hq⟩
        simpa [C₀, compileUnivCircuit, mkCircuitFromBlocks, mkValidBankedCircuit, restBank] using h0
      · rw [dite_eq_right hq]
    | succ t ih =>
      funext q
      have htL : n_tot + t < L_ext := by omega
      change computeBank initBk steps ((n_tot + t) + 1) q = _
      rw [computeBank, dite_eq_left htL, ih (by omega)]
      have hst : steps ⟨n_tot + t, htL⟩ =
          liftBankedGate hn3 (C₀.steps ⟨t, by dsimp [L₀] at *; omega⟩) := by
        dsimp [steps, bosCompiledSteps]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 2; apply Fin.ext; simp [n_tot]
      have hpar : ((n_tot + t) % 2 == 0) = (t % 2 == 0) := by
        have : (n_tot + t) % 2 = t % 2 := by omega
        rw [this]
      rw [hst, hpar, liftBankedGate_nextBank]
      by_cases hq : q.val < n_log + 3
      · rw [dite_eq_left hq, dite_eq_left hq]; dsimp only; rw [dite_eq_left hq]
        exact (C₀.hbank_step ⟨t, by show t < L₀; omega⟩ ⟨q.val, hq⟩).symm
      · rw [dite_eq_right hq, dite_eq_right hq]; dsimp only; rw [dite_eq_right hq]
  have hbk_nL : computeBank initBk steps (n_tot + L₀) = fun _ => QBank.A := by
    rw [hbk_reg2 L₀ le_rfl]; funext q
    by_cases hq : q.val < n_log + 3
    · rw [dite_eq_left hq]; exact compileUnivCircuit_uncompute_finalBank V out ⟨q.val, hq⟩
    · rw [dite_eq_right hq]
  -- Region 3: explicit bank states for offsets 0..9
  let a0 : Fin n_tot := ⟨n_log, by omega⟩
  let a1 : Fin n_tot := ⟨n_log + 1, by omega⟩
  let a2 : Fin n_tot := ⟨n_log + 2, by omega⟩
  have ha01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; simp [a0, a1] at this
  have ha02 : a0 ≠ a2 := by intro h; have := congrArg Fin.val h; simp [a0, a2] at this
  have ha12 : a1 ≠ a2 := by intro h; have := congrArg Fin.val h; simp [a1, a2] at this
  let reg3Bk : ℕ → Fin n_tot → QBank := fun d q =>
    match d with
    | 0 => .A
    | 1 => if q = a0 then .B else .A
    | 2 => if q = a1 then .B else if q = a0 then .B else .A
    | 3 => if q = a2 then .B else if q = a1 then .B else if q = a0 then .B else .A
    | 4 => if q = a2 then .B else if q = a1 then .B else if q = a0 then .B else .A
    | 5 => if q = a2 then .B else if q = a1 then .B else if q = a0 then .B else .A
    | 6 => if q = a2 then .B else if q = a1 then .B else if q = a0 then .B else .A
    | 7 => if q = a0 then .A else if q = a2 then .B else if q = a1 then .B else .A
    | 8 => if q = a1 then .A else if q = a0 then .A else if q = a2 then .B else .A
    | _ => .A
  have hbk_reg3 : ∀ d : ℕ, d ≤ 9 → computeBank initBk steps (n_tot + L₀ + d) = reg3Bk d := by
    intro d hd
    have hstep3 : ∀ (k : ℕ) (hk : k < 9),
        computeBank initBk steps (n_tot + L₀ + (k + 1)) =
        fun q => (steps ⟨n_tot + L₀ + k, by dsimp [L_ext, bosCompiledLength]; omega⟩).nextBank
          ((n_tot + L₀ + k) % 2 == 0) (computeBank initBk steps (n_tot + L₀ + k) q) q := fun k hk => by
      funext q
      have hlt : n_tot + L₀ + k < L_ext := by dsimp [L_ext, bosCompiledLength]; omega
      change computeBank initBk steps ((n_tot + L₀ + k) + 1) q = _
      rw [computeBank, dite_eq_left hlt]
    have hst3 : ∀ (k : ℕ) (hk : k < 9),
        steps ⟨n_tot + L₀ + k, by dsimp [L_ext, bosCompiledLength]; omega⟩ =
        match k with
        | 0 => BankedGate.Xfer a0 .A .B
        | 1 => BankedGate.Xfer a1 .A .B
        | 2 => BankedGate.Xfer a2 .A .B
        | 3 => BankedGate.T a0
        | 4 => BankedGate.T a1
        | 5 => BankedGate.T a2
        | 6 => BankedGate.Xfer a0 .B .A
        | 7 => BankedGate.Xfer a1 .B .A
        | _ => BankedGate.Xfer a2 .B .A := fun k hk => by
      dsimp [steps, bosCompiledSteps]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      have hsub : n_tot + L₀ + k - (bosQubits n_log + compiledLength (uncomputeCircuit V out)) = k := by
        dsimp [n_tot, L₀]; omega
      rw [hsub]; interval_cases k <;> rfl
    have h0 : computeBank initBk steps (n_tot + L₀ + 0) = reg3Bk 0 := hbk_nL
    have h1 : computeBank initBk steps (n_tot + L₀ + 1) = reg3Bk 1 := by
      rw [hstep3 0 (by omega), hst3 0 (by omega), h0]; funext q; simp [BankedGate.nextBank, reg3Bk]
    have h2 : computeBank initBk steps (n_tot + L₀ + 2) = reg3Bk 2 := by
      rw [hstep3 1 (by omega), hst3 1 (by omega), h1]; funext q; simp [BankedGate.nextBank, reg3Bk]
    have h3 : computeBank initBk steps (n_tot + L₀ + 3) = reg3Bk 3 := by
      rw [hstep3 2 (by omega), hst3 2 (by omega), h2]; funext q; simp [BankedGate.nextBank, reg3Bk]
    have h4 : computeBank initBk steps (n_tot + L₀ + 4) = reg3Bk 4 := by
      rw [hstep3 3 (by omega), hst3 3 (by omega), h3]; funext q
      by_cases hq0 : q = a0 <;> simp [BankedGate.nextBank, reg3Bk, hq0, ha01, ha02]
    have h5 : computeBank initBk steps (n_tot + L₀ + 5) = reg3Bk 5 := by
      rw [hstep3 4 (by omega), hst3 4 (by omega), h4]; funext q
      by_cases hq1 : q = a1 <;> simp [BankedGate.nextBank, reg3Bk, hq1, ha12]
    have h6 : computeBank initBk steps (n_tot + L₀ + 6) = reg3Bk 6 := by
      rw [hstep3 5 (by omega), hst3 5 (by omega), h5]; funext q
      by_cases hq2 : q = a2 <;> simp [BankedGate.nextBank, reg3Bk, hq2]
    have h7 : computeBank initBk steps (n_tot + L₀ + 7) = reg3Bk 7 := by
      rw [hstep3 6 (by omega), hst3 6 (by omega), h6]; funext q
      by_cases hq0 : q = a0 <;> simp [BankedGate.nextBank, reg3Bk, hq0]
    have h8 : computeBank initBk steps (n_tot + L₀ + 8) = reg3Bk 8 := by
      rw [hstep3 7 (by omega), hst3 7 (by omega), h7]; funext q
      by_cases hq1 : q = a1 <;> by_cases hq0 : q = a0 <;> simp [BankedGate.nextBank, reg3Bk, hq1, hq0, ha01]
    have h9 : computeBank initBk steps (n_tot + L₀ + 9) = reg3Bk 9 := by
      rw [hstep3 8 (by omega), hst3 8 (by omega), h8]; funext q
      by_cases hq2 : q = a2 <;> by_cases hq1 : q = a1 <;> by_cases hq0 : q = a0 <;>
        simp [BankedGate.nextBank, reg3Bk, hq2, hq1, hq0]
    interval_cases d <;> assumption
  have hbk_reg4 : ∀ t : ℕ, t ≤ n_tot →
      computeBank initBk steps (n_tot + L₀ + 9 + t) = fun q => if q.val < t then QBank.C else QBank.A := by
    intro t ht; induction t with
    | zero => rw [add_zero, hbk_reg3 9 le_rfl]; funext q; simp [reg3Bk]
    | succ t ih =>
      funext q
      have htL : n_tot + L₀ + 9 + t < L_ext := by dsimp [L_ext, bosCompiledLength]; omega
      change computeBank initBk steps ((n_tot + L₀ + 9 + t) + 1) q = _
      rw [computeBank, dite_eq_left htL, ih (by omega)]
      have hst : steps ⟨n_tot + L₀ + 9 + t, htL⟩ = BankedGate.Xfer ⟨t, by omega⟩ .A .C := by
        dsimp [steps, bosCompiledSteps]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; apply Fin.ext; dsimp [n_tot, L₀]; omega
      rw [hst]; simp only [BankedGate.nextBank]
      by_cases hqt : q = ⟨t, by omega⟩
      · subst hqt; simp
      · have hne : q.val ≠ t := fun h => hqt (Fin.ext h)
        simp only [ite_eq_right hqt]
        by_cases hlt : q.val < t
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  -- Validity at every step r : Fin L_ext
  have hvalid : ∀ r : Fin L_ext, (steps r).validAt (r.val % 2 == 0) (computeBank initBk steps r.val) := by
    intro r
    by_cases h1 : r.val < n_tot
    · rw [hbk_reg1 r.val (by omega)]
      dsimp [steps, bosCompiledSteps]; rw [dite_eq_left h1]
      simp [BankedGate.validAt, validXfer]
    · by_cases h2 : r.val < n_tot + L₀
      · set t := r.val - n_tot
        have hr_eq : r.val = n_tot + t := by omega
        rw [hr_eq, hbk_reg2 t (by omega)]
        dsimp [steps, bosCompiledSteps]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        have hpar : ((n_tot + t) % 2 == 0) = (t % 2 == 0) := by
          have : (n_tot + t) % 2 = t % 2 := by omega
          rw [this]
        rw [hpar, liftBankedGate_validAt]
        have hfun : (fun q : Fin (n_log + 3) =>
            if hq : (q.castLE hn3).val < n_log + 3 then
              C₀.bankOf ⟨t, by show t < L₀ + 1; omega⟩ ⟨(q.castLE hn3).val, hq⟩ else QBank.A) =
            C₀.bankOf ⟨t, by show t < L₀ + 1; omega⟩ := by
          funext q; rw [dite_eq_left (by simp [q.isLt])]; congr 1
        rw [hfun]
        have hstep_eq : C₀.steps ⟨r.val - bosQubits n_log, by show r.val - n_tot < L₀; omega⟩ =
            C₀.steps ⟨t, by show t < L₀; omega⟩ := by
          congr 1
        have hcs : (⟨t, by show t < L₀; omega⟩ : Fin (compiledLength (uncomputeCircuit V out))).castSucc =
            ⟨t, by show t < L₀ + 1; omega⟩ := Fin.ext rfl
        rw [hstep_eq, ← hcs]
        exact C₀.hvalid ⟨t, by show t < L₀; omega⟩
      · by_cases h3 : r.val < n_tot + L₀ + 9
        · set d := r.val - (n_tot + L₀)
          have hd : d < 9 := by omega
          have hr_eq : r.val = n_tot + L₀ + d := by omega
          rw [hr_eq, hbk_reg3 d (by omega)]
          dsimp [steps, bosCompiledSteps]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          have hsub : r.val - (bosQubits n_log + compiledLength (uncomputeCircuit V out)) = d := by
            dsimp [d, n_tot, L₀]
          rw [hsub]
          interval_cases d <;> simp [BankedGate.validAt, validXfer, reg3Bk, a0, a1, a2, Fin.ext_iff]
        · set t := r.val - (n_tot + L₀ + 9)
          have ht : t < n_tot := by have := r.isLt; omega
          have hr_eq : r.val = n_tot + L₀ + 9 + t := by omega
          rw [hr_eq, hbk_reg4 t (by omega)]
          dsimp [steps, bosCompiledSteps]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
          simp only [BankedGate.validAt, validXfer]
          have hsub : r.val - (bosQubits n_log + compiledLength (uncomputeCircuit V out) + 9) = t := by
            dsimp [t, n_tot, L₀]
          simp [hsub]
  -- 3-step distinctness from bosStepQubit_ne_of_dist_le_two
  have hthree : ∀ r s : Fin (L_ext + 1), r.val + 3 ≤ s.val →
      3 ≤ (Finset.univ.filter fun j : Fin n_tot =>
        computeGenVal steps r.val j ≠ computeGenVal steps s.val j).card := by
    intro r s hrs
    let r0 : Fin L_ext := ⟨r.val, by omega⟩
    let r1 : Fin L_ext := ⟨r.val + 1, by omega⟩
    let r2 : Fin L_ext := ⟨r.val + 2, by omega⟩
    let q0 := bosStepQubit V out r0
    let q1 := bosStepQubit V out r1
    let q2 := bosStepQubit V out r2
    have h01 : q0 ≠ q1 := bosStepQubit_ne_of_dist_le_two V out r0 r1 (by simp [r0, r1]) (by simp [r0, r1])
    have h02 : q0 ≠ q2 := bosStepQubit_ne_of_dist_le_two V out r0 r2 (by simp [r0, r2]) (by simp [r0, r2])
    have h12 : q1 ≠ q2 := bosStepQubit_ne_of_dist_le_two V out r1 r2 (by simp [r1, r2]) (by simp [r1, r2])
    have hne0 : computeGenVal steps r.val q0 ≠ computeGenVal steps s.val q0 :=
      ne_of_lt (computeGenVal_lt_of_actsOn steps (by simp [r0]) (by simp [r0]; omega) r0.isLt
        (bosCompiledSteps_actsOn_bosStepQubit V out r0))
    have hne1 : computeGenVal steps r.val q1 ≠ computeGenVal steps s.val q1 :=
      ne_of_lt (computeGenVal_lt_of_actsOn steps (by simp [r1]) (by simp [r1]; omega) r1.isLt
        (bosCompiledSteps_actsOn_bosStepQubit V out r1))
    have hne2 : computeGenVal steps r.val q2 ≠ computeGenVal steps s.val q2 :=
      ne_of_lt (computeGenVal_lt_of_actsOn steps (by simp [r2]) (by simp [r2]; omega) r2.isLt
        (bosCompiledSteps_actsOn_bosStepQubit V out r2))
    let T : Finset (Fin n_tot) := {q0, q1, q2}
    have hTcard : T.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, h02]
    have hsub : T ⊆ Finset.univ.filter fun j : Fin n_tot =>
        computeGenVal steps r.val j ≠ computeGenVal steps s.val j := by
      intro j hj; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl | rfl <;> assumption
    exact hTcard ▸ Finset.card_le_card hsub
  let C_ext := mkValidBankedCircuit initBk steps hvalid hthree
  refine ⟨C_ext, hn4, hneven, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro j
    change computeBank initBk steps L_ext j = QBank.C
    have hfin := hbk_reg4 n_tot le_rfl
    have hLeq : n_tot + L₀ + 9 + n_tot = L_ext := rfl
    rw [hLeq] at hfin; rw [hfin]; simp
  · intro j
    have hact : (steps ⟨j.val, by omega⟩).actsOn j = true := by
      dsimp [steps, bosCompiledSteps]; rw [dite_eq_left j.isLt]; simp [BankedGate.actsOn]
    have hlt := computeGenVal_lt_of_actsOn steps (t := j.val) (s := L_ext) (Nat.zero_le j.val)
      (by omega) (by omega) hact
    change 1 ≤ computeGenVal steps L_ext j
    have h0 : computeGenVal steps 0 j = 0 := rfl
    omega
  · intro t ht
    refine ⟨⟨0, by omega⟩, by simp; omega, ?_⟩
    have hact : (steps ⟨0, by omega⟩).actsOn ⟨0, by omega⟩ = true := by
      dsimp [steps, bosCompiledSteps]; rw [dite_eq_left (by omega)]; simp [BankedGate.actsOn]
    have hlt := computeGenVal_lt_of_actsOn steps (t := 0) (s := t.val) (le_refl 0) (by omega) (by omega) hact
    change computeGenVal steps t.val ⟨0, by omega⟩ ≠ 0
    have h0 : computeGenVal steps 0 ⟨0, by omega⟩ = 0 := rfl
    omega
  · intro t ht
    refine ⟨⟨n_tot - 1, by omega⟩, by simp; omega, ?_⟩
    have hact : (steps ⟨L_ext - 1, by omega⟩).actsOn ⟨n_tot - 1, by omega⟩ = true := by
      dsimp [steps, bosCompiledSteps]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [BankedGate.actsOn, beq_iff_eq]; apply Fin.ext; dsimp [n_tot, L₀]; omega
    have hlt := computeGenVal_lt_of_actsOn steps (t := L_ext - 1) (s := L_ext)
      (show t.val ≤ L_ext - 1 by omega) (by omega) (by omega) hact
    intro heq
    have hv := congrArg Fin.val heq
    change computeGenVal steps t.val ⟨n_tot - 1, by omega⟩ = computeGenVal steps L_ext ⟨n_tot - 1, by omega⟩ at hv
    omega
  · intro t ht
    have hact : (steps ⟨L_ext - 1, by omega⟩).actsOn ⟨n_tot - 1, by omega⟩ = true := by
      dsimp [steps, bosCompiledSteps]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [BankedGate.actsOn, beq_iff_eq]; apply Fin.ext; dsimp [n_tot, L₀]; omega
    have hlt := computeGenVal_lt_of_actsOn steps (t := L_ext - 1) (s := L_ext)
      (show t.val ≤ L_ext - 1 by omega) (by omega) (by omega) hact
    intro heq
    have hv := congrArg Fin.val heq
    change computeGenVal steps t.val ⟨n_tot - 1, by omega⟩ = computeGenVal steps L_ext ⟨n_tot - 1, by omega⟩ at hv
    omega

theorem compileBosonCircuit_length_le {n_log : ℕ} (V : List (UnivGate n_log)) (out : Fin n_log) :
    bosCompiledLength V out ≤ 36 * V.length + 2 * bosQubits n_log + 81 := by
  unfold bosCompiledLength
  have h1 := compileUnivCircuit_length_le (uncomputeCircuit V out)
  rw [uncomputeCircuit_length] at h1
  omega

theorem compileBosonCircuit_balanced {n_log : ℕ} (V : List (UnivGate n_log)) (out : Fin n_log) :
    ∀ k : ℕ, 2 * k ≤ bosCompiledLength V out →
      |czImbalance (compileBosonCircuit V out).circ k| ≤ 1 := by
  intro k hk
  let n_tot := bosQubits n_log
  let C₀ := compileUnivCircuit (uncomputeCircuit V out)
  let L₀ := compiledLength (uncomputeCircuit V out)
  let L_ext := bosCompiledLength V out
  have hneven : n_tot % 2 = 0 := bosQubits_even n_log
  have hL₀_even : L₀ % 2 = 0 := by dsimp [L₀, compiledLength]; omega
  have hsteps_eq : (compileBosonCircuit V out).circ.steps = bosCompiledSteps V out := rfl
  let k_c : ℕ := min (k - n_tot / 2) (L₀ / 2)
  have hkc_le : 2 * k_c ≤ L₀ := by dsimp [k_c]; omega
  have hbal0 := compileUnivCircuit_balanced (uncomputeCircuit V out) k_c hkc_le
  have hcz_eq : czImbalance (compileBosonCircuit V out).circ k = czImbalance C₀ k_c := by
    unfold czImbalance
    rw [hsteps_eq]
    let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k => n_tot ≤ 2 * j.val ∧ 2 * j.val + 1 < n_tot + L₀
    have hS : ∑ j : Fin k, (if hj : 2 * j.val + 1 < L_ext then
          isCZStep (bosCompiledSteps V out ⟨2 * j.val, by omega⟩) -
          isCZStep (bosCompiledSteps V out ⟨2 * j.val + 1, hj⟩) else 0) =
        ∑ j ∈ S, (if hj : 2 * j.val + 1 < L_ext then
          isCZStep (bosCompiledSteps V out ⟨2 * j.val, by omega⟩) -
          isCZStep (bosCompiledSteps V out ⟨2 * j.val + 1, hj⟩) else 0) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hnot : ¬(n_tot ≤ 2 * j.val ∧ 2 * j.val + 1 < n_tot + L₀) := fun h =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have his0 : ∀ r : Fin L_ext, (r.val < n_tot ∨ n_tot + L₀ ≤ r.val) →
          isCZStep (bosCompiledSteps V out r) = 0 := fun r hr => by
        dsimp [bosCompiledSteps]
        rcases hr with h1 | h2
        · rw [dite_eq_left h1]; rfl
        · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          split_ifs with h3
          · set d := r.val - (n_tot + L₀)
            have hd : d < 9 := by omega
            interval_cases d <;> rfl
          · rfl
      split_ifs with hlt
      · have h1 : 2 * j.val < n_tot ∨ n_tot + L₀ ≤ 2 * j.val := by omega
        have h2 : 2 * j.val + 1 < n_tot ∨ n_tot + L₀ ≤ 2 * j.val + 1 := by omega
        rw [his0 _ h1, his0 _ h2, sub_self]
      · rfl
    rw [hS]
    refine Finset.sum_bij'
      (fun j hj => ⟨j.val - n_tot / 2, by have h := (Finset.mem_filter.mp hj).2; dsimp [k_c]; omega⟩)
      (fun j _ => ⟨j.val + n_tot / 2, by dsimp [k_c] at j; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k_c] at j; simp; omega⟩)
      (fun j hj => by have h := (Finset.mem_filter.mp hj).2; apply Fin.ext; simp; omega)
      (fun j _ => by apply Fin.ext; simp)
      (fun j hj => by
        have hcond := (Finset.mem_filter.mp hj).2
        have hjL : 2 * j.val + 1 < L_ext := by dsimp [L_ext, bosCompiledLength]; omega
        have hjc : 2 * (j.val - n_tot / 2) + 1 < L₀ := by omega
        rw [dite_eq_left hjL, dite_eq_left hjc]
        have hs1 : bosCompiledSteps V out ⟨2 * j.val, by omega⟩ =
            liftBankedGate (bosQubits_ge_add3 n_log) (C₀.steps ⟨2 * (j.val - n_tot / 2), by omega⟩) := by
          dsimp [bosCompiledSteps]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 2; apply Fin.ext; simp; omega
        have hs2 : bosCompiledSteps V out ⟨2 * j.val + 1, hjL⟩ =
            liftBankedGate (bosQubits_ge_add3 n_log) (C₀.steps ⟨2 * (j.val - n_tot / 2) + 1, hjc⟩) := by
          dsimp [bosCompiledSteps]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 2; apply Fin.ext; simp; omega
        rw [hs1, hs2, liftBankedGate_isCZStep, liftBankedGate_isCZStep])
  rw [hcz_eq]; exact hbal0

/-- Exact diagonal amplitude of `compileBosonCircuit V out` on `|0^{n_tot}⟩`:
    `circuitPrefixU (compileBosonCircuit V out).circ (Fin.last L_ext) 0^n 0^n = 1 - 2 * acceptProb V out 0^n`! -/
theorem compileBosonCircuit_diag {n_log : ℕ} (V : List (UnivGate n_log)) (out : Fin n_log) :
    circuitPrefixU (compileBosonCircuit V out).circ (Fin.last (bosCompiledLength V out))
      (fun _ => false) (fun _ => false) =
      ((1 - 2 * acceptProb V out (fun _ => false) : ℝ) : ℂ) := by
  let n_tot := bosQubits n_log
  let C₀ := compileUnivCircuit (uncomputeCircuit V out)
  let L₀ := compiledLength (uncomputeCircuit V out)
  let L_ext := bosCompiledLength V out
  set C := (compileBosonCircuit V out).circ
  have hn3 : n_log + 3 ≤ n_tot := bosQubits_ge_add3 n_log
  have hneven : n_tot % 2 = 0 := bosQubits_even n_log
  have hsteps : C.steps = bosCompiledSteps V out := rfl
  -- Helper: matrix of a lifted gate on Fin n_tot acts as bankedGateMat on Fin (n_log + 3) and identity on extra qubits
  have hlift_mat : ∀ (even : Bool) (g : BankedGate (n_log + 3)) (y x : Fin n_tot → Bool),
      bankedGateMat even (liftBankedGate hn3 g) y x =
        if (∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = x q) then
          bankedGateMat even g (fun q => y (q.castLE hn3)) (fun q => x (q.castLE hn3))
        else 0 := by
    intro even g y x
    cases g with
    | Xfer j src dst =>
      simp only [liftBankedGate, bankedGateMat, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [ite_eq_right hyx]
        by_cases hall : ∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = x q
        · rw [ite_eq_left hall]; symm; apply ite_eq_right
          intro hlow; apply hyx; funext q
          by_cases hq : q.val < n_log + 3
          · exact congrFun hlow ⟨q.val, hq⟩
          · exact hall q (by omega)
        · rw [ite_eq_right hall]
    | T j =>
      simp only [liftBankedGate, bankedGateMat, Matrix.diagonal_apply]
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [ite_eq_right hyx]
        by_cases hall : ∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = x q
        · rw [ite_eq_left hall]; symm; apply ite_eq_right
          intro hlow; apply hyx; funext q
          by_cases hq : q.val < n_log + 3
          · exact congrFun hlow ⟨q.val, hq⟩
          · exact hall q (by omega)
        · rw [ite_eq_right hall]
    | CZ j k hne =>
      simp only [liftBankedGate, bankedGateMat, Matrix.diagonal_apply]
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [ite_eq_right hyx]
        by_cases hall : ∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = x q
        · rw [ite_eq_left hall]; symm; apply ite_eq_right
          intro hlow; apply hyx; funext q
          by_cases hq : q.val < n_log + 3
          · exact congrFun hlow ⟨q.val, hq⟩
          · exact hall q (by omega)
        · rw [ite_eq_right hall]
    | H j =>
      simp only [liftBankedGate, bankedGateMat, Matrix.of_apply]
      by_cases h1 : ∀ q : Fin n_tot, q ≠ j.castLE hn3 → y q = x q
      · have hhi : ∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = x q := fun q hq =>
          h1 q (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
        have hlo : ∀ q : Fin (n_log + 3), q ≠ j → y (q.castLE hn3) = x (q.castLE hn3) := fun q hq =>
          h1 (q.castLE hn3) (fun heq => hq (Fin.castLE_injective hn3 heq))
        rw [ite_eq_left h1, ite_eq_left hhi, ite_eq_left hlo]
      · rw [ite_eq_right h1]
        by_cases hhi : ∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = x q
        · rw [ite_eq_left hhi]; symm; apply ite_eq_right
          intro hlo; apply h1; intro q hq
          by_cases hlt : q.val < n_log + 3
          · exact hlo ⟨q.val, hlt⟩ (fun heq => hq (Fin.ext (by simpa using congrArg Fin.val heq)))
          · exact hhi q (by omega)
        · rw [ite_eq_right hhi]
  -- 1. Prefix n_tot steps are all Xfer (= 1), so circuitPrefixU C n_tot = 1
  have hpre1 : ∀ t : ℕ, (ht : t ≤ n_tot) → circuitPrefixU C ⟨t, by dsimp [L_ext, bosCompiledLength]; omega⟩ = 1 := by
    intro t ht; induction t with
    | zero => exact circuitPrefixU_zero C
    | succ t ih =>
      have htL : t < L_ext := by dsimp [L_ext, bosCompiledLength]; omega
      have hstep := (circuitPrefixU_step C ⟨t, htL⟩).symm
      have hgate : stepGateMat C ⟨t, htL⟩ = 1 := by
        unfold stepGateMat; rw [hsteps]; dsimp [bosCompiledSteps]
        rw [dite_eq_left (by omega)]; rfl
      change circuitPrefixU C (⟨t, htL⟩ : Fin L_ext).succ = 1
      rw [hstep, hgate, Matrix.one_mul]; exact ih (by omega)
  -- 2. Middle L₀ steps act as lifted circuitPrefixU C₀
  have hpre2 : ∀ t : ℕ, (ht : t ≤ L₀) → ∀ y x : Fin n_tot → Bool,
      circuitPrefixU C ⟨n_tot + t, by dsimp [L_ext, bosCompiledLength]; omega⟩ y x =
        if (∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = x q) then
          circuitPrefixU C₀ ⟨t, by omega⟩ (fun q => y (q.castLE hn3)) (fun q => x (q.castLE hn3))
        else 0 := by
    intro t ht; induction t with
    | zero =>
      intro y x
      have h0 : (⟨n_tot + 0, by dsimp [L_ext, bosCompiledLength]; omega⟩ : Fin (L_ext + 1)) =
          ⟨n_tot, by dsimp [L_ext, bosCompiledLength]; omega⟩ := Fin.ext rfl
      have h0c : (⟨0, by omega⟩ : Fin (L₀ + 1)) = 0 := Fin.ext rfl
      rw [h0, hpre1 n_tot le_rfl, h0c, circuitPrefixU_zero]
      simp only [Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [ite_eq_right hyx]
        by_cases hhi : ∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = x q
        · rw [ite_eq_left hhi]; symm; apply ite_eq_right
          intro hlo; apply hyx; funext q
          by_cases hq : q.val < n_log + 3
          · exact congrFun hlo ⟨q.val, hq⟩
          · exact hhi q (by omega)
        · rw [ite_eq_right hhi]
    | succ t ih =>
      intro y x
      have htL : n_tot + t < L_ext := by dsimp [L_ext, bosCompiledLength]; omega
      have hstep := (circuitPrefixU_step C ⟨n_tot + t, htL⟩).symm
      change (circuitPrefixU C (⟨n_tot + t, htL⟩ : Fin L_ext).succ) y x = _
      rw [hstep, Matrix.mul_apply]
      have hsg : stepGateMat C ⟨n_tot + t, htL⟩ =
          bankedGateMat (t % 2 == 0) (liftBankedGate hn3 (C₀.steps ⟨t, by omega⟩)) := by
        unfold stepGateMat; rw [hsteps]; dsimp [bosCompiledSteps]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        have hpar : ((n_tot + t) % 2 == 0) = (t % 2 == 0) := by
          have : (n_tot + t) % 2 = t % 2 := by omega
          rw [this]
        rw [hpar]; congr 3; apply Fin.ext; simp [n_tot]
      rw [hsg]
      have hstep0 := (circuitPrefixU_step C₀ ⟨t, by omega⟩).symm
      change _ = if (∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = x q) then
        (circuitPrefixU C₀ (⟨t, by omega⟩ : Fin L₀).succ) (fun q => y (q.castLE hn3)) (fun q => x (q.castLE hn3)) else 0
      rw [hstep0]
      have hcs1 : (⟨n_tot + t, htL⟩ : Fin L_ext).castSucc = ⟨n_tot + t, by dsimp [L_ext, bosCompiledLength]; omega⟩ := Fin.ext rfl
      have hcs0 : (⟨t, by omega⟩ : Fin L₀).castSucc = ⟨t, by omega⟩ := Fin.ext rfl
      rw [hcs1, hcs0]
      by_cases hhi : ∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = x q
      · rw [ite_eq_left hhi, Matrix.mul_apply]
        -- Collapse sum over z : Fin n_tot → Bool to those agreeing with x on high bits
        let extZ : (Fin (n_log + 3) → Bool) → (Fin n_tot → Bool) := fun z' q =>
          if hq : q.val < n_log + 3 then z' ⟨q.val, hq⟩ else x q
        let S : Finset (Fin n_tot → Bool) := Finset.univ.filter fun z => ∀ q : Fin n_tot, n_log + 3 ≤ q.val → z q = x q
        have hS : ∑ z : Fin n_tot → Bool,
            bankedGateMat (t % 2 == 0) (liftBankedGate hn3 (C₀.steps ⟨t, by omega⟩)) y z *
              circuitPrefixU C ⟨n_tot + t, by dsimp [L_ext, bosCompiledLength]; omega⟩ z x =
            ∑ z ∈ S,
            bankedGateMat (t % 2 == 0) (liftBankedGate hn3 (C₀.steps ⟨t, by omega⟩)) y z *
              circuitPrefixU C ⟨n_tot + t, by dsimp [L_ext, bosCompiledLength]; omega⟩ z x := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
          have hnot : ¬∀ q : Fin n_tot, n_log + 3 ≤ q.val → z q = x q := fun h =>
            hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [ih (by omega) z x, ite_eq_right hnot, mul_zero]
        rw [hS]
        refine Finset.sum_bij'
          (fun z _ => fun q : Fin (n_log + 3) => z (q.castLE hn3))
          (fun z' _ => extZ z')
          (fun _ _ => Finset.mem_univ _)
          (fun z' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => by
            dsimp [extZ]; rw [dite_eq_right (by omega)]⟩)
          (fun z hz => by
            have hz' := (Finset.mem_filter.mp hz).2
            funext q; dsimp [extZ]
            by_cases hq : q.val < n_log + 3
            · rw [ite_eq_left hq]
            · rw [ite_eq_right hq]; exact (hz' q (by omega)).symm)
          (fun z' _ => by funext q; dsimp [extZ]; rw [ite_eq_left q.isLt])
          (fun z hz => by
            have hz' := (Finset.mem_filter.mp hz).2
            have hyz : ∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = z q := fun q hq =>
              (hhi q hq).trans (hz' q hq).symm
            rw [hlift_mat, ite_eq_left hyz, ih (by omega) z x, ite_eq_left hz']
            rfl)
      · rw [ite_eq_right hhi]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hzx : ∀ q : Fin n_tot, n_log + 3 ≤ q.val → z q = x q
        · have hyz : ¬∀ q : Fin n_tot, n_log + 3 ≤ q.val → y q = z q := fun h =>
            hhi fun q hq => (h q hq).trans (hzx q hq)
          rw [hlift_mat, ite_eq_right hyz, zero_mul]
        · rw [ih (by omega) z x, ite_eq_right hzx, mul_zero]
  -- 3. Region 3 (9 steps: Xfer and T on a0, a1, a2) is diagonal and equals 1 on y = (fun _ => false)
  have hdiag_step : ∀ (r : Fin L_ext), n_tot + L₀ ≤ r.val →
      ∀ y : Fin n_tot → Bool, stepGateMat C r (fun _ => false) y = if y = (fun _ => false) then 1 else 0 := by
    intro r hr y
    unfold stepGateMat; rw [hsteps]; dsimp [bosCompiledSteps]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    by_cases h3 : r.val < n_tot + L₀ + 9
    · rw [dite_eq_left h3]
      set d := r.val - (n_tot + L₀)
      have hd : d < 9 := by omega
      interval_cases d <;> (
        change (bankedGateMat _ _ : Matrix (Fin n_tot → Bool) (Fin n_tot → Bool) ℂ) (fun _ => false) y = _
        simp only [bankedGateMat, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases hy : y = fun _ => false
        · subst hy; simp
        · rw [ite_eq_right (Ne.symm hy), ite_eq_right hy])
    · rw [dite_eq_right h3]
      change (bankedGateMat _ _ : Matrix (Fin n_tot → Bool) (Fin n_tot → Bool) ℂ) (fun _ => false) y = _
      simp only [bankedGateMat, Matrix.one_apply]
      by_cases hy : y = fun _ => false
      · subst hy; simp
      · rw [ite_eq_right (Ne.symm hy), ite_eq_right hy]
  have hpost : ∀ k : ℕ, (hk : n_tot + L₀ + k ≤ L_ext) →
      circuitPrefixU C ⟨n_tot + L₀ + k, by omega⟩ (fun _ => false) (fun _ => false) =
        circuitPrefixU C ⟨n_tot + L₀, by dsimp [L_ext, bosCompiledLength]; omega⟩ (fun _ => false) (fun _ => false) := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : n_tot + L₀ + k < L_ext := by omega
      have hstep := (circuitPrefixU_step C ⟨n_tot + L₀ + k, hlt⟩).symm
      change (circuitPrefixU C (⟨n_tot + L₀ + k, hlt⟩ : Fin L_ext).succ) (fun _ => false) (fun _ => false) = _
      rw [hstep, Matrix.mul_apply, Finset.sum_eq_single (fun _ => false)]
      · rw [hdiag_step ⟨n_tot + L₀ + k, hlt⟩ (by simp), ite_eq_left rfl, one_mul]
        exact ih (by omega)
      · intro y _ hy; rw [hdiag_step ⟨n_tot + L₀ + k, hlt⟩ (by simp), ite_eq_right hy, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hlast_eq : Fin.last L_ext = ⟨n_tot + L₀ + (9 + n_tot), by dsimp [L_ext, bosCompiledLength]; omega⟩ := by
    apply Fin.ext; simp [L_ext, bosCompiledLength]; omega
  rw [hlast_eq, hpost (9 + n_tot) (by dsimp [L_ext, bosCompiledLength]; omega), hpre2 L₀ le_rfl]
  rw [ite_eq_left (fun _ _ => rfl)]
  have hpad : (fun _ : Fin (n_log + 3) => false) = padAnc (fun _ : Fin n_log => false) := by
    funext q; simp [padAnc]
  rw [hpad]
  exact compileUncompute_diag V out (fun _ => false)

end BosonCircuitCompiler

/-! ## Part 4: Exact 3-Stage Bosonic Resonant Action, Krawtchouk Trajectory & Green's Function Readout -/

section BosonResonantReadout

/-! ### Part 4a: Bosonic Energy-Shift, Disjoint-Channel Commutation & `resPart` Expansion -/

lemma bosonAnnih_energy_shift {N : ℕ} (ε : Fin N → ℝ) (p : Fin N) (a b : Fin N → Bool)
    (hne : bosonAnnih p a b ≠ 0) :
    fermiSeaEnergy ε a - fermiSeaEnergy ε b = -(ε p) := by
  simp only [bosonAnnih, Matrix.of_apply] at hne
  have hcond : b p = true ∧ a = Function.update b p false := by
    by_contra h; exact hne (by simp [h])
  rw [hcond.2]; unfold fermiSeaEnergy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, hcond.1, zero_add]
  have hrest : ∑ k ∈ Finset.univ.erase p, (if Function.update b p false k = true then ε k else 0) =
      ∑ k ∈ Finset.univ.erase p, (if b k = true then ε k else 0) :=
    Finset.sum_congr rfl fun k hk => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest]; ring

lemma bosonCreate_energy_shift {N : ℕ} (ε : Fin N → ℝ) (p : Fin N) (a b : Fin N → Bool)
    (hne : (bosonAnnih p)ᴴ a b ≠ 0) :
    fermiSeaEnergy ε a - fermiSeaEnergy ε b = ε p := by
  have h := conjTranspose_energy_shift ε (bosonAnnih_energy_shift ε p) a b hne
  linarith

lemma bosonHop_energy_shift {N : ℕ} (ε : Fin N → ℝ) (p q : Fin N) (a b : Fin N → Bool)
    (hne : ((bosonAnnih p)ᴴ * bosonAnnih q) a b ≠ 0) :
    fermiSeaEnergy ε a - fermiSeaEnergy ε b = ε p - ε q := by
  have h := mul_energy_shift ε (bosonCreate_energy_shift ε p) (bosonAnnih_energy_shift ε q) a b hne
  linarith

lemma resPart_of_definite_shift {N : ℕ} (ε : Fin N → ℝ)
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {Δ : ℝ}
    (hA : ∀ a b, A a b ≠ 0 → fermiSeaEnergy ε a - fermiSeaEnergy ε b = Δ) :
    resPart ε A = if Δ = 0 then A else 0 := by
  ext a b
  simp only [resPart, Matrix.of_apply]
  by_cases hΔ : Δ = 0
  · rw [ite_eq_left hΔ]
    by_cases h0 : A a b = 0
    · simp [h0]
    · have heq := hA a b h0
      rw [hΔ, sub_eq_zero] at heq
      rw [ite_eq_left heq]
  · rw [ite_eq_right hΔ, Matrix.zero_apply]
    by_cases h0 : A a b = 0
    · simp [h0]
    · have hne : fermiSeaEnergy ε a ≠ fermiSeaEnergy ε b := by
        intro heq; apply hΔ; linarith [hA a b h0]
      rw [ite_eq_right hne]

lemma bosonHop_mulVec_basis {N : ℕ} (p q : Fin N) (cfg : Fin N → Bool) :
    ((bosonAnnih p)ᴴ * bosonAnnih q) *ᵥ (fockBasisVec cfg).ofLp =
      if cfg q = true ∧ (p = q ∨ cfg p = false) then
        (fockBasisVec (Function.update (Function.update cfg q false) p true)).ofLp
      else 0 := by
  rw [← Matrix.mulVec_mulVec, bosonAnnih_mulVec_basis]
  by_cases hq : cfg q = true
  · rw [ite_eq_left hq, bosonCreate_mulVec_basis]
    have hupd : (Function.update cfg q false p = false) ↔ (p = q ∨ cfg p = false) := by
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq]
    by_cases hp : p = q ∨ cfg p = false
    · rw [ite_eq_left (hupd.mpr hp), ite_eq_left ⟨hq, hp⟩]
    · rw [ite_eq_right (mt hupd.mp hp), ite_eq_right (fun h => hp h.2)]
  · rw [ite_eq_right hq, Matrix.mulVec_zero, ite_eq_right (fun h => hq h.1)]

lemma bosonHop_self_mulVec_basis {N : ℕ} (p : Fin N) (cfg : Fin N → Bool) :
    ((bosonAnnih p)ᴴ * bosonAnnih p) *ᵥ (fockBasisVec cfg).ofLp =
      if cfg p = true then (fockBasisVec cfg).ofLp else 0 := by
  rw [bosonHop_mulVec_basis]
  by_cases hp : cfg p = true
  · rw [ite_eq_left ⟨hp, Or.inl rfl⟩, ite_eq_left hp]
    congr 2; funext q; by_cases hqp : q = p
    · subst hqp; simp [hp]
    · simp [Function.update_of_ne hqp]
  · rw [ite_eq_right (fun h => hp h.1), ite_eq_right hp]

lemma dressedBosonAnnih_conjTranspose {N : ℕ} (v : Fin N → ℂ) :
    (dressedBosonAnnih v)ᴴ = ∑ p : Fin N, star (v p) • (bosonAnnih p)ᴴ := by
  unfold dressedBosonAnnih
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_smul]

lemma dressedBosonAnnih_comm {N : ℕ} (u v : Fin N → ℂ) :
    dressedBosonAnnih u * dressedBosonAnnih v = dressedBosonAnnih v * dressedBosonAnnih u := by
  unfold dressedBosonAnnih
  simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_comm (u q) (v p), bosonAnnih_comm q p]

lemma dressedBosonCreate_comm {N : ℕ} (u v : Fin N → ℂ) :
    (dressedBosonAnnih u)ᴴ * (dressedBosonAnnih v)ᴴ = (dressedBosonAnnih v)ᴴ * (dressedBosonAnnih u)ᴴ := by
  have h := congrArg Matrix.conjTranspose (dressedBosonAnnih_comm v u)
  simpa only [Matrix.conjTranspose_mul] using h

lemma dressedBosonCreate_annih_comm_of_disj {N : ℕ} (u v : Fin N → ℂ)
    (hdisj : ∀ p : Fin N, u p = 0 ∨ v p = 0) :
    (dressedBosonAnnih u)ᴴ * dressedBosonAnnih v = dressedBosonAnnih v * (dressedBosonAnnih u)ᴴ := by
  rw [dressedBosonAnnih_conjTranspose]
  unfold dressedBosonAnnih
  simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p = q
  · subst hpq
    rcases hdisj p with hu | hv
    · simp [hu]
    · simp [hv]
  · rw [mul_comm (star (u q)) (v p), bosonCreate_annih_comm_ne (Ne.symm hpq)]

lemma dressedBosonHop_comm_of_disj {N : ℕ} (u1 u2 v1 v2 : Fin N → ℂ)
    (h11 : ∀ p, u1 p = 0 ∨ v1 p = 0) (h12 : ∀ p, u1 p = 0 ∨ v2 p = 0)
    (h21 : ∀ p, u2 p = 0 ∨ v1 p = 0) :
    ((dressedBosonAnnih u1)ᴴ * dressedBosonAnnih u2) * ((dressedBosonAnnih v1)ᴴ * dressedBosonAnnih v2) =
    ((dressedBosonAnnih v1)ᴴ * dressedBosonAnnih v2) * ((dressedBosonAnnih u1)ᴴ * dressedBosonAnnih u2) := by
  have hA := dressedBosonCreate_annih_comm_of_disj v1 u2 (fun p => (h21 p).symm)
  have hB := dressedBosonCreate_comm u1 v1
  have hC := dressedBosonCreate_annih_comm_of_disj u1 v2 h12
  have hD := dressedBosonAnnih_comm u2 v2
  have _ := h11
  calc ((dressedBosonAnnih u1)ᴴ * dressedBosonAnnih u2) * ((dressedBosonAnnih v1)ᴴ * dressedBosonAnnih v2)
      = (dressedBosonAnnih u1)ᴴ * (dressedBosonAnnih u2 * (dressedBosonAnnih v1)ᴴ) * dressedBosonAnnih v2 := by
        simp only [Matrix.mul_assoc]
    _ = (dressedBosonAnnih u1)ᴴ * ((dressedBosonAnnih v1)ᴴ * dressedBosonAnnih u2) * dressedBosonAnnih v2 := by
        rw [← hA]
    _ = ((dressedBosonAnnih u1)ᴴ * (dressedBosonAnnih v1)ᴴ) * (dressedBosonAnnih u2 * dressedBosonAnnih v2) := by
        simp only [Matrix.mul_assoc]
    _ = ((dressedBosonAnnih v1)ᴴ * (dressedBosonAnnih u1)ᴴ) * (dressedBosonAnnih v2 * dressedBosonAnnih u2) := by
        rw [hB, hD]
    _ = (dressedBosonAnnih v1)ᴴ * ((dressedBosonAnnih u1)ᴴ * dressedBosonAnnih v2) * dressedBosonAnnih u2 := by
        simp only [Matrix.mul_assoc]
    _ = (dressedBosonAnnih v1)ᴴ * (dressedBosonAnnih v2 * (dressedBosonAnnih u1)ᴴ) * dressedBosonAnnih u2 := by
        rw [hC]
    _ = ((dressedBosonAnnih v1)ᴴ * dressedBosonAnnih v2) * ((dressedBosonAnnih u1)ᴴ * dressedBosonAnnih u2) := by
        simp only [Matrix.mul_assoc]

lemma resPart_bos3w_create {N : ℕ} (ε : Fin N → ℝ) (u v w : Fin N → ℂ) :
    resPart ε ((dressedBosonAnnih u)ᴴ * (dressedBosonAnnih v)ᴴ * dressedBosonAnnih w) =
      ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
        if ε p + ε q - ε r = 0 then
          (star (u p) * star (v q) * w r) • ((bosonAnnih p)ᴴ * (bosonAnnih q)ᴴ * bosonAnnih r)
        else 0 := by
  rw [dressedBosonAnnih_conjTranspose, dressedBosonAnnih_conjTranspose]
  unfold dressedBosonAnnih
  have hexp : (∑ p : Fin N, star (u p) • (bosonAnnih p)ᴴ) * (∑ q : Fin N, star (v q) • (bosonAnnih q)ᴴ) *
      (∑ r : Fin N, w r • bosonAnnih r) =
      ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
        (star (u p) * star (v q) * w r) • ((bosonAnnih p)ᴴ * (bosonAnnih q)ᴴ * bosonAnnih r) := by
    calc (∑ p : Fin N, star (u p) • (bosonAnnih p)ᴴ) * (∑ q : Fin N, star (v q) • (bosonAnnih q)ᴴ) *
          (∑ r : Fin N, w r • bosonAnnih r)
        = (∑ p : Fin N, ∑ q : Fin N, (star (u p) • (bosonAnnih p)ᴴ) * (star (v q) • (bosonAnnih q)ᴴ)) *
          (∑ r : Fin N, w r • bosonAnnih r) := by
            rw [Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ = ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
            ((star (u p) • (bosonAnnih p)ᴴ) * (star (v q) • (bosonAnnih q)ᴴ)) * (w r • bosonAnnih r) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
      _ = _ := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hexp]
  simp only [resPart_sum, resPart_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  have hshift : ∀ a b, ((bosonAnnih p)ᴴ * (bosonAnnih q)ᴴ * bosonAnnih r) a b ≠ 0 →
      fermiSeaEnergy ε a - fermiSeaEnergy ε b = ε p + ε q - ε r := fun a b hne => by
    have h1 := mul_energy_shift ε
      (mul_energy_shift ε (bosonCreate_energy_shift ε p) (bosonCreate_energy_shift ε q))
      (bosonAnnih_energy_shift ε r) a b hne
    linarith
  rw [resPart_of_definite_shift ε hshift]
  split_ifs <;> simp

lemma resPart_bos3w_annih {N : ℕ} (ε : Fin N → ℝ) (u v w : Fin N → ℂ) :
    resPart ε ((dressedBosonAnnih u)ᴴ * dressedBosonAnnih v * dressedBosonAnnih w) =
      ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
        if ε p - ε q - ε r = 0 then
          (star (u p) * v q * w r) • ((bosonAnnih p)ᴴ * bosonAnnih q * bosonAnnih r)
        else 0 := by
  rw [dressedBosonAnnih_conjTranspose]
  unfold dressedBosonAnnih
  have hexp : (∑ p : Fin N, star (u p) • (bosonAnnih p)ᴴ) * (∑ q : Fin N, v q • bosonAnnih q) *
      (∑ r : Fin N, w r • bosonAnnih r) =
      ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
        (star (u p) * v q * w r) • ((bosonAnnih p)ᴴ * bosonAnnih q * bosonAnnih r) := by
    calc (∑ p : Fin N, star (u p) • (bosonAnnih p)ᴴ) * (∑ q : Fin N, v q • bosonAnnih q) *
          (∑ r : Fin N, w r • bosonAnnih r)
        = (∑ p : Fin N, ∑ q : Fin N, (star (u p) • (bosonAnnih p)ᴴ) * (v q • bosonAnnih q)) *
          (∑ r : Fin N, w r • bosonAnnih r) := by
            rw [Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ = ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
            ((star (u p) • (bosonAnnih p)ᴴ) * (v q • bosonAnnih q)) * (w r • bosonAnnih r) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
      _ = _ := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hexp]
  simp only [resPart_sum, resPart_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  have hshift : ∀ a b, ((bosonAnnih p)ᴴ * bosonAnnih q * bosonAnnih r) a b ≠ 0 →
      fermiSeaEnergy ε a - fermiSeaEnergy ε b = ε p - ε q - ε r := fun a b hne => by
    have h1 := mul_energy_shift ε
      (mul_energy_shift ε (bosonCreate_energy_shift ε p) (bosonAnnih_energy_shift ε q))
      (bosonAnnih_energy_shift ε r) a b hne
    linarith
  rw [resPart_of_definite_shift ε hshift]
  split_ifs <;> simp

lemma resPart_bos4w {N : ℕ} (ε : Fin N → ℝ) (u1 u2 v1 v2 : Fin N → ℂ) :
    resPart ε ((dressedBosonAnnih u1)ᴴ * dressedBosonAnnih u2 *
        ((dressedBosonAnnih v1)ᴴ * dressedBosonAnnih v2)) =
      ∑ c1 : Fin N, ∑ c2 : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N,
        if (ε c1 - ε c2) + (ε q1 - ε q2) = 0 then
          (star (u1 c1) * u2 c2 * star (v1 q1) * v2 q2) •
            (((bosonAnnih c1)ᴴ * bosonAnnih c2) * ((bosonAnnih q1)ᴴ * bosonAnnih q2))
        else 0 := by
  rw [dressedBosonAnnih_conjTranspose, dressedBosonAnnih_conjTranspose]
  unfold dressedBosonAnnih
  have hpair : ∀ (a b : Fin N → ℂ),
      (∑ i : Fin N, star (a i) • (bosonAnnih i)ᴴ) * (∑ j : Fin N, b j • bosonAnnih j) =
      ∑ i : Fin N, ∑ j : Fin N, (star (a i) * b j) • ((bosonAnnih i)ᴴ * bosonAnnih j) := fun a b => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hpair u1 u2, hpair v1 v2]
  have hexp :
      (∑ c1 : Fin N, ∑ c2 : Fin N, (star (u1 c1) * u2 c2) • ((bosonAnnih c1)ᴴ * bosonAnnih c2)) *
      (∑ q1 : Fin N, ∑ q2 : Fin N, (star (v1 q1) * v2 q2) • ((bosonAnnih q1)ᴴ * bosonAnnih q2)) =
      ∑ c1 : Fin N, ∑ c2 : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N,
        (star (u1 c1) * u2 c2 * star (v1 q1) * v2 q2) •
          (((bosonAnnih c1)ᴴ * bosonAnnih c2) * ((bosonAnnih q1)ᴴ * bosonAnnih q2)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c2 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q2 _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hexp]
  simp only [resPart_sum, resPart_smul]
  refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ =>
    Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ => ?_
  have hshift : ∀ a b, (((bosonAnnih c1)ᴴ * bosonAnnih c2) * ((bosonAnnih q1)ᴴ * bosonAnnih q2)) a b ≠ 0 →
      fermiSeaEnergy ε a - fermiSeaEnergy ε b = (ε c1 - ε c2) + (ε q1 - ε q2) := fun a b hne =>
    mul_energy_shift ε (bosonHop_energy_shift ε c1 c2) (bosonHop_energy_shift ε q1 q2) a b hne
  rw [resPart_of_definite_shift ε hshift]
  split_ifs <;> simp

lemma resPart_bos6w {N : ℕ} (ε : Fin N → ℝ) (u1 u2 v1 v2 w1 w2 : Fin N → ℂ) :
    resPart ε ((dressedBosonAnnih u1)ᴴ * dressedBosonAnnih u2 *
        ((dressedBosonAnnih v1)ᴴ * dressedBosonAnnih v2 *
          ((dressedBosonAnnih w1)ᴴ * dressedBosonAnnih w2))) =
      ∑ c1 : Fin N, ∑ c2 : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N,
        if (ε c1 - ε c2) + ((ε q1 - ε q2) + (ε q3 - ε q4)) = 0 then
          (star (u1 c1) * u2 c2 * star (v1 q1) * v2 q2 * star (w1 q3) * w2 q4) •
            (((bosonAnnih c1)ᴴ * bosonAnnih c2) *
              (((bosonAnnih q1)ᴴ * bosonAnnih q2) * ((bosonAnnih q3)ᴴ * bosonAnnih q4)))
        else 0 := by
  rw [dressedBosonAnnih_conjTranspose, dressedBosonAnnih_conjTranspose, dressedBosonAnnih_conjTranspose]
  unfold dressedBosonAnnih
  have hpair : ∀ (a b : Fin N → ℂ),
      (∑ i : Fin N, star (a i) • (bosonAnnih i)ᴴ) * (∑ j : Fin N, b j • bosonAnnih j) =
      ∑ i : Fin N, ∑ j : Fin N, (star (a i) * b j) • ((bosonAnnih i)ᴴ * bosonAnnih j) := fun a b => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hpair u1 u2, hpair v1 v2, hpair w1 w2]
  have hexp :
      (∑ c1 : Fin N, ∑ c2 : Fin N, (star (u1 c1) * u2 c2) • ((bosonAnnih c1)ᴴ * bosonAnnih c2)) *
      ((∑ q1 : Fin N, ∑ q2 : Fin N, (star (v1 q1) * v2 q2) • ((bosonAnnih q1)ᴴ * bosonAnnih q2)) *
       (∑ q3 : Fin N, ∑ q4 : Fin N, (star (w1 q3) * w2 q4) • ((bosonAnnih q3)ᴴ * bosonAnnih q4))) =
      ∑ c1 : Fin N, ∑ c2 : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N,
        (star (u1 c1) * u2 c2 * star (v1 q1) * v2 q2 * star (w1 q3) * w2 q4) •
          (((bosonAnnih c1)ᴴ * bosonAnnih c2) *
            (((bosonAnnih q1)ᴴ * bosonAnnih q2) * ((bosonAnnih q3)ᴴ * bosonAnnih q4))) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c2 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun q2 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q3 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q4 _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hexp]
  simp only [resPart_sum, resPart_smul]
  refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ =>
    Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ =>
    Finset.sum_congr rfl fun q3 _ => Finset.sum_congr rfl fun q4 _ => ?_
  have hshift : ∀ a b, (((bosonAnnih c1)ᴴ * bosonAnnih c2) *
      (((bosonAnnih q1)ᴴ * bosonAnnih q2) * ((bosonAnnih q3)ᴴ * bosonAnnih q4))) a b ≠ 0 →
      fermiSeaEnergy ε a - fermiSeaEnergy ε b = (ε c1 - ε c2) + ((ε q1 - ε q2) + (ε q3 - ε q4)) := fun a b hne =>
    mul_energy_shift ε (bosonHop_energy_shift ε c1 c2)
      (mul_energy_shift ε (bosonHop_energy_shift ε q1 q2) (bosonHop_energy_shift ε q3 q4)) a b hne
  rw [resPart_of_definite_shift ε hshift]
  split_ifs <;> simp

/-! ### Part 4b: 3-Stage Bosonic Trajectory Basis States `encBos` & Stage Vectors `bosStageVec` -/

/-- Least index `k : Fin n` with `x k = true`, or `none` if `x = fun _ => false`. -/
noncomputable def firstOne {n : ℕ} (x : Fin n → Bool) : Option (Fin n) :=
  let S := Finset.univ.filter fun j : Fin n => x j = true
  if h : S.Nonempty then some (S.min' h) else none

lemma firstOne_eq_none_iff {n : ℕ} (x : Fin n → Bool) :
    firstOne x = none ↔ x = fun _ => false := by
  unfold firstOne
  by_cases h : (Finset.univ.filter fun j : Fin n => x j = true).Nonempty
  · rw [dite_eq_left h]
    simp only [reduceCtorEq, false_iff]
    intro hx; subst hx
    obtain ⟨j, hj⟩ := h; simp at hj
  · rw [dite_eq_right h]
    simp only [true_iff]
    funext j; by_contra hne
    have ht : x j = true := by cases hx : x j <;> simp_all
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩⟩

lemma firstOne_eq_some_iff {n : ℕ} (x : Fin n → Bool) (k : Fin n) :
    firstOne x = some k ↔ x k = true ∧ ∀ j : Fin n, j.val < k.val → x j = false := by
  unfold firstOne
  by_cases h : (Finset.univ.filter fun j : Fin n => x j = true).Nonempty
  · rw [dite_eq_left h, Option.some.injEq]
    constructor
    · rintro rfl
      have hm := Finset.min'_mem _ h
      refine ⟨(Finset.mem_filter.mp hm).2, fun j hj => ?_⟩
      cases hxj : x j
      · rfl
      · exfalso
        have hle := Finset.min'_le (Finset.univ.filter fun j : Fin n => x j = true) j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)
        exact absurd hle (not_le_of_gt hj)
    · rintro ⟨hxk, hlt⟩
      apply le_antisymm
      · exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩)
      · by_contra hnot
        have hm := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
        have hf := hlt _ (lt_of_not_ge hnot)
        rw [hf] at hm; cases hm
  · rw [dite_eq_right h]
    simp only [reduceCtorEq, false_iff, not_and]
    intro hxk; exact absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩⟩ h

/-- Active clock mode at step `r : Fin (M + 1)` on bitstring `x : Fin n → Bool`. -/
noncomputable def clkOfBos {n L_circ : ℕ} (r : Fin (totalStepsBos n L_circ + 1))
    (x : Fin n → Bool) : Fin (modesBos n L_circ) :=
  if h3 : n + L_circ < r.val then
    let m := r.val - (n + L_circ)
    match firstOne x with
    | none => mainClkModeBos r
    | some k =>
      if k.val < m then
        detClkModeBos k ⟨m - 1, by have := r.isLt; unfold totalStepsBos at this; omega⟩
      else mainClkModeBos r
  else mainClkModeBos r

lemma isClkModeBos_clkOfBos {n L_circ : ℕ} (r : Fin (totalStepsBos n L_circ + 1))
    (x : Fin n → Bool) : isClkModeBos (clkOfBos r x) = true := by
  unfold clkOfBos
  split_ifs <;> try exact isClkModeBos_mainClkModeBos _
  cases firstOne x with
  | none => exact isClkModeBos_mainClkModeBos _
  | some k =>
    dsimp only; split_ifs
    · exact isClkModeBos_detClkModeBos _ _
    · exact isClkModeBos_mainClkModeBos _

/-- Exact 3-stage bosonic trajectory Fock configuration `encBos C r x : Fin N → Bool`. -/
noncomputable def encBos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) (x : Fin n → Bool) :
    Fin (modesBos n L_circ) → Bool := fun p =>
  if p = clkOfBos r x then true
  else if h1 : r.val < n then
    decide (∃ j : Fin n, j.val < r.val ∧ p = qModeBos j 0 false)
  else if h2 : r.val ≤ n + L_circ then
    decide (∃ j : Fin n, p = qModeBos j (C.genOf ⟨r.val - n, by omega⟩ j) (x j))
  else
    let m := r.val - (n + L_circ)
    match firstOne x with
    | none =>
      decide (∃ j : Fin n, m ≤ j.val ∧ p = qModeBos j (C.genOf (Fin.last L_circ) j) (x j))
    | some k =>
      if k.val < m then
        let sVal := m - 1
        decide (p = qModeBos k (C.genOf (Fin.last L_circ) k) false ∨
                p = qModeBos k (C.genOf (Fin.last L_circ) k) true ∨
                (∃ j : Fin n, k.val < j.val ∧ p = qModeBos j (C.genOf (Fin.last L_circ) j) (x j)) ∨
                (∃ u : Fin n, k.val < u.val ∧ u.val ≤ sVal ∧ p = detBosMode k u))
      else
        decide (∃ j : Fin n, m ≤ j.val ∧ p = qModeBos j (C.genOf (Fin.last L_circ) j) (x j))

lemma encBos_clk_iff {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) (x : Fin n → Bool)
    {p : Fin (modesBos n L_circ)} (hp : isClkModeBos p = true) :
    encBos C r x p = true ↔ p = clkOfBos r x := by
  unfold encBos
  by_cases hpc : p = clkOfBos r x
  · rw [ite_eq_left hpc]; simp [hpc]
  · rw [ite_eq_right hpc]; simp only [hpc, iff_false, Bool.not_eq_true]
    have hnq : ∀ j m rail, p ≠ qModeBos j m rail := fun j m rail h => by
      rw [h, isClkModeBos_qModeBos] at hp; cases hp
    have hnd : ∀ k u, p ≠ detBosMode k u := fun k u h => by
      rw [h, isClkModeBos_detBosMode] at hp; cases hp
    split_ifs
    · simp [hnq]
    · simp [hnq]
    · cases firstOne x with
      | none => simp [hnq]
      | some k =>
        dsimp only; split_ifs
        · simp [hnq, hnd]
        · simp [hnq]

lemma encBos_loc_false {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) (x : Fin n → Bool) (α : Fin 10) :
    encBos C r x (locModeBos α) = false := by
  unfold encBos
  have hnc : locModeBos (n := n) (L_circ := L_circ) α ≠ clkOfBos r x := fun h => by
    have h1 := isClkModeBos_clkOfBos r x
    rw [← h, isClkModeBos_locModeBos] at h1; cases h1
  have hnq : ∀ j m rail, locModeBos (n := n) (L_circ := L_circ) α ≠ qModeBos j m rail := fun j m rail h => by
    have h1 := locModeBos_bounds (n := n) (L_circ := L_circ) α
    have h2 := qModeBos_lt j m rail; rw [h] at h1; omega
  have hnd : ∀ k u, locModeBos (n := n) (L_circ := L_circ) α ≠ detBosMode k u := fun k u h => by
    have h1 := locModeBos_bounds (n := n) (L_circ := L_circ) α
    have h2 := (detBosMode_bounds (L_circ := L_circ) k u).2; rw [h] at h1; omega
  rw [ite_eq_right hnc]
  split_ifs
  · simp [hnq]
  · simp [hnq]
  · cases firstOne x with
    | none => simp [hnq]
    | some k => dsimp only; split_ifs <;> simp [hnq, hnd]

lemma encBos_zero {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (hn : 0 < n) (x : Fin n → Bool) :
    encBos C 0 x = Function.update (fun _ => false) (mainClkModeBos 0) true := by
  funext p
  unfold encBos clkOfBos
  have h0_lt : (0 : Fin (totalStepsBos n L_circ + 1)).val < n := by simp [hn]
  have h0_not : ¬(n + L_circ < (0 : Fin (totalStepsBos n L_circ + 1)).val) := by simp
  rw [dite_eq_right h0_not, dite_eq_left h0_lt]
  by_cases hp : p = mainClkModeBos 0
  · subst hp; simp
  · rw [ite_eq_right hp, Function.update_of_ne hp]; simp

lemma encBos_last_zero {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (hn : 0 < n) :
    encBos C (Fin.last (totalStepsBos n L_circ)) (fun _ => false) =
      Function.update (fun _ => false) (mainClkModeBos (Fin.last (totalStepsBos n L_circ))) true := by
  funext p
  unfold encBos clkOfBos
  have h1 : ¬((Fin.last (totalStepsBos n L_circ)).val < n) := by simp [totalStepsBos]; omega
  have h2 : ¬((Fin.last (totalStepsBos n L_circ)).val ≤ n + L_circ) := by simp [totalStepsBos]; omega
  have h3 : n + L_circ < (Fin.last (totalStepsBos n L_circ)).val := by simp [totalStepsBos]; omega
  have hf : firstOne (fun _ : Fin n => false) = none := (firstOne_eq_none_iff _).mpr rfl
  rw [dite_eq_left h3, hf, dite_eq_right h1, dite_eq_right h2]
  by_cases hp : p = mainClkModeBos (Fin.last (totalStepsBos n L_circ))
  · subst hp; simp
  · rw [ite_eq_right hp, Function.update_of_ne hp]
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro j hj; exfalso; simp [totalStepsBos] at hj; omega

lemma encBos_last_ne_zero {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (hn : 0 < n)
    {x : Fin n → Bool} (hx : x ≠ fun _ => false) :
    encBos C (Fin.last (totalStepsBos n L_circ)) x (mainClkModeBos (Fin.last (totalStepsBos n L_circ))) = false := by
  have hne_none : firstOne x ≠ none := fun h => hx ((firstOne_eq_none_iff x).mp h)
  cases hf : firstOne x with
  | none => exact absurd hf hne_none
  | some k =>
    have hclk : clkOfBos (Fin.last (totalStepsBos n L_circ)) x =
        detClkModeBos k ⟨n - 1, by omega⟩ := by
      unfold clkOfBos
      have h3 : n + L_circ < (Fin.last (totalStepsBos n L_circ)).val := by simp [totalStepsBos]; omega
      rw [dite_eq_left h3, hf]; dsimp only
      have hk : k.val < (Fin.last (totalStepsBos n L_circ)).val - (n + L_circ) := by
        simp [totalStepsBos]; omega
      rw [ite_eq_left hk]; congr 1; apply Fin.ext; simp [totalStepsBos]; omega
    have hne : mainClkModeBos (Fin.last (totalStepsBos n L_circ)) ≠ clkOfBos (Fin.last (totalStepsBos n L_circ)) x := by
      rw [hclk]; intro h
      have h1 := (mainClkModeBos_bounds (n := n) (L_circ := L_circ) (Fin.last _)).2
      have h2 := (detClkModeBos_bounds (L_circ := L_circ) k ⟨n - 1, by omega⟩).1
      rw [h] at h1; omega
    have hiff := encBos_clk_iff C (Fin.last (totalStepsBos n L_circ)) x
      (isClkModeBos_mainClkModeBos (Fin.last (totalStepsBos n L_circ)))
    cases hval : encBos C (Fin.last (totalStepsBos n L_circ)) x (mainClkModeBos (Fin.last (totalStepsBos n L_circ)))
    · rfl
    · exact absurd (hiff.mp hval) hne

/-- Circuit step index `t_of(r) : Fin (L_circ + 1)` corresponding to global step `r : Fin (M + 1)`. -/
def stageCircuitStep {n L_circ : ℕ} (r : Fin (totalStepsBos n L_circ + 1)) : Fin (L_circ + 1) :=
  if r.val < n then 0
  else if h : r.val ≤ n + L_circ then ⟨r.val - n, by omega⟩
  else Fin.last L_circ

/-- Unified stage vector `bosStageVec V r` for global Krawtchouk step `r : Fin (M + 1)`. -/
noncomputable def bosStageVec {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) : (Fin (modesBos n L_circ) → Bool) → ℂ :=
  ∑ x : Fin n → Bool,
    circuitPrefixU V.circ (stageCircuitStep r) x (fun _ => false) •
      (fockBasisVec (encBos V.circ r x)).ofLp

lemma bosStageVec_zero {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ) :
    bosStageVec V 0 = (bosonAnnih (mainClkModeBos 0))ᴴ *ᵥ (fockBasisVec (fun _ => false)).ofLp := by
  have hn : 0 < n := by have := V.hn_ge; omega
  unfold bosStageVec
  have hst : stageCircuitStep (n := n) (L_circ := L_circ) 0 = 0 := by
    unfold stageCircuitStep; simp [hn]
  rw [hst, circuitPrefixU_zero, Finset.sum_eq_single (fun _ => false)]
  · simp only [Matrix.one_apply_eq, one_smul, encBos_zero V.circ hn, bosonCreate_mulVec_basis,
      ↓reduceIte]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma bosonAnnih_last_bosStageVec_last {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ) :
    bosonAnnih (mainClkModeBos (Fin.last (totalStepsBos n L_circ))) *ᵥ
        bosStageVec V (Fin.last (totalStepsBos n L_circ)) =
      circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false) •
        (fockBasisVec (fun _ => false)).ofLp := by
  have hn : 0 < n := by have := V.hn_ge; omega
  unfold bosStageVec
  have hst : stageCircuitStep (Fin.last (totalStepsBos n L_circ)) = Fin.last L_circ := by
    unfold stageCircuitStep
    rw [ite_eq_right (by simp [totalStepsBos]; omega), dite_eq_right (by simp [totalStepsBos]; omega)]
  rw [hst, Matrix.mulVec_sum, Finset.sum_eq_single (fun _ => false)]
  · rw [Matrix.mulVec_smul, encBos_last_zero V.circ hn, bosonAnnih_mulVec_basis]
    simp only [Function.update_self, ↓reduceIte]
    congr 3; funext p; by_cases hp : p = mainClkModeBos (Fin.last (totalStepsBos n L_circ))
    · subst hp; simp
    · simp [Function.update_of_ne hp]
  · intro x _ hx
    rw [Matrix.mulVec_smul, bosonAnnih_mulVec_basis, encBos_last_ne_zero V.circ hn hx]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma bosonAnnih_last_bosStageVec_lt {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} (hr : r.val < totalStepsBos n L_circ) :
    bosonAnnih (mainClkModeBos (Fin.last (totalStepsBos n L_circ))) *ᵥ bosStageVec V r = 0 := by
  unfold bosStageVec
  rw [Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Matrix.mulVec_smul, bosonAnnih_mulVec_basis]
  have hne : mainClkModeBos (Fin.last (totalStepsBos n L_circ)) ≠ clkOfBos r x := by
    unfold clkOfBos
    split_ifs with h3
    · cases firstOne x with
      | none =>
        intro h; have := congrArg Fin.val (mainClkModeBos_inj h); simp at this; omega
      | some k =>
        dsimp only; split_ifs
        · intro h
          have h1 := (mainClkModeBos_bounds (n := n) (L_circ := L_circ) (Fin.last _)).2
          have h2 := (detClkModeBos_bounds (L_circ := L_circ) k
            ⟨r.val - (n + L_circ) - 1, by have := r.isLt; unfold totalStepsBos at this; omega⟩).1
          rw [h] at h1; omega
        · intro h; have := congrArg Fin.val (mainClkModeBos_inj h); simp at this; omega
    · intro h; have := congrArg Fin.val (mainClkModeBos_inj h); simp at this; omega
  have hf : encBos V.circ r x (mainClkModeBos (Fin.last (totalStepsBos n L_circ))) = false := by
    cases hv : encBos V.circ r x (mainClkModeBos (Fin.last (totalStepsBos n L_circ)))
    · rfl
    · exact absurd ((encBos_clk_iff V.circ r x (isClkModeBos_mainClkModeBos _)).mp hv) hne
  simp [hf]

/-- Helper: nonnegative target occupation linear form `negClkForm C c i = -modeLinFormBos C c i`. -/
def negClkForm {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (c : Fin (modesBos n L_circ)) (i : Fin (numVarsBos n L_circ)) : ℤ :=
  -(modeLinFormBos C c i)

lemma negClkForm_mainClk_stage1 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} (hr : r.val < n) (i : Fin (numVarsBos n L_circ)) :
    negClkForm C (mainClkModeBos r) i =
      ∑ j : Fin n, if j.val < r.val then unitVec (qVarBos j 0) i else 0 := by
  simp [negClkForm, modeLinFormBos_mainClkModeBos, mainClkLinFormBos, hr]

lemma negClkForm_mainClk_stage2 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} (h1 : n ≤ r.val) (h2 : r.val ≤ n + L_circ)
    (i : Fin (numVarsBos n L_circ)) :
    negClkForm C (mainClkModeBos r) i =
      ∑ j : Fin n, unitVec (qVarBos j (C.genOf ⟨r.val - n, by omega⟩ j)) i := by
  simp [negClkForm, modeLinFormBos_mainClkModeBos, mainClkLinFormBos, show ¬(r.val < n) by omega, h2]

lemma negClkForm_mainClk_stage3 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} (h3 : n + L_circ < r.val)
    (i : Fin (numVarsBos n L_circ)) :
    negClkForm C (mainClkModeBos r) i =
      ∑ j : Fin n, if r.val - (n + L_circ) ≤ j.val then
        unitVec (qVarBos j (C.genOf (Fin.last L_circ) j)) i else 0 := by
  simp [negClkForm, modeLinFormBos_mainClkModeBos, mainClkLinFormBos,
    show ¬(r.val < n) by omega, show ¬(r.val ≤ n + L_circ) by omega]

lemma negClkForm_detClk {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (k s : Fin n)
    (i : Fin (numVarsBos n L_circ)) :
    negClkForm C (detClkModeBos k s) i =
      if k.val ≤ s.val then
        2 * unitVec (qVarBos k (C.genOf (Fin.last L_circ) k)) i +
        (∑ j : Fin n, if k.val < j.val then
          unitVec (qVarBos j (C.genOf (Fin.last L_circ) j)) i else 0) +
        (∑ u : Fin n, if k.val < u.val ∧ u.val ≤ s.val then
          unitVec (detVarBos (L_circ := L_circ) k u) i else 0)
      else 0 := by
  unfold negClkForm
  rw [modeLinFormBos_detClkModeBos, detClkLinFormBos]
  split_ifs <;> ring

lemma negClkForm_mainClk_le_one {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) (i : Fin (numVarsBos n L_circ)) :
    0 ≤ negClkForm C (mainClkModeBos r) i ∧ negClkForm C (mainClkModeBos r) i ≤ 1 := by
  have hsum_le1 : ∀ (P : Fin n → Prop) [DecidablePred P] (g : Fin n → Fin (L_circ + 1)),
      0 ≤ (∑ j : Fin n, if P j then unitVec (qVarBos j (g j)) i else 0) ∧
      (∑ j : Fin n, if P j then unitVec (qVarBos j (g j)) i else 0) ≤ 1 := by
    intro P _ g
    constructor
    · exact Finset.sum_nonneg fun j _ => by
        split_ifs
        · unfold unitVec; split_ifs <;> norm_num
        · rfl
    · by_cases hex : ∃ j : Fin n, i = qVarBos j (g j)
      · obtain ⟨j0, hj0⟩ := hex
        rw [Finset.sum_eq_single j0]
        · subst hj0; split_ifs <;> simp [unitVec]
        · intro j _ hjj0
          have hne : i ≠ qVarBos j (g j) := fun h => hjj0 (qVarBos_inj (hj0.symm.trans h)).1.symm
          split_ifs <;> simp [unitVec, hne]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · push Not at hex
        have h0 : ∑ j : Fin n, (if P j then unitVec (qVarBos j (g j)) i else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by split_ifs <;> simp [unitVec, hex j]
        omega
  by_cases h1 : r.val < n
  · rw [negClkForm_mainClk_stage1 C h1]; exact hsum_le1 _ _
  · by_cases h2 : r.val ≤ n + L_circ
    · rw [negClkForm_mainClk_stage2 C (by omega) h2]
      simpa using hsum_le1 (fun _ => True) _
    · rw [negClkForm_mainClk_stage3 C (by omega)]; exact hsum_le1 _ _

private lemma unitVec_ne_zero' {m : ℕ} {a b : Fin m} (h : a ≠ b) : unitVec a b = 0 := by
  unfold unitVec; exact ite_eq_right h.symm

lemma negClkForm_mainClk_detVar {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) (k u : Fin n) :
    negClkForm C (mainClkModeBos r) (detVarBos (L_circ := L_circ) k u) = 0 := by
  by_cases h1 : r.val < n
  · rw [negClkForm_mainClk_stage1 C h1]
    exact Finset.sum_eq_zero fun j _ => by split_ifs; exact unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _); rfl
  · by_cases h2 : r.val ≤ n + L_circ
    · rw [negClkForm_mainClk_stage2 C (by omega) h2]
      exact Finset.sum_eq_zero fun j _ => unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)
    · rw [negClkForm_mainClk_stage3 C (by omega)]
      exact Finset.sum_eq_zero fun j _ => by split_ifs; exact unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _); rfl

lemma negClkForm_detClk_at_qVar {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {k s : Fin n} (hks : k.val ≤ s.val) (j : Fin n) (m : Fin (L_circ + 1)) :
    negClkForm C (detClkModeBos k s) (qVarBos j m) =
      if j = k ∧ m = C.genOf (Fin.last L_circ) k then 2
      else if k.val < j.val ∧ m = C.genOf (Fin.last L_circ) j then 1
      else 0 := by
  rw [negClkForm_detClk, ite_eq_left hks]
  have hdet0 : ∑ u : Fin n, (if k.val < u.val ∧ u.val ≤ s.val then
      unitVec (detVarBos (L_circ := L_circ) k u) (qVarBos j m) else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => by split_ifs; exact unitVec_ne_zero' (qVarBos_ne_detVarBos j m k u).symm; rfl
  rw [hdet0, add_zero]
  by_cases hjk : j = k
  · subst hjk
    have hgt0 : ∑ j' : Fin n, (if j.val < j'.val then
        unitVec (qVarBos j' (C.genOf (Fin.last L_circ) j')) (qVarBos j m) else 0) = 0 :=
      Finset.sum_eq_zero fun j' _ => by
        split_ifs with hlt
        · exact unitVec_ne_zero' (fun h => by have := (qVarBos_inj h).1; omega)
        · rfl
    rw [hgt0, add_zero]
    by_cases hm : m = C.genOf (Fin.last L_circ) j
    · subst hm; simp [unitVec]
    · rw [unitVec_ne_zero' (fun h => hm (qVarBos_inj h).2.symm)]; simp [hm]
  · have h10 : unitVec (qVarBos k (C.genOf (Fin.last L_circ) k)) (qVarBos j m) = 0 :=
      unitVec_ne_zero' (fun h => hjk (qVarBos_inj h).1.symm)
    rw [h10, mul_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · by_cases hlt : k.val < j.val
      · by_cases hm : m = C.genOf (Fin.last L_circ) j
        · subst hm; simp [hjk, hlt, unitVec]
        · rw [ite_eq_left hlt, unitVec_ne_zero' (fun h => hm (qVarBos_inj h).2.symm)]; simp [hjk, hm]
      · simp [hjk, hlt]
    · intro j' _ hj'j
      split_ifs with hlt
      · exact unitVec_ne_zero' (fun h => hj'j (qVarBos_inj h).1)
      · rfl
    · intro h; exact absurd (Finset.mem_univ j) h

lemma negClkForm_detClk_at_detVar {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {k s : Fin n} (hks : k.val ≤ s.val) (k' u' : Fin n) :
    negClkForm C (detClkModeBos k s) (detVarBos (L_circ := L_circ) k' u') =
      if k' = k ∧ k.val < u'.val ∧ u'.val ≤ s.val then 1 else 0 := by
  rw [negClkForm_detClk, ite_eq_left hks]
  have h1 : unitVec (qVarBos k (C.genOf (Fin.last L_circ) k)) (detVarBos (L_circ := L_circ) k' u') = 0 :=
    unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)
  have h2 : ∑ j : Fin n, (if k.val < j.val then
      unitVec (qVarBos j (C.genOf (Fin.last L_circ) j)) (detVarBos (L_circ := L_circ) k' u') else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by split_ifs; exact unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _); rfl
  rw [h1, h2, mul_zero, add_zero, zero_add]
  by_cases hkk : k' = k
  · subst hkk
    rw [Finset.sum_eq_single u']
    · simp [unitVec]
    · intro u _ hu
      split_ifs
      · exact unitVec_ne_zero' (fun h => hu (detVarBos_inj h).2)
      · rfl
    · intro h; exact absurd (Finset.mem_univ u') h
  · rw [ite_eq_right (fun h => hkk h.1)]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs
    · exact unitVec_ne_zero' (fun h => hkk (detVarBos_inj h).1.symm)
    · rfl

lemma negClkForm_at_locVar {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {c : Fin (modesBos n L_circ)} (hc : isClkModeBos c = true) (α : Fin 10) :
    negClkForm C c (locVarBos (n := n) (L_circ := L_circ) α) = 0 := by
  rcases modeBos_cases c with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨r, rfl⟩ | ⟨k, s, rfl⟩ | ⟨β, rfl⟩
  · rw [isClkModeBos_qModeBos] at hc; cases hc
  · rw [isClkModeBos_detBosMode] at hc; cases hc
  · by_cases h1 : r.val < n
    · rw [negClkForm_mainClk_stage1 C h1]
      exact Finset.sum_eq_zero fun j _ => by split_ifs; exact unitVec_ne_zero' (qVarBos_ne_locVarBos _ _ _); rfl
    · by_cases h2 : r.val ≤ n + L_circ
      · rw [negClkForm_mainClk_stage2 C (by omega) h2]
        exact Finset.sum_eq_zero fun j _ => unitVec_ne_zero' (qVarBos_ne_locVarBos _ _ _)
      · rw [negClkForm_mainClk_stage3 C (by omega)]
        exact Finset.sum_eq_zero fun j _ => by split_ifs; exact unitVec_ne_zero' (qVarBos_ne_locVarBos _ _ _); rfl
  · rw [negClkForm_detClk]
    split_ifs
    · have h1 : unitVec (qVarBos k (C.genOf (Fin.last L_circ) k)) (locVarBos (n := n) (L_circ := L_circ) α) = 0 :=
        unitVec_ne_zero' (qVarBos_ne_locVarBos _ _ _)
      have h2 : ∑ j : Fin n, (if k.val < j.val then
          unitVec (qVarBos j (C.genOf (Fin.last L_circ) j)) (locVarBos (n := n) (L_circ := L_circ) α) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by split_ifs; exact unitVec_ne_zero' (qVarBos_ne_locVarBos _ _ _); rfl
      have h3 : ∑ u : Fin n, (if k.val < u.val ∧ u.val ≤ s.val then
          unitVec (detVarBos (L_circ := L_circ) k u) (locVarBos (n := n) (L_circ := L_circ) α) else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => by split_ifs; exact unitVec_ne_zero' (detVarBos_ne_locVarBos _ _ _); rfl
      rw [h1, h2, h3]; ring
    · rfl
  · rw [isClkModeBos_locModeBos] at hc; cases hc

lemma negClkForm_mainClk_at_qVar {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) (j : Fin n) (m : Fin (L_circ + 1)) :
    negClkForm C (mainClkModeBos r) (qVarBos j m) =
      if r.val < n then
        if j.val < r.val ∧ m = 0 then 1 else 0
      else if h2 : r.val ≤ n + L_circ then
        if m = C.genOf ⟨r.val - n, by omega⟩ j then 1 else 0
      else
        if r.val - (n + L_circ) ≤ j.val ∧ m = C.genOf (Fin.last L_circ) j then 1 else 0 := by
  have heval : ∀ (P : Fin n → Prop) [DecidablePred P] (g : Fin n → Fin (L_circ + 1)),
      (∑ j' : Fin n, if P j' then unitVec (qVarBos j' (g j')) (qVarBos j m) else 0) =
        if P j ∧ m = g j then 1 else 0 := by
    intro P _ g
    rw [Finset.sum_eq_single j]
    · by_cases hP : P j
      · by_cases hm : m = g j
        · subst hm; simp [hP, unitVec]
        · rw [ite_eq_left hP, unitVec_ne_zero' (fun h => hm (qVarBos_inj h).2.symm)]; simp [hm]
      · simp [hP]
    · intro j' _ hj'j
      split_ifs
      · exact unitVec_ne_zero' (fun h => hj'j (qVarBos_inj h).1)
      · rfl
    · intro h; exact absurd (Finset.mem_univ j) h
  by_cases h1 : r.val < n
  · rw [ite_eq_left h1, negClkForm_mainClk_stage1 C h1]; exact heval _ _
  · rw [ite_eq_right h1]
    by_cases h2 : r.val ≤ n + L_circ
    · rw [dite_eq_left h2, negClkForm_mainClk_stage2 C (by omega) h2]
      simpa using heval (fun _ => True) _
    · rw [dite_eq_right h2, negClkForm_mainClk_stage3 C (by omega)]; exact heval _ _

/-- Total weight `∑ i, negClkForm C c i` of a main clock mode `mainClkModeBos r`. -/
lemma negClkForm_mainClk_sum {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ + 1)) :
    ∑ i : Fin (numVarsBos n L_circ), negClkForm C (mainClkModeBos r) i =
      if r.val < n then (r.val : ℤ)
      else if r.val ≤ n + L_circ then (n : ℤ)
      else ((totalStepsBos n L_circ - r.val : ℕ) : ℤ) := by
  have hunit_sum : ∀ v : Fin (numVarsBos n L_circ), ∑ i, unitVec v i = 1 := fun v => by
    rw [Finset.sum_eq_single v]
    · simp [unitVec]
    · intro i _ hi; simp [unitVec, hi]
    · intro h; exact absurd (Finset.mem_univ v) h
  by_cases h1 : r.val < n
  · rw [ite_eq_left h1]
    simp_rw [negClkForm_mainClk_stage1 C h1]
    rw [Finset.sum_comm]
    have hcard : (Finset.univ.filter fun j : Fin n => j.val < r.val).card = r.val := by
      have hbij : (Finset.univ.filter fun j : Fin n => j.val < r.val).image Fin.val = Finset.range r.val := by
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hv; exact ⟨⟨v, by omega⟩, hv, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    calc ∑ j : Fin n, ∑ i, (if j.val < r.val then unitVec (qVarBos j 0) i else 0)
        = ∑ j : Fin n, if j.val < r.val then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs; exact hunit_sum _; simp
      _ = ((Finset.univ.filter fun j : Fin n => j.val < r.val).card : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (r.val : ℤ) := by rw [hcard]
  · rw [ite_eq_right h1]
    by_cases h2 : r.val ≤ n + L_circ
    · rw [ite_eq_left h2]
      simp_rw [negClkForm_mainClk_stage2 C (by omega) h2]
      rw [Finset.sum_comm]
      simp [hunit_sum]
    · rw [ite_eq_right h2]
      simp_rw [negClkForm_mainClk_stage3 C (r := r) (by omega)]
      rw [Finset.sum_comm]
      set m := r.val - (n + L_circ)
      have hcard : (Finset.univ.filter fun j : Fin n => m ≤ j.val).card = totalStepsBos n L_circ - r.val := by
        have hcomp : (Finset.univ.filter fun j : Fin n => m ≤ j.val).card +
            (Finset.univ.filter fun j : Fin n => j.val < m).card = n := by
          have hcf := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
            (fun j : Fin n => m ≤ j.val)
          simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcf
          exact hcf
        have hlt_card : (Finset.univ.filter fun j : Fin n => j.val < m).card = m := by
          have hm_le : m ≤ n := by have := r.isLt; unfold totalStepsBos at this; omega
          have hbij : (Finset.univ.filter fun j : Fin n => j.val < m).image Fin.val = Finset.range m := by
            ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hv; exact ⟨⟨v, by omega⟩, hv, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
        unfold totalStepsBos; omega
      calc ∑ j : Fin n, ∑ i, (if m ≤ j.val then unitVec (qVarBos j (C.genOf (Fin.last L_circ) j)) i else 0)
          = ∑ j : Fin n, if m ≤ j.val then (1 : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs; exact hunit_sum _; simp
        _ = ((Finset.univ.filter fun j : Fin n => m ≤ j.val).card : ℤ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ((totalStepsBos n L_circ - r.val : ℕ) : ℤ) := by rw [hcard]

/-! ### Part 4c: Linear-Form Resonance Classification (3-Wave, 4-Wave, 6-Wave) -/

/-- Sum of `negClkForm C (detClkModeBos k s) i` over all variables `i` (for `k ≤ s`). -/
lemma negClkForm_detClk_sum {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {k s : Fin n} (hks : k.val ≤ s.val) :
    ∑ i : Fin (numVarsBos n L_circ), negClkForm C (detClkModeBos k s) i =
      ((n + 1 + s.val - 2 * k.val : ℕ) : ℤ) := by
  have hunit_sum : ∀ v : Fin (numVarsBos n L_circ), ∑ i, unitVec v i = 1 := fun v => by
    rw [Finset.sum_eq_single v]
    · simp [unitVec]
    · intro i _ hi; simp [unitVec, hi]
    · intro h; exact absurd (Finset.mem_univ v) h
  simp_rw [negClkForm_detClk C k s, ite_eq_left hks, Finset.sum_add_distrib, ← Finset.mul_sum, hunit_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i u => if k.val < u.val ∧ u.val ≤ s.val then unitVec (detVarBos (L_circ := L_circ) k u) i else 0)]
  have hs1 : ∑ j : Fin n, ∑ i, (if k.val < j.val then unitVec (qVarBos j (C.genOf (Fin.last L_circ) j)) i else 0) =
      ((n - 1 - k.val : ℕ) : ℤ) := by
    have hcard : (Finset.univ.filter fun j : Fin n => k.val < j.val).card = n - 1 - k.val := by
      have hbij : (Finset.univ.filter fun j : Fin n => k.val < j.val).image Fin.val =
          Finset.Ioo k.val n := by
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩
        · intro ⟨h1, h2⟩; exact ⟨⟨v, h2⟩, h1, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ioo]; omega
    calc ∑ j : Fin n, ∑ i, (if k.val < j.val then unitVec (qVarBos j (C.genOf (Fin.last L_circ) j)) i else 0)
        = ∑ j : Fin n, if k.val < j.val then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun j _ => by split_ifs; exact hunit_sum _; simp
      _ = ((Finset.univ.filter fun j : Fin n => k.val < j.val).card : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ((n - 1 - k.val : ℕ) : ℤ) := by rw [hcard]
  have hs2 : ∑ u : Fin n, ∑ i, (if k.val < u.val ∧ u.val ≤ s.val then unitVec (detVarBos (L_circ := L_circ) k u) i else 0) =
      ((s.val - k.val : ℕ) : ℤ) := by
    have hcard : (Finset.univ.filter fun u : Fin n => k.val < u.val ∧ u.val ≤ s.val).card = s.val - k.val := by
      have hbij : (Finset.univ.filter fun u : Fin n => k.val < u.val ∧ u.val ≤ s.val).image Fin.val =
          Finset.Ioc k.val s.val := by
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioc]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro ⟨h1, h2⟩; exact ⟨⟨v, lt_of_le_of_lt h2 s.isLt⟩, ⟨h1, h2⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ioc]
    calc ∑ u : Fin n, ∑ i, (if k.val < u.val ∧ u.val ≤ s.val then unitVec (detVarBos (L_circ := L_circ) k u) i else 0)
        = ∑ u : Fin n, if k.val < u.val ∧ u.val ≤ s.val then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun u _ => by split_ifs; exact hunit_sum _; simp
      _ = ((Finset.univ.filter fun u : Fin n => k.val < u.val ∧ u.val ≤ s.val).card : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ((s.val - k.val : ℕ) : ℤ) := by rw [hcard]
  rw [hs1, hs2]; have hk := k.isLt; have hs := s.isLt; omega

/-- Sum of `modeLinFormBos C q i` over all variables `i` is `1` for every non-clock mode `q`. -/
lemma modeLinFormBos_nonclk_sum {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {q : Fin (modesBos n L_circ)} (hq : isClkModeBos q = false) :
    ∑ i : Fin (numVarsBos n L_circ), modeLinFormBos C q i = 1 := by
  have hunit_sum : ∀ v : Fin (numVarsBos n L_circ), ∑ i, unitVec v i = 1 := fun v => by
    rw [Finset.sum_eq_single v]
    · simp [unitVec]
    · intro i _ hi; simp [unitVec, hi]
    · intro h; exact absurd (Finset.mem_univ v) h
  rcases modeBos_cases q with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨r, rfl⟩ | ⟨k, s, rfl⟩ | ⟨α, rfl⟩
  · rw [modeLinFormBos_qModeBos]; exact hunit_sum _
  · rw [modeLinFormBos_detBosMode]; exact hunit_sum _
  · rw [isClkModeBos_mainClkModeBos] at hq; cases hq
  · rw [isClkModeBos_detClkModeBos] at hq; cases hq
  · rw [modeLinFormBos_locModeBos]; exact hunit_sum _

/-- Helper: if `etaBos C α p ≠ 0` and `p = detClkModeBos k s`, then `k.val ≤ s.val`. -/
lemma detClk_le_of_etaBos_ne_zero {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {α : Fin 12} {k s : Fin n} (h : etaBos C α (detClkModeBos (L_circ := L_circ) k s) ≠ 0) :
    k.val ≤ s.val := by
  rw [etaBos_of_not_loc _ _ (fun β heq => by
    have h1 := (detClkModeBos_bounds (L_circ := L_circ) k s).2
    have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [heq] at h1; omega),
    bathEtaBos_detClkModeBos] at h
  by_contra hnot; exact h (ite_eq_right (fun hc => hnot hc.1))

/-- Helper: if `etaBos C α p ≠ 0` and `p = detBosMode k s`, then `k.val < s.val ∧ α = 2`. -/
lemma detBos_lt_of_etaBos_ne_zero {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {α : Fin 12} {k s : Fin n} (h : etaBos C α (detBosMode (L_circ := L_circ) k s) ≠ 0) :
    k.val < s.val ∧ α = 2 := by
  rw [etaBos_of_not_loc _ _ (fun β heq => by
    have h1 := (detBosMode_bounds (L_circ := L_circ) k s).2
    have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [heq] at h1; omega),
    bathEtaBos_detBosMode] at h
  by_contra hnot; exact h (ite_eq_right hnot)

/-- Helper: if `etaBos C α p ≠ 0` then `chanBos C p = α`. -/
lemma chanBos_eq_of_etaBos_ne_zero {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (hM : 0 < totalStepsBos n L_circ) {α : Fin 12} {p : Fin (modesBos n L_circ)}
    (h : etaBos C α p ≠ 0) : chanBos C p = α := by
  by_contra hne; exact h (etaBos_supp C hM α p hne)

/-- Helper: if `chanBos C p ∈ {4, 5, 10, 11}`, then `isClkModeBos p = true` (provided `p` is not `locModeBos` for `4, 5` —
    Wait: `locModeBos 4` and `locModeBos 5` ARE in channels `4, 5`, so we prove the converse:
    every clock mode has `chanBos ∈ {4, 5, 10, 11}`, and if `chanBos C p ∈ {0, 1, 2, 3, 6, 7, 8, 9}` then `isClkModeBos p = false`). -/
lemma isClkModeBos_false_of_chan_qubit {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {p : Fin (modesBos n L_circ)}
    (h : chanBos C p ≠ 4 ∧ chanBos C p ≠ 5 ∧ chanBos C p ≠ 10 ∧ chanBos C p ≠ 11) :
    isClkModeBos p = false := by
  rcases modeBos_cases p with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨r, rfl⟩ | ⟨k, s, rfl⟩ | ⟨α, rfl⟩
  · exact isClkModeBos_qModeBos _ _ _
  · exact isClkModeBos_detBosMode _ _
  · exfalso; rw [chanBos_mainClkModeBos] at h; split_ifs at h <;> simp at h
  · exfalso; rw [chanBos_detClkModeBos] at h; split_ifs at h <;> simp at h
  · exact isClkModeBos_locModeBos _

/-- Helper: for any non-clock mode `q` that is NOT `locModeBos`, `modeLinFormBos C q (locVarBos α) = 0`. -/
lemma modeLinFormBos_eq_zero_of_not_loc {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {q : Fin (modesBos n L_circ)} (hq : isClkModeBos q = false)
    (h0 : ∀ α : Fin 10, modeLinFormBos C q (locVarBos (n := n) (L_circ := L_circ) α) = 0) :
    ∀ α : Fin 10, q ≠ locModeBos α := by
  intro α heq; subst heq
  have h1 := h0 α
  rw [modeLinFormBos_locModeBos] at h1
  simp [unitVec] at h1

/-- Helper: `c_out` in `negClkForm` equations cannot be `locModeBos` when `c_in` is a clock mode
    and `q` is not `locModeBos` (evaluated at `locVarBos`). -/
lemma nonclk_not_loc_of_3w {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {c1 c2 q : Fin (modesBos n L_circ)} (hc1 : isClkModeBos c1 = true) (hc2 : isClkModeBos c2 = true)
    (h : ∀ i, negClkForm C c1 i - negClkForm C c2 i = modeLinFormBos C q i ∨
              negClkForm C c1 i - negClkForm C c2 i = -(modeLinFormBos C q i)) :
    ∀ α : Fin 10, q ≠ locModeBos α := by
  intro α hq; subst hq
  have hi := h (locVarBos (n := n) (L_circ := L_circ) α)
  rw [negClkForm_at_locVar C hc1 α, negClkForm_at_locVar C hc2 α, modeLinFormBos_locModeBos] at hi
  simp [unitVec] at hi

/-- **Helper 1 (Stage 1 & Stage 2 & Stage 3 3-wave creation resonance classification):**
    Whenever `c_in = clkOfBos r x` is a trajectory clock mode, `c_out` is an active clock mode
    in a DIFFERENT channel (`chanBos c_out ≠ chanBos c_in`, and if `c_in = mainClk 0` then `chanBos c_out = 5`),
    `q` is an active non-clock mode in channel `α_q ∈ {0, 2}`, and
    `∀ i, negClkForm C c_out i = negClkForm C c_in i + modeLinFormBos C q i`,
    then `(c_out, q)` is UNIQUELY determined as one of the exact intended 3-wave creation transitions! -/
lemma res3w_create_classify {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} {x : Fin n → Bool}
    {c_out q : Fin (modesBos n L_circ)} {α_out α_q : Fin 12}
    (hc_out : isClkModeBos c_out = true) (hq_nc : isClkModeBos q = false)
    (hη_out : etaBos V.circ α_out c_out ≠ 0) (hη_q : etaBos V.circ α_q q ≠ 0)
    (hαq : α_q = 0 ∨ α_q = 2)
    (hch_ne : chanBos V.circ c_out ≠ chanBos V.circ (clkOfBos r x))
    (h0_ch : r.val = 0 → α_out = 5)
    (hM_ch : clkOfBos r x = mainClkModeBos r → r.val = totalStepsBos n L_circ → α_out = 4)
    (hbal : ∀ i, negClkForm V.circ c_out i = negClkForm V.circ (clkOfBos r x) i + modeLinFormBos V.circ q i) :
    -- Case 1: Stage 1 forward (`r < n`, `mainClk r → mainClk (r + 1)`, `q = qModeBos r 0 false`)
    (∃ hr : r.val < n, c_out = mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ ∧
      q = qModeBos ⟨r.val, hr⟩ 0 false ∧ α_q = 0) ∨
    -- Case 2: Stage 2 → Stage 3 detour branch (`r = n + L_circ`, `mainClk (n + L_circ) → detClk 0 0`, `q = qModeBos 0 (f 0) false`)
    (r.val = n + L_circ ∧ c_out = detClkModeBos ⟨0, by have := V.hn_ge; omega⟩ ⟨0, by have := V.hn_ge; omega⟩ ∧
      q = qModeBos ⟨0, by have := V.hn_ge; omega⟩ (V.circ.genOf (Fin.last L_circ) ⟨0, by have := V.hn_ge; omega⟩) false ∧ α_q = 0) ∨
    -- Case 3: Stage 3 main backward (`r > n + L_circ`, on main track, `mainClk r → mainClk (r - 1)`, `q = qModeBos (m-1) (f (m-1)) false`)
    (∃ h3 : n + L_circ < r.val, clkOfBos r x = mainClkModeBos r ∧
      c_out = mainClkModeBos ⟨r.val - 1, by omega⟩ ∧
      q = qModeBos ⟨r.val - (n + L_circ) - 1, by have := r.isLt; unfold totalStepsBos at this; omega⟩
            (V.circ.genOf (Fin.last L_circ) ⟨r.val - (n + L_circ) - 1, by have := r.isLt; unfold totalStepsBos at this; omega⟩) false ∧
      α_q = 0) ∨
    -- Case 4: Stage 3 main → detour branch (`n + L_circ < r < M`, on main track, `mainClk r → detClk m m`, `q = qModeBos m (f m) false`)
    (∃ (_h3 : n + L_circ < r.val) (hm : r.val - (n + L_circ) < n), clkOfBos r x = mainClkModeBos r ∧
      c_out = detClkModeBos ⟨r.val - (n + L_circ), hm⟩ ⟨r.val - (n + L_circ), hm⟩ ∧
      q = qModeBos ⟨r.val - (n + L_circ), hm⟩ (V.circ.genOf (Fin.last L_circ) ⟨r.val - (n + L_circ), hm⟩) false ∧
      α_q = 0) ∨
    -- Case 5: Stage 3 detour forward (`detClk k s → detClk k (s + 1)`, `q = detBosMode k (s + 1)`)
    (∃ (k s : Fin n) (hs : s.val + 1 < n), clkOfBos r x = detClkModeBos k s ∧ k.val ≤ s.val ∧
      c_out = detClkModeBos k ⟨s.val + 1, hs⟩ ∧ q = detBosMode k ⟨s.val + 1, hs⟩ ∧ α_q = 2) := by
  have hn4 : 4 ≤ n := V.hn_ge
  have hM_pos : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; omega
  have hq_not_loc : ∀ α : Fin 10, q ≠ locModeBos α :=
    nonclk_not_loc_of_3w V.circ hc_out (isClkModeBos_clkOfBos r x) (fun i => Or.inl (by linarith [hbal i]))
  have hchan_out : chanBos V.circ c_out = α_out := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_out
  have hchan_q : chanBos V.circ q = α_q := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_q
  -- Helper: rail of qModeBos in channel 0 is false, and in channel 2 is false
  have hq_rail : ∀ (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool),
      q = qModeBos j m rail → rail = false ∧
      (α_q = 0 → V.circ.genBank j m = QBank.C) ∧
      (α_q = 2 → V.circ.genBank j m = QBank.D) := by
    intro j m rail hq; subst hq; rw [chanBos_qModeBos] at hchan_q
    rcases hαq with rfl | rfl <;>
      (cases hb : V.circ.genBank j m <;> cases rail <;> simp [bosBankOrb, hb] at hchan_q ⊢)
  -- Helper: sum of negClkForm increases by 1
  have hsum_bal : ∑ i, negClkForm V.circ c_out i = (∑ i, negClkForm V.circ (clkOfBos r x) i) + 1 := by
    simp_rw [hbal, Finset.sum_add_distrib, modeLinFormBos_nonclk_sum V.circ hq_nc]
  -- Case split on whether clkOfBos r x is mainClkModeBos r or detClkModeBos k s
  have hclk_cases : clkOfBos r x = mainClkModeBos r ∨
      ∃ (k s : Fin n), clkOfBos r x = detClkModeBos k s ∧ k.val ≤ s.val := by
    unfold clkOfBos
    split_ifs with h3
    · cases hf : firstOne x with
      | none => exact Or.inl rfl
      | some k =>
        dsimp only; split_ifs with hk
        · exact Or.inr ⟨k, ⟨r.val - (n + L_circ) - 1, by have := r.isLt; unfold totalStepsBos at this; omega⟩, rfl, by simp; omega⟩
        · exact Or.inl rfl
    · exact Or.inl rfl
  rcases hclk_cases with hmain | ⟨k, s, hdet, hks⟩
  · -- clkOfBos r x = mainClkModeBos r
    rw [hmain] at hbal hsum_bal hch_ne
    -- Case split on c_out: mainClkModeBos r' or detClkModeBos k' s'
    rcases modeBos_cases c_out with ⟨j, m, rail, rfl⟩ | ⟨k', s', rfl⟩ | ⟨r', rfl⟩ | ⟨k', s', rfl⟩ | ⟨α, rfl⟩
    · rw [isClkModeBos_qModeBos] at hc_out; cases hc_out
    · rw [isClkModeBos_detBosMode] at hc_out; cases hc_out
    · -- c_out = mainClkModeBos r', c_in = mainClkModeBos r
      -- q cannot be detBosMode (since mainClk has 0 at detVar)
      have hq_not_det : ∀ k' s', q ≠ detBosMode k' s' := fun k' s' hq => by
        subst hq
        have hi := hbal (detVarBos (L_circ := L_circ) k' s')
        rw [negClkForm_mainClk_detVar, negClkForm_mainClk_detVar, modeLinFormBos_detBosMode] at hi
        simp [unitVec] at hi
      -- So q = qModeBos jq mq railq
      obtain ⟨jq, mq, railq, rfl⟩ : ∃ jq mq railq, q = qModeBos jq mq railq := by
        rcases modeBos_cases q with ⟨a, b, c, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩
        · exact ⟨a, b, c, h⟩
        · exact absurd h (hq_not_det a b)
        · rw [h, isClkModeBos_mainClkModeBos] at hq_nc; cases hq_nc
        · rw [h, isClkModeBos_detClkModeBos] at hq_nc; cases hq_nc
        · exact absurd h (hq_not_loc a)
      obtain ⟨rfl, hbk0, hbk2⟩ := hq_rail jq mq railq rfl
      by_cases hr1 : r.val < n
      · -- Stage 1: r < n, weight r + 1 ≤ n
        rw [negClkForm_mainClk_sum V.circ r, ite_eq_left hr1] at hsum_bal
        -- Check r' cases
        by_cases hr'1 : r'.val < n
        · rw [negClkForm_mainClk_sum V.circ r', ite_eq_left hr'1] at hsum_bal
          have hr'_lt_M : r.val + 1 < totalStepsBos n L_circ + 1 := by unfold totalStepsBos; omega
          have hr'_eq : r' = ⟨r.val + 1, hr'_lt_M⟩ := Fin.ext (by simp; omega)
          have hjq : jq = ⟨r.val, hr1⟩ ∧ mq = 0 := by
            have hi := hbal (qVarBos ⟨r.val, hr1⟩ 0)
            rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
            rw [ite_eq_left hr'1, ite_eq_left hr1] at hi
            have hlt_r' : (⟨r.val, hr1⟩ : Fin n).val < r'.val := by rw [hr'_eq]; simp
            have hnot_r : ¬((⟨r.val, hr1⟩ : Fin n).val < r.val) := by simp
            simp only [hlt_r', hnot_r, false_and, and_self, ↓reduceIte] at hi
            have hu : unitVec (qVarBos jq mq) (qVarBos ⟨r.val, hr1⟩ 0) = 1 := by omega
            unfold unitVec at hu
            have heq : qVarBos ⟨r.val, hr1⟩ 0 = qVarBos jq mq := by
              by_contra hne; rw [ite_eq_right hne] at hu; omega
            have ⟨h1, h2⟩ := qVarBos_inj heq; exact ⟨h1.symm, h2.symm⟩
          rcases hjq with ⟨rfl, rfl⟩
          have hα0 : α_q = 0 := by
            rcases hαq with h0 | h2
            · exact h0
            · exfalso
              have hd := hbk2 h2
              have hc : V.circ.genBank ⟨r.val, hr1⟩ 0 = QBank.C := by
                have := V.circ.hgenBank_eq 0 ⟨r.val, hr1⟩
                have h0j : V.circ.genOf 0 ⟨r.val, hr1⟩ = 0 := Fin.ext (V.circ.hgen0 ⟨r.val, hr1⟩)
                rw [h0j, V.circ.hbank0, V.hinit_C] at this; exact this
              rw [hc] at hd; cases hd
          exact Or.inl ⟨hr1, congrArg mainClkModeBos hr'_eq, rfl, hα0⟩
        · by_cases hr'2 : r'.val ≤ n + L_circ
          · -- Stage 2 target: weight n forces r = n - 1
            rw [negClkForm_mainClk_sum V.circ r', ite_eq_right hr'1, ite_eq_left hr'2] at hsum_bal
            have hr_eq : r.val = n - 1 := by omega
            set t' : Fin (L_circ + 1) := ⟨r'.val - n, by omega⟩
            have ht'_le1 : t'.val ≤ 1 := by
              by_contra hge
              obtain ⟨j0, hj0_lt, hj0_ne⟩ := V.hinit_circ_sep t' (by omega)
              have hi := hbal (qVarBos j0 0)
              rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
              rw [ite_eq_right hr'1, dite_eq_left hr'2, ite_eq_left hr1] at hi
              have hne0 : (0 : Fin (L_circ + 1)) ≠ V.circ.genOf ⟨r'.val - n, by omega⟩ j0 :=
                fun h => hj0_ne (by change (V.circ.genOf ⟨r'.val - n, by omega⟩ j0).val = 0; rw [← h]; rfl)
              have hjlt : j0.val < r.val := by omega
              have hnn : 0 ≤ unitVec (qVarBos jq mq) (qVarBos j0 0) := by unfold unitVec; split_ifs <;> norm_num
              simp only [hne0, ↓reduceIte, hjlt, and_self] at hi; omega
            have ht'0 : t'.val = 0 := by
              by_contra hne
              have ht'1 : t'.val = 1 := by omega
              have hr'_val : r'.val = n + 1 := by dsimp [t'] at ht'1; omega
              have hneven := V.hn_even
              have hch1 : chanBos V.circ (mainClkModeBos r) = 5 := by
                rw [chanBos_mainClkModeBos]
                rw [ite_eq_right (by omega), ite_eq_right (by unfold totalStepsBos; omega), ite_eq_right (by omega)]
              have hch2 : chanBos V.circ (mainClkModeBos r') = 5 := by
                rw [chanBos_mainClkModeBos]
                rw [ite_eq_right (by omega), ite_eq_right (by unfold totalStepsBos; omega), ite_eq_right (by omega)]
              exact hch_ne (hch2.trans hch1.symm)
            have hr'_eq : r' = ⟨r.val + 1, by unfold totalStepsBos; omega⟩ := Fin.ext (by dsimp [t'] at ht'0; simp; omega)
            have hi := hbal (qVarBos ⟨r.val, hr1⟩ 0)
            rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
            rw [ite_eq_right hr'1, dite_eq_left hr'2, ite_eq_left hr1] at hi
            have ht'0_fin : (⟨r'.val - n, by omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by dsimp [t'] at ht'0; exact ht'0)
            have h0j : V.circ.genOf 0 ⟨r.val, hr1⟩ = 0 := Fin.ext (V.circ.hgen0 ⟨r.val, hr1⟩)
            rw [ht'0_fin, h0j] at hi
            simp only [↓reduceIte, lt_self_iff_false, false_and] at hi
            have hu : unitVec (qVarBos jq mq) (qVarBos ⟨r.val, hr1⟩ 0) = 1 := by omega
            unfold unitVec at hu
            have heq : qVarBos ⟨r.val, hr1⟩ 0 = qVarBos jq mq := by
              by_contra hne; rw [ite_eq_right hne] at hu; omega
            obtain ⟨h1, h2⟩ := qVarBos_inj heq
            have hα0 : α_q = 0 := by
              rcases hαq with h0 | h2'
              · exact h0
              · exfalso; have hd := hbk2 h2'
                rw [← h1, ← h2] at hd
                have hc : V.circ.genBank ⟨r.val, hr1⟩ 0 = QBank.C := by
                  have := V.circ.hgenBank_eq 0 ⟨r.val, hr1⟩
                  rw [h0j, V.circ.hbank0, V.hinit_C] at this; exact this
                rw [hc] at hd; cases hd
            exact Or.inl ⟨hr1, congrArg mainClkModeBos hr'_eq, by rw [← h1, ← h2], hα0⟩
          · -- Stage 3 target from Stage 1: impossible!
            exfalso
            by_cases hr0 : r.val = 0
            · -- r = 0 → α_out = 5, but weight r' = M - 1 is EVEN (chan 4)!
              rw [negClkForm_mainClk_sum V.circ r', ite_eq_right hr'1, ite_eq_right hr'2] at hsum_bal
              have hr'_val : r'.val = totalStepsBos n L_circ - 1 := by have := r'.isLt; omega
              have hα5 : α_out = 5 := h0_ch hr0
              rw [chanBos_mainClkModeBos] at hchan_out
              have hneven := V.hn_even; have hLodd := V.hL_odd
              have hpar : r'.val % 2 = 0 := by unfold totalStepsBos at hr'_val; omega
              rw [ite_eq_right (by unfold totalStepsBos at hr'_val; omega),
                  ite_eq_right (by omega), ite_eq_left hpar] at hchan_out
              rw [hα5] at hchan_out; exact absurd hchan_out (by decide)
            · -- r > 0: qVar 0 0 has coeff 1 in c_in, 0 in c_out!
              have hi := hbal (qVarBos ⟨0, by omega⟩ 0)
              rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
              rw [ite_eq_right hr'1, dite_eq_right hr'2, ite_eq_left hr1] at hi
              have hf0 : (0 : Fin (L_circ + 1)) ≠ V.circ.genOf (Fin.last L_circ) ⟨0, by omega⟩ := by
                have := V.hfin_pos ⟨0, by omega⟩; intro h; rw [← h] at this; simp at this
              have h0lt : (⟨0, by omega⟩ : Fin n).val < r.val := by change 0 < r.val; omega
              have hnn : 0 ≤ unitVec (qVarBos jq mq) (qVarBos ⟨0, by omega⟩ 0) := by unfold unitVec; split_ifs <;> norm_num
              simp only [hf0, and_false, ↓reduceIte, h0lt, and_self] at hi
              omega
      · by_cases hr2 : r.val ≤ n + L_circ
        · -- Stage 2: weight is n, so c_out has weight n + 1, impossible for mainClk!
          exfalso
          rw [negClkForm_mainClk_sum V.circ r, ite_eq_right hr1, ite_eq_left hr2] at hsum_bal
          rw [negClkForm_mainClk_sum V.circ r'] at hsum_bal
          have := r'.isLt; unfold totalStepsBos at hsum_bal this
          split_ifs at hsum_bal <;> omega
        · -- Stage 3 Main: r > n + L_circ
          have h3 : n + L_circ < r.val := by omega
          rw [negClkForm_mainClk_sum V.circ r, ite_eq_right hr1, ite_eq_right hr2] at hsum_bal
          set m := r.val - (n + L_circ)
          have hm_pos : 1 ≤ m := by omega
          have hm_le : m ≤ n := by have := r.isLt; unfold totalStepsBos at this; omega
          by_cases hr'1 : r'.val < n
          · exfalso
            by_cases hm_eq_n : m = n
            · -- r = M → α_out = 4, weight 1 forces r' = 1 (ODD, chan 5 ≠ 4!)
              rw [negClkForm_mainClk_sum V.circ r', ite_eq_left hr'1] at hsum_bal
              have hr_M : r.val = totalStepsBos n L_circ := by unfold totalStepsBos; omega
              have hr'_1 : r'.val = 1 := by omega
              have hα4 : α_out = 4 := hM_ch hmain hr_M
              rw [chanBos_mainClkModeBos, ite_eq_right (by omega),
                  ite_eq_right (by unfold totalStepsBos; omega), ite_eq_right (by omega)] at hchan_out
              rw [hα4] at hchan_out; exact absurd hchan_out (by decide)
            · -- m < n: qVar (n - 1) (f (n - 1)) has coeff 1 in c_in, 0 in c_out!
              let jlast : Fin n := ⟨n - 1, by omega⟩
              have hi := hbal (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast))
              rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
              rw [ite_eq_left hr'1, ite_eq_right hr1, dite_eq_right hr2] at hi
              have hfne : V.circ.genOf (Fin.last L_circ) jlast ≠ 0 := by
                have := V.hfin_pos jlast; intro h; rw [h] at this; simp at this
              have hnn : 0 ≤ unitVec (qVarBos jq mq) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) := by
                unfold unitVec; split_ifs <;> norm_num
              have hml : r.val - (n + L_circ) ≤ jlast.val := by dsimp [jlast]; omega
              simp only [hfne, and_false, ↓reduceIte, hml, and_self] at hi; omega
          · by_cases hr'2 : r'.val ≤ n + L_circ
            · -- Target is Stage 2: weight n forces m = 1, r' = n + L_circ
              rw [negClkForm_mainClk_sum V.circ r', ite_eq_right hr'1, ite_eq_left hr'2] at hsum_bal
              have hm1 : m = 1 := by unfold totalStepsBos at hsum_bal; omega
              set t' : Fin (L_circ + 1) := ⟨r'.val - n, by omega⟩
              have ht'_ge : L_circ - 1 ≤ t'.val := by
                by_contra hlt
                obtain ⟨j0, hj0_pos, hj0_ne⟩ := V.hcirc_uninit_sep t' (by omega)
                have hi := hbal (qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0))
                rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
                rw [ite_eq_right hr'1, dite_eq_left hr'2, ite_eq_right hr1, dite_eq_right hr2] at hi
                have hnn : 0 ≤ unitVec (qVarBos jq mq) (qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0)) := by
                  unfold unitVec; split_ifs <;> norm_num
                have hm_j0 : r.val - (n + L_circ) ≤ j0.val := by omega
                have hj0_ne' : V.circ.genOf (Fin.last L_circ) j0 ≠ V.circ.genOf ⟨r'.val - n, by omega⟩ j0 := hj0_ne.symm
                simp only [hj0_ne', ↓reduceIte, hm_j0, and_self] at hi; omega
              have ht'_L : t'.val = L_circ := by
                by_contra hne
                have ht'_prev : t'.val = L_circ - 1 := by omega
                have hneven := V.hn_even; have hLodd := V.hL_odd
                have hch1 : chanBos V.circ (mainClkModeBos r) = 4 := by
                  rw [chanBos_mainClkModeBos, ite_eq_right (by omega),
                      ite_eq_right (by unfold totalStepsBos; omega), ite_eq_left (by omega)]
                have hch2 : chanBos V.circ (mainClkModeBos r') = 4 := by
                  rw [chanBos_mainClkModeBos, ite_eq_right (by omega),
                      ite_eq_right (by unfold totalStepsBos; omega), ite_eq_left (by dsimp [t'] at ht'_prev; omega)]
                exact hch_ne (hch2.trans hch1.symm)
              have hr'_eq : r' = ⟨r.val - 1, by omega⟩ := Fin.ext (by dsimp [t'] at ht'_L; simp; omega)
              let j0 : Fin n := ⟨r.val - (n + L_circ) - 1, by omega⟩
              have hi := hbal (qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0))
              rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
              rw [ite_eq_right hr'1, dite_eq_left hr'2, ite_eq_right hr1, dite_eq_right hr2] at hi
              have ht'_fin : (⟨r'.val - n, by omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ :=
                Fin.ext (by dsimp [t'] at ht'_L; simp [ht'_L])
              have hnotm : ¬(r.val - (n + L_circ) ≤ j0.val) := by dsimp [j0]; omega
              rw [ht'_fin] at hi; simp only [↓reduceIte, hnotm, false_and] at hi
              have hu : unitVec (qVarBos jq mq) (qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0)) = 1 := by omega
              unfold unitVec at hu
              have heq : qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0) = qVarBos jq mq := by
                by_contra hne; rw [ite_eq_right hne] at hu; omega
              obtain ⟨h1, h2⟩ := qVarBos_inj heq
              have hα0 : α_q = 0 := by
                rcases hαq with h0 | h2'
                · exact h0
                · exfalso; have hd := hbk2 h2'; rw [← h1, ← h2] at hd
                  have hc : V.circ.genBank j0 (V.circ.genOf (Fin.last L_circ) j0) = QBank.C := by
                    rw [V.circ.hgenBank_eq, V.hfin_C]
                  rw [hc] at hd; cases hd
              exact Or.inr (Or.inr (Or.inl ⟨h3, hmain, congrArg mainClkModeBos hr'_eq, by rw [← h1, ← h2], hα0⟩))
            · -- Target is Stage 3 Main: weight forces r' = r - 1
              rw [negClkForm_mainClk_sum V.circ r', ite_eq_right hr'1, ite_eq_right hr'2] at hsum_bal
              have hr'_eq : r' = ⟨r.val - 1, by omega⟩ := Fin.ext (by have := r.isLt; have := r'.isLt; simp; omega)
              let j0 : Fin n := ⟨r.val - (n + L_circ) - 1, by omega⟩
              have hi := hbal (qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0))
              rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
              rw [ite_eq_right hr'1, dite_eq_right hr'2, ite_eq_right hr1, dite_eq_right hr2] at hi
              have hnotm : ¬(r.val - (n + L_circ) ≤ j0.val) := by dsimp [j0]; omega
              have hge_m' : r'.val - (n + L_circ) ≤ j0.val := by rw [hr'_eq]; dsimp [j0]; simp; omega
              simp only [hge_m', hnotm, and_self, false_and, ↓reduceIte] at hi
              have hu : unitVec (qVarBos jq mq) (qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0)) = 1 := by omega
              unfold unitVec at hu
              have heq : qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0) = qVarBos jq mq := by
                by_contra hne; rw [ite_eq_right hne] at hu; omega
              obtain ⟨h1, h2⟩ := qVarBos_inj heq
              have hα0 : α_q = 0 := by
                rcases hαq with h0 | h2'
                · exact h0
                · exfalso; have hd := hbk2 h2'; rw [← h1, ← h2] at hd
                  have hc : V.circ.genBank j0 (V.circ.genOf (Fin.last L_circ) j0) = QBank.C := by
                    rw [V.circ.hgenBank_eq, V.hfin_C]
                  rw [hc] at hd; cases hd
              exact Or.inr (Or.inr (Or.inl ⟨h3, hmain, congrArg mainClkModeBos hr'_eq, by rw [← h1, ← h2], hα0⟩))
    · -- c_out = detClkModeBos k' s', c_in = mainClkModeBos r
      have hk's' : k'.val ≤ s'.val := detClk_le_of_etaBos_ne_zero V.circ hη_out
      -- At qVar k' (f k'): detClk has 2, mainClk has ≤ 1, modeLinFormBos q has ≤ 1 → BOTH = 1!
      have hi2 := hbal (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))
      rw [negClkForm_detClk_at_qVar V.circ hk's'] at hi2
      simp only [and_self, ↓reduceIte] at hi2
      have hmle := (negClkForm_mainClk_le_one V.circ r (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))).2
      have hqle : modeLinFormBos V.circ q (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) ≤ 1 := by
        rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
        · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
        · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
        · rw [isClkModeBos_mainClkModeBos] at hq_nc; cases hq_nc
        · rw [isClkModeBos_detClkModeBos] at hq_nc; cases hq_nc
        · exact absurd rfl (hq_not_loc a)
      have hcin_1 : negClkForm V.circ (mainClkModeBos r) (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) = 1 := by omega
      have hq_1 : modeLinFormBos V.circ q (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) = 1 := by omega
      -- Therefore q = qModeBos k' (f k') railq (with railq = false and α_q = 0)!
      have hq_eq : q = qModeBos k' (V.circ.genOf (Fin.last L_circ) k') false ∧ α_q = 0 := by
        rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
        · rw [modeLinFormBos_qModeBos] at hq_1
          unfold unitVec at hq_1
          have heq : qVarBos k' (V.circ.genOf (Fin.last L_circ) k') = qVarBos a b := by
            by_contra hne; rw [ite_eq_right hne] at hq_1; omega
          obtain ⟨h1, h2⟩ := qVarBos_inj heq
          obtain ⟨rfl, _, hbk2⟩ := hq_rail a b c rfl
          have hα0 : α_q = 0 := by
            rcases hαq with h0 | h2'
            · exact h0
            · exfalso; have hd := hbk2 h2'; rw [← h1, ← h2, V.circ.hgenBank_eq, V.hfin_C] at hd; cases hd
          exact ⟨by rw [← h1, ← h2], hα0⟩
        · rw [modeLinFormBos_detBosMode, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm] at hq_1; omega
        · rw [isClkModeBos_mainClkModeBos] at hq_nc; cases hq_nc
        · rw [isClkModeBos_detClkModeBos] at hq_nc; cases hq_nc
        · exact absurd rfl (hq_not_loc a)
      -- Also s' = k' (no detVar in mainClk or qModeBos!)
      have hs'_eq : s' = k' := by
        by_contra hne
        have hlt : k'.val < s'.val := by omega
        have hi := hbal (detVarBos (L_circ := L_circ) k' s')
        rw [negClkForm_detClk_at_detVar V.circ hk's', negClkForm_mainClk_detVar, hq_eq.1,
            modeLinFormBos_qModeBos, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)] at hi
        simp [hlt] at hi
      rw [hs'_eq] at hbal hsum_bal hk's' hch_ne hη_out hc_out hchan_out ⊢
      -- Now r cannot be Stage 1 (since f k' ≥ 1 ≠ 0, contradicting hcin_1!)
      by_cases hr1 : r.val < n
      · exfalso; rw [negClkForm_mainClk_at_qVar, ite_eq_left hr1] at hcin_1
        have hfne : V.circ.genOf (Fin.last L_circ) k' ≠ 0 := by
          have := V.hfin_pos k'; intro h; rw [h] at this; simp at this
        simp [hfne] at hcin_1
      · by_cases hr2 : r.val ≤ n + L_circ
        · -- Stage 2: weight n + 1 = n + 1 - k' forces k' = 0, and every j has genOf t j = f j → t = L_circ!
          rw [negClkForm_detClk_sum V.circ hk's', negClkForm_mainClk_sum V.circ r, ite_eq_right hr1, ite_eq_left hr2] at hsum_bal
          have hk'0 : k' = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
          rw [hk'0] at hbal hq_eq ⊢
          set t : Fin (L_circ + 1) := ⟨r.val - n, by omega⟩
          have ht_L : t.val = L_circ := by
            by_contra hne
            have hlt : t.val < L_circ := by omega
            let jlast : Fin n := ⟨n - 1, by omega⟩
            have hne_last := V.hlast_adv t hlt
            have hi := hbal (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast))
            rw [negClkForm_detClk_at_qVar V.circ le_rfl, negClkForm_mainClk_at_qVar,
                ite_eq_right hr1, dite_eq_left hr2, hq_eq.1, modeLinFormBos_qModeBos] at hi
            have hne_0 : jlast ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [jlast] at this; omega
            have hgt_0 : (⟨0, by omega⟩ : Fin n).val < jlast.val := by simp [jlast]; omega
            have hq_0 : unitVec (qVarBos ⟨0, by omega⟩ (V.circ.genOf (Fin.last L_circ) ⟨0, by omega⟩))
                (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
              unitVec_ne_zero' (fun h => hne_0 (qVarBos_inj h).1.symm)
            rw [hq_0] at hi
            have hne_last' : V.circ.genOf (Fin.last L_circ) jlast ≠ V.circ.genOf ⟨r.val - n, by omega⟩ jlast := hne_last.symm
            simp only [hne_0, false_and, ↓reduceIte, hgt_0, and_self, hne_last'] at hi
            omega
          exact Or.inr (Or.inl ⟨by dsimp [t] at ht_L; omega, rfl, hq_eq.1, hq_eq.2⟩)
        · -- Stage 3 Main: weight n + 1 - k' = M - r + 1 = n - m + 1 forces k' = m!
          have h3 : n + L_circ < r.val := by omega
          rw [negClkForm_detClk_sum V.circ hk's', negClkForm_mainClk_sum V.circ r, ite_eq_right hr1, ite_eq_right hr2] at hsum_bal
          have hm_lt : r.val - (n + L_circ) < n := by unfold totalStepsBos at hsum_bal; omega
          have hk'_eq : k' = ⟨r.val - (n + L_circ), hm_lt⟩ := Fin.ext (by unfold totalStepsBos at hsum_bal; simp; omega)
          rw [hk'_eq] at hq_eq ⊢
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hm_lt, hmain, rfl, hq_eq.1, hq_eq.2⟩)))
    · rw [isClkModeBos_locModeBos] at hc_out; cases hc_out
  · -- clkOfBos r x = detClkModeBos k s (k ≤ s)
    rw [hdet] at hbal hsum_bal hch_ne
    -- At qVar k (f k): negClkForm c_out ≥ 2, so c_out MUST be detClkModeBos k s' (k ≤ s')!
    have hge2 : 2 ≤ negClkForm V.circ c_out (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) := by
      have hi := hbal (qVarBos k (V.circ.genOf (Fin.last L_circ) k))
      rw [negClkForm_detClk_at_qVar V.circ hks] at hi
      have hnn : 0 ≤ modeLinFormBos V.circ q (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) := by
        rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
        · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
        · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
        · rw [isClkModeBos_mainClkModeBos] at hq_nc; cases hq_nc
        · rw [isClkModeBos_detClkModeBos] at hq_nc; cases hq_nc
        · exact absurd rfl (hq_not_loc a)
      simp only [and_self, ↓reduceIte] at hi; omega
    rcases modeBos_cases c_out with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨r', rfl⟩ | ⟨k', s', rfl⟩ | ⟨α, rfl⟩
    · rw [isClkModeBos_qModeBos] at hc_out; cases hc_out
    · rw [isClkModeBos_detBosMode] at hc_out; cases hc_out
    · exfalso; linarith [(negClkForm_mainClk_le_one V.circ r' (qVarBos k (V.circ.genOf (Fin.last L_circ) k))).2]
    · have hk's' : k'.val ≤ s'.val := detClk_le_of_etaBos_ne_zero V.circ hη_out
      have hk'_eq : k' = k := by
        rw [negClkForm_detClk_at_qVar V.circ hk's'] at hge2
        by_contra hne
        have hne' : k ≠ k' := Ne.symm hne
        simp only [hne', false_and, ↓reduceIte] at hge2
        split_ifs at hge2 <;> omega
      rw [hk'_eq] at hbal hsum_bal hk's' hch_ne hη_out hc_out hchan_out ⊢
      rw [negClkForm_detClk_sum V.circ hk's', negClkForm_detClk_sum V.circ hks] at hsum_bal
      have hs_lt : s.val + 1 < n := by have := s'.isLt; omega
      have hs'_eq : s' = ⟨s.val + 1, hs_lt⟩ := Fin.ext (by simp; omega)
      rw [hs'_eq] at hbal hk's' ⊢
      have hi := hbal (detVarBos (L_circ := L_circ) k ⟨s.val + 1, hs_lt⟩)
      rw [negClkForm_detClk_at_detVar V.circ hk's', negClkForm_detClk_at_detVar V.circ hks] at hi
      simp only [show k.val < (⟨s.val + 1, hs_lt⟩ : Fin n).val by simp; omega,
        show (⟨s.val + 1, hs_lt⟩ : Fin n).val ≤ (⟨s.val + 1, hs_lt⟩ : Fin n).val from le_rfl,
        show ¬((⟨s.val + 1, hs_lt⟩ : Fin n).val ≤ s.val) by simp, and_self, and_false, ↓reduceIte] at hi
      have hq_1 : modeLinFormBos V.circ q (detVarBos (L_circ := L_circ) k ⟨s.val + 1, hs_lt⟩) = 1 := by omega
      rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
      · rw [modeLinFormBos_qModeBos, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)] at hq_1; omega
      · rw [modeLinFormBos_detBosMode] at hq_1
        unfold unitVec at hq_1
        have heq : detVarBos (L_circ := L_circ) k ⟨s.val + 1, hs_lt⟩ = detVarBos (L_circ := L_circ) a b := by
          by_contra hne; rw [ite_eq_right hne] at hq_1; omega
        obtain ⟨h1, h2⟩ := detVarBos_inj heq
        have hα2 := (detBos_lt_of_etaBos_ne_zero V.circ hη_q).2
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, s, hs_lt, hdet, hks, rfl, by rw [← h1, ← h2], hα2⟩)))
      · rw [isClkModeBos_mainClkModeBos] at hq_nc; cases hq_nc
      · rw [isClkModeBos_detClkModeBos] at hq_nc; cases hq_nc
      · exact absurd rfl (hq_not_loc a)
    · rw [isClkModeBos_locModeBos] at hc_out; cases hc_out

/-- **Helper 2 (3-wave annihilation resonance classification):**
    Whenever `c_in = clkOfBos r x`, `c_out` is an active clock mode in a different channel
    (with `r = 1 → α_out ≠ 11` and `r = M - 1 → α_out ≠ 10`), `q` is an OCCUPIED non-clock mode
    in `encBos V.circ r x` with channel `α_q ∈ {0, 2}`, and
    `∀ i, negClkForm C c_out i + modeLinFormBos C q i = negClkForm C c_in i`,
    then `(c_out, q)` is UNIQUELY determined as one of the exact intended 3-wave annihilation transitions! -/
lemma res3w_annih_classify {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} {x : Fin n → Bool}
    {c_out q : Fin (modesBos n L_circ)} {α_out α_q : Fin 12}
    (hc_out : isClkModeBos c_out = true) (hq_nc : isClkModeBos q = false)
    (hη_out : etaBos V.circ α_out c_out ≠ 0) (hη_q : etaBos V.circ α_q q ≠ 0)
    (hαq : α_q = 0 ∨ α_q = 2)
    (hq_occ : encBos V.circ r x q = true)
    (hch_ne : chanBos V.circ c_out ≠ chanBos V.circ (clkOfBos r x))
    (h1_not11 : r.val = 1 → α_out ≠ 11)
    (hMm1_not10 : r.val = totalStepsBos n L_circ - 1 → α_out ≠ 10)
    (hbal : ∀ i, negClkForm V.circ c_out i + modeLinFormBos V.circ q i = negClkForm V.circ (clkOfBos r x) i) :
    -- Case 1: Stage 1 backward (`0 < r < n`, `mainClk r → mainClk (r - 1)`, `q = qModeBos (r-1) 0 false`)
    (∃ (h0 : 0 < r.val) (hr : r.val < n), c_out = mainClkModeBos ⟨r.val - 1, by omega⟩ ∧
      q = qModeBos ⟨r.val - 1, by omega⟩ 0 false ∧ α_q = 0) ∨
    -- Case 2: Stage 2 → Stage 1 backward (`r = n`, `mainClk n → mainClk (n-1)`, `q = qModeBos (n-1) 0 false`)
    (r.val = n ∧ c_out = mainClkModeBos ⟨n - 1, by unfold totalStepsBos; omega⟩ ∧
      q = qModeBos ⟨n - 1, by have := V.hn_ge; omega⟩ 0 false ∧ α_q = 0) ∨
    -- Case 3: Stage 2 → Stage 3 forward (`r = n + L_circ`, `mainClk (n + L_circ) → mainClk (n + L_circ + 1)`, `q = qModeBos 0 (f 0) false`)
    (r.val = n + L_circ ∧ c_out = mainClkModeBos ⟨n + L_circ + 1, by unfold totalStepsBos; have := V.hn_ge; omega⟩ ∧
      q = qModeBos ⟨0, by have := V.hn_ge; omega⟩ (V.circ.genOf (Fin.last L_circ) ⟨0, by have := V.hn_ge; omega⟩) false ∧ α_q = 0) ∨
    -- Case 4: Stage 3 main forward (`n + L_circ < r < M`, on main track, `mainClk r → mainClk (r + 1)`, `q = qModeBos m (f m) false`)
    (∃ (_h3 : n + L_circ < r.val) (hm : r.val - (n + L_circ) < n), clkOfBos r x = mainClkModeBos r ∧
      c_out = mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ ∧
      q = qModeBos ⟨r.val - (n + L_circ), hm⟩ (V.circ.genOf (Fin.last L_circ) ⟨r.val - (n + L_circ), hm⟩) false ∧
      α_q = 0) ∨
    -- Case 5: Stage 3 detour → main backward (`detClk k k → mainClk (n + L_circ + k)`, `q = qModeBos k (f k) false`)
    (∃ k : Fin n, clkOfBos r x = detClkModeBos k k ∧
      c_out = mainClkModeBos ⟨n + L_circ + k.val, by unfold totalStepsBos; omega⟩ ∧
      q = qModeBos k (V.circ.genOf (Fin.last L_circ) k) false ∧ α_q = 0) ∨
    -- Case 6: Stage 3 detour backward (`detClk k s → detClk k (s - 1)`, `k < s`, `q = detBosMode k s`)
    (∃ (k s : Fin n), k.val < s.val ∧ clkOfBos r x = detClkModeBos k s ∧
      c_out = detClkModeBos k ⟨s.val - 1, by omega⟩ ∧ q = detBosMode k s ∧ α_q = 2) := by
  have hn4 : 4 ≤ n := V.hn_ge
  have hM_pos : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; omega
  have hchan_out : chanBos V.circ c_out = α_out := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_out
  have hchan_q : chanBos V.circ q = α_q := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_q
  have hq_not_loc : ∀ α : Fin 10, q ≠ locModeBos α := fun α heq => by
    rw [heq, encBos_loc_false] at hq_occ; cases hq_occ
  have hsum_bal : (∑ i, negClkForm V.circ c_out i) + 1 = ∑ i, negClkForm V.circ (clkOfBos r x) i := by
    have h := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hbal i)
    rw [Finset.sum_add_distrib, modeLinFormBos_nonclk_sum V.circ hq_nc] at h; exact h
  have hq_rail : ∀ (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool),
      q = qModeBos j m rail → rail = false ∧
      (α_q = 0 → V.circ.genBank j m = QBank.C) ∧
      (α_q = 2 → V.circ.genBank j m = QBank.D) := by
    intro j m rail hq; subst hq; rw [chanBos_qModeBos] at hchan_q
    rcases hαq with rfl | rfl <;>
      (cases hb : V.circ.genBank j m <;> cases rail <;> simp [bosBankOrb, hb] at hchan_q ⊢)
  have hclk_cases : clkOfBos r x = mainClkModeBos r ∨
      ∃ (k s : Fin n), clkOfBos r x = detClkModeBos k s ∧ k.val ≤ s.val := by
    unfold clkOfBos
    split_ifs with h3
    · cases hf : firstOne x with
      | none => exact Or.inl rfl
      | some k =>
        dsimp only; split_ifs with hk
        · exact Or.inr ⟨k, ⟨r.val - (n + L_circ) - 1, by have := r.isLt; unfold totalStepsBos at this; omega⟩, rfl, by simp; omega⟩
        · exact Or.inl rfl
    · exact Or.inl rfl
  rcases hclk_cases with hmain | ⟨k, s, hdet, hks⟩
  · -- clkOfBos r x = mainClkModeBos r
    rw [hmain] at hbal hsum_bal hch_ne
    -- c_out cannot be detClkModeBos (since detClk has coeff 2, while mainClk has ≤ 1 and modeLinFormBos q ≥ 0)
    have hq_nn : ∀ i, 0 ≤ modeLinFormBos V.circ q i := fun i => by
      rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
      · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
      · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
      · rw [isClkModeBos_mainClkModeBos] at hq_nc; cases hq_nc
      · rw [isClkModeBos_detClkModeBos] at hq_nc; cases hq_nc
      · exact absurd rfl (hq_not_loc a)
    obtain ⟨r', rfl⟩ : ∃ r', c_out = mainClkModeBos r' := by
      rcases modeBos_cases c_out with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨r', rfl⟩ | ⟨k', s', rfl⟩ | ⟨α, rfl⟩
      · rw [isClkModeBos_qModeBos] at hc_out; cases hc_out
      · rw [isClkModeBos_detBosMode] at hc_out; cases hc_out
      · exact ⟨r', rfl⟩
      · exfalso
        have hk's' : k'.val ≤ s'.val := detClk_le_of_etaBos_ne_zero V.circ hη_out
        have hi := hbal (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))
        rw [negClkForm_detClk_at_qVar V.circ hk's'] at hi
        have hle1 := (negClkForm_mainClk_le_one V.circ r (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))).2
        have hnn := hq_nn (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))
        simp only [and_self, ↓reduceIte] at hi; omega
      · rw [isClkModeBos_locModeBos] at hc_out; cases hc_out
    -- Also q is not detBosMode (since mainClk has 0 at detVar)
    have hq_not_det : ∀ k' s', q ≠ detBosMode k' s' := fun k' s' hq => by
      subst hq
      have hi := hbal (detVarBos (L_circ := L_circ) k' s')
      rw [negClkForm_mainClk_detVar, negClkForm_mainClk_detVar, modeLinFormBos_detBosMode] at hi
      simp [unitVec] at hi
    obtain ⟨jq, mq, railq, rfl⟩ : ∃ jq mq railq, q = qModeBos jq mq railq := by
      rcases modeBos_cases q with ⟨a, b, c, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩
      · exact ⟨a, b, c, h⟩
      · exact absurd h (hq_not_det a b)
      · rw [h, isClkModeBos_mainClkModeBos] at hq_nc; cases hq_nc
      · rw [h, isClkModeBos_detClkModeBos] at hq_nc; cases hq_nc
      · exact absurd h (hq_not_loc a)
    obtain ⟨rfl, _, hbk2⟩ := hq_rail jq mq railq rfl
    by_cases hr1 : r.val < n
    · -- Stage 1: r < n (and 0 < r since sum ≥ 1)
      rw [negClkForm_mainClk_sum V.circ r, ite_eq_left hr1] at hsum_bal
      have h0 : 0 < r.val := by
        have hnn : 0 ≤ ∑ i, negClkForm V.circ (mainClkModeBos r') i :=
          Finset.sum_nonneg fun i _ => (negClkForm_mainClk_le_one V.circ r' i).1
        omega
      -- r' has weight r - 1 < n - 1, so r' cannot be Stage 2
      by_cases hr'1 : r'.val < n
      · rw [negClkForm_mainClk_sum V.circ r', ite_eq_left hr'1] at hsum_bal
        have hr'_eq : r' = ⟨r.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        have hr'_val : r'.val = r.val - 1 := by omega
        have hi := hbal (qVarBos ⟨r.val - 1, by omega⟩ 0)
        rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
        rw [ite_eq_left hr'1, ite_eq_left hr1] at hi
        have hnot_r' : ¬((⟨r.val - 1, by omega⟩ : Fin n).val < r'.val) := by change ¬(r.val - 1 < r'.val); omega
        have hlt_r : (⟨r.val - 1, by omega⟩ : Fin n).val < r.val := by change r.val - 1 < r.val; omega
        simp only [hnot_r', false_and, hlt_r, and_self, ↓reduceIte] at hi
        have hu : unitVec (qVarBos jq mq) (qVarBos ⟨r.val - 1, by omega⟩ 0) = 1 := by omega
        unfold unitVec at hu
        have heq : qVarBos ⟨r.val - 1, by omega⟩ 0 = qVarBos jq mq := by
          by_contra hne; rw [ite_eq_right hne] at hu; omega
        obtain ⟨h1, h2⟩ := qVarBos_inj heq
        have hα0 : α_q = 0 := by
          rcases hαq with h0' | h2'
          · exact h0'
          · exfalso; have hd := hbk2 h2'; rw [← h1, ← h2] at hd
            have hc : V.circ.genBank ⟨r.val - 1, by omega⟩ 0 = QBank.C := by
              have := V.circ.hgenBank_eq 0 ⟨r.val - 1, by omega⟩
              have h0j : V.circ.genOf 0 ⟨r.val - 1, by omega⟩ = 0 := Fin.ext (V.circ.hgen0 ⟨r.val - 1, by omega⟩)
              rw [h0j, V.circ.hbank0, V.hinit_C] at this; exact this
            rw [hc] at hd; cases hd
        exact Or.inl ⟨h0, hr1, congrArg mainClkModeBos hr'_eq, by rw [← h1, ← h2], hα0⟩
      · exfalso
        by_cases hr'2 : r'.val ≤ n + L_circ
        · rw [negClkForm_mainClk_sum V.circ r', ite_eq_right hr'1, ite_eq_left hr'2] at hsum_bal; omega
        · -- Stage 3 target from Stage 1: only possible if weight = 0 (r = 1, r' = M) → α_out = 11, ruled out by h1_not11!
          rw [negClkForm_mainClk_sum V.circ r', ite_eq_right hr'1, ite_eq_right hr'2] at hsum_bal
          by_cases hr_eq1 : r.val = 1
          · have hr'_M : r' = Fin.last (totalStepsBos n L_circ) := Fin.ext (by have := r'.isLt; simp; omega)
            simp only [hr'_M, chanBos_mainClkModeBos, Fin.val_last, Nat.ne_of_gt hM_pos, ↓reduceIte] at hchan_out
            exact h1_not11 hr_eq1 hchan_out.symm
          · -- r' < M, so M - r' ≥ 1, hence qVar (n - 1) (f (n - 1)) has coeff 1 in c_out, 0 in c_in!
            let jlast : Fin n := ⟨n - 1, by omega⟩
            have hi := hbal (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast))
            rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
            rw [ite_eq_right hr'1, dite_eq_right hr'2, ite_eq_left hr1] at hi
            have hfne : V.circ.genOf (Fin.last L_circ) jlast ≠ 0 := by
              have := V.hfin_pos jlast; intro h; rw [h] at this; simp at this
            have hle_j : r'.val - (n + L_circ) ≤ jlast.val := by
              dsimp [jlast]; unfold totalStepsBos at hsum_bal; omega
            have hnn : 0 ≤ unitVec (qVarBos jq mq) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) := by
              unfold unitVec; split_ifs <;> norm_num
            simp only [hle_j, and_self, hfne, and_false, ↓reduceIte] at hi; omega
    · by_cases hr2 : r.val ≤ n + L_circ
      · -- Stage 2: weight n, so c_out has weight n - 1 → either r' = n - 1 (Stage 1) or r' = n + L_circ + 1 (Stage 3)!
        rw [negClkForm_mainClk_sum V.circ r, ite_eq_right hr1, ite_eq_left hr2] at hsum_bal
        set t : Fin (L_circ + 1) := ⟨r.val - n, by omega⟩
        by_cases hr'1 : r'.val < n
        · rw [negClkForm_mainClk_sum V.circ r', ite_eq_left hr'1] at hsum_bal
          have hr'_eq : r' = ⟨n - 1, by unfold totalStepsBos; omega⟩ := Fin.ext (by simp; omega)
          have ht_le1 : t.val ≤ 1 := by
            by_contra hge
            obtain ⟨j0, hj0_lt, hj0_ne⟩ := V.hinit_circ_sep t (by omega)
            have hi := hbal (qVarBos j0 0)
            rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
            rw [ite_eq_left hr'1, ite_eq_right hr1, dite_eq_left hr2] at hi
            have hne0 : (0 : Fin (L_circ + 1)) ≠ V.circ.genOf ⟨r.val - n, by omega⟩ j0 :=
              fun h => hj0_ne (by change (V.circ.genOf ⟨r.val - n, by omega⟩ j0).val = 0; rw [← h]; rfl)
            have hjlt : j0.val < r'.val := by omega
            have hnn : 0 ≤ unitVec (qVarBos jq mq) (qVarBos j0 0) := by unfold unitVec; split_ifs <;> norm_num
            simp only [hjlt, and_self, hne0, ↓reduceIte] at hi; omega
          have ht0 : t.val = 0 := by
            by_contra hne
            have ht1 : t.val = 1 := by omega
            have hneven := V.hn_even
            have hch1 : chanBos V.circ (mainClkModeBos r) = 5 := by
              rw [chanBos_mainClkModeBos, ite_eq_right (by omega),
                  ite_eq_right (by unfold totalStepsBos; omega), ite_eq_right (by dsimp [t] at ht1; omega)]
            have hch2 : chanBos V.circ (mainClkModeBos r') = 5 := by
              rw [hr'_eq, chanBos_mainClkModeBos, ite_eq_right (by simp; omega),
                  ite_eq_right (by unfold totalStepsBos; simp; omega), ite_eq_right (by simp; omega)]
            exact hch_ne (hch2.trans hch1.symm)
          have hr_n : r.val = n := by dsimp [t] at ht0; omega
          let jlast : Fin n := ⟨n - 1, by omega⟩
          have hi := hbal (qVarBos jlast 0)
          rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
          rw [ite_eq_left hr'1, ite_eq_right hr1, dite_eq_left hr2] at hi
          have ht0_fin : (⟨r.val - n, by omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by dsimp [t] at ht0; exact ht0)
          have h0j : V.circ.genOf 0 jlast = 0 := Fin.ext (V.circ.hgen0 jlast)
          rw [ht0_fin, h0j] at hi
          simp only [show ¬(jlast.val < r'.val) by dsimp [jlast]; omega, false_and, ↓reduceIte] at hi
          have hu : unitVec (qVarBos jq mq) (qVarBos jlast 0) = 1 := by omega
          unfold unitVec at hu
          have heq : qVarBos jlast 0 = qVarBos jq mq := by
            by_contra hne; rw [ite_eq_right hne] at hu; omega
          obtain ⟨h1, h2⟩ := qVarBos_inj heq
          have hα0 : α_q = 0 := by
            rcases hαq with h0' | h2'
            · exact h0'
            · exfalso; have hd := hbk2 h2'; rw [← h1, ← h2] at hd
              have hc : V.circ.genBank jlast 0 = QBank.C := by
                have := V.circ.hgenBank_eq 0 jlast
                rw [h0j, V.circ.hbank0, V.hinit_C] at this; exact this
              rw [hc] at hd; cases hd
          exact Or.inr (Or.inl ⟨hr_n, congrArg mainClkModeBos hr'_eq, by rw [← h1, ← h2], hα0⟩)
        · by_cases hr'2 : r'.val ≤ n + L_circ
          · exfalso; rw [negClkForm_mainClk_sum V.circ r', ite_eq_right hr'1, ite_eq_left hr'2] at hsum_bal; omega
          · rw [negClkForm_mainClk_sum V.circ r', ite_eq_right hr'1, ite_eq_right hr'2] at hsum_bal
            have hr'_eq : r' = ⟨n + L_circ + 1, by unfold totalStepsBos; omega⟩ :=
              Fin.ext (by unfold totalStepsBos at hsum_bal; simp; omega)
            have ht_ge : L_circ - 1 ≤ t.val := by
              by_contra hlt
              obtain ⟨j0, hj0_pos, hj0_ne⟩ := V.hcirc_uninit_sep t (by omega)
              have hi := hbal (qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0))
              rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
              rw [ite_eq_right hr'1, dite_eq_right hr'2, ite_eq_right hr1, dite_eq_left hr2] at hi
              have hm_j0 : r'.val - (n + L_circ) ≤ j0.val := by rw [hr'_eq]; simp; omega
              have hnn : 0 ≤ unitVec (qVarBos jq mq) (qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0)) := by
                unfold unitVec; split_ifs <;> norm_num
              have hj0_ne' : V.circ.genOf (Fin.last L_circ) j0 ≠ V.circ.genOf ⟨r.val - n, by omega⟩ j0 := hj0_ne.symm
              simp only [hm_j0, and_self, hj0_ne', ↓reduceIte] at hi; omega
            have ht_L : t.val = L_circ := by
              by_contra hne
              have ht_prev : t.val = L_circ - 1 := by omega
              have hneven := V.hn_even; have hLodd := V.hL_odd
              have hch1 : chanBos V.circ (mainClkModeBos r) = 4 := by
                rw [chanBos_mainClkModeBos, ite_eq_right (show r.val ≠ 0 by omega),
                    ite_eq_right (show r.val ≠ totalStepsBos n L_circ by unfold totalStepsBos; omega),
                    ite_eq_left (by dsimp [t] at ht_prev; omega)]
              have hch2 : chanBos V.circ (mainClkModeBos r') = 4 := by
                rw [hr'_eq, chanBos_mainClkModeBos, ite_eq_right (by simp),
                    ite_eq_right (by unfold totalStepsBos; simp; omega), ite_eq_left (by simp; omega)]
              exact hch_ne (hch2.trans hch1.symm)
            have hr_nL : r.val = n + L_circ := by dsimp [t] at ht_L; omega
            let j0 : Fin n := ⟨0, by omega⟩
            have hi := hbal (qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0))
            rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
            rw [ite_eq_right hr'1, dite_eq_right hr'2, ite_eq_right hr1, dite_eq_left hr2] at hi
            have htL_fin : (⟨r.val - n, by omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ :=
              Fin.ext (by dsimp [t] at ht_L; simp [ht_L])
            rw [htL_fin] at hi
            simp only [show ¬(r'.val - (n + L_circ) ≤ j0.val) by rw [hr'_eq]; dsimp [j0]; simp, false_and, ↓reduceIte] at hi
            have hu : unitVec (qVarBos jq mq) (qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0)) = 1 := by omega
            unfold unitVec at hu
            have heq : qVarBos j0 (V.circ.genOf (Fin.last L_circ) j0) = qVarBos jq mq := by
              by_contra hne; rw [ite_eq_right hne] at hu; omega
            obtain ⟨h1, h2⟩ := qVarBos_inj heq
            have hα0 : α_q = 0 := by
              rcases hαq with h0' | h2'
              · exact h0'
              · exfalso; have hd := hbk2 h2'; rw [← h1, ← h2, V.circ.hgenBank_eq, V.hfin_C] at hd; cases hd
            exact Or.inr (Or.inr (Or.inl ⟨hr_nL, congrArg mainClkModeBos hr'_eq, by rw [← h1, ← h2], hα0⟩))
      · -- Stage 3 Main: r > n + L_circ
        have h3 : n + L_circ < r.val := by omega
        rw [negClkForm_mainClk_sum V.circ r, ite_eq_right hr1, ite_eq_right hr2] at hsum_bal
        have hm_lt : r.val - (n + L_circ) < n := by
          have hnn : 0 ≤ ∑ i, negClkForm V.circ (mainClkModeBos r') i :=
            Finset.sum_nonneg fun i _ => (negClkForm_mainClk_le_one V.circ r' i).1
          unfold totalStepsBos at hsum_bal; omega
        by_cases hr'1 : r'.val < n
        · exfalso
          rw [negClkForm_mainClk_sum V.circ r', ite_eq_left hr'1] at hsum_bal
          by_cases hr'0 : r'.val = 0
          · -- r = M - 1, r' = 0 → α_out = 10, ruled out by hMm1_not10!
            have hr_Mm1 : r.val = totalStepsBos n L_circ - 1 := by omega
            have hr'_eq0 : r' = 0 := Fin.ext hr'0
            simp only [hr'_eq0, chanBos_mainClkModeBos, Fin.val_zero, ↓reduceIte] at hchan_out
            exact hMm1_not10 hr_Mm1 hchan_out.symm
          · -- r' > 0: qVar 0 0 has coeff 1 in c_out, 0 in c_in!
            let j0 : Fin n := ⟨0, by omega⟩
            have hi := hbal (qVarBos j0 0)
            rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
            rw [ite_eq_left hr'1, ite_eq_right hr1, dite_eq_right hr2] at hi
            have hfne : (0 : Fin (L_circ + 1)) ≠ V.circ.genOf (Fin.last L_circ) j0 := by
              have := V.hfin_pos j0; intro h; rw [← h] at this; simp at this
            have hnn : 0 ≤ unitVec (qVarBos jq mq) (qVarBos j0 0) := by unfold unitVec; split_ifs <;> norm_num
            simp only [show j0.val < r'.val by dsimp [j0]; omega, and_self, hfne, and_false, ↓reduceIte] at hi
            omega
        · by_cases hr'2 : r'.val ≤ n + L_circ
          · exfalso; rw [negClkForm_mainClk_sum, ite_eq_right hr'1, ite_eq_left hr'2] at hsum_bal
            unfold totalStepsBos at hsum_bal; omega
          · rw [negClkForm_mainClk_sum, ite_eq_right hr'1, ite_eq_right hr'2] at hsum_bal
            have hr'_eq : r' = ⟨r.val + 1, by unfold totalStepsBos; omega⟩ :=
              Fin.ext (by have := r.isLt; have := r'.isLt; simp; omega)
            let jm : Fin n := ⟨r.val - (n + L_circ), hm_lt⟩
            have hi := hbal (qVarBos jm (V.circ.genOf (Fin.last L_circ) jm))
            rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar, modeLinFormBos_qModeBos] at hi
            rw [ite_eq_right hr'1, dite_eq_right hr'2, ite_eq_right hr1, dite_eq_right hr2] at hi
            simp only [show ¬(r'.val - (n + L_circ) ≤ jm.val) by rw [hr'_eq]; dsimp [jm]; simp; omega,
              show r.val - (n + L_circ) ≤ jm.val by dsimp [jm]; simp, false_and, and_self, ↓reduceIte] at hi
            have hu : unitVec (qVarBos jq mq) (qVarBos jm (V.circ.genOf (Fin.last L_circ) jm)) = 1 := by omega
            unfold unitVec at hu
            have heq : qVarBos jm (V.circ.genOf (Fin.last L_circ) jm) = qVarBos jq mq := by
              by_contra hne; rw [ite_eq_right hne] at hu; omega
            obtain ⟨h1, h2⟩ := qVarBos_inj heq
            have hα0 : α_q = 0 := by
              rcases hαq with h0' | h2'
              · exact h0'
              · exfalso; have hd := hbk2 h2'; rw [← h1, ← h2, V.circ.hgenBank_eq, V.hfin_C] at hd; cases hd
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hm_lt, hmain, congrArg mainClkModeBos hr'_eq, by rw [← h1, ← h2], hα0⟩)))
  · -- clkOfBos r x = detClkModeBos k s (k ≤ s)
    rw [hdet] at hbal hsum_bal hch_ne
    rcases modeBos_cases c_out with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨r', rfl⟩ | ⟨k', s', rfl⟩ | ⟨α, rfl⟩
    · rw [isClkModeBos_qModeBos] at hc_out; cases hc_out
    · rw [isClkModeBos_detBosMode] at hc_out; cases hc_out
    · -- c_out = mainClkModeBos r': at qVar k (f k), mainClk ≤ 1, detClk = 2 → modeLinFormBos q (qVar k (f k)) = 1!
      have hi2 := hbal (qVarBos k (V.circ.genOf (Fin.last L_circ) k))
      rw [negClkForm_detClk_at_qVar V.circ hks] at hi2
      simp only [and_self, ↓reduceIte] at hi2
      have hle1 := (negClkForm_mainClk_le_one V.circ r' (qVarBos k (V.circ.genOf (Fin.last L_circ) k))).2
      have hqle : modeLinFormBos V.circ q (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) ≤ 1 := by
        rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
        · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
        · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
        · rw [isClkModeBos_mainClkModeBos] at hq_nc; cases hq_nc
        · rw [isClkModeBos_detClkModeBos] at hq_nc; cases hq_nc
        · exact absurd rfl (hq_not_loc a)
      have hcout_1 : negClkForm V.circ (mainClkModeBos r') (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) = 1 := by omega
      have hq_1 : modeLinFormBos V.circ q (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) = 1 := by omega
      have hq_eq : q = qModeBos k (V.circ.genOf (Fin.last L_circ) k) false ∧ α_q = 0 := by
        rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
        · rw [modeLinFormBos_qModeBos] at hq_1; unfold unitVec at hq_1
          have heq : qVarBos k (V.circ.genOf (Fin.last L_circ) k) = qVarBos a b := by
            by_contra hne; rw [ite_eq_right hne] at hq_1; omega
          obtain ⟨h1, h2⟩ := qVarBos_inj heq
          obtain ⟨rfl, _, hbk2⟩ := hq_rail a b c rfl
          have hα0 : α_q = 0 := by
            rcases hαq with h0' | h2'
            · exact h0'
            · exfalso; have hd := hbk2 h2'; rw [← h1, ← h2, V.circ.hgenBank_eq, V.hfin_C] at hd; cases hd
          exact ⟨by rw [← h1, ← h2], hα0⟩
        · rw [modeLinFormBos_detBosMode, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm] at hq_1; omega
        · rw [isClkModeBos_mainClkModeBos] at hq_nc; cases hq_nc
        · rw [isClkModeBos_detClkModeBos] at hq_nc; cases hq_nc
        · exact absurd rfl (hq_not_loc a)
      -- No detVar in mainClk or qModeBos → s = k!
      have hs_eq : s = k := by
        by_contra hne
        have hlt : k.val < s.val := by omega
        have hi := hbal (detVarBos (L_circ := L_circ) k s)
        rw [negClkForm_detClk_at_detVar V.circ hks, negClkForm_mainClk_detVar, hq_eq.1,
            modeLinFormBos_qModeBos, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)] at hi
        simp [hlt] at hi
      rw [hs_eq] at hbal hsum_bal hks hdet hch_ne
      -- Now r' cannot be Stage 1 (f k ≥ 1 ≠ 0)
      by_cases hr'1 : r'.val < n
      · exfalso; rw [negClkForm_mainClk_at_qVar, ite_eq_left hr'1] at hcout_1
        have hfne : V.circ.genOf (Fin.last L_circ) k ≠ 0 := by
          have := V.hfin_pos k; intro h; rw [h] at this; simp at this
        simp [hfne] at hcout_1
      · by_cases hr'2 : r'.val ≤ n + L_circ
        · -- Stage 2 target: weight n forces k = 0, and jlast forces r' = n + L_circ
          rw [negClkForm_detClk_sum V.circ hks, negClkForm_mainClk_sum V.circ r', ite_eq_right hr'1, ite_eq_left hr'2] at hsum_bal
          have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
          rw [hk0] at hbal hq_eq hdet
          set t' : Fin (L_circ + 1) := ⟨r'.val - n, by omega⟩
          have ht'_L : t'.val = L_circ := by
            by_contra hne
            let jlast : Fin n := ⟨n - 1, by omega⟩
            have hne_last := V.hlast_adv t' (by omega)
            have hi := hbal (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast))
            rw [negClkForm_detClk_at_qVar V.circ le_rfl, negClkForm_mainClk_at_qVar,
                ite_eq_right hr'1, dite_eq_left hr'2, hq_eq.1, modeLinFormBos_qModeBos] at hi
            have hne_0 : jlast ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [jlast] at this; omega
            have hgt_0 : (⟨0, by omega⟩ : Fin n).val < jlast.val := by simp [jlast]; omega
            have hq_0 : unitVec (qVarBos ⟨0, by omega⟩ (V.circ.genOf (Fin.last L_circ) ⟨0, by omega⟩))
                (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
              unitVec_ne_zero' (fun h => hne_0 (qVarBos_inj h).1.symm)
            rw [hq_0] at hi
            have hne_last' : V.circ.genOf (Fin.last L_circ) jlast ≠ V.circ.genOf ⟨r'.val - n, by omega⟩ jlast := hne_last.symm
            simp only [hne_0, false_and, ↓reduceIte, hgt_0, and_self, hne_last'] at hi
            omega
          have hr'_eq : r' = ⟨n + L_circ + (⟨0, by omega⟩ : Fin n).val, by unfold totalStepsBos; omega⟩ :=
            Fin.ext (by dsimp [t'] at ht'_L; simp; omega)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, by omega⟩, hdet, congrArg mainClkModeBos hr'_eq, hq_eq.1, hq_eq.2⟩))))
        · rw [negClkForm_detClk_sum V.circ hks, negClkForm_mainClk_sum V.circ r', ite_eq_right hr'1, ite_eq_right hr'2] at hsum_bal
          have hr'_eq : r' = ⟨n + L_circ + k.val, by unfold totalStepsBos; omega⟩ :=
            Fin.ext (by unfold totalStepsBos at hsum_bal; simp; omega)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hdet, congrArg mainClkModeBos hr'_eq, hq_eq.1, hq_eq.2⟩))))
    · -- c_out = detClkModeBos k' s', c_in = detClkModeBos k s
      have hk's' : k'.val ≤ s'.val := detClk_le_of_etaBos_ne_zero V.circ hη_out
      -- At qVar k' (f k'): detClk k' s' = 2, modeLinFormBos q ≥ 0 → detClk k s ≥ 2 → k' = k!
      have hk'_eq : k' = k := by
        have hi := hbal (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))
        rw [negClkForm_detClk_at_qVar V.circ hk's', negClkForm_detClk_at_qVar V.circ hks] at hi
        have hnn : 0 ≤ modeLinFormBos V.circ q (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) := by
          rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
          · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
          · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
          · rw [isClkModeBos_mainClkModeBos] at hq_nc; cases hq_nc
          · rw [isClkModeBos_detClkModeBos] at hq_nc; cases hq_nc
          · exact absurd rfl (hq_not_loc a)
        simp only [and_self, ↓reduceIte] at hi
        by_contra hne; simp only [hne, false_and, ↓reduceIte] at hi
        split_ifs at hi <;> omega
      rw [hk'_eq] at hbal hsum_bal hk's' hch_ne hη_out hc_out hchan_out ⊢
      rw [negClkForm_detClk_sum V.circ hk's', negClkForm_detClk_sum V.circ hks] at hsum_bal
      have hlt : k.val < s.val := by omega
      have hs'_eq : s' = ⟨s.val - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hs'_eq] at hbal hk's' ⊢
      have hi := hbal (detVarBos (L_circ := L_circ) k s)
      rw [negClkForm_detClk_at_detVar V.circ hk's', negClkForm_detClk_at_detVar V.circ hks] at hi
      simp only [hlt, le_rfl, and_self, show ¬(s.val ≤ s.val - 1) by omega, and_false, ↓reduceIte] at hi
      have hq_1 : modeLinFormBos V.circ q (detVarBos (L_circ := L_circ) k s) = 1 := by omega
      rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
      · rw [modeLinFormBos_qModeBos, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)] at hq_1; omega
      · rw [modeLinFormBos_detBosMode] at hq_1; unfold unitVec at hq_1
        have heq : detVarBos (L_circ := L_circ) k s = detVarBos (L_circ := L_circ) a b := by
          by_contra hne; rw [ite_eq_right hne] at hq_1; omega
        obtain ⟨h1, h2⟩ := detVarBos_inj heq
        have hα2 := (detBos_lt_of_etaBos_ne_zero V.circ hη_q).2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, s, hlt, hdet, rfl, by rw [← h1, ← h2], hα2⟩))))
      · rw [isClkModeBos_mainClkModeBos] at hq_nc; cases hq_nc
      · rw [isClkModeBos_detClkModeBos] at hq_nc; cases hq_nc
      · exact absurd rfl (hq_not_loc a)
    · rw [isClkModeBos_locModeBos] at hc_out; cases hc_out

/-- **Helper 3 (4-wave resonance classification for `opH, opT, opXf`):**
    Whenever `c_in = clkOfBos r x` (`chan c_in ∈ {4, 5}`), `c_out` is an active clock mode in the
    opposite bulk clock channel (`chan c_out ≠ chan c_in`, `chan c_out ∈ {4, 5}`), `q1, q2` are
    non-clock modes in channels `(α1, α2)` with `α1, α2 ∈ {0,1,2,3,6,7,8,9}` and at least one of
    `α1, α2` in `{6, 7, 8, 9}` (Bank A or Bank B, which holds for EVERY term in `opH, opT, opXf`!),
    `q2` is occupied in `encBos V.circ r x`, and
    `∀ i, negClkForm c_out i - negClkForm c_in i = modeLinFormBos q1 i - modeLinFormBos q2 i`,
    then `r` MUST lie in Stage 2 (`n ≤ r ≤ n + L_circ`), `c_out = mainClkModeBos (n + t')` with
    `|t' - (r - n)| = 1`, and `(q1, q2)` are `qModeBos j (genOf t' j) _` and `qModeBos j (genOf t j) _`
    for the unique advancing qubit `j`! -/
lemma res4w_classify {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} {x : Fin n → Bool}
    {c_out q1 q2 : Fin (modesBos n L_circ)} {α_out α1 α2 : Fin 12}
    (hc_out : isClkModeBos c_out = true) (hq1_nc : isClkModeBos q1 = false) (hq2_nc : isClkModeBos q2 = false)
    (hη_out : etaBos V.circ α_out c_out ≠ 0) (hη1 : etaBos V.circ α1 q1 ≠ 0) (hη2 : etaBos V.circ α2 q2 ≠ 0)
    (hα_out : α_out = 4 ∨ α_out = 5)
    (hα_AB : (α1 = 6 ∨ α1 = 7 ∨ α1 = 8 ∨ α1 = 9) ∨ (α2 = 6 ∨ α2 = 7 ∨ α2 = 8 ∨ α2 = 9))
    (hq2_occ : encBos V.circ r x q2 = true)
    (hch_ne : chanBos V.circ c_out ≠ chanBos V.circ (clkOfBos r x))
    (hbal : ∀ i, negClkForm V.circ c_out i - negClkForm V.circ (clkOfBos r x) i =
      modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) :
    ∃ (h1 : n ≤ r.val) (h2 : r.val ≤ n + L_circ) (t' : Fin (L_circ + 1)) (j : Fin n) (rail1 rail2 : Bool),
      c_out = mainClkModeBos ⟨n + t'.val, by unfold totalStepsBos; omega⟩ ∧
      ((t'.val = r.val - n + 1) ∨ (r.val - n = t'.val + 1)) ∧
      q1 = qModeBos j (V.circ.genOf t' j) rail1 ∧
      q2 = qModeBos j (V.circ.genOf ⟨r.val - n, by omega⟩ j) rail2 ∧
      (∀ j' : Fin n, j' ≠ j → V.circ.genOf t' j' = V.circ.genOf ⟨r.val - n, by omega⟩ j') := by
  have hn4 : 4 ≤ n := V.hn_ge
  have hM_pos : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; omega
  have hchan1 : chanBos V.circ q1 = α1 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη1
  have hchan2 : chanBos V.circ q2 = α2 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη2
  have hq2_not_loc : ∀ α : Fin 10, q2 ≠ locModeBos α := fun α heq => by
    rw [heq, encBos_loc_false] at hq2_occ; cases hq2_occ
  have hq1_not_loc : ∀ α : Fin 10, q1 ≠ locModeBos α := fun α heq => by
    subst heq
    have hi := hbal (locVarBos (n := n) (L_circ := L_circ) α)
    rw [negClkForm_at_locVar V.circ hc_out α, negClkForm_at_locVar V.circ (isClkModeBos_clkOfBos r x) α,
        modeLinFormBos_locModeBos] at hi
    have hq2_0 : modeLinFormBos V.circ q2 (locVarBos (n := n) (L_circ := L_circ) α) = 0 := by
      rcases modeBos_cases q2 with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
      · rw [modeLinFormBos_qModeBos]; exact unitVec_ne_zero' (qVarBos_ne_locVarBos _ _ _)
      · rw [modeLinFormBos_detBosMode]; exact unitVec_ne_zero' (detVarBos_ne_locVarBos _ _ _)
      · rw [isClkModeBos_mainClkModeBos] at hq2_nc; cases hq2_nc
      · rw [isClkModeBos_detClkModeBos] at hq2_nc; cases hq2_nc
      · exact absurd rfl (hq2_not_loc β)
    rw [hq2_0] at hi; simp [unitVec] at hi
  -- Helper: total sum of negClkForm is preserved!
  have hsum_eq : ∑ i, negClkForm V.circ c_out i = ∑ i, negClkForm V.circ (clkOfBos r x) i := by
    have h := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hbal i)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        modeLinFormBos_nonclk_sum V.circ hq1_nc, modeLinFormBos_nonclk_sum V.circ hq2_nc, sub_self] at h
    omega
  -- Helper: any mode in channel ∈ {6, 7, 8, 9} (not locModeBos) is qModeBos j m rail with genBank ∈ {A, B}, hence m ≠ 0 and m ≠ f j!
  have hAB_mode : ∀ (p : Fin (modesBos n L_circ)) (α : Fin 12),
      isClkModeBos p = false → (∀ β : Fin 10, p ≠ locModeBos β) → chanBos V.circ p = α →
      (α = 6 ∨ α = 7 ∨ α = 8 ∨ α = 9) →
      ∃ j m rail, p = qModeBos j m rail ∧ m ≠ 0 ∧ m ≠ V.circ.genOf (Fin.last L_circ) j := by
    intro p α hp_nc hp_nl hch hα
    rcases modeBos_cases p with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨a, rfl⟩ | ⟨k, s, rfl⟩ | ⟨β, rfl⟩
    · rw [chanBos_qModeBos] at hch
      have hneC : V.circ.genBank j m ≠ QBank.C := by
        intro hc; rw [hc] at hch; cases rail <;> simp [bosBankOrb] at hch <;> rcases hα with h | h | h | h <;> rw [h] at hch <;> cases hch
      refine ⟨j, m, rail, rfl, fun hm0 => hneC ?_, fun hmf => hneC ?_⟩
      · subst hm0; have := V.circ.hgenBank_eq 0 j; have h0j : V.circ.genOf 0 j = 0 := Fin.ext (V.circ.hgen0 j); rw [h0j, V.circ.hbank0, V.hinit_C] at this; exact this
      · subst hmf; rw [V.circ.hgenBank_eq, V.hfin_C]
    · rw [chanBos_detBosMode] at hch; rcases hα with h | h | h | h <;> rw [h] at hch <;> cases hch
    · rw [isClkModeBos_mainClkModeBos] at hp_nc; cases hp_nc
    · rw [isClkModeBos_detClkModeBos] at hp_nc; cases hp_nc
    · exact absurd rfl (hp_nl β)
  -- Helper: off Stage 2, every occupied non-clock mode of encBos is in channel ∈ {0, 1, 2} (NEVER in {6,7,8,9})!
  have hq2_not_AB_off : (r.val < n ∨ n + L_circ < r.val) →
      ¬(α2 = 6 ∨ α2 = 7 ∨ α2 = 8 ∨ α2 = 9) := by
    intro hoff hAB
    obtain ⟨j, m, rail, rfl, hm0, hmf⟩ := hAB_mode q2 α2 hq2_nc hq2_not_loc hchan2 hAB
    unfold encBos at hq2_occ
    have hnc : qModeBos j m rail ≠ clkOfBos r x := fun h => by
      have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
    rw [ite_eq_right hnc] at hq2_occ
    rcases hoff with hr1 | hr3
    · rw [dite_eq_left hr1] at hq2_occ
      simp only [decide_eq_true_eq] at hq2_occ
      obtain ⟨j', _, heq⟩ := hq2_occ
      exact hm0 (qModeBos_inj heq).2.1
    · rw [dite_eq_right (show ¬(r.val < n) by omega), dite_eq_right (show ¬(r.val ≤ n + L_circ) by omega)] at hq2_occ
      cases hf : firstOne x with
      | none =>
        rw [hf] at hq2_occ; simp only [decide_eq_true_eq] at hq2_occ
        obtain ⟨j', _, heq⟩ := hq2_occ
        obtain ⟨rfl, rfl, _⟩ := qModeBos_inj heq; exact hmf rfl
      | some k =>
        rw [hf] at hq2_occ; dsimp only at hq2_occ; split_ifs at hq2_occ
        · simp only [decide_eq_true_eq] at hq2_occ
          rcases hq2_occ with heq | heq | ⟨j', _, heq⟩ | ⟨u, _, _, heq⟩
          · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj heq; exact hmf rfl
          · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj heq; exact hmf rfl
          · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj heq; exact hmf rfl
          · have h1 := qModeBos_lt j m rail; have h2 := (detBosMode_bounds (L_circ := L_circ) k u).1
            rw [heq] at h1; omega
        · simp only [decide_eq_true_eq] at hq2_occ
          obtain ⟨j', _, heq⟩ := hq2_occ
          obtain ⟨rfl, rfl, _⟩ := qModeBos_inj heq; exact hmf rfl
  -- Step 1: Prove n ≤ r.val ∧ r.val ≤ n + L_circ!
  have hr_stage2 : n ≤ r.val ∧ r.val ≤ n + L_circ := by
    by_contra hnot
    have hoff : r.val < n ∨ n + L_circ < r.val := by omega
    have hα1_AB : α1 = 6 ∨ α1 = 7 ∨ α1 = 8 ∨ α1 = 9 := hα_AB.resolve_right (hq2_not_AB_off hoff)
    obtain ⟨j1, m1, rail1, rfl, hm1_0, hm1_f⟩ := hAB_mode q1 α1 hq1_nc hq1_not_loc hchan1 hα1_AB
    -- q2 cannot have var = qVar j1 m1 (since q2 is occupied off Stage 2, so m2 = 0 or m2 = f j2 or detVar!)
    have hq2_ne_v1 : modeLinFormBos V.circ q2 (qVarBos j1 m1) = 0 := by
      rcases modeBos_cases q2 with ⟨j2, m2, rail2, rfl⟩ | ⟨k2, s2, rfl⟩ | ⟨a, rfl⟩ | ⟨k2, s2, rfl⟩ | ⟨β, rfl⟩
      · rw [modeLinFormBos_qModeBos]
        apply unitVec_ne_zero'; intro heq
        obtain ⟨h1, h2⟩ := qVarBos_inj heq
        subst h1; subst h2
        unfold encBos at hq2_occ
        have hnc : qModeBos j2 m2 rail2 ≠ clkOfBos r x := fun h => by
          have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
        rw [ite_eq_right hnc] at hq2_occ
        rcases hoff with hr1 | hr3
        · rw [dite_eq_left hr1] at hq2_occ; simp only [decide_eq_true_eq] at hq2_occ
          obtain ⟨j', _, h⟩ := hq2_occ; exact hm1_0 (qModeBos_inj h).2.1
        · rw [dite_eq_right (show ¬(r.val < n) by omega), dite_eq_right (show ¬(r.val ≤ n + L_circ) by omega)] at hq2_occ
          cases hf : firstOne x with
          | none =>
            rw [hf] at hq2_occ; simp only [decide_eq_true_eq] at hq2_occ
            obtain ⟨j', _, h⟩ := hq2_occ; obtain ⟨rfl, rfl, _⟩ := qModeBos_inj h; exact hm1_f rfl
          | some k =>
            rw [hf] at hq2_occ; dsimp only at hq2_occ; split_ifs at hq2_occ
            · simp only [decide_eq_true_eq] at hq2_occ
              rcases hq2_occ with h | h | ⟨j', _, h⟩ | ⟨u, _, _, h⟩
              · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj h; exact hm1_f rfl
              · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj h; exact hm1_f rfl
              · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj h; exact hm1_f rfl
              · have h1 := qModeBos_lt j2 m2 rail2; have h2 := (detBosMode_bounds (L_circ := L_circ) k u).1
                rw [h] at h1; omega
            · simp only [decide_eq_true_eq] at hq2_occ
              obtain ⟨j', _, h⟩ := hq2_occ; obtain ⟨rfl, rfl, _⟩ := qModeBos_inj h; exact hm1_f rfl
      · rw [modeLinFormBos_detBosMode]; exact unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm
      · rw [isClkModeBos_mainClkModeBos] at hq2_nc; cases hq2_nc
      · rw [isClkModeBos_detClkModeBos] at hq2_nc; cases hq2_nc
      · exact absurd rfl (hq2_not_loc β)
    -- Also negClkForm (clkOfBos r x) (qVar j1 m1) = 0 (since off Stage 2 only m = 0 or m = f j appear!)
    have hcin_v1 : negClkForm V.circ (clkOfBos r x) (qVarBos j1 m1) = 0 := by
      unfold clkOfBos
      rcases hoff with hr1 | hr3
      · rw [dite_eq_right (by omega), negClkForm_mainClk_at_qVar, ite_eq_left hr1]; simp [hm1_0]
      · rw [dite_eq_left hr3]
        cases firstOne x with
        | none =>
          rw [negClkForm_mainClk_at_qVar, ite_eq_right (by omega), dite_eq_right (by omega)]; simp [hm1_f]
        | some k =>
          dsimp only; split_ifs with hk
          · rw [negClkForm_detClk_at_qVar V.circ (by simp; omega)]
            by_cases hj : j1 = k
            · subst hj; simp [hm1_f]
            · simp [hj, hm1_f]
          · rw [negClkForm_mainClk_at_qVar, ite_eq_right (by omega), dite_eq_right (by omega)]; simp [hm1_f]
    -- Hence negClkForm c_out (qVar j1 m1) = 1!
    have hcout_v1 : negClkForm V.circ c_out (qVarBos j1 m1) = 1 := by
      have hi := hbal (qVarBos j1 m1)
      rw [hcin_v1, modeLinFormBos_qModeBos, hq2_ne_v1] at hi
      simp [unitVec] at hi; omega
    -- Therefore c_out MUST be Stage 2 mainClkModeBos r' (n ≤ r' ≤ n + L_circ, and r' < n + L_circ since m1 ≠ f j1)!
    obtain ⟨r', rfl, hr'1, hr'2, hr'_lt⟩ : ∃ r' : Fin (totalStepsBos n L_circ + 1),
        c_out = mainClkModeBos r' ∧ n ≤ r'.val ∧ r'.val ≤ n + L_circ ∧ r'.val - n < L_circ := by
      rcases modeBos_cases c_out with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨r', rfl⟩ | ⟨k', s', rfl⟩ | ⟨α, rfl⟩
      · rw [isClkModeBos_qModeBos] at hc_out; cases hc_out
      · rw [isClkModeBos_detBosMode] at hc_out; cases hc_out
      · rw [negClkForm_mainClk_at_qVar] at hcout_v1
        by_cases ha : r'.val < n
        · rw [ite_eq_left ha] at hcout_v1; simp [hm1_0] at hcout_v1
        · by_cases hb : r'.val ≤ n + L_circ
          · rw [ite_eq_right ha, dite_eq_left hb] at hcout_v1
            have hmeq : m1 = V.circ.genOf ⟨r'.val - n, by omega⟩ j1 := by
              by_contra hne; rw [ite_eq_right hne] at hcout_v1; omega
            have hlt : r'.val - n < L_circ := by
              by_contra hge
              have hlast : (⟨r'.val - n, by omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ := Fin.ext (by simp; omega)
              rw [hlast] at hmeq; exact hm1_f hmeq
            exact ⟨r', rfl, by omega, hb, hlt⟩
          · rw [ite_eq_right ha, dite_eq_right hb] at hcout_v1; simp [hm1_f] at hcout_v1
      · have hk's' := detClk_le_of_etaBos_ne_zero V.circ hη_out
        rw [negClkForm_detClk_at_qVar V.circ hk's'] at hcout_v1
        by_cases hj : j1 = k'
        · subst hj; simp [hm1_f] at hcout_v1
        · simp [hj, hm1_f] at hcout_v1
      · rw [isClkModeBos_locModeBos] at hc_out; cases hc_out
    -- So ∑ negClkForm c_out = n → ∑ negClkForm (clkOfBos r x) = n!
    rw [negClkForm_mainClk_sum V.circ r', ite_eq_right (by omega), ite_eq_left hr'2] at hsum_eq
    -- Off Stage 2, mainClk has sum < n, so clkOfBos r x MUST be detClkModeBos k s (k ≤ s)!
    obtain ⟨k, s, hdet, hks⟩ : ∃ (k s : Fin n), clkOfBos r x = detClkModeBos k s ∧ k.val ≤ s.val := by
      unfold clkOfBos at hsum_eq ⊢
      rcases hoff with hr1 | hr3
      · rw [dite_eq_right (by omega), negClkForm_mainClk_sum V.circ r, ite_eq_left hr1] at hsum_eq; omega
      · rw [dite_eq_left hr3] at hsum_eq ⊢
        cases hf : firstOne x with
        | none =>
          rw [hf] at hsum_eq; dsimp only at hsum_eq
          rw [negClkForm_mainClk_sum V.circ r, ite_eq_right (by omega), ite_eq_right (by omega)] at hsum_eq
          unfold totalStepsBos at hsum_eq; omega
        | some k =>
          rw [hf] at hsum_eq; dsimp only at hsum_eq ⊢; split_ifs at hsum_eq ⊢ with hk
          · exact ⟨k, ⟨r.val - (n + L_circ) - 1, by have := r.isLt; unfold totalStepsBos at this; omega⟩, rfl, by simp; omega⟩
          · rw [negClkForm_mainClk_sum V.circ r, ite_eq_right (by omega), ite_eq_right (by omega)] at hsum_eq
            unfold totalStepsBos at hsum_eq; omega
    rw [hdet] at hbal hsum_eq
    -- At qVar k (f k): detClk has 2, mainClk ≤ 1 → modeLinFormBos q2 (qVar k (f k)) = 1!
    have hi_k := hbal (qVarBos k (V.circ.genOf (Fin.last L_circ) k))
    rw [negClkForm_detClk_at_qVar V.circ hks, modeLinFormBos_qModeBos] at hi_k
    have hq1_k : unitVec (qVarBos j1 m1) (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) = 0 :=
      unitVec_ne_zero' (fun h => hm1_f (by have := qVarBos_inj h; rw [this.1]; exact this.2))
    have hle1_k := (negClkForm_mainClk_le_one V.circ r' (qVarBos k (V.circ.genOf (Fin.last L_circ) k))).2
    rw [hq1_k] at hi_k; simp only [and_self, ↓reduceIte] at hi_k
    have hq2_k : modeLinFormBos V.circ q2 (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) = 1 := by
      have hle : modeLinFormBos V.circ q2 (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) ≤ 1 := by
        rcases modeBos_cases q2 with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
        · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
        · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
        · rw [isClkModeBos_mainClkModeBos] at hq2_nc; cases hq2_nc
        · rw [isClkModeBos_detClkModeBos] at hq2_nc; cases hq2_nc
        · exact absurd rfl (hq2_not_loc β)
      omega
    -- Hence q2 = qModeBos k (f k) _ (so q2 ≠ qModeBos (n-1) (f (n-1)) if k < n-1!)
    have hq2_eq : modeLinFormBos V.circ q2 = unitVec (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) := by
      rcases modeBos_cases q2 with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
      · rw [modeLinFormBos_qModeBos] at hq2_k ⊢; unfold unitVec at hq2_k
        have heq : qVarBos k (V.circ.genOf (Fin.last L_circ) k) = qVarBos a b := by
          by_contra hne; rw [ite_eq_right hne] at hq2_k; omega
        rw [heq]
      · rw [modeLinFormBos_detBosMode, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm] at hq2_k; omega
      · rw [isClkModeBos_mainClkModeBos] at hq2_nc; cases hq2_nc
      · rw [isClkModeBos_detClkModeBos] at hq2_nc; cases hq2_nc
      · exact absurd rfl (hq2_not_loc β)
    -- Also s = k (else detVar k s gives 0 - 1 = 0 - 0!)
    have hs_eq : s = k := by
      by_contra hne
      have hlt : k.val < s.val := by omega
      have hi := hbal (detVarBos (L_circ := L_circ) k s)
      rw [negClkForm_mainClk_detVar, negClkForm_detClk_at_detVar V.circ hks, modeLinFormBos_qModeBos, hq2_eq,
          unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _), unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)] at hi
      simp [hlt] at hi
    rw [hs_eq] at hbal hsum_eq hks
    -- Weight of detClk k k is n + 1 - k = n → k = 1!
    rw [negClkForm_detClk_sum V.circ hks] at hsum_eq
    have hk_lt_last : k.val < n - 1 := by omega
    -- At qVar (n - 1) (f (n - 1)): detClk k k has 1, q1 has 0 (m1 ≠ f j1), q2 has 0 (k ≠ n - 1) → genOf t' (n - 1) = f (n - 1)!
    let jlast : Fin n := ⟨n - 1, by omega⟩
    have hi_last := hbal (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast))
    rw [negClkForm_mainClk_at_qVar, ite_eq_right (by omega), dite_eq_left hr'2,
        negClkForm_detClk_at_qVar V.circ hks, modeLinFormBos_qModeBos, hq2_eq] at hi_last
    have hjk_ne : jlast ≠ k := by intro h; have := congrArg Fin.val h; simp [jlast] at this; omega
    have hq1_last : unitVec (qVarBos j1 m1) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
      unitVec_ne_zero' (fun h => hm1_f (by have := qVarBos_inj h; rw [this.1]; exact this.2))
    have hq2_last : unitVec (qVarBos k (V.circ.genOf (Fin.last L_circ) k))
        (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
      unitVec_ne_zero' (fun h => hjk_ne (qVarBos_inj h).1.symm)
    rw [hq1_last, hq2_last] at hi_last
    have hne_adv := V.hlast_adv ⟨r'.val - n, by omega⟩ hr'_lt
    simp only [show V.circ.genOf (Fin.last L_circ) jlast ≠ V.circ.genOf ⟨r'.val - n, by omega⟩ jlast from hne_adv.symm,
      hjk_ne, false_and, show k.val < jlast.val by dsimp [jlast]; omega, and_self, ↓reduceIte] at hi_last
    omega
  -- Step 2: Now r is in Stage 2 (n ≤ r ≤ n + L_circ), so clkOfBos r x = mainClkModeBos r and sum = n!
  obtain ⟨hr1, hr2⟩ := hr_stage2
  have hclk_eq : clkOfBos r x = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right (by omega)]
  rw [hclk_eq] at hbal hsum_eq hch_ne
  rw [negClkForm_mainClk_sum V.circ r, ite_eq_right (by omega), ite_eq_left hr2] at hsum_eq
  -- q2 is occupied in Stage 2 → q2 = qModeBos j2 (genOf t j2) (x j2)
  have hr_sub : r.val - n < L_circ + 1 := by omega
  obtain ⟨j2, rail2, rfl⟩ : ∃ j2 rail2, q2 = qModeBos j2 (V.circ.genOf ⟨r.val - n, hr_sub⟩ j2) rail2 := by
    unfold encBos at hq2_occ
    have hnc : q2 ≠ clkOfBos r x := fun h => by
      have := isClkModeBos_clkOfBos r x; rw [← h, hq2_nc] at this; cases this
    rw [ite_eq_right hnc, dite_eq_right (by omega), dite_eq_left hr2] at hq2_occ
    simp only [decide_eq_true_eq] at hq2_occ
    obtain ⟨j2, hj2⟩ := hq2_occ; exact ⟨j2, x j2, hj2⟩
  set t : Fin (L_circ + 1) := ⟨r.val - n, hr_sub⟩
  -- Step 3: Prove c_out = mainClkModeBos r' with n ≤ r' ≤ n + L_circ!
  obtain ⟨r', rfl, hr'1, hr'2⟩ : ∃ r' : Fin (totalStepsBos n L_circ + 1),
      c_out = mainClkModeBos r' ∧ n ≤ r'.val ∧ r'.val ≤ n + L_circ := by
    rcases modeBos_cases c_out with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨r', rfl⟩ | ⟨k', s', rfl⟩ | ⟨α, rfl⟩
    · rw [isClkModeBos_qModeBos] at hc_out; cases hc_out
    · rw [isClkModeBos_detBosMode] at hc_out; cases hc_out
    · rw [negClkForm_mainClk_sum] at hsum_eq
      by_cases ha : r'.val < n
      · rw [ite_eq_left ha] at hsum_eq; omega
      · by_cases hb : r'.val ≤ n + L_circ
        · exact ⟨r', rfl, by omega, hb⟩
        · rw [ite_eq_right ha, ite_eq_right hb] at hsum_eq; unfold totalStepsBos at hsum_eq; omega
    · exfalso
      -- c_out = detClkModeBos k' s' (k' ≤ s') with weight n:
      -- At qVar k' (f k'), detClk has 2 and mainClk ≤ 1 → q1 = qModeBos k' (f k') _ (in QBank.C, channel 0/1)!
      have hk's' := detClk_le_of_etaBos_ne_zero V.circ hη_out
      have hi2 := hbal (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))
      rw [negClkForm_detClk_at_qVar V.circ hk's'] at hi2
      have hle1 := (negClkForm_mainClk_le_one V.circ r (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))).2
      have hq1_le : modeLinFormBos V.circ q1 (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) ≤ 1 := by
        rcases modeBos_cases q1 with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
        · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
        · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
        · rw [isClkModeBos_mainClkModeBos] at hq1_nc; cases hq1_nc
        · rw [isClkModeBos_detClkModeBos] at hq1_nc; cases hq1_nc
        · exact absurd rfl (hq1_not_loc β)
      have hq2_nn : 0 ≤ modeLinFormBos V.circ (qModeBos j2 (V.circ.genOf t j2) rail2)
          (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) := by
        rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
      simp only [and_self, ↓reduceIte] at hi2
      have hq1_1 : modeLinFormBos V.circ q1 (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) = 1 := by omega
      have hq1_eq : ∃ rail1, q1 = qModeBos k' (V.circ.genOf (Fin.last L_circ) k') rail1 := by
        rcases modeBos_cases q1 with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
        · rw [modeLinFormBos_qModeBos] at hq1_1; unfold unitVec at hq1_1
          have heq : qVarBos k' (V.circ.genOf (Fin.last L_circ) k') = qVarBos a b := by
            by_contra hne; rw [ite_eq_right hne] at hq1_1; omega
          obtain ⟨h1, h2⟩ := qVarBos_inj heq; exact ⟨c, by rw [← h1, ← h2]⟩
        · rw [modeLinFormBos_detBosMode, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm] at hq1_1; omega
        · rw [isClkModeBos_mainClkModeBos] at hq1_nc; cases hq1_nc
        · rw [isClkModeBos_detClkModeBos] at hq1_nc; cases hq1_nc
        · exact absurd rfl (hq1_not_loc β)
      obtain ⟨rail1, rfl⟩ := hq1_eq
      -- q1 is in QBank.C (channel 0 or 1), so α1 ∉ {6,7,8,9} → α2 ∈ {6,7,8,9}!
      have hα1_not_AB : ¬(α1 = 6 ∨ α1 = 7 ∨ α1 = 8 ∨ α1 = 9) := by
        rw [chanBos_qModeBos, V.circ.hgenBank_eq, V.hfin_C] at hchan1
        cases rail1 <;> simp [bosBankOrb] at hchan1 <;> intro h <;> rcases h with h | h | h | h <;> rw [h] at hchan1 <;> cases hchan1
      have hα2_AB : α2 = 6 ∨ α2 = 7 ∨ α2 = 8 ∨ α2 = 9 := hα_AB.resolve_left hα1_not_AB
      -- Hence t < L_circ (at t = L_circ all qubits are in QBank.C!)
      have ht_lt : t.val < L_circ := by
        by_contra hge
        have hlast : t = Fin.last L_circ := Fin.ext (by simp; omega)
        rw [hlast, chanBos_qModeBos, V.circ.hgenBank_eq, V.hfin_C] at hchan2
        cases rail2 <;> simp [bosBankOrb] at hchan2 <;> rcases hα2_AB with h | h | h | h <;> rw [h] at hchan2 <;> cases hchan2
      -- Also s' = k' (no detVar in mainClk or qModeBos!)
      have hs'_eq : s' = k' := by
        by_contra hne
        have hlt : k'.val < s'.val := by omega
        have hi := hbal (detVarBos (L_circ := L_circ) k' s')
        rw [negClkForm_detClk_at_detVar V.circ hk's', negClkForm_mainClk_detVar,
            modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
            unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _), unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)] at hi
        simp [hlt] at hi
      rw [hs'_eq] at hbal hsum_eq hk's'
      -- Weight n = n + 1 - k' → k' = 1!
      rw [negClkForm_detClk_sum V.circ hk's'] at hsum_eq
      have hk'_1 : k'.val = 1 := by omega
      -- At qVar 0 (genOf t 0): detClk 1 1 has 0, mainClk has 1, q1 has 0 → j2 = 0!
      have hj2_0 : j2 = ⟨0, by omega⟩ := by
        have hi := hbal (qVarBos ⟨0, by omega⟩ (V.circ.genOf t ⟨0, by omega⟩))
        rw [negClkForm_detClk_at_qVar V.circ hk's', negClkForm_mainClk_at_qVar,
            ite_eq_right (show ¬(r.val < n) by omega), dite_eq_left hr2, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos] at hi
        have h0ne : (⟨0, by omega⟩ : Fin n) ≠ k' := by intro h; have := congrArg Fin.val h; simp at this; omega
        have hq1_0 : unitVec (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))
            (qVarBos ⟨0, by omega⟩ (V.circ.genOf t ⟨0, by omega⟩)) = 0 :=
          unitVec_ne_zero' (fun h => h0ne (qVarBos_inj h).1.symm)
        rw [hq1_0, ite_eq_left (show V.circ.genOf t ⟨0, by omega⟩ = V.circ.genOf ⟨r.val - n, by omega⟩ ⟨0, by omega⟩ from rfl)] at hi
        simp only [h0ne, false_and, show ¬(k'.val < (⟨0, by omega⟩ : Fin n).val) by change ¬(k'.val < 0); omega, ↓reduceIte] at hi
        have hu : unitVec (qVarBos j2 (V.circ.genOf t j2)) (qVarBos ⟨0, by omega⟩ (V.circ.genOf t ⟨0, by omega⟩)) = 1 := by omega
        unfold unitVec at hu
        have heq : qVarBos ⟨0, by omega⟩ (V.circ.genOf t ⟨0, by omega⟩) = qVarBos j2 (V.circ.genOf t j2) := by
          by_contra hne; rw [ite_eq_right hne] at hu; omega
        exact (qVarBos_inj heq).1.symm
      -- Now at qVar (n - 1) (f (n - 1)): detClk 1 1 has 1, mainClk has 0 (by V.hlast_adv), q1 has 0 (k' = 1 ≠ n-1), q2 has 0 (j2 = 0 ≠ n-1) → contradiction!
      let jlast : Fin n := ⟨n - 1, by omega⟩
      have hi_last := hbal (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast))
      rw [negClkForm_detClk_at_qVar V.circ hk's', negClkForm_mainClk_at_qVar,
          ite_eq_right (show ¬(r.val < n) by omega), dite_eq_left hr2, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos] at hi_last
      have hne_last := V.hlast_adv t ht_lt
      have hne1 : jlast ≠ k' := by intro h; have := congrArg Fin.val h; simp [jlast] at this; omega
      have hne2 : jlast ≠ j2 := by rw [hj2_0]; intro h; have := congrArg Fin.val h; simp [jlast] at this; omega
      have hu1 : unitVec (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
        unitVec_ne_zero' (fun h => hne1 (qVarBos_inj h).1.symm)
      have hu2 : unitVec (qVarBos j2 (V.circ.genOf t j2)) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
        unitVec_ne_zero' (fun h => hne2 (qVarBos_inj h).1.symm)
      rw [hu1, hu2, ite_eq_right (show ¬(V.circ.genOf (Fin.last L_circ) jlast = V.circ.genOf ⟨r.val - n, by omega⟩ jlast) from hne_last.symm)] at hi_last
      simp only [hne1, false_and, show k'.val < jlast.val by dsimp [jlast]; omega, and_self, ↓reduceIte] at hi_last
      omega
    · rw [isClkModeBos_locModeBos] at hc_out; cases hc_out
  -- Step 4: Both c_in = mainClk r and c_out = mainClk r' are in Stage 2!
  set t' : Fin (L_circ + 1) := ⟨r'.val - n, by omega⟩
  have hq1_not_det : ∀ k s, q1 ≠ detBosMode k s := fun k s hq => by
    subst hq; have hi := hbal (detVarBos (L_circ := L_circ) k s)
    rw [negClkForm_mainClk_detVar, negClkForm_mainClk_detVar, modeLinFormBos_detBosMode,
        modeLinFormBos_qModeBos, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)] at hi
    simp [unitVec] at hi
  obtain ⟨j1, m1, rail1, rfl⟩ : ∃ j1 m1 rail1, q1 = qModeBos j1 m1 rail1 := by
    rcases modeBos_cases q1 with ⟨a, b, c, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩
    · exact ⟨a, b, c, h⟩
    · exact absurd h (hq1_not_det a b)
    · rw [h, isClkModeBos_mainClkModeBos] at hq1_nc; cases hq1_nc
    · rw [h, isClkModeBos_detClkModeBos] at hq1_nc; cases hq1_nc
    · exact absurd h (hq1_not_loc a)
  -- Since c_out ≠ c_in (different channels), t' ≠ t and t' % 2 ≠ t % 2!
  have hpar_ne : t'.val % 2 ≠ t.val % 2 := by
    intro hpar
    have hneven := V.hn_even
    have hr_par : r'.val % 2 = r.val % 2 := by dsimp [t, t'] at hpar; omega
    have h1 : chanBos V.circ (mainClkModeBos r) = if r.val % 2 = 0 then 4 else 5 := by
      rw [chanBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by unfold totalStepsBos; omega)]
    have h2 : chanBos V.circ (mainClkModeBos r') = if r'.val % 2 = 0 then 4 else 5 := by
      rw [chanBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by unfold totalStepsBos; omega)]
    exact hch_ne (by rw [h1, h2, hr_par])
  -- Every qubit j' ≠ j2 has genOf t' j' = genOf t j'!
  have hother : ∀ j' : Fin n, j' ≠ j2 → V.circ.genOf t' j' = V.circ.genOf t j' := by
    intro j' hj'
    by_contra hne
    have hi := hbal (qVarBos j' (V.circ.genOf t j'))
    rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar,
        ite_eq_right (show ¬(r'.val < n) by omega), dite_eq_left hr'2,
        ite_eq_right (show ¬(r.val < n) by omega), dite_eq_left hr2,
        modeLinFormBos_qModeBos, modeLinFormBos_qModeBos] at hi
    rw [unitVec_ne_zero' (fun h => hj' (qVarBos_inj h).1.symm)] at hi
    have hq1_nn : 0 ≤ unitVec (qVarBos j1 m1) (qVarBos j' (V.circ.genOf t j')) := by
      unfold unitVec; split_ifs <;> norm_num
    rw [ite_eq_right (show ¬(V.circ.genOf t j' = V.circ.genOf ⟨r'.val - n, by omega⟩ j') from Ne.symm hne),
        ite_eq_left (show V.circ.genOf t j' = V.circ.genOf ⟨r.val - n, by omega⟩ j' from rfl)] at hi
    omega
  -- Therefore at most 1 qubit differs between t and t' → by 3-step distinctness |t' - t| ≤ 2 → |t' - t| = 1!
  have hcard_le1 : (Finset.univ.filter fun j' : Fin n => V.circ.genOf t j' ≠ V.circ.genOf t' j').card ≤ 1 := by
    have hsub : (Finset.univ.filter fun j' : Fin n => V.circ.genOf t j' ≠ V.circ.genOf t' j') ⊆ {j2} := by
      intro j' hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp only [Finset.mem_singleton]
      by_contra hne; exact hj' (hother j' hne).symm
    exact (Finset.card_le_card hsub).trans (by simp)
  have hdist : t'.val = t.val + 1 ∨ t.val = t'.val + 1 := by
    have hle2 : t'.val ≤ t.val + 2 ∧ t.val ≤ t'.val + 2 := by
      constructor
      · by_contra hgt
        have h3 := V.circ.hthree_step t t' (by omega)
        omega
      · by_contra hgt
        have h3 := V.circ.hthree_step t' t (by omega)
        have hsym : (Finset.univ.filter fun j' : Fin n => V.circ.genOf t' j' ≠ V.circ.genOf t j') =
            (Finset.univ.filter fun j' : Fin n => V.circ.genOf t j' ≠ V.circ.genOf t' j') := by
          ext j'; simp [ne_comm]
        rw [hsym] at h3; omega
    omega
  -- Also genOf t' j2 ≠ genOf t j2 (since step advances at least one qubit, and all j' ≠ j2 are unchanged!)
  have hj2_adv : V.circ.genOf t' j2 ≠ V.circ.genOf t j2 := by
    intro heq
    have hall : ∀ j' : Fin n, V.circ.genOf t' j' = V.circ.genOf t j' := fun j' => by
      by_cases h : j' = j2; subst h; exact heq; exact hother j' h
    rcases hdist with hfwd | hbwd
    · have hlt : t.val < L_circ := by omega
      have hts : (⟨t.val, hlt⟩ : Fin L_circ).succ = t' := Fin.ext (by simp; omega)
      have hcs : (⟨t.val, hlt⟩ : Fin L_circ).castSucc = t := Fin.ext rfl
      cases hg : V.circ.steps ⟨t.val, hlt⟩ with
      | H j0 =>
        have hgs := V.circ.hgen_step ⟨t.val, hlt⟩ j0; rw [hts, hcs, hg] at hgs
        have := congrArg Fin.val (hall j0); simp [BankedGate.actsOn] at hgs; omega
      | T j0 =>
        have hgs := V.circ.hgen_step ⟨t.val, hlt⟩ j0; rw [hts, hcs, hg] at hgs
        have := congrArg Fin.val (hall j0); simp [BankedGate.actsOn] at hgs; omega
      | Xfer j0 _ _ =>
        have hgs := V.circ.hgen_step ⟨t.val, hlt⟩ j0; rw [hts, hcs, hg] at hgs
        have := congrArg Fin.val (hall j0); simp [BankedGate.actsOn] at hgs; omega
      | CZ j0 _ _ =>
        have hgs := V.circ.hgen_step ⟨t.val, hlt⟩ j0; rw [hts, hcs, hg] at hgs
        have := congrArg Fin.val (hall j0); simp [BankedGate.actsOn] at hgs; omega
    · have hlt : t'.val < L_circ := by omega
      have hts : (⟨t'.val, hlt⟩ : Fin L_circ).succ = t := Fin.ext (by simp; omega)
      have hcs : (⟨t'.val, hlt⟩ : Fin L_circ).castSucc = t' := Fin.ext rfl
      cases hg : V.circ.steps ⟨t'.val, hlt⟩ with
      | H j0 =>
        have hgs := V.circ.hgen_step ⟨t'.val, hlt⟩ j0; rw [hts, hcs, hg] at hgs
        have := congrArg Fin.val (hall j0); simp [BankedGate.actsOn] at hgs; omega
      | T j0 =>
        have hgs := V.circ.hgen_step ⟨t'.val, hlt⟩ j0; rw [hts, hcs, hg] at hgs
        have := congrArg Fin.val (hall j0); simp [BankedGate.actsOn] at hgs; omega
      | Xfer j0 _ _ =>
        have hgs := V.circ.hgen_step ⟨t'.val, hlt⟩ j0; rw [hts, hcs, hg] at hgs
        have := congrArg Fin.val (hall j0); simp [BankedGate.actsOn] at hgs; omega
      | CZ j0 _ _ =>
        have hgs := V.circ.hgen_step ⟨t'.val, hlt⟩ j0; rw [hts, hcs, hg] at hgs
        have := congrArg Fin.val (hall j0); simp [BankedGate.actsOn] at hgs; omega
  -- Evaluate hbal at qVar j2 (genOf t' j2) to get j1 = j2 ∧ m1 = genOf t' j2!
  have hj1_eq : j1 = j2 ∧ m1 = V.circ.genOf t' j2 := by
    have hi := hbal (qVarBos j2 (V.circ.genOf t' j2))
    rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar,
        ite_eq_right (show ¬(r'.val < n) by omega), dite_eq_left hr'2,
        ite_eq_right (show ¬(r.val < n) by omega), dite_eq_left hr2,
        modeLinFormBos_qModeBos, modeLinFormBos_qModeBos] at hi
    rw [unitVec_ne_zero' (fun h => hj2_adv (qVarBos_inj h).2.symm)] at hi
    rw [ite_eq_left (show V.circ.genOf t' j2 = V.circ.genOf ⟨r'.val - n, by omega⟩ j2 from rfl),
        ite_eq_right (show ¬(V.circ.genOf t' j2 = V.circ.genOf ⟨r.val - n, by omega⟩ j2) from hj2_adv)] at hi
    have hu : unitVec (qVarBos j1 m1) (qVarBos j2 (V.circ.genOf t' j2)) = 1 := by omega
    unfold unitVec at hu
    have heq : qVarBos j2 (V.circ.genOf t' j2) = qVarBos j1 m1 := by
      by_contra hne; rw [ite_eq_right hne] at hu; omega
    obtain ⟨h1, h2⟩ := qVarBos_inj heq; exact ⟨h1.symm, h2.symm⟩
  refine ⟨hr1, hr2, t', j2, rail1, rail2, ?_, hdist, by rw [hj1_eq.1, hj1_eq.2], rfl, hother⟩
  congr 1; apply Fin.ext; dsimp [t']; omega

/-- **Helper 4 (6-wave resonance classification for `opCZ` and `opCZᴴ`):**
    Whenever `c_in = clkOfBos r x`, `c_out` is an active clock mode in the opposite bulk channel,
    and `(q1, q2, q3, q4)` are in either the forward `opCZ` channels (`C, A, D, B`) or the
    backward `opCZᴴ` channels (`A, C, B, D`) with `q2, q4` occupied in `encBos V.circ r x`,
    then `r` MUST lie in Stage 2 (`n ≤ r ≤ n + L_circ`), `c_out = mainClkModeBos (n + t')` with
    `|t' - (r - n)| = 1`, and `(q1, q2)`, `(q3, q4)` are the TWO distinct advancing qubits
    `(j2, j4)` of that `CZ` step! -/
lemma res6w_classify {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} {x : Fin n → Bool}
    {c_out q1 q2 q3 q4 : Fin (modesBos n L_circ)} {α_out α1 α2 α3 α4 : Fin 12}
    (hc_out : isClkModeBos c_out = true)
    (hq1_nc : isClkModeBos q1 = false) (hq2_nc : isClkModeBos q2 = false)
    (hq3_nc : isClkModeBos q3 = false) (hq4_nc : isClkModeBos q4 = false)
    (hη_out : etaBos V.circ α_out c_out ≠ 0)
    (hη1 : etaBos V.circ α1 q1 ≠ 0) (hη2 : etaBos V.circ α2 q2 ≠ 0)
    (hη3 : etaBos V.circ α3 q3 ≠ 0) (hη4 : etaBos V.circ α4 q4 ≠ 0)
    (hch_cz : ((α1 = 0 ∨ α1 = 1) ∧ (α2 = 6 ∨ α2 = 7) ∧ (α3 = 2 ∨ α3 = 3) ∧ (α4 = 8 ∨ α4 = 9)) ∨
              ((α1 = 6 ∨ α1 = 7) ∧ (α2 = 0 ∨ α2 = 1) ∧ (α3 = 8 ∨ α3 = 9) ∧ (α4 = 2 ∨ α4 = 3)))
    (hq2_occ : encBos V.circ r x q2 = true) (hq4_occ : encBos V.circ r x q4 = true)
    (hch_ne : chanBos V.circ c_out ≠ chanBos V.circ (clkOfBos r x))
    (hbal : ∀ i, negClkForm V.circ c_out i - negClkForm V.circ (clkOfBos r x) i =
      (modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) +
      (modeLinFormBos V.circ q3 i - modeLinFormBos V.circ q4 i)) :
    ∃ (h1 : n ≤ r.val) (h2 : r.val ≤ n + L_circ) (t' : Fin (L_circ + 1))
      (j2 j4 : Fin n) (rail1 rail2 rail3 rail4 : Bool),
      j2 ≠ j4 ∧
      c_out = mainClkModeBos ⟨n + t'.val, by unfold totalStepsBos; omega⟩ ∧
      ((t'.val = r.val - n + 1) ∨ (r.val - n = t'.val + 1)) ∧
      q1 = qModeBos j2 (V.circ.genOf t' j2) rail1 ∧
      q2 = qModeBos j2 (V.circ.genOf ⟨r.val - n, by omega⟩ j2) rail2 ∧
      q3 = qModeBos j4 (V.circ.genOf t' j4) rail3 ∧
      q4 = qModeBos j4 (V.circ.genOf ⟨r.val - n, by omega⟩ j4) rail4 ∧
      (∀ j' : Fin n, j' ≠ j2 → j' ≠ j4 → V.circ.genOf t' j' = V.circ.genOf ⟨r.val - n, by omega⟩ j') := by
  have hn4 : 4 ≤ n := V.hn_ge
  have hM_pos : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; omega
  have hchan1 : chanBos V.circ q1 = α1 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη1
  have hchan2 : chanBos V.circ q2 = α2 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη2
  have hchan3 : chanBos V.circ q3 = α3 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη3
  have hchan4 : chanBos V.circ q4 = α4 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη4
  have hq2_nl : ∀ α : Fin 10, q2 ≠ locModeBos α := fun α h => by rw [h, encBos_loc_false] at hq2_occ; cases hq2_occ
  have hq4_nl : ∀ α : Fin 10, q4 ≠ locModeBos α := fun α h => by rw [h, encBos_loc_false] at hq4_occ; cases hq4_occ
  have hnot_loc13 : (∀ α : Fin 10, q1 ≠ locModeBos α) ∧ (∀ α : Fin 10, q3 ≠ locModeBos α) := by
    have h0 : ∀ α : Fin 10, modeLinFormBos V.circ q1 (locVarBos (n := n) (L_circ := L_circ) α) +
        modeLinFormBos V.circ q3 (locVarBos (n := n) (L_circ := L_circ) α) = 0 := fun α => by
      have hi := hbal (locVarBos (n := n) (L_circ := L_circ) α)
      rw [negClkForm_at_locVar V.circ hc_out α, negClkForm_at_locVar V.circ (isClkModeBos_clkOfBos r x) α] at hi
      have hnl : ∀ q, isClkModeBos q = false → (∀ β : Fin 10, q ≠ locModeBos β) →
          modeLinFormBos V.circ q (locVarBos (n := n) (L_circ := L_circ) α) = 0 := fun q hnc hnl => by
        rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
        · rw [modeLinFormBos_qModeBos]; exact unitVec_ne_zero' (qVarBos_ne_locVarBos _ _ _)
        · rw [modeLinFormBos_detBosMode]; exact unitVec_ne_zero' (detVarBos_ne_locVarBos _ _ _)
        · rw [isClkModeBos_mainClkModeBos] at hnc; cases hnc
        · rw [isClkModeBos_detClkModeBos] at hnc; cases hnc
        · exact absurd rfl (hnl β)
      rw [hnl q2 hq2_nc hq2_nl, hnl q4 hq4_nc hq4_nl] at hi; omega
    have hnn : ∀ q, isClkModeBos q = false → ∀ i, 0 ≤ modeLinFormBos V.circ q i := fun q hnc i => by
      rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
      · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
      · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
      · rw [isClkModeBos_mainClkModeBos] at hnc; cases hnc
      · rw [isClkModeBos_detClkModeBos] at hnc; cases hnc
      · rw [modeLinFormBos_locModeBos]; unfold unitVec; split_ifs <;> norm_num
    constructor
    · intro α heq; have h1 := h0 α; rw [heq, modeLinFormBos_locModeBos] at h1
      have h3 := hnn q3 hq3_nc (locVarBos (n := n) (L_circ := L_circ) α); simp [unitVec] at h1; omega
    · intro α heq; have h1 := h0 α; rw [heq, modeLinFormBos_locModeBos] at h1
      have h1' := hnn q1 hq1_nc (locVarBos (n := n) (L_circ := L_circ) α); simp [unitVec] at h1; omega
  obtain ⟨hq1_nl, hq3_nl⟩ := hnot_loc13
  have hsum_eq : ∑ i, negClkForm V.circ c_out i = ∑ i, negClkForm V.circ (clkOfBos r x) i := by
    have h := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hbal i)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        modeLinFormBos_nonclk_sum V.circ hq1_nc, modeLinFormBos_nonclk_sum V.circ hq2_nc,
        modeLinFormBos_nonclk_sum V.circ hq3_nc, modeLinFormBos_nonclk_sum V.circ hq4_nc] at h
    omega
  -- Helper: any mode in channel ∈ {6, 7, 8, 9} (not loc) is qModeBos j m rail with m ≠ 0 and m ≠ f j
  have hAB_mode : ∀ (p : Fin (modesBos n L_circ)) (α : Fin 12),
      isClkModeBos p = false → (∀ β : Fin 10, p ≠ locModeBos β) → chanBos V.circ p = α →
      (α = 6 ∨ α = 7 ∨ α = 8 ∨ α = 9) →
      ∃ j m rail, p = qModeBos j m rail ∧ m ≠ 0 ∧ m ≠ V.circ.genOf (Fin.last L_circ) j := by
    intro p α hp_nc hp_nl hch hα
    rcases modeBos_cases p with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨a, rfl⟩ | ⟨k, s, rfl⟩ | ⟨β, rfl⟩
    · rw [chanBos_qModeBos] at hch
      have hneC : V.circ.genBank j m ≠ QBank.C := by
        intro hc; rw [hc] at hch; cases rail <;> simp [bosBankOrb] at hch <;> rcases hα with h | h | h | h <;> rw [h] at hch <;> cases hch
      refine ⟨j, m, rail, rfl, fun hm0 => hneC ?_, fun hmf => hneC ?_⟩
      · subst hm0; have := V.circ.hgenBank_eq 0 j; have h0j : V.circ.genOf 0 j = 0 := Fin.ext (V.circ.hgen0 j); rw [h0j, V.circ.hbank0, V.hinit_C] at this; exact this
      · subst hmf; rw [V.circ.hgenBank_eq, V.hfin_C]
    · rw [chanBos_detBosMode] at hch; rcases hα with h | h | h | h <;> rw [h] at hch <;> cases hch
    · rw [isClkModeBos_mainClkModeBos] at hp_nc; cases hp_nc
    · rw [isClkModeBos_detClkModeBos] at hp_nc; cases hp_nc
    · exact absurd rfl (hp_nl β)
  -- Step 1: Prove r is in Stage 2 (n ≤ r ≤ n + L_circ)!
  have hr_stage2 : n ≤ r.val ∧ r.val ≤ n + L_circ := by
    by_contra hnot
    have hoff : r.val < n ∨ n + L_circ < r.val := by omega
    -- Off Stage 2, every occupied non-clock mode is either qModeBos j 0, qModeBos j (f j) (Bank C), or detBosMode (chan 2)!
    -- So NO occupied mode can be in channel 6, 7, 8, 9!
    have hocc_not_AB : ∀ (q : Fin (modesBos n L_circ)) (α : Fin 12),
        encBos V.circ r x q = true → isClkModeBos q = false → chanBos V.circ q = α →
        ¬(α = 6 ∨ α = 7 ∨ α = 8 ∨ α = 9) := by
      intro q α hq_o hq_nc hch hAB
      have hnl : ∀ β : Fin 10, q ≠ locModeBos β := fun β h => by rw [h, encBos_loc_false] at hq_o; cases hq_o
      obtain ⟨j, m, rail, rfl, hm0, hmf⟩ := hAB_mode q α hq_nc hnl hch hAB
      unfold encBos at hq_o
      have hnc : qModeBos j m rail ≠ clkOfBos r x := fun h => by
        have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
      rw [ite_eq_right hnc] at hq_o
      rcases hoff with hr1 | hr3
      · rw [dite_eq_left hr1] at hq_o; simp only [decide_eq_true_eq] at hq_o
        obtain ⟨j', _, h⟩ := hq_o; exact hm0 (qModeBos_inj h).2.1
      · rw [dite_eq_right (show ¬(r.val < n) by omega), dite_eq_right (show ¬(r.val ≤ n + L_circ) by omega)] at hq_o
        cases hf : firstOne x with
        | none =>
          rw [hf] at hq_o; simp only [decide_eq_true_eq] at hq_o; obtain ⟨j', _, h⟩ := hq_o
          obtain ⟨rfl, rfl, _⟩ := qModeBos_inj h; exact hmf rfl
        | some k =>
          rw [hf] at hq_o; dsimp only at hq_o; split_ifs at hq_o
          · simp only [decide_eq_true_eq] at hq_o
            rcases hq_o with h | h | ⟨j', _, h⟩ | ⟨u, _, _, h⟩
            · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj h; exact hmf rfl
            · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj h; exact hmf rfl
            · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj h; exact hmf rfl
            · have h1 := qModeBos_lt j m rail; have h2 := (detBosMode_bounds (L_circ := L_circ) k u).1
              rw [h] at h1; omega
          · simp only [decide_eq_true_eq] at hq_o; obtain ⟨j', _, h⟩ := hq_o
            obtain ⟨rfl, rfl, _⟩ := qModeBos_inj h; exact hmf rfl
    rcases hch_cz with ⟨_, hα2, _, _⟩ | ⟨hα1, hα2, hα3, hα4⟩
    · exact hocc_not_AB q2 α2 hq2_occ hq2_nc hchan2 (by rcases hα2 with h | h <;> simp [h])
    · -- Backward CZ off Stage 2: α1 ∈ {6,7}, α2 ∈ {0,1}, α3 ∈ {8,9}, α4 ∈ {2,3}!
      -- Occupied q4 in channel {2, 3} off Stage 2 MUST be detBosMode k u (only possible on detour track detClk k s with k < u ≤ s)!
      obtain ⟨k, s, u, hdet, hks, hku, hus, rfl⟩ :
          ∃ (k s u : Fin n), clkOfBos r x = detClkModeBos k s ∧ k.val ≤ s.val ∧
            k.val < u.val ∧ u.val ≤ s.val ∧ q4 = detBosMode k u := by
        have hq4_not_q : ∀ j m rail, q4 = qModeBos j m rail → False := fun j m rail h => by
          subst h; rw [chanBos_qModeBos] at hchan4
          have hneC : V.circ.genBank j m ≠ QBank.C := by
            intro hc; rw [hc] at hchan4
            cases rail <;> simp [bosBankOrb] at hchan4 <;> rcases hα4 with h | h <;> rw [h] at hchan4 <;> cases hchan4
          unfold encBos at hq4_occ
          have hnc : qModeBos j m rail ≠ clkOfBos r x := fun h => by
            have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
          rw [ite_eq_right hnc] at hq4_occ
          rcases hoff with hr1 | hr3
          · rw [dite_eq_left hr1] at hq4_occ; simp only [decide_eq_true_eq] at hq4_occ
            obtain ⟨j', _, heq⟩ := hq4_occ; obtain ⟨rfl, rfl, _⟩ := qModeBos_inj heq
            have := V.circ.hgenBank_eq 0 j; have h0j : V.circ.genOf 0 j = 0 := Fin.ext (V.circ.hgen0 j); rw [h0j, V.circ.hbank0, V.hinit_C] at this; exact hneC this
          · rw [dite_eq_right (show ¬(r.val < n) by omega), dite_eq_right (show ¬(r.val ≤ n + L_circ) by omega)] at hq4_occ
            cases hf : firstOne x with
            | none =>
              rw [hf] at hq4_occ; simp only [decide_eq_true_eq] at hq4_occ; obtain ⟨j', _, heq⟩ := hq4_occ
              obtain ⟨rfl, rfl, _⟩ := qModeBos_inj heq; exact hneC (by rw [V.circ.hgenBank_eq, V.hfin_C])
            | some k =>
              rw [hf] at hq4_occ; dsimp only at hq4_occ; split_ifs at hq4_occ
              · simp only [decide_eq_true_eq] at hq4_occ
                rcases hq4_occ with heq | heq | ⟨j', _, heq⟩ | ⟨u, _, _, heq⟩
                · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj heq; exact hneC (by rw [V.circ.hgenBank_eq, V.hfin_C])
                · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj heq; exact hneC (by rw [V.circ.hgenBank_eq, V.hfin_C])
                · obtain ⟨rfl, rfl, _⟩ := qModeBos_inj heq; exact hneC (by rw [V.circ.hgenBank_eq, V.hfin_C])
                · have h1 := qModeBos_lt j m rail; have h2 := (detBosMode_bounds (L_circ := L_circ) k u).1
                  rw [heq] at h1; omega
              · simp only [decide_eq_true_eq] at hq4_occ; obtain ⟨j', _, heq⟩ := hq4_occ
                obtain ⟨rfl, rfl, _⟩ := qModeBos_inj heq; exact hneC (by rw [V.circ.hgenBank_eq, V.hfin_C])
        obtain ⟨kd, ud, rfl⟩ : ∃ kd ud, q4 = detBosMode kd ud := by
          rcases modeBos_cases q4 with ⟨a, b, c, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨β, h⟩
          · exact absurd h (hq4_not_q a b c)
          · exact ⟨a, b, h⟩
          · rw [h, isClkModeBos_mainClkModeBos] at hq4_nc; cases hq4_nc
          · rw [h, isClkModeBos_detClkModeBos] at hq4_nc; cases hq4_nc
          · exact absurd h (hq4_nl β)
        unfold encBos at hq4_occ
        have hnc : detBosMode (L_circ := L_circ) kd ud ≠ clkOfBos r x := fun h => by
          have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_detBosMode] at this; cases this
        rw [ite_eq_right hnc] at hq4_occ
        rcases hoff with hr1 | hr3
        · rw [dite_eq_left hr1] at hq4_occ; simp only [decide_eq_true_eq] at hq4_occ
          obtain ⟨j', _, h⟩ := hq4_occ
          have h1 := (detBosMode_bounds (L_circ := L_circ) kd ud).1; have h2 := qModeBos_lt (L_circ := L_circ) j' 0 false
          rw [h] at h1; omega
        · rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hq4_occ
          cases hf : firstOne x with
          | none =>
            rw [hf] at hq4_occ; simp only [decide_eq_true_eq] at hq4_occ
            obtain ⟨j', _, h⟩ := hq4_occ
            have h1 := (detBosMode_bounds (L_circ := L_circ) kd ud).1
            have h2 := qModeBos_lt j' (V.circ.genOf (Fin.last L_circ) j') (x j')
            rw [h] at h1; omega
          | some k =>
            rw [hf] at hq4_occ; dsimp only at hq4_occ; split_ifs at hq4_occ with hk
            · simp only [decide_eq_true_eq] at hq4_occ
              rcases hq4_occ with h | h | ⟨j', _, h⟩ | ⟨u, hku, hus, h⟩
              · have h1 := (detBosMode_bounds (L_circ := L_circ) kd ud).1; have h2 := qModeBos_lt k (V.circ.genOf (Fin.last L_circ) k) false; rw [h] at h1; omega
              · have h1 := (detBosMode_bounds (L_circ := L_circ) kd ud).1; have h2 := qModeBos_lt k (V.circ.genOf (Fin.last L_circ) k) true; rw [h] at h1; omega
              · have h1 := (detBosMode_bounds (L_circ := L_circ) kd ud).1; have h2 := qModeBos_lt j' (V.circ.genOf (Fin.last L_circ) j') (x j'); rw [h] at h1; omega
              · obtain ⟨h1, h2⟩ := detBosMode_inj h; subst h1; subst h2
                refine ⟨kd, ⟨r.val - (n + L_circ) - 1, by have := r.isLt; unfold totalStepsBos at this; omega⟩, ud, ?_, by simp; omega, hku, hus, rfl⟩
                unfold clkOfBos; rw [dite_eq_left hr3, hf]; dsimp only; rw [ite_eq_left hk]
            · simp only [decide_eq_true_eq] at hq4_occ
              obtain ⟨j', _, h⟩ := hq4_occ
              have h1 := (detBosMode_bounds (L_circ := L_circ) kd ud).1; have h2 := qModeBos_lt j' (V.circ.genOf (Fin.last L_circ) j') (x j')
              rw [h] at h1; omega
      -- Now q1 ∈ Bank A (m1 ≠ 0, f j1) and q3 ∈ Bank B (m3 ≠ 0, f j3), and clkOfBos r x = detClk k s with k < u ≤ s (so k < n - 1)!
      obtain ⟨j1, m1, rail1, rfl, hm1_0, hm1_f⟩ := hAB_mode q1 α1 hq1_nc hq1_nl hchan1 (by rcases hα1 with h | h <;> simp [h])
      obtain ⟨j3, m3, rail3, rfl, hm3_0, hm3_f⟩ := hAB_mode q3 α3 hq3_nc hq3_nl hchan3 (by rcases hα3 with h | h <;> simp [h])
      rw [hdet] at hbal hsum_eq
      -- q2 is occupied on detClk k s in channel {0, 1}, so q2 = qModeBos j2 (f j2) _ (hence var(q2) ≠ qVar j1 m1)!
      have hq2_ne_v1 : modeLinFormBos V.circ q2 (qVarBos j1 m1) = 0 := by
        rcases modeBos_cases q2 with ⟨j2, m2, rail2, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
        · rw [modeLinFormBos_qModeBos]; apply unitVec_ne_zero'; intro heq
          obtain ⟨h1, h2⟩ := qVarBos_inj heq
          subst h1; subst h2
          rw [chanBos_qModeBos] at hchan2
          have hq2_C : V.circ.genBank j2 m2 = QBank.C := by
            rcases hα2 with rfl | rfl <;>
              (cases hb : V.circ.genBank j2 m2 <;> cases rail2 <;> simp [bosBankOrb, hb] at hchan2 ⊢ <;>
                first | rfl | exact absurd hchan2 (by decide))
          rw [chanBos_qModeBos, hq2_C] at hchan1
          rcases hα1 with rfl | rfl <;>
            (cases rail1 <;> simp [bosBankOrb] at hchan1 <;> exact absurd hchan1 (by decide))
        · rw [modeLinFormBos_detBosMode]; exact unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm
        · rw [isClkModeBos_mainClkModeBos] at hq2_nc; cases hq2_nc
        · rw [isClkModeBos_detClkModeBos] at hq2_nc; cases hq2_nc
        · exact absurd rfl (hq2_nl β)
      -- At qVar j1 m1: negClkForm c_out ≥ 1 → c_out MUST be Stage 2 mainClk r' with r' - n < L_circ!
      have hcout_v1 : 1 ≤ negClkForm V.circ c_out (qVarBos j1 m1) := by
        have hi := hbal (qVarBos j1 m1)
        rw [negClkForm_detClk_at_qVar V.circ hks, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
            modeLinFormBos_detBosMode, hq2_ne_v1, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm] at hi
        have hdet0 : (if j1 = k ∧ m1 = V.circ.genOf (Fin.last L_circ) k then (2 : ℤ)
            else if k.val < j1.val ∧ m1 = V.circ.genOf (Fin.last L_circ) j1 then 1 else 0) = 0 := by
          by_cases hj : j1 = k; subst hj; simp [hm1_f]; simp [hj, hm1_f]
        have hq3_nn : 0 ≤ unitVec (qVarBos j3 m3) (qVarBos j1 m1) := by unfold unitVec; split_ifs <;> norm_num
        rw [hdet0] at hi; simp [unitVec] at hi; omega
      obtain ⟨r', rfl, hr'1, hr'2, hr'_lt⟩ : ∃ r' : Fin (totalStepsBos n L_circ + 1),
          c_out = mainClkModeBos r' ∧ n ≤ r'.val ∧ r'.val ≤ n + L_circ ∧ r'.val - n < L_circ := by
        rcases modeBos_cases c_out with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨r', rfl⟩ | ⟨k', s', rfl⟩ | ⟨α, rfl⟩
        · rw [isClkModeBos_qModeBos] at hc_out; cases hc_out
        · rw [isClkModeBos_detBosMode] at hc_out; cases hc_out
        · rw [negClkForm_mainClk_at_qVar] at hcout_v1
          by_cases ha : r'.val < n
          · rw [ite_eq_left ha] at hcout_v1; simp [hm1_0] at hcout_v1
          · by_cases hb : r'.val ≤ n + L_circ
            · rw [ite_eq_right ha, dite_eq_left hb] at hcout_v1
              have hmeq : m1 = V.circ.genOf ⟨r'.val - n, by omega⟩ j1 := by
                by_contra hne; rw [ite_eq_right hne] at hcout_v1; omega
              have hlt : r'.val - n < L_circ := by
                by_contra hge
                have hlast : (⟨r'.val - n, by omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ := Fin.ext (by simp; omega)
                rw [hlast] at hmeq; exact hm1_f hmeq
              exact ⟨r', rfl, by omega, hb, hlt⟩
            · rw [ite_eq_right ha, dite_eq_right hb] at hcout_v1; simp [hm1_f] at hcout_v1
        · have hk's' := detClk_le_of_etaBos_ne_zero V.circ hη_out
          rw [negClkForm_detClk_at_qVar V.circ hk's'] at hcout_v1
          by_cases hj : j1 = k'; subst hj; simp [hm1_f] at hcout_v1; simp [hj, hm1_f] at hcout_v1
        · rw [isClkModeBos_locModeBos] at hc_out; cases hc_out
      -- At qVar k (f k): detClk has 2, mainClk ≤ 1, q1 and q3 have 0 (≠ f) → modeLinFormBos q2 = unitVec (qVar k (f k))!
      have hi_k := hbal (qVarBos k (V.circ.genOf (Fin.last L_circ) k))
      rw [negClkForm_detClk_at_qVar V.circ hks, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
          modeLinFormBos_detBosMode, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm] at hi_k
      have hq1_k : unitVec (qVarBos j1 m1) (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) = 0 :=
        unitVec_ne_zero' (fun h => hm1_f (by have := qVarBos_inj h; rw [this.1]; exact this.2))
      have hq3_k : unitVec (qVarBos j3 m3) (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) = 0 :=
        unitVec_ne_zero' (fun h => hm3_f (by have := qVarBos_inj h; rw [this.1]; exact this.2))
      have hle1_k := (negClkForm_mainClk_le_one V.circ r' (qVarBos k (V.circ.genOf (Fin.last L_circ) k))).2
      rw [hq1_k, hq3_k] at hi_k; simp only [and_self, ↓reduceIte] at hi_k
      have hq2_k : modeLinFormBos V.circ q2 (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) = 1 := by
        have hle : modeLinFormBos V.circ q2 (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) ≤ 1 := by
          rcases modeBos_cases q2 with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
          · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
          · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
          · rw [isClkModeBos_mainClkModeBos] at hq2_nc; cases hq2_nc
          · rw [isClkModeBos_detClkModeBos] at hq2_nc; cases hq2_nc
          · exact absurd rfl (hq2_nl β)
        omega
      have hq2_eq : modeLinFormBos V.circ q2 = unitVec (qVarBos k (V.circ.genOf (Fin.last L_circ) k)) := by
        rcases modeBos_cases q2 with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
        · rw [modeLinFormBos_qModeBos] at hq2_k ⊢; unfold unitVec at hq2_k
          have heq : qVarBos k (V.circ.genOf (Fin.last L_circ) k) = qVarBos a b := by
            by_contra hne; rw [ite_eq_right hne] at hq2_k; omega
          rw [heq]
        · rw [modeLinFormBos_detBosMode, unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm] at hq2_k; omega
        · rw [isClkModeBos_mainClkModeBos] at hq2_nc; cases hq2_nc
        · rw [isClkModeBos_detClkModeBos] at hq2_nc; cases hq2_nc
        · exact absurd rfl (hq2_nl β)
      -- Now at qVar (n - 1) (f (n - 1)): k < u ≤ s < n → k < n - 1, so detClk has 1, mainClk has 0 (V.hlast_adv), q1/q2/q3/q4 all 0!
      let jlast : Fin n := ⟨n - 1, by omega⟩
      have hk_lt_last : k.val < jlast.val := by dsimp [jlast]; have := u.isLt; omega
      have hjk_ne : jlast ≠ k := by intro h; rw [h] at hk_lt_last; exact lt_irrefl _ hk_lt_last
      have hi_last := hbal (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast))
      rw [negClkForm_mainClk_at_qVar, ite_eq_right (by omega), dite_eq_left hr'2,
          negClkForm_detClk_at_qVar V.circ hks, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
          modeLinFormBos_detBosMode, hq2_eq] at hi_last
      have hu1 : unitVec (qVarBos j1 m1) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
        unitVec_ne_zero' (fun h => hm1_f (by have := qVarBos_inj h; rw [this.1]; exact this.2))
      have hu2 : unitVec (qVarBos k (V.circ.genOf (Fin.last L_circ) k))
          (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
        unitVec_ne_zero' (fun h => hjk_ne (qVarBos_inj h).1.symm)
      have hu3 : unitVec (qVarBos j3 m3) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
        unitVec_ne_zero' (fun h => hm3_f (by have := qVarBos_inj h; rw [this.1]; exact this.2))
      have hu4 : unitVec (detVarBos k u) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
        unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm
      rw [hu1, hu2, hu3, hu4] at hi_last
      have hne_adv := V.hlast_adv ⟨r'.val - n, by omega⟩ hr'_lt
      simp only [show V.circ.genOf (Fin.last L_circ) jlast ≠ V.circ.genOf ⟨r'.val - n, by omega⟩ jlast from hne_adv.symm,
        hjk_ne, false_and, hk_lt_last, and_self, ↓reduceIte] at hi_last
      omega
  -- Step 2: Now r is in Stage 2 (n ≤ r ≤ n + L_circ), so clkOfBos r x = mainClkModeBos r and sum = n!
  obtain ⟨hr1, hr2⟩ := hr_stage2
  have hclk_eq : clkOfBos r x = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right (by omega)]
  rw [hclk_eq] at hbal hsum_eq hch_ne
  rw [negClkForm_mainClk_sum V.circ r, ite_eq_right (by omega), ite_eq_left hr2] at hsum_eq
  have hr_sub : r.val - n < L_circ + 1 := by omega
  obtain ⟨j2, rail2, rfl⟩ : ∃ j2 rail2, q2 = qModeBos j2 (V.circ.genOf ⟨r.val - n, hr_sub⟩ j2) rail2 := by
    unfold encBos at hq2_occ
    have hnc : q2 ≠ clkOfBos r x := fun h => by
      have := isClkModeBos_clkOfBos r x; rw [← h, hq2_nc] at this; cases this
    rw [ite_eq_right hnc, dite_eq_right (by omega), dite_eq_left hr2] at hq2_occ
    simp only [decide_eq_true_eq] at hq2_occ
    obtain ⟨j2, hj2⟩ := hq2_occ; exact ⟨j2, x j2, hj2⟩
  obtain ⟨j4, rail4, rfl⟩ : ∃ j4 rail4, q4 = qModeBos j4 (V.circ.genOf ⟨r.val - n, hr_sub⟩ j4) rail4 := by
    unfold encBos at hq4_occ
    have hnc : q4 ≠ clkOfBos r x := fun h => by
      have := isClkModeBos_clkOfBos r x; rw [← h, hq4_nc] at this; cases this
    rw [ite_eq_right hnc, dite_eq_right (by omega), dite_eq_left hr2] at hq4_occ
    simp only [decide_eq_true_eq] at hq4_occ
    obtain ⟨j4, hj4⟩ := hq4_occ; exact ⟨j4, x j4, hj4⟩
  set t : Fin (L_circ + 1) := ⟨r.val - n, hr_sub⟩
  -- Note j2 ≠ j4 because α2 and α4 are disjoint banks!
  have hj24 : j2 ≠ j4 := by
    intro h; subst h
    rw [chanBos_qModeBos] at hchan2 hchan4
    rcases hch_cz with ⟨_, h2, _, h4⟩ | ⟨_, h2, _, h4⟩ <;>
      rcases h2 with rfl | rfl <;> rcases h4 with rfl | rfl <;>
      cases hbk : V.circ.genBank j2 (V.circ.genOf t j2) <;> cases rail2 <;> cases rail4 <;>
      simp [bosBankOrb, hbk] at hchan2 hchan4 <;>
      first | exact absurd hchan2 (by decide) | exact absurd hchan4 (by decide)
  -- Step 3: Prove c_out = mainClkModeBos r' with n ≤ r' ≤ n + L_circ!
  obtain ⟨r', rfl, hr'1, hr'2⟩ : ∃ r' : Fin (totalStepsBos n L_circ + 1),
      c_out = mainClkModeBos r' ∧ n ≤ r'.val ∧ r'.val ≤ n + L_circ := by
    rcases modeBos_cases c_out with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨r', rfl⟩ | ⟨k', s', rfl⟩ | ⟨α, rfl⟩
    · rw [isClkModeBos_qModeBos] at hc_out; cases hc_out
    · rw [isClkModeBos_detBosMode] at hc_out; cases hc_out
    · rw [negClkForm_mainClk_sum] at hsum_eq
      by_cases ha : r'.val < n
      · rw [ite_eq_left ha] at hsum_eq; omega
      · by_cases hb : r'.val ≤ n + L_circ
        · exact ⟨r', rfl, by omega, hb⟩
        · rw [ite_eq_right ha, ite_eq_right hb] at hsum_eq; unfold totalStepsBos at hsum_eq; omega
    · exfalso
      -- c_out = detClkModeBos k' s' (k' ≤ s') with weight n:
      have hk's' := detClk_le_of_etaBos_ne_zero V.circ hη_out
      rcases hch_cz with ⟨hα1, hα2, hα3, hα4⟩ | ⟨hα1, hα2, hα3, hα4⟩
      · -- Forward CZ: α1 ∈ {0,1} (C), α2 ∈ {6,7} (A), α3 ∈ {2,3} (D / detBosMode), α4 ∈ {8,9} (B)
        -- Since α2 ∈ {6, 7}, t < L_circ!
        have ht_lt : t.val < L_circ := by
          by_contra hge
          have hlast : t = Fin.last L_circ := Fin.ext (by simp; omega)
          rw [hlast, chanBos_qModeBos, V.circ.hgenBank_eq, V.hfin_C] at hchan2
          cases rail2 <;> simp [bosBankOrb] at hchan2 <;> rcases hα2 with h | h <;> rw [h] at hchan2 <;> cases hchan2
        -- Check q3 (channel {2, 3}): cannot be qModeBos (since genBank = D ≠ C, so var(q3) ∉ detClk, yet coeff ≥ 1!)
        have hq3_det : ∃ kd ud, q3 = detBosMode kd ud := by
          rcases modeBos_cases q3 with ⟨j3, m3, rail3, rfl⟩ | ⟨kd, ud, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
          · exfalso
            rw [chanBos_qModeBos] at hchan3
            have hneC : V.circ.genBank j3 m3 ≠ QBank.C := by
              intro hc; rw [hc] at hchan3
              cases rail3 <;> simp [bosBankOrb] at hchan3 <;> rcases hα3 with h | h <;> rw [h] at hchan3 <;> cases hchan3
            have hm3_f : m3 ≠ V.circ.genOf (Fin.last L_circ) j3 := fun h => hneC (by rw [h, V.circ.hgenBank_eq, V.hfin_C])
            -- Also var(q3) ≠ var(q2) and ≠ var(q4) (different banks D vs A, B!)
            have hne_q2 : qVarBos j3 m3 ≠ qVarBos j2 (V.circ.genOf t j2) := by
              intro h; obtain ⟨rfl, rfl⟩ := qVarBos_inj h
              rw [chanBos_qModeBos] at hchan2
              rcases hα3 with rfl | rfl <;> rcases hα2 with rfl | rfl <;>
                cases hb : V.circ.genBank j3 (V.circ.genOf t j3) <;> cases rail3 <;> cases rail2 <;>
                simp [bosBankOrb, hb] at hchan3 hchan2 <;>
                first | exact absurd hchan3 (by decide) | exact absurd hchan2 (by decide)
            have hne_q4 : qVarBos j3 m3 ≠ qVarBos j4 (V.circ.genOf t j4) := by
              intro h; obtain ⟨rfl, rfl⟩ := qVarBos_inj h
              rw [chanBos_qModeBos] at hchan4
              rcases hα3 with rfl | rfl <;> rcases hα4 with rfl | rfl <;>
                cases hb : V.circ.genBank j3 (V.circ.genOf t j3) <;> cases rail3 <;> cases rail4 <;>
                simp [bosBankOrb, hb] at hchan3 hchan4 <;>
                first | exact absurd hchan3 (by decide) | exact absurd hchan4 (by decide)
            have hi := hbal (qVarBos j3 m3)
            rw [negClkForm_detClk_at_qVar V.circ hk's', modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
                modeLinFormBos_qModeBos, unitVec_ne_zero' hne_q2.symm, unitVec_ne_zero' hne_q4.symm] at hi
            have hdet0 : (if j3 = k' ∧ m3 = V.circ.genOf (Fin.last L_circ) k' then (2 : ℤ)
                else if k'.val < j3.val ∧ m3 = V.circ.genOf (Fin.last L_circ) j3 then 1 else 0) = 0 := by
              by_cases hj : j3 = k'; subst hj; simp [hm3_f]; simp [hj, hm3_f]
            have hnn1 : 0 ≤ modeLinFormBos V.circ q1 (qVarBos j3 m3) := by
              rcases modeBos_cases q1 with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
              · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
              · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
              · rw [isClkModeBos_mainClkModeBos] at hq1_nc; cases hq1_nc
              · rw [isClkModeBos_detClkModeBos] at hq1_nc; cases hq1_nc
              · exact absurd rfl (hq1_nl β)
            have hnn_m := (negClkForm_mainClk_le_one V.circ r (qVarBos j3 m3)).1
            rw [hdet0] at hi; simp [unitVec] at hi; omega
          · exact ⟨kd, ud, rfl⟩
          · rw [isClkModeBos_mainClkModeBos] at hq3_nc; cases hq3_nc
          · rw [isClkModeBos_detClkModeBos] at hq3_nc; cases hq3_nc
          · exact absurd rfl (hq3_nl β)
        obtain ⟨kd, ud, rfl⟩ := hq3_det
        -- Also q1 ∈ {0, 1} is NOT detBosMode (chan 2)!
        have hq1_not_det : ∀ a b, q1 ≠ detBosMode a b := fun a b h => by
          subst h; rw [chanBos_detBosMode] at hchan1; rcases hα1 with h | h <;> rw [h] at hchan1 <;> cases hchan1
        -- Therefore at most 1 detVar exists in detClk k' s' → s' - k' ≤ 1!
        have hs'_le : s'.val ≤ k'.val + 1 := by
          by_contra hgt
          have h1 : k'.val < k'.val + 1 ∧ k'.val + 1 ≤ s'.val := by omega
          have h2 : k'.val < s'.val ∧ s'.val ≤ s'.val := by omega
          have hu1 := hbal (detVarBos (L_circ := L_circ) k' ⟨k'.val + 1, by omega⟩)
          have hu2 := hbal (detVarBos (L_circ := L_circ) k' s')
          rw [negClkForm_detClk_at_detVar V.circ hk's', negClkForm_mainClk_detVar,
              modeLinFormBos_detBosMode, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
              unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _), unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)] at hu1 hu2
          have hq1_0 : ∀ a b, modeLinFormBos V.circ q1 (detVarBos (L_circ := L_circ) a b) = 0 := fun a b => by
            rcases modeBos_cases q1 with ⟨j1, m1, r1, rfl⟩ | ⟨c, d, rfl⟩ | ⟨c, rfl⟩ | ⟨c, d, rfl⟩ | ⟨β, rfl⟩
            · rw [modeLinFormBos_qModeBos]; exact unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)
            · exact absurd rfl (hq1_not_det c d)
            · rw [isClkModeBos_mainClkModeBos] at hq1_nc; cases hq1_nc
            · rw [isClkModeBos_detClkModeBos] at hq1_nc; cases hq1_nc
            · exact absurd rfl (hq1_nl β)
          rw [hq1_0] at hu1; rw [hq1_0] at hu2
          simp only [show k'.val < (⟨k'.val + 1, by omega⟩ : Fin n).val by simp,
            show (⟨k'.val + 1, by omega⟩ : Fin n).val ≤ s'.val by simp; omega,
            show k'.val < s'.val by omega, le_rfl, and_self, ↓reduceIte] at hu1 hu2
          have he1 : detVarBos (L_circ := L_circ) k' ⟨k'.val + 1, by omega⟩ = detVarBos (L_circ := L_circ) kd ud := by
            unfold unitVec at hu1; by_contra hne; rw [ite_eq_right hne] at hu1; omega
          have he2 : detVarBos (L_circ := L_circ) k' s' = detVarBos (L_circ := L_circ) kd ud := by
            unfold unitVec at hu2; by_contra hne; rw [ite_eq_right hne] at hu2; omega
          have hfin := (detVarBos_inj (he1.trans he2.symm)).2
          have := congrArg Fin.val hfin; simp at this; omega
        -- Weight n = n + 1 + s' - 2*k' → 2*k' = s' + 1 → k' = 2 ∧ s' = 3 (since s' ≥ k' and s' ≤ k' + 1, if s' = k' then k' = 1 and at detVar kd ud we get 0 = 1!)
        rw [negClkForm_detClk_sum V.circ hk's'] at hsum_eq
        have hs'_gt : k'.val < s'.val := by
          by_contra hle
          have hs_eq : s' = k' := Fin.ext (by omega)
          have hi := hbal (detVarBos (L_circ := L_circ) kd ud)
          rw [hs_eq, negClkForm_detClk_at_detVar V.circ le_rfl, negClkForm_mainClk_detVar,
              modeLinFormBos_detBosMode, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
              unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _), unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)] at hi
          have hq1_0 : modeLinFormBos V.circ q1 (detVarBos (L_circ := L_circ) kd ud) = 0 := by
            rcases modeBos_cases q1 with ⟨j1, m1, r1, rfl⟩ | ⟨c, d, rfl⟩ | ⟨c, rfl⟩ | ⟨c, d, rfl⟩ | ⟨β, rfl⟩
            · rw [modeLinFormBos_qModeBos]; exact unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)
            · exact absurd rfl (hq1_not_det c d)
            · rw [isClkModeBos_mainClkModeBos] at hq1_nc; cases hq1_nc
            · rw [isClkModeBos_detClkModeBos] at hq1_nc; cases hq1_nc
            · exact absurd rfl (hq1_nl β)
          rw [hq1_0] at hi; simp [unitVec] at hi
        have hk'_2 : k'.val = 2 := by omega
        -- For i ∈ {0, 1}: detClk 2 s' has 0, mainClk has 1 → {j2, j4} = {0, 1}!
        have hmem01 : ∀ i : Fin n, i.val < 2 → i = j2 ∨ i = j4 := by
          intro i hi_lt
          have hi := hbal (qVarBos i (V.circ.genOf t i))
          rw [negClkForm_detClk_at_qVar V.circ hk's', negClkForm_mainClk_at_qVar,
              ite_eq_right (show ¬(r.val < n) by omega), dite_eq_left hr2,
              modeLinFormBos_detBosMode, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
              unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm] at hi
          have hdet0 : (if i = k' ∧ V.circ.genOf t i = V.circ.genOf (Fin.last L_circ) k' then (2 : ℤ)
              else if k'.val < i.val ∧ V.circ.genOf t i = V.circ.genOf (Fin.last L_circ) i then 1 else 0) = 0 := by
            have h1 : i ≠ k' := by intro h; rw [h] at hi_lt; omega
            have h2 : ¬(k'.val < i.val) := by omega
            simp [h1, h2]
          have hq1_nn : 0 ≤ modeLinFormBos V.circ q1 (qVarBos i (V.circ.genOf t i)) := by
            rcases modeBos_cases q1 with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
            · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
            · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
            · rw [isClkModeBos_mainClkModeBos] at hq1_nc; cases hq1_nc
            · rw [isClkModeBos_detClkModeBos] at hq1_nc; cases hq1_nc
            · exact absurd rfl (hq1_nl β)
          rw [hdet0, ite_eq_left (show V.circ.genOf t i = V.circ.genOf ⟨r.val - n, by omega⟩ i from rfl)] at hi
          by_contra hnot; push Not at hnot
          rw [unitVec_ne_zero' (fun h => hnot.1 (qVarBos_inj h).1.symm),
              unitVec_ne_zero' (fun h => hnot.2 (qVarBos_inj h).1.symm)] at hi
          omega
        have hj2_lt2 : j2.val < 2 ∧ j4.val < 2 := by
          have h0 := hmem01 ⟨0, by omega⟩ (by simp)
          have h1 := hmem01 ⟨1, by omega⟩ (by simp)
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
          · exfalso; have := congrArg Fin.val (h0.trans h1.symm); simp at this
          · rw [← h0, ← h1]; simp
          · rw [← h0, ← h1]; simp
          · exfalso; have := congrArg Fin.val (h0.trans h1.symm); simp at this
        -- Also at qVar k' (f k'), detClk has 2 → q1 = qModeBos k' (f k')!
        have hq1_k' : modeLinFormBos V.circ q1 = unitVec (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) := by
          have hi := hbal (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))
          rw [negClkForm_detClk_at_qVar V.circ hk's', modeLinFormBos_detBosMode,
              modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
              unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm] at hi
          have hle1 := (negClkForm_mainClk_le_one V.circ r (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))).2
          have hnn2 : 0 ≤ unitVec (qVarBos j2 (V.circ.genOf t j2)) (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) := by
            unfold unitVec; split_ifs <;> norm_num
          have hnn4 : 0 ≤ unitVec (qVarBos j4 (V.circ.genOf t j4)) (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) := by
            unfold unitVec; split_ifs <;> norm_num
          simp only [and_self, ↓reduceIte] at hi
          have h1 : 1 ≤ modeLinFormBos V.circ q1 (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) := by omega
          rcases modeBos_cases q1 with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
          · rw [modeLinFormBos_qModeBos] at h1 ⊢; unfold unitVec at h1
            have heq : qVarBos k' (V.circ.genOf (Fin.last L_circ) k') = qVarBos a b := by
              by_contra hne; rw [ite_eq_right hne] at h1; omega
            rw [heq]
          · exact absurd rfl (hq1_not_det a b)
          · rw [isClkModeBos_mainClkModeBos] at hq1_nc; cases hq1_nc
          · rw [isClkModeBos_detClkModeBos] at hq1_nc; cases hq1_nc
          · exact absurd rfl (hq1_nl β)
        -- Now at qVar (n - 1) (f (n - 1)): k' = 2 < n - 1 (since n ≥ 4 and s' = 3 < n → n ≥ 4), detClk has 1, mainClk has 0 (V.hlast_adv), q1/q2/q3/q4 all 0!
        let jlast : Fin n := ⟨n - 1, by omega⟩
        have hk'_lt_last : k'.val < jlast.val := by dsimp [jlast]; have := s'.isLt; omega
        have hi_last := hbal (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast))
        rw [negClkForm_detClk_at_qVar V.circ hk's', negClkForm_mainClk_at_qVar,
            ite_eq_right (show ¬(r.val < n) by omega), dite_eq_left hr2, hq1_k', modeLinFormBos_detBosMode,
            modeLinFormBos_qModeBos, modeLinFormBos_qModeBos] at hi_last
        have hne_k' : jlast ≠ k' := by intro h; rw [h] at hk'_lt_last; exact lt_irrefl _ hk'_lt_last
        have hne_j2 : jlast ≠ j2 := by intro h; have := congrArg Fin.val h; simp [jlast] at this; omega
        have hne_j4 : jlast ≠ j4 := by intro h; have := congrArg Fin.val h; simp [jlast] at this; omega
        have hu1 : unitVec (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
          unitVec_ne_zero' (fun h => hne_k' (qVarBos_inj h).1.symm)
        have hu2 : unitVec (qVarBos j2 (V.circ.genOf t j2)) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
          unitVec_ne_zero' (fun h => hne_j2 (qVarBos_inj h).1.symm)
        have hu3 : unitVec (detVarBos (L_circ := L_circ) kd ud) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
          unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _).symm
        have hu4 : unitVec (qVarBos j4 (V.circ.genOf t j4)) (qVarBos jlast (V.circ.genOf (Fin.last L_circ) jlast)) = 0 :=
          unitVec_ne_zero' (fun h => hne_j4 (qVarBos_inj h).1.symm)
        rw [hu1, hu2, hu3, hu4] at hi_last
        have hne_adv : V.circ.genOf (Fin.last L_circ) jlast ≠ V.circ.genOf ⟨r.val - n, by omega⟩ jlast := (V.hlast_adv t ht_lt).symm
        simp only [hne_k', false_and, hk'_lt_last, and_self, hne_adv, ↓reduceIte] at hi_last
        omega
      · -- Backward CZ (α1 ∈ {6,7}, α3 ∈ {8,9}): BOTH q1 and q3 are in Banks A, B (so m1 ≠ f j1, m3 ≠ f j3)!
        -- At qVar k' (f k'), detClk has 2, mainClk ≤ 1, q1 and q3 have 0 → 2 - 1 ≤ 0, impossible!
        obtain ⟨j1, m1, rail1, rfl, _, hm1_f⟩ := hAB_mode q1 α1 hq1_nc hq1_nl hchan1 (by rcases hα1 with h | h <;> simp [h])
        obtain ⟨j3, m3, rail3, rfl, _, hm3_f⟩ := hAB_mode q3 α3 hq3_nc hq3_nl hchan3 (by rcases hα3 with h | h <;> simp [h])
        have hi := hbal (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))
        rw [negClkForm_detClk_at_qVar V.circ hk's', modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
            modeLinFormBos_qModeBos, modeLinFormBos_qModeBos] at hi
        have hu1 : unitVec (qVarBos j1 m1) (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) = 0 :=
          unitVec_ne_zero' (fun h => hm1_f (by have := qVarBos_inj h; rw [this.1]; exact this.2))
        have hu3 : unitVec (qVarBos j3 m3) (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) = 0 :=
          unitVec_ne_zero' (fun h => hm3_f (by have := qVarBos_inj h; rw [this.1]; exact this.2))
        rw [hu1, hu3] at hi
        have hle1 := (negClkForm_mainClk_le_one V.circ r (qVarBos k' (V.circ.genOf (Fin.last L_circ) k'))).2
        have hnn2 : 0 ≤ unitVec (qVarBos j2 (V.circ.genOf t j2)) (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) := by
          unfold unitVec; split_ifs <;> norm_num
        have hnn4 : 0 ≤ unitVec (qVarBos j4 (V.circ.genOf t j4)) (qVarBos k' (V.circ.genOf (Fin.last L_circ) k')) := by
          unfold unitVec; split_ifs <;> norm_num
        simp only [and_self, ↓reduceIte] at hi; omega
    · rw [isClkModeBos_locModeBos] at hc_out; cases hc_out
  -- Step 4: Both c_in = mainClk r and c_out = mainClk r' are in Stage 2!
  set t' : Fin (L_circ + 1) := ⟨r'.val - n, by omega⟩
  have hnot_det13 : (∀ a b, q1 ≠ detBosMode a b) ∧ (∀ a b, q3 ≠ detBosMode a b) := by
    have h0 : ∀ a b, modeLinFormBos V.circ q1 (detVarBos (L_circ := L_circ) a b) +
        modeLinFormBos V.circ q3 (detVarBos (L_circ := L_circ) a b) = 0 := fun a b => by
      have hi := hbal (detVarBos (L_circ := L_circ) a b)
      rw [negClkForm_mainClk_detVar, negClkForm_mainClk_detVar, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
          unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _), unitVec_ne_zero' (qVarBos_ne_detVarBos _ _ _ _)] at hi
      omega
    have hnn : ∀ q, isClkModeBos q = false → ∀ i, 0 ≤ modeLinFormBos V.circ q i := fun q hnc i => by
      rcases modeBos_cases q with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨β, rfl⟩
      · rw [modeLinFormBos_qModeBos]; unfold unitVec; split_ifs <;> norm_num
      · rw [modeLinFormBos_detBosMode]; unfold unitVec; split_ifs <;> norm_num
      · rw [isClkModeBos_mainClkModeBos] at hnc; cases hnc
      · rw [isClkModeBos_detClkModeBos] at hnc; cases hnc
      · rw [modeLinFormBos_locModeBos]; unfold unitVec; split_ifs <;> norm_num
    constructor
    · intro a b h; have h1 := h0 a b; rw [h, modeLinFormBos_detBosMode] at h1
      have h3 := hnn q3 hq3_nc (detVarBos (L_circ := L_circ) a b); simp [unitVec] at h1; omega
    · intro a b h; have h1 := h0 a b; rw [h, modeLinFormBos_detBosMode] at h1
      have h1' := hnn q1 hq1_nc (detVarBos (L_circ := L_circ) a b); simp [unitVec] at h1; omega
  obtain ⟨j1, m1, rail1, rfl⟩ : ∃ j1 m1 rail1, q1 = qModeBos j1 m1 rail1 := by
    rcases modeBos_cases q1 with ⟨a, b, c, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩
    · exact ⟨a, b, c, h⟩
    · exact absurd h (hnot_det13.1 a b)
    · rw [h, isClkModeBos_mainClkModeBos] at hq1_nc; cases hq1_nc
    · rw [h, isClkModeBos_detClkModeBos] at hq1_nc; cases hq1_nc
    · exact absurd h (hq1_nl a)
  obtain ⟨j3, m3, rail3, rfl⟩ : ∃ j3 m3 rail3, q3 = qModeBos j3 m3 rail3 := by
    rcases modeBos_cases q3 with ⟨a, b, c, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩
    · exact ⟨a, b, c, h⟩
    · exact absurd h (hnot_det13.2 a b)
    · rw [h, isClkModeBos_mainClkModeBos] at hq3_nc; cases hq3_nc
    · rw [h, isClkModeBos_detClkModeBos] at hq3_nc; cases hq3_nc
    · exact absurd h (hq3_nl a)
  -- Opposite parity between t' and t
  have hpar_ne : t'.val % 2 ≠ t.val % 2 := by
    intro hpar
    have hneven := V.hn_even
    have hr_par : r'.val % 2 = r.val % 2 := by dsimp [t, t'] at hpar; omega
    have h1 : chanBos V.circ (mainClkModeBos r) = if r.val % 2 = 0 then 4 else 5 := by
      rw [chanBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by unfold totalStepsBos; omega)]
    have h2 : chanBos V.circ (mainClkModeBos r') = if r'.val % 2 = 0 then 4 else 5 := by
      rw [chanBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by unfold totalStepsBos; omega)]
    exact hch_ne (by rw [h1, h2, hr_par])
  -- Every j' ∉ {j2, j4} has genOf t' j' = genOf t j'!
  have hother : ∀ j' : Fin n, j' ≠ j2 → j' ≠ j4 → V.circ.genOf t' j' = V.circ.genOf t j' := by
    intro j' hj'2 hj'4
    by_contra hne
    have hi := hbal (qVarBos j' (V.circ.genOf t j'))
    rw [negClkForm_mainClk_at_qVar, negClkForm_mainClk_at_qVar,
        ite_eq_right (show ¬(r'.val < n) by omega), dite_eq_left hr'2,
        ite_eq_right (show ¬(r.val < n) by omega), dite_eq_left hr2,
        modeLinFormBos_qModeBos, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos] at hi
    have hu2 : unitVec (qVarBos j2 (V.circ.genOf t j2)) (qVarBos j' (V.circ.genOf t j')) = 0 :=
      unitVec_ne_zero' (fun h => hj'2 (qVarBos_inj h).1.symm)
    have hu4 : unitVec (qVarBos j4 (V.circ.genOf t j4)) (qVarBos j' (V.circ.genOf t j')) = 0 :=
      unitVec_ne_zero' (fun h => hj'4 (qVarBos_inj h).1.symm)
    rw [hu2, hu4] at hi
    have hnn1 : 0 ≤ unitVec (qVarBos j1 m1) (qVarBos j' (V.circ.genOf t j')) := by unfold unitVec; split_ifs <;> norm_num
    have hnn3 : 0 ≤ unitVec (qVarBos j3 m3) (qVarBos j' (V.circ.genOf t j')) := by unfold unitVec; split_ifs <;> norm_num
    rw [ite_eq_right (show ¬(V.circ.genOf t j' = V.circ.genOf ⟨r'.val - n, by omega⟩ j') from Ne.symm hne),
        ite_eq_left (show V.circ.genOf t j' = V.circ.genOf ⟨r.val - n, by omega⟩ j' from rfl)] at hi
    omega
  -- At most 2 qubits differ → by 3-step distinctness |t' - t| ≤ 2 → |t' - t| = 1!
  have hcard_le2 : (Finset.univ.filter fun j' : Fin n => V.circ.genOf t j' ≠ V.circ.genOf t' j').card ≤ 2 := by
    have hsub : (Finset.univ.filter fun j' : Fin n => V.circ.genOf t j' ≠ V.circ.genOf t' j') ⊆ {j2, j4} := by
      intro j' hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot; exact hj' (hother j' hnot.1 hnot.2).symm
    exact (Finset.card_le_card hsub).trans (by exact Finset.card_le_two)
  have hdist : t'.val = t.val + 1 ∨ t.val = t'.val + 1 := by
    have hle2 : t'.val ≤ t.val + 2 ∧ t.val ≤ t'.val + 2 := by
      constructor
      · by_contra hgt; have h3 := V.circ.hthree_step t t' (by omega); omega
      · by_contra hgt; have h3 := V.circ.hthree_step t' t (by omega)
        have hsym : (Finset.univ.filter fun j' : Fin n => V.circ.genOf t' j' ≠ V.circ.genOf t j') =
            (Finset.univ.filter fun j' : Fin n => V.circ.genOf t j' ≠ V.circ.genOf t' j') := by
          ext j'; simp [ne_comm]
        rw [hsym] at h3; omega
    omega
  -- Also q1 and q3 cannot have same bank as q2/q4: qVar j1 m1 ≠ qVar j2 (genOf t j2) and ≠ qVar j4 (genOf t j4),
  -- and similarly for q3! Thus BOTH qVar j1 m1 and qVar j3 m3 must appear in negClkForm (mainClk r') and NOT in negClkForm (mainClk r),
  -- which forces {j1, j3} = {j2, j4} and by channel compatibility (C↔A, D↔B) forces j1 = j2 and j3 = j4!
  have hq1_in_r' : negClkForm V.circ (mainClkModeBos r') (qVarBos j1 m1) = 1 ∧
      (j1 = j2 ∨ j1 = j4) ∧ m1 = V.circ.genOf t' j1 := by
    have hne2 : qVarBos j1 m1 ≠ qVarBos j2 (V.circ.genOf t j2) := by
      intro h; obtain ⟨rfl, rfl⟩ := qVarBos_inj h; rw [chanBos_qModeBos] at hchan1 hchan2
      rcases hch_cz with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ <;>
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
        cases hb : V.circ.genBank j1 (V.circ.genOf t j1) <;> cases rail1 <;> cases rail2 <;>
        simp [bosBankOrb, hb] at hchan1 hchan2 <;>
        first | exact absurd hchan1 (by decide) | exact absurd hchan2 (by decide)
    have hne4 : qVarBos j1 m1 ≠ qVarBos j4 (V.circ.genOf t j4) := by
      intro h; obtain ⟨rfl, rfl⟩ := qVarBos_inj h; rw [chanBos_qModeBos] at hchan1 hchan4
      rcases hch_cz with ⟨h1, _, _, h4⟩ | ⟨h1, _, _, h4⟩ <;>
        rcases h1 with rfl | rfl <;> rcases h4 with rfl | rfl <;>
        cases hb : V.circ.genBank j1 (V.circ.genOf t j1) <;> cases rail1 <;> cases rail4 <;>
        simp [bosBankOrb, hb] at hchan1 hchan4 <;>
        first | exact absurd hchan1 (by decide) | exact absurd hchan4 (by decide)
    have hi := hbal (qVarBos j1 m1)
    rw [modeLinFormBos_qModeBos, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
        unitVec_ne_zero' hne2.symm, unitVec_ne_zero' hne4.symm] at hi
    have hnn3 : 0 ≤ unitVec (qVarBos j3 m3) (qVarBos j1 m1) := by unfold unitVec; split_ifs <;> norm_num
    have hle1 := negClkForm_mainClk_le_one V.circ r' (qVarBos j1 m1)
    have hnn_r := (negClkForm_mainClk_le_one V.circ r (qVarBos j1 m1)).1
    simp only [unitVec, ↓reduceIte] at hi
    have h1 : negClkForm V.circ (mainClkModeBos r') (qVarBos j1 m1) = 1 := by omega
    have h0 : negClkForm V.circ (mainClkModeBos r) (qVarBos j1 m1) = 0 := by omega
    rw [negClkForm_mainClk_at_qVar, ite_eq_right (by omega), dite_eq_left hr'2] at h1
    rw [negClkForm_mainClk_at_qVar, ite_eq_right (by omega), dite_eq_left hr2] at h0
    have hm1_eq : m1 = V.circ.genOf t' j1 := by by_contra hne; rw [ite_eq_right hne] at h1; omega
    have hm1_ne : m1 ≠ V.circ.genOf t j1 := by intro heq; rw [ite_eq_left heq] at h0; omega
    have hj_mem : j1 = j2 ∨ j1 = j4 := by
      by_contra hnot; push Not at hnot
      exact hm1_ne (hm1_eq.trans (hother j1 hnot.1 hnot.2))
    exact ⟨by rw [negClkForm_mainClk_at_qVar, ite_eq_right (by omega), dite_eq_left hr'2, ite_eq_left hm1_eq], hj_mem, hm1_eq⟩
  have hq3_in_r' : negClkForm V.circ (mainClkModeBos r') (qVarBos j3 m3) = 1 ∧
      (j3 = j2 ∨ j3 = j4) ∧ m3 = V.circ.genOf t' j3 := by
    have hne2 : qVarBos j3 m3 ≠ qVarBos j2 (V.circ.genOf t j2) := by
      intro h; obtain ⟨rfl, rfl⟩ := qVarBos_inj h; rw [chanBos_qModeBos] at hchan3 hchan2
      rcases hch_cz with ⟨_, h2, h3, _⟩ | ⟨_, h2, h3, _⟩ <;>
        rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
        cases hb : V.circ.genBank j3 (V.circ.genOf t j3) <;> cases rail3 <;> cases rail2 <;>
        simp [bosBankOrb, hb] at hchan3 hchan2 <;>
        first | exact absurd hchan3 (by decide) | exact absurd hchan2 (by decide)
    have hne4 : qVarBos j3 m3 ≠ qVarBos j4 (V.circ.genOf t j4) := by
      intro h; obtain ⟨rfl, rfl⟩ := qVarBos_inj h; rw [chanBos_qModeBos] at hchan3 hchan4
      rcases hch_cz with ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩ <;>
        rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;>
        cases hb : V.circ.genBank j3 (V.circ.genOf t j3) <;> cases rail3 <;> cases rail4 <;>
        simp [bosBankOrb, hb] at hchan3 hchan4 <;>
        first | exact absurd hchan3 (by decide) | exact absurd hchan4 (by decide)
    have hi := hbal (qVarBos j3 m3)
    rw [modeLinFormBos_qModeBos, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
        unitVec_ne_zero' hne2.symm, unitVec_ne_zero' hne4.symm] at hi
    have hnn1 : 0 ≤ unitVec (qVarBos j1 m1) (qVarBos j3 m3) := by unfold unitVec; split_ifs <;> norm_num
    have hle1 := negClkForm_mainClk_le_one V.circ r' (qVarBos j3 m3)
    have hnn_r := (negClkForm_mainClk_le_one V.circ r (qVarBos j3 m3)).1
    simp only [unitVec, ↓reduceIte] at hi
    have h1 : negClkForm V.circ (mainClkModeBos r') (qVarBos j3 m3) = 1 := by omega
    have h0 : negClkForm V.circ (mainClkModeBos r) (qVarBos j3 m3) = 0 := by omega
    rw [negClkForm_mainClk_at_qVar, ite_eq_right (by omega), dite_eq_left hr'2] at h1
    rw [negClkForm_mainClk_at_qVar, ite_eq_right (by omega), dite_eq_left hr2] at h0
    have hm3_eq : m3 = V.circ.genOf t' j3 := by by_contra hne; rw [ite_eq_right hne] at h1; omega
    have hm3_ne : m3 ≠ V.circ.genOf t j3 := by intro heq; rw [ite_eq_left heq] at h0; omega
    have hj_mem : j3 = j2 ∨ j3 = j4 := by
      by_contra hnot; push Not at hnot
      exact hm3_ne (hm3_eq.trans (hother j3 hnot.1 hnot.2))
    exact ⟨by rw [negClkForm_mainClk_at_qVar, ite_eq_right (by omega), dite_eq_left hr'2, ite_eq_left hm3_eq], hj_mem, hm3_eq⟩
  -- Moreover j1 ≠ j3 (disjoint channels α1 vs α3), and in the step between t and t' (which must be CZ because 2 distinct qubits advance!),
  -- bank transition matches (A→C, B→D) or (C→A, D→B), so j1 = j2 and j3 = j4!
  have hj13 : j1 ≠ j3 := by
    intro h; subst h
    have hm13 : m1 = m3 := hq1_in_r'.2.2.trans hq3_in_r'.2.2.symm
    subst hm13; rw [chanBos_qModeBos] at hchan1 hchan3
    rcases hch_cz with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩ <;>
      rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      cases hb : V.circ.genBank j1 m1 <;> cases rail1 <;> cases rail3 <;>
      simp [bosBankOrb, hb] at hchan1 hchan3 <;>
      first | exact absurd hchan1 (by decide) | exact absurd hchan3 (by decide)
  -- Helper: show j1 = j2 (by checking that bank of j1 at t and t' is a valid CZ pair {A,C} or {B,D}, never {A,D} or {B,C}!)
  have hj1_eq_j2 : j1 = j2 := by
    rcases hq1_in_r'.2.1 with h | h
    · exact h
    · exfalso; subst h
      -- Then j1 = j4 has bank α1 at t' and bank α4 at t: either (C, B) or (A, D), IMPOSSIBLE for any BankedGate!
      have hbk_t' : V.circ.bankOf t' j1 = V.circ.genBank j1 m1 := by rw [hq1_in_r'.2.2, V.circ.hgenBank_eq]
      have hbk_t : V.circ.bankOf t j1 = V.circ.genBank j1 (V.circ.genOf t j1) := (V.circ.hgenBank_eq t j1).symm
      rw [chanBos_qModeBos, ← hbk_t'] at hchan1
      rw [chanBos_qModeBos, ← hbk_t] at hchan4
      have hbank_pair : (V.circ.bankOf t' j1 = .C ∧ V.circ.bankOf t j1 = .B) ∨
          (V.circ.bankOf t' j1 = .A ∧ V.circ.bankOf t j1 = .D) := by
        rcases hch_cz with ⟨h1, _, _, h4⟩ | ⟨h1, _, _, h4⟩
        · left; constructor
          · rcases h1 with rfl | rfl <;> cases hb : V.circ.bankOf t' j1 <;> cases rail1 <;>
              simp [bosBankOrb, hb] at hchan1 ⊢ <;> exact absurd hchan1 (by decide)
          · rcases h4 with rfl | rfl <;> cases hb : V.circ.bankOf t j1 <;> cases rail4 <;>
              simp [bosBankOrb, hb] at hchan4 ⊢ <;> exact absurd hchan4 (by decide)
        · right; constructor
          · rcases h1 with rfl | rfl <;> cases hb : V.circ.bankOf t' j1 <;> cases rail1 <;>
              simp [bosBankOrb, hb] at hchan1 ⊢ <;> exact absurd hchan1 (by decide)
          · rcases h4 with rfl | rfl <;> cases hb : V.circ.bankOf t j1 <;> cases rail4 <;>
              simp [bosBankOrb, hb] at hchan4 ⊢ <;> exact absurd hchan4 (by decide)
      -- Neither (B ↔ C) nor (A ↔ D) is a valid 1-step bank transition for ANY valid BankedGate!
      have hno_step : ∀ (s : Fin L_circ),
          ¬((V.circ.bankOf s.succ j1 = .C ∧ V.circ.bankOf s.castSucc j1 = .B) ∨
            (V.circ.bankOf s.succ j1 = .B ∧ V.circ.bankOf s.castSucc j1 = .C) ∨
            (V.circ.bankOf s.succ j1 = .A ∧ V.circ.bankOf s.castSucc j1 = .D) ∨
            (V.circ.bankOf s.succ j1 = .D ∧ V.circ.bankOf s.castSucc j1 = .A)) := by
        intro s hbad
        have hstep := V.circ.hbank_step s j1
        have hval := V.circ.hvalid s
        cases hg : V.circ.steps s with
        | H a =>
          rw [hg] at hstep hval; simp only [BankedGate.validAt] at hval; simp only [BankedGate.nextBank] at hstep
          by_cases hj : j1 = a
          · subst hj; rw [ite_eq_left rfl] at hstep
            rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              (rw [h1] at hstep; rw [h2] at hval; cases hstep; try cases hval)
          · rw [ite_eq_right hj] at hstep
            rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hstep <;> cases hstep
        | T a =>
          rw [hg] at hstep hval; simp only [BankedGate.validAt] at hval; simp only [BankedGate.nextBank] at hstep
          by_cases hj : j1 = a
          · subst hj; rw [ite_eq_left rfl] at hstep
            rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              (rw [h1] at hstep; rw [h2] at hval; cases hstep; try cases hval)
          · rw [ite_eq_right hj] at hstep
            rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hstep <;> cases hstep
        | Xfer a src dst =>
          rw [hg] at hstep hval; simp only [BankedGate.validAt] at hval; simp only [BankedGate.nextBank] at hstep
          by_cases hj : j1 = a
          · subst hj; rw [ite_eq_left rfl] at hstep
            rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals (rw [h1] at hstep; rw [h2] at hval; subst hstep; rw [← hval.1] at hval; simp [validXfer] at hval)
          · rw [ite_eq_right hj] at hstep
            rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hstep <;> cases hstep
        | CZ a b hne =>
          rw [hg] at hstep hval; simp only [BankedGate.validAt] at hval; simp only [BankedGate.nextBank] at hstep
          cases hev : (s.val % 2 == 0) <;> rw [hev] at hstep hval
          · simp only [Bool.false_eq_true, ↓reduceIte] at hstep hval
            by_cases hja : j1 = a
            · subst hja; rw [ite_eq_left rfl] at hstep
              rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (rw [h1] at hstep; rw [h2] at hval; cases hstep; try cases hval.1)
            · by_cases hjb : j1 = b
              · subst hjb; rw [ite_eq_right hja, ite_eq_left rfl] at hstep
                rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  (rw [h1] at hstep; rw [h2] at hval; cases hstep; try cases hval.2)
              · rw [ite_eq_right hja, ite_eq_right hjb] at hstep
                rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hstep <;> cases hstep
          · simp only [↓reduceIte] at hstep hval
            by_cases hja : j1 = a
            · subst hja; rw [ite_eq_left rfl] at hstep
              rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (rw [h1] at hstep; rw [h2] at hval; cases hstep; try cases hval.1)
            · by_cases hjb : j1 = b
              · subst hjb; rw [ite_eq_right hja, ite_eq_left rfl] at hstep
                rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  (rw [h1] at hstep; rw [h2] at hval; cases hstep; try cases hval.2)
              · rw [ite_eq_right hja, ite_eq_right hjb] at hstep
                rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hstep <;> cases hstep
      rcases hdist with hfwd | hbwd
      · have hlt : t.val < L_circ := by omega
        let s : Fin L_circ := ⟨t.val, hlt⟩
        have hs1 : s.succ = t' := Fin.ext (by change s.val + 1 = t'.val; dsimp [s]; omega)
        have hs0 : s.castSucc = t := Fin.ext rfl
        rw [← hs1, ← hs0] at hbank_pair
        exact hno_step s (by rcases hbank_pair with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)))
      · have hlt : t'.val < L_circ := by omega
        let s : Fin L_circ := ⟨t'.val, hlt⟩
        have hs1 : s.succ = t := Fin.ext (by change s.val + 1 = t.val; dsimp [s]; omega)
        have hs0 : s.castSucc = t' := Fin.ext rfl
        rw [← hs1, ← hs0] at hbank_pair
        exact hno_step s (by rcases hbank_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨h2, h1⟩); exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
  have hj3_eq_j4 : j3 = j4 := by
    rcases hq3_in_r'.2.1 with h | h
    · exfalso; exact hj13 (hj1_eq_j2.trans h.symm)
    · exact h
  refine ⟨hr1, hr2, t', j2, j4, rail1, rail2, rail3, rail4, hj24, ?_, hdist,
    by rw [hj1_eq_j2] at hq1_in_r'; rw [hj1_eq_j2, hq1_in_r'.2.2], rfl,
    by rw [hj3_eq_j4] at hq3_in_r'; rw [hj3_eq_j4, hq3_in_r'.2.2], rfl, hother⟩
  congr 1; apply Fin.ext; dsimp [t']; omega

/-! ### Part 4c-2: Conserved Energy `encBos_energy`, Exact Resonant Action on `bosStageVec`, & Ideal Green's Function -/

/-- For any energy assignment satisfying the 4-wave equivalence, the two rails `false` and `true`
    of `qModeBos j m` have the exact same integer energy `k`. -/
lemma k_qModeBos_rail_eq {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (k : Fin (modesBos n L_circ) → ℕ)
    (hk4 : ∀ c1 c2 q1 q2 : Fin (modesBos n L_circ),
      isClkModeBos c1 = true → isClkModeBos c2 = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      (((k c1 : ℤ) - k c2) + ((k q1 : ℤ) - k q2) = 0 ↔
        ∀ i, (modeLinFormBos C c1 i - modeLinFormBos C c2 i) +
             (modeLinFormBos C q1 i - modeLinFormBos C q2 i) = 0))
    (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    k (qModeBos j m rail) = k (qModeBos j m false) := by
  have hiff := hk4 (mainClkModeBos 0) (mainClkModeBos 0) (qModeBos j m rail) (qModeBos j m false)
    (isClkModeBos_mainClkModeBos 0) (isClkModeBos_mainClkModeBos 0)
    (isClkModeBos_qModeBos j m rail) (isClkModeBos_qModeBos j m false)
  have hlin : ∀ i, (modeLinFormBos C (mainClkModeBos 0) i - modeLinFormBos C (mainClkModeBos 0) i) +
      (modeLinFormBos C (qModeBos j m rail) i - modeLinFormBos C (qModeBos j m false) i) = 0 := fun i => by
    rw [modeLinFormBos_qModeBos, modeLinFormBos_qModeBos]; ring
  have hz := hiff.mpr hlin
  omega

/-- Generic integer sum over `encBos` when flipping a subset of distinct modes. -/
private lemma sum_ite_update_true {N : ℕ} (f : Fin N → ℤ) (c : Fin N → Bool) (p : Fin N) (hc : c p = false) :
    (∑ q : Fin N, if Function.update c p true q then f q else 0) =
      (∑ q : Fin N, if c q then f q else 0) + f p := by
  rw [← Finset.add_sum_erase Finset.univ (fun q => if Function.update c p true q then f q else 0) (Finset.mem_univ p),
      ← Finset.add_sum_erase Finset.univ (fun q => if c q then f q else 0) (Finset.mem_univ p)]
  simp only [Function.update_self, ↓reduceIte, hc, Bool.false_eq_true, zero_add]
  have hrest : ∑ q ∈ Finset.univ.erase p, (if Function.update c p true q then f q else 0) =
      ∑ q ∈ Finset.univ.erase p, (if c q then f q else 0) :=
    Finset.sum_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [hrest, add_comm]

private lemma sum_ite_update_false {N : ℕ} (f : Fin N → ℤ) (c : Fin N → Bool) (p : Fin N) (hc : c p = true) :
    (∑ q : Fin N, if Function.update c p false q then f q else 0) =
      (∑ q : Fin N, if c q then f q else 0) - f p := by
  rw [← Finset.add_sum_erase Finset.univ (fun q => if Function.update c p false q then f q else 0) (Finset.mem_univ p),
      ← Finset.add_sum_erase Finset.univ (fun q => if c q then f q else 0) (Finset.mem_univ p)]
  simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, zero_add, hc]
  have hrest : ∑ q ∈ Finset.univ.erase p, (if Function.update c p false q then f q else 0) =
      ∑ q ∈ Finset.univ.erase p, (if c q then f q else 0) :=
    Finset.sum_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [hrest]; ring

/-- Helper: `encBos` update for Stage 1 (`r < n`), valid on `x = fun _ => false` (and any `x` up to `r < n`, where `encBos` doesn't depend on `x`!). -/
lemma encBos_stage1_succ {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} (hr : r.val < n) (x : Fin n → Bool) :
    encBos C ⟨r.val + 1, by unfold totalStepsBos; omega⟩ (fun _ => false) =
      Function.update (Function.update (Function.update (encBos C r x)
        (mainClkModeBos r) false) (mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩) true)
        (qModeBos ⟨r.val, hr⟩ 0 false) true := by
  funext p
  have hr1 : ¬(n + L_circ < r.val) := by omega
  have hr1' : ¬(n + L_circ < r.val + 1) := by omega
  have hclk_r : clkOfBos r x = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right hr1]
  have hclk_r1 : clkOfBos (n := n) (L_circ := L_circ) ⟨r.val + 1, by unfold totalStepsBos; omega⟩ (fun _ => false) =
      mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ := by
    unfold clkOfBos; exact dite_eq_right (by change ¬(n + L_circ < r.val + 1); omega)
  by_cases hpq : p = qModeBos ⟨r.val, hr⟩ 0 false
  · subst hpq; rw [Function.update_self]
    unfold encBos; rw [hclk_r1]
    have hne : qModeBos ⟨r.val, hr⟩ 0 false ≠ mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ := fun h => by
      have := isClkModeBos_qModeBos (L_circ := L_circ) ⟨r.val, hr⟩ 0 false; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
    rw [ite_eq_right hne]
    by_cases hlt : r.val + 1 < n
    · rw [dite_eq_left hlt]; simp; exact ⟨⟨r.val, hr⟩, by simp, rfl⟩
    · rw [dite_eq_right hlt, dite_eq_left (by simp; omega)]
      simp only [decide_eq_true_eq]
      refine ⟨⟨r.val, hr⟩, ?_⟩
      have h0 : (⟨r.val + 1 - n, by omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by simp; omega)
      have hg0 : C.genOf 0 ⟨r.val, hr⟩ = 0 := Fin.ext (C.hgen0 ⟨r.val, hr⟩)
      rw [h0, hg0]
  · rw [Function.update_of_ne hpq]
    by_cases hpc1 : p = mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩
    · subst hpc1; rw [Function.update_self]; unfold encBos; rw [hclk_r1, ite_eq_left rfl]
    · rw [Function.update_of_ne hpc1]
      by_cases hpc0 : p = mainClkModeBos r
      · subst hpc0; rw [Function.update_self]
        have hne : mainClkModeBos r ≠ clkOfBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ (fun _ => false) := by
          rw [hclk_r1]; intro h; have := congrArg Fin.val (mainClkModeBos_inj h); simp at this
        cases hv : encBos C ⟨r.val + 1, by unfold totalStepsBos; omega⟩ (fun _ => false) (mainClkModeBos r)
        · rfl
        · exact absurd ((encBos_clk_iff C _ _ (isClkModeBos_mainClkModeBos r)).mp hv) hne
      · rw [Function.update_of_ne hpc0]
        unfold encBos; rw [hclk_r1, hclk_r, ite_eq_right hpc1, ite_eq_right hpc0, dite_eq_left hr]
        by_cases hlt : r.val + 1 < n
        · rw [dite_eq_left hlt]
          congr 1; apply propext; constructor
          · rintro ⟨j, hj, rfl⟩
            have hne_j : j.val ≠ r.val := fun heq => hpq (by congr 1; exact Fin.ext heq)
            have hj' : j.val < r.val + 1 := hj
            exact ⟨j, by omega, rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact ⟨j, by change j.val < r.val + 1; omega, rfl⟩
        · rw [dite_eq_right hlt, dite_eq_left (by simp; omega)]
          have h0 : (⟨r.val + 1 - n, by omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by simp; omega)
          congr 1; apply propext; constructor
          · rintro ⟨j, rfl⟩
            have hg0 : C.genOf 0 j = 0 := Fin.ext (C.hgen0 j)
            rw [h0, hg0] at hpq ⊢
            have hne_j : j.val ≠ r.val := fun heq => hpq (by congr 1; exact Fin.ext heq)
            exact ⟨j, by have := j.isLt; omega, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            have hg0 : C.genOf 0 j = 0 := Fin.ext (C.hgen0 j)
            exact ⟨j, by rw [h0, hg0]⟩

/-- Helper: `encBos` update for Stage 2 1-qubit step (`n ≤ r < n + L_circ`, `t = ⟨r - n, _⟩`). -/
lemma encBos_stage2_oneQubit {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} (hr1 : n ≤ r.val) (hr2 : r.val < n + L_circ)
    (a : Fin n) (rail' : Bool) (x : Fin n → Bool)
    (hother : ∀ j : Fin n, j ≠ a →
      C.genOf ⟨r.val + 1 - n, by omega⟩ j = C.genOf ⟨r.val - n, by omega⟩ j)
    (hadv : C.genOf ⟨r.val + 1 - n, by omega⟩ a ≠ C.genOf ⟨r.val - n, by omega⟩ a) :
    encBos C ⟨r.val + 1, by unfold totalStepsBos; omega⟩ (Function.update x a rail') =
      Function.update (Function.update (Function.update (Function.update (encBos C r x)
        (mainClkModeBos r) false) (mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩) true)
        (qModeBos a (C.genOf ⟨r.val - n, by omega⟩ a) (x a)) false)
        (qModeBos a (C.genOf ⟨r.val + 1 - n, by omega⟩ a) rail') true := by
  funext p
  have hclk_r : clkOfBos r x = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right (by omega)]
  have hclk_r1 : clkOfBos (n := n) (L_circ := L_circ) ⟨r.val + 1, by unfold totalStepsBos; omega⟩ (Function.update x a rail') =
      mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ := by
    unfold clkOfBos; exact dite_eq_right (by change ¬(n + L_circ < r.val + 1); omega)
  by_cases hp1 : p = qModeBos a (C.genOf ⟨r.val + 1 - n, by omega⟩ a) rail'
  · subst hp1; rw [Function.update_self]
    unfold encBos; rw [hclk_r1]
    have hnc : qModeBos a (C.genOf ⟨r.val + 1 - n, by omega⟩ a) rail' ≠ mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ := fun h => by
      have := isClkModeBos_qModeBos a (C.genOf ⟨r.val + 1 - n, by omega⟩ a) rail'; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
    rw [ite_eq_right hnc, dite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]
    simp only [decide_eq_true_eq]
    exact ⟨a, by simp⟩
  · rw [Function.update_of_ne hp1]
    by_cases hp2 : p = qModeBos a (C.genOf ⟨r.val - n, by omega⟩ a) (x a)
    · subst hp2; rw [Function.update_self]
      unfold encBos; rw [hclk_r1]
      have hnc : qModeBos a (C.genOf ⟨r.val - n, by omega⟩ a) (x a) ≠ mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ := fun h => by
        have := isClkModeBos_qModeBos a (C.genOf ⟨r.val - n, by omega⟩ a) (x a); rw [h, isClkModeBos_mainClkModeBos] at this; cases this
      rw [ite_eq_right hnc, dite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]
      simp only [decide_eq_false_iff_not, not_exists]
      intro j hj; obtain ⟨rfl, hm, _⟩ := qModeBos_inj hj; exact hadv hm.symm
    · rw [Function.update_of_ne hp2]
      by_cases hpc1 : p = mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩
      · subst hpc1; rw [Function.update_self]; unfold encBos; rw [hclk_r1, ite_eq_left rfl]
      · rw [Function.update_of_ne hpc1]
        by_cases hpc0 : p = mainClkModeBos r
        · subst hpc0; rw [Function.update_self]
          have hne : mainClkModeBos r ≠ clkOfBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ (Function.update x a rail') := by
            rw [hclk_r1]; intro h; have := congrArg Fin.val (mainClkModeBos_inj h); simp at this
          cases hv : encBos C ⟨r.val + 1, by unfold totalStepsBos; omega⟩ (Function.update x a rail') (mainClkModeBos r)
          · rfl
          · exact absurd ((encBos_clk_iff C _ _ (isClkModeBos_mainClkModeBos r)).mp hv) hne
        · rw [Function.update_of_ne hpc0]
          unfold encBos; rw [hclk_r1, hclk_r, ite_eq_right hpc1, ite_eq_right hpc0,
              dite_eq_right (by simp; omega), dite_eq_left (by simp; omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 1; apply propext; constructor
          · rintro ⟨j, rfl⟩
            by_cases hja : j = a
            · subst hja; simp at hp1
            · exact ⟨j, by rw [hother j hja, Function.update_of_ne hja]⟩
          · rintro ⟨j, rfl⟩
            by_cases hja : j = a
            · subst hja; exact absurd rfl hp2
            · exact ⟨j, by rw [hother j hja, Function.update_of_ne hja]⟩

/-- Helper: `encBos` update for Stage 2 2-qubit CZ step (`n ≤ r < n + L_circ`). -/
lemma encBos_stage2_twoQubit {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} (hr1 : n ≤ r.val) (hr2 : r.val < n + L_circ)
    (a b : Fin n) (hab : a ≠ b) (x : Fin n → Bool)
    (hother : ∀ j : Fin n, j ≠ a → j ≠ b →
      C.genOf ⟨r.val + 1 - n, by omega⟩ j = C.genOf ⟨r.val - n, by omega⟩ j)
    (hadva : C.genOf ⟨r.val + 1 - n, by omega⟩ a ≠ C.genOf ⟨r.val - n, by omega⟩ a)
    (hadvb : C.genOf ⟨r.val + 1 - n, by omega⟩ b ≠ C.genOf ⟨r.val - n, by omega⟩ b) :
    encBos C ⟨r.val + 1, by unfold totalStepsBos; omega⟩ x =
      Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (encBos C r x)
          (mainClkModeBos r) false) (mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩) true)
          (qModeBos a (C.genOf ⟨r.val - n, by omega⟩ a) (x a)) false)
          (qModeBos b (C.genOf ⟨r.val - n, by omega⟩ b) (x b)) false)
          (qModeBos a (C.genOf ⟨r.val + 1 - n, by omega⟩ a) (x a)) true)
          (qModeBos b (C.genOf ⟨r.val + 1 - n, by omega⟩ b) (x b)) true := by
  funext p
  have hclk_r : clkOfBos r x = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right (by omega)]
  have hclk_r1 : clkOfBos (n := n) (L_circ := L_circ) ⟨r.val + 1, by unfold totalStepsBos; omega⟩ x =
      mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ := by
    unfold clkOfBos; exact dite_eq_right (by change ¬(n + L_circ < r.val + 1); omega)
  by_cases hpb1 : p = qModeBos b (C.genOf ⟨r.val + 1 - n, by omega⟩ b) (x b)
  · subst hpb1; rw [Function.update_self]; unfold encBos; rw [hclk_r1]
    have hnc : qModeBos b (C.genOf ⟨r.val + 1 - n, by omega⟩ b) (x b) ≠ mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ := fun h => by
      have := isClkModeBos_qModeBos b (C.genOf ⟨r.val + 1 - n, by omega⟩ b) (x b); rw [h, isClkModeBos_mainClkModeBos] at this; cases this
    rw [ite_eq_right hnc, dite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]
    simp only [decide_eq_true_eq]; exact ⟨b, rfl⟩
  · rw [Function.update_of_ne hpb1]
    by_cases hpa1 : p = qModeBos a (C.genOf ⟨r.val + 1 - n, by omega⟩ a) (x a)
    · subst hpa1; rw [Function.update_self]; unfold encBos; rw [hclk_r1]
      have hnc : qModeBos a (C.genOf ⟨r.val + 1 - n, by omega⟩ a) (x a) ≠ mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ := fun h => by
        have := isClkModeBos_qModeBos a (C.genOf ⟨r.val + 1 - n, by omega⟩ a) (x a); rw [h, isClkModeBos_mainClkModeBos] at this; cases this
      rw [ite_eq_right hnc, dite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]
      simp only [decide_eq_true_eq]; exact ⟨a, rfl⟩
    · rw [Function.update_of_ne hpa1]
      by_cases hpb0 : p = qModeBos b (C.genOf ⟨r.val - n, by omega⟩ b) (x b)
      · subst hpb0; rw [Function.update_self]; unfold encBos; rw [hclk_r1]
        have hnc : qModeBos b (C.genOf ⟨r.val - n, by omega⟩ b) (x b) ≠ mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ := fun h => by
          have := isClkModeBos_qModeBos b (C.genOf ⟨r.val - n, by omega⟩ b) (x b); rw [h, isClkModeBos_mainClkModeBos] at this; cases this
        rw [ite_eq_right hnc, dite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]
        simp only [decide_eq_false_iff_not, not_exists]; intro j hj; obtain ⟨rfl, hm, _⟩ := qModeBos_inj hj; exact hadvb hm.symm
      · rw [Function.update_of_ne hpb0]
        by_cases hpa0 : p = qModeBos a (C.genOf ⟨r.val - n, by omega⟩ a) (x a)
        · subst hpa0; rw [Function.update_self]; unfold encBos; rw [hclk_r1]
          have hnc : qModeBos a (C.genOf ⟨r.val - n, by omega⟩ a) (x a) ≠ mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ := fun h => by
            have := isClkModeBos_qModeBos a (C.genOf ⟨r.val - n, by omega⟩ a) (x a); rw [h, isClkModeBos_mainClkModeBos] at this; cases this
          rw [ite_eq_right hnc, dite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]
          simp only [decide_eq_false_iff_not, not_exists]; intro j hj; obtain ⟨rfl, hm, _⟩ := qModeBos_inj hj; exact hadva hm.symm
        · rw [Function.update_of_ne hpa0]
          by_cases hpc1 : p = mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩
          · subst hpc1; rw [Function.update_self]; unfold encBos; rw [hclk_r1, ite_eq_left rfl]
          · rw [Function.update_of_ne hpc1]
            by_cases hpc0 : p = mainClkModeBos r
            · subst hpc0; rw [Function.update_self]
              have hne : mainClkModeBos r ≠ clkOfBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ x := by
                rw [hclk_r1]; intro h; have := congrArg Fin.val (mainClkModeBos_inj h); simp at this
              cases hv : encBos C ⟨r.val + 1, by unfold totalStepsBos; omega⟩ x (mainClkModeBos r)
              · rfl
              · exact absurd ((encBos_clk_iff C _ _ (isClkModeBos_mainClkModeBos r)).mp hv) hne
            · rw [Function.update_of_ne hpc0]
              unfold encBos; rw [hclk_r1, hclk_r, ite_eq_right hpc1, ite_eq_right hpc0,
                  dite_eq_right (by simp; omega), dite_eq_left (by simp; omega), dite_eq_right (by omega), dite_eq_left (by omega)]
              congr 1; apply propext; constructor
              · rintro ⟨j, rfl⟩
                by_cases hja : j = a
                · subst hja; exact absurd rfl hpa1
                · by_cases hjb : j = b
                  · subst hjb; exact absurd rfl hpb1
                  · exact ⟨j, by rw [hother j hja hjb]⟩
              · rintro ⟨j, rfl⟩
                by_cases hja : j = a
                · subst hja; exact absurd rfl hpa0
                · by_cases hjb : j = b
                  · subst hjb; exact absurd rfl hpb0
                  · exact ⟨j, by rw [hother j hja hjb]⟩

/-- Helper: `encBos` update for Stage 3 (`n + L_circ ≤ r < M`), covering all 3 cases
    (main→main annihilation, main→detour creation, detour→detour creation). -/
lemma encBos_stage3_succ {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {r : Fin (totalStepsBos n L_circ + 1)} (hr1 : n + L_circ ≤ r.val) (hr2 : r.val < totalStepsBos n L_circ)
    (x : Fin n → Bool) :
    let m : Fin n := ⟨r.val - (n + L_circ), by unfold totalStepsBos at hr2; omega⟩
    let r' : Fin (totalStepsBos n L_circ + 1) := ⟨r.val + 1, by omega⟩
    (clkOfBos r x = mainClkModeBos r ∧ clkOfBos r' x = mainClkModeBos r' ∧
      encBos C r x (qModeBos m (C.genOf (Fin.last L_circ) m) false) = true ∧
      encBos C r' x = Function.update (Function.update (Function.update (encBos C r x)
        (mainClkModeBos r) false) (qModeBos m (C.genOf (Fin.last L_circ) m) false) false)
        (mainClkModeBos r') true) ∨
    (clkOfBos r x = mainClkModeBos r ∧ clkOfBos r' x = detClkModeBos m m ∧
      encBos C r x (qModeBos m (C.genOf (Fin.last L_circ) m) false) = false ∧
      encBos C r' x = Function.update (Function.update (Function.update (encBos C r x)
        (mainClkModeBos r) false) (detClkModeBos m m) true)
        (qModeBos m (C.genOf (Fin.last L_circ) m) false) true) ∨
    (∃ k : Fin n, k.val < m.val ∧
      clkOfBos r x = detClkModeBos k ⟨m.val - 1, by omega⟩ ∧
      clkOfBos r' x = detClkModeBos k m ∧
      encBos C r x (detBosMode k m) = false ∧
      encBos C r' x = Function.update (Function.update (Function.update (encBos C r x)
        (detClkModeBos k ⟨m.val - 1, by omega⟩) false) (detClkModeBos k m) true)
        (detBosMode k m) true) := by
  intro m r'
  have hr'_gt : n + L_circ < r'.val := by dsimp [r']; omega
  have hr'_sub : r'.val - (n + L_circ) = m.val + 1 := by dsimp [r', m]; omega
  -- Helper: non-clock occupancy of encBos C r x when clkOfBos r x = mainClkModeBos r
  have hmain_nonclk : ∀ (h3 : firstOne x = none ∨ ∃ k : Fin n, firstOne x = some k ∧ m.val ≤ k.val)
      (p : Fin (modesBos n L_circ)), p ≠ mainClkModeBos r →
      encBos C r x p = decide (∃ j : Fin n, m.val ≤ j.val ∧ p = qModeBos j (C.genOf (Fin.last L_circ) j) (x j)) := by
    intro h3 p hp
    have hclk : clkOfBos r x = mainClkModeBos r := by
      unfold clkOfBos
      by_cases hgt : n + L_circ < r.val
      · rw [dite_eq_left hgt]
        rcases h3 with hf | ⟨k, hf, hmk⟩
        · rw [hf]
        · rw [hf]; dsimp only; rw [ite_eq_right (by dsimp [m] at hmk; omega)]
      · rw [dite_eq_right hgt]
    unfold encBos; rw [hclk, ite_eq_right hp]
    by_cases hlt : r.val < n
    · exfalso; omega
    · rw [dite_eq_right hlt]
      by_cases hle : r.val ≤ n + L_circ
      · rw [dite_eq_left hle]
        have hm0 : m.val = 0 := by dsimp [m]; omega
        have hlast : (⟨r.val - n, by omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ := Fin.ext (by simp; omega)
        rw [hlast]; simp [hm0]
      · rw [dite_eq_right hle]
        rcases h3 with hf | ⟨k, hf, hmk⟩
        · rw [hf]
        · rw [hf]; dsimp only; rw [ite_eq_right (by dsimp [m] at hmk; omega)]
  cases hf : firstOne x with
  | none =>
    have hx0 : x = fun _ => false := (firstOne_eq_none_iff x).mp hf
    have hclk_r : clkOfBos r x = mainClkModeBos r := by
      unfold clkOfBos; split_ifs; rw [hf]; rfl
    have hclk_r' : clkOfBos r' x = mainClkModeBos r' := by
      unfold clkOfBos; rw [dite_eq_left hr'_gt, hf]
    left; refine ⟨hclk_r, hclk_r', ?_, ?_⟩
    · rw [hmain_nonclk (Or.inl hf) _ (fun h => by
        have := isClkModeBos_qModeBos m (C.genOf (Fin.last L_circ) m) false; rw [h, isClkModeBos_mainClkModeBos] at this; cases this)]
      simp only [decide_eq_true_eq]; exact ⟨m, le_rfl, by rw [hx0]⟩
    · funext p
      by_cases hpc1 : p = mainClkModeBos r'
      · subst hpc1; rw [Function.update_self]; unfold encBos; rw [hclk_r', ite_eq_left rfl]
      · rw [Function.update_of_ne hpc1]
        by_cases hpq : p = qModeBos m (C.genOf (Fin.last L_circ) m) false
        · subst hpq; rw [Function.update_self]
          unfold encBos; rw [hclk_r', ite_eq_right hpc1, dite_eq_right (by dsimp [r']; omega), dite_eq_right (by dsimp [r']; omega), hf]
          simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro j hj heq; obtain ⟨rfl, _, _⟩ := qModeBos_inj heq; omega
        · rw [Function.update_of_ne hpq]
          by_cases hpc0 : p = mainClkModeBos r
          · subst hpc0; rw [Function.update_self]
            have hne : mainClkModeBos r ≠ clkOfBos r' x := by
              rw [hclk_r']; intro h; have := congrArg Fin.val (mainClkModeBos_inj h); dsimp [r'] at this; omega
            cases hv : encBos C r' x (mainClkModeBos r)
            · rfl
            · exact absurd ((encBos_clk_iff C _ _ (isClkModeBos_mainClkModeBos r)).mp hv) hne
          · rw [Function.update_of_ne hpc0, hmain_nonclk (Or.inl hf) p hpc0]
            unfold encBos; rw [hclk_r', ite_eq_right hpc1, dite_eq_right (by dsimp [r']; omega), dite_eq_right (by dsimp [r']; omega), hf]
            dsimp only; congr 1; apply propext; constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
            · rintro ⟨j, hj, rfl⟩
              have hne_j : j ≠ m := fun h => by subst h; apply hpq; rw [hx0]
              have hval_ne : j.val ≠ m.val := fun h => hne_j (Fin.ext h)
              exact ⟨j, by omega, rfl⟩
  | some k =>
    have ⟨hxk, hxlt⟩ := (firstOne_eq_some_iff x k).mp hf
    by_cases hmk : m.val < k.val
    · -- Main → Main annihilation (since x m = false!)
      have hxm : x m = false := hxlt m hmk
      have hclk_r : clkOfBos r x = mainClkModeBos r := by
        unfold clkOfBos; split_ifs
        · rw [hf]; dsimp only; rw [ite_eq_right (by dsimp [m] at hmk; omega)]
        · rfl
      have hclk_r' : clkOfBos r' x = mainClkModeBos r' := by
        unfold clkOfBos; rw [dite_eq_left hr'_gt, hf]; dsimp only; rw [ite_eq_right (by omega)]
      left; refine ⟨hclk_r, hclk_r', ?_, ?_⟩
      · rw [hmain_nonclk (Or.inr ⟨k, hf, le_of_lt hmk⟩) _ (fun h => by
          have := isClkModeBos_qModeBos m (C.genOf (Fin.last L_circ) m) false; rw [h, isClkModeBos_mainClkModeBos] at this; cases this)]
        simp only [decide_eq_true_eq]; exact ⟨m, le_rfl, by rw [hxm]⟩
      · funext p
        by_cases hpc1 : p = mainClkModeBos r'
        · subst hpc1; rw [Function.update_self]; unfold encBos; rw [hclk_r', ite_eq_left rfl]
        · rw [Function.update_of_ne hpc1]
          by_cases hpq : p = qModeBos m (C.genOf (Fin.last L_circ) m) false
          · subst hpq; rw [Function.update_self]
            unfold encBos; rw [hclk_r', ite_eq_right hpc1, dite_eq_right (by dsimp [r']; omega), dite_eq_right (by dsimp [r']; omega), hf]
            dsimp only; rw [ite_eq_right (by omega)]
            simp only [decide_eq_false_iff_not, not_exists, not_and]
            intro j hj heq; obtain ⟨rfl, _, _⟩ := qModeBos_inj heq; omega
          · rw [Function.update_of_ne hpq]
            by_cases hpc0 : p = mainClkModeBos r
            · subst hpc0; rw [Function.update_self]
              have hne : mainClkModeBos r ≠ clkOfBos r' x := by
                rw [hclk_r']; intro h; have := congrArg Fin.val (mainClkModeBos_inj h); dsimp [r'] at this; omega
              cases hv : encBos C r' x (mainClkModeBos r)
              · rfl
              · exact absurd ((encBos_clk_iff C _ _ (isClkModeBos_mainClkModeBos r)).mp hv) hne
            · rw [Function.update_of_ne hpc0, hmain_nonclk (Or.inr ⟨k, hf, le_of_lt hmk⟩) p hpc0]
              unfold encBos; rw [hclk_r', ite_eq_right hpc1, dite_eq_right (by dsimp [r']; omega), dite_eq_right (by dsimp [r']; omega), hf]
              dsimp only; rw [ite_eq_right (by omega)]
              congr 1; apply propext; constructor
              · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
              · rintro ⟨j, hj, rfl⟩
                have hne_j : j ≠ m := fun h => by subst h; apply hpq; rw [hxm]
                have hval_ne : j.val ≠ m.val := fun h => hne_j (Fin.ext h)
                exact ⟨j, by omega, rfl⟩
    · by_cases heq_mk : m = k
      · -- Main → Detour creation (x m = true, so qModeBos m (f m) false is EMPTY and gets created!)
        subst heq_mk
        have hclk_r : clkOfBos r x = mainClkModeBos r := by
          unfold clkOfBos; split_ifs
          · rw [hf]; dsimp only; rw [ite_eq_right (by dsimp [m]; omega)]
          · rfl
        have hclk_r' : clkOfBos r' x = detClkModeBos m m := by
          unfold clkOfBos; rw [dite_eq_left hr'_gt, hf]; dsimp only; rw [ite_eq_left (by omega)]
          congr 1; apply Fin.ext; simp; omega
        right; left; refine ⟨hclk_r, hclk_r', ?_, ?_⟩
        · rw [hmain_nonclk (Or.inr ⟨m, hf, le_rfl⟩) _ (fun h => by
            have := isClkModeBos_qModeBos m (C.genOf (Fin.last L_circ) m) false; rw [h, isClkModeBos_mainClkModeBos] at this; cases this)]
          simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro j _ heq; obtain ⟨rfl, _, hr_eq⟩ := qModeBos_inj heq; rw [hxk] at hr_eq; cases hr_eq
        · funext p
          by_cases hpq : p = qModeBos m (C.genOf (Fin.last L_circ) m) false
          · subst hpq; rw [Function.update_self]
            unfold encBos; rw [hclk_r']
            have hnc : qModeBos m (C.genOf (Fin.last L_circ) m) false ≠ detClkModeBos m m := fun h => by
              have := isClkModeBos_qModeBos m (C.genOf (Fin.last L_circ) m) false; rw [h, isClkModeBos_detClkModeBos] at this; cases this
            rw [ite_eq_right hnc, dite_eq_right (by dsimp [r']; omega), dite_eq_right (by dsimp [r']; omega), hf]
            dsimp only; rw [ite_eq_left (by omega)]; simp
          · rw [Function.update_of_ne hpq]
            by_cases hpc1 : p = detClkModeBos m m
            · subst hpc1; rw [Function.update_self]; unfold encBos; rw [hclk_r', ite_eq_left rfl]
            · rw [Function.update_of_ne hpc1]
              by_cases hpc0 : p = mainClkModeBos r
              · subst hpc0; rw [Function.update_self]
                have hne : mainClkModeBos r ≠ clkOfBos r' x := by
                  rw [hclk_r']; intro h
                  have h1 := (mainClkModeBos_bounds r).2; have h2 := (detClkModeBos_bounds (L_circ := L_circ) m m).1
                  rw [h] at h1; omega
                cases hv : encBos C r' x (mainClkModeBos r)
                · rfl
                · exact absurd ((encBos_clk_iff C _ _ (isClkModeBos_mainClkModeBos r)).mp hv) hne
              · rw [Function.update_of_ne hpc0, hmain_nonclk (Or.inr ⟨m, hf, le_rfl⟩) p hpc0]
                unfold encBos; rw [hclk_r', ite_eq_right hpc1, dite_eq_right (by dsimp [r']; omega), dite_eq_right (by dsimp [r']; omega), hf]
                dsimp only; rw [ite_eq_left (by omega)]
                congr 1; apply propext; constructor
                · rintro (h | h | ⟨j, hj, rfl⟩ | ⟨u, h1, h2, _⟩)
                  · exact absurd h hpq
                  · exact ⟨m, le_rfl, by rw [hxk]; exact h⟩
                  · exact ⟨j, le_of_lt hj, rfl⟩
                  · omega
                · rintro ⟨j, hj, rfl⟩
                  by_cases hjm : j = m
                  · subst hjm; right; left; rw [hxk]
                  · right; right; left; exact ⟨j, by have : j.val ≠ m.val := fun h => hjm (Fin.ext h); omega, rfl⟩
      · -- Detour → Detour creation (`k < m`)
        have hkm : k.val < m.val := by have : m.val ≠ k.val := fun h => heq_mk (Fin.ext h); omega
        have hr_gt : n + L_circ < r.val := by dsimp [m] at hkm; omega
        have hclk_r : clkOfBos r x = detClkModeBos k ⟨m.val - 1, by omega⟩ := by
          unfold clkOfBos; rw [dite_eq_left hr_gt, hf]; dsimp only; rw [ite_eq_left (by dsimp [m] at hkm; omega)]
        have hclk_r' : clkOfBos r' x = detClkModeBos k m := by
          unfold clkOfBos; rw [dite_eq_left hr'_gt, hf]; dsimp only; rw [ite_eq_left (by omega)]
          congr 1; apply Fin.ext; simp; omega
        right; right; refine ⟨k, hkm, hclk_r, hclk_r', ?_, ?_⟩
        · unfold encBos; rw [hclk_r]
          have hnc : detBosMode (L_circ := L_circ) k m ≠ detClkModeBos k ⟨m.val - 1, by omega⟩ := fun h => by
            have := isClkModeBos_detBosMode (L_circ := L_circ) k m; rw [h, isClkModeBos_detClkModeBos] at this; cases this
          rw [ite_eq_right hnc, dite_eq_right (by omega), dite_eq_right (by omega), hf]
          dsimp only; rw [ite_eq_left (by dsimp [m] at hkm; omega)]
          simp only [decide_eq_false_iff_not]
          rintro (h | h | ⟨j, _, h⟩ | ⟨u, _, hu, h⟩)
          · have h1 := (detBosMode_bounds (L_circ := L_circ) k m).1; have h2 := qModeBos_lt k (C.genOf (Fin.last L_circ) k) false; rw [h] at h1; omega
          · have h1 := (detBosMode_bounds (L_circ := L_circ) k m).1; have h2 := qModeBos_lt k (C.genOf (Fin.last L_circ) k) true; rw [h] at h1; omega
          · have h1 := (detBosMode_bounds (L_circ := L_circ) k m).1; have h2 := qModeBos_lt j (C.genOf (Fin.last L_circ) j) (x j); rw [h] at h1; omega
          · obtain ⟨_, rfl⟩ := detBosMode_inj h; dsimp [m] at hu; omega
        · funext p
          by_cases hpd : p = detBosMode k m
          · subst hpd; rw [Function.update_self]
            unfold encBos; rw [hclk_r']
            have hnc : detBosMode (L_circ := L_circ) k m ≠ detClkModeBos k m := fun h => by
              have := isClkModeBos_detBosMode (L_circ := L_circ) k m; rw [h, isClkModeBos_detClkModeBos] at this; cases this
            rw [ite_eq_right hnc, dite_eq_right (by dsimp [r']; omega), dite_eq_right (by dsimp [r']; omega), hf]
            dsimp only; rw [ite_eq_left (by omega)]
            simp only [decide_eq_true_eq]
            right; right; right; exact ⟨m, hkm, by omega, rfl⟩
          · rw [Function.update_of_ne hpd]
            by_cases hpc1 : p = detClkModeBos k m
            · subst hpc1; rw [Function.update_self]; unfold encBos; rw [hclk_r', ite_eq_left rfl]
            · rw [Function.update_of_ne hpc1]
              by_cases hpc0 : p = detClkModeBos k ⟨m.val - 1, by omega⟩
              · subst hpc0; rw [Function.update_self]
                have hne : detClkModeBos (L_circ := L_circ) k ⟨m.val - 1, by omega⟩ ≠ clkOfBos r' x := by
                  rw [hclk_r']; intro h; have := congrArg Fin.val (detClkModeBos_inj h).2; simp at this; omega
                cases hv : encBos C r' x (detClkModeBos k ⟨m.val - 1, by omega⟩)
                · rfl
                · exact absurd ((encBos_clk_iff C _ _ (isClkModeBos_detClkModeBos _ _)).mp hv) hne
              · rw [Function.update_of_ne hpc0]
                unfold encBos
                rw [hclk_r', hclk_r, ite_eq_right hpc1, ite_eq_right hpc0,
                    dite_eq_right (by dsimp [r']; omega), dite_eq_right (by dsimp [r']; omega),
                    dite_eq_right (by omega), dite_eq_right (by omega), hf]
                dsimp only; rw [ite_eq_left (by omega), ite_eq_left (by dsimp [m] at hkm; omega)]
                congr 1; apply propext; constructor
                · rintro (h | h | h | ⟨u, hku, hu, rfl⟩)
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · right; right; right
                    have hne : u ≠ m := fun heq => hpd (by rw [heq])
                    have hval_ne : u.val ≠ m.val := fun heq => hne (Fin.ext heq)
                    exact ⟨u, hku, by dsimp [r'] at hu; dsimp [m] at hval_ne; omega, rfl⟩
                · rintro (h | h | h | ⟨u, hku, hu, rfl⟩)
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · right; right; right; exact ⟨u, hku, by dsimp [r']; omega, rfl⟩

/-- **Exact Energy Conservation on ALL 3-Stage Bosonic Trajectory States (`encBos_energy`):**
    Every trajectory basis state `encBos V.circ r x` has the exact same free-boson energy
    `fermiSeaEnergy ε (encBos V.circ r x) = (E_tot : ℝ) * Δ_det = ε (mainClkModeBos 0)`. -/
lemma encBos_energy {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (k : Fin (modesBos n L_circ) → ℕ) (E_tot : ℕ)
    (hk0 : k (mainClkModeBos 0) = E_tot)
    (hk3 : ∀ c1 c2 q : Fin (modesBos n L_circ),
      isClkModeBos c1 = true → isClkModeBos c2 = true → isClkModeBos q = false →
      (((k c1 : ℤ) - k c2 + k q = 0 ↔
        ∀ i, modeLinFormBos V.circ c1 i - modeLinFormBos V.circ c2 i + modeLinFormBos V.circ q i = 0) ∧
       ((k c1 : ℤ) - k c2 - k q = 0 ↔
        ∀ i, modeLinFormBos V.circ c1 i - modeLinFormBos V.circ c2 i - modeLinFormBos V.circ q i = 0)))
    (hk4 : ∀ c1 c2 q1 q2 : Fin (modesBos n L_circ),
      isClkModeBos c1 = true → isClkModeBos c2 = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      (((k c1 : ℤ) - k c2) + ((k q1 : ℤ) - k q2) = 0 ↔
        ∀ i, (modeLinFormBos V.circ c1 i - modeLinFormBos V.circ c2 i) +
             (modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) = 0))
    (hk6 : ∀ c1 c2 q1 q2 q3 q4 : Fin (modesBos n L_circ),
      isClkModeBos c1 = true → isClkModeBos c2 = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      isClkModeBos q3 = false → isClkModeBos q4 = false →
      (((k c1 : ℤ) - k c2) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) = 0 ↔
        ∀ i, (modeLinFormBos V.circ c1 i - modeLinFormBos V.circ c2 i) +
             ((modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) +
              (modeLinFormBos V.circ q3 i - modeLinFormBos V.circ q4 i)) = 0))
    (Δ_det : ℝ) (r : Fin (totalStepsBos n L_circ + 1)) (x : Fin n → Bool) :
    fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encBos V.circ r x) = (E_tot : ℝ) * Δ_det := by
  have hn : 0 < n := by have := V.hn_ge; omega
  -- Prove the integer sum `∑ p, if encBos V.circ r x p then (k p : ℤ) else 0 = E_tot` by induction on `r.val`!
  have hint : ∀ (rVal : ℕ) (hr : rVal < totalStepsBos n L_circ + 1) (x : Fin n → Bool),
      (∑ p : Fin (modesBos n L_circ), if encBos V.circ ⟨rVal, hr⟩ x p then (k p : ℤ) else 0) = (E_tot : ℤ) := by
    intro rVal
    induction rVal with
    | zero =>
      intro hr x
      have h0 : (⟨0, hr⟩ : Fin (totalStepsBos n L_circ + 1)) = 0 := rfl
      rw [h0, encBos_zero V.circ hn x, sum_ite_update_true _ _ _ rfl]
      simp [hk0]
    | succ rVal ih =>
      intro hr x
      set r0 : Fin (totalStepsBos n L_circ + 1) := ⟨rVal, by omega⟩
      set r1 : Fin (totalStepsBos n L_circ + 1) := ⟨rVal + 1, hr⟩
      by_cases h1 : rVal < n
      · -- Stage 1 step `r0 → r1`
        have hrail_eq : ∀ y : Fin n → Bool,
            (∑ p : Fin (modesBos n L_circ), if encBos V.circ r1 y p then (k p : ℤ) else 0) =
            (∑ p : Fin (modesBos n L_circ), if encBos V.circ r1 (fun _ => false) p then (k p : ℤ) else 0) := by
          intro y
          by_cases hlt : rVal + 1 < n
          · refine Finset.sum_congr rfl fun p _ => ?_
            have heq : encBos V.circ r1 y p = encBos V.circ r1 (fun _ => false) p := by
              have hlt1 : r1.val < n := hlt
              have hnot3 : ¬(n + L_circ < r1.val) := by dsimp [r1]; omega
              unfold encBos clkOfBos
              simp only [dite_eq_right hnot3, dite_eq_left hlt1]
            rw [heq]
          · -- rVal + 1 = n: compare occupied modes directly (mainClk n + qMode j 0 (y j) vs qMode j 0 false)
            have hsum_s2 : ∀ z : Fin n → Bool,
                (∑ p : Fin (modesBos n L_circ), if encBos V.circ r1 z p then (k p : ℤ) else 0) =
                (k (mainClkModeBos r1) : ℤ) + ∑ j : Fin n, (k (qModeBos j 0 (z j)) : ℤ) := fun z => by
              have hcl : clkOfBos r1 z = mainClkModeBos r1 := by unfold clkOfBos; rw [dite_eq_right (show ¬(n + L_circ < r1.val) by dsimp [r1]; omega)]
              have hsupp : (Finset.univ.filter fun p => encBos V.circ r1 z p = true) =
                  insert (mainClkModeBos r1) (Finset.univ.image fun j : Fin n => qModeBos j 0 (z j)) := by
                ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
                unfold encBos; rw [hcl]
                by_cases hp : p = mainClkModeBos r1
                · subst hp; simp
                · rw [ite_eq_right hp, dite_eq_right (show ¬(r1.val < n) from hlt), dite_eq_left (show r1.val ≤ n + L_circ by dsimp [r1]; omega)]
                  have h0fin : (⟨r1.val - n, by dsimp [r1]; omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by change r1.val - n = 0; dsimp [r1]; omega)
                  simp only [hp, false_or, decide_eq_true_eq, h0fin]
                  constructor
                  · rintro ⟨j, rfl⟩; have h0j : V.circ.genOf 0 j = 0 := Fin.ext (V.circ.hgen0 j); exact ⟨j, by rw [h0j]⟩
                  · rintro ⟨j, rfl⟩; have h0j : V.circ.genOf 0 j = 0 := Fin.ext (V.circ.hgen0 j); exact ⟨j, by rw [h0j]⟩
              rw [← Finset.sum_filter, hsupp, Finset.sum_insert]
              · congr 1
                rw [Finset.sum_image (fun j1 _ j2 _ h => (qModeBos_inj h).1)]
              · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
                intro j h; have := isClkModeBos_qModeBos (L_circ := L_circ) j 0 (z j); rw [h, isClkModeBos_mainClkModeBos] at this; cases this
            rw [hsum_s2 y, hsum_s2 (fun _ => false)]
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            exact_mod_cast k_qModeBos_rail_eq V.circ k hk4 j 0 (y j)
        rw [hrail_eq x]
        have hr1_eq : r1 = ⟨r0.val + 1, by dsimp [r0]; unfold totalStepsBos; omega⟩ := rfl
        rw [hr1_eq, encBos_stage1_succ V.circ (r := r0) h1 (fun _ => false)]
        have hc0 : encBos V.circ r0 (fun _ => false) (mainClkModeBos r0) = true := by
          rw [encBos_clk_iff V.circ r0 _ (isClkModeBos_mainClkModeBos r0)]; unfold clkOfBos; rw [dite_eq_right (by dsimp [r0]; omega)]
        have hc1 : Function.update (encBos V.circ r0 (fun _ => false)) (mainClkModeBos r0) false (mainClkModeBos r1) = false := by
          have hne : mainClkModeBos r1 ≠ mainClkModeBos r0 := fun h => by have := congrArg Fin.val (mainClkModeBos_inj h); dsimp [r0, r1] at this; omega
          rw [Function.update_of_ne hne]
          cases hv : encBos V.circ r0 (fun _ => false) (mainClkModeBos r1)
          · rfl
          · exfalso; have := (encBos_clk_iff V.circ r0 _ (isClkModeBos_mainClkModeBos r1)).mp hv
            unfold clkOfBos at this; rw [dite_eq_right (by dsimp [r0]; omega)] at this; exact hne this
        have hq0 : Function.update (Function.update (encBos V.circ r0 (fun _ => false)) (mainClkModeBos r0) false)
            (mainClkModeBos r1) true (qModeBos ⟨rVal, h1⟩ 0 false) = false := by
          have hne1 : qModeBos ⟨rVal, h1⟩ 0 false ≠ mainClkModeBos r1 := fun h => by
            have := isClkModeBos_qModeBos (L_circ := L_circ) ⟨rVal, h1⟩ 0 false; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
          have hne0 : qModeBos ⟨rVal, h1⟩ 0 false ≠ mainClkModeBos r0 := fun h => by
            have := isClkModeBos_qModeBos (L_circ := L_circ) ⟨rVal, h1⟩ 0 false; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
          rw [Function.update_of_ne hne1, Function.update_of_ne hne0]
          unfold encBos clkOfBos; rw [dite_eq_right (by dsimp [r0]; omega), ite_eq_right hne0, dite_eq_left (show r0.val < n from h1)]
          simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro j hj heq; obtain ⟨rfl, _, _⟩ := qModeBos_inj heq; dsimp [r0] at hj; exact lt_irrefl _ hj
        rw [← hr1_eq, sum_ite_update_true _ _ _ hq0, sum_ite_update_true _ _ _ hc1, sum_ite_update_false _ _ _ hc0, ih (by omega) (fun _ => false)]
        have hbal : (k (mainClkModeBos r1) : ℤ) - k (mainClkModeBos r0) + k (qModeBos ⟨rVal, h1⟩ 0 false) = 0 := by
          rw [(hk3 (mainClkModeBos r1) (mainClkModeBos r0) (qModeBos ⟨rVal, h1⟩ 0 false)
            (isClkModeBos_mainClkModeBos r1) (isClkModeBos_mainClkModeBos r0) (isClkModeBos_qModeBos _ _ _)).1]
          intro i
          have hneg : negClkForm V.circ (mainClkModeBos r1) i =
              negClkForm V.circ (mainClkModeBos r0) i + modeLinFormBos V.circ (qModeBos ⟨rVal, h1⟩ 0 false) i := by
            rw [negClkForm_mainClk_stage1 V.circ (r := r0) h1, modeLinFormBos_qModeBos]
            by_cases hlt : rVal + 1 < n
            · rw [negClkForm_mainClk_stage1 V.circ (r := r1) hlt,
                  ← Finset.add_sum_erase Finset.univ (fun j : Fin n => if j.val < r1.val then unitVec (qVarBos j 0) i else 0) (Finset.mem_univ ⟨rVal, h1⟩),
                  ← Finset.add_sum_erase Finset.univ (fun j : Fin n => if j.val < r0.val then unitVec (qVarBos j 0) i else 0) (Finset.mem_univ ⟨rVal, h1⟩)]
              simp only [show (⟨rVal, h1⟩ : Fin n).val < r1.val by dsimp [r1]; simp,
                show ¬((⟨rVal, h1⟩ : Fin n).val < r0.val) by dsimp [r0]; simp, ↓reduceIte, zero_add]
              have hrest : ∑ j ∈ Finset.univ.erase (⟨rVal, h1⟩ : Fin n), (if j.val < r1.val then unitVec (qVarBos j 0) i else 0) =
                  ∑ j ∈ Finset.univ.erase (⟨rVal, h1⟩ : Fin n), (if j.val < r0.val then unitVec (qVarBos j 0) i else 0) :=
                Finset.sum_congr rfl fun j hj => by
                  have hne : j.val ≠ rVal := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
                  by_cases hjl : j.val < r0.val
                  · rw [ite_eq_left (by dsimp [r0, r1] at hjl ⊢; omega), ite_eq_left hjl]
                  · rw [ite_eq_right (by dsimp [r0, r1] at hjl ⊢; omega), ite_eq_right hjl]
              rw [hrest, add_comm]
            · rw [negClkForm_mainClk_stage2 V.circ (r := r1) (by dsimp [r1]; omega) (by dsimp [r1]; omega)]
              have h0fin : (⟨r1.val - n, by dsimp [r1]; omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by change r1.val - n = 0; dsimp [r1]; omega)
              simp_rw [h0fin, show ∀ j : Fin n, V.circ.genOf 0 j = 0 from fun j => Fin.ext (V.circ.hgen0 j)]
              rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n => unitVec (qVarBos j 0) i) (Finset.mem_univ ⟨rVal, h1⟩),
                  ← Finset.add_sum_erase Finset.univ (fun j : Fin n => if j.val < r0.val then unitVec (qVarBos j 0) i else 0) (Finset.mem_univ ⟨rVal, h1⟩)]
              simp only [show ¬((⟨rVal, h1⟩ : Fin n).val < r0.val) by dsimp [r0]; simp, ↓reduceIte, zero_add]
              have hrest : ∑ j ∈ Finset.univ.erase (⟨rVal, h1⟩ : Fin n), unitVec (qVarBos j 0) i =
                  ∑ j ∈ Finset.univ.erase (⟨rVal, h1⟩ : Fin n), (if j.val < r0.val then unitVec (qVarBos j 0) i else 0) :=
                Finset.sum_congr rfl fun j hj => by
                  have hne : j.val ≠ rVal := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
                  rw [ite_eq_left (by have := j.isLt; dsimp [r0]; omega)]
              rw [hrest, add_comm]
          unfold negClkForm at hneg; linarith
        linarith
      · by_cases h2 : rVal < n + L_circ
        · -- Stage 2 step `r0 → r1`, circuit step `t = ⟨rVal - n, _⟩`
          let t : Fin L_circ := ⟨rVal - n, by omega⟩
          have ht0 : t.castSucc = ⟨rVal - n, by omega⟩ := Fin.ext rfl
          have ht1 : t.succ = ⟨rVal + 1 - n, by omega⟩ := Fin.ext (by change t.val + 1 = rVal + 1 - n; dsimp [t]; omega)
          -- Helper for 1-qubit step (H, T, Xfer)
          have h1q : ∀ (a : Fin n),
              (∀ j : Fin n, j ≠ a → V.circ.genOf ⟨rVal + 1 - n, by omega⟩ j = V.circ.genOf ⟨rVal - n, by omega⟩ j) →
              V.circ.genOf ⟨rVal + 1 - n, by omega⟩ a ≠ V.circ.genOf ⟨rVal - n, by omega⟩ a →
              (∑ p : Fin (modesBos n L_circ), if encBos V.circ r1 x p then (k p : ℤ) else 0) = (E_tot : ℤ) := by
            intro a hother hadv
            have hx_eq : Function.update x a (x a) = x := Function.update_eq_self a x
            have henc := encBos_stage2_oneQubit V.circ (r := r0) (show n ≤ r0.val by dsimp [r0]; omega) h2 a (x a) x hother hadv
            rw [hx_eq] at henc
            have hc0 : encBos V.circ r0 x (mainClkModeBos r0) = true := by
              rw [encBos_clk_iff V.circ r0 x (isClkModeBos_mainClkModeBos r0)]; unfold clkOfBos; rw [dite_eq_right (by dsimp [r0]; omega)]
            have hne_c : mainClkModeBos r1 ≠ mainClkModeBos r0 := fun h => by
              have := congrArg Fin.val (mainClkModeBos_inj h); dsimp [r0, r1] at this; omega
            have hc1 : Function.update (encBos V.circ r0 x) (mainClkModeBos r0) false (mainClkModeBos r1) = false := by
              rw [Function.update_of_ne hne_c]
              cases hv : encBos V.circ r0 x (mainClkModeBos r1)
              · rfl
              · exfalso; have := (encBos_clk_iff V.circ r0 x (isClkModeBos_mainClkModeBos r1)).mp hv
                unfold clkOfBos at this; rw [dite_eq_right (by dsimp [r0]; omega)] at this; exact hne_c this
            set q_old := qModeBos a (V.circ.genOf ⟨rVal - n, by omega⟩ a) (x a)
            set q_new := qModeBos a (V.circ.genOf ⟨rVal + 1 - n, by omega⟩ a) (x a)
            have hq_old_occ : Function.update (Function.update (encBos V.circ r0 x) (mainClkModeBos r0) false)
                (mainClkModeBos r1) true q_old = true := by
              have hnc1 : q_old ≠ mainClkModeBos r1 := fun h => by
                have := isClkModeBos_qModeBos a (V.circ.genOf ⟨rVal - n, by omega⟩ a) (x a); change isClkModeBos q_old = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              have hnc0 : q_old ≠ mainClkModeBos r0 := fun h => by
                have := isClkModeBos_qModeBos a (V.circ.genOf ⟨rVal - n, by omega⟩ a) (x a); change isClkModeBos q_old = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              rw [Function.update_of_ne hnc1, Function.update_of_ne hnc0]
              unfold encBos clkOfBos; rw [dite_eq_right (by dsimp [r0]; omega), ite_eq_right hnc0,
                  dite_eq_right (by dsimp [r0]; omega), dite_eq_left (by dsimp [r0]; omega)]
              simp only [decide_eq_true_eq]; exact ⟨a, rfl⟩
            have hq_new_emp : Function.update (Function.update (Function.update (encBos V.circ r0 x)
                (mainClkModeBos r0) false) (mainClkModeBos r1) true) q_old false q_new = false := by
              have hne_q : q_new ≠ q_old := fun h => hadv (qModeBos_inj h).2.1
              have hnc1 : q_new ≠ mainClkModeBos r1 := fun h => by
                have := isClkModeBos_qModeBos a (V.circ.genOf ⟨rVal + 1 - n, by omega⟩ a) (x a); change isClkModeBos q_new = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              have hnc0 : q_new ≠ mainClkModeBos r0 := fun h => by
                have := isClkModeBos_qModeBos a (V.circ.genOf ⟨rVal + 1 - n, by omega⟩ a) (x a); change isClkModeBos q_new = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              rw [Function.update_of_ne hne_q, Function.update_of_ne hnc1, Function.update_of_ne hnc0]
              unfold encBos clkOfBos; rw [dite_eq_right (by dsimp [r0]; omega), ite_eq_right hnc0,
                  dite_eq_right (by dsimp [r0]; omega), dite_eq_left (by dsimp [r0]; omega)]
              simp only [decide_eq_false_iff_not, not_exists]; intro j hj; obtain ⟨rfl, hm, _⟩ := qModeBos_inj hj; exact hadv hm
            rw [henc, sum_ite_update_true _ _ _ hq_new_emp, sum_ite_update_false _ _ _ hq_old_occ,
                sum_ite_update_true _ _ _ hc1, sum_ite_update_false _ _ _ hc0, ih (by omega) x]
            have hbal : ((k (mainClkModeBos r1) : ℤ) - k (mainClkModeBos r0)) + ((k q_new : ℤ) - k q_old) = 0 := by
              rw [hk4 (mainClkModeBos r1) (mainClkModeBos r0) q_new q_old
                (isClkModeBos_mainClkModeBos r1) (isClkModeBos_mainClkModeBos r0)
                (isClkModeBos_qModeBos _ _ _) (isClkModeBos_qModeBos _ _ _)]
              intro i
              have hneg : negClkForm V.circ (mainClkModeBos r1) i - negClkForm V.circ (mainClkModeBos r0) i =
                  modeLinFormBos V.circ q_new i - modeLinFormBos V.circ q_old i := by
                rw [negClkForm_mainClk_stage2 V.circ (r := r1) (by dsimp [r1]; omega) (by dsimp [r1]; omega),
                    negClkForm_mainClk_stage2 V.circ (r := r0) (by dsimp [r0]; omega) (by dsimp [r0]; omega),
                    modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
                    ← Finset.add_sum_erase Finset.univ (fun j : Fin n => unitVec (qVarBos j (V.circ.genOf ⟨r1.val - n, by dsimp [r1]; omega⟩ j)) i) (Finset.mem_univ a),
                    ← Finset.add_sum_erase Finset.univ (fun j : Fin n => unitVec (qVarBos j (V.circ.genOf ⟨r0.val - n, by dsimp [r0]; omega⟩ j)) i) (Finset.mem_univ a)]
                have hrest : ∑ j ∈ Finset.univ.erase a, unitVec (qVarBos j (V.circ.genOf ⟨r1.val - n, by dsimp [r1]; omega⟩ j)) i =
                    ∑ j ∈ Finset.univ.erase a, unitVec (qVarBos j (V.circ.genOf ⟨r0.val - n, by dsimp [r0]; omega⟩ j)) i :=
                  Finset.sum_congr rfl fun j hj => by rw [hother j (Finset.ne_of_mem_erase hj)]
                rw [hrest]; ring
              unfold negClkForm at hneg; linarith
            linarith
          cases hg : V.circ.steps t with
          | H a =>
            refine h1q a (fun j hja => ?_) ?_
            · have hs := V.circ.hgen_step t j; rw [ht1, ht0, hg] at hs; simp [BankedGate.actsOn, hja] at hs; exact Fin.ext hs
            · have hs := V.circ.hgen_step t a; rw [ht1, ht0, hg] at hs; simp [BankedGate.actsOn] at hs; intro h; have := congrArg Fin.val h; omega
          | T a =>
            refine h1q a (fun j hja => ?_) ?_
            · have hs := V.circ.hgen_step t j; rw [ht1, ht0, hg] at hs; simp [BankedGate.actsOn, hja] at hs; exact Fin.ext hs
            · have hs := V.circ.hgen_step t a; rw [ht1, ht0, hg] at hs; simp [BankedGate.actsOn] at hs; intro h; have := congrArg Fin.val h; omega
          | Xfer a src dst =>
            refine h1q a (fun j hja => ?_) ?_
            · have hs := V.circ.hgen_step t j; rw [ht1, ht0, hg] at hs; simp [BankedGate.actsOn, hja] at hs; exact Fin.ext hs
            · have hs := V.circ.hgen_step t a; rw [ht1, ht0, hg] at hs; simp [BankedGate.actsOn] at hs; intro h; have := congrArg Fin.val h; omega
          | CZ a b hab =>
            have hother : ∀ j : Fin n, j ≠ a → j ≠ b →
                V.circ.genOf ⟨rVal + 1 - n, by omega⟩ j = V.circ.genOf ⟨rVal - n, by omega⟩ j := fun j hja hjb => by
              have hs := V.circ.hgen_step t j; rw [ht1, ht0, hg] at hs; simp [BankedGate.actsOn, hja, hjb] at hs; exact Fin.ext hs
            have hadva : V.circ.genOf ⟨rVal + 1 - n, by omega⟩ a ≠ V.circ.genOf ⟨rVal - n, by omega⟩ a := by
              have hs := V.circ.hgen_step t a; rw [ht1, ht0, hg] at hs; simp [BankedGate.actsOn] at hs; intro h; have := congrArg Fin.val h; omega
            have hadvb : V.circ.genOf ⟨rVal + 1 - n, by omega⟩ b ≠ V.circ.genOf ⟨rVal - n, by omega⟩ b := by
              have hs := V.circ.hgen_step t b; rw [ht1, ht0, hg] at hs; simp [BankedGate.actsOn] at hs; intro h; have := congrArg Fin.val h; omega
            have henc := encBos_stage2_twoQubit V.circ (r := r0) (show n ≤ r0.val by dsimp [r0]; omega) h2 a b hab x hother hadva hadvb
            set qa0 := qModeBos a (V.circ.genOf ⟨rVal - n, by omega⟩ a) (x a)
            set qb0 := qModeBos b (V.circ.genOf ⟨rVal - n, by omega⟩ b) (x b)
            set qa1 := qModeBos a (V.circ.genOf ⟨rVal + 1 - n, by omega⟩ a) (x a)
            set qb1 := qModeBos b (V.circ.genOf ⟨rVal + 1 - n, by omega⟩ b) (x b)
            have hc0 : encBos V.circ r0 x (mainClkModeBos r0) = true := by
              rw [encBos_clk_iff V.circ r0 x (isClkModeBos_mainClkModeBos r0)]; unfold clkOfBos; rw [dite_eq_right (by dsimp [r0]; omega)]
            have hne_c : mainClkModeBos r1 ≠ mainClkModeBos r0 := fun h => by
              have := congrArg Fin.val (mainClkModeBos_inj h); dsimp [r0, r1] at this; omega
            have hc1 : Function.update (encBos V.circ r0 x) (mainClkModeBos r0) false (mainClkModeBos r1) = false := by
              rw [Function.update_of_ne hne_c]
              cases hv : encBos V.circ r0 x (mainClkModeBos r1)
              · rfl
              · exfalso; have := (encBos_clk_iff V.circ r0 x (isClkModeBos_mainClkModeBos r1)).mp hv
                unfold clkOfBos at this; rw [dite_eq_right (by dsimp [r0]; omega)] at this; exact hne_c this
            have hqa0 : Function.update (Function.update (encBos V.circ r0 x) (mainClkModeBos r0) false) (mainClkModeBos r1) true qa0 = true := by
              have h1' : qa0 ≠ mainClkModeBos r1 := fun h => by have := isClkModeBos_qModeBos a (V.circ.genOf ⟨rVal - n, by omega⟩ a) (x a); change isClkModeBos qa0 = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              have h0' : qa0 ≠ mainClkModeBos r0 := fun h => by have := isClkModeBos_qModeBos a (V.circ.genOf ⟨rVal - n, by omega⟩ a) (x a); change isClkModeBos qa0 = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              rw [Function.update_of_ne h1', Function.update_of_ne h0']
              unfold encBos clkOfBos; rw [dite_eq_right (by dsimp [r0]; omega), ite_eq_right h0', dite_eq_right (by dsimp [r0]; omega), dite_eq_left (by dsimp [r0]; omega)]
              simp only [decide_eq_true_eq]; exact ⟨a, rfl⟩
            have hqb0 : Function.update (Function.update (Function.update (encBos V.circ r0 x) (mainClkModeBos r0) false) (mainClkModeBos r1) true) qa0 false qb0 = true := by
              have hne_ab : qb0 ≠ qa0 := fun h => hab (qModeBos_inj h).1.symm
              have h1' : qb0 ≠ mainClkModeBos r1 := fun h => by have := isClkModeBos_qModeBos b (V.circ.genOf ⟨rVal - n, by omega⟩ b) (x b); change isClkModeBos qb0 = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              have h0' : qb0 ≠ mainClkModeBos r0 := fun h => by have := isClkModeBos_qModeBos b (V.circ.genOf ⟨rVal - n, by omega⟩ b) (x b); change isClkModeBos qb0 = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              rw [Function.update_of_ne hne_ab, Function.update_of_ne h1', Function.update_of_ne h0']
              unfold encBos clkOfBos; rw [dite_eq_right (by dsimp [r0]; omega), ite_eq_right h0', dite_eq_right (by dsimp [r0]; omega), dite_eq_left (by dsimp [r0]; omega)]
              simp only [decide_eq_true_eq]; exact ⟨b, rfl⟩
            have hqa1 : Function.update (Function.update (Function.update (Function.update (encBos V.circ r0 x) (mainClkModeBos r0) false) (mainClkModeBos r1) true) qa0 false) qb0 false qa1 = false := by
              have hne1 : qa1 ≠ qb0 := fun h => hab (qModeBos_inj h).1
              have hne2 : qa1 ≠ qa0 := fun h => hadva (qModeBos_inj h).2.1
              have h1' : qa1 ≠ mainClkModeBos r1 := fun h => by have := isClkModeBos_qModeBos a (V.circ.genOf ⟨rVal + 1 - n, by omega⟩ a) (x a); change isClkModeBos qa1 = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              have h0' : qa1 ≠ mainClkModeBos r0 := fun h => by have := isClkModeBos_qModeBos a (V.circ.genOf ⟨rVal + 1 - n, by omega⟩ a) (x a); change isClkModeBos qa1 = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              rw [Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne h1', Function.update_of_ne h0']
              unfold encBos clkOfBos; rw [dite_eq_right (by dsimp [r0]; omega), ite_eq_right h0', dite_eq_right (by dsimp [r0]; omega), dite_eq_left (by dsimp [r0]; omega)]
              simp only [decide_eq_false_iff_not, not_exists]; intro j hj; obtain ⟨rfl, hm, _⟩ := qModeBos_inj hj; exact hadva hm
            have hqb1 : Function.update (Function.update (Function.update (Function.update (Function.update (encBos V.circ r0 x) (mainClkModeBos r0) false) (mainClkModeBos r1) true) qa0 false) qb0 false) qa1 true qb1 = false := by
              have hne0 : qb1 ≠ qa1 := fun h => hab (qModeBos_inj h).1.symm
              have hne1 : qb1 ≠ qb0 := fun h => hadvb (qModeBos_inj h).2.1
              have hne2 : qb1 ≠ qa0 := fun h => hab (qModeBos_inj h).1.symm
              have h1' : qb1 ≠ mainClkModeBos r1 := fun h => by have := isClkModeBos_qModeBos b (V.circ.genOf ⟨rVal + 1 - n, by omega⟩ b) (x b); change isClkModeBos qb1 = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              have h0' : qb1 ≠ mainClkModeBos r0 := fun h => by have := isClkModeBos_qModeBos b (V.circ.genOf ⟨rVal + 1 - n, by omega⟩ b) (x b); change isClkModeBos qb1 = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              rw [Function.update_of_ne hne0, Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne h1', Function.update_of_ne h0']
              unfold encBos clkOfBos; rw [dite_eq_right (by dsimp [r0]; omega), ite_eq_right h0', dite_eq_right (by dsimp [r0]; omega), dite_eq_left (by dsimp [r0]; omega)]
              simp only [decide_eq_false_iff_not, not_exists]; intro j hj; obtain ⟨rfl, hm, _⟩ := qModeBos_inj hj; exact hadvb hm
            rw [henc, sum_ite_update_true _ _ _ hqb1, sum_ite_update_true _ _ _ hqa1,
                sum_ite_update_false _ _ _ hqb0, sum_ite_update_false _ _ _ hqa0,
                sum_ite_update_true _ _ _ hc1, sum_ite_update_false _ _ _ hc0, ih (by omega) x]
            have hbal : ((k (mainClkModeBos r1) : ℤ) - k (mainClkModeBos r0)) +
                (((k qa1 : ℤ) - k qa0) + ((k qb1 : ℤ) - k qb0)) = 0 := by
              rw [hk6 (mainClkModeBos r1) (mainClkModeBos r0) qa1 qa0 qb1 qb0
                (isClkModeBos_mainClkModeBos r1) (isClkModeBos_mainClkModeBos r0)
                (isClkModeBos_qModeBos _ _ _) (isClkModeBos_qModeBos _ _ _)
                (isClkModeBos_qModeBos _ _ _) (isClkModeBos_qModeBos _ _ _)]
              intro i
              have hneg : negClkForm V.circ (mainClkModeBos r1) i - negClkForm V.circ (mainClkModeBos r0) i =
                  (modeLinFormBos V.circ qa1 i - modeLinFormBos V.circ qa0 i) +
                  (modeLinFormBos V.circ qb1 i - modeLinFormBos V.circ qb0 i) := by
                rw [negClkForm_mainClk_stage2 V.circ (r := r1) (by dsimp [r1]; omega) (by dsimp [r1]; omega),
                    negClkForm_mainClk_stage2 V.circ (r := r0) (by dsimp [r0]; omega) (by dsimp [r0]; omega),
                    modeLinFormBos_qModeBos, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos, modeLinFormBos_qModeBos,
                    ← Finset.add_sum_erase Finset.univ (fun j : Fin n => unitVec (qVarBos j (V.circ.genOf ⟨r1.val - n, by dsimp [r1]; omega⟩ j)) i) (Finset.mem_univ a),
                    ← Finset.add_sum_erase (Finset.univ.erase a) (fun j : Fin n => unitVec (qVarBos j (V.circ.genOf ⟨r1.val - n, by dsimp [r1]; omega⟩ j)) i) (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
                    ← Finset.add_sum_erase Finset.univ (fun j : Fin n => unitVec (qVarBos j (V.circ.genOf ⟨r0.val - n, by dsimp [r0]; omega⟩ j)) i) (Finset.mem_univ a),
                    ← Finset.add_sum_erase (Finset.univ.erase a) (fun j : Fin n => unitVec (qVarBos j (V.circ.genOf ⟨r0.val - n, by dsimp [r0]; omega⟩ j)) i) (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
                have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, unitVec (qVarBos j (V.circ.genOf ⟨r1.val - n, by dsimp [r1]; omega⟩ j)) i =
                    ∑ j ∈ (Finset.univ.erase a).erase b, unitVec (qVarBos j (V.circ.genOf ⟨r0.val - n, by dsimp [r0]; omega⟩ j)) i :=
                  Finset.sum_congr rfl fun j hj => by
                    rw [hother j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)]
                rw [hrest]; ring
              unfold negClkForm at hneg; linarith
            linarith
        · -- Stage 3 step `r0 → r1`
          have hr0_ge : n + L_circ ≤ r0.val := by dsimp [r0]; omega
          have hr0_lt : r0.val < totalStepsBos n L_circ := by dsimp [r0]; omega
          rcases encBos_stage3_succ V.circ hr0_ge hr0_lt x with
            ⟨hclk0, hclk1, hq_occ, henc⟩ | ⟨hclk0, hclk1, hq_emp, henc⟩ | ⟨kd, hkdm, hclk0, hclk1, hd_emp, henc⟩
          · -- Main → Main annihilation
            set m : Fin n := ⟨r0.val - (n + L_circ), by unfold totalStepsBos at hr0_lt; omega⟩
            set qm := qModeBos m (V.circ.genOf (Fin.last L_circ) m) false
            have hc0 : encBos V.circ r0 x (mainClkModeBos r0) = true := by
              rw [encBos_clk_iff V.circ r0 x (isClkModeBos_mainClkModeBos r0), hclk0]
            have hq0 : Function.update (encBos V.circ r0 x) (mainClkModeBos r0) false qm = true := by
              have hnc : qm ≠ mainClkModeBos r0 := fun h => by have := isClkModeBos_qModeBos m (V.circ.genOf (Fin.last L_circ) m) false; change isClkModeBos qm = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              rw [Function.update_of_ne hnc]; exact hq_occ
            have hc1 : Function.update (Function.update (encBos V.circ r0 x) (mainClkModeBos r0) false) qm false (mainClkModeBos r1) = false := by
              have hne1 : mainClkModeBos r1 ≠ qm := fun h => by have := isClkModeBos_qModeBos m (V.circ.genOf (Fin.last L_circ) m) false; change isClkModeBos qm = false at this; rw [← h, isClkModeBos_mainClkModeBos] at this; cases this
              have hne0 : mainClkModeBos r1 ≠ mainClkModeBos r0 := fun h => by have := congrArg Fin.val (mainClkModeBos_inj h); dsimp [r0, r1] at this; omega
              rw [Function.update_of_ne hne1, Function.update_of_ne hne0]
              cases hv : encBos V.circ r0 x (mainClkModeBos r1)
              · rfl
              · exact absurd ((encBos_clk_iff V.circ r0 x (isClkModeBos_mainClkModeBos r1)).mp hv) (by rw [hclk0]; exact hne0)
            rw [henc, sum_ite_update_true _ _ _ hc1, sum_ite_update_false _ _ _ hq0, sum_ite_update_false _ _ _ hc0, ih (by omega) x]
            have hbal : (k (mainClkModeBos r1) : ℤ) - k (mainClkModeBos r0) - k qm = 0 := by
              rw [(hk3 (mainClkModeBos r1) (mainClkModeBos r0) qm (isClkModeBos_mainClkModeBos r1) (isClkModeBos_mainClkModeBos r0) (isClkModeBos_qModeBos _ _ _)).2]
              intro i
              have hneg : negClkForm V.circ (mainClkModeBos r1) i + modeLinFormBos V.circ qm i = negClkForm V.circ (mainClkModeBos r0) i := by
                rw [negClkForm_mainClk_stage3 V.circ (r := r1) (by dsimp [r1]; omega), modeLinFormBos_qModeBos]
                by_cases hgt : n + L_circ < r0.val
                · rw [negClkForm_mainClk_stage3 V.circ (r := r0) hgt,
                      ← Finset.add_sum_erase Finset.univ (fun j : Fin n => if r1.val - (n + L_circ) ≤ j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) (Finset.mem_univ m),
                      ← Finset.add_sum_erase Finset.univ (fun j : Fin n => if r0.val - (n + L_circ) ≤ j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) (Finset.mem_univ m)]
                  simp only [show ¬(r1.val - (n + L_circ) ≤ m.val) by dsimp [r1, r0, m]; omega,
                    show r0.val - (n + L_circ) ≤ m.val by dsimp [m]; omega, ↓reduceIte, zero_add]
                  have hrest : ∑ j ∈ Finset.univ.erase m, (if r1.val - (n + L_circ) ≤ j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) =
                      ∑ j ∈ Finset.univ.erase m, (if r0.val - (n + L_circ) ≤ j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) :=
                    Finset.sum_congr rfl fun j hj => by
                      have hne : j.val ≠ m.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
                      by_cases hle : r0.val - (n + L_circ) ≤ j.val
                      · rw [ite_eq_left (by dsimp [r1, r0, m] at hle hne ⊢; omega), ite_eq_left hle]
                      · rw [ite_eq_right (by dsimp [r1, r0, m] at hle hne ⊢; omega), ite_eq_right hle]
                  rw [hrest, add_comm]
                · have hr0_eq : r0.val = n + L_circ := by dsimp [r0] at hr0_ge hgt ⊢; omega
                  rw [negClkForm_mainClk_stage2 V.circ (r := r0) (by omega) (by omega)]
                  have hlast : (⟨r0.val - n, by omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ := Fin.ext (by change r0.val - n = L_circ; omega)
                  simp_rw [hlast]
                  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n => if r1.val - (n + L_circ) ≤ j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) (Finset.mem_univ m),
                      ← Finset.add_sum_erase Finset.univ (fun j : Fin n => unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i) (Finset.mem_univ m)]
                  simp only [show ¬(r1.val - (n + L_circ) ≤ m.val) by dsimp [r1, r0, m]; omega, ↓reduceIte, zero_add]
                  have hrest : ∑ j ∈ Finset.univ.erase m, (if r1.val - (n + L_circ) ≤ j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) =
                      ∑ j ∈ Finset.univ.erase m, unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i :=
                    Finset.sum_congr rfl fun j hj => by
                      have hne : j.val ≠ m.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
                      rw [ite_eq_left (by dsimp [r0] at hr0_eq; dsimp [r1, r0, m] at hne ⊢; omega)]
                  rw [hrest, add_comm]
              unfold negClkForm at hneg; linarith
            linarith
          · -- Main → Detour creation
            set m : Fin n := ⟨r0.val - (n + L_circ), by unfold totalStepsBos at hr0_lt; omega⟩
            set qm := qModeBos m (V.circ.genOf (Fin.last L_circ) m) false
            have hc0 : encBos V.circ r0 x (mainClkModeBos r0) = true := by
              rw [encBos_clk_iff V.circ r0 x (isClkModeBos_mainClkModeBos r0), hclk0]
            have hc1 : Function.update (encBos V.circ r0 x) (mainClkModeBos r0) false (detClkModeBos m m) = false := by
              have hne : detClkModeBos (L_circ := L_circ) m m ≠ mainClkModeBos r0 := fun h => by
                have h1 := (mainClkModeBos_bounds r0).2; have h2 := (detClkModeBos_bounds (L_circ := L_circ) m m).1; rw [h] at h2; omega
              rw [Function.update_of_ne hne]
              cases hv : encBos V.circ r0 x (detClkModeBos m m)
              · rfl
              · exact absurd ((encBos_clk_iff V.circ r0 x (isClkModeBos_detClkModeBos m m)).mp hv) (by rw [hclk0]; exact hne)
            have hq0 : Function.update (Function.update (encBos V.circ r0 x) (mainClkModeBos r0) false) (detClkModeBos m m) true qm = false := by
              have hnc1 : qm ≠ detClkModeBos m m := fun h => by have := isClkModeBos_qModeBos m (V.circ.genOf (Fin.last L_circ) m) false; change isClkModeBos qm = false at this; rw [h, isClkModeBos_detClkModeBos] at this; cases this
              have hnc0 : qm ≠ mainClkModeBos r0 := fun h => by have := isClkModeBos_qModeBos m (V.circ.genOf (Fin.last L_circ) m) false; change isClkModeBos qm = false at this; rw [h, isClkModeBos_mainClkModeBos] at this; cases this
              rw [Function.update_of_ne hnc1, Function.update_of_ne hnc0]; exact hq_emp
            rw [henc, sum_ite_update_true _ _ _ hq0, sum_ite_update_true _ _ _ hc1, sum_ite_update_false _ _ _ hc0, ih (by omega) x]
            have hbal : (k (detClkModeBos m m) : ℤ) - k (mainClkModeBos r0) + k qm = 0 := by
              rw [(hk3 (detClkModeBos m m) (mainClkModeBos r0) qm (isClkModeBos_detClkModeBos m m) (isClkModeBos_mainClkModeBos r0) (isClkModeBos_qModeBos _ _ _)).1]
              intro i
              have hneg : negClkForm V.circ (detClkModeBos m m) i = negClkForm V.circ (mainClkModeBos r0) i + modeLinFormBos V.circ qm i := by
                rw [negClkForm_detClk, ite_eq_left le_rfl, modeLinFormBos_qModeBos]
                have hdet0 : ∑ u : Fin n, (if m.val < u.val ∧ u.val ≤ m.val then unitVec (detVarBos (L_circ := L_circ) m u) i else 0) = 0 :=
                  Finset.sum_eq_zero fun u _ => ite_eq_right (by omega)
                rw [hdet0, add_zero]
                by_cases hgt : n + L_circ < r0.val
                · rw [negClkForm_mainClk_stage3 V.circ (r := r0) hgt,
                      ← Finset.add_sum_erase Finset.univ (fun j : Fin n => if r0.val - (n + L_circ) ≤ j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) (Finset.mem_univ m),
                      ← Finset.add_sum_erase Finset.univ (fun j : Fin n => if m.val < j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) (Finset.mem_univ m)]
                  simp only [lt_self_iff_false, ↓reduceIte, zero_add, show r0.val - (n + L_circ) ≤ m.val by dsimp [m]; omega]
                  have hrest : ∑ j ∈ Finset.univ.erase m, (if m.val < j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) =
                      ∑ j ∈ Finset.univ.erase m, (if r0.val - (n + L_circ) ≤ j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) :=
                    Finset.sum_congr rfl fun j hj => by
                      have hne : j.val ≠ m.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
                      by_cases hlt : m.val < j.val
                      · rw [ite_eq_left hlt, ite_eq_left (by dsimp [m] at hlt; omega)]
                      · rw [ite_eq_right hlt, ite_eq_right (by dsimp [m] at hlt hne; omega)]
                  rw [hrest]; ring
                · have hr0_eq : r0.val = n + L_circ := by dsimp [r0] at hr0_ge hgt ⊢; omega
                  rw [negClkForm_mainClk_stage2 V.circ (r := r0) (by omega) (by omega)]
                  have hlast : (⟨r0.val - n, by omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ := Fin.ext (by change r0.val - n = L_circ; omega)
                  simp_rw [hlast]
                  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n => unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i) (Finset.mem_univ m),
                      ← Finset.add_sum_erase Finset.univ (fun j : Fin n => if m.val < j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) (Finset.mem_univ m)]
                  simp only [lt_self_iff_false, ↓reduceIte, zero_add]
                  have hrest : ∑ j ∈ Finset.univ.erase m, (if m.val < j.val then unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i else 0) =
                      ∑ j ∈ Finset.univ.erase m, unitVec (qVarBos j (V.circ.genOf (Fin.last L_circ) j)) i :=
                    Finset.sum_congr rfl fun j hj => by
                      have hne : j.val ≠ m.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
                      rw [ite_eq_left (by dsimp [m] at hne ⊢; omega)]
                  rw [hrest]; ring
              unfold negClkForm at hneg; linarith
            linarith
          · -- Detour → Detour creation
            set m : Fin n := ⟨r0.val - (n + L_circ), by unfold totalStepsBos at hr0_lt; omega⟩
            set s0 : Fin n := ⟨m.val - 1, by omega⟩
            have hc0 : encBos V.circ r0 x (detClkModeBos kd s0) = true := by
              rw [encBos_clk_iff V.circ r0 x (isClkModeBos_detClkModeBos kd s0), hclk0]
            have hc1 : Function.update (encBos V.circ r0 x) (detClkModeBos kd s0) false (detClkModeBos kd m) = false := by
              have hne : detClkModeBos (L_circ := L_circ) kd m ≠ detClkModeBos kd s0 := fun h => by
                have := congrArg Fin.val (detClkModeBos_inj h).2; dsimp [s0] at this; omega
              rw [Function.update_of_ne hne]
              cases hv : encBos V.circ r0 x (detClkModeBos kd m)
              · rfl
              · exact absurd ((encBos_clk_iff V.circ r0 x (isClkModeBos_detClkModeBos kd m)).mp hv) (by rw [hclk0]; exact hne)
            have hd0 : Function.update (Function.update (encBos V.circ r0 x) (detClkModeBos kd s0) false) (detClkModeBos kd m) true (detBosMode kd m) = false := by
              have hnc1 : detBosMode (L_circ := L_circ) kd m ≠ detClkModeBos kd m := fun h => by have := isClkModeBos_detBosMode (L_circ := L_circ) kd m; rw [h, isClkModeBos_detClkModeBos] at this; cases this
              have hnc0 : detBosMode (L_circ := L_circ) kd m ≠ detClkModeBos kd s0 := fun h => by have := isClkModeBos_detBosMode (L_circ := L_circ) kd m; rw [h, isClkModeBos_detClkModeBos] at this; cases this
              rw [Function.update_of_ne hnc1, Function.update_of_ne hnc0]; exact hd_emp
            rw [henc, sum_ite_update_true _ _ _ hd0, sum_ite_update_true _ _ _ hc1, sum_ite_update_false _ _ _ hc0, ih (by omega) x]
            have hbal : (k (detClkModeBos kd m) : ℤ) - k (detClkModeBos kd s0) + k (detBosMode kd m) = 0 := by
              rw [(hk3 (detClkModeBos kd m) (detClkModeBos kd s0) (detBosMode kd m)
                (isClkModeBos_detClkModeBos kd m) (isClkModeBos_detClkModeBos kd s0) (isClkModeBos_detBosMode kd m)).1]
              intro i
              have hneg : negClkForm V.circ (detClkModeBos kd m) i = negClkForm V.circ (detClkModeBos kd s0) i + modeLinFormBos V.circ (detBosMode kd m) i := by
                rw [negClkForm_detClk, ite_eq_left (le_of_lt hkdm), negClkForm_detClk, ite_eq_left (by dsimp [s0]; omega), modeLinFormBos_detBosMode,
                    ← Finset.add_sum_erase Finset.univ (fun u : Fin n => if kd.val < u.val ∧ u.val ≤ m.val then unitVec (detVarBos (L_circ := L_circ) kd u) i else 0) (Finset.mem_univ m),
                    ← Finset.add_sum_erase Finset.univ (fun u : Fin n => if kd.val < u.val ∧ u.val ≤ s0.val then unitVec (detVarBos (L_circ := L_circ) kd u) i else 0) (Finset.mem_univ m)]
                simp only [hkdm, le_rfl, and_self, show ¬(m.val ≤ s0.val) by dsimp [s0]; omega, and_false, ↓reduceIte, zero_add]
                have hrest : ∑ u ∈ Finset.univ.erase m, (if kd.val < u.val ∧ u.val ≤ m.val then unitVec (detVarBos (L_circ := L_circ) kd u) i else 0) =
                    ∑ u ∈ Finset.univ.erase m, (if kd.val < u.val ∧ u.val ≤ s0.val then unitVec (detVarBos (L_circ := L_circ) kd u) i else 0) :=
                  Finset.sum_congr rfl fun u hu => by
                    have hne : u.val ≠ m.val := fun h => Finset.ne_of_mem_erase hu (Fin.ext h)
                    by_cases hc : kd.val < u.val ∧ u.val ≤ s0.val
                    · rw [ite_eq_left (by dsimp [s0] at hc; omega), ite_eq_left hc]
                    · rw [ite_eq_right (by dsimp [s0] at hc; omega), ite_eq_right hc]
                rw [hrest]; ring
              unfold negClkForm at hneg; linarith
            linarith
  have hr_eq : fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encBos V.circ r x) =
      ((∑ p : Fin (modesBos n L_circ), if encBos V.circ r x p then (k p : ℤ) else 0 : ℤ) : ℝ) * Δ_det := by
    unfold fermiSeaEnergy
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hr_eq, hint r.val r.isLt x]; simp

/-! ### Part 4c-3: Exact Resonant Action of `fixedBosonImpurity12` on `bosStageVec` -/

private lemma etaBosC_star {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 12) (p : Fin (modesBos n L_circ)) :
    star (etaBosC C α p) = etaBosC C α p := by
  simp [etaBosC]

private lemma etaBosC_disj {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {α β : Fin 12} (hαβ : α ≠ β) (p : Fin (modesBos n L_circ))
    (hp : etaBosC V.circ α p ≠ 0) : etaBosC V.circ β p = 0 := by
  have hM : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; have := V.hn_ge; omega
  have hpR : etaBos V.circ α p ≠ 0 := fun h => hp (by simp [etaBosC, h])
  have hch : chanBos V.circ p = α := chanBos_eq_of_etaBos_ne_zero V.circ hM hpR
  simp [etaBosC, etaBos_supp V.circ hM β p (by rw [hch]; exact hαβ)]

private lemma isClkModeBos_of_etaBos_clk {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {α : Fin 12} (hα : α = 4 ∨ α = 5 ∨ α = 10 ∨ α = 11) {p : Fin (modesBos n L_circ)}
    (hp : etaBos V.circ α p ≠ 0) :
    isClkModeBos p = true ∨ ∃ β : Fin 10, p = locModeBos β := by
  have hM : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; have := V.hn_ge; omega
  have hch : chanBos V.circ p = α := chanBos_eq_of_etaBos_ne_zero V.circ hM hp
  rcases modeBos_cases p with ⟨j, m, rail, rfl⟩ | ⟨k, s, rfl⟩ | ⟨r, rfl⟩ | ⟨k, s, rfl⟩ | ⟨β, rfl⟩
  · exfalso; rw [chanBos_qModeBos] at hch
    have hne := bosBankOrb_ne_clk (V.circ.genBank j m) rail
    rcases hα with rfl | rfl | rfl | rfl
    · exact hne.1 hch
    · exact hne.2.1 hch
    · exact hne.2.2.1 hch
    · exact hne.2.2.2 hch
  · exfalso; rw [chanBos_detBosMode] at hch
    rcases hα with rfl | rfl | rfl | rfl <;> exact absurd hch (by decide)
  · exact Or.inl (isClkModeBos_mainClkModeBos r)
  · exact Or.inl (isClkModeBos_detClkModeBos k s)
  · exact Or.inr ⟨β, rfl⟩

private lemma isClkModeBos_of_etaBos_clk_not_loc {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {α : Fin 12} (hα : α = 4 ∨ α = 5 ∨ α = 10 ∨ α = 11) {p : Fin (modesBos n L_circ)}
    (hp : etaBos V.circ α p ≠ 0) (hnl : ∀ β : Fin 10, p ≠ locModeBos β) :
    isClkModeBos p = true := by
  rcases isClkModeBos_of_etaBos_clk V hα hp with h | ⟨β, hβ⟩
  · exact h
  · exact absurd hβ (hnl β)

private lemma isClkModeBos_of_etaBos_clk_res {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {α_out : Fin 12} (hα_out : α_out = 4 ∨ α_out = 5 ∨ α_out = 10 ∨ α_out = 11)
    {c_out c_in : Fin (modesBos n L_circ)}
    (hc_in : isClkModeBos c_in = true) (hη_out : etaBos V.circ α_out c_out ≠ 0)
    (k : Fin (modesBos n L_circ) → ℕ)
    (hk_sep : ∀ c q1 q2 q3 : Fin (modesBos n L_circ), isClkModeBos c = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false → isClkModeBos q3 = false →
      k q1 + k q2 + k q3 < k c)
    (hres : (∃ q, isClkModeBos q = false ∧ ((k c_out : ℤ) + k q - k c_in = 0 ∨ (k c_out : ℤ) - k q - k c_in = 0)) ∨
            (∃ q1 q2, isClkModeBos q1 = false ∧ isClkModeBos q2 = false ∧ ((k c_out : ℤ) - k c_in) + ((k q1 : ℤ) - k q2) = 0) ∨
            (∃ q1 q2 q3 q4, isClkModeBos q1 = false ∧ isClkModeBos q2 = false ∧ isClkModeBos q3 = false ∧ isClkModeBos q4 = false ∧
              ((k c_out : ℤ) - k c_in) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) = 0)) :
    isClkModeBos c_out = true := by
  rcases isClkModeBos_of_etaBos_clk V hα_out hη_out with h | ⟨β, rfl⟩
  · exact h
  · exfalso
    have hloc : isClkModeBos (locModeBos (n := n) (L_circ := L_circ) β) = false := isClkModeBos_locModeBos β
    rcases hres with ⟨q, hq, h3 | h3⟩ | ⟨q1, q2, hq1, _, h4⟩ | ⟨q1, q2, q3, q4, hq1, _, hq3, _, h6⟩
    · have hlt := hk_sep c_in (locModeBos β) q q hc_in hloc hq hq; omega
    · have hlt := hk_sep c_in (locModeBos β) q q hc_in hloc hq hq; omega
    · have hlt := hk_sep c_in (locModeBos β) q1 q1 hc_in hloc hq1 hq1; omega
    · have hlt := hk_sep c_in (locModeBos β) q1 q3 hc_in hloc hq1 hq3; omega

private lemma isClkModeBos_false_of_etaBos_nonclk {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {α : Fin 12} (hα : α ≠ 4 ∧ α ≠ 5 ∧ α ≠ 10 ∧ α ≠ 11) {p : Fin (modesBos n L_circ)}
    (hp : etaBos V.circ α p ≠ 0) : isClkModeBos p = false := by
  have hM : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; have := V.hn_ge; omega
  have hch := chanBos_eq_of_etaBos_ne_zero V.circ hM hp
  exact isClkModeBos_false_of_chan_qubit V.circ ⟨by rw [hch]; exact hα.1, by rw [hch]; exact hα.2.1,
    by rw [hch]; exact hα.2.2.1, by rw [hch]; exact hα.2.2.2⟩

/-- Exact action of `(bosonAnnih c_out)ᴴ * (bosonAnnih q)ᴴ * bosonAnnih c_in` on a Fock basis state. -/
private lemma bos3w_create_op_mulVec {N : ℕ} (c_out q c_in : Fin N) (cfg : Fin N → Bool)
    (hne1 : c_out ≠ q) (hne2 : c_out ≠ c_in) (hne3 : q ≠ c_in) :
    ((bosonAnnih c_out)ᴴ * (bosonAnnih q)ᴴ * bosonAnnih c_in) *ᵥ (fockBasisVec cfg).ofLp =
      if cfg c_in = true ∧ cfg q = false ∧ cfg c_out = false then
        (fockBasisVec (Function.update (Function.update (Function.update cfg c_in false) c_out true) q true)).ofLp
      else 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, bosonAnnih_mulVec_basis]
  by_cases h1 : cfg c_in = true
  · rw [ite_eq_left h1, bosonCreate_mulVec_basis, Function.update_of_ne hne3]
    by_cases h2 : cfg q = false
    · rw [ite_eq_left h2, bosonCreate_mulVec_basis, Function.update_of_ne hne1, Function.update_of_ne hne2]
      by_cases h3 : cfg c_out = false
      · rw [ite_eq_left h3, ite_eq_left ⟨h1, h2, h3⟩]
        congr 2; funext p
        by_cases hp1 : p = q
        · subst hp1; simp [hne1.symm]
        · by_cases hp2 : p = c_out
          · subst hp2; simp [hne1]
          · simp [Function.update_of_ne hp1, Function.update_of_ne hp2]
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 h.2.2)]
    · rw [ite_eq_right h2, Matrix.mulVec_zero, ite_eq_right (fun h => h2 h.2.1)]
  · rw [ite_eq_right h1, Matrix.mulVec_zero, Matrix.mulVec_zero, ite_eq_right (fun h => h1 h.1)]

/-- Exact action of `(bosonAnnih c_out)ᴴ * bosonAnnih c_in * bosonAnnih q` on a Fock basis state. -/
private lemma bos3w_annih_op_mulVec {N : ℕ} (c_out c_in q : Fin N) (cfg : Fin N → Bool)
    (hne1 : c_out ≠ c_in) (hne2 : c_out ≠ q) (hne3 : c_in ≠ q) :
    ((bosonAnnih c_out)ᴴ * bosonAnnih c_in * bosonAnnih q) *ᵥ (fockBasisVec cfg).ofLp =
      if cfg c_in = true ∧ cfg q = true ∧ cfg c_out = false then
        (fockBasisVec (Function.update (Function.update (Function.update cfg c_in false) q false) c_out true)).ofLp
      else 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, bosonAnnih_mulVec_basis]
  by_cases h2 : cfg q = true
  · rw [ite_eq_left h2, bosonAnnih_mulVec_basis, Function.update_of_ne hne3]
    by_cases h1 : cfg c_in = true
    · rw [ite_eq_left h1, bosonCreate_mulVec_basis, Function.update_of_ne hne1, Function.update_of_ne hne2]
      by_cases h3 : cfg c_out = false
      · rw [ite_eq_left h3, ite_eq_left ⟨h1, h2, h3⟩]
        congr 2; funext p
        by_cases hp0 : p = c_out
        · subst hp0; simp
        · by_cases hp1 : p = q
          · subst hp1; simp [hne2.symm, Function.update_of_ne hne3.symm]
          · by_cases hp2 : p = c_in
            · subst hp2; simp [hne1.symm, Function.update_of_ne hne3]
            · simp [Function.update_of_ne hp0, Function.update_of_ne hp1, Function.update_of_ne hp2]
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 h.2.2)]
    · rw [ite_eq_right h1, Matrix.mulVec_zero, ite_eq_right (fun h => h1 h.1)]
  · rw [ite_eq_right h2, Matrix.mulVec_zero, Matrix.mulVec_zero, ite_eq_right (fun h => h2 h.2.1)]

/-- Exact action of `((bosonAnnih c_out)ᴴ * bosonAnnih c_in) * ((bosonAnnih q1)ᴴ * bosonAnnih q2)` on a Fock basis state. -/
private lemma bos4w_op_mulVec {N : ℕ} (c_out c_in q1 q2 : Fin N) (cfg : Fin N → Bool)
    (hc : c_out ≠ c_in) (hq : q1 ≠ q2) (hdisj1 : c_out ≠ q1) (hdisj2 : c_out ≠ q2)
    (hdisj3 : c_in ≠ q1) (hdisj4 : c_in ≠ q2) :
    (((bosonAnnih c_out)ᴴ * bosonAnnih c_in) * ((bosonAnnih q1)ᴴ * bosonAnnih q2)) *ᵥ (fockBasisVec cfg).ofLp =
      if cfg c_in = true ∧ cfg c_out = false ∧ cfg q2 = true ∧ cfg q1 = false then
        (fockBasisVec (Function.update (Function.update (Function.update (Function.update cfg c_in false)
          c_out true) q2 false) q1 true)).ofLp
      else 0 := by
  rw [← Matrix.mulVec_mulVec, bosonHop_mulVec_basis q1 q2 cfg]
  by_cases hq2 : cfg q2 = true
  · by_cases hq1 : cfg q1 = false
    · rw [ite_eq_left ⟨hq2, Or.inr hq1⟩, bosonHop_mulVec_basis c_out c_in _,
          Function.update_of_ne hdisj3, Function.update_of_ne hdisj4,
          Function.update_of_ne hdisj1, Function.update_of_ne hdisj2]
      by_cases hc1 : cfg c_in = true
      · by_cases hc2 : cfg c_out = false
        · rw [ite_eq_left ⟨hc1, Or.inr hc2⟩, ite_eq_left ⟨hc1, hc2, hq2, hq1⟩]
          congr 2; funext p
          simp only [Function.update_apply]; split_ifs <;> simp_all
        · rw [ite_eq_right (fun h => h.2.elim hc hc2), ite_eq_right (fun h => hc2 h.2.1)]
      · rw [ite_eq_right (fun h => hc1 h.1), ite_eq_right (fun h => hc1 h.1)]
    · rw [ite_eq_right (fun h => h.2.elim hq hq1), Matrix.mulVec_zero, ite_eq_right (fun h => hq1 h.2.2.2)]
  · rw [ite_eq_right (fun h => hq2 h.1), Matrix.mulVec_zero, ite_eq_right (fun h => hq2 h.2.2.1)]

/-- Exact action of `((bosonAnnih c_out)ᴴ * bosonAnnih c_in) * (((bosonAnnih q1)ᴴ * bosonAnnih q2) * ((bosonAnnih q3)ᴴ * bosonAnnih q4))` on a Fock basis state. -/
private lemma bos6w_op_mulVec {N : ℕ} (c_out c_in q1 q2 q3 q4 : Fin N) (cfg : Fin N → Bool)
    (hc : c_out ≠ c_in) (hq12 : q1 ≠ q2) (hq34 : q3 ≠ q4)
    (h13 : q1 ≠ q3) (h14 : q1 ≠ q4) (h23 : q2 ≠ q3) (h24 : q2 ≠ q4)
    (hc1 : c_out ≠ q1) (hc2 : c_out ≠ q2) (hc3 : c_out ≠ q3) (hc4 : c_out ≠ q4)
    (hd1 : c_in ≠ q1) (hd2 : c_in ≠ q2) (hd3 : c_in ≠ q3) (hd4 : c_in ≠ q4) :
    (((bosonAnnih c_out)ᴴ * bosonAnnih c_in) *
      (((bosonAnnih q1)ᴴ * bosonAnnih q2) * ((bosonAnnih q3)ᴴ * bosonAnnih q4))) *ᵥ (fockBasisVec cfg).ofLp =
      if cfg c_in = true ∧ cfg c_out = false ∧ cfg q2 = true ∧ cfg q1 = false ∧ cfg q4 = true ∧ cfg q3 = false then
        (fockBasisVec (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update cfg c_in false) c_out true)
          q2 false) q4 false) q1 true) q3 true)).ofLp
      else 0 := by
  rw [← Matrix.mulVec_mulVec (v := (fockBasisVec cfg).ofLp),
      ← Matrix.mulVec_mulVec (v := (fockBasisVec cfg).ofLp), bosonHop_mulVec_basis q3 q4 cfg]
  by_cases h4 : cfg q4 = true
  · by_cases h3 : cfg q3 = false
    · rw [ite_eq_left ⟨h4, Or.inr h3⟩, bosonHop_mulVec_basis q1 q2 _,
          Function.update_of_ne h23, Function.update_of_ne h24,
          Function.update_of_ne h13, Function.update_of_ne h14]
      by_cases h2 : cfg q2 = true
      · by_cases h1 : cfg q1 = false
        · rw [ite_eq_left ⟨h2, Or.inr h1⟩, bosonHop_mulVec_basis c_out c_in _,
              Function.update_of_ne hd1, Function.update_of_ne hd2, Function.update_of_ne hd3, Function.update_of_ne hd4,
              Function.update_of_ne hc1, Function.update_of_ne hc2, Function.update_of_ne hc3, Function.update_of_ne hc4]
          by_cases hci : cfg c_in = true
          · by_cases hco : cfg c_out = false
            · rw [ite_eq_left ⟨hci, Or.inr hco⟩, ite_eq_left ⟨hci, hco, h2, h1, h4, h3⟩]
              congr 2; funext p
              simp only [Function.update_apply]; split_ifs <;> simp_all
            · rw [ite_eq_right (fun h => h.2.elim hc hco), ite_eq_right (fun h => hco h.2.1)]
          · rw [ite_eq_right (fun h => hci h.1), ite_eq_right (fun h => hci h.1)]
        · rw [ite_eq_right (fun h => h.2.elim hq12 h1), Matrix.mulVec_zero, ite_eq_right (fun h => h1 h.2.2.2.1)]
      · rw [ite_eq_right (fun h => h2 h.1), Matrix.mulVec_zero, ite_eq_right (fun h => h2 h.2.2.1)]
    · rw [ite_eq_right (fun h => h.2.elim hq34 h3), Matrix.mulVec_zero, Matrix.mulVec_zero, ite_eq_right (fun h => h3 h.2.2.2.2.2)]
  · rw [ite_eq_right (fun h => h4 h.1), Matrix.mulVec_zero, Matrix.mulVec_zero, ite_eq_right (fun h => h4 h.2.2.2.2.1)]

/-- Combined 3-wave coupling weight `w3w C c_out q c_in` across all 8 bulk+endpoint channels. -/
noncomputable def w3w {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (c_out q c_in : Fin (modesBos n L_circ)) : ℂ :=
  etaBosC C 5 c_out * etaBosC C 0 q * etaBosC C 4 c_in +
  etaBosC C 4 c_out * etaBosC C 0 q * etaBosC C 5 c_in +
  etaBosC C 5 c_out * etaBosC C 2 q * etaBosC C 4 c_in +
  etaBosC C 4 c_out * etaBosC C 2 q * etaBosC C 5 c_in +
  (uInBos C : ℂ) * (etaBosC C 5 c_out * etaBosC C 0 q * etaBosC C 10 c_in) +
  (uInBos C : ℂ) * (etaBosC C 10 c_out * etaBosC C 0 q * etaBosC C 5 c_in) +
  (uOutBos C : ℂ) * (etaBosC C 11 c_out * etaBosC C 0 q * etaBosC C 4 c_in) +
  (uOutBos C : ℂ) * (etaBosC C 4 c_out * etaBosC C 0 q * etaBosC C 11 c_in)

/-- Combined 4-wave gate weight `w4wOp C fwd q1 q2` (`fwd = true` for `d6† d5`, `false` for `d5† d6`). -/
noncomputable def w4wOp {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (fwd : Bool)
    (q1 q2 : Fin (modesBos n L_circ)) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (etaBosC C 6 q1 * etaBosC C 6 q2 - etaBosC C 7 q1 * etaBosC C 7 q2 +
     etaBosC C 6 q1 * etaBosC C 7 q2 + etaBosC C 7 q1 * etaBosC C 6 q2) +
  (etaBosC C 8 q1 * etaBosC C 8 q2 +
   (if fwd then Complex.exp (I * (Real.pi / 4 : ℂ)) else Complex.exp (-(I * (Real.pi / 4 : ℂ)))) *
     (etaBosC C 9 q1 * etaBosC C 9 q2)) +
  ((etaBosC C 8 q1 * etaBosC C 6 q2 + etaBosC C 9 q1 * etaBosC C 7 q2 +
    etaBosC C 6 q1 * etaBosC C 8 q2 + etaBosC C 7 q1 * etaBosC C 9 q2) +
   (etaBosC C 0 q1 * etaBosC C 6 q2 + etaBosC C 1 q1 * etaBosC C 7 q2 +
    etaBosC C 6 q1 * etaBosC C 0 q2 + etaBosC C 7 q1 * etaBosC C 1 q2) +
   (etaBosC C 2 q1 * etaBosC C 8 q2 + etaBosC C 3 q1 * etaBosC C 9 q2 +
    etaBosC C 8 q1 * etaBosC C 2 q2 + etaBosC C 9 q1 * etaBosC C 3 q2))

/-- Combined 4-wave coupling weight `w4w C c_out c_in q1 q2`. -/
noncomputable def w4w {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (c_out c_in q1 q2 : Fin (modesBos n L_circ)) : ℂ :=
  etaBosC C 5 c_out * etaBosC C 4 c_in * w4wOp C true q1 q2 +
  etaBosC C 4 c_out * etaBosC C 5 c_in * w4wOp C false q1 q2

/-- Combined 6-wave coupling weight `w6w C c_out c_in q1 q2 q3 q4`. -/
noncomputable def w6w {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (c_out c_in q1 q2 q3 q4 : Fin (modesBos n L_circ)) : ℂ :=
  etaBosC C 5 c_out * etaBosC C 4 c_in *
    (etaBosC C 0 q1 * etaBosC C 6 q2 * (etaBosC C 2 q3 * etaBosC C 8 q4 + etaBosC C 3 q3 * etaBosC C 9 q4) +
     etaBosC C 1 q1 * etaBosC C 7 q2 * (etaBosC C 2 q3 * etaBosC C 8 q4 - etaBosC C 3 q3 * etaBosC C 9 q4)) +
  etaBosC C 4 c_out * etaBosC C 5 c_in *
    (etaBosC C 6 q1 * etaBosC C 0 q2 * (etaBosC C 8 q3 * etaBosC C 2 q4 + etaBosC C 9 q3 * etaBosC C 3 q4) +
     etaBosC C 7 q1 * etaBosC C 1 q2 * (etaBosC C 8 q3 * etaBosC C 2 q4 - etaBosC C 9 q3 * etaBosC C 3 q4))

set_option maxHeartbeats 800000 in
/-- **Master Normal-Ordered Expansion of `resPart ε (fixedBosonImpurity12 ...)`**:
    Rewrites the full 12-mode bosonic impurity resonant part into exactly 4 clean sums
    (3-wave create, 3-wave annih, 4-wave gates, 6-wave CZ gates). -/
lemma resPart_fixedBosonImpurity12_expand {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (ε : Fin (modesBos n L_circ) → ℝ) :
    let N := modesBos n L_circ
    resPart ε (fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)) =
      (∑ c_out : Fin N, ∑ q : Fin N, ∑ c_in : Fin N,
        if ε c_out + ε q - ε c_in = 0 then
          w3w V.circ c_out q c_in • ((bosonAnnih c_out)ᴴ * (bosonAnnih q)ᴴ * bosonAnnih c_in)
        else 0) +
      (∑ c_out : Fin N, ∑ c_in : Fin N, ∑ q : Fin N,
        if ε c_out - ε c_in - ε q = 0 then
          w3w V.circ c_out q c_in • ((bosonAnnih c_out)ᴴ * bosonAnnih c_in * bosonAnnih q)
        else 0) +
      (∑ c_out : Fin N, ∑ c_in : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N,
        if (ε c_out - ε c_in) + (ε q1 - ε q2) = 0 then
          w4w V.circ c_out c_in q1 q2 • (((bosonAnnih c_out)ᴴ * bosonAnnih c_in) * ((bosonAnnih q1)ᴴ * bosonAnnih q2))
        else 0) +
      (∑ c_out : Fin N, ∑ c_in : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N,
        if (ε c_out - ε c_in) + ((ε q1 - ε q2) + (ε q3 - ε q4)) = 0 then
          w6w V.circ c_out c_in q1 q2 q3 q4 •
            (((bosonAnnih c_out)ᴴ * bosonAnnih c_in) *
              (((bosonAnnih q1)ᴴ * bosonAnnih q2) * ((bosonAnnih q3)ᴴ * bosonAnnih q4)))
        else 0) := by
  intro N
  let d : Fin 12 → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun α => dressedBosonAnnih (etaBosC V.circ α)
  -- Helper adjoint reorderings using exact bosonic commutativity between disjoint channels
  have h3a_adj : ∀ {a b c : Fin 12}, b ≠ a →
      ((d a)ᴴ * (d b)ᴴ * d c)ᴴ = (d c)ᴴ * d a * d b := fun {a b c} hba => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        dressedBosonAnnih_comm (etaBosC V.circ b) (etaBosC V.circ a), ← Matrix.mul_assoc]
  have h3b_adj : ∀ {a b c : Fin 12}, c ≠ b →
      ((d a)ᴴ * d b * d c)ᴴ = (d b)ᴴ * (d c)ᴴ * d a := fun {a b c} _ => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_assoc, dressedBosonCreate_comm (etaBosC V.circ c) (etaBosC V.circ b)]
  have hdisj0 : ∀ {u v : Fin 12}, u ≠ v → ∀ p, etaBosC V.circ u p = 0 ∨ etaBosC V.circ v p = 0 :=
    fun {u v} huv p => by
      by_cases h : etaBosC V.circ u p = 0
      · exact Or.inl h
      · exact Or.inr (etaBosC_disj V huv p h)
  have h4_adj : ∀ {a b : Fin 12}, (a ≠ 4 ∧ a ≠ 5) → (b ≠ 4 ∧ b ≠ 5) →
      ((d 5)ᴴ * d 4 * ((d a)ᴴ * d b))ᴴ = (d 4)ᴴ * d 5 * ((d b)ᴴ * d a) := fun {a b} ha hb => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact dressedBosonHop_comm_of_disj _ _ _ _
      (hdisj0 hb.1) (hdisj0 hb.2) (hdisj0 ha.1)
  have h6_adj : ∀ {a b c e : Fin 12},
      (a ≠ 4 ∧ a ≠ 5) → (b ≠ 4 ∧ b ≠ 5) → (c ≠ 4 ∧ c ≠ 5) → (e ≠ 4 ∧ e ≠ 5) →
      (a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e) →
      ((d 5)ᴴ * d 4 * ((d a)ᴴ * d b * ((d c)ᴴ * d e)))ᴴ =
        (d 4)ᴴ * d 5 * ((d b)ᴴ * d a * ((d e)ᴴ * d c)) := fun {a b c e} ha hb hc he hdisj_q => by
    have hcomm_clk : ∀ {u v : Fin 12}, (u ≠ 4 ∧ u ≠ 5) → (v ≠ 4 ∧ v ≠ 5) →
        ((d u)ᴴ * d v) * ((d 4)ᴴ * d 5) = ((d 4)ᴴ * d 5) * ((d u)ᴴ * d v) := fun {u v} hu hv =>
      dressedBosonHop_comm_of_disj _ _ _ _
        (hdisj0 hu.1) (hdisj0 hu.2) (hdisj0 hv.1)
    have hcomm_q : ((d e)ᴴ * d c) * ((d b)ᴴ * d a) = ((d b)ᴴ * d a) * ((d e)ᴴ * d c) :=
      dressedBosonHop_comm_of_disj _ _ _ _
        (hdisj0 hdisj_q.2.2.2.symm) (hdisj0 hdisj_q.2.1.symm)
        (hdisj0 hdisj_q.2.2.1.symm)
    calc ((d 5)ᴴ * d 4 * ((d a)ᴴ * d b * ((d c)ᴴ * d e)))ᴴ
        = ((d e)ᴴ * d c) * ((d b)ᴴ * d a) * ((d 4)ᴴ * d 5) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ((d b)ᴴ * d a) * ((d e)ᴴ * d c) * ((d 4)ᴴ * d 5) := by rw [hcomm_q]
      _ = ((d b)ᴴ * d a) * (((d e)ᴴ * d c) * ((d 4)ᴴ * d 5)) := by rw [Matrix.mul_assoc]
      _ = ((d b)ᴴ * d a) * (((d 4)ᴴ * d 5) * ((d e)ᴴ * d c)) := by rw [hcomm_clk he hc]
      _ = (((d b)ᴴ * d a) * ((d 4)ᴴ * d 5)) * ((d e)ᴴ * d c) := by rw [← Matrix.mul_assoc]
      _ = (((d 4)ᴴ * d 5) * ((d b)ᴴ * d a)) * ((d e)ᴴ * d c) := by rw [hcomm_clk hb ha]
      _ = (d 4)ᴴ * d 5 * ((d b)ᴴ * d a * ((d e)ᴴ * d c)) := by rw [Matrix.mul_assoc]
  have hstar_exp : star (Complex.exp (I * (Real.pi / 4 : ℂ))) = Complex.exp (-(I * (Real.pi / 4 : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [map_mul, map_div₀, map_ofNat]
  -- Expand fixedBosonImpurity12 into 4 clean groups BEFORE applying resPart_bos*!
  unfold fixedBosonImpurity12
  dsimp only
  change resPart ε _ = _
  simp only [mul_add, mul_sub, Matrix.mul_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [← Complex.star_def]
  rw [h3a_adj (a := 5) (b := 0) (c := 4) (by decide),
      h3b_adj (a := 5) (b := 4) (c := 0) (by decide),
      h3a_adj (a := 5) (b := 2) (c := 4) (by decide),
      h3b_adj (a := 5) (b := 4) (c := 2) (by decide),
      h3a_adj (a := 5) (b := 0) (c := 10) (by decide),
      h3b_adj (a := 5) (b := 10) (c := 0) (by decide),
      h3b_adj (a := 11) (b := 4) (c := 0) (by decide),
      h3a_adj (a := 11) (b := 0) (c := 4) (by decide),
      h4_adj (a := 6) (b := 6) (by decide) (by decide),
      h4_adj (a := 7) (b := 7) (by decide) (by decide),
      h4_adj (a := 6) (b := 7) (by decide) (by decide),
      h4_adj (a := 7) (b := 6) (by decide) (by decide),
      h4_adj (a := 8) (b := 8) (by decide) (by decide),
      h4_adj (a := 9) (b := 9) (by decide) (by decide),
      h4_adj (a := 8) (b := 6) (by decide) (by decide),
      h4_adj (a := 9) (b := 7) (by decide) (by decide),
      h4_adj (a := 6) (b := 8) (by decide) (by decide),
      h4_adj (a := 7) (b := 9) (by decide) (by decide),
      h4_adj (a := 0) (b := 6) (by decide) (by decide),
      h4_adj (a := 1) (b := 7) (by decide) (by decide),
      h4_adj (a := 6) (b := 0) (by decide) (by decide),
      h4_adj (a := 7) (b := 1) (by decide) (by decide),
      h4_adj (a := 2) (b := 8) (by decide) (by decide),
      h4_adj (a := 3) (b := 9) (by decide) (by decide),
      h4_adj (a := 8) (b := 2) (by decide) (by decide),
      h4_adj (a := 9) (b := 3) (by decide) (by decide),
      h6_adj (a := 0) (b := 6) (c := 2) (e := 8) (by decide) (by decide) (by decide) (by decide) (by decide),
      h6_adj (a := 0) (b := 6) (c := 3) (e := 9) (by decide) (by decide) (by decide) (by decide) (by decide),
      h6_adj (a := 1) (b := 7) (c := 2) (e := 8) (by decide) (by decide) (by decide) (by decide) (by decide),
      h6_adj (a := 1) (b := 7) (c := 3) (e := 9) (by decide) (by decide) (by decide) (by decide) (by decide),
      hstar_exp]
  have hgroup : ∀ (A1 A2 A3 A4 A5 A6 A7 A8 B1 B2 B3 B4 B5 B6 B7 B8 C1 C2 D1 D2 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      ((A1 + B1 + A3 + B3 + (C1 + D1)) + (B2 + A2 + B4 + A4 + (C2 + D2))) +
      ((A5 + B5 + (B7 + A7)) + (B6 + A6 + (A8 + B8))) =
      (A1 + A2 + A3 + A4 + A5 + A6 + A7 + A8) +
      (B1 + B2 + B3 + B4 + B5 + B6 + B7 + B8) +
      (C1 + C2) + (D1 + D2) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by abel
  -- Note smul distributes over the endpoint sums before grouping
  simp only [smul_add]
  rw [hgroup, resPart_add, resPart_add, resPart_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · -- 3-wave create group
    simp only [d, resPart_add, resPart_smul, resPart_bos3w_create, etaBosC_star,
      Finset.smul_sum, smul_ite, smul_zero, smul_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp only [add_zero, w3w, ← add_smul]
  · -- 3-wave annih group
    simp only [d, resPart_add, resPart_smul, resPart_bos3w_annih, etaBosC_star,
      Finset.smul_sum, smul_ite, smul_zero, smul_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp only [add_zero, w3w, ← add_smul]
    congr 1; ring
  · -- 4-wave gate group
    simp only [d, resPart_add, resPart_sub, resPart_smul, resPart_bos4w, etaBosC_star,
      smul_sub, Finset.smul_sum, smul_ite, smul_zero, smul_smul]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ =>
      Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ => ?_
    split_ifs <;> simp only [add_zero, sub_zero, w4w, w4wOp, ite_true, Bool.false_eq_true, ite_false, ← add_smul, ← sub_smul]
    congr 1; ring
  · -- 6-wave CZ group
    simp only [d, resPart_add, resPart_sub, resPart_bos6w, etaBosC_star,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ =>
      Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ =>
      Finset.sum_congr rfl fun q3 _ => Finset.sum_congr rfl fun q4 _ => ?_
    split_ifs <;> simp only [add_zero, sub_zero, w6w, ← add_smul, ← sub_smul]
    congr 1; ring

private lemma w3w_symm {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (c_out q c_in : Fin (modesBos n L_circ)) :
    w3w C c_out q c_in = w3w C c_in q c_out := by
  unfold w3w; ring

private lemma w3w_ne_zero_elim {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {c_out q c_in : Fin (modesBos n L_circ)} (hne : w3w V.circ c_out q c_in ≠ 0) :
    ∃ α_out α_in α_q : Fin 12,
      etaBos V.circ α_out c_out ≠ 0 ∧ etaBos V.circ α_q q ≠ 0 ∧ etaBos V.circ α_in c_in ≠ 0 ∧
      (α_out = 4 ∨ α_out = 5 ∨ α_out = 10 ∨ α_out = 11) ∧
      (α_in = 4 ∨ α_in = 5 ∨ α_in = 10 ∨ α_in = 11) ∧
      α_out ≠ α_in ∧ (α_q = 0 ∨ α_q = 2) ∧
      (α_in = 10 → α_out = 5) ∧ (α_in = 11 → α_out = 4) ∧
      (α_in = 5 → α_out ≠ 11) ∧ (α_in = 4 → α_out ≠ 10) := by
  have hterm : ∀ {a b c : Fin 12} {s : ℂ},
      s * (etaBosC V.circ a c_out * etaBosC V.circ b q * etaBosC V.circ c c_in) ≠ 0 →
      etaBos V.circ a c_out ≠ 0 ∧ etaBos V.circ b q ≠ 0 ∧ etaBos V.circ c c_in ≠ 0 := by
    intro a b c s h
    refine ⟨fun h0 => h (by simp [etaBosC, h0]), fun h0 => h (by simp [etaBosC, h0]), fun h0 => h (by simp [etaBosC, h0])⟩
  have hterm1 : ∀ {a b c : Fin 12},
      etaBosC V.circ a c_out * etaBosC V.circ b q * etaBosC V.circ c c_in ≠ 0 →
      etaBos V.circ a c_out ≠ 0 ∧ etaBos V.circ b q ≠ 0 ∧ etaBos V.circ c c_in ≠ 0 := fun h =>
    hterm (s := 1) (by simpa using h)
  by_contra hnone; push Not at hnone
  apply hne; unfold w3w
  have h1 : etaBosC V.circ 5 c_out * etaBosC V.circ 0 q * etaBosC V.circ 4 c_in = 0 := by
    by_contra h; obtain ⟨ha, hb, hc⟩ := hterm1 h; exact absurd (hnone 5 4 0 ha hb hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have h2 : etaBosC V.circ 4 c_out * etaBosC V.circ 0 q * etaBosC V.circ 5 c_in = 0 := by
    by_contra h; obtain ⟨ha, hb, hc⟩ := hterm1 h; exact absurd (hnone 4 5 0 ha hb hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have h3 : etaBosC V.circ 5 c_out * etaBosC V.circ 2 q * etaBosC V.circ 4 c_in = 0 := by
    by_contra h; obtain ⟨ha, hb, hc⟩ := hterm1 h; exact absurd (hnone 5 4 2 ha hb hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have h4 : etaBosC V.circ 4 c_out * etaBosC V.circ 2 q * etaBosC V.circ 5 c_in = 0 := by
    by_contra h; obtain ⟨ha, hb, hc⟩ := hterm1 h; exact absurd (hnone 4 5 2 ha hb hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have h5 : (uInBos V.circ : ℂ) * (etaBosC V.circ 5 c_out * etaBosC V.circ 0 q * etaBosC V.circ 10 c_in) = 0 := by
    by_contra h; obtain ⟨ha, hb, hc⟩ := hterm h; exact absurd (hnone 5 10 0 ha hb hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have h6 : (uInBos V.circ : ℂ) * (etaBosC V.circ 10 c_out * etaBosC V.circ 0 q * etaBosC V.circ 5 c_in) = 0 := by
    by_contra h; obtain ⟨ha, hb, hc⟩ := hterm h; exact absurd (hnone 10 5 0 ha hb hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have h7 : (uOutBos V.circ : ℂ) * (etaBosC V.circ 11 c_out * etaBosC V.circ 0 q * etaBosC V.circ 4 c_in) = 0 := by
    by_contra h; obtain ⟨ha, hb, hc⟩ := hterm h; exact absurd (hnone 11 4 0 ha hb hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have h8 : (uOutBos V.circ : ℂ) * (etaBosC V.circ 4 c_out * etaBosC V.circ 0 q * etaBosC V.circ 11 c_in) = 0 := by
    by_contra h; obtain ⟨ha, hb, hc⟩ := hterm h; exact absurd (hnone 4 11 0 ha hb hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  rw [h1, h2, h3, h4, h5, h6, h7, h8]; ring

/-- Evaluate `w3w` on any valid adjacent clock transition `(c_hi, q, c_lo)` at step `r : Fin M`:
    always equals `effKrawtchoukScaleBos V.circ * √((r+1)*(M-r))` (whenever `r < n` or `n + L_circ ≤ r`)! -/
private lemma w3w_eval_main_main {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (r : Fin (totalStepsBos n L_circ)) (hr_stage : r.val < n ∨ n + L_circ ≤ r.val)
    (j : Fin n) (m : Fin (L_circ + 1)) (hbk : V.circ.genBank j m = QBank.C) :
    w3w V.circ (mainClkModeBos r.succ) (qModeBos j m false) (mainClkModeBos r.castSucc) =
      ((effKrawtchoukScaleBos V.circ *
        Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r.val : ℕ) : ℝ)) : ℝ) : ℂ) := by
  have hM_pos : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; have := V.hn_ge; omega
  have hM_odd : totalStepsBos n L_circ % 2 = 1 := by unfold totalStepsBos; have := V.hn_even; have := V.hL_odd; omega
  have hq0 : etaBos V.circ 0 (qModeBos j m false) = qubitEtaBos n L_circ := by
    rw [etaBos_of_not_loc _ _ (fun β h => by have h1 := qModeBos_lt j m false; have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [h] at h1; omega),
        bathEtaBos_qModeBos, hbk]; simp [bosBankOrb]
  have hq2 : etaBos V.circ 2 (qModeBos j m false) = 0 :=
    etaBos_supp V.circ hM_pos 2 _ (by rw [chanBos_qModeBos, hbk]; decide)
  have hstep_alpha : stepAlphaBos V.circ r = qubitEtaBos n L_circ := by
    unfold stepAlphaBos
    rcases hr_stage with h1 | h3
    · rw [dite_eq_left h1]
    · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hprod := clkEtaBos_step_prod V.circ r
  rw [hstep_alpha] at hprod
  have hnl_c : ∀ r' : Fin (totalStepsBos n L_circ + 1), ∀ β : Fin 10, mainClkModeBos r' ≠ locModeBos β := fun r' β h => by
    have h1 := (mainClkModeBos_bounds r').2; have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [h] at h1; omega
  have hch_ev : ∀ r' : Fin (totalStepsBos n L_circ + 1), 0 < r'.val → r'.val < totalStepsBos n L_circ →
      chanBos V.circ (mainClkModeBos r') = if r'.val % 2 = 0 then 4 else 5 := fun r' h1 h2 => by
    rw [chanBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold w3w; simp only [etaBosC, hq0, hq2, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  by_cases hr0 : r.val = 0
  · have hrc : r.castSucc = 0 := Fin.ext hr0
    have hrs : r.succ.val = 1 := by simp [hr0]
    have hltM : r.succ.val < totalStepsBos n L_circ := by rw [hrs]; unfold totalStepsBos; have := V.hn_ge; omega
    have hch0 : chanBos V.circ (mainClkModeBos r.castSucc) = 10 := by rw [hrc, chanBos_mainClkModeBos]; simp
    have hch1 : chanBos V.circ (mainClkModeBos r.succ) = 5 := by rw [hch_ev _ (by omega) hltM, ite_eq_right (by omega)]
    have he4_0 : etaBos V.circ 4 (mainClkModeBos r.castSucc) = 0 := etaBos_supp V.circ hM_pos 4 _ (by rw [hch0]; decide)
    have he5_0 : etaBos V.circ 5 (mainClkModeBos r.castSucc) = 0 := etaBos_supp V.circ hM_pos 5 _ (by rw [hch0]; decide)
    have he11_0 : etaBos V.circ 11 (mainClkModeBos r.castSucc) = 0 := etaBos_supp V.circ hM_pos 11 _ (by rw [hch0]; decide)
    have he10_0 : etaBos V.circ 10 (mainClkModeBos r.castSucc) = 1 := by
      rw [etaBos_of_not_loc _ _ (hnl_c _), bathEtaBos_mainClkModeBos, hrc]; simp
    have he5_1 : etaBos V.circ 5 (mainClkModeBos r.succ) = clkEtaBos V.circ r.succ := by
      rw [etaBos_of_not_loc _ _ (hnl_c _), bathEtaBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hch1]
    have huin : uInBos V.circ = clkEtaBos V.circ r.castSucc := by rw [hrc]; rfl
    rw [he4_0, he5_0, he11_0, he10_0, he5_1, huin]
    rw [← hprod]; push_cast; ring
  · by_cases hrM : r.val + 1 = totalStepsBos n L_circ
    · have hrs : r.succ = Fin.last (totalStepsBos n L_circ) := Fin.ext (by simp [hrM])
      have hch1 : chanBos V.circ (mainClkModeBos r.succ) = 11 := by
        rw [hrs, chanBos_mainClkModeBos, ite_eq_right (by simp; omega), ite_eq_left (Fin.val_last _)]
      have hch0 : chanBos V.circ (mainClkModeBos r.castSucc) = 4 := by
        rw [hch_ev _ (by simp; omega) r.isLt, ite_eq_left (by simp; omega)]
      have he4_1 : etaBos V.circ 4 (mainClkModeBos r.succ) = 0 := etaBos_supp V.circ hM_pos 4 _ (by rw [hch1]; decide)
      have he5_1 : etaBos V.circ 5 (mainClkModeBos r.succ) = 0 := etaBos_supp V.circ hM_pos 5 _ (by rw [hch1]; decide)
      have he10_1 : etaBos V.circ 10 (mainClkModeBos r.succ) = 0 := etaBos_supp V.circ hM_pos 10 _ (by rw [hch1]; decide)
      have he11_1 : etaBos V.circ 11 (mainClkModeBos r.succ) = 1 := by
        rw [etaBos_of_not_loc _ _ (hnl_c _), bathEtaBos_mainClkModeBos, hrs, ite_eq_right (by simp; omega), ite_eq_left (Fin.val_last _)]
        simp
      have he4_0 : etaBos V.circ 4 (mainClkModeBos r.castSucc) = clkEtaBos V.circ r.castSucc := by
        rw [etaBos_of_not_loc _ _ (hnl_c _), bathEtaBos_mainClkModeBos, ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_left hch0]
      have huout : uOutBos V.circ = clkEtaBos V.circ r.succ := by rw [hrs]; rfl
      rw [he4_1, he5_1, he10_1, he11_1, he4_0, huout]
      rw [← hprod]; push_cast; ring
    · -- Both r.castSucc and r.succ are bulk (0 < val < M) with opposite parities!
      have h0_pos : 0 < r.castSucc.val := by simp; omega
      have h0_lt : r.castSucc.val < totalStepsBos n L_circ := r.isLt
      have h1_pos : 0 < r.succ.val := by simp
      have h1_lt : r.succ.val < totalStepsBos n L_circ := by simp; omega
      have h10_0 : etaBos V.circ 10 (mainClkModeBos r.castSucc) = 0 := etaBos_supp V.circ hM_pos 10 _ (by rw [hch_ev _ h0_pos h0_lt]; split_ifs <;> decide)
      have h11_0 : etaBos V.circ 11 (mainClkModeBos r.castSucc) = 0 := etaBos_supp V.circ hM_pos 11 _ (by rw [hch_ev _ h0_pos h0_lt]; split_ifs <;> decide)
      have h10_1 : etaBos V.circ 10 (mainClkModeBos r.succ) = 0 := etaBos_supp V.circ hM_pos 10 _ (by rw [hch_ev _ h1_pos h1_lt]; split_ifs <;> decide)
      have h11_1 : etaBos V.circ 11 (mainClkModeBos r.succ) = 0 := etaBos_supp V.circ hM_pos 11 _ (by rw [hch_ev _ h1_pos h1_lt]; split_ifs <;> decide)
      rw [h10_0, h11_0, h10_1, h11_1]
      by_cases hev : r.val % 2 = 0
      · have hch0 : chanBos V.circ (mainClkModeBos r.castSucc) = 4 := by rw [hch_ev _ h0_pos h0_lt, ite_eq_left (by simp; omega)]
        have hch1 : chanBos V.circ (mainClkModeBos r.succ) = 5 := by rw [hch_ev _ h1_pos h1_lt, ite_eq_right (by simp; omega)]
        have he4_0 : etaBos V.circ 4 (mainClkModeBos r.castSucc) = clkEtaBos V.circ r.castSucc := by
          rw [etaBos_of_not_loc _ _ (hnl_c _), bathEtaBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hch0]
        have he5_0 : etaBos V.circ 5 (mainClkModeBos r.castSucc) = 0 := etaBos_supp V.circ hM_pos 5 _ (by rw [hch0]; decide)
        have he5_1 : etaBos V.circ 5 (mainClkModeBos r.succ) = clkEtaBos V.circ r.succ := by
          rw [etaBos_of_not_loc _ _ (hnl_c _), bathEtaBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hch1]
        have he4_1 : etaBos V.circ 4 (mainClkModeBos r.succ) = 0 := etaBos_supp V.circ hM_pos 4 _ (by rw [hch1]; decide)
        rw [he4_0, he5_0, he5_1, he4_1, ← hprod]; push_cast; ring
      · have hch0 : chanBos V.circ (mainClkModeBos r.castSucc) = 5 := by rw [hch_ev _ h0_pos h0_lt, ite_eq_right (by simp; omega)]
        have hch1 : chanBos V.circ (mainClkModeBos r.succ) = 4 := by rw [hch_ev _ h1_pos h1_lt, ite_eq_left (by simp; omega)]
        have he5_0 : etaBos V.circ 5 (mainClkModeBos r.castSucc) = clkEtaBos V.circ r.castSucc := by
          rw [etaBos_of_not_loc _ _ (hnl_c _), bathEtaBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hch0]
        have he4_0 : etaBos V.circ 4 (mainClkModeBos r.castSucc) = 0 := etaBos_supp V.circ hM_pos 4 _ (by rw [hch0]; decide)
        have he4_1 : etaBos V.circ 4 (mainClkModeBos r.succ) = clkEtaBos V.circ r.succ := by
          rw [etaBos_of_not_loc _ _ (hnl_c _), bathEtaBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hch1]
        have he5_1 : etaBos V.circ 5 (mainClkModeBos r.succ) = 0 := etaBos_supp V.circ hM_pos 5 _ (by rw [hch1]; decide)
        rw [he5_0, he4_0, he4_1, he5_1, ← hprod]; push_cast; ring

private lemma w3w_eval_main_det {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (m : Fin n) :
    let r : Fin (totalStepsBos n L_circ) := ⟨n + L_circ + m.val, by unfold totalStepsBos; omega⟩
    w3w V.circ (detClkModeBos m m) (qModeBos m (V.circ.genOf (Fin.last L_circ) m) false) (mainClkModeBos r.castSucc) =
      ((effKrawtchoukScaleBos V.circ *
        Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r.val : ℕ) : ℝ)) : ℝ) : ℂ) := by
  intro r
  have hM_pos : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; have := V.hn_ge; omega
  have hbk : V.circ.genBank m (V.circ.genOf (Fin.last L_circ) m) = QBank.C := by rw [V.circ.hgenBank_eq, V.hfin_C]
  have hq0 : etaBos V.circ 0 (qModeBos m (V.circ.genOf (Fin.last L_circ) m) false) = qubitEtaBos n L_circ := by
    rw [etaBos_of_not_loc _ _ (fun β h => by have h1 := qModeBos_lt m (V.circ.genOf (Fin.last L_circ) m) false; have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [h] at h1; omega),
        bathEtaBos_qModeBos, hbk]; simp [bosBankOrb]
  have hq2 : etaBos V.circ 2 (qModeBos m (V.circ.genOf (Fin.last L_circ) m) false) = 0 :=
    etaBos_supp V.circ hM_pos 2 _ (by rw [chanBos_qModeBos, hbk]; decide)
  have hstep_alpha : stepAlphaBos V.circ r = qubitEtaBos n L_circ := by
    unfold stepAlphaBos; rw [dite_eq_right (by dsimp [r]; omega), dite_eq_right (by dsimp [r]; omega)]
  have hprod := clkEtaBos_step_prod V.circ r; rw [hstep_alpha] at hprod
  have hnl_m : ∀ β : Fin 10, mainClkModeBos r.castSucc ≠ locModeBos β := fun β h => by
    have h1 := (mainClkModeBos_bounds r.castSucc).2; have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [h] at h1; omega
  have hnl_d : ∀ β : Fin 10, detClkModeBos (L_circ := L_circ) m m ≠ locModeBos β := fun β h => by
    have h1 := (detClkModeBos_bounds (L_circ := L_circ) m m).2; have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [h] at h1; omega
  have hrc_ne0 : r.castSucc.val ≠ 0 := by change r.val ≠ 0; dsimp [r]; have := V.hn_ge; omega
  have hrc_neM : r.castSucc.val ≠ totalStepsBos n L_circ := by change r.val ≠ totalStepsBos n L_circ; dsimp [r]; unfold totalStepsBos; omega
  have hch_m : chanBos V.circ (mainClkModeBos r.castSucc) = if r.val % 2 = 0 then 4 else 5 := by
    rw [chanBos_mainClkModeBos, ite_eq_right hrc_ne0, ite_eq_right hrc_neM]; rfl
  have hch_d : chanBos V.circ (detClkModeBos (L_circ := L_circ) m m) = if (r.val + 1) % 2 = 0 then 4 else 5 := by
    rw [chanBos_detClkModeBos]
  have h10_0 : etaBos V.circ 10 (mainClkModeBos r.castSucc) = 0 := etaBos_supp V.circ hM_pos 10 _ (by rw [hch_m]; split_ifs <;> decide)
  have h11_0 : etaBos V.circ 11 (mainClkModeBos r.castSucc) = 0 := etaBos_supp V.circ hM_pos 11 _ (by rw [hch_m]; split_ifs <;> decide)
  have h10_1 : etaBos V.circ 10 (detClkModeBos (L_circ := L_circ) m m) = 0 := etaBos_supp V.circ hM_pos 10 _ (by rw [hch_d]; split_ifs <;> decide)
  have h11_1 : etaBos V.circ 11 (detClkModeBos (L_circ := L_circ) m m) = 0 := etaBos_supp V.circ hM_pos 11 _ (by rw [hch_d]; split_ifs <;> decide)
  have hr_succ : (⟨n + L_circ + m.val + 1, by unfold totalStepsBos; omega⟩ : Fin (totalStepsBos n L_circ + 1)) = r.succ := rfl
  unfold w3w; simp only [etaBosC, hq0, hq2, h10_0, h11_0, h10_1, h11_1, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  by_cases hev : r.val % 2 = 0
  · have hch0 : chanBos V.circ (mainClkModeBos r.castSucc) = 4 := by rw [hch_m, ite_eq_left hev]
    have hch1 : chanBos V.circ (detClkModeBos (L_circ := L_circ) m m) = 5 := by rw [hch_d, ite_eq_right (by omega)]
    have he4_0 : etaBos V.circ 4 (mainClkModeBos r.castSucc) = clkEtaBos V.circ r.castSucc := by
      rw [etaBos_of_not_loc _ _ hnl_m, bathEtaBos_mainClkModeBos, ite_eq_right hrc_ne0, ite_eq_right hrc_neM, ite_eq_left hch0]
    have he5_0 : etaBos V.circ 5 (mainClkModeBos r.castSucc) = 0 := etaBos_supp V.circ hM_pos 5 _ (by rw [hch0]; decide)
    have he5_1 : etaBos V.circ 5 (detClkModeBos (L_circ := L_circ) m m) = clkEtaBos V.circ r.succ := by
      rw [etaBos_of_not_loc _ _ hnl_d, bathEtaBos_detClkModeBos, ite_eq_left ⟨le_rfl, hch1⟩, hr_succ]
    have he4_1 : etaBos V.circ 4 (detClkModeBos (L_circ := L_circ) m m) = 0 := etaBos_supp V.circ hM_pos 4 _ (by rw [hch1]; decide)
    rw [he4_0, he5_0, he5_1, he4_1, ← hprod]; push_cast; ring
  · have hch0 : chanBos V.circ (mainClkModeBos r.castSucc) = 5 := by rw [hch_m, ite_eq_right hev]
    have hch1 : chanBos V.circ (detClkModeBos (L_circ := L_circ) m m) = 4 := by rw [hch_d, ite_eq_left (by omega)]
    have he5_0 : etaBos V.circ 5 (mainClkModeBos r.castSucc) = clkEtaBos V.circ r.castSucc := by
      rw [etaBos_of_not_loc _ _ hnl_m, bathEtaBos_mainClkModeBos, ite_eq_right hrc_ne0, ite_eq_right hrc_neM, ite_eq_left hch0]
    have he4_0 : etaBos V.circ 4 (mainClkModeBos r.castSucc) = 0 := etaBos_supp V.circ hM_pos 4 _ (by rw [hch0]; decide)
    have he4_1 : etaBos V.circ 4 (detClkModeBos (L_circ := L_circ) m m) = clkEtaBos V.circ r.succ := by
      rw [etaBos_of_not_loc _ _ hnl_d, bathEtaBos_detClkModeBos, ite_eq_left ⟨le_rfl, hch1⟩, hr_succ]
    have he5_1 : etaBos V.circ 5 (detClkModeBos (L_circ := L_circ) m m) = 0 := etaBos_supp V.circ hM_pos 5 _ (by rw [hch1]; decide)
    rw [he5_0, he4_0, he4_1, he5_1, ← hprod]; push_cast; ring

private lemma w3w_eval_det_det {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (k m : Fin n) (hkm : k.val < m.val) :
    let r : Fin (totalStepsBos n L_circ) := ⟨n + L_circ + m.val, by unfold totalStepsBos; omega⟩
    let s0 : Fin n := ⟨m.val - 1, by omega⟩
    w3w V.circ (detClkModeBos k m) (detBosMode k m) (detClkModeBos k s0) =
      ((effKrawtchoukScaleBos V.circ *
        Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r.val : ℕ) : ℝ)) : ℝ) : ℂ) := by
  intro r s0
  have hM_pos : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; have := V.hn_ge; omega
  have hq2 : etaBos V.circ 2 (detBosMode (L_circ := L_circ) k m) = qubitEtaBos n L_circ := by
    rw [etaBos_of_not_loc _ _ (fun β h => by have h1 := (detBosMode_bounds (L_circ := L_circ) k m).2; have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [h] at h1; omega),
        bathEtaBos_detBosMode, ite_eq_left ⟨hkm, rfl⟩]
  have hq0 : etaBos V.circ 0 (detBosMode (L_circ := L_circ) k m) = 0 :=
    etaBos_supp V.circ hM_pos 0 _ (by rw [chanBos_detBosMode]; decide)
  have hstep_alpha : stepAlphaBos V.circ r = qubitEtaBos n L_circ := by
    unfold stepAlphaBos; rw [dite_eq_right (by dsimp [r]; omega), dite_eq_right (by dsimp [r]; omega)]
  have hprod := clkEtaBos_step_prod V.circ r; rw [hstep_alpha] at hprod
  have hnl_0 : ∀ β : Fin 10, detClkModeBos (L_circ := L_circ) k s0 ≠ locModeBos β := fun β h => by
    have h1 := (detClkModeBos_bounds (L_circ := L_circ) k s0).2; have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [h] at h1; omega
  have hnl_1 : ∀ β : Fin 10, detClkModeBos (L_circ := L_circ) k m ≠ locModeBos β := fun β h => by
    have h1 := (detClkModeBos_bounds (L_circ := L_circ) k m).2; have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [h] at h1; omega
  have hch_0 : chanBos V.circ (detClkModeBos (L_circ := L_circ) k s0) = if r.val % 2 = 0 then 4 else 5 := by
    have hval : n + L_circ + s0.val + 1 = r.val := by dsimp [s0, r]; omega
    rw [chanBos_detClkModeBos, hval]
  have hch_1 : chanBos V.circ (detClkModeBos (L_circ := L_circ) k m) = if (r.val + 1) % 2 = 0 then 4 else 5 := by
    rw [chanBos_detClkModeBos]
  have hr_cast : (⟨n + L_circ + s0.val + 1, by unfold totalStepsBos; omega⟩ : Fin (totalStepsBos n L_circ + 1)) = r.castSucc :=
    Fin.ext (by change n + L_circ + (m.val - 1) + 1 = n + L_circ + m.val; omega)
  have hr_succ : (⟨n + L_circ + m.val + 1, by unfold totalStepsBos; omega⟩ : Fin (totalStepsBos n L_circ + 1)) = r.succ := rfl
  unfold w3w; simp only [etaBosC, hq0, hq2, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, zero_add]
  by_cases hev : r.val % 2 = 0
  · have hch0 : chanBos V.circ (detClkModeBos (L_circ := L_circ) k s0) = 4 := by rw [hch_0, ite_eq_left hev]
    have hch1 : chanBos V.circ (detClkModeBos (L_circ := L_circ) k m) = 5 := by rw [hch_1, ite_eq_right (by omega)]
    have he4_0 : etaBos V.circ 4 (detClkModeBos (L_circ := L_circ) k s0) = clkEtaBos V.circ r.castSucc := by
      rw [etaBos_of_not_loc _ _ hnl_0, bathEtaBos_detClkModeBos, ite_eq_left ⟨by dsimp [s0]; omega, hch0⟩, hr_cast]
    have he5_0 : etaBos V.circ 5 (detClkModeBos (L_circ := L_circ) k s0) = 0 := etaBos_supp V.circ hM_pos 5 _ (by rw [hch0]; decide)
    have he5_1 : etaBos V.circ 5 (detClkModeBos (L_circ := L_circ) k m) = clkEtaBos V.circ r.succ := by
      rw [etaBos_of_not_loc _ _ hnl_1, bathEtaBos_detClkModeBos, ite_eq_left ⟨le_of_lt hkm, hch1⟩, hr_succ]
    have he4_1 : etaBos V.circ 4 (detClkModeBos (L_circ := L_circ) k m) = 0 := etaBos_supp V.circ hM_pos 4 _ (by rw [hch1]; decide)
    rw [he4_0, he5_0, he5_1, he4_1, ← hprod]; push_cast; ring
  · have hch0 : chanBos V.circ (detClkModeBos (L_circ := L_circ) k s0) = 5 := by rw [hch_0, ite_eq_right hev]
    have hch1 : chanBos V.circ (detClkModeBos (L_circ := L_circ) k m) = 4 := by rw [hch_1, ite_eq_left (by omega)]
    have he5_0 : etaBos V.circ 5 (detClkModeBos (L_circ := L_circ) k s0) = clkEtaBos V.circ r.castSucc := by
      rw [etaBos_of_not_loc _ _ hnl_0, bathEtaBos_detClkModeBos, ite_eq_left ⟨by dsimp [s0]; omega, hch0⟩, hr_cast]
    have he4_0 : etaBos V.circ 4 (detClkModeBos (L_circ := L_circ) k s0) = 0 := etaBos_supp V.circ hM_pos 4 _ (by rw [hch0]; decide)
    have he4_1 : etaBos V.circ 4 (detClkModeBos (L_circ := L_circ) k m) = clkEtaBos V.circ r.succ := by
      rw [etaBos_of_not_loc _ _ hnl_1, bathEtaBos_detClkModeBos, ite_eq_left ⟨le_of_lt hkm, hch1⟩, hr_succ]
    have he5_1 : etaBos V.circ 5 (detClkModeBos (L_circ := L_circ) k m) = 0 := etaBos_supp V.circ hM_pos 5 _ (by rw [hch1]; decide)
    rw [he5_0, he4_0, he4_1, he5_1, ← hprod]; push_cast; ring

private lemma sum_pair_eq_single {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → β → M) (a0 : α) (b0 : β)
    (hzero : ∀ a b, (a = a0 ∧ b = b0) ∨ f a b = 0) :
    ∑ a : α, ∑ b : β, f a b = f a0 b0 := by
  rw [Finset.sum_eq_single a0]
  · rw [Finset.sum_eq_single b0]
    · intro b _ hb
      rcases hzero a0 b with ⟨_, h⟩ | h
      · exact absurd h hb
      · exact h
    · intro h; exact absurd (Finset.mem_univ b0) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases hzero a b with ⟨h, _⟩ | h
    · exact absurd h ha
    · exact h
  · intro h; exact absurd (Finset.mem_univ a0) h

private lemma sum_pair_eq_add {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α] [AddCommMonoid M]
    (f : α → β → M) (a1 a2 : α) (b1 b2 : β) (hne : a1 ≠ a2)
    (hzero : ∀ a b, (a = a1 ∧ b = b1) ∨ (a = a2 ∧ b = b2) ∨ f a b = 0) :
    ∑ a : α, ∑ b : β, f a b = f a1 b1 + f a2 b2 := by
  have h1 : ∑ a : α, ∑ b : β, f a b = (∑ b : β, f a1 b) + (∑ b : β, f a2 b) := by
    rw [← Finset.sum_pair (f := fun a => ∑ b : β, f a b) hne]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases hzero a b with ⟨h, _⟩ | ⟨h, _⟩ | h
    · exact absurd h ha.1
    · exact absurd h ha.2
    · exact h
  rw [h1]
  congr 1
  · rw [Finset.sum_eq_single b1]
    · intro b _ hb
      rcases hzero a1 b with ⟨_, h⟩ | ⟨h, _⟩ | h
      · exact absurd h hb
      · exact absurd h hne
      · exact h
    · intro h; exact absurd (Finset.mem_univ b1) h
  · rw [Finset.sum_eq_single b2]
    · intro b _ hb
      rcases hzero a2 b with ⟨h, _⟩ | ⟨_, h⟩ | h
      · exact absurd h hne.symm
      · exact absurd h hb
      · exact h
    · intro h; exact absurd (Finset.mem_univ b2) h

private lemma update3_rev_create {N : ℕ} {c c' : Fin N → Bool} {a b q : Fin N}
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (ha : c a = true) (hb : c b = false) (hq : c q = false)
    (hupd : c' = Function.update (Function.update (Function.update c a false) b true) q true) :
    c' b = true ∧ c' q = true ∧ c' a = false ∧
    c = Function.update (Function.update (Function.update c' b false) q false) a true := by
  refine ⟨by rw [hupd]; simp [Function.update_apply, hbq, hbq.symm],
          by rw [hupd]; simp,
          by rw [hupd]; simp [Function.update_apply, hab, haq, hab.symm, haq.symm], ?_⟩
  funext p; rw [hupd]; simp only [Function.update_apply]
  split_ifs <;> simp_all

private lemma update3_rev_annih {N : ℕ} {c c' : Fin N → Bool} {a b q : Fin N}
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (ha : c a = true) (hb : c b = false) (hq : c q = true)
    (hupd : c' = Function.update (Function.update (Function.update c a false) q false) b true) :
    c' b = true ∧ c' q = false ∧ c' a = false ∧
    c = Function.update (Function.update (Function.update c' b false) a true) q true := by
  refine ⟨by rw [hupd]; simp,
          by rw [hupd]; simp [Function.update_apply, hbq, hbq.symm],
          by rw [hupd]; simp [Function.update_apply, hab, haq, hab.symm, haq.symm], ?_⟩
  funext p; rw [hupd]; simp only [Function.update_apply]
  split_ifs <;> simp_all

private lemma mainClkModeBos_ne_detClkModeBos {n L_circ : ℕ}
    (r : Fin (totalStepsBos n L_circ + 1)) (k s : Fin n) :
    mainClkModeBos r ≠ detClkModeBos (L_circ := L_circ) k s := fun h => by
  have h1 := (mainClkModeBos_bounds r).2
  have h2 := (detClkModeBos_bounds (L_circ := L_circ) k s).1
  rw [h] at h1; omega

private lemma energy_eq_of_update3_create {N : ℕ} (ε : Fin N → ℝ)
    {c c' : Fin N → Bool} {c_in c_out q : Fin N}
    (h1 : c_out ≠ q) (h2 : c_out ≠ c_in) (h3 : q ≠ c_in)
    (hci : c c_in = true) (hco : c c_out = false) (hq : c q = false)
    (hupd : c' = Function.update (Function.update (Function.update c c_in false) c_out true) q true)
    (hE : (∑ p : Fin N, if c' p then ε p else 0) = (∑ p : Fin N, if c p then ε p else 0)) :
    ε c_out + ε q - ε c_in = 0 := by
  have hdiff : (∑ p : Fin N, ((if c' p then ε p else 0) - (if c p then ε p else 0))) =
      ε c_out + ε q - ε c_in := by
    have hsub : ∀ p : Fin N, p ∉ ({c_in, c_out, q} : Finset (Fin N)) →
        (if c' p then ε p else 0) - (if c p then ε p else 0) = 0 := fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rw [hupd, Function.update_of_ne hp.2.2, Function.update_of_ne hp.2.1, Function.update_of_ne hp.1, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ ({c_in, c_out, q} : Finset (Fin N))) (fun p _ hp => hsub p hp)]
    rw [Finset.sum_insert (by simp [h2.symm, h3.symm]),
        Finset.sum_insert (by simp [h1]), Finset.sum_singleton]
    rw [hupd]; simp [hci, hco, hq, h1, h2, h3, h1.symm, h2.symm, h3.symm]; ring
  rw [Finset.sum_sub_distrib, hE, sub_self] at hdiff
  exact hdiff.symm

private lemma energy_eq_of_update3_annih {N : ℕ} (ε : Fin N → ℝ)
    {c c' : Fin N → Bool} {c_in c_out q : Fin N}
    (h1 : c_out ≠ q) (h2 : c_out ≠ c_in) (h3 : q ≠ c_in)
    (hci : c c_in = true) (hco : c c_out = false) (hq : c q = true)
    (hupd : c' = Function.update (Function.update (Function.update c c_in false) q false) c_out true)
    (hE : (∑ p : Fin N, if c' p then ε p else 0) = (∑ p : Fin N, if c p then ε p else 0)) :
    ε c_out - ε c_in - ε q = 0 := by
  have hdiff : (∑ p : Fin N, ((if c' p then ε p else 0) - (if c p then ε p else 0))) =
      ε c_out - ε c_in - ε q := by
    have hsub : ∀ p : Fin N, p ∉ ({c_in, c_out, q} : Finset (Fin N)) →
        (if c' p then ε p else 0) - (if c p then ε p else 0) = 0 := fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rw [hupd, Function.update_of_ne hp.2.1, Function.update_of_ne hp.2.2, Function.update_of_ne hp.1, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ ({c_in, c_out, q} : Finset (Fin N))) (fun p _ hp => hsub p hp)]
    rw [Finset.sum_insert (by simp [h2.symm, h3.symm]),
        Finset.sum_insert (by simp [h1]), Finset.sum_singleton]
    rw [hupd]; simp [hci, hco, hq, h1, h2, h3, h1.symm, h2.symm, h3.symm]; ring
  rw [Finset.sum_sub_distrib, hE, sub_self] at hdiff
  exact hdiff.symm

set_option maxHeartbeats 1200000 in
/-- **Exact Combined 3-Wave Resonant Action (`S3c + S3a`) on `|encBos V.circ r x⟩`**:
    Gives the exact Krawtchouk forward/backward hops across Stage 1 and Stage 3
    (and vanishes cleanly on the interior of Stage 2)! -/
private lemma resPart_S3_mulVec_encBos {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (k : Fin (modesBos n L_circ) → ℕ) (E_tot : ℕ)
    (hk_sep : ∀ c q1 q2 q3 : Fin (modesBos n L_circ), isClkModeBos c = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false → isClkModeBos q3 = false →
      k q1 + k q2 + k q3 < k c)
    (hk_3w : ∀ c_out c_in q : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true → isClkModeBos q = false →
      (((k c_out : ℤ) + k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i = negClkForm V.circ c_in i + modeLinFormBos V.circ q i) ∧
       ((k c_out : ℤ) - k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i + modeLinFormBos V.circ q i = negClkForm V.circ c_in i)))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (hE_const : ∀ r' x', fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encBos V.circ r' x') = (E_tot : ℝ) * Δ_det)
    (r : Fin (totalStepsBos n L_circ + 1)) (x : Fin n → Bool)
    (hrx : r.val ≤ n → x = fun _ => false) :
    let N := modesBos n L_circ
    let M := totalStepsBos n L_circ
    let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
    let S3c : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      ∑ c_out : Fin N, ∑ q : Fin N, ∑ c_in : Fin N,
        if ε c_out + ε q - ε c_in = 0 then
          w3w V.circ c_out q c_in • ((bosonAnnih c_out)ᴴ * (bosonAnnih q)ᴴ * bosonAnnih c_in)
        else 0
    let S3a : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      ∑ c_out : Fin N, ∑ c_in : Fin N, ∑ q : Fin N,
        if ε c_out - ε c_in - ε q = 0 then
          w3w V.circ c_out q c_in • ((bosonAnnih c_out)ᴴ * bosonAnnih c_in * bosonAnnih q)
        else 0
    S3c *ᵥ (fockBasisVec (encBos V.circ r x)).ofLp + S3a *ᵥ (fockBasisVec (encBos V.circ r x)).ofLp =
      (if hfwd : r.val < n ∨ (n + L_circ ≤ r.val ∧ r.val < M) then
        ((effKrawtchoukScaleBos V.circ *
          Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
          (fockBasisVec (encBos V.circ ⟨r.val + 1, by
            rcases hfwd with h | ⟨_, h⟩
            · unfold totalStepsBos; omega
            · omega⟩ x)).ofLp
       else 0) +
      (if hbwd : (0 < r.val ∧ r.val ≤ n) ∨ n + L_circ < r.val then
        ((effKrawtchoukScaleBos V.circ *
          Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
          (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ x)).ofLp
       else 0) := by
  intro N M ε S3c S3a
  have hM_def : M = 2 * n + L_circ := rfl
  have hM_pos : 0 < M := by have := V.hn_ge; omega
  have hL_pos : 0 < L_circ := by have := V.hL_odd; omega
  have hΔ_ne : Δ_det ≠ 0 := ne_of_gt hΔ
  have hE_enc : ∀ r' x', (∑ p : Fin N, if encBos V.circ r' x' p then ε p else 0) = (E_tot : ℝ) * Δ_det :=
    fun r' x' => hE_const r' x'
  -- Simplify S3c and S3a by fixing c_in = clkOfBos r x!
  let fc : Fin N → Fin N → ((Fin N → Bool) → ℂ) := fun c_out q =>
    if ε c_out + ε q - ε (clkOfBos r x) = 0 then
      w3w V.circ c_out q (clkOfBos r x) •
        (((bosonAnnih c_out)ᴴ * (bosonAnnih q)ᴴ * bosonAnnih (clkOfBos r x)) *ᵥ (fockBasisVec (encBos V.circ r x)).ofLp)
    else 0
  let fa : Fin N → Fin N → ((Fin N → Bool) → ℂ) := fun c_out q =>
    if ε c_out - ε (clkOfBos r x) - ε q = 0 then
      w3w V.circ c_out q (clkOfBos r x) •
        (((bosonAnnih c_out)ᴴ * bosonAnnih (clkOfBos r x) * bosonAnnih q) *ᵥ (fockBasisVec (encBos V.circ r x)).ofLp)
    else 0
  have hS3c_eq : S3c *ᵥ (fockBasisVec (encBos V.circ r x)).ofLp = ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q := by
    dsimp only [S3c]; simp only [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun c_out _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (clkOfBos r x)]
    · dsimp only [fc]; split_ifs <;> simp [Matrix.smul_mulVec]
    · intro c_in _ hci
      split_ifs with hres
      · by_cases hw : w3w V.circ c_out q c_in = 0
        · simp [hw]
        · obtain ⟨_, α_in, _, _, _, hη_in, _, hα_in, _, _, _, _, _, _⟩ := w3w_ne_zero_elim V hw
          have hfalse : encBos V.circ r x c_in = false := by
            rcases isClkModeBos_of_etaBos_clk V hα_in hη_in with hclk | ⟨β, rfl⟩
            · cases hv : encBos V.circ r x c_in
              · rfl
              · exact absurd ((encBos_clk_iff V.circ r x hclk).mp hv) hci
            · exact encBos_loc_false V.circ r x β
          rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, bosonAnnih_mulVec_basis,
              ite_eq_right (by simp [hfalse]), Matrix.mulVec_zero, smul_zero]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS3a_eq : S3a *ᵥ (fockBasisVec (encBos V.circ r x)).ofLp = ∑ c_out : Fin N, ∑ q : Fin N, fa c_out q := by
    dsimp only [S3a]; simp only [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun c_out _ => ?_
    rw [Finset.sum_eq_single (clkOfBos r x)]
    · refine Finset.sum_congr rfl fun q _ => ?_; dsimp only [fa]; split_ifs <;> simp [Matrix.smul_mulVec]
    · intro c_in _ hci
      refine Finset.sum_eq_zero fun q _ => ?_
      split_ifs with hres
      · by_cases hw : w3w V.circ c_out q c_in = 0
        · simp [hw]
        · obtain ⟨_, α_in, _, _, _, hη_in, _, hα_in, _, _, _, _, _, _⟩ := w3w_ne_zero_elim V hw
          have hfalse : encBos V.circ r x c_in = false := by
            rcases isClkModeBos_of_etaBos_clk V hα_in hη_in with hclk | ⟨β, rfl⟩
            · cases hv : encBos V.circ r x c_in
              · rfl
              · exact absurd ((encBos_clk_iff V.circ r x hclk).mp hv) hci
            · exact encBos_loc_false V.circ r x β
          rw [Matrix.smul_mulVec, Matrix.mul_assoc,
              bosonAnnih_comm c_in q, ← Matrix.mul_assoc,
              ← Matrix.mulVec_mulVec, bosonAnnih_mulVec_basis,
              ite_eq_right (by simp [hfalse]), Matrix.mulVec_zero, smul_zero]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hS3c_eq, hS3a_eq]
  -- Core classification wrapper for nonzero fc c_out q and fa c_out q:
  have hfc_nz : ∀ c_out q, fc c_out q ≠ 0 →
      ∃ α_q : Fin 12, (α_q = 0 ∨ α_q = 2) ∧ encBos V.circ r x q = false ∧
        ((∃ hr : r.val < n, c_out = mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ ∧
          q = qModeBos ⟨r.val, hr⟩ 0 false ∧ α_q = 0) ∨
        (r.val = n + L_circ ∧ c_out = detClkModeBos ⟨0, by have := V.hn_ge; omega⟩ ⟨0, by have := V.hn_ge; omega⟩ ∧
          q = qModeBos ⟨0, by have := V.hn_ge; omega⟩ (V.circ.genOf (Fin.last L_circ) ⟨0, by have := V.hn_ge; omega⟩) false ∧ α_q = 0) ∨
        (∃ h3 : n + L_circ < r.val, clkOfBos r x = mainClkModeBos r ∧
          c_out = mainClkModeBos ⟨r.val - 1, by omega⟩ ∧
          q = qModeBos ⟨r.val - (n + L_circ) - 1, by have := r.isLt; unfold totalStepsBos at this; omega⟩
                (V.circ.genOf (Fin.last L_circ) ⟨r.val - (n + L_circ) - 1, by have := r.isLt; unfold totalStepsBos at this; omega⟩) false ∧ α_q = 0) ∨
        (∃ (_h3 : n + L_circ < r.val) (hm : r.val - (n + L_circ) < n), clkOfBos r x = mainClkModeBos r ∧
          c_out = detClkModeBos ⟨r.val - (n + L_circ), hm⟩ ⟨r.val - (n + L_circ), hm⟩ ∧
          q = qModeBos ⟨r.val - (n + L_circ), hm⟩ (V.circ.genOf (Fin.last L_circ) ⟨r.val - (n + L_circ), hm⟩) false ∧ α_q = 0) ∨
        (∃ (k s : Fin n) (hs : s.val + 1 < n), clkOfBos r x = detClkModeBos k s ∧ k.val ≤ s.val ∧
          c_out = detClkModeBos k ⟨s.val + 1, hs⟩ ∧ q = detBosMode k ⟨s.val + 1, hs⟩ ∧ α_q = 2)) := by
    intro c_out q hnz
    have hres : ε c_out + ε q - ε (clkOfBos r x) = 0 := by by_contra h; exact hnz (by simp [fc, h])
    have hw : w3w V.circ c_out q (clkOfBos r x) ≠ 0 := by intro h; exact hnz (by simp [fc, h])
    obtain ⟨α_out, α_in, α_q, hη_out, hη_q, hη_in, hα_out, hα_in, hα_ne, hα_q, h10, h11, h5, h4⟩ := w3w_ne_zero_elim V hw
    have hq_nc : isClkModeBos q = false :=
      isClkModeBos_false_of_etaBos_nonclk V (by rcases hα_q with rfl | rfl <;> decide) hη_q
    have hk_eq : (k c_out : ℤ) + k q - k (clkOfBos r x) = 0 := by
      have h1 : ((k c_out : ℝ) + (k q : ℝ) - (k (clkOfBos r x) : ℝ)) * Δ_det = 0 := by
        dsimp only [ε] at hres; linarith
      have h2 : (k c_out : ℝ) + (k q : ℝ) - (k (clkOfBos r x) : ℝ) = 0 := (mul_eq_zero.mp h1).resolve_right hΔ_ne
      exact_mod_cast h2
    have hc_out : isClkModeBos c_out = true :=
      isClkModeBos_of_etaBos_clk_res V hα_out (isClkModeBos_clkOfBos r x) hη_out k hk_sep
        (Or.inl ⟨q, hq_nc, Or.inl hk_eq⟩)
    have hch_ne : chanBos V.circ c_out ≠ chanBos V.circ (clkOfBos r x) := by
      rw [chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_out, chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_in]; exact hα_ne
    have hbal := (hk_3w c_out (clkOfBos r x) q hc_out (isClkModeBos_clkOfBos r x) hq_nc).1.mp hk_eq
    have hq_f : encBos V.circ r x q = false := by
      by_contra hqt
      have hqt' : encBos V.circ r x q = true := Bool.eq_true_of_not_eq_false hqt
      have hne1 : c_out ≠ q := fun h => by rw [h, hq_nc] at hc_out; cases hc_out
      have hne2 : c_out ≠ clkOfBos r x := fun h => hch_ne (congrArg _ h)
      have hne3 : q ≠ clkOfBos r x := fun h => by rw [h, isClkModeBos_clkOfBos] at hq_nc; cases hq_nc
      apply hnz; simp only [fc, ite_eq_left hres]
      rw [bos3w_create_op_mulVec c_out q (clkOfBos r x) _ hne1 hne2 hne3, ite_eq_right (by simp [hqt']), smul_zero]
    have hr0_out : r.val = 0 → α_out = 5 := fun hr0 => by
      have hcl0 : clkOfBos r x = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right (by omega)]
      have hch_in : α_in = 10 := by
        have h1 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_in
        rw [hcl0, chanBos_mainClkModeBos, ite_eq_left hr0] at h1; exact h1.symm
      exact h10 hch_in
    have hrM_out : clkOfBos r x = mainClkModeBos r → r.val = totalStepsBos n L_circ → α_out = 4 := fun hmain hrM => by
      have hch_in : α_in = 11 := by
        have h1 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_in
        rw [hmain, chanBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_left hrM] at h1; exact h1.symm
      exact h11 hch_in
    exact ⟨α_q, hα_q, hq_f, res3w_create_classify V hc_out hq_nc hη_out hη_q hα_q hch_ne hr0_out hrM_out hbal⟩
  have hfa_nz : ∀ c_out q, fa c_out q ≠ 0 →
      ∃ α_q : Fin 12, (α_q = 0 ∨ α_q = 2) ∧ encBos V.circ r x q = true ∧
        ((∃ (h0 : 0 < r.val) (hr : r.val < n), c_out = mainClkModeBos ⟨r.val - 1, by omega⟩ ∧
          q = qModeBos ⟨r.val - 1, by omega⟩ 0 false ∧ α_q = 0) ∨
        (r.val = n ∧ c_out = mainClkModeBos ⟨n - 1, by unfold totalStepsBos; omega⟩ ∧
          q = qModeBos ⟨n - 1, by have := V.hn_ge; omega⟩ 0 false ∧ α_q = 0) ∨
        (r.val = n + L_circ ∧ c_out = mainClkModeBos ⟨n + L_circ + 1, by unfold totalStepsBos; have := V.hn_ge; omega⟩ ∧
          q = qModeBos ⟨0, by have := V.hn_ge; omega⟩ (V.circ.genOf (Fin.last L_circ) ⟨0, by have := V.hn_ge; omega⟩) false ∧ α_q = 0) ∨
        (∃ (_h3 : n + L_circ < r.val) (hm : r.val - (n + L_circ) < n), clkOfBos r x = mainClkModeBos r ∧
          c_out = mainClkModeBos ⟨r.val + 1, by unfold totalStepsBos; omega⟩ ∧
          q = qModeBos ⟨r.val - (n + L_circ), hm⟩ (V.circ.genOf (Fin.last L_circ) ⟨r.val - (n + L_circ), hm⟩) false ∧ α_q = 0) ∨
        (∃ k : Fin n, clkOfBos r x = detClkModeBos k k ∧
          c_out = mainClkModeBos ⟨n + L_circ + k.val, by unfold totalStepsBos; omega⟩ ∧
          q = qModeBos k (V.circ.genOf (Fin.last L_circ) k) false ∧ α_q = 0) ∨
        (∃ (k s : Fin n), k.val < s.val ∧ clkOfBos r x = detClkModeBos k s ∧
          c_out = detClkModeBos k ⟨s.val - 1, by omega⟩ ∧ q = detBosMode k s ∧ α_q = 2)) := by
    intro c_out q hnz
    have hres : ε c_out - ε (clkOfBos r x) - ε q = 0 := by by_contra h; exact hnz (by simp [fa, h])
    have hw : w3w V.circ c_out q (clkOfBos r x) ≠ 0 := by intro h; exact hnz (by simp [fa, h])
    obtain ⟨α_out, α_in, α_q, hη_out, hη_q, hη_in, hα_out, hα_in, hα_ne, hα_q, h10, h11, h5, h4⟩ := w3w_ne_zero_elim V hw
    have hq_nc : isClkModeBos q = false :=
      isClkModeBos_false_of_etaBos_nonclk V (by rcases hα_q with rfl | rfl <;> decide) hη_q
    have hk_eq : (k c_out : ℤ) - k q - k (clkOfBos r x) = 0 := by
      have h1 : ((k c_out : ℝ) - (k (clkOfBos r x) : ℝ) - (k q : ℝ)) * Δ_det = 0 := by
        dsimp only [ε] at hres; linarith
      have h2 : (k c_out : ℝ) - (k (clkOfBos r x) : ℝ) - (k q : ℝ) = 0 := (mul_eq_zero.mp h1).resolve_right hΔ_ne
      have h3 : (k c_out : ℝ) - (k q : ℝ) - (k (clkOfBos r x) : ℝ) = 0 := by linarith
      exact_mod_cast h3
    have hc_out : isClkModeBos c_out = true :=
      isClkModeBos_of_etaBos_clk_res V hα_out (isClkModeBos_clkOfBos r x) hη_out k hk_sep
        (Or.inl ⟨q, hq_nc, Or.inr hk_eq⟩)
    have hch_ne : chanBos V.circ c_out ≠ chanBos V.circ (clkOfBos r x) := by
      rw [chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_out, chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_in]; exact hα_ne
    have hbal := (hk_3w c_out (clkOfBos r x) q hc_out (isClkModeBos_clkOfBos r x) hq_nc).2.mp hk_eq
    have hq_t : encBos V.circ r x q = true := by
      by_contra hqf
      have hqf' : encBos V.circ r x q = false := Bool.eq_false_iff.mpr hqf
      have hne1 : c_out ≠ q := fun h => by rw [h, hq_nc] at hc_out; cases hc_out
      have hne2 : c_out ≠ clkOfBos r x := fun h => hch_ne (congrArg _ h)
      have hne3 : q ≠ clkOfBos r x := fun h => by rw [h, isClkModeBos_clkOfBos] at hq_nc; cases hq_nc
      apply hnz; simp only [fa, ite_eq_left hres]
      rw [bos3w_annih_op_mulVec c_out (clkOfBos r x) q _ hne2 hne1 hne3.symm, ite_eq_right (by simp [hqf']), smul_zero]
    have hr1_out : r.val = 1 → α_out ≠ 11 := fun hr1 => by
      have hcl1 : clkOfBos r x = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right (by have := V.hn_ge; omega)]
      have hch_in : α_in = 5 := by
        have h1 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_in
        rw [hcl1, chanBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by have := V.hn_ge; omega),
            ite_eq_right (by omega)] at h1; exact h1.symm
      exact h5 hch_in
    have hrMm1_out : r.val = totalStepsBos n L_circ - 1 → α_out ≠ 10 := fun hrMm1 => by
      have hM_odd : M % 2 = 1 := by have := V.hn_even; have := V.hL_odd; omega
      have hch_in : α_in = 4 := by
        have h1 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_in
        unfold clkOfBos at h1
        split_ifs at h1 with h3
        · cases hf : firstOne x with
          | none =>
            rw [hf] at h1; rw [chanBos_mainClkModeBos, ite_eq_right (by have := V.hn_ge; omega),
              ite_eq_right (by omega), ite_eq_left (by omega)] at h1; exact h1.symm
          | some kd =>
            rw [hf] at h1; dsimp only at h1; split_ifs at h1
            · rw [chanBos_detClkModeBos] at h1
              have hev : (n + L_circ + (r.val - (n + L_circ) - 1) + 1) % 2 = 0 := by omega
              rw [ite_eq_left hev] at h1; exact h1.symm
            · rw [chanBos_mainClkModeBos, ite_eq_right (by have := V.hn_ge; omega),
                ite_eq_right (by omega), ite_eq_left (by omega)] at h1; exact h1.symm
        · rw [chanBos_mainClkModeBos, ite_eq_right (by have := V.hn_ge; omega),
            ite_eq_right (by omega), ite_eq_left (by omega)] at h1; exact h1.symm
      exact h4 hch_in
    exact ⟨α_q, hα_q, hq_t, res3w_annih_classify V hc_out hq_nc hη_out hη_q hα_q hq_t hch_ne hr1_out hrMm1_out hbal⟩
  -- Helper: evaluate fc c_out q when we have an exact create transition encBos r' x = update3_create (encBos r x)
  have heval_fc : ∀ (r' : Fin (M + 1)) (c_out q : Fin N),
      c_out ≠ q → c_out ≠ clkOfBos r x → q ≠ clkOfBos r x →
      encBos V.circ r x q = false → encBos V.circ r x c_out = false →
      encBos V.circ r' x = Function.update (Function.update (Function.update (encBos V.circ r x)
        (clkOfBos r x) false) c_out true) q true →
      fc c_out q = w3w V.circ c_out q (clkOfBos r x) • (fockBasisVec (encBos V.circ r' x)).ofLp := by
    intro r' c_out q h1 h2 h3 hqf hcof hupd
    have hci : encBos V.circ r x (clkOfBos r x) = true := (encBos_clk_iff V.circ r x (isClkModeBos_clkOfBos r x)).mpr rfl
    have hres : ε c_out + ε q - ε (clkOfBos r x) = 0 :=
      energy_eq_of_update3_create ε h1 h2 h3 hci hcof hqf hupd (by rw [hE_enc, hE_enc])
    dsimp only [fc]
    rw [ite_eq_left hres, bos3w_create_op_mulVec c_out q (clkOfBos r x) _ h1 h2 h3,
        ite_eq_left ⟨hci, hqf, hcof⟩, ← hupd]
  have heval_fa : ∀ (r' : Fin (M + 1)) (c_out q : Fin N),
      c_out ≠ q → c_out ≠ clkOfBos r x → q ≠ clkOfBos r x →
      encBos V.circ r x q = true → encBos V.circ r x c_out = false →
      encBos V.circ r' x = Function.update (Function.update (Function.update (encBos V.circ r x)
        (clkOfBos r x) false) q false) c_out true →
      fa c_out q = w3w V.circ c_out q (clkOfBos r x) • (fockBasisVec (encBos V.circ r' x)).ofLp := by
    intro r' c_out q h1 h2 h3 hqt hcof hupd
    have hci : encBos V.circ r x (clkOfBos r x) = true := (encBos_clk_iff V.circ r x (isClkModeBos_clkOfBos r x)).mpr rfl
    have hres : ε c_out - ε (clkOfBos r x) - ε q = 0 :=
      energy_eq_of_update3_annih ε h1 h2 h3 hci hcof hqt hupd (by rw [hE_enc, hE_enc])
    dsimp only [fa]
    rw [ite_eq_left hres, bos3w_annih_op_mulVec c_out (clkOfBos r x) q _ h2 h1 h3.symm,
        ite_eq_left ⟨hci, hqt, hcof⟩, ← hupd]
  -- Helper: false occupancy of a distinct clock mode
  have hclk_false : ∀ {c : Fin N}, isClkModeBos c = true → c ≠ clkOfBos r x → encBos V.circ r x c = false := by
    intro c hc hne; cases hv : encBos V.circ r x c; rfl; exact absurd ((encBos_clk_iff V.circ r x hc).mp hv) hne
  -- Now split into the 4 regimes of r!
  by_cases hr1 : r.val < n
  · -- Regime 1: Stage 1 (r < n)
    have hx0 : x = fun _ => false := hrx (le_of_lt hr1)
    subst hx0
    have hclk_r : clkOfBos r (fun _ => false) = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right (by omega)]
    have hfwd_cond : r.val < n ∨ (n + L_circ ≤ r.val ∧ r.val < M) := Or.inl hr1
    rw [dite_eq_left hfwd_cond]
    -- S3c gives forward step r → r + 1
    let r_next : Fin (M + 1) := ⟨r.val + 1, by dsimp [M]; unfold totalStepsBos; omega⟩
    let r_step : Fin M := ⟨r.val, by dsimp [M]; unfold totalStepsBos; omega⟩
    have hS3c_val : ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q =
        ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
          (fockBasisVec (encBos V.circ r_next (fun _ => false))).ofLp := by
      rw [sum_pair_eq_single fc (mainClkModeBos r_next) (qModeBos ⟨r.val, hr1⟩ 0 false)]
      · have hne1 : mainClkModeBos r_next ≠ qModeBos ⟨r.val, hr1⟩ 0 false := fun h => by
          have := isClkModeBos_mainClkModeBos r_next; rw [h, isClkModeBos_qModeBos] at this; cases this
        have hne2 : mainClkModeBos r_next ≠ clkOfBos r (fun _ => false) := by
          rw [hclk_r]; intro h; have := congrArg Fin.val (mainClkModeBos_inj h); simp [r_next] at this
        have hne3 : qModeBos ⟨r.val, hr1⟩ 0 false ≠ clkOfBos r (fun _ => false) := fun h => by
          have := isClkModeBos_clkOfBos r (fun _ => false); rw [← h, isClkModeBos_qModeBos] at this; cases this
        have hqf : encBos V.circ r (fun _ => false) (qModeBos ⟨r.val, hr1⟩ 0 false) = false := by
          unfold encBos; rw [ite_eq_right hne3, dite_eq_left hr1]; simp only [decide_eq_false_iff_not, not_exists]
          rintro j ⟨hj, heq⟩; obtain ⟨rfl, _, _⟩ := qModeBos_inj heq; exact lt_irrefl _ hj
        have hcof : encBos V.circ r (fun _ => false) (mainClkModeBos r_next) = false :=
          hclk_false (isClkModeBos_mainClkModeBos r_next) hne2
        have hupd : encBos V.circ r_next (fun _ => false) =
            Function.update (Function.update (Function.update (encBos V.circ r (fun _ => false))
              (clkOfBos r (fun _ => false)) false) (mainClkModeBos r_next) true) (qModeBos ⟨r.val, hr1⟩ 0 false) true := by
          rw [hclk_r]; exact encBos_stage1_succ V.circ hr1 (fun _ => false)
        rw [heval_fc r_next _ _ hne1 hne2 hne3 hqf hcof hupd, hclk_r]
        have hbk0 : V.circ.genBank ⟨r.val, hr1⟩ 0 = QBank.C := by
          have := V.circ.hgenBank_eq 0 ⟨r.val, hr1⟩; have h0j : V.circ.genOf 0 ⟨r.val, hr1⟩ = 0 := Fin.ext (V.circ.hgen0 _)
          rw [h0j, V.circ.hbank0, V.hinit_C] at this; exact this
        have hw := w3w_eval_main_main V r_step (Or.inl hr1) ⟨r.val, hr1⟩ 0 hbk0
        exact congrArg (· • _) hw
      · intro c_out q
        by_cases h0 : fc c_out q = 0
        · exact Or.inr h0
        · obtain ⟨_, _, _, hcls⟩ := hfc_nz c_out q h0
          rcases hcls with ⟨_, h1, h2, _⟩ | ⟨heq, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨k, s, _, hdet, _⟩
          · exact Or.inl ⟨h1, h2⟩
          · omega
          · omega
          · omega
          · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
    rw [hS3c_val]
    congr 1
    -- S3a: 0 if r = 0, backward r → r - 1 if r > 0
    by_cases hr0 : 0 < r.val
    · rw [dite_eq_left (Or.inl ⟨hr0, le_of_lt hr1⟩)]
      let r_prev : Fin (M + 1) := ⟨r.val - 1, by omega⟩
      let r_bstep : Fin M := ⟨r.val - 1, by dsimp [M]; unfold totalStepsBos; omega⟩
      rw [sum_pair_eq_single fa (mainClkModeBos r_prev) (qModeBos ⟨r.val - 1, by omega⟩ 0 false)]
      · have hne1 : mainClkModeBos r_prev ≠ qModeBos ⟨r.val - 1, by omega⟩ 0 false := fun h => by
          have := isClkModeBos_mainClkModeBos r_prev; rw [h, isClkModeBos_qModeBos] at this; cases this
        have hne2 : mainClkModeBos r_prev ≠ clkOfBos r (fun _ => false) := by
          rw [hclk_r]; intro h; have := congrArg Fin.val (mainClkModeBos_inj h); simp [r_prev] at this; omega
        have hne3 : qModeBos ⟨r.val - 1, by omega⟩ 0 false ≠ clkOfBos r (fun _ => false) := fun h => by
          have := isClkModeBos_clkOfBos r (fun _ => false); rw [← h, isClkModeBos_qModeBos] at this; cases this
        have hprev_succ : (⟨r_prev.val + 1, by dsimp [r_prev]; omega⟩ : Fin (M + 1)) = r := Fin.ext (by simp [r_prev]; omega)
        have hupd0 := encBos_stage1_succ V.circ (r := r_prev) (by dsimp [r_prev]; omega) (fun _ => false)
        rw [hprev_succ] at hupd0
        have hprev_c : encBos V.circ r_prev (fun _ => false) (mainClkModeBos r_prev) = true := by
          have hcl : clkOfBos r_prev (fun _ => false) = mainClkModeBos r_prev := by unfold clkOfBos; rw [dite_eq_right (by dsimp [r_prev]; omega)]
          exact (encBos_clk_iff V.circ r_prev (fun _ => false) (isClkModeBos_mainClkModeBos r_prev)).mpr hcl.symm
        have hprev_r : encBos V.circ r_prev (fun _ => false) (mainClkModeBos r) = false := by
          have hcl : clkOfBos r_prev (fun _ => false) = mainClkModeBos r_prev := by unfold clkOfBos; rw [dite_eq_right (by dsimp [r_prev]; omega)]
          cases hv : encBos V.circ r_prev (fun _ => false) (mainClkModeBos r); rfl
          have heq := (encBos_clk_iff V.circ r_prev (fun _ => false) (isClkModeBos_mainClkModeBos r)).mp hv
          rw [hcl] at heq; have := congrArg Fin.val (mainClkModeBos_inj heq); simp [r_prev] at this; omega
        have hprev_q : encBos V.circ r_prev (fun _ => false) (qModeBos ⟨r.val - 1, by omega⟩ 0 false) = false := by
          unfold encBos
          have hnc : qModeBos ⟨r.val - 1, by omega⟩ 0 false ≠ clkOfBos r_prev (fun _ => false) := fun h => by
            have := isClkModeBos_clkOfBos r_prev (fun _ => false); rw [← h, isClkModeBos_qModeBos] at this; cases this
          rw [ite_eq_right hnc, dite_eq_left (show r_prev.val < n by dsimp [r_prev]; omega)]
          simp only [decide_eq_false_iff_not, not_exists]
          rintro j ⟨hj, heq⟩; obtain ⟨rfl, _, _⟩ := qModeBos_inj heq; dsimp [r_prev] at hj; omega
        have hne2' : mainClkModeBos r_prev ≠ mainClkModeBos r := by rw [← hclk_r]; exact hne2
        have hne3' : mainClkModeBos r ≠ qModeBos ⟨r.val - 1, by omega⟩ 0 false := by rw [← hclk_r]; exact hne3.symm
        obtain ⟨_, hqt, hcof, hrev⟩ := update3_rev_create hne2' hne1 hne3' hprev_c hprev_r hprev_q hupd0
        rw [← hclk_r] at hrev
        rw [heval_fa r_prev _ _ hne1 hne2 hne3 hqt hcof hrev, hclk_r, w3w_symm]
        have hbk0 : V.circ.genBank ⟨r.val - 1, by omega⟩ 0 = QBank.C := by
          have := V.circ.hgenBank_eq 0 ⟨r.val - 1, by omega⟩; have h0j : V.circ.genOf 0 ⟨r.val - 1, by omega⟩ = 0 := Fin.ext (V.circ.hgen0 _)
          rw [h0j, V.circ.hbank0, V.hinit_C] at this; exact this
        have hw := w3w_eval_main_main V r_bstep (Or.inl (by dsimp [r_bstep]; omega)) ⟨r.val - 1, by omega⟩ 0 hbk0
        have hr1_eq : r_bstep.succ = r := Fin.ext (by simp [r_bstep]; omega)
        have hr0_eq : r_bstep.castSucc = r_prev := rfl
        have hval1 : r_bstep.val + 1 = r.val := by dsimp [r_bstep]; omega
        have hval2 : M - r_bstep.val = M + 1 - r.val := by dsimp [r_bstep]; omega
        rw [hr1_eq, hr0_eq, hval1, hval2] at hw
        exact congrArg (· • _) hw
      · intro c_out q
        by_cases h0 : fa c_out q = 0
        · exact Or.inr h0
        · obtain ⟨_, _, _, hcls⟩ := hfa_nz c_out q h0
          rcases hcls with ⟨_, _, h1, h2, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨h3, _⟩ | ⟨k, hdet, _⟩ | ⟨k, s, _, hdet, _⟩
          · exact Or.inl ⟨h1, h2⟩
          · omega
          · omega
          · omega
          · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
          · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
    · rw [dite_eq_right (by omega)]
      refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q _ => ?_
      by_contra h0
      obtain ⟨_, _, _, hcls⟩ := hfa_nz c_out q h0
      rcases hcls with ⟨hpos, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨h3, _⟩ | ⟨k, hdet, _⟩ | ⟨k, s, _, hdet, _⟩
      · omega
      · omega
      · omega
      · omega
      · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
      · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
  · by_cases hr_n : r.val = n
    · -- Regime 2: Boundary r = n (S3c = 0, S3a = backward to n - 1)
      have hx0 : x = fun _ => false := hrx (by omega)
      subst hx0
      have hclk_r : clkOfBos r (fun _ => false) = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right (by omega)]
      rw [dite_eq_right (by omega), dite_eq_left (Or.inl ⟨by have := V.hn_ge; omega, by omega⟩), zero_add]
      have hS3c_0 : ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q = 0 := by
        refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q _ => ?_
        by_contra h0
        obtain ⟨_, _, _, hcls⟩ := hfc_nz c_out q h0
        rcases hcls with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨k, s, _, hdet, _⟩
        · omega
        · omega
        · omega
        · omega
        · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
      rw [hS3c_0, zero_add]
      let r_prev : Fin (M + 1) := ⟨r.val - 1, by omega⟩
      let r_bstep : Fin M := ⟨r.val - 1, by dsimp [M]; unfold totalStepsBos; omega⟩
      rw [sum_pair_eq_single fa (mainClkModeBos r_prev) (qModeBos ⟨r.val - 1, by have := V.hn_ge; omega⟩ 0 false)]
      · have hne1 : mainClkModeBos r_prev ≠ qModeBos ⟨r.val - 1, by have := V.hn_ge; omega⟩ 0 false := fun h => by
          have := isClkModeBos_mainClkModeBos r_prev; rw [h, isClkModeBos_qModeBos] at this; cases this
        have hne2 : mainClkModeBos r_prev ≠ clkOfBos r (fun _ => false) := by
          rw [hclk_r]; intro h; have := congrArg Fin.val (mainClkModeBos_inj h); simp [r_prev] at this; have := V.hn_ge; omega
        have hne3 : qModeBos ⟨r.val - 1, by have := V.hn_ge; omega⟩ 0 false ≠ clkOfBos r (fun _ => false) := fun h => by
          have := isClkModeBos_clkOfBos r (fun _ => false); rw [← h, isClkModeBos_qModeBos] at this; cases this
        have hprev_succ : (⟨r_prev.val + 1, by dsimp [r_prev]; have := V.hn_ge; omega⟩ : Fin (M + 1)) = r := Fin.ext (by simp [r_prev]; have := V.hn_ge; omega)
        have hupd0 := encBos_stage1_succ V.circ (r := r_prev) (by dsimp [r_prev]; have := V.hn_ge; omega) (fun _ => false)
        rw [hprev_succ] at hupd0
        have hprev_c : encBos V.circ r_prev (fun _ => false) (mainClkModeBos r_prev) = true := by
          have hcl : clkOfBos r_prev (fun _ => false) = mainClkModeBos r_prev := by unfold clkOfBos; rw [dite_eq_right (by dsimp [r_prev]; omega)]
          exact (encBos_clk_iff V.circ r_prev (fun _ => false) (isClkModeBos_mainClkModeBos r_prev)).mpr hcl.symm
        have hprev_r : encBos V.circ r_prev (fun _ => false) (mainClkModeBos r) = false := by
          have hcl : clkOfBos r_prev (fun _ => false) = mainClkModeBos r_prev := by unfold clkOfBos; rw [dite_eq_right (by dsimp [r_prev]; omega)]
          cases hv : encBos V.circ r_prev (fun _ => false) (mainClkModeBos r); rfl
          have heq := (encBos_clk_iff V.circ r_prev (fun _ => false) (isClkModeBos_mainClkModeBos r)).mp hv
          rw [hcl] at heq; have := congrArg Fin.val (mainClkModeBos_inj heq); simp [r_prev] at this; have := V.hn_ge; omega
        have hprev_q : encBos V.circ r_prev (fun _ => false) (qModeBos ⟨r.val - 1, by have := V.hn_ge; omega⟩ 0 false) = false := by
          unfold encBos
          have hnc : qModeBos ⟨r.val - 1, by have := V.hn_ge; omega⟩ 0 false ≠ clkOfBos r_prev (fun _ => false) := fun h => by
            have := isClkModeBos_clkOfBos r_prev (fun _ => false); rw [← h, isClkModeBos_qModeBos] at this; cases this
          rw [ite_eq_right hnc, dite_eq_left (show r_prev.val < n by dsimp [r_prev]; have := V.hn_ge; omega)]
          simp only [decide_eq_false_iff_not, not_exists]
          rintro j ⟨hj, heq⟩; obtain ⟨rfl, _, _⟩ := qModeBos_inj heq; dsimp [r_prev] at hj; omega
        have hne2' : mainClkModeBos r_prev ≠ mainClkModeBos r := by rw [← hclk_r]; exact hne2
        have hne3' : mainClkModeBos r ≠ qModeBos ⟨r.val - 1, by have := V.hn_ge; omega⟩ 0 false := by rw [← hclk_r]; exact hne3.symm
        obtain ⟨_, hqt, hcof, hrev⟩ := update3_rev_create hne2' hne1 hne3' hprev_c hprev_r hprev_q hupd0
        rw [← hclk_r] at hrev
        rw [heval_fa r_prev _ _ hne1 hne2 hne3 hqt hcof hrev, hclk_r, w3w_symm]
        have hbk0 : V.circ.genBank ⟨r.val - 1, by have := V.hn_ge; omega⟩ 0 = QBank.C := by
          have := V.circ.hgenBank_eq 0 ⟨r.val - 1, by have := V.hn_ge; omega⟩; have h0j : V.circ.genOf 0 ⟨r.val - 1, by have := V.hn_ge; omega⟩ = 0 := Fin.ext (V.circ.hgen0 _)
          rw [h0j, V.circ.hbank0, V.hinit_C] at this; exact this
        have hw := w3w_eval_main_main V r_bstep (Or.inl (by dsimp [r_bstep]; have := V.hn_ge; omega)) ⟨r.val - 1, by have := V.hn_ge; omega⟩ 0 hbk0
        have hr1_eq : r_bstep.succ = r := Fin.ext (by simp [r_bstep]; have := V.hn_ge; omega)
        have hr0_eq : r_bstep.castSucc = r_prev := rfl
        have hval1 : r_bstep.val + 1 = r.val := by dsimp [r_bstep]; have := V.hn_ge; omega
        have hval2 : M - r_bstep.val = M + 1 - r.val := by dsimp [r_bstep]; have := V.hn_ge; omega
        rw [hr1_eq, hr0_eq, hval1, hval2] at hw
        exact congrArg (· • _) hw
      · intro c_out q
        by_cases h0 : fa c_out q = 0
        · exact Or.inr h0
        · obtain ⟨_, _, _, hcls⟩ := hfa_nz c_out q h0
          rcases hcls with ⟨_, hlt, _⟩ | ⟨_, h1, h2, _⟩ | ⟨heq, _⟩ | ⟨h3, _⟩ | ⟨k, hdet, _⟩ | ⟨k, s, _, hdet, _⟩
          · omega
          · exact Or.inl ⟨by rw [h1]; congr 1; exact Fin.ext (by simp [r_prev, hr_n]),
                          by rw [h2]; congr 1; exact Fin.ext (by simp [hr_n])⟩
          · omega
          · omega
          · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
          · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
    · by_cases hr2 : r.val < n + L_circ
      · -- Regime 3: Interior of Stage 2 (n < r < n + L_circ): BOTH S3c and S3a vanish!
        have hclk_r : clkOfBos r x = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right (by omega)]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), add_zero]
        have hS3c_0 : ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q = 0 := by
          refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q _ => ?_
          by_contra h0
          obtain ⟨_, _, _, hcls⟩ := hfc_nz c_out q h0
          rcases hcls with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨k, s, _, hdet, _⟩
          · omega
          · omega
          · omega
          · omega
          · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
        have hS3a_0 : ∑ c_out : Fin N, ∑ q : Fin N, fa c_out q = 0 := by
          refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q _ => ?_
          by_contra h0
          obtain ⟨_, _, _, hcls⟩ := hfa_nz c_out q h0
          rcases hcls with ⟨_, hlt, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨h3, _⟩ | ⟨k, hdet, _⟩ | ⟨k, s, _, hdet, _⟩
          · omega
          · omega
          · omega
          · omega
          · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
          · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
        rw [hS3c_0, hS3a_0, add_zero]
      · -- Regime 4: Stage 3 (n + L_circ ≤ r ≤ M)!
        have hr3_le : n + L_circ ≤ r.val := by omega
        -- Forward helper: if r < M, encBos_stage3_succ gives the exact forward step (either in S3a or S3c)!
        -- Backward helper: if n + L_circ < r, encBos_stage3_succ at r - 1 gives the exact backward step (either in S3c or S3a)!
        -- Let's classify the exact nonzero pairs of fc and fa using r's Stage 3 position!
        have hbk_fin : ∀ j : Fin n, V.circ.genBank j (V.circ.genOf (Fin.last L_circ) j) = QBank.C := fun j => by
          rw [V.circ.hgenBank_eq, V.hfin_C]
        by_cases hr_eq : r.val = n + L_circ
        · -- Subcase 4a: r = n + L_circ (only forward r → r + 1; backward is Stage 2, handled by S4/S6!)
          have hr_ltM : r.val < M := by dsimp [M]; unfold totalStepsBos; have := V.hn_ge; omega
          rw [dite_eq_left (Or.inr ⟨hr3_le, hr_ltM⟩), dite_eq_right (by omega), add_zero]
          let r_next : Fin (M + 1) := ⟨r.val + 1, by omega⟩
          let r_step : Fin M := ⟨r.val, hr_ltM⟩
          let j0 : Fin n := ⟨0, by have := V.hn_ge; omega⟩
          let q0 : Fin N := qModeBos j0 (V.circ.genOf (Fin.last L_circ) j0) false
          have hclk_r : clkOfBos r x = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right (by omega)]
          rcases encBos_stage3_succ V.circ hr3_le hr_ltM x with
            ⟨_, _, hq_occ, hupd⟩ | ⟨_, _, hq_unocc, hupd⟩ | ⟨k, hkm, _⟩
          · -- Main → Main annihilation (S3c = 0, S3a = forward)
            have hm0 : (⟨r.val - (n + L_circ), by omega⟩ : Fin n) = j0 :=
              Fin.ext (by simp [j0, hr_eq])
            rw [hm0] at hq_occ hupd
            have hS3c_0 : ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q = 0 := by
              refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q _ => ?_
              by_contra h0
              obtain ⟨_, _, hqf, hcls⟩ := hfc_nz c_out q h0
              rcases hcls with ⟨hlt, _⟩ | ⟨_, _, hq_eq, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨k, s, _, hdet, _⟩
              · omega
              · rw [hq_eq] at hqf; exact absurd (hqf.symm.trans hq_occ) (by decide)
              · omega
              · omega
              · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
            rw [hS3c_0, zero_add, sum_pair_eq_single fa (mainClkModeBos r_next) q0]
            · have hne1 : mainClkModeBos r_next ≠ q0 := fun h => by
                have := isClkModeBos_mainClkModeBos r_next; rw [h, isClkModeBos_qModeBos] at this; cases this
              have hne2 : mainClkModeBos r_next ≠ clkOfBos r x := by
                rw [hclk_r]; intro h; have := congrArg Fin.val (mainClkModeBos_inj h); simp [r_next] at this
              have hne3 : q0 ≠ clkOfBos r x := fun h => by
                have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
              have hcof := hclk_false (isClkModeBos_mainClkModeBos r_next) hne2
              rw [← hclk_r] at hupd
              rw [heval_fa r_next _ _ hne1 hne2 hne3 hq_occ hcof hupd, hclk_r]
              have hw := w3w_eval_main_main V r_step (Or.inr hr3_le) j0 (V.circ.genOf (Fin.last L_circ) j0) (hbk_fin j0)
              exact congrArg (· • _) hw
            · intro c_out q
              by_cases h0 : fa c_out q = 0
              · exact Or.inr h0
              · obtain ⟨_, _, _, hcls⟩ := hfa_nz c_out q h0
                rcases hcls with ⟨_, hlt, _⟩ | ⟨heq, _⟩ | ⟨_, h1, h2, _⟩ | ⟨h3, _⟩ | ⟨k, hdet, _⟩ | ⟨k, s, _, hdet, _⟩
                · omega
                · omega
                · exact Or.inl ⟨by rw [h1]; congr 1; exact Fin.ext (by simp [r_next, hr_eq]), h2⟩
                · omega
                · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
                · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
          · -- Main → Detour creation (S3c = forward, S3a = 0)
            have hm0 : (⟨r.val - (n + L_circ), by omega⟩ : Fin n) = j0 :=
              Fin.ext (by simp [j0, hr_eq])
            rw [hm0] at hq_unocc hupd
            have hS3a_0 : ∑ c_out : Fin N, ∑ q : Fin N, fa c_out q = 0 := by
              refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q _ => ?_
              by_contra h0
              obtain ⟨_, _, hqt, hcls⟩ := hfa_nz c_out q h0
              rcases hcls with ⟨_, hlt, _⟩ | ⟨heq, _⟩ | ⟨_, _, hq_eq, _⟩ | ⟨h3, _⟩ | ⟨k, hdet, _⟩ | ⟨k, s, _, hdet, _⟩
              · omega
              · omega
              · rw [hq_eq] at hqt; exact absurd (hq_unocc.symm.trans hqt) (by decide)
              · omega
              · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
              · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
            rw [hS3a_0, add_zero, sum_pair_eq_single fc (detClkModeBos j0 j0) q0]
            · have hne1 : detClkModeBos (L_circ := L_circ) j0 j0 ≠ q0 := fun h => by
                have := isClkModeBos_detClkModeBos (L_circ := L_circ) j0 j0; rw [h, isClkModeBos_qModeBos] at this; cases this
              have hne2 : detClkModeBos (L_circ := L_circ) j0 j0 ≠ clkOfBos r x := by
                rw [hclk_r]; exact (mainClkModeBos_ne_detClkModeBos _ _ _).symm
              have hne3 : q0 ≠ clkOfBos r x := fun h => by
                have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
              have hcof := hclk_false (isClkModeBos_detClkModeBos (L_circ := L_circ) j0 j0) hne2
              rw [← hclk_r] at hupd
              rw [heval_fc r_next _ _ hne1 hne2 hne3 hq_unocc hcof hupd, hclk_r]
              have hw := w3w_eval_main_det V j0
              dsimp only at hw
              have hr_cast : (⟨n + L_circ + j0.val, by omega⟩ : Fin M).castSucc = r :=
                Fin.ext (by simp [j0, hr_eq])
              have hval : n + L_circ + j0.val = r.val := by simp [j0, hr_eq]
              rw [hr_cast, hval] at hw
              exact congrArg (· • _) hw
            · intro c_out q
              by_cases h0 : fc c_out q = 0
              · exact Or.inr h0
              · obtain ⟨_, _, _, hcls⟩ := hfc_nz c_out q h0
                rcases hcls with ⟨hlt, _⟩ | ⟨_, h1, h2, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨k, s, _, hdet, _⟩
                · omega
                · exact Or.inl ⟨h1, h2⟩
                · omega
                · omega
                · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
          · simp [hr_eq] at hkm
        · -- Subcase 4b: n + L_circ < r ≤ M!
          have hr3_gt : n + L_circ < r.val := by omega
          rw [dite_eq_left (Or.inr hr3_gt)]
          let r_prev : Fin (M + 1) := ⟨r.val - 1, by omega⟩
          let r_bstep : Fin M := ⟨r.val - 1, by omega⟩
          have hrp_ge : n + L_circ ≤ r_prev.val := by dsimp [r_prev]; omega
          have hrp_lt : r_prev.val < M := by dsimp [r_prev]; omega
          have hrp_succ : (⟨r_prev.val + 1, by omega⟩ : Fin (M + 1)) = r := Fin.ext (by simp [r_prev]; omega)
          let m_prev : Fin n := ⟨r_prev.val - (n + L_circ), by omega⟩
          -- Helper: backward step from r to r_prev via encBos_stage3_succ at r_prev!
          have hbwd_cases := encBos_stage3_succ V.circ hrp_ge hrp_lt x
          dsimp only at hbwd_cases
          rw [hrp_succ] at hbwd_cases
          rcases hbwd_cases with
            ⟨hclk_p, hclk_r, hp_occ, hupd_p⟩ | ⟨hclk_p, hclk_r, hp_unocc, hupd_p⟩ | ⟨kd, hkd_lt, hclk_p, hclk_r, hp_unocc, hupd_p⟩
          · -- Backward is mainClk r → mainClk r_prev (S3c create of q_prev)
            let q_prev : Fin N := qModeBos m_prev (V.circ.genOf (Fin.last L_circ) m_prev) false
            have hne1_b : mainClkModeBos r_prev ≠ q_prev := fun h => by
              have := isClkModeBos_mainClkModeBos r_prev; rw [h, isClkModeBos_qModeBos] at this; cases this
            have hne2_b : mainClkModeBos r_prev ≠ mainClkModeBos r := fun h => by
              have := congrArg Fin.val (mainClkModeBos_inj h); simp [r_prev] at this; omega
            have hne3_b : q_prev ≠ mainClkModeBos r := fun h => by
              have := isClkModeBos_mainClkModeBos r; rw [← h, isClkModeBos_qModeBos] at this; cases this
            have hp_c : encBos V.circ r_prev x (mainClkModeBos r_prev) = true :=
              (encBos_clk_iff V.circ r_prev x (isClkModeBos_mainClkModeBos r_prev)).mpr hclk_p.symm
            have hp_r : encBos V.circ r_prev x (mainClkModeBos r) = false := by
              cases hv : encBos V.circ r_prev x (mainClkModeBos r); rfl
              exact absurd (((encBos_clk_iff V.circ r_prev x (isClkModeBos_mainClkModeBos r)).mp hv).trans hclk_p) hne2_b.symm
            obtain ⟨_, hqf_b, hcof_b, hrev_b⟩ := update3_rev_annih hne2_b hne1_b hne3_b.symm hp_c hp_r hp_occ hupd_p
            have hfc_bwd : fc (mainClkModeBos r_prev) q_prev =
                ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                  (fockBasisVec (encBos V.circ r_prev x)).ofLp := by
              rw [← hclk_r] at hne2_b hne3_b hrev_b
              rw [heval_fc r_prev _ _ hne1_b hne2_b hne3_b hqf_b hcof_b hrev_b, hclk_r, w3w_symm]
              have hw := w3w_eval_main_main V r_bstep (Or.inr hrp_ge) m_prev (V.circ.genOf (Fin.last L_circ) m_prev) (hbk_fin m_prev)
              have hr1_eq : r_bstep.succ = r := Fin.ext (by simp [r_bstep]; omega)
              have hr0_eq : r_bstep.castSucc = r_prev := rfl
              have hval1 : r_bstep.val + 1 = r.val := by dsimp [r_bstep]; omega
              have hval2 : M - r_bstep.val = M + 1 - r.val := by dsimp [r_bstep]; omega
              rw [hr1_eq, hr0_eq, hval1, hval2] at hw
              exact congrArg (· • _) hw
            by_cases hr_ltM : r.val < M
            · rw [dite_eq_left (Or.inr ⟨hr3_le, hr_ltM⟩)]
              let r_next : Fin (M + 1) := ⟨r.val + 1, by omega⟩
              let r_step : Fin M := ⟨r.val, hr_ltM⟩
              let m_cur : Fin n := ⟨r.val - (n + L_circ), by omega⟩
              let q_cur : Fin N := qModeBos m_cur (V.circ.genOf (Fin.last L_circ) m_cur) false
              rcases encBos_stage3_succ V.circ hr3_le hr_ltM x with
                ⟨_, _, hq_occ, hupd_f⟩ | ⟨_, _, hq_unocc, hupd_f⟩ | ⟨k', _, hdet_r, _⟩
              · -- Forward is main → main annih (S3c has ONLY bwd, S3a has ONLY fwd!)
                have hS3c_val : ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q = fc (mainClkModeBos r_prev) q_prev := by
                  refine sum_pair_eq_single fc (mainClkModeBos r_prev) q_prev fun c_out q => ?_
                  by_cases h0 : fc c_out q = 0
                  · exact Or.inr h0
                  · obtain ⟨_, _, hqf, hcls⟩ := hfc_nz c_out q h0
                    rcases hcls with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨k, s, _, hdet, _⟩
                    · omega
                    · omega
                    · exact Or.inl ⟨h1, by
                        have hm_eq : (⟨r.val - (n + L_circ) - 1, by have := r.isLt; omega⟩ : Fin n) = m_prev :=
                          Fin.ext (by dsimp [m_prev, r_prev]; omega)
                        rw [h2, hm_eq]⟩
                    · rw [h2] at hqf; exact absurd (hqf.symm.trans hq_occ) (by decide)
                    · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
                have hS3a_val : ∑ c_out : Fin N, ∑ q : Fin N, fa c_out q = fa (mainClkModeBos r_next) q_cur := by
                  refine sum_pair_eq_single fa (mainClkModeBos r_next) q_cur fun c_out q => ?_
                  by_cases h0 : fa c_out q = 0
                  · exact Or.inr h0
                  · obtain ⟨_, _, _, hcls⟩ := hfa_nz c_out q h0
                    rcases hcls with ⟨_, hlt, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, _, h1, h2, _⟩ | ⟨k, hdet, _⟩ | ⟨k, s, _, hdet, _⟩
                    · omega
                    · omega
                    · omega
                    · exact Or.inl ⟨h1, h2⟩
                    · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
                    · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
                have hfa_fwd : fa (mainClkModeBos r_next) q_cur =
                    ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                      (fockBasisVec (encBos V.circ r_next x)).ofLp := by
                  have hne1 : mainClkModeBos r_next ≠ q_cur := fun h => by
                    have := isClkModeBos_mainClkModeBos r_next; rw [h, isClkModeBos_qModeBos] at this; cases this
                  have hne2 : mainClkModeBos r_next ≠ clkOfBos r x := by
                    rw [hclk_r]; intro h; have := congrArg Fin.val (mainClkModeBos_inj h); simp [r_next] at this
                  have hne3 : q_cur ≠ clkOfBos r x := fun h => by
                    have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
                  have hcof := hclk_false (isClkModeBos_mainClkModeBos r_next) hne2
                  rw [← hclk_r] at hupd_f
                  rw [heval_fa r_next _ _ hne1 hne2 hne3 hq_occ hcof hupd_f, hclk_r]
                  exact congrArg (· • _) (w3w_eval_main_main V r_step (Or.inr hr3_le) m_cur (V.circ.genOf (Fin.last L_circ) m_cur) (hbk_fin m_cur))
                rw [hS3c_val, hS3a_val, hfc_bwd, hfa_fwd, add_comm]
              · -- Forward is main → detour create (S3c has BOTH fwd and bwd, S3a = 0!)
                have hS3a_0 : ∑ c_out : Fin N, ∑ q : Fin N, fa c_out q = 0 := by
                  refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q _ => ?_
                  by_contra h0
                  obtain ⟨_, _, hqt, hcls⟩ := hfa_nz c_out q h0
                  rcases hcls with ⟨_, hlt, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨k, hdet, _⟩ | ⟨k, s, _, hdet, _⟩
                  · omega
                  · omega
                  · omega
                  · rw [h2] at hqt; exact absurd (hq_unocc.symm.trans hqt) (by decide)
                  · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
                  · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
                have hS3c_val : ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q =
                    fc (detClkModeBos m_cur m_cur) q_cur + fc (mainClkModeBos r_prev) q_prev := by
                  refine sum_pair_eq_add fc (detClkModeBos m_cur m_cur) (mainClkModeBos r_prev) q_cur q_prev
                    (mainClkModeBos_ne_detClkModeBos _ _ _).symm fun c_out q => ?_
                  by_cases h0 : fc c_out q = 0
                  · exact Or.inr (Or.inr h0)
                  · obtain ⟨_, _, _, hcls⟩ := hfc_nz c_out q h0
                    rcases hcls with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, _, _, h1, h2, _⟩ | ⟨k, s, _, hdet, _⟩
                    · omega
                    · omega
                    · exact Or.inr (Or.inl ⟨h1, by
                        have hm_eq : (⟨r.val - (n + L_circ) - 1, by have := r.isLt; omega⟩ : Fin n) = m_prev :=
                          Fin.ext (by dsimp [m_prev, r_prev]; omega)
                        rw [h2, hm_eq]⟩)
                    · exact Or.inl ⟨h1, h2⟩
                    · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
                have hfc_fwd : fc (detClkModeBos m_cur m_cur) q_cur =
                    ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                      (fockBasisVec (encBos V.circ r_next x)).ofLp := by
                  have hne1 : detClkModeBos (L_circ := L_circ) m_cur m_cur ≠ q_cur := fun h => by
                    have := isClkModeBos_detClkModeBos (L_circ := L_circ) m_cur m_cur; rw [h, isClkModeBos_qModeBos] at this; cases this
                  have hne2 : detClkModeBos (L_circ := L_circ) m_cur m_cur ≠ clkOfBos r x := by
                    rw [hclk_r]; exact (mainClkModeBos_ne_detClkModeBos _ _ _).symm
                  have hne3 : q_cur ≠ clkOfBos r x := fun h => by
                    have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
                  have hcof := hclk_false (isClkModeBos_detClkModeBos (L_circ := L_circ) m_cur m_cur) hne2
                  rw [← hclk_r] at hupd_f
                  rw [heval_fc r_next _ _ hne1 hne2 hne3 hq_unocc hcof hupd_f, hclk_r]
                  have hw := w3w_eval_main_det V m_cur
                  dsimp only at hw
                  have hr_cast : (⟨n + L_circ + m_cur.val, by omega⟩ : Fin M).castSucc = r :=
                    Fin.ext (by simp [m_cur]; omega)
                  have hval : n + L_circ + m_cur.val = r.val := by simp [m_cur]; omega
                  rw [hr_cast, hval] at hw
                  exact congrArg (· • _) hw
                rw [hS3c_val, hS3a_0, add_zero, hfc_fwd, hfc_bwd]
              · rw [hclk_r] at hdet_r; exact absurd hdet_r (mainClkModeBos_ne_detClkModeBos _ _ _)
            · -- r = M on main track (S3c = ONLY bwd, S3a = 0!)
              rw [dite_eq_right (by omega), zero_add]
              have hS3c_val : ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q = fc (mainClkModeBos r_prev) q_prev := by
                refine sum_pair_eq_single fc (mainClkModeBos r_prev) q_prev fun c_out q => ?_
                by_cases h0 : fc c_out q = 0
                · exact Or.inr h0
                · obtain ⟨_, _, _, hcls⟩ := hfc_nz c_out q h0
                  rcases hcls with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, hm, _⟩ | ⟨k, s, _, hdet, _⟩
                  · omega
                  · omega
                  · exact Or.inl ⟨h1, by
                      have hm_eq : (⟨r.val - (n + L_circ) - 1, by have := r.isLt; omega⟩ : Fin n) = m_prev :=
                        Fin.ext (by dsimp [m_prev, r_prev]; omega)
                      rw [h2, hm_eq]⟩
                  · dsimp [M] at hr_ltM; unfold totalStepsBos at hr_ltM; omega
                  · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
              have hS3a_0 : ∑ c_out : Fin N, ∑ q : Fin N, fa c_out q = 0 := by
                refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q _ => ?_
                by_contra h0
                obtain ⟨_, _, _, hcls⟩ := hfa_nz c_out q h0
                rcases hcls with ⟨_, hlt, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, hm, _⟩ | ⟨k, hdet, _⟩ | ⟨k, s, _, hdet, _⟩
                · omega
                · omega
                · omega
                · dsimp [M] at hr_ltM; unfold totalStepsBos at hr_ltM; omega
                · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
                · rw [hclk_r] at hdet; exact absurd hdet (mainClkModeBos_ne_detClkModeBos _ _ _)
              rw [hS3c_val, hS3a_0, add_zero, hfc_bwd]
          · -- Backward is detClk m_prev m_prev → mainClk r_prev (S3a annih of q_prev)
            let q_prev : Fin N := qModeBos m_prev (V.circ.genOf (Fin.last L_circ) m_prev) false
            have hne1_b : mainClkModeBos r_prev ≠ q_prev := fun h => by
              have := isClkModeBos_mainClkModeBos r_prev; rw [h, isClkModeBos_qModeBos] at this; cases this
            have hne2_b : mainClkModeBos r_prev ≠ detClkModeBos m_prev m_prev := mainClkModeBos_ne_detClkModeBos _ _ _
            have hne3_b : q_prev ≠ detClkModeBos m_prev m_prev := fun h => by
              have := isClkModeBos_detClkModeBos (L_circ := L_circ) m_prev m_prev; rw [← h, isClkModeBos_qModeBos] at this; cases this
            have hp_c : encBos V.circ r_prev x (mainClkModeBos r_prev) = true :=
              (encBos_clk_iff V.circ r_prev x (isClkModeBos_mainClkModeBos r_prev)).mpr hclk_p.symm
            have hp_r : encBos V.circ r_prev x (detClkModeBos m_prev m_prev) = false := by
              cases hv : encBos V.circ r_prev x (detClkModeBos m_prev m_prev); rfl
              exact absurd (((encBos_clk_iff V.circ r_prev x (isClkModeBos_detClkModeBos _ _)).mp hv).trans hclk_p) hne2_b.symm
            obtain ⟨_, hqt_b, hcof_b, hrev_b⟩ := update3_rev_create hne2_b hne1_b hne3_b.symm hp_c hp_r hp_unocc hupd_p
            have hfa_bwd : fa (mainClkModeBos r_prev) q_prev =
                ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                  (fockBasisVec (encBos V.circ r_prev x)).ofLp := by
              rw [← hclk_r] at hne2_b hne3_b hrev_b
              rw [heval_fa r_prev _ _ hne1_b hne2_b hne3_b hqt_b hcof_b hrev_b, hclk_r, w3w_symm]
              have hw := w3w_eval_main_det V m_prev
              dsimp only at hw
              have hr_cast : (⟨n + L_circ + m_prev.val, by omega⟩ : Fin M).castSucc = r_prev :=
                Fin.ext (by simp [m_prev, r_prev]; omega)
              have hval1 : n + L_circ + m_prev.val + 1 = r.val := by simp [m_prev, r_prev]; omega
              have hval2 : M - (n + L_circ + m_prev.val) = M + 1 - r.val := by simp [m_prev, r_prev]; omega
              rw [hr_cast, hval1, hval2] at hw
              exact congrArg (· • _) hw
            have hS3a_val : ∑ c_out : Fin N, ∑ q : Fin N, fa c_out q = fa (mainClkModeBos r_prev) q_prev := by
              refine sum_pair_eq_single fa (mainClkModeBos r_prev) q_prev fun c_out q => ?_
              by_cases h0 : fa c_out q = 0
              · exact Or.inr h0
              · obtain ⟨_, _, _, hcls⟩ := hfa_nz c_out q h0
                rcases hcls with ⟨_, hlt, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, hmain, _⟩ | ⟨k, hdet, h1, h2, _⟩ | ⟨k, s, hlt, hdet, _⟩
                · omega
                · omega
                · omega
                · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
                · rw [hclk_r] at hdet; obtain ⟨rfl, _⟩ := detClkModeBos_inj hdet
                  exact Or.inl ⟨by rw [h1]; congr 1; exact Fin.ext (by simp [m_prev, r_prev]; omega), h2⟩
                · rw [hclk_r] at hdet; obtain ⟨rfl, rfl⟩ := detClkModeBos_inj hdet; exact absurd hlt (lt_irrefl _)
            by_cases hr_ltM : r.val < M
            · rw [dite_eq_left (Or.inr ⟨hr3_le, hr_ltM⟩)]
              let r_next : Fin (M + 1) := ⟨r.val + 1, by omega⟩
              let m_cur : Fin n := ⟨r.val - (n + L_circ), by omega⟩
              rcases encBos_stage3_succ V.circ hr3_le hr_ltM x with
                ⟨hmain, _⟩ | ⟨hmain, _⟩ | ⟨k', hk'_lt, hdet_r, _, hq_unocc, hupd_f⟩
              · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
              · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
              · rw [hclk_r] at hdet_r; obtain ⟨rfl, _⟩ := detClkModeBos_inj hdet_r
                have hS3c_val : ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q = fc (detClkModeBos m_prev m_cur) (detBosMode m_prev m_cur) := by
                  refine sum_pair_eq_single fc (detClkModeBos m_prev m_cur) (detBosMode m_prev m_cur) fun c_out q => ?_
                  by_cases h0 : fc c_out q = 0
                  · exact Or.inr h0
                  · obtain ⟨_, _, _, hcls⟩ := hfc_nz c_out q h0
                    rcases hcls with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, hmain, _⟩ | ⟨_, _, hmain, _⟩ | ⟨k, s, hs, hdet, _, h1, h2, _⟩
                    · omega
                    · omega
                    · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
                    · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
                    · rw [hclk_r] at hdet; obtain ⟨rfl, rfl⟩ := detClkModeBos_inj hdet
                      have hs_eq : (⟨m_prev.val + 1, hs⟩ : Fin n) = m_cur := Fin.ext (by simp [m_prev, m_cur, r_prev]; omega)
                      exact Or.inl ⟨by rw [h1, hs_eq], by rw [h2, hs_eq]⟩
                have hfc_fwd : fc (detClkModeBos m_prev m_cur) (detBosMode m_prev m_cur) =
                    ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                      (fockBasisVec (encBos V.circ r_next x)).ofLp := by
                  have hne1 : detClkModeBos (L_circ := L_circ) m_prev m_cur ≠ detBosMode m_prev m_cur := fun h => by
                    have := isClkModeBos_detClkModeBos (L_circ := L_circ) m_prev m_cur; rw [h, isClkModeBos_detBosMode] at this; cases this
                  have hne2 : detClkModeBos (L_circ := L_circ) m_prev m_cur ≠ clkOfBos r x := by
                    rw [hclk_r]; intro h; have := congrArg Fin.val (detClkModeBos_inj h).2; simp [m_prev, m_cur, r_prev] at this; omega
                  have hne3 : detBosMode (L_circ := L_circ) m_prev m_cur ≠ clkOfBos r x := fun h => by
                    have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_detBosMode] at this; cases this
                  have hcof := hclk_false (isClkModeBos_detClkModeBos (L_circ := L_circ) m_prev m_cur) hne2
                  have hm_prev_eq : (⟨m_cur.val - 1, by omega⟩ : Fin n) = m_prev := Fin.ext (by simp [m_prev, m_cur, r_prev]; omega)
                  rw [hm_prev_eq, ← hclk_r] at hupd_f
                  rw [heval_fc r_next _ _ hne1 hne2 hne3 hq_unocc hcof hupd_f, hclk_r]
                  have hw := w3w_eval_det_det V m_prev m_cur hk'_lt
                  dsimp only at hw
                  rw [hm_prev_eq] at hw
                  have hval : n + L_circ + m_cur.val = r.val := by simp [m_cur]; omega
                  rw [hval] at hw
                  exact congrArg (· • _) hw
                rw [hS3c_val, hS3a_val, hfc_fwd, hfa_bwd]
            · -- r = M on detour detClk m_prev m_prev (S3c = 0, S3a = bwd)
              rw [dite_eq_right (by omega), zero_add]
              have hS3c_0 : ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q = 0 := by
                refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q _ => ?_
                by_contra h0
                obtain ⟨_, _, _, hcls⟩ := hfc_nz c_out q h0
                rcases hcls with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, hmain, _⟩ | ⟨_, _, hmain, _⟩ | ⟨k, s, hs, hdet, _⟩
                · omega
                · omega
                · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
                · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
                · rw [hclk_r] at hdet; obtain ⟨rfl, rfl⟩ := detClkModeBos_inj hdet
                  dsimp [m_prev, r_prev, M] at hs hr_ltM; unfold totalStepsBos at hr_ltM; omega
              rw [hS3c_0, zero_add, hS3a_val, hfa_bwd]
          · -- Backward is detClk kd m_prev → detClk kd (m_prev - 1) (S3a annih of detBosMode kd m_prev)
            let s_prev : Fin n := ⟨m_prev.val - 1, by dsimp [m_prev, r_prev]; omega⟩
            let q_prev : Fin N := detBosMode kd m_prev
            have hne1_b : detClkModeBos (L_circ := L_circ) kd s_prev ≠ q_prev := fun h => by
              have := isClkModeBos_detClkModeBos (L_circ := L_circ) kd s_prev; rw [h, isClkModeBos_detBosMode] at this; cases this
            have hne2_b : detClkModeBos (L_circ := L_circ) kd s_prev ≠ detClkModeBos kd m_prev := fun h => by
              have := congrArg Fin.val (detClkModeBos_inj h).2; simp [s_prev] at this; dsimp [m_prev] at this hkd_lt; omega
            have hne3_b : q_prev ≠ detClkModeBos kd m_prev := fun h => by
              have := isClkModeBos_detClkModeBos (L_circ := L_circ) kd m_prev; rw [← h, isClkModeBos_detBosMode] at this; cases this
            have hp_c : encBos V.circ r_prev x (detClkModeBos kd s_prev) = true :=
              (encBos_clk_iff V.circ r_prev x (isClkModeBos_detClkModeBos kd s_prev)).mpr hclk_p.symm
            have hp_r : encBos V.circ r_prev x (detClkModeBos kd m_prev) = false := by
              cases hv : encBos V.circ r_prev x (detClkModeBos kd m_prev); rfl
              exact absurd (((encBos_clk_iff V.circ r_prev x (isClkModeBos_detClkModeBos kd m_prev)).mp hv).trans hclk_p) hne2_b.symm
            obtain ⟨_, hqt_b, hcof_b, hrev_b⟩ := update3_rev_create hne2_b hne1_b hne3_b.symm hp_c hp_r hp_unocc hupd_p
            have hfa_bwd : fa (detClkModeBos kd s_prev) q_prev =
                ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                  (fockBasisVec (encBos V.circ r_prev x)).ofLp := by
              rw [← hclk_r] at hne2_b hne3_b hrev_b
              rw [heval_fa r_prev _ _ hne1_b hne2_b hne3_b hqt_b hcof_b hrev_b, hclk_r, w3w_symm]
              have hw := w3w_eval_det_det V kd m_prev hkd_lt
              dsimp only at hw
              have hval1 : n + L_circ + m_prev.val + 1 = r.val := by simp [m_prev, r_prev]; omega
              have hval2 : M - (n + L_circ + m_prev.val) = M + 1 - r.val := by simp [m_prev, r_prev]; omega
              rw [hval1, hval2] at hw
              exact congrArg (· • _) hw
            have hS3a_val : ∑ c_out : Fin N, ∑ q : Fin N, fa c_out q = fa (detClkModeBos kd s_prev) q_prev := by
              refine sum_pair_eq_single fa (detClkModeBos kd s_prev) q_prev fun c_out q => ?_
              by_cases h0 : fa c_out q = 0
              · exact Or.inr h0
              · obtain ⟨_, _, _, hcls⟩ := hfa_nz c_out q h0
                rcases hcls with ⟨_, hlt, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, hmain, _⟩ | ⟨k, hdet, _⟩ | ⟨k, s, _, hdet, h1, h2, _⟩
                · omega
                · omega
                · omega
                · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
                · rw [hclk_r] at hdet; obtain ⟨rfl, hm⟩ := detClkModeBos_inj hdet
                  have := congrArg Fin.val hm; dsimp [m_prev, r_prev] at this hkd_lt; omega
                · rw [hclk_r] at hdet; obtain ⟨rfl, rfl⟩ := detClkModeBos_inj hdet; exact Or.inl ⟨h1, h2⟩
            by_cases hr_ltM : r.val < M
            · rw [dite_eq_left (Or.inr ⟨hr3_le, hr_ltM⟩)]
              let r_next : Fin (M + 1) := ⟨r.val + 1, by omega⟩
              let m_cur : Fin n := ⟨r.val - (n + L_circ), by omega⟩
              rcases encBos_stage3_succ V.circ hr3_le hr_ltM x with
                ⟨hmain, _⟩ | ⟨hmain, _⟩ | ⟨k', hk'_lt, hdet_r, _, hq_unocc, hupd_f⟩
              · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
              · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
              · rw [hclk_r] at hdet_r; obtain ⟨rfl, _⟩ := detClkModeBos_inj hdet_r
                have hS3c_val : ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q = fc (detClkModeBos kd m_cur) (detBosMode kd m_cur) := by
                  refine sum_pair_eq_single fc (detClkModeBos kd m_cur) (detBosMode kd m_cur) fun c_out q => ?_
                  by_cases h0 : fc c_out q = 0
                  · exact Or.inr h0
                  · obtain ⟨_, _, _, hcls⟩ := hfc_nz c_out q h0
                    rcases hcls with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, hmain, _⟩ | ⟨_, _, hmain, _⟩ | ⟨k, s, hs, hdet, _, h1, h2, _⟩
                    · omega
                    · omega
                    · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
                    · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
                    · rw [hclk_r] at hdet; obtain ⟨rfl, rfl⟩ := detClkModeBos_inj hdet
                      have hs_eq : (⟨m_prev.val + 1, hs⟩ : Fin n) = m_cur := Fin.ext (by simp [m_prev, m_cur, r_prev]; omega)
                      exact Or.inl ⟨by rw [h1, hs_eq], by rw [h2, hs_eq]⟩
                have hfc_fwd : fc (detClkModeBos kd m_cur) (detBosMode kd m_cur) =
                    ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                      (fockBasisVec (encBos V.circ r_next x)).ofLp := by
                  have hne1 : detClkModeBos (L_circ := L_circ) kd m_cur ≠ detBosMode kd m_cur := fun h => by
                    have := isClkModeBos_detClkModeBos (L_circ := L_circ) kd m_cur; rw [h, isClkModeBos_detBosMode] at this; cases this
                  have hne2 : detClkModeBos (L_circ := L_circ) kd m_cur ≠ clkOfBos r x := by
                    rw [hclk_r]; intro h; have := congrArg Fin.val (detClkModeBos_inj h).2; simp [m_prev, m_cur, r_prev] at this; omega
                  have hne3 : detBosMode (L_circ := L_circ) kd m_cur ≠ clkOfBos r x := fun h => by
                    have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_detBosMode] at this; cases this
                  have hcof := hclk_false (isClkModeBos_detClkModeBos (L_circ := L_circ) kd m_cur) hne2
                  have hm_prev_eq : (⟨m_cur.val - 1, by omega⟩ : Fin n) = m_prev := Fin.ext (by simp [m_prev, m_cur, r_prev]; omega)
                  rw [hm_prev_eq, ← hclk_r] at hupd_f
                  rw [heval_fc r_next _ _ hne1 hne2 hne3 hq_unocc hcof hupd_f, hclk_r]
                  have hw := w3w_eval_det_det V kd m_cur hk'_lt
                  dsimp only at hw; rw [hm_prev_eq] at hw
                  have hval : n + L_circ + m_cur.val = r.val := by simp [m_cur]; omega
                  rw [hval] at hw
                  exact congrArg (· • _) hw
                rw [hS3c_val, hS3a_val, hfc_fwd, hfa_bwd]
            · -- r = M on detour detClk kd m_prev (S3c = 0, S3a = bwd)
              rw [dite_eq_right (by omega), zero_add]
              have hS3c_0 : ∑ c_out : Fin N, ∑ q : Fin N, fc c_out q = 0 := by
                refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q _ => ?_
                by_contra h0
                obtain ⟨_, _, _, hcls⟩ := hfc_nz c_out q h0
                rcases hcls with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, hmain, _⟩ | ⟨_, _, hmain, _⟩ | ⟨k, s, hs, hdet, _⟩
                · omega
                · omega
                · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
                · rw [hclk_r] at hmain; exact absurd hmain.symm (mainClkModeBos_ne_detClkModeBos _ _ _)
                · rw [hclk_r] at hdet; obtain ⟨rfl, rfl⟩ := detClkModeBos_inj hdet
                  dsimp [m_prev, r_prev, M] at hs hr_ltM; unfold totalStepsBos at hr_ltM; omega
              rw [hS3c_0, zero_add, hS3a_val, hfa_bwd]

private lemma w4w_conj_symm {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (c_out c_in q1 q2 : Fin (modesBos n L_circ)) :
    w4w C c_in c_out q2 q1 = star (w4w C c_out c_in q1 q2) := by
  have hstar_exp1 : star (Complex.exp (I * (Real.pi / 4 : ℂ))) = Complex.exp (-(I * (Real.pi / 4 : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [map_mul, map_div₀, map_ofNat]
  have hstar_exp2 : star (Complex.exp (-(I * (Real.pi / 4 : ℂ)))) = Complex.exp (I * (Real.pi / 4 : ℂ)) := by
    rw [← hstar_exp1, star_star]
  unfold w4w w4wOp
  simp only [ite_true, Bool.false_eq_true, ite_false, star_add, star_sub, star_mul',
    etaBosC_star, hstar_exp1, hstar_exp2]
  have hsq : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hsq]; ring

private lemma w4w_ne_zero_elim {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {c_out c_in q1 q2 : Fin (modesBos n L_circ)} (hne : w4w V.circ c_out c_in q1 q2 ≠ 0) :
    ∃ α_out α_in α1 α2 : Fin 12,
      etaBos V.circ α_out c_out ≠ 0 ∧ etaBos V.circ α_in c_in ≠ 0 ∧
      etaBos V.circ α1 q1 ≠ 0 ∧ etaBos V.circ α2 q2 ≠ 0 ∧
      (α_out = 4 ∨ α_out = 5) ∧ (α_in = 4 ∨ α_in = 5) ∧ α_out ≠ α_in ∧
      (α1 ≠ 4 ∧ α1 ≠ 5 ∧ α1 ≠ 10 ∧ α1 ≠ 11) ∧
      (α2 ≠ 4 ∧ α2 ≠ 5 ∧ α2 ≠ 10 ∧ α2 ≠ 11) ∧
      ((α1 = 6 ∨ α1 = 7 ∨ α1 = 8 ∨ α1 = 9) ∨ (α2 = 6 ∨ α2 = 7 ∨ α2 = 8 ∨ α2 = 9)) := by
  have hop : ∀ fwd, w4wOp V.circ fwd q1 q2 ≠ 0 →
      ∃ α1 α2 : Fin 12, etaBos V.circ α1 q1 ≠ 0 ∧ etaBos V.circ α2 q2 ≠ 0 ∧
        (α1 ≠ 4 ∧ α1 ≠ 5 ∧ α1 ≠ 10 ∧ α1 ≠ 11) ∧ (α2 ≠ 4 ∧ α2 ≠ 5 ∧ α2 ≠ 10 ∧ α2 ≠ 11) ∧
        ((α1 = 6 ∨ α1 = 7 ∨ α1 = 8 ∨ α1 = 9) ∨ (α2 = 6 ∨ α2 = 7 ∨ α2 = 8 ∨ α2 = 9)) := by
    intro fwd hf
    by_contra hnone; push Not at hnone
    have hz : ∀ a b : Fin 12, (a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 10 ∧ a ≠ 11) → (b ≠ 4 ∧ b ≠ 5 ∧ b ≠ 10 ∧ b ≠ 11) →
        ((a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9) ∨ (b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9)) →
        etaBosC V.circ a q1 * etaBosC V.circ b q2 = 0 := fun a b ha hb hab => by
      by_contra h0
      have h1 : etaBos V.circ a q1 ≠ 0 := fun h => h0 (by simp [etaBosC, h])
      have h2 : etaBos V.circ b q2 ≠ 0 := fun h => h0 (by simp [etaBosC, h])
      have hn := hnone a b h1 h2 ha hb
      rcases hab with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> simp at hn
    apply hf; unfold w4wOp
    rw [hz 6 6 (by decide) (by decide) (by decide), hz 7 7 (by decide) (by decide) (by decide),
        hz 6 7 (by decide) (by decide) (by decide), hz 7 6 (by decide) (by decide) (by decide),
        hz 8 8 (by decide) (by decide) (by decide), hz 9 9 (by decide) (by decide) (by decide),
        hz 8 6 (by decide) (by decide) (by decide), hz 9 7 (by decide) (by decide) (by decide),
        hz 6 8 (by decide) (by decide) (by decide), hz 7 9 (by decide) (by decide) (by decide),
        hz 0 6 (by decide) (by decide) (by decide), hz 1 7 (by decide) (by decide) (by decide),
        hz 6 0 (by decide) (by decide) (by decide), hz 7 1 (by decide) (by decide) (by decide),
        hz 2 8 (by decide) (by decide) (by decide), hz 3 9 (by decide) (by decide) (by decide),
        hz 8 2 (by decide) (by decide) (by decide), hz 9 3 (by decide) (by decide) (by decide)]
    ring
  by_cases h1 : etaBosC V.circ 5 c_out * etaBosC V.circ 4 c_in * w4wOp V.circ true q1 q2 ≠ 0
  · have hc5 : etaBos V.circ 5 c_out ≠ 0 := fun h => h1 (by simp [etaBosC, h])
    have hc4 : etaBos V.circ 4 c_in ≠ 0 := fun h => h1 (by simp [etaBosC, h])
    have hw : w4wOp V.circ true q1 q2 ≠ 0 := fun h => h1 (by simp [h])
    obtain ⟨α1, α2, hq1, hq2, ha1, ha2, hab⟩ := hop true hw
    exact ⟨5, 4, α1, α2, hc5, hc4, hq1, hq2, by decide, by decide, by decide, ha1, ha2, hab⟩
  · push Not at h1
    have h2 : etaBosC V.circ 4 c_out * etaBosC V.circ 5 c_in * w4wOp V.circ false q1 q2 ≠ 0 := by
      intro h0; apply hne; unfold w4w; rw [h1, h0, add_zero]
    have hc4 : etaBos V.circ 4 c_out ≠ 0 := fun h => h2 (by simp [etaBosC, h])
    have hc5 : etaBos V.circ 5 c_in ≠ 0 := fun h => h2 (by simp [etaBosC, h])
    have hw : w4wOp V.circ false q1 q2 ≠ 0 := fun h => h2 (by simp [h])
    obtain ⟨α1, α2, hq1, hq2, ha1, ha2, hab⟩ := hop false hw
    exact ⟨4, 5, α1, α2, hc4, hc5, hq1, hq2, by decide, by decide, by decide, ha1, ha2, hab⟩

private lemma w6w_symm {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (c_out c_in q1 q2 q3 q4 : Fin (modesBos n L_circ)) :
    w6w C c_in c_out q2 q1 q4 q3 = w6w C c_out c_in q1 q2 q3 q4 := by
  unfold w6w; ring

private lemma w6w_ne_zero_elim {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {c_out c_in q1 q2 q3 q4 : Fin (modesBos n L_circ)} (hne : w6w V.circ c_out c_in q1 q2 q3 q4 ≠ 0) :
    ∃ α_out α_in α1 α2 α3 α4 : Fin 12,
      etaBos V.circ α_out c_out ≠ 0 ∧ etaBos V.circ α_in c_in ≠ 0 ∧
      etaBos V.circ α1 q1 ≠ 0 ∧ etaBos V.circ α2 q2 ≠ 0 ∧
      etaBos V.circ α3 q3 ≠ 0 ∧ etaBos V.circ α4 q4 ≠ 0 ∧
      (α_out = 4 ∨ α_out = 5) ∧ (α_in = 4 ∨ α_in = 5) ∧ α_out ≠ α_in ∧
      (((α1 = 0 ∨ α1 = 1) ∧ (α2 = 6 ∨ α2 = 7) ∧ (α3 = 2 ∨ α3 = 3) ∧ (α4 = 8 ∨ α4 = 9)) ∨
       ((α1 = 6 ∨ α1 = 7) ∧ (α2 = 0 ∨ α2 = 1) ∧ (α3 = 8 ∨ α3 = 9) ∧ (α4 = 2 ∨ α4 = 3))) := by
  by_contra hnone; push Not at hnone
  have hz : ∀ co ci a1 a2 a3 a4 : Fin 12,
      (co = 4 ∨ co = 5) → (ci = 4 ∨ ci = 5) → co ≠ ci →
      (((a1 = 0 ∨ a1 = 1) ∧ (a2 = 6 ∨ a2 = 7) ∧ (a3 = 2 ∨ a3 = 3) ∧ (a4 = 8 ∨ a4 = 9)) ∨
       ((a1 = 6 ∨ a1 = 7) ∧ (a2 = 0 ∨ a2 = 1) ∧ (a3 = 8 ∨ a3 = 9) ∧ (a4 = 2 ∨ a4 = 3))) →
      etaBosC V.circ co c_out * etaBosC V.circ ci c_in *
        (etaBosC V.circ a1 q1 * etaBosC V.circ a2 q2 * (etaBosC V.circ a3 q3 * etaBosC V.circ a4 q4)) = 0 := by
    intro co ci a1 a2 a3 a4 hco hci hne' hcz
    by_contra h0
    have e0 : etaBos V.circ co c_out ≠ 0 := fun h => h0 (by simp [etaBosC, h])
    have e1 : etaBos V.circ ci c_in ≠ 0 := fun h => h0 (by simp [etaBosC, h])
    have e2 : etaBos V.circ a1 q1 ≠ 0 := fun h => h0 (by simp [etaBosC, h])
    have e3 : etaBos V.circ a2 q2 ≠ 0 := fun h => h0 (by simp [etaBosC, h])
    have e4 : etaBos V.circ a3 q3 ≠ 0 := fun h => h0 (by simp [etaBosC, h])
    have e5 : etaBos V.circ a4 q4 ≠ 0 := fun h => h0 (by simp [etaBosC, h])
    have hn := hnone co ci a1 a2 a3 a4 e0 e1 e2 e3 e4 e5 hco hci hne'
    rcases hcz with ⟨h1, h2, h3, rfl | rfl⟩ | ⟨h1, h2, h3, rfl | rfl⟩
    · exact (hn.1 h1 h2 h3).1 rfl
    · exact (hn.1 h1 h2 h3).2 rfl
    · exact (hn.2 h1 h2 h3).1 rfl
    · exact (hn.2 h1 h2 h3).2 rfl
  apply hne; unfold w6w
  have h1 := hz 5 4 0 6 2 8 (by decide) (by decide) (by decide) (by decide)
  have h2 := hz 5 4 0 6 3 9 (by decide) (by decide) (by decide) (by decide)
  have h3 := hz 5 4 1 7 2 8 (by decide) (by decide) (by decide) (by decide)
  have h4 := hz 5 4 1 7 3 9 (by decide) (by decide) (by decide) (by decide)
  have h5 := hz 4 5 6 0 8 2 (by decide) (by decide) (by decide) (by decide)
  have h6 := hz 4 5 6 0 9 3 (by decide) (by decide) (by decide) (by decide)
  have h7 := hz 4 5 7 1 8 2 (by decide) (by decide) (by decide) (by decide)
  have h8 := hz 4 5 7 1 9 3 (by decide) (by decide) (by decide) (by decide)
  linear_combination h1 + h2 + h3 - h4 + h5 + h6 + h7 - h8

/-- Helper: evaluate `etaBosC V.circ α (qModeBos j m rail)` directly via `bosBankOrb`. -/
private lemma etaBosC_qModeBos_eq {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (α : Fin 12) (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    etaBosC V.circ α (qModeBos j m rail) =
      if bosBankOrb (V.circ.genBank j m) rail = α then ((qubitEtaBos n L_circ : ℝ) : ℂ) else 0 := by
  have hM_pos : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; have := V.hn_ge; omega
  have hnl : ∀ β : Fin 10, qModeBos (L_circ := L_circ) j m rail ≠ locModeBos β := fun β h => by
    have h1 := qModeBos_lt j m rail; have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [h] at h1; omega
  unfold etaBosC
  rw [etaBos_of_not_loc _ _ hnl, bathEtaBos_qModeBos]
  split_ifs <;> simp

/-- Helper: evaluate the bulk Stage 2 clock product `etaBosC 5 c_out * etaBosC 4 c_in` and its swap. -/
private lemma stage2_clk_eta_eval {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (t : Fin L_circ) :
    let r_step : Fin (totalStepsBos n L_circ) := ⟨n + t.val, by unfold totalStepsBos; have := V.hn_ge; omega⟩
    (t.val % 2 = 0 →
      etaBosC V.circ 5 (mainClkModeBos r_step.succ) * etaBosC V.circ 4 (mainClkModeBos r_step.castSucc) =
        ((clkEtaBos V.circ r_step.succ * clkEtaBos V.circ r_step.castSucc : ℝ) : ℂ) ∧
      etaBosC V.circ 4 (mainClkModeBos r_step.succ) * etaBosC V.circ 5 (mainClkModeBos r_step.castSucc) = 0) ∧
    (t.val % 2 ≠ 0 →
      etaBosC V.circ 4 (mainClkModeBos r_step.succ) * etaBosC V.circ 5 (mainClkModeBos r_step.castSucc) =
        ((clkEtaBos V.circ r_step.succ * clkEtaBos V.circ r_step.castSucc : ℝ) : ℂ) ∧
      etaBosC V.circ 5 (mainClkModeBos r_step.succ) * etaBosC V.circ 4 (mainClkModeBos r_step.castSucc) = 0) := by
  intro r_step
  have hM_pos : 0 < totalStepsBos n L_circ := by unfold totalStepsBos; have := V.hn_ge; omega
  have hnl : ∀ r' : Fin (totalStepsBos n L_circ + 1), ∀ β : Fin 10, mainClkModeBos r' ≠ locModeBos β := fun r' β h => by
    have h1 := (mainClkModeBos_bounds r').2; have h2 := locModeBos_bounds (n := n) (L_circ := L_circ) β; rw [h] at h1; omega
  have h0_pos : 0 < r_step.castSucc.val := by dsimp [r_step]; have := V.hn_ge; omega
  have h0_lt : r_step.castSucc.val < totalStepsBos n L_circ := r_step.isLt
  have h1_pos : 0 < r_step.succ.val := by simp
  have h1_lt : r_step.succ.val < totalStepsBos n L_circ := by dsimp [r_step]; unfold totalStepsBos; have := V.hn_ge; omega
  have hpar : r_step.val % 2 = t.val % 2 := by dsimp [r_step]; have := V.hn_even; omega
  have hch : ∀ r' : Fin (totalStepsBos n L_circ + 1), 0 < r'.val → r'.val < totalStepsBos n L_circ →
      chanBos V.circ (mainClkModeBos r') = if r'.val % 2 = 0 then 4 else 5 := fun r' ha hb => by
    rw [chanBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by omega)]
  constructor
  · intro hev
    have hch0 : chanBos V.circ (mainClkModeBos r_step.castSucc) = 4 := by
      rw [hch _ h0_pos h0_lt, ite_eq_left (by change r_step.val % 2 = 0; omega)]
    have hch1 : chanBos V.circ (mainClkModeBos r_step.succ) = 5 := by
      rw [hch _ h1_pos h1_lt, ite_eq_right (by change (r_step.val + 1) % 2 ≠ 0; omega)]
    have he4_0 : etaBos V.circ 4 (mainClkModeBos r_step.castSucc) = clkEtaBos V.circ r_step.castSucc := by
      rw [etaBos_of_not_loc _ _ (hnl _), bathEtaBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hch0]
    have he5_0 : etaBos V.circ 5 (mainClkModeBos r_step.castSucc) = 0 := etaBos_supp V.circ hM_pos 5 _ (by rw [hch0]; decide)
    have he5_1 : etaBos V.circ 5 (mainClkModeBos r_step.succ) = clkEtaBos V.circ r_step.succ := by
      rw [etaBos_of_not_loc _ _ (hnl _), bathEtaBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hch1]
    have he4_1 : etaBos V.circ 4 (mainClkModeBos r_step.succ) = 0 := etaBos_supp V.circ hM_pos 4 _ (by rw [hch1]; decide)
    exact ⟨by simp [etaBosC, he4_0, he5_1], by simp [etaBosC, he4_1, he5_0]⟩
  · intro hodd
    have hch0 : chanBos V.circ (mainClkModeBos r_step.castSucc) = 5 := by
      rw [hch _ h0_pos h0_lt, ite_eq_right (by change r_step.val % 2 ≠ 0; omega)]
    have hch1 : chanBos V.circ (mainClkModeBos r_step.succ) = 4 := by
      rw [hch _ h1_pos h1_lt, ite_eq_left (by change (r_step.val + 1) % 2 = 0; omega)]
    have he5_0 : etaBos V.circ 5 (mainClkModeBos r_step.castSucc) = clkEtaBos V.circ r_step.castSucc := by
      rw [etaBos_of_not_loc _ _ (hnl _), bathEtaBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hch0]
    have he4_0 : etaBos V.circ 4 (mainClkModeBos r_step.castSucc) = 0 := etaBos_supp V.circ hM_pos 4 _ (by rw [hch0]; decide)
    have he4_1 : etaBos V.circ 4 (mainClkModeBos r_step.succ) = clkEtaBos V.circ r_step.succ := by
      rw [etaBos_of_not_loc _ _ (hnl _), bathEtaBos_mainClkModeBos, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hch1]
    have he5_1 : etaBos V.circ 5 (mainClkModeBos r_step.succ) = 0 := etaBos_supp V.circ hM_pos 5 _ (by rw [hch1]; decide)
    exact ⟨by simp [etaBosC, he5_0, he4_1], by simp [etaBosC, he5_1, he4_0]⟩

/-- Evaluate `w4w` on any forward Stage 2 1-qubit step (`H, T, Xfer`):
    equals `effSc * √((n + t + 1) * (M - (n + t))) * stepGateMat V.circ t (Function.update x a rail1) x`! -/
private lemma w4w_eval_step_fwd {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (t : Fin L_circ) (a : Fin n) (x : Fin n → Bool) (rail1 : Bool)
    (h1q : V.circ.steps t = BankedGate.H a ∨ V.circ.steps t = BankedGate.T a ∨
           ∃ src dst, V.circ.steps t = BankedGate.Xfer a src dst) :
    let r_step : Fin (totalStepsBos n L_circ) := ⟨n + t.val, by unfold totalStepsBos; have := V.hn_ge; omega⟩
    w4w V.circ (mainClkModeBos r_step.succ) (mainClkModeBos r_step.castSucc)
      (qModeBos a (V.circ.genOf t.succ a) rail1) (qModeBos a (V.circ.genOf t.castSucc a) (x a)) =
      ((effKrawtchoukScaleBos V.circ *
        Real.sqrt (((r_step.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r_step.val : ℕ) : ℝ)) : ℝ) : ℂ) *
      stepGateMat V.circ t (Function.update x a rail1) x := by
  intro r_step
  have hprod := clkEtaBos_step_prod V.circ r_step
  have hstep_a : stepAlphaBos V.circ r_step = (qubitEtaBos n L_circ) ^ 2 := by
    unfold stepAlphaBos
    rw [dite_eq_right (by dsimp [r_step]; omega), dite_eq_left (by dsimp [r_step]; omega)]
    have hteq : (⟨r_step.val - n, by dsimp [r_step]; omega⟩ : Fin L_circ) = t := Fin.ext (by simp [r_step])
    rw [hteq]
    rcases h1q with h | h | ⟨src, dst, h⟩ <;> rw [h] <;> rfl
  rw [hstep_a] at hprod
  have hprodC : ((clkEtaBos V.circ r_step.succ * clkEtaBos V.circ r_step.castSucc : ℝ) : ℂ) *
      (((qubitEtaBos n L_circ : ℝ) : ℂ) * ((qubitEtaBos n L_circ : ℝ) : ℂ)) =
      ((effKrawtchoukScaleBos V.circ *
        Real.sqrt (((r_step.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r_step.val : ℕ) : ℝ)) : ℝ) : ℂ) := by
    have : clkEtaBos V.circ r_step.succ * clkEtaBos V.circ r_step.castSucc * (qubitEtaBos n L_circ * qubitEtaBos n L_circ) =
        effKrawtchoukScaleBos V.circ * Real.sqrt (((r_step.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r_step.val : ℕ) : ℝ)) := by
      have hsq : qubitEtaBos n L_circ * qubitEtaBos n L_circ = (qubitEtaBos n L_circ) ^ 2 := (sq _).symm
      rw [hsq]; linarith
    exact_mod_cast this
  have hclk := stage2_clk_eta_eval V t
  dsimp only [r_step] at hprodC
  have hval := V.circ.hvalid t
  have hbk1 := V.circ.hbank_step t a
  have hgb0 := V.circ.hgenBank_eq t.castSucc a
  have hgb1 := V.circ.hgenBank_eq t.succ a
  unfold w4w stepGateMat
  by_cases hev : t.val % 2 = 0
  · obtain ⟨hc1, hc0⟩ := hclk.1 hev
    rw [hc1, hc0, zero_mul, add_zero]
    have hbeq : (t.val % 2 == 0) = true := by simp [hev]
    rw [hbeq] at hval hbk1 ⊢
    rcases h1q with hstep | hstep | ⟨src, dst, hstep⟩
    · rw [hstep] at hval hbk1 ⊢
      have hb0 : V.circ.bankOf t.castSucc a = QBank.A := hval
      have hb1 : V.circ.bankOf t.succ a = QBank.A := by rw [hbk1, hb0]; simp [BankedGate.nextBank]
      unfold w4wOp bankedGateMat
      simp only [etaBosC_qModeBos_eq, hgb0, hgb1, hb0, hb1, Matrix.of_apply, Function.update_self]
      have hother : ∀ q, q ≠ a → Function.update x a rail1 q = x q := fun q hq => Function.update_of_ne hq _ _
      rw [ite_eq_left hother]
      cases rail1 <;> cases hxa : x a <;>
        simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, Bool.false_eq_true, and_self, and_false, false_and,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, mul_neg, neg_mul, one_mul] <;>
        (rw [← hprodC]; ring)
    · rw [hstep] at hval hbk1 ⊢
      have hb0 : V.circ.bankOf t.castSucc a = QBank.B := hval
      have hb1 : V.circ.bankOf t.succ a = QBank.B := by rw [hbk1, hb0]; simp [BankedGate.nextBank]
      unfold w4wOp bankedGateMat
      simp only [etaBosC_qModeBos_eq, hgb0, hgb1, hb0, hb1, ite_true, Matrix.diagonal_apply]
      cases rail1 <;> cases hxa : x a
      · have hupd : Function.update x a false = x := Function.update_eq_self_iff.mpr hxa.symm
        rw [hupd, ite_eq_left rfl, ite_eq_left hxa]
        simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
        rw [← hprodC]
      · have hne : Function.update x a false ≠ x := fun h => by have := congrFun h a; simp [hxa] at this
        rw [ite_eq_right hne]
        simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
      · have hne : Function.update x a true ≠ x := fun h => by have := congrFun h a; simp [hxa] at this
        rw [ite_eq_right hne]
        simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
      · have hupd : Function.update x a true = x := Function.update_eq_self_iff.mpr hxa.symm
        rw [hupd]
        simp only [bosBankOrb, Fin.reduceEq, hxa, ite_true, ite_false, Bool.true_eq_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
        rw [← hprodC]; ring
    · rw [hstep] at hval hbk1 ⊢
      obtain ⟨hb0, hvx⟩ := hval
      have hb1 : V.circ.bankOf t.succ a = dst := by rw [hbk1]; simp [BankedGate.nextBank]
      unfold w4wOp bankedGateMat
      simp only [etaBosC_qModeBos_eq, hgb0, hgb1, hb0, hb1, Matrix.one_apply]
      cases src <;> cases dst <;> simp [validXfer] at hvx <;>
        cases rail1 <;> cases hxa : x a
      all_goals
        first
        | (have hupd : Function.update x a false = x := Function.update_eq_self_iff.mpr hxa.symm
           rw [hupd, ite_eq_left rfl]
           simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, mul_one]
           rw [← hprodC])
        | (have hupd : Function.update x a true = x := Function.update_eq_self_iff.mpr hxa.symm
           rw [hupd, ite_eq_left rfl]
           simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, mul_one]
           rw [← hprodC])
        | (have hne : Function.update x a false ≠ x := fun h => by have := congrFun h a; simp [hxa] at this
           rw [ite_eq_right hne]
           simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self])
        | (have hne : Function.update x a true ≠ x := fun h => by have := congrFun h a; simp [hxa] at this
           rw [ite_eq_right hne]
           simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self])
  · obtain ⟨hc1, hc0⟩ := hclk.2 hev
    rw [hc0, zero_mul, zero_add, hc1]
    have hbeq : (t.val % 2 == 0) = false := by simp [hev]
    rw [hbeq] at hval hbk1 ⊢
    rcases h1q with hstep | hstep | ⟨src, dst, hstep⟩
    · rw [hstep] at hval hbk1 ⊢
      have hb0 : V.circ.bankOf t.castSucc a = QBank.A := hval
      have hb1 : V.circ.bankOf t.succ a = QBank.A := by rw [hbk1, hb0]; simp [BankedGate.nextBank]
      unfold w4wOp bankedGateMat
      simp only [etaBosC_qModeBos_eq, hgb0, hgb1, hb0, hb1, Matrix.of_apply, Function.update_self]
      have hother : ∀ q, q ≠ a → Function.update x a rail1 q = x q := fun q hq => Function.update_of_ne hq _ _
      rw [ite_eq_left hother]
      cases rail1 <;> cases hxa : x a <;>
        simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, Bool.false_eq_true, and_self, and_false, false_and,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, mul_neg, neg_mul, one_mul] <;>
        (rw [← hprodC]; ring)
    · rw [hstep] at hval hbk1 ⊢
      have hb0 : V.circ.bankOf t.castSucc a = QBank.B := hval
      have hb1 : V.circ.bankOf t.succ a = QBank.B := by rw [hbk1, hb0]; simp [BankedGate.nextBank]
      unfold w4wOp bankedGateMat
      simp only [etaBosC_qModeBos_eq, hgb0, hgb1, hb0, hb1, Bool.false_eq_true, ite_false, Matrix.diagonal_apply]
      cases rail1 <;> cases hxa : x a
      · have hupd : Function.update x a false = x := Function.update_eq_self_iff.mpr hxa.symm
        rw [hupd, ite_eq_left rfl, ite_eq_left hxa]
        simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
        rw [← hprodC]
      · have hne : Function.update x a false ≠ x := fun h => by have := congrFun h a; simp [hxa] at this
        rw [ite_eq_right hne]
        simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
      · have hne : Function.update x a true ≠ x := fun h => by have := congrFun h a; simp [hxa] at this
        rw [ite_eq_right hne]
        simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
      · have hupd : Function.update x a true = x := Function.update_eq_self_iff.mpr hxa.symm
        rw [hupd]
        simp only [bosBankOrb, Fin.reduceEq, hxa, ite_true, ite_false, Bool.true_eq_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
        rw [← hprodC]; ring
    · rw [hstep] at hval hbk1 ⊢
      obtain ⟨hb0, hvx⟩ := hval
      have hb1 : V.circ.bankOf t.succ a = dst := by rw [hbk1]; simp [BankedGate.nextBank]
      unfold w4wOp bankedGateMat
      simp only [etaBosC_qModeBos_eq, hgb0, hgb1, hb0, hb1, Matrix.one_apply]
      cases src <;> cases dst <;> simp [validXfer] at hvx <;>
        cases rail1 <;> cases hxa : x a
      all_goals
        first
        | (have hupd : Function.update x a false = x := Function.update_eq_self_iff.mpr hxa.symm
           rw [hupd, ite_eq_left rfl]
           simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, mul_one]
           rw [← hprodC])
        | (have hupd : Function.update x a true = x := Function.update_eq_self_iff.mpr hxa.symm
           rw [hupd, ite_eq_left rfl]
           simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, mul_one]
           rw [← hprodC])
        | (have hne : Function.update x a false ≠ x := fun h => by have := congrFun h a; simp [hxa] at this
           rw [ite_eq_right hne]
           simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self])
        | (have hne : Function.update x a true ≠ x := fun h => by have := congrFun h a; simp [hxa] at this
           rw [ite_eq_right hne]
           simp only [bosBankOrb, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self])

/-- Evaluate `w6w` on any forward Stage 2 `CZ a b` step. -/
private lemma w6w_eval_step_fwd {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (t : Fin L_circ) (a b : Fin n) (hab : a ≠ b) (x : Fin n → Bool) (rail1 rail3 : Bool)
    (hcz : V.circ.steps t = BankedGate.CZ a b hab) :
    let r_step : Fin (totalStepsBos n L_circ) := ⟨n + t.val, by unfold totalStepsBos; have := V.hn_ge; omega⟩
    w6w V.circ (mainClkModeBos r_step.succ) (mainClkModeBos r_step.castSucc)
      (qModeBos a (V.circ.genOf t.succ a) rail1) (qModeBos a (V.circ.genOf t.castSucc a) (x a))
      (qModeBos b (V.circ.genOf t.succ b) rail3) (qModeBos b (V.circ.genOf t.castSucc b) (x b)) =
      if rail1 = x a ∧ rail3 = x b then
        ((effKrawtchoukScaleBos V.circ *
          Real.sqrt (((r_step.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r_step.val : ℕ) : ℝ)) : ℝ) : ℂ) *
        stepGateMat V.circ t x x
      else 0 := by
  intro r_step
  have hprod := clkEtaBos_step_prod V.circ r_step
  have hstep_a : stepAlphaBos V.circ r_step = (qubitEtaBos n L_circ) ^ 4 := by
    unfold stepAlphaBos
    rw [dite_eq_right (by dsimp [r_step]; omega), dite_eq_left (by dsimp [r_step]; omega)]
    have hteq : (⟨r_step.val - n, by dsimp [r_step]; omega⟩ : Fin L_circ) = t := Fin.ext (by simp [r_step])
    rw [hteq, hcz]; rfl
  rw [hstep_a] at hprod
  have hprodC : ((clkEtaBos V.circ r_step.succ * clkEtaBos V.circ r_step.castSucc : ℝ) : ℂ) *
      ((((qubitEtaBos n L_circ : ℝ) : ℂ) * ((qubitEtaBos n L_circ : ℝ) : ℂ)) *
       (((qubitEtaBos n L_circ : ℝ) : ℂ) * ((qubitEtaBos n L_circ : ℝ) : ℂ))) =
      ((effKrawtchoukScaleBos V.circ *
        Real.sqrt (((r_step.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r_step.val : ℕ) : ℝ)) : ℝ) : ℂ) := by
    have : clkEtaBos V.circ r_step.succ * clkEtaBos V.circ r_step.castSucc *
        ((qubitEtaBos n L_circ * qubitEtaBos n L_circ) * (qubitEtaBos n L_circ * qubitEtaBos n L_circ)) =
        effKrawtchoukScaleBos V.circ * Real.sqrt (((r_step.val + 1 : ℕ) : ℝ) * ((totalStepsBos n L_circ - r_step.val : ℕ) : ℝ)) := by
      have h4 : (qubitEtaBos n L_circ * qubitEtaBos n L_circ) * (qubitEtaBos n L_circ * qubitEtaBos n L_circ) =
          (qubitEtaBos n L_circ) ^ 4 := by ring
      rw [h4]; linarith
    exact_mod_cast this
  have hclk := stage2_clk_eta_eval V t
  dsimp only [r_step] at hprodC
  have hval := V.circ.hvalid t
  have hbka := V.circ.hbank_step t a
  have hbkb := V.circ.hbank_step t b
  have hgba0 := V.circ.hgenBank_eq t.castSucc a
  have hgba1 := V.circ.hgenBank_eq t.succ a
  have hgbb0 := V.circ.hgenBank_eq t.castSucc b
  have hgbb1 := V.circ.hgenBank_eq t.succ b
  unfold w6w stepGateMat
  rw [hcz] at hval hbka hbkb ⊢
  by_cases hev : t.val % 2 = 0
  · obtain ⟨hc1, hc0⟩ := hclk.1 hev
    rw [hc1, hc0, zero_mul, add_zero]
    have hbeq : (t.val % 2 == 0) = true := by simp [hev]
    rw [hbeq] at hval hbka hbkb ⊢
    obtain ⟨hba0, hbb0⟩ := hval
    have hba1 : V.circ.bankOf t.succ a = QBank.C := by rw [hbka]; simp [BankedGate.nextBank]
    have hbb1 : V.circ.bankOf t.succ b = QBank.D := by rw [hbkb]; simp [BankedGate.nextBank, hab.symm]
    unfold bankedGateMat
    dsimp only [r_step]
    simp only [etaBosC_qModeBos_eq, hgba0, hgba1, hgbb0, hgbb1, hba0, hba1, hbb0, hbb1, Matrix.diagonal_apply, ite_true]
    cases rail1 <;> cases hxa : x a <;> cases rail3 <;> cases hxb : x b <;>
      simp only [bosBankOrb, Fin.reduceEq, eq_self_iff_true, true_and, and_true, ite_true, ite_false,
        Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self,
        mul_one, mul_neg, neg_mul, one_mul] <;>
      first | rfl | linear_combination hprodC | linear_combination -hprodC
  · obtain ⟨hc1, hc0⟩ := hclk.2 hev
    rw [hc0, zero_mul, zero_add, hc1]
    have hbeq : (t.val % 2 == 0) = false := by simp [hev]
    rw [hbeq] at hval hbka hbkb ⊢
    obtain ⟨hba0, hbb0⟩ := hval
    have hba1 : V.circ.bankOf t.succ a = QBank.A := by rw [hbka]; simp [BankedGate.nextBank]
    have hbb1 : V.circ.bankOf t.succ b = QBank.B := by rw [hbkb]; simp [BankedGate.nextBank, hab.symm]
    unfold bankedGateMat
    dsimp only [r_step]
    simp only [etaBosC_qModeBos_eq, hgba0, hgba1, hgbb0, hgbb1, hba0, hba1, hbb0, hbb1, Matrix.diagonal_apply, ite_true]
    cases rail1 <;> cases hxa : x a <;> cases rail3 <;> cases hxb : x b <;>
      simp only [bosBankOrb, Fin.reduceEq, eq_self_iff_true, true_and, and_true, ite_true, ite_false,
        Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self,
        mul_one, mul_neg, neg_mul, one_mul] <;>
      first | rfl | linear_combination hprodC | linear_combination -hprodC

private lemma update4_rev {N : ℕ} {c c' : Fin N → Bool} {ci co q2 q1 : Fin N}
    (h1 : co ≠ ci) (h2 : q1 ≠ q2) (h3 : co ≠ q1) (h4 : co ≠ q2) (h5 : ci ≠ q1) (h6 : ci ≠ q2)
    (hci : c ci = true) (hco : c co = false) (hq2 : c q2 = true) (hq1 : c q1 = false)
    (hupd : c' = Function.update (Function.update (Function.update (Function.update c ci false) co true) q2 false) q1 true) :
    c' co = true ∧ c' ci = false ∧ c' q1 = true ∧ c' q2 = false ∧
    c = Function.update (Function.update (Function.update (Function.update c' co false) ci true) q1 false) q2 true := by
  refine ⟨by rw [hupd]; simp [h3, h4], by rw [hupd]; simp [h5, h6, h1.symm],
          by rw [hupd]; simp, by rw [hupd]; simp [h2.symm], ?_⟩
  funext p; rw [hupd]; simp only [Function.update_apply]; split_ifs <;> simp_all

private lemma update6_rev {N : ℕ} {c c' : Fin N → Bool} {ci co q2 q4 q1 q3 : Fin N}
    (hc : co ≠ ci) (hq12 : q1 ≠ q2) (hq34 : q3 ≠ q4)
    (h13 : q1 ≠ q3) (h14 : q1 ≠ q4) (h23 : q2 ≠ q3) (h24 : q2 ≠ q4)
    (hc1 : co ≠ q1) (hc2 : co ≠ q2) (hc3 : co ≠ q3) (hc4 : co ≠ q4)
    (hd1 : ci ≠ q1) (hd2 : ci ≠ q2) (hd3 : ci ≠ q3) (hd4 : ci ≠ q4)
    (hci : c ci = true) (hco : c co = false) (hq2 : c q2 = true) (hq1 : c q1 = false)
    (hq4 : c q4 = true) (hq3 : c q3 = false)
    (hupd : c' = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update c ci false) co true) q2 false) q4 false) q1 true) q3 true) :
    c' co = true ∧ c' ci = false ∧ c' q1 = true ∧ c' q2 = false ∧ c' q3 = true ∧ c' q4 = false ∧
    c = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update c' co false) ci true) q1 false) q3 false) q2 true) q4 true := by
  refine ⟨by rw [hupd]; simp [hc3, hc1, hc4, hc2],
          by rw [hupd]; simp [hd3, hd1, hd4, hd2, hc.symm],
          by rw [hupd]; simp [h13],
          by rw [hupd]; simp [h23, hq12.symm, h24],
          by rw [hupd]; simp,
          by rw [hupd]; simp [hq34.symm, h14.symm], ?_⟩
  funext p; rw [hupd]; simp only [Function.update_apply]; split_ifs <;> simp_all

private lemma energy_eq_of_update4 {N : ℕ} (ε : Fin N → ℝ)
    {c c' : Fin N → Bool} {ci co q2 q1 : Fin N}
    (h1 : co ≠ ci) (h2 : q1 ≠ q2) (h3 : co ≠ q1) (h4 : co ≠ q2) (h5 : ci ≠ q1) (h6 : ci ≠ q2)
    (hci : c ci = true) (hco : c co = false) (hq2 : c q2 = true) (hq1 : c q1 = false)
    (hupd : c' = Function.update (Function.update (Function.update (Function.update c ci false) co true) q2 false) q1 true)
    (hE : (∑ p : Fin N, if c' p then ε p else 0) = (∑ p : Fin N, if c p then ε p else 0)) :
    (ε co - ε ci) + (ε q1 - ε q2) = 0 := by
  have hdiff : (∑ p : Fin N, ((if c' p then ε p else 0) - (if c p then ε p else 0))) =
      (ε co - ε ci) + (ε q1 - ε q2) := by
    have hsub : ∀ p : Fin N, p ∉ ({ci, co, q2, q1} : Finset (Fin N)) →
        (if c' p then ε p else 0) - (if c p then ε p else 0) = 0 := fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rw [hupd, Function.update_of_ne hp.2.2.2, Function.update_of_ne hp.2.2.1,
          Function.update_of_ne hp.2.1, Function.update_of_ne hp.1, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ ({ci, co, q2, q1} : Finset (Fin N))) (fun p _ hp => hsub p hp)]
    rw [Finset.sum_insert (by simp [h1.symm, h6, h5]),
        Finset.sum_insert (by simp [h4, h3]),
        Finset.sum_insert (by simp [h2.symm]), Finset.sum_singleton]
    rw [hupd]; simp [hci, hco, hq2, hq1, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]; ring
  rw [Finset.sum_sub_distrib, hE, sub_self] at hdiff
  exact hdiff.symm

private lemma energy_eq_of_update6 {N : ℕ} (ε : Fin N → ℝ)
    {c c' : Fin N → Bool} {ci co q2 q4 q1 q3 : Fin N}
    (hc : co ≠ ci) (hq12 : q1 ≠ q2) (hq34 : q3 ≠ q4)
    (h13 : q1 ≠ q3) (h14 : q1 ≠ q4) (h23 : q2 ≠ q3) (h24 : q2 ≠ q4)
    (hc1 : co ≠ q1) (hc2 : co ≠ q2) (hc3 : co ≠ q3) (hc4 : co ≠ q4)
    (hd1 : ci ≠ q1) (hd2 : ci ≠ q2) (hd3 : ci ≠ q3) (hd4 : ci ≠ q4)
    (hci : c ci = true) (hco : c co = false) (hq2 : c q2 = true) (hq1 : c q1 = false)
    (hq4 : c q4 = true) (hq3 : c q3 = false)
    (hupd : c' = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update c ci false) co true) q2 false) q4 false) q1 true) q3 true)
    (hE : (∑ p : Fin N, if c' p then ε p else 0) = (∑ p : Fin N, if c p then ε p else 0)) :
    (ε co - ε ci) + ((ε q1 - ε q2) + (ε q3 - ε q4)) = 0 := by
  have hdiff : (∑ p : Fin N, ((if c' p then ε p else 0) - (if c p then ε p else 0))) =
      (ε co - ε ci) + ((ε q1 - ε q2) + (ε q3 - ε q4)) := by
    have hsub : ∀ p : Fin N, p ∉ ({ci, co, q2, q4, q1, q3} : Finset (Fin N)) →
        (if c' p then ε p else 0) - (if c p then ε p else 0) = 0 := fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rw [hupd, Function.update_of_ne hp.2.2.2.2.2, Function.update_of_ne hp.2.2.2.2.1,
          Function.update_of_ne hp.2.2.2.1, Function.update_of_ne hp.2.2.1,
          Function.update_of_ne hp.2.1, Function.update_of_ne hp.1, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ ({ci, co, q2, q4, q1, q3} : Finset (Fin N))) (fun p _ hp => hsub p hp)]
    rw [Finset.sum_insert (by simp [hc.symm, hd2, hd4, hd1, hd3]),
        Finset.sum_insert (by simp [hc2, hc4, hc1, hc3]),
        Finset.sum_insert (by simp [h24, hq12.symm, h23]),
        Finset.sum_insert (by simp [h14.symm, hq34.symm]),
        Finset.sum_insert (by simp [h13]), Finset.sum_singleton]
    rw [hupd]; simp [hci, hco, hq2, hq1, hq4, hq3, hc, hq12, hq34, h13, h14, h23, h24,
      hc1, hc2, hc3, hc4, hd1, hd2, hd3, hd4, hc.symm, hq12.symm, hq34.symm, h13.symm, h14.symm, h23.symm, h24.symm,
      hc1.symm, hc2.symm, hc3.symm, hc4.symm, hd1.symm, hd2.symm, hd3.symm, hd4.symm]; ring
  rw [Finset.sum_sub_distrib, hE, sub_self] at hdiff
  exact hdiff.symm

private lemma sum_eq_bool_update {n : ℕ} {M : Type*} [AddCommMonoid M]
    (a : Fin n) (x : Fin n → Bool) (f : (Fin n → Bool) → M)
    (hother : ∀ y : Fin n → Bool, (∃ q : Fin n, q ≠ a ∧ y q ≠ x q) → f y = 0) :
    ∑ y : Fin n → Bool, f y = f (Function.update x a false) + f (Function.update x a true) := by
  have hne : Function.update x a false ≠ Function.update x a true := fun h => by
    have := congrFun h a; simp at this
  rw [← Finset.sum_pair (f := f) hne]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  apply hother y
  by_contra hall; push Not at hall
  cases hya : y a
  · apply hy.1; funext q
    by_cases hqa : q = a
    · subst hqa; simp [hya]
    · simp [Function.update_of_ne hqa, hall q hqa]
  · apply hy.2; funext q
    by_cases hqa : q = a
    · subst hqa; simp [hya]
    · simp [Function.update_of_ne hqa, hall q hqa]

private lemma stepGateMat_oneQubit_eq_zero_of_ne {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (t : Fin L_circ) (a : Fin n)
    (h1q : C.steps t = BankedGate.H a ∨ C.steps t = BankedGate.T a ∨
           ∃ src dst, C.steps t = BankedGate.Xfer a src dst)
    {y x : Fin n → Bool} (hne : ∃ q : Fin n, q ≠ a ∧ y q ≠ x q) :
    stepGateMat C t y x = 0 := by
  obtain ⟨q, hqa, hyq⟩ := hne
  have hyx : y ≠ x := fun h => hyq (by rw [h])
  unfold stepGateMat bankedGateMat
  rcases h1q with h | h | ⟨src, dst, h⟩ <;> rw [h]
  · simp only [Matrix.of_apply]; rw [ite_eq_right (fun hall => hyq (hall q hqa))]
  · simp [Matrix.diagonal_apply, hyx]
  · simp [Matrix.one_apply, hyx]

private lemma stepGateMat_CZ_eq_zero_of_ne {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (t : Fin L_circ) (a b : Fin n) (hab : a ≠ b) (hcz : C.steps t = BankedGate.CZ a b hab)
    {y x : Fin n → Bool} (hyx : y ≠ x) :
    stepGateMat C t y x = 0 := by
  unfold stepGateMat bankedGateMat; rw [hcz]; simp [Matrix.diagonal_apply, hyx]

private lemma stepGateMat_CZ_diag_star {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (t : Fin L_circ) (a b : Fin n) (hab : a ≠ b) (hcz : C.steps t = BankedGate.CZ a b hab)
    (x : Fin n → Bool) :
    (stepGateMat C t)ᴴ x x = stepGateMat C t x x := by
  unfold stepGateMat bankedGateMat; rw [hcz]
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
  split_ifs <;> simp

private lemma bosBankOrb_ne_cz_pair (b : QBank) (r1 r2 : Bool) {α1 α2 : Fin 12}
    (h1 : bosBankOrb b r1 = α1) (h2 : bosBankOrb b r2 = α2)
    (hpair : ((α1 = 0 ∨ α1 = 1) ∧ (α2 = 6 ∨ α2 = 7)) ∨ ((α1 = 6 ∨ α1 = 7) ∧ (α2 = 0 ∨ α2 = 1)) ∨
             ((α1 = 2 ∨ α1 = 3) ∧ (α2 = 8 ∨ α2 = 9)) ∨ ((α1 = 8 ∨ α1 = 9) ∧ (α2 = 2 ∨ α2 = 3))) : False := by
  cases b <;> cases r1 <;> cases r2 <;> simp [bosBankOrb] at h1 h2 <;> subst h1 <;> subst h2 <;> simp at hpair

set_option maxHeartbeats 1600000 in
/-- **Exact Combined 4-Wave + 6-Wave Resonant Action (`S4 + S6`) on `|encBos V.circ r x⟩`**:
    Vanishes outside Stage 2, and inside Stage 2 (`n ≤ r ≤ n + L_circ`) executes the exact
    forward unitary `stepGateMat V.circ (r - n)` and backward adjoint `(stepGateMat V.circ (r - n - 1))ᴴ`
    weighted by the exact Krawtchouk hopping amplitudes! -/
private lemma resPart_S4_S6_mulVec_encBos {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (k : Fin (modesBos n L_circ) → ℕ) (E_tot : ℕ)
    (hk_sep : ∀ c q1 q2 q3 : Fin (modesBos n L_circ), isClkModeBos c = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false → isClkModeBos q3 = false →
      k q1 + k q2 + k q3 < k c)
    (hk_4w : ∀ c_out c_in q1 q2 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      (((k c_out : ℤ) - k c_in) + ((k q1 : ℤ) - k q2) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i))
    (hk_6w : ∀ c_out c_in q1 q2 q3 q4 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      isClkModeBos q3 = false → isClkModeBos q4 = false →
      (((k c_out : ℤ) - k c_in) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          (modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) +
          (modeLinFormBos V.circ q3 i - modeLinFormBos V.circ q4 i)))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (hE_const : ∀ r' x', fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encBos V.circ r' x') = (E_tot : ℝ) * Δ_det)
    (r : Fin (totalStepsBos n L_circ + 1)) (x : Fin n → Bool) :
    let N := modesBos n L_circ
    let M := totalStepsBos n L_circ
    let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
    let S4 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      ∑ c_out : Fin N, ∑ c_in : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N,
        if (ε c_out - ε c_in) + (ε q1 - ε q2) = 0 then
          w4w V.circ c_out c_in q1 q2 •
            (((bosonAnnih c_out)ᴴ * bosonAnnih c_in) * ((bosonAnnih q1)ᴴ * bosonAnnih q2))
        else 0
    let S6 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      ∑ c_out : Fin N, ∑ c_in : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N,
        if (ε c_out - ε c_in) + ((ε q1 - ε q2) + (ε q3 - ε q4)) = 0 then
          w6w V.circ c_out c_in q1 q2 q3 q4 •
            (((bosonAnnih c_out)ᴴ * bosonAnnih c_in) *
              (((bosonAnnih q1)ᴴ * bosonAnnih q2) * ((bosonAnnih q3)ᴴ * bosonAnnih q4)))
        else 0
    S4 *ᵥ (fockBasisVec (encBos V.circ r x)).ofLp + S6 *ᵥ (fockBasisVec (encBos V.circ r x)).ofLp =
      (if hfwd : n ≤ r.val ∧ r.val < n + L_circ then
        ((effKrawtchoukScaleBos V.circ *
          Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
          ∑ y : Fin n → Bool,
            stepGateMat V.circ ⟨r.val - n, by omega⟩ y x •
              (fockBasisVec (encBos V.circ ⟨r.val + 1, by unfold totalStepsBos; omega⟩ y)).ofLp
       else 0) +
      (if hbwd : n < r.val ∧ r.val ≤ n + L_circ then
        ((effKrawtchoukScaleBos V.circ *
          Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
          ∑ y : Fin n → Bool,
            (stepGateMat V.circ ⟨r.val - n - 1, by omega⟩)ᴴ y x •
              (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ y)).ofLp
       else 0) := by
  intro N M ε S4 S6
  have hM_def : M = 2 * n + L_circ := rfl
  have hM_pos : 0 < M := by have := V.hn_ge; omega
  have hΔ_ne : Δ_det ≠ 0 := ne_of_gt hΔ
  have hE_enc : ∀ r' x', (∑ p : Fin N, if encBos V.circ r' x' p then ε p else 0) = (E_tot : ℝ) * Δ_det :=
    fun r' x' => hE_const r' x'
  -- Fix c_in = clkOfBos r x in both S4 and S6!
  let f4 : Fin N → Fin N → Fin N → ((Fin N → Bool) → ℂ) := fun c_out q1 q2 =>
    if (ε c_out - ε (clkOfBos r x)) + (ε q1 - ε q2) = 0 then
      w4w V.circ c_out (clkOfBos r x) q1 q2 •
        ((((bosonAnnih c_out)ᴴ * bosonAnnih (clkOfBos r x)) * ((bosonAnnih q1)ᴴ * bosonAnnih q2)) *ᵥ
          (fockBasisVec (encBos V.circ r x)).ofLp)
    else 0
  let f6 : Fin N → Fin N → Fin N → Fin N → Fin N → ((Fin N → Bool) → ℂ) := fun c_out q1 q2 q3 q4 =>
    if (ε c_out - ε (clkOfBos r x)) + ((ε q1 - ε q2) + (ε q3 - ε q4)) = 0 then
      w6w V.circ c_out (clkOfBos r x) q1 q2 q3 q4 •
        ((((bosonAnnih c_out)ᴴ * bosonAnnih (clkOfBos r x)) *
          (((bosonAnnih q1)ᴴ * bosonAnnih q2) * ((bosonAnnih q3)ᴴ * bosonAnnih q4))) *ᵥ
          (fockBasisVec (encBos V.circ r x)).ofLp)
    else 0
  have hS4_eq : S4 *ᵥ (fockBasisVec (encBos V.circ r x)).ofLp =
      ∑ c_out : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N, f4 c_out q1 q2 := by
    dsimp only [S4]; simp only [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun c_out _ => ?_
    rw [Finset.sum_eq_single (clkOfBos r x)]
    · refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ => ?_
      dsimp only [f4]; split_ifs <;> simp [Matrix.smul_mulVec]
    · intro c_in _ hci
      refine Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun q2 _ => ?_
      split_ifs with hres
      · by_cases hw : w4w V.circ c_out c_in q1 q2 = 0
        · simp [hw]
        · obtain ⟨α_out, α_in, α1, α2, hη_out, hη_in, hη1, hη2, hα_out, hα_in, hα_ne, hα1, hα2, _⟩ :=
            w4w_ne_zero_elim V hw
          have hfalse : encBos V.circ r x c_in = false := by
            rcases isClkModeBos_of_etaBos_clk V (by rcases hα_in with rfl | rfl <;> simp) hη_in with hclk | ⟨β, rfl⟩
            · cases hv : encBos V.circ r x c_in; rfl; exact absurd ((encBos_clk_iff V.circ r x hclk).mp hv) hci
            · exact encBos_loc_false V.circ r x β
          have hch_in : chanBos V.circ c_in = α_in := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_in
          have hch_1 : chanBos V.circ q1 = α1 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη1
          have hch_2 : chanBos V.circ q2 = α2 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη2
          have hne_i1 : c_in ≠ q1 := fun h => by rw [h, hch_1] at hch_in; rcases hα_in with rfl | rfl; exact hα1.1 hch_in; exact hα1.2.1 hch_in
          have hne_i2 : c_in ≠ q2 := fun h => by rw [h, hch_2] at hch_in; rcases hα_in with rfl | rfl; exact hα2.1 hch_in; exact hα2.2.1 hch_in
          rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, bosonHop_mulVec_basis q1 q2]
          split_ifs
          · rw [bosonHop_mulVec_basis c_out c_in, Function.update_of_ne hne_i1, Function.update_of_ne hne_i2,
                ite_eq_right (by simp [hfalse]), smul_zero]
          · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS6_eq : S6 *ᵥ (fockBasisVec (encBos V.circ r x)).ofLp =
      ∑ c_out : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N, f6 c_out q1 q2 q3 q4 := by
    dsimp only [S6]; simp only [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun c_out _ => ?_
    rw [Finset.sum_eq_single (clkOfBos r x)]
    · refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ =>
        Finset.sum_congr rfl fun q3 _ => Finset.sum_congr rfl fun q4 _ => ?_
      dsimp only [f6]; split_ifs <;> simp [Matrix.smul_mulVec]
    · intro c_in _ hci
      refine Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun q2 _ =>
        Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun q4 _ => ?_
      split_ifs with hres
      · by_cases hw : w6w V.circ c_out c_in q1 q2 q3 q4 = 0
        · simp [hw]
        · obtain ⟨α_out, α_in, α1, α2, α3, α4, hη_out, hη_in, hη1, hη2, hη3, hη4, hα_out, hα_in, hα_ne, hcz⟩ :=
            w6w_ne_zero_elim V hw
          have hfalse : encBos V.circ r x c_in = false := by
            rcases isClkModeBos_of_etaBos_clk V (by rcases hα_in with rfl | rfl <;> simp) hη_in with hclk | ⟨β, rfl⟩
            · cases hv : encBos V.circ r x c_in; rfl; exact absurd ((encBos_clk_iff V.circ r x hclk).mp hv) hci
            · exact encBos_loc_false V.circ r x β
          have hch_in : chanBos V.circ c_in = α_in := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_in
          have hne_iq : ∀ q α, etaBos V.circ α q ≠ 0 → α ≠ 4 → α ≠ 5 → c_in ≠ q := fun q α hη h4 h5 heq => by
            have hch_q := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη
            rw [heq, hch_q] at hch_in; rcases hα_in with rfl | rfl; exact h4 hch_in; exact h5 hch_in
          have hα_ne45 : (α1 ≠ 4 ∧ α1 ≠ 5) ∧ (α2 ≠ 4 ∧ α2 ≠ 5) ∧ (α3 ≠ 4 ∧ α3 ≠ 5) ∧ (α4 ≠ 4 ∧ α4 ≠ 5) := by
            rcases hcz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
              refine ⟨?_, ?_, ?_, ?_⟩ <;>
              (rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> decide)
          have hi1 := hne_iq q1 α1 hη1 hα_ne45.1.1 hα_ne45.1.2
          have hi2 := hne_iq q2 α2 hη2 hα_ne45.2.1.1 hα_ne45.2.1.2
          have hi3 := hne_iq q3 α3 hη3 hα_ne45.2.2.1.1 hα_ne45.2.2.1.2
          have hi4 := hne_iq q4 α4 hη4 hα_ne45.2.2.2.1 hα_ne45.2.2.2.2
          rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec (v := (fockBasisVec (encBos V.circ r x)).ofLp),
              ← Matrix.mulVec_mulVec (v := (fockBasisVec (encBos V.circ r x)).ofLp),
              bosonHop_mulVec_basis q3 q4]
          split_ifs
          · rw [bosonHop_mulVec_basis q1 q2]
            split_ifs
            · rw [bosonHop_mulVec_basis c_out c_in,
                  Function.update_of_ne hi1, Function.update_of_ne hi2,
                  Function.update_of_ne hi3, Function.update_of_ne hi4,
                  ite_eq_right (by simp [hfalse]), smul_zero]
            · simp
          · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hS4_eq, hS6_eq]
  -- Nonzero classification wrappers for f4 and f6!
  have hf4_nz : ∀ c_out q1 q2, f4 c_out q1 q2 ≠ 0 →
      ∃ (h1 : n ≤ r.val) (h2 : r.val ≤ n + L_circ) (t' : Fin (L_circ + 1)) (j : Fin n) (rail1 : Bool),
        c_out = mainClkModeBos ⟨n + t'.val, by omega⟩ ∧
        ((t'.val = r.val - n + 1) ∨ (r.val - n = t'.val + 1)) ∧
        q1 = qModeBos j (V.circ.genOf t' j) rail1 ∧
        q2 = qModeBos j (V.circ.genOf ⟨r.val - n, by omega⟩ j) (x j) ∧
        (∀ j' : Fin n, j' ≠ j → V.circ.genOf t' j' = V.circ.genOf ⟨r.val - n, by omega⟩ j') := by
    intro c_out q1 q2 hnz
    have hres : (ε c_out - ε (clkOfBos r x)) + (ε q1 - ε q2) = 0 := by by_contra h; exact hnz (by simp [f4, h])
    have hw : w4w V.circ c_out (clkOfBos r x) q1 q2 ≠ 0 := by intro h; exact hnz (by simp [f4, h])
    obtain ⟨α_out, α_in, α1, α2, hη_out, hη_in, hη1, hη2, hα_out, hα_in, hα_ne, hα1, hα2, hα_AB⟩ :=
      w4w_ne_zero_elim V hw
    have hq1_nc : isClkModeBos q1 = false := isClkModeBos_false_of_etaBos_nonclk V hα1 hη1
    have hq2_nc : isClkModeBos q2 = false := isClkModeBos_false_of_etaBos_nonclk V hα2 hη2
    have hk_eq : ((k c_out : ℤ) - k (clkOfBos r x)) + ((k q1 : ℤ) - k q2) = 0 := by
      have h1 : (((k c_out : ℝ) - (k (clkOfBos r x) : ℝ)) + ((k q1 : ℝ) - (k q2 : ℝ))) * Δ_det = 0 := by
        dsimp only [ε] at hres; linarith
      have h2 := (mul_eq_zero.mp h1).resolve_right hΔ_ne
      exact_mod_cast h2
    have hc_out : isClkModeBos c_out = true :=
      isClkModeBos_of_etaBos_clk_res V (by rcases hα_out with rfl | rfl <;> simp) (isClkModeBos_clkOfBos r x)
        hη_out k hk_sep (Or.inr (Or.inl ⟨q1, q2, hq1_nc, hq2_nc, hk_eq⟩))
    have hch_ne : chanBos V.circ c_out ≠ chanBos V.circ (clkOfBos r x) := by
      rw [chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_out, chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_in]; exact hα_ne
    have hq2_occ : encBos V.circ r x q2 = true := by
      by_contra hqf
      have hqf' : encBos V.circ r x q2 = false := Bool.eq_false_iff.mpr hqf
      apply hnz; simp only [f4, ite_eq_left hres]
      rw [← Matrix.mulVec_mulVec, bosonHop_mulVec_basis q1 q2, ite_eq_right (by simp [hqf']), Matrix.mulVec_zero, smul_zero]
    have hbal := (hk_4w c_out (clkOfBos r x) q1 q2 hc_out (isClkModeBos_clkOfBos r x) hq1_nc hq2_nc).mp hk_eq
    obtain ⟨h1, h2, t', j, rail1, rail2, hc, hstep, hq1, hq2, hoth⟩ :=
      res4w_classify V hc_out hq1_nc hq2_nc hη_out hη1 hη2 hα_out hα_AB hq2_occ hch_ne hbal
    have hrail2 : rail2 = x j := by
      rw [hq2] at hq2_occ
      unfold encBos at hq2_occ
      have hnc : qModeBos j (V.circ.genOf ⟨r.val - n, by omega⟩ j) rail2 ≠ clkOfBos r x := fun h => by
        have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
      rw [ite_eq_right hnc, dite_eq_right (by omega), dite_eq_left h2] at hq2_occ
      simp only [decide_eq_true_eq] at hq2_occ
      obtain ⟨j', heq⟩ := hq2_occ; obtain ⟨rfl, _, hrr⟩ := qModeBos_inj heq; exact hrr
    exact ⟨h1, h2, t', j, rail1, hc, hstep, hq1, by rw [hq2, hrail2], hoth⟩
  have hf6_nz : ∀ c_out q1 q2 q3 q4, f6 c_out q1 q2 q3 q4 ≠ 0 →
      ∃ (h1 : n ≤ r.val) (h2 : r.val ≤ n + L_circ) (t' : Fin (L_circ + 1))
        (j2 j4 : Fin n) (rail1 rail3 : Bool),
        j2 ≠ j4 ∧
        c_out = mainClkModeBos ⟨n + t'.val, by omega⟩ ∧
        ((t'.val = r.val - n + 1) ∨ (r.val - n = t'.val + 1)) ∧
        q1 = qModeBos j2 (V.circ.genOf t' j2) rail1 ∧
        q2 = qModeBos j2 (V.circ.genOf ⟨r.val - n, by omega⟩ j2) (x j2) ∧
        q3 = qModeBos j4 (V.circ.genOf t' j4) rail3 ∧
        q4 = qModeBos j4 (V.circ.genOf ⟨r.val - n, by omega⟩ j4) (x j4) ∧
        (∀ j' : Fin n, j' ≠ j2 → j' ≠ j4 → V.circ.genOf t' j' = V.circ.genOf ⟨r.val - n, by omega⟩ j') ∧
        ((V.circ.bankOf ⟨r.val - n, by omega⟩ j2 = QBank.A ∧ V.circ.bankOf ⟨r.val - n, by omega⟩ j4 = QBank.B) ∨
         (V.circ.bankOf ⟨r.val - n, by omega⟩ j2 = QBank.C ∧ V.circ.bankOf ⟨r.val - n, by omega⟩ j4 = QBank.D)) := by
    intro c_out q1 q2 q3 q4 hnz
    have hres : (ε c_out - ε (clkOfBos r x)) + ((ε q1 - ε q2) + (ε q3 - ε q4)) = 0 := by
      by_contra h; exact hnz (by simp [f6, h])
    have hw : w6w V.circ c_out (clkOfBos r x) q1 q2 q3 q4 ≠ 0 := by intro h; exact hnz (by simp [f6, h])
    obtain ⟨α_out, α_in, α1, α2, α3, α4, hη_out, hη_in, hη1, hη2, hη3, hη4, hα_out, hα_in, hα_ne, hcz⟩ :=
      w6w_ne_zero_elim V hw
    have hα_nc : (α1 ≠ 4 ∧ α1 ≠ 5 ∧ α1 ≠ 10 ∧ α1 ≠ 11) ∧ (α2 ≠ 4 ∧ α2 ≠ 5 ∧ α2 ≠ 10 ∧ α2 ≠ 11) ∧
        (α3 ≠ 4 ∧ α3 ≠ 5 ∧ α3 ≠ 10 ∧ α3 ≠ 11) ∧ (α4 ≠ 4 ∧ α4 ≠ 5 ∧ α4 ≠ 10 ∧ α4 ≠ 11) := by
      rcases hcz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        (rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> decide)
    have hq1_nc : isClkModeBos q1 = false := isClkModeBos_false_of_etaBos_nonclk V hα_nc.1 hη1
    have hq2_nc : isClkModeBos q2 = false := isClkModeBos_false_of_etaBos_nonclk V hα_nc.2.1 hη2
    have hq3_nc : isClkModeBos q3 = false := isClkModeBos_false_of_etaBos_nonclk V hα_nc.2.2.1 hη3
    have hq4_nc : isClkModeBos q4 = false := isClkModeBos_false_of_etaBos_nonclk V hα_nc.2.2.2 hη4
    have hk_eq : ((k c_out : ℤ) - k (clkOfBos r x)) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) = 0 := by
      have h1 : (((k c_out : ℝ) - (k (clkOfBos r x) : ℝ)) +
          (((k q1 : ℝ) - (k q2 : ℝ)) + ((k q3 : ℝ) - (k q4 : ℝ)))) * Δ_det = 0 := by
        dsimp only [ε] at hres; linarith
      have h2 := (mul_eq_zero.mp h1).resolve_right hΔ_ne
      exact_mod_cast h2
    have hc_out : isClkModeBos c_out = true :=
      isClkModeBos_of_etaBos_clk_res V (by rcases hα_out with rfl | rfl <;> simp) (isClkModeBos_clkOfBos r x)
        hη_out k hk_sep (Or.inr (Or.inr ⟨q1, q2, q3, q4, hq1_nc, hq2_nc, hq3_nc, hq4_nc, hk_eq⟩))
    have hch_ne : chanBos V.circ c_out ≠ chanBos V.circ (clkOfBos r x) := by
      rw [chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_out, chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη_in]; exact hα_ne
    have hq4_occ : encBos V.circ r x q4 = true := by
      by_contra hqf; have hqf' : encBos V.circ r x q4 = false := Bool.eq_false_iff.mpr hqf
      apply hnz; simp only [f6, ite_eq_left hres]
      rw [← Matrix.mulVec_mulVec (v := (fockBasisVec (encBos V.circ r x)).ofLp),
          ← Matrix.mulVec_mulVec (v := (fockBasisVec (encBos V.circ r x)).ofLp),
          bosonHop_mulVec_basis q3 q4, ite_eq_right (by simp [hqf']), Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
    have hq2_occ : encBos V.circ r x q2 = true := by
      by_contra hqf; have hqf' : encBos V.circ r x q2 = false := Bool.eq_false_iff.mpr hqf
      have hne23 : q2 ≠ q3 := fun h => by
        have c2 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη2
        have c3 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη3
        rw [h, c3] at c2
        rcases hcz with ⟨_, h2, h3, _⟩ | ⟨_, h2, h3, _⟩ <;>
          (rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> cases c2)
      have hne24 : q2 ≠ q4 := fun h => by
        have c2 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη2
        have c4 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη4
        rw [h, c4] at c2
        rcases hcz with ⟨_, h2, _, h4⟩ | ⟨_, h2, _, h4⟩ <;>
          (rcases h2 with rfl | rfl <;> rcases h4 with rfl | rfl <;> cases c2)
      apply hnz; simp only [f6, ite_eq_left hres]
      rw [← Matrix.mulVec_mulVec (v := (fockBasisVec (encBos V.circ r x)).ofLp),
          ← Matrix.mulVec_mulVec (v := (fockBasisVec (encBos V.circ r x)).ofLp),
          bosonHop_mulVec_basis q3 q4]
      split_ifs
      · rw [bosonHop_mulVec_basis q1 q2, Function.update_of_ne hne23, Function.update_of_ne hne24,
            ite_eq_right (by simp [hqf']), Matrix.mulVec_zero, smul_zero]
      · simp
    have hbal := (hk_6w c_out (clkOfBos r x) q1 q2 q3 q4 hc_out (isClkModeBos_clkOfBos r x) hq1_nc hq2_nc hq3_nc hq4_nc).mp hk_eq
    obtain ⟨h1, h2, t', j2, j4, rail1, rail2, rail3, rail4, hne24, hc, hstep, hq1, hq2, hq3, hq4, hoth⟩ :=
      res6w_classify V hc_out hq1_nc hq2_nc hq3_nc hq4_nc hη_out hη1 hη2 hη3 hη4 hcz hq2_occ hq4_occ hch_ne hbal
    have hrail_of : ∀ j rail, encBos V.circ r x (qModeBos j (V.circ.genOf ⟨r.val - n, by omega⟩ j) rail) = true → rail = x j := by
      intro j rail hocc
      unfold encBos at hocc
      have hnc : qModeBos j (V.circ.genOf ⟨r.val - n, by omega⟩ j) rail ≠ clkOfBos r x := fun h => by
        have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
      rw [ite_eq_right hnc, dite_eq_right (by omega), dite_eq_left h2] at hocc
      simp only [decide_eq_true_eq] at hocc
      obtain ⟨j', heq⟩ := hocc; obtain ⟨rfl, _, hrr⟩ := qModeBos_inj heq; exact hrr
    have hr2 := hrail_of j2 rail2 (by rwa [← hq2])
    have hr4 := hrail_of j4 rail4 (by rwa [← hq4])
    have hbk24 : (V.circ.bankOf ⟨r.val - n, by omega⟩ j2 = QBank.A ∧ V.circ.bankOf ⟨r.val - n, by omega⟩ j4 = QBank.B) ∨
        (V.circ.bankOf ⟨r.val - n, by omega⟩ j2 = QBank.C ∧ V.circ.bankOf ⟨r.val - n, by omega⟩ j4 = QBank.D) := by
      have c2 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη2
      have c4 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη4
      rw [hq2, chanBos_qModeBos, V.circ.hgenBank_eq] at c2
      rw [hq4, chanBos_qModeBos, V.circ.hgenBank_eq] at c4
      rcases hcz with ⟨_, h2c, _, h4c⟩ | ⟨_, h2c, _, h4c⟩
      · left; constructor
        · cases hb : V.circ.bankOf ⟨r.val - n, by omega⟩ j2 <;> cases rail2 <;>
            simp [bosBankOrb, hb] at c2 <;> rcases h2c with rfl | rfl <;> try cases c2 <;> rfl
        · cases hb : V.circ.bankOf ⟨r.val - n, by omega⟩ j4 <;> cases rail4 <;>
            simp [bosBankOrb, hb] at c4 <;> rcases h4c with rfl | rfl <;> try cases c4 <;> rfl
      · right; constructor
        · cases hb : V.circ.bankOf ⟨r.val - n, by omega⟩ j2 <;> cases rail2 <;>
            simp [bosBankOrb, hb] at c2 <;> rcases h2c with rfl | rfl <;> try cases c2 <;> rfl
        · cases hb : V.circ.bankOf ⟨r.val - n, by omega⟩ j4 <;> cases rail4 <;>
            simp [bosBankOrb, hb] at c4 <;> rcases h4c with rfl | rfl <;> try cases c4 <;> rfl
    exact ⟨h1, h2, t', j2, j4, rail1, rail3, hne24, hc, hstep, hq1, by rw [hq2, hr2], hq3, by rw [hq4, hr4], hoth, hbk24⟩
  -- Check whether r lies in Stage 2!
  by_cases hr_s2 : n ≤ r.val ∧ r.val ≤ n + L_circ
  · obtain ⟨hr1, hr2⟩ := hr_s2
    have hclk_r : clkOfBos r x = mainClkModeBos r := by unfold clkOfBos; rw [dite_eq_right (by omega)]
    -- Helper: evaluate the c_out slice `F_slice c_out = ∑ q1 q2, f4 c_out q1 q2 + ∑ q1 q2 q3 q4, f6 c_out q1 q2 q3 q4`
    let F_slice : Fin N → ((Fin N → Bool) → ℂ) := fun c_out =>
      (∑ q1 : Fin N, ∑ q2 : Fin N, f4 c_out q1 q2) +
      (∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N, f6 c_out q1 q2 q3 q4)
    have hsum_slice : (∑ c_out : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N, f4 c_out q1 q2) +
        (∑ c_out : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N, f6 c_out q1 q2 q3 q4) =
        ∑ c_out : Fin N, F_slice c_out := (Finset.sum_add_distrib).symm
    rw [hsum_slice]
    -- Helper: evaluate F_slice at forward target c_out = mainClkModeBos (r + 1) when r < n + L_circ!
    have hslice_fwd : ∀ hlt : r.val < n + L_circ,
        let r_next : Fin (M + 1) := ⟨r.val + 1, by omega⟩
        let t : Fin L_circ := ⟨r.val - n, by omega⟩
        F_slice (mainClkModeBos r_next) =
          ((effKrawtchoukScaleBos V.circ *
            Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
            ∑ y : Fin n → Bool, stepGateMat V.circ t y x • (fockBasisVec (encBos V.circ r_next y)).ofLp := by
      intro hlt r_next t
      have ht_cast : t.castSucc = ⟨r.val - n, by omega⟩ := rfl
      have ht_succ : t.succ = ⟨r.val + 1 - n, by omega⟩ := Fin.ext (by simp [t]; omega)
      have hci_occ : encBos V.circ r x (mainClkModeBos r) = true :=
        (encBos_clk_iff V.circ r x (isClkModeBos_mainClkModeBos r)).mpr hclk_r.symm
      have hco_unocc : encBos V.circ r x (mainClkModeBos r_next) = false := by
        cases hv : encBos V.circ r x (mainClkModeBos r_next); rfl
        have heq := ((encBos_clk_iff V.circ r x (isClkModeBos_mainClkModeBos r_next)).mp hv).trans hclk_r
        have := congrArg Fin.val (mainClkModeBos_inj heq); simp [r_next] at this
      have hc_ne : mainClkModeBos r_next ≠ mainClkModeBos r := fun h => by
        have := congrArg Fin.val (mainClkModeBos_inj h); simp [r_next] at this
      have hq_occ_s2 : ∀ j : Fin n, encBos V.circ r x (qModeBos j (V.circ.genOf t.castSucc j) (x j)) = true := fun j => by
        unfold encBos
        have hnc : qModeBos j (V.circ.genOf t.castSucc j) (x j) ≠ clkOfBos r x := fun h => by
          have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
        rw [ite_eq_right hnc, dite_eq_right (by omega), dite_eq_left hr2]
        simp only [decide_eq_true_eq]; exact ⟨j, rfl⟩
      have hq_unocc_s2 : ∀ (j : Fin n) (rail : Bool),
          V.circ.genOf t.succ j ≠ V.circ.genOf t.castSucc j →
          encBos V.circ r x (qModeBos j (V.circ.genOf t.succ j) rail) = false := fun j rail hadv => by
        unfold encBos
        have hnc : qModeBos j (V.circ.genOf t.succ j) rail ≠ clkOfBos r x := fun h => by
          have := isClkModeBos_clkOfBos r x; rw [← h, isClkModeBos_qModeBos] at this; cases this
        rw [ite_eq_right hnc, dite_eq_right (by omega), dite_eq_left hr2]
        simp only [decide_eq_false_iff_not, not_exists]
        intro j' heq; obtain ⟨rfl, hm, _⟩ := qModeBos_inj heq; exact hadv hm
      -- Split on whether steps t is 1-qubit or CZ!
      cases hst : V.circ.steps t with
      | CZ a b hab =>
        have h1_adv : V.circ.genOf t.succ a ≠ V.circ.genOf t.castSucc a := fun h => by
          have := V.circ.hgen_step t a; rw [h, hst] at this; simp [BankedGate.actsOn] at this
        have h2_adv : V.circ.genOf t.succ b ≠ V.circ.genOf t.castSucc b := fun h => by
          have := V.circ.hgen_step t b; rw [h, hst] at this; simp [BankedGate.actsOn] at this
        have hoth_ab : ∀ j' : Fin n, j' ≠ a → j' ≠ b → V.circ.genOf t.succ j' = V.circ.genOf t.castSucc j' := fun j' ha hb =>
          Fin.ext (by have := V.circ.hgen_step t j'; rw [hst] at this; simp [BankedGate.actsOn, ha, hb] at this; exact this)
        -- S4 vanishes at mainClkModeBos r_next!
        have hS4_0 : ∑ q1 : Fin N, ∑ q2 : Fin N, f4 (mainClkModeBos r_next) q1 q2 = 0 := by
          refine Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun q2 _ => ?_
          by_contra h0
          obtain ⟨_, _, t', j, _, hc, _, _, _, hoth⟩ := hf4_nz (mainClkModeBos r_next) q1 q2 h0
          have ht'_eq : t' = t.succ := Fin.ext (by have := congrArg Fin.val (mainClkModeBos_inj hc); simp [r_next, t] at this ⊢; omega)
          rw [ht'_eq] at hoth
          by_cases hja : j = a
          · subst hja; exact h2_adv (hoth b hab.symm)
          · exact h1_adv (hoth a (Ne.symm hja))
        dsimp only [F_slice]; rw [hS4_0, zero_add]
        -- S6 collapses to the single tuple (q1, q2, q3, q4) = (a_next, a_cur, b_next, b_cur) with rails (x a, x b)!
        let q1_0 := qModeBos a (V.circ.genOf t.succ a) (x a)
        let q2_0 := qModeBos a (V.circ.genOf t.castSucc a) (x a)
        let q3_0 := qModeBos b (V.circ.genOf t.succ b) (x b)
        let q4_0 := qModeBos b (V.circ.genOf t.castSucc b) (x b)
        have h6_single : ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N, f6 (mainClkModeBos r_next) q1 q2 q3 q4 =
            f6 (mainClkModeBos r_next) q1_0 q2_0 q3_0 q4_0 := by
          have huniq : ∀ q1 q2 q3 q4, f6 (mainClkModeBos r_next) q1 q2 q3 q4 ≠ 0 →
              q1 = q1_0 ∧ q2 = q2_0 ∧ q3 = q3_0 ∧ q4 = q4_0 := by
            intro q1 q2 q3 q4 h0
            obtain ⟨_, _, t', j2, j4, rail1, rail3, hne24, hc, _, hq1, hq2, hq3, hq4, hoth, hbk24⟩ :=
              hf6_nz (mainClkModeBos r_next) q1 q2 q3 q4 h0
            have ht'_eq : t' = t.succ := Fin.ext (by have := congrArg Fin.val (mainClkModeBos_inj hc); simp [r_next, t] at this ⊢; omega)
            rw [ht'_eq] at hq1 hq3 hoth
            have hj24_ab : (j2 = a ∧ j4 = b) ∨ (j2 = b ∧ j4 = a) := by
              by_cases h1 : j2 = a
              · left; refine ⟨h1, ?_⟩; by_contra h2; exact h2_adv (hoth b (by rw [h1]; exact hab.symm) (Ne.symm h2))
              · by_cases h2 : j4 = a
                · right; refine ⟨?_, h2⟩; by_contra h3; exact h2_adv (hoth b (Ne.symm h3) (by rw [h2]; exact hab.symm))
                · exact absurd (hoth a (Ne.symm h1) (Ne.symm h2)) h1_adv
            have hab_eq : j2 = a ∧ j4 = b := by
              rcases hj24_ab with h | ⟨hj2b, hj4a⟩
              · exact h
              · exfalso
                rw [hj2b, hj4a] at hbk24
                have hval := V.circ.hvalid t; rw [hst] at hval; dsimp only [BankedGate.validAt] at hval
                by_cases hev : (t.val % 2 == 0) = true
                · rw [hev, if_pos rfl] at hval
                  rcases hbk24 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [ht_cast] at hval; rw [hval.2] at h1; cases h1
                  · rw [ht_cast] at hval; rw [hval.2] at h1; cases h1
                · have hf : (t.val % 2 == 0) = false := Bool.eq_false_iff.mpr hev
                  rw [hf, if_neg (by decide)] at hval
                  rcases hbk24 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [ht_cast] at hval; rw [hval.2] at h1; cases h1
                  · rw [ht_cast] at hval; rw [hval.2] at h1; cases h1
            rcases hab_eq with ⟨hj2a, hj4b⟩
            rw [hj2a] at hq1 hq2; rw [hj4b] at hq3 hq4; rw [← ht_cast] at hq2 hq4
            have hw_nz : w6w V.circ (mainClkModeBos r_next) (mainClkModeBos r) q1 q2 q3 q4 ≠ 0 := by
              intro hz; apply h0; simp [f6, hclk_r, hz]
            have hw_ev := w6w_eval_step_fwd V t a b hab x rail1 rail3 hst
            dsimp only at hw_ev
            have hrs1 : (⟨n + t.val, by dsimp [t]; omega⟩ : Fin M).succ = r_next :=
              Fin.ext (by simp [r_next, t]; omega)
            have hrs0 : (⟨n + t.val, by dsimp [t]; omega⟩ : Fin M).castSucc = r :=
              Fin.ext (by simp [t]; omega)
            rw [hrs1, hrs0] at hw_ev
            rw [hq1, hq2, hq3, hq4, hw_ev] at hw_nz
            have hrails : rail1 = x a ∧ rail3 = x b := by by_contra hne; rw [ite_eq_right hne] at hw_nz; exact hw_nz rfl
            exact ⟨by rw [hq1, hrails.1], hq2, by rw [hq3, hrails.2], hq4⟩
          rw [Finset.sum_eq_single q1_0]
          · rw [Finset.sum_eq_single q2_0]
            · rw [Finset.sum_eq_single q3_0]
              · rw [Finset.sum_eq_single q4_0]
                · intro q4 _ hne; by_contra h0; exact hne (huniq _ _ _ _ h0).2.2.2
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro q3 _ hne; refine Finset.sum_eq_zero fun q4 _ => ?_; by_contra h0; exact hne (huniq _ _ _ _ h0).2.2.1
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro q2 _ hne; refine Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun q4 _ => ?_; by_contra h0; exact hne (huniq _ _ _ _ h0).2.1
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro q1 _ hne; refine Finset.sum_eq_zero fun q2 _ => Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun q4 _ => ?_; by_contra h0; exact hne (huniq _ _ _ _ h0).1
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h6_single]
        have hupd := encBos_stage2_twoQubit V.circ hr1 hlt a b hab x
          (fun j ha hb => by rw [← ht_succ, ← ht_cast]; exact hoth_ab j ha hb)
          (by rw [← ht_succ, ← ht_cast]; exact h1_adv) (by rw [← ht_succ, ← ht_cast]; exact h2_adv)
        rw [← ht_succ, ← ht_cast] at hupd
        have hq12 : q1_0 ≠ q2_0 := fun h => h1_adv (qModeBos_inj h).2.1
        have hq34 : q3_0 ≠ q4_0 := fun h => h2_adv (qModeBos_inj h).2.1
        have h13 : q1_0 ≠ q3_0 := fun h => hab (qModeBos_inj h).1
        have h14 : q1_0 ≠ q4_0 := fun h => hab (qModeBos_inj h).1
        have h23 : q2_0 ≠ q3_0 := fun h => hab (qModeBos_inj h).1
        have h24 : q2_0 ≠ q4_0 := fun h => hab (qModeBos_inj h).1
        have hne_cq : ∀ (c : Fin N) (q : Fin N), isClkModeBos c = true → isClkModeBos q = false → c ≠ q :=
          fun c q hc hq h => by rw [h, hq] at hc; cases hc
        have hc1 : mainClkModeBos r_next ≠ q1_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r_next) (isClkModeBos_qModeBos _ _ _)
        have hc2 : mainClkModeBos r_next ≠ q2_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r_next) (isClkModeBos_qModeBos _ _ _)
        have hc3 : mainClkModeBos r_next ≠ q3_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r_next) (isClkModeBos_qModeBos _ _ _)
        have hc4 : mainClkModeBos r_next ≠ q4_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r_next) (isClkModeBos_qModeBos _ _ _)
        have hd1 : mainClkModeBos r ≠ q1_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
        have hd2 : mainClkModeBos r ≠ q2_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
        have hd3 : mainClkModeBos r ≠ q3_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
        have hd4 : mainClkModeBos r ≠ q4_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
        have hres6 := energy_eq_of_update6 ε hc_ne hq12 hq34 h13 h14 h23 h24 hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4
          hci_occ hco_unocc (hq_occ_s2 a) (hq_unocc_s2 a (x a) h1_adv) (hq_occ_s2 b) (hq_unocc_s2 b (x b) h2_adv)
          hupd (by rw [hE_enc, hE_enc])
        dsimp only [f6]
        rw [hclk_r, ite_eq_left hres6,
            bos6w_op_mulVec _ _ _ _ _ _ _ hc_ne hq12 hq34 h13 h14 h23 h24 hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4,
            ite_eq_left ⟨hci_occ, hco_unocc, hq_occ_s2 a, hq_unocc_s2 a (x a) h1_adv, hq_occ_s2 b, hq_unocc_s2 b (x b) h2_adv⟩,
            ← hupd]
        have hw_ev := w6w_eval_step_fwd V t a b hab x (x a) (x b) hst
        dsimp only at hw_ev
        have hrs1 : (⟨n + t.val, by omega⟩ : Fin M).succ = r_next :=
          Fin.ext (by simp [r_next, t]; omega)
        have hrs0 : (⟨n + t.val, by omega⟩ : Fin M).castSucc = r :=
          Fin.ext (by simp [t]; omega)
        have hval : n + t.val = r.val := by simp [t]; omega
        rw [hrs1, hrs0, hval, ite_eq_left ⟨rfl, rfl⟩] at hw_ev
        rw [hw_ev, Finset.sum_eq_single x]
        · rw [smul_smul]
        · intro y _ hyx; rw [stepGateMat_CZ_eq_zero_of_ne V.circ t a b hab hst hyx, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      | H a | T a | Xfer a src dst =>
        all_goals
          have h1q : V.circ.steps t = BankedGate.H a ∨ V.circ.steps t = BankedGate.T a ∨
              ∃ src dst, V.circ.steps t = BankedGate.Xfer a src dst := by
            first | exact Or.inl hst | exact Or.inr (Or.inl hst) | exact Or.inr (Or.inr ⟨src, dst, hst⟩)
          have hadv : V.circ.genOf t.succ a ≠ V.circ.genOf t.castSucc a := fun h => by
            have := V.circ.hgen_step t a; rw [h, hst] at this; simp [BankedGate.actsOn] at this
          have hoth_a : ∀ j' : Fin n, j' ≠ a → V.circ.genOf t.succ j' = V.circ.genOf t.castSucc j' := fun j' hja =>
            Fin.ext (by have := V.circ.hgen_step t j'; rw [hst] at this; simp [BankedGate.actsOn, hja] at this; exact this)
          -- S6 vanishes at mainClkModeBos r_next!
          have hS6_0 : ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N, f6 (mainClkModeBos r_next) q1 q2 q3 q4 = 0 := by
            refine Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun q2 _ =>
              Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun q4 _ => ?_
            by_contra h0
            obtain ⟨_, _, t', j2, j4, rail1, rail3, hne24, hc, _, hq1, hq2, hq3, hq4, _, _⟩ :=
              hf6_nz (mainClkModeBos r_next) q1 q2 q3 q4 h0
            have ht'_eq : t' = t.succ := Fin.ext (by have := congrArg Fin.val (mainClkModeBos_inj hc); simp [r_next, t] at this ⊢; omega)
            rw [ht'_eq] at hq1 hq3; rw [← ht_cast] at hq2 hq4
            -- One of j2, j4 is ≠ a, so its generation does NOT change, hence q1/q2 or q3/q4 coincide in channel (impossible for CZ)!
            have hw_nz : w6w V.circ (mainClkModeBos r_next) (clkOfBos r x) q1 q2 q3 q4 ≠ 0 := fun hz => h0 (by simp [f6, hz])
            obtain ⟨_, _, α1, α2, α3, α4, _, _, hη1, hη2, hη3, hη4, _, _, _, hcz⟩ := w6w_ne_zero_elim V hw_nz
            by_cases h2a : j2 = a
            · have h4a : j4 ≠ a := by rw [← h2a]; exact hne24.symm
              have hgen4 := hoth_a j4 h4a
              have c3 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη3
              have c4 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη4
              rw [hq3, hgen4, chanBos_qModeBos] at c3; rw [hq4, chanBos_qModeBos] at c4
              exact bosBankOrb_ne_cz_pair _ rail3 (x j4) c3 c4 (by
                rcases hcz with ⟨_, _, h3c, h4c⟩ | ⟨_, _, h3c, h4c⟩
                · exact Or.inr (Or.inr (Or.inl ⟨h3c, h4c⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨h3c, h4c⟩)))
            · have hgen2 := hoth_a j2 h2a
              have c1 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη1
              have c2 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη2
              rw [hq1, hgen2, chanBos_qModeBos] at c1; rw [hq2, chanBos_qModeBos] at c2
              exact bosBankOrb_ne_cz_pair _ rail1 (x j2) c1 c2 (by
                rcases hcz with ⟨h1c, h2c, _, _⟩ | ⟨h1c, h2c, _, _⟩
                · exact Or.inl ⟨h1c, h2c⟩
                · exact Or.inr (Or.inl ⟨h1c, h2c⟩))
          dsimp only [F_slice]; rw [hS6_0, add_zero]
          -- S4 collapses to the 2 rails rail1 ∈ {false, true} of a!
          let q2_0 := qModeBos a (V.circ.genOf t.castSucc a) (x a)
          let q1_f := qModeBos a (V.circ.genOf t.succ a) false
          let q1_t := qModeBos a (V.circ.genOf t.succ a) true
          have hq1_ne : q1_f ≠ q1_t := fun h => by have := (qModeBos_inj h).2.2; cases this
          have hS4_pair : ∑ q1 : Fin N, ∑ q2 : Fin N, f4 (mainClkModeBos r_next) q1 q2 =
              f4 (mainClkModeBos r_next) q1_f q2_0 + f4 (mainClkModeBos r_next) q1_t q2_0 := by
            refine sum_pair_eq_add (f4 (mainClkModeBos r_next)) q1_f q1_t q2_0 q2_0 hq1_ne fun q1 q2 => ?_
            by_cases h0 : f4 (mainClkModeBos r_next) q1 q2 = 0
            · exact Or.inr (Or.inr h0)
            · obtain ⟨_, _, t', j, rail1, hc, _, hq1, hq2, hoth⟩ := hf4_nz (mainClkModeBos r_next) q1 q2 h0
              have ht'_eq : t' = t.succ := Fin.ext (by have := congrArg Fin.val (mainClkModeBos_inj hc); simp [r_next, t] at this ⊢; omega)
              rw [ht'_eq] at hq1 hoth
              have hja : j = a := by by_contra hne; exact hadv (hoth a (Ne.symm hne))
              subst hja
              cases rail1
              · exact Or.inl ⟨hq1, hq2⟩
              · exact Or.inr (Or.inl ⟨hq1, hq2⟩)
          rw [hS4_pair]
          have heval_rail : ∀ rail1 : Bool,
              f4 (mainClkModeBos r_next) (qModeBos a (V.circ.genOf t.succ a) rail1) q2_0 =
                (((effKrawtchoukScaleBos V.circ *
                  Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) *
                stepGateMat V.circ t (Function.update x a rail1) x) •
                (fockBasisVec (encBos V.circ r_next (Function.update x a rail1))).ofLp := by
            intro rail1
            let q1_r := qModeBos a (V.circ.genOf t.succ a) rail1
            have hupd := encBos_stage2_oneQubit V.circ hr1 hlt a rail1 x
              (fun j hj => by rw [← ht_succ, ← ht_cast]; exact hoth_a j hj)
              (by rw [← ht_succ, ← ht_cast]; exact hadv)
            rw [← ht_succ, ← ht_cast] at hupd
            have hq12 : q1_r ≠ q2_0 := fun h => hadv (qModeBos_inj h).2.1
            have hne_cq : ∀ (c : Fin N) (q : Fin N), isClkModeBos c = true → isClkModeBos q = false → c ≠ q :=
              fun c q hc hq h => by rw [h, hq] at hc; cases hc
            have hc1 : mainClkModeBos r_next ≠ q1_r := hne_cq _ _ (isClkModeBos_mainClkModeBos r_next) (isClkModeBos_qModeBos _ _ _)
            have hc2 : mainClkModeBos r_next ≠ q2_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r_next) (isClkModeBos_qModeBos _ _ _)
            have hd1 : mainClkModeBos r ≠ q1_r := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
            have hd2 : mainClkModeBos r ≠ q2_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
            have hres4 := energy_eq_of_update4 ε hc_ne hq12 hc1 hc2 hd1 hd2
              hci_occ hco_unocc (hq_occ_s2 a) (hq_unocc_s2 a rail1 hadv) hupd (by rw [hE_enc, hE_enc])
            dsimp only [f4]
            rw [hclk_r, ite_eq_left hres4, bos4w_op_mulVec _ _ _ _ _ hc_ne hq12 hc1 hc2 hd1 hd2,
                ite_eq_left ⟨hci_occ, hco_unocc, hq_occ_s2 a, hq_unocc_s2 a rail1 hadv⟩, ← hupd]
            have hw_ev := w4w_eval_step_fwd V t a x rail1 h1q
            dsimp only at hw_ev
            have hrs1 : (⟨n + t.val, by dsimp [t]; omega⟩ : Fin M).succ = r_next :=
              Fin.ext (by simp [r_next, t]; omega)
            have hrs0 : (⟨n + t.val, by dsimp [t]; omega⟩ : Fin M).castSucc = r :=
              Fin.ext (by simp [t]; omega)
            have hval : n + t.val = r.val := by simp [t]; omega
            rw [hrs1, hrs0, hval] at hw_ev
            rw [hw_ev]
          rw [heval_rail false, heval_rail true,
              sum_eq_bool_update a x _ (fun y hy => by rw [stepGateMat_oneQubit_eq_zero_of_ne V.circ t a h1q hy, zero_smul]),
              smul_add, smul_smul, smul_smul]
    -- Helper: evaluate F_slice at backward target c_out = mainClkModeBos (r - 1) when n < r!
    have hslice_bwd : ∀ hgt : n < r.val,
        let r_prev : Fin (M + 1) := ⟨r.val - 1, by omega⟩
        let t_prev : Fin L_circ := ⟨r.val - n - 1, by omega⟩
        F_slice (mainClkModeBos r_prev) =
          ((effKrawtchoukScaleBos V.circ *
            Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
            ∑ y : Fin n → Bool, (stepGateMat V.circ t_prev)ᴴ y x • (fockBasisVec (encBos V.circ r_prev y)).ofLp := by
      intro hgt r_prev t_prev
      have htp_cast : t_prev.castSucc = ⟨r_prev.val - n, by dsimp [r_prev]; omega⟩ := Fin.ext (by simp [t_prev, r_prev]; omega)
      have htp_succ : t_prev.succ = ⟨r.val - n, by omega⟩ := Fin.ext (by simp [t_prev]; omega)
      have hrp_ge : n ≤ r_prev.val := by dsimp [r_prev]; omega
      have hrp_lt : r_prev.val < n + L_circ := by dsimp [r_prev]; omega
      have hrp_succ : (⟨r_prev.val + 1, by dsimp [r_prev]; omega⟩ : Fin (M + 1)) = r := Fin.ext (by simp [r_prev]; omega)
      have hc_ne : mainClkModeBos r_prev ≠ mainClkModeBos r := fun h => by
        have := congrArg Fin.val (mainClkModeBos_inj h); simp [r_prev] at this; omega
      have hclk_rp : ∀ y, clkOfBos r_prev y = mainClkModeBos r_prev := fun y => by
        unfold clkOfBos; rw [dite_eq_right (by dsimp [r_prev]; omega)]
      have hrp_c : ∀ y, encBos V.circ r_prev y (mainClkModeBos r_prev) = true := fun y =>
        (encBos_clk_iff V.circ r_prev y (isClkModeBos_mainClkModeBos r_prev)).mpr (hclk_rp y).symm
      have hrp_r : ∀ y, encBos V.circ r_prev y (mainClkModeBos r) = false := fun y => by
        cases hv : encBos V.circ r_prev y (mainClkModeBos r); rfl
        exact absurd (((encBos_clk_iff V.circ r_prev y (isClkModeBos_mainClkModeBos r)).mp hv).trans (hclk_rp y)) hc_ne.symm
      have hrp_q_occ : ∀ (y : Fin n → Bool) (j : Fin n),
          encBos V.circ r_prev y (qModeBos j (V.circ.genOf t_prev.castSucc j) (y j)) = true := fun y j => by
        unfold encBos
        have hnc : qModeBos j (V.circ.genOf t_prev.castSucc j) (y j) ≠ clkOfBos r_prev y := fun h => by
          have := isClkModeBos_clkOfBos r_prev y; rw [← h, isClkModeBos_qModeBos] at this; cases this
        rw [ite_eq_right hnc, dite_eq_right (by omega), dite_eq_left (by omega)]
        simp only [decide_eq_true_eq]; exact ⟨j, by rw [← htp_cast]⟩
      have hrp_q_unocc : ∀ (y : Fin n → Bool) (j : Fin n) (rail : Bool),
          V.circ.genOf t_prev.succ j ≠ V.circ.genOf t_prev.castSucc j →
          encBos V.circ r_prev y (qModeBos j (V.circ.genOf t_prev.succ j) rail) = false := fun y j rail hadv => by
        unfold encBos
        have hnc : qModeBos j (V.circ.genOf t_prev.succ j) rail ≠ clkOfBos r_prev y := fun h => by
          have := isClkModeBos_clkOfBos r_prev y; rw [← h, isClkModeBos_qModeBos] at this; cases this
        rw [ite_eq_right hnc, dite_eq_right (by omega), dite_eq_left (by omega)]
        simp only [decide_eq_false_iff_not, not_exists]
        intro j' heq; obtain ⟨rfl, hm, _⟩ := qModeBos_inj heq; rw [← htp_cast] at hm; exact hadv hm
      cases hst : V.circ.steps t_prev with
      | CZ a b hab =>
        have h1_adv : V.circ.genOf t_prev.succ a ≠ V.circ.genOf t_prev.castSucc a := fun h => by
          have := V.circ.hgen_step t_prev a; rw [h, hst] at this; simp [BankedGate.actsOn] at this
        have h2_adv : V.circ.genOf t_prev.succ b ≠ V.circ.genOf t_prev.castSucc b := fun h => by
          have := V.circ.hgen_step t_prev b; rw [h, hst] at this; simp [BankedGate.actsOn] at this
        have hoth_ab : ∀ j' : Fin n, j' ≠ a → j' ≠ b → V.circ.genOf t_prev.succ j' = V.circ.genOf t_prev.castSucc j' := fun j' ha hb =>
          Fin.ext (by have := V.circ.hgen_step t_prev j'; rw [hst] at this; simp [BankedGate.actsOn, ha, hb] at this; exact this)
        have hS4_0 : ∑ q1 : Fin N, ∑ q2 : Fin N, f4 (mainClkModeBos r_prev) q1 q2 = 0 := by
          refine Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun q2 _ => ?_
          by_contra h0
          obtain ⟨_, _, t', j, _, hc, _, _, _, hoth⟩ := hf4_nz (mainClkModeBos r_prev) q1 q2 h0
          have ht'_eq : t' = t_prev.castSucc := Fin.ext (by have := congrArg Fin.val (mainClkModeBos_inj hc); simp [r_prev, t_prev] at this ⊢; omega)
          rw [ht'_eq, ← htp_succ] at hoth
          by_cases hja : j = a
          · subst hja; exact h2_adv (hoth b hab.symm).symm
          · exact h1_adv (hoth a (Ne.symm hja)).symm
        dsimp only [F_slice]; rw [hS4_0, zero_add]
        let q1_0 := qModeBos a (V.circ.genOf t_prev.castSucc a) (x a)
        let q2_0 := qModeBos a (V.circ.genOf t_prev.succ a) (x a)
        let q3_0 := qModeBos b (V.circ.genOf t_prev.castSucc b) (x b)
        let q4_0 := qModeBos b (V.circ.genOf t_prev.succ b) (x b)
        have h6_single : ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N, f6 (mainClkModeBos r_prev) q1 q2 q3 q4 =
            f6 (mainClkModeBos r_prev) q1_0 q2_0 q3_0 q4_0 := by
          have huniq : ∀ q1 q2 q3 q4, f6 (mainClkModeBos r_prev) q1 q2 q3 q4 ≠ 0 →
              q1 = q1_0 ∧ q2 = q2_0 ∧ q3 = q3_0 ∧ q4 = q4_0 := by
            intro q1 q2 q3 q4 h0
            obtain ⟨_, _, t', j2, j4, rail1, rail3, hne24, hc, _, hq1, hq2, hq3, hq4, hoth, hbk24⟩ :=
              hf6_nz (mainClkModeBos r_prev) q1 q2 q3 q4 h0
            have ht'_eq : t' = t_prev.castSucc := Fin.ext (by have := congrArg Fin.val (mainClkModeBos_inj hc); simp [r_prev, t_prev] at this ⊢; omega)
            rw [ht'_eq] at hq1 hq3 hoth
            rw [← htp_succ] at hq2 hq4 hoth hbk24
            have hj24_ab : (j2 = a ∧ j4 = b) ∨ (j2 = b ∧ j4 = a) := by
              by_cases h1 : j2 = a
              · left; refine ⟨h1, ?_⟩; by_contra h2; exact h2_adv (hoth b (by rw [h1]; exact hab.symm) (Ne.symm h2)).symm
              · by_cases h2 : j4 = a
                · right; refine ⟨?_, h2⟩; by_contra h3; exact h2_adv (hoth b (Ne.symm h3) (by rw [h2]; exact hab.symm)).symm
                · exact absurd (hoth a (Ne.symm h1) (Ne.symm h2)).symm h1_adv
            have hab_eq : j2 = a ∧ j4 = b := by
              rcases hj24_ab with h | ⟨hj2b, hj4a⟩
              · exact h
              · exfalso
                rw [hj2b, hj4a] at hbk24
                have hbkb := V.circ.hbank_step t_prev b
                rw [hst] at hbkb
                by_cases hev : (t_prev.val % 2 == 0) = true
                · rw [hev] at hbkb; simp [BankedGate.nextBank, beq_iff_eq, hab.symm] at hbkb
                  rcases hbk24 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [hbkb] at h1; cases h1)
                · have hf : (t_prev.val % 2 == 0) = false := Bool.eq_false_iff.mpr hev
                  rw [hf] at hbkb; simp [BankedGate.nextBank, beq_iff_eq, hab.symm] at hbkb
                  rcases hbk24 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [hbkb] at h1; cases h1)
            rcases hab_eq with ⟨hj2a, hj4b⟩
            rw [hj2a] at hq1 hq2; rw [hj4b] at hq3 hq4
            have hw_nz : w6w V.circ (mainClkModeBos r_prev) (mainClkModeBos r) q1 q2 q3 q4 ≠ 0 := by
              intro hz; apply h0; simp [f6, hclk_r, hz]
            rw [w6w_symm] at hw_nz
            have hw_ev := w6w_eval_step_fwd V t_prev a b hab (Function.update (Function.update x a rail1) b rail3) (x a) (x b) hst
            dsimp only at hw_ev
            have hrs1 : (⟨n + t_prev.val, by omega⟩ : Fin M).succ = r :=
              Fin.ext (by simp [t_prev]; omega)
            have hrs0 : (⟨n + t_prev.val, by omega⟩ : Fin M).castSucc = r_prev :=
              Fin.ext (by simp [r_prev, t_prev]; omega)
            rw [hrs1, hrs0, Function.update_of_ne hab, Function.update_self, Function.update_self] at hw_ev
            rw [hq1, hq2, hq3, hq4, hw_ev] at hw_nz
            have hrails : x a = rail1 ∧ x b = rail3 := by by_contra hne; rw [ite_eq_right hne] at hw_nz; exact hw_nz rfl
            exact ⟨by rw [hq1, ← hrails.1], hq2, by rw [hq3, ← hrails.2], hq4⟩
          rw [Finset.sum_eq_single q1_0]
          · rw [Finset.sum_eq_single q2_0]
            · rw [Finset.sum_eq_single q3_0]
              · rw [Finset.sum_eq_single q4_0]
                · intro q4 _ hne; by_contra h0; exact hne (huniq _ _ _ _ h0).2.2.2
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro q3 _ hne; refine Finset.sum_eq_zero fun q4 _ => ?_; by_contra h0; exact hne (huniq _ _ _ _ h0).2.2.1
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro q2 _ hne; refine Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun q4 _ => ?_; by_contra h0; exact hne (huniq _ _ _ _ h0).2.1
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro q1 _ hne; refine Finset.sum_eq_zero fun q2 _ => Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun q4 _ => ?_; by_contra h0; exact hne (huniq _ _ _ _ h0).1
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h6_single]
        have hupd0 := encBos_stage2_twoQubit V.circ hrp_ge hrp_lt a b hab x
          (fun j ha hb => by
            have heq1 : (⟨r_prev.val + 1 - n, by omega⟩ : Fin (L_circ + 1)) = t_prev.succ := Fin.ext (by simp [r_prev, t_prev]; omega)
            rw [heq1, ← htp_cast]; exact hoth_ab j ha hb)
          (by have heq1 : (⟨r_prev.val + 1 - n, by omega⟩ : Fin (L_circ + 1)) = t_prev.succ := Fin.ext (by simp [r_prev, t_prev]; omega)
              rw [heq1, ← htp_cast]; exact h1_adv)
          (by have heq1 : (⟨r_prev.val + 1 - n, by omega⟩ : Fin (L_circ + 1)) = t_prev.succ := Fin.ext (by simp [r_prev, t_prev]; omega)
              rw [heq1, ← htp_cast]; exact h2_adv)
        have heq1 : (⟨r_prev.val + 1 - n, by omega⟩ : Fin (L_circ + 1)) = t_prev.succ := Fin.ext (by simp [r_prev, t_prev]; omega)
        rw [hrp_succ, heq1, ← htp_cast] at hupd0
        have hq21 : q2_0 ≠ q1_0 := fun h => h1_adv (qModeBos_inj h).2.1
        have hq43 : q4_0 ≠ q3_0 := fun h => h2_adv (qModeBos_inj h).2.1
        have h24 : q2_0 ≠ q4_0 := fun h => hab (qModeBos_inj h).1
        have h23 : q2_0 ≠ q3_0 := fun h => hab (qModeBos_inj h).1
        have h14 : q1_0 ≠ q4_0 := fun h => hab (qModeBos_inj h).1
        have h13 : q1_0 ≠ q3_0 := fun h => hab (qModeBos_inj h).1
        have hne_cq : ∀ (c : Fin N) (q : Fin N), isClkModeBos c = true → isClkModeBos q = false → c ≠ q :=
          fun c q hc hq h => by rw [h, hq] at hc; cases hc
        have hc1 : mainClkModeBos r ≠ q2_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
        have hc2 : mainClkModeBos r ≠ q1_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
        have hc3 : mainClkModeBos r ≠ q4_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
        have hc4 : mainClkModeBos r ≠ q3_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
        have hd1 : mainClkModeBos r_prev ≠ q2_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r_prev) (isClkModeBos_qModeBos _ _ _)
        have hd2 : mainClkModeBos r_prev ≠ q1_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r_prev) (isClkModeBos_qModeBos _ _ _)
        have hd3 : mainClkModeBos r_prev ≠ q4_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r_prev) (isClkModeBos_qModeBos _ _ _)
        have hd4 : mainClkModeBos r_prev ≠ q3_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r_prev) (isClkModeBos_qModeBos _ _ _)
        obtain ⟨hr_c, hr_p, hr_q2, hr_q1, hr_q4, hr_q3, hrev⟩ :=
          update6_rev hc_ne.symm hq21 hq43 h24 h23 h14 h13 hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4
            (hrp_c x) (hrp_r x) (hrp_q_occ x a) (hrp_q_unocc x a (x a) h1_adv)
            (hrp_q_occ x b) (hrp_q_unocc x b (x b) h2_adv) hupd0
        have hres6 := energy_eq_of_update6 ε hc_ne hq21.symm hq43.symm h13 h14 h23 h24 hd2 hd1 hd4 hd3 hc2 hc1 hc4 hc3
          hr_c hr_p hr_q2 hr_q1 hr_q4 hr_q3 hrev (by rw [hE_enc, hE_enc])
        dsimp only [f6]
        rw [hclk_r, ite_eq_left hres6,
            bos6w_op_mulVec _ _ _ _ _ _ _ hc_ne hq21.symm hq43.symm h13 h14 h23 h24 hd2 hd1 hd4 hd3 hc2 hc1 hc4 hc3,
            ite_eq_left ⟨hr_c, hr_p, hr_q2, hr_q1, hr_q4, hr_q3⟩, ← hrev, w6w_symm]
        have hw_ev := w6w_eval_step_fwd V t_prev a b hab x (x a) (x b) hst
        dsimp only at hw_ev
        have hrs1 : (⟨n + t_prev.val, by omega⟩ : Fin M).succ = r :=
          Fin.ext (by simp [t_prev]; omega)
        have hrs0 : (⟨n + t_prev.val, by omega⟩ : Fin M).castSucc = r_prev :=
          Fin.ext (by simp [r_prev, t_prev]; omega)
        have hval1 : n + t_prev.val + 1 = r.val := by simp [t_prev]; omega
        have hval2 : M - (n + t_prev.val) = M + 1 - r.val := by simp [t_prev]; omega
        rw [hrs1, hrs0, hval1, hval2, ite_eq_left ⟨rfl, rfl⟩] at hw_ev
        rw [hw_ev, Finset.sum_eq_single x]
        · rw [stepGateMat_CZ_diag_star V.circ t_prev a b hab hst x, smul_smul]
        · intro y _ hyx
          have h0 : (stepGateMat V.circ t_prev)ᴴ y x = 0 := by
            rw [Matrix.conjTranspose_apply, stepGateMat_CZ_eq_zero_of_ne V.circ t_prev a b hab hst hyx.symm, star_zero]
          rw [h0, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      | H a | T a | Xfer a src dst =>
        all_goals
          have h1q : V.circ.steps t_prev = BankedGate.H a ∨ V.circ.steps t_prev = BankedGate.T a ∨
              ∃ src dst, V.circ.steps t_prev = BankedGate.Xfer a src dst := by
            first | exact Or.inl hst | exact Or.inr (Or.inl hst) | exact Or.inr (Or.inr ⟨src, dst, hst⟩)
          have hadv : V.circ.genOf t_prev.succ a ≠ V.circ.genOf t_prev.castSucc a := fun h => by
            have := V.circ.hgen_step t_prev a; rw [h, hst] at this; simp [BankedGate.actsOn] at this
          have hoth_a : ∀ j' : Fin n, j' ≠ a → V.circ.genOf t_prev.succ j' = V.circ.genOf t_prev.castSucc j' := fun j' hja =>
            Fin.ext (by have := V.circ.hgen_step t_prev j'; rw [hst] at this; simp [BankedGate.actsOn, hja] at this; exact this)
          have hS6_0 : ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N, f6 (mainClkModeBos r_prev) q1 q2 q3 q4 = 0 := by
            refine Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun q2 _ =>
              Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun q4 _ => ?_
            by_contra h0
            obtain ⟨_, _, t', j2, j4, rail1, rail3, hne24, hc, _, hq1, hq2, hq3, hq4, _, _⟩ :=
              hf6_nz (mainClkModeBos r_prev) q1 q2 q3 q4 h0
            have ht'_eq : t' = t_prev.castSucc := Fin.ext (by have := congrArg Fin.val (mainClkModeBos_inj hc); simp [r_prev, t_prev] at this ⊢; omega)
            rw [ht'_eq] at hq1 hq3; rw [← htp_succ] at hq2 hq4
            have hw_nz : w6w V.circ (mainClkModeBos r_prev) (clkOfBos r x) q1 q2 q3 q4 ≠ 0 := fun hz => h0 (by simp [f6, hz])
            obtain ⟨_, _, α1, α2, α3, α4, _, _, hη1, hη2, hη3, hη4, _, _, _, hcz⟩ := w6w_ne_zero_elim V hw_nz
            by_cases h2a : j2 = a
            · have h4a : j4 ≠ a := by rw [← h2a]; exact hne24.symm
              have hgen4 := hoth_a j4 h4a
              have c3 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη3
              have c4 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη4
              rw [hq3, chanBos_qModeBos] at c3; rw [hq4, hgen4, chanBos_qModeBos] at c4
              exact bosBankOrb_ne_cz_pair _ rail3 (x j4) c3 c4 (by
                rcases hcz with ⟨_, _, h3c, h4c⟩ | ⟨_, _, h3c, h4c⟩
                · exact Or.inr (Or.inr (Or.inl ⟨h3c, h4c⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨h3c, h4c⟩)))
            · have hgen2 := hoth_a j2 h2a
              have c1 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη1
              have c2 := chanBos_eq_of_etaBos_ne_zero V.circ hM_pos hη2
              rw [hq1, chanBos_qModeBos] at c1; rw [hq2, hgen2, chanBos_qModeBos] at c2
              exact bosBankOrb_ne_cz_pair _ rail1 (x j2) c1 c2 (by
                rcases hcz with ⟨h1c, h2c, _, _⟩ | ⟨h1c, h2c, _, _⟩
                · exact Or.inl ⟨h1c, h2c⟩
                · exact Or.inr (Or.inl ⟨h1c, h2c⟩))
          dsimp only [F_slice]; rw [hS6_0, add_zero]
          let q2_0 := qModeBos a (V.circ.genOf t_prev.succ a) (x a)
          let q1_f := qModeBos a (V.circ.genOf t_prev.castSucc a) false
          let q1_t := qModeBos a (V.circ.genOf t_prev.castSucc a) true
          have hq1_ne : q1_f ≠ q1_t := fun h => by have := (qModeBos_inj h).2.2; cases this
          have hS4_pair : ∑ q1 : Fin N, ∑ q2 : Fin N, f4 (mainClkModeBos r_prev) q1 q2 =
              f4 (mainClkModeBos r_prev) q1_f q2_0 + f4 (mainClkModeBos r_prev) q1_t q2_0 := by
            refine sum_pair_eq_add (f4 (mainClkModeBos r_prev)) q1_f q1_t q2_0 q2_0 hq1_ne fun q1 q2 => ?_
            by_cases h0 : f4 (mainClkModeBos r_prev) q1 q2 = 0
            · exact Or.inr (Or.inr h0)
            · obtain ⟨_, _, t', j, rail1, hc, _, hq1, hq2, hoth⟩ := hf4_nz (mainClkModeBos r_prev) q1 q2 h0
              have ht'_eq : t' = t_prev.castSucc := Fin.ext (by have := congrArg Fin.val (mainClkModeBos_inj hc); simp [r_prev, t_prev] at this ⊢; omega)
              rw [ht'_eq] at hq1 hoth; rw [← htp_succ] at hq2 hoth
              have hja : j = a := by by_contra hne; exact hadv (hoth a (Ne.symm hne)).symm
              subst hja
              cases rail1
              · exact Or.inl ⟨hq1, hq2⟩
              · exact Or.inr (Or.inl ⟨hq1, hq2⟩)
          rw [hS4_pair]
          have heval_rail : ∀ rail1 : Bool,
              f4 (mainClkModeBos r_prev) (qModeBos a (V.circ.genOf t_prev.castSucc a) rail1) q2_0 =
                (((effKrawtchoukScaleBos V.circ *
                  Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) *
                (stepGateMat V.circ t_prev)ᴴ (Function.update x a rail1) x) •
                (fockBasisVec (encBos V.circ r_prev (Function.update x a rail1))).ofLp := by
            intro rail1
            let y := Function.update x a rail1
            let q1_r := qModeBos a (V.circ.genOf t_prev.castSucc a) rail1
            have hy_upd : Function.update y a (x a) = x := by
              funext q
              by_cases hqa : q = a
              · subst hqa; simp [y]
              · simp [y, Function.update_of_ne hqa]
            have hupd0 := encBos_stage2_oneQubit V.circ hrp_ge hrp_lt a (x a) y
              (fun j hj => by
                have heq1 : (⟨r_prev.val + 1 - n, by omega⟩ : Fin (L_circ + 1)) = t_prev.succ := Fin.ext (by simp [r_prev, t_prev]; omega)
                rw [heq1, ← htp_cast]; exact hoth_a j hj)
              (by have heq1 : (⟨r_prev.val + 1 - n, by omega⟩ : Fin (L_circ + 1)) = t_prev.succ := Fin.ext (by simp [r_prev, t_prev]; omega)
                  rw [heq1, ← htp_cast]; exact hadv)
            have heq1 : (⟨r_prev.val + 1 - n, by omega⟩ : Fin (L_circ + 1)) = t_prev.succ := Fin.ext (by simp [r_prev, t_prev]; omega)
            rw [hrp_succ, hy_upd, heq1, ← htp_cast] at hupd0
            have hya : y a = rail1 := Function.update_self a rail1 x
            rw [hya] at hupd0
            have hq21 : q2_0 ≠ q1_r := fun h => hadv (qModeBos_inj h).2.1
            have hne_cq : ∀ (c : Fin N) (q : Fin N), isClkModeBos c = true → isClkModeBos q = false → c ≠ q :=
              fun c q hc hq h => by rw [h, hq] at hc; cases hc
            have hc1 : mainClkModeBos r ≠ q2_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
            have hc2 : mainClkModeBos r ≠ q1_r := hne_cq _ _ (isClkModeBos_mainClkModeBos r) (isClkModeBos_qModeBos _ _ _)
            have hd1 : mainClkModeBos r_prev ≠ q2_0 := hne_cq _ _ (isClkModeBos_mainClkModeBos r_prev) (isClkModeBos_qModeBos _ _ _)
            have hd2 : mainClkModeBos r_prev ≠ q1_r := hne_cq _ _ (isClkModeBos_mainClkModeBos r_prev) (isClkModeBos_qModeBos _ _ _)
            have hy_occ : encBos V.circ r_prev y q1_r = true := by
              have h := hrp_q_occ y a; rwa [hya] at h
            obtain ⟨hr_c, hr_p, hr_q2, hr_q1, hrev⟩ :=
              update4_rev hc_ne.symm hq21 hc1 hc2 hd1 hd2
                (hrp_c y) (hrp_r y) hy_occ (hrp_q_unocc y a (x a) hadv) hupd0
            have hres4 := energy_eq_of_update4 ε hc_ne hq21.symm hd2 hd1 hc2 hc1
              hr_c hr_p hr_q2 hr_q1 hrev (by rw [hE_enc, hE_enc])
            dsimp only [f4]
            rw [hclk_r, ite_eq_left hres4, bos4w_op_mulVec _ _ _ _ _ hc_ne hq21.symm hd2 hd1 hc2 hc1,
                ite_eq_left ⟨hr_c, hr_p, hr_q2, hr_q1⟩, ← hrev, w4w_conj_symm]
            have hw_ev := w4w_eval_step_fwd V t_prev a y (x a) h1q
            dsimp only at hw_ev
            have hrs1 : (⟨n + t_prev.val, by omega⟩ : Fin M).succ = r :=
              Fin.ext (by simp [t_prev]; omega)
            have hrs0 : (⟨n + t_prev.val, by omega⟩ : Fin M).castSucc = r_prev :=
              Fin.ext (by simp [r_prev, t_prev]; omega)
            have hval1 : n + t_prev.val + 1 = r.val := by simp [t_prev]; omega
            have hval2 : M - (n + t_prev.val) = M + 1 - r.val := by simp [t_prev]; omega
            rw [hrs1, hrs0, hval1, hval2, hya, hy_upd] at hw_ev
            rw [hw_ev, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
            rfl
          rw [heval_rail false, heval_rail true,
              sum_eq_bool_update a x _ (fun y hy => by
                have h0 : (stepGateMat V.circ t_prev)ᴴ y x = 0 := by
                  rw [Matrix.conjTranspose_apply,
                      stepGateMat_oneQubit_eq_zero_of_ne V.circ t_prev a h1q (by obtain ⟨q, hqa, hne⟩ := hy; exact ⟨q, hqa, hne.symm⟩),
                      star_zero]
                rw [h0, zero_smul]),
              smul_add, smul_smul, smul_smul]
    -- Helper: F_slice c_out = 0 for all c_out outside {mainClk (r+1), mainClk (r-1)}!
    have hslice_zero_of : ∀ c_out : Fin N,
        (∀ h : r.val < n + L_circ, c_out ≠ mainClkModeBos ⟨r.val + 1, by omega⟩) →
        (∀ h : n < r.val, c_out ≠ mainClkModeBos ⟨r.val - 1, by omega⟩) →
        F_slice c_out = 0 := by
      intro c_out hnf hnb
      have h4z : ∑ q1 : Fin N, ∑ q2 : Fin N, f4 c_out q1 q2 = 0 := by
        refine Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun q2 _ => ?_
        by_contra h0
        obtain ⟨_, _, t', _, _, hc, hstep, _⟩ := hf4_nz c_out q1 q2 h0
        rcases hstep with hup | hdn
        · have hlt : r.val < n + L_circ := by have := t'.isLt; omega
          exact hnf hlt (by rw [hc]; congr 1; exact Fin.ext (by simp; omega))
        · have hgt : n < r.val := by omega
          exact hnb hgt (by rw [hc]; congr 1; exact Fin.ext (by simp; omega))
      have h6z : ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N, f6 c_out q1 q2 q3 q4 = 0 := by
        refine Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun q2 _ =>
          Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun q4 _ => ?_
        by_contra h0
        obtain ⟨_, _, t', _, _, _, _, _, hc, hstep, _⟩ := hf6_nz c_out q1 q2 q3 q4 h0
        rcases hstep with hup | hdn
        · have hlt : r.val < n + L_circ := by have := t'.isLt; omega
          exact hnf hlt (by rw [hc]; congr 1; exact Fin.ext (by simp; omega))
        · have hgt : n < r.val := by omega
          exact hnb hgt (by rw [hc]; congr 1; exact Fin.ext (by simp; omega))
      dsimp only [F_slice]; rw [h4z, h6z, add_zero]
    -- Now combine forward and backward slices!
    by_cases hlt : r.val < n + L_circ
    · by_cases hgt : n < r.val
      · rw [dite_eq_left ⟨hr1, hlt⟩, dite_eq_left ⟨hgt, hr2⟩]
        let c_f : Fin N := mainClkModeBos (n := n) (L_circ := L_circ) ⟨r.val + 1, by omega⟩
        let c_b : Fin N := mainClkModeBos (n := n) (L_circ := L_circ) ⟨r.val - 1, by omega⟩
        have hfb_ne : c_f ≠ c_b := fun h => by have := congrArg Fin.val (mainClkModeBos_inj h); simp [c_f, c_b] at this; omega
        rw [← hslice_fwd hlt, ← hslice_bwd hgt, ← Finset.sum_pair (f := F_slice) hfb_ne]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact hslice_zero_of c (fun _ => hc.1) (fun _ => hc.2)
      · rw [dite_eq_left ⟨hr1, hlt⟩, dite_eq_right (by omega), add_zero, ← hslice_fwd hlt]
        rw [Finset.sum_eq_single (mainClkModeBos ⟨r.val + 1, by omega⟩)]
        · intro c _ hc; exact hslice_zero_of c (fun _ => hc) (fun h => absurd h hgt)
        · intro h; exact absurd (Finset.mem_univ _) h
    · have hgt : n < r.val := by have := V.hL_odd; omega
      rw [dite_eq_right (by omega), dite_eq_left ⟨hgt, hr2⟩, zero_add, ← hslice_bwd hgt]
      rw [Finset.sum_eq_single (mainClkModeBos ⟨r.val - 1, by omega⟩)]
      · intro c _ hc; exact hslice_zero_of c (fun h => absurd h hlt) (fun _ => hc)
      · intro h; exact absurd (Finset.mem_univ _) h
  · -- Off Stage 2: BOTH S4 and S6 vanish completely!
    rw [dite_eq_right (fun h => hr_s2 ⟨h.1, le_of_lt h.2⟩),
        dite_eq_right (fun h => hr_s2 ⟨le_of_lt h.1, h.2⟩), add_zero]
    have h4z : ∑ c_out : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N, f4 c_out q1 q2 = 0 := by
      refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun q2 _ => ?_
      by_contra h0; obtain ⟨h1, h2, _⟩ := hf4_nz c_out q1 q2 h0; exact hr_s2 ⟨h1, h2⟩
    have h6z : ∑ c_out : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N, f6 c_out q1 q2 q3 q4 = 0 := by
      refine Finset.sum_eq_zero fun c_out _ => Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun q2 _ =>
        Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun q4 _ => ?_
      by_contra h0; obtain ⟨h1, h2, _⟩ := hf6_nz c_out q1 q2 q3 q4 h0; exact hr_s2 ⟨h1, h2⟩
    rw [h4z, h6z, add_zero]

set_option maxHeartbeats 800000 in
/-- **Exact Tridiagonal Krawtchouk Action of `resPart ε (fixedBosonImpurity12 ...)` on `bosStageVec V r`**:
    Combines 3-wave Stage 1/3 transitions and 4-wave/6-wave Stage 2 gate transitions into
    the exact Krawtchouk chain operator across all `M + 1 = L_circ + 2n + 1` steps! -/
theorem resPart_fixedBosonImpurity12_mulVec_bosStageVec {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (k : Fin (modesBos n L_circ) → ℕ) (E_tot : ℕ)
    (hk_sep : ∀ c q1 q2 q3 : Fin (modesBos n L_circ), isClkModeBos c = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false → isClkModeBos q3 = false →
      k q1 + k q2 + k q3 < k c)
    (hk_3w : ∀ c_out c_in q : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true → isClkModeBos q = false →
      (((k c_out : ℤ) + k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i = negClkForm V.circ c_in i + modeLinFormBos V.circ q i) ∧
       ((k c_out : ℤ) - k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i + modeLinFormBos V.circ q i = negClkForm V.circ c_in i)))
    (hk_4w : ∀ c_out c_in q1 q2 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      (((k c_out : ℤ) - k c_in) + ((k q1 : ℤ) - k q2) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i))
    (hk_6w : ∀ c_out c_in q1 q2 q3 q4 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      isClkModeBos q3 = false → isClkModeBos q4 = false →
      (((k c_out : ℤ) - k c_in) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          (modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) +
          (modeLinFormBos V.circ q3 i - modeLinFormBos V.circ q4 i)))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (hE_const : ∀ r' x', fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encBos V.circ r' x') = (E_tot : ℝ) * Δ_det)
    (r : Fin (totalStepsBos n L_circ + 1)) :
    let M := totalStepsBos n L_circ
    let ε : Fin (modesBos n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    resPart ε (fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)) *ᵥ bosStageVec V r =
      (if hfwd : r.val < M then
        ((effKrawtchoukScaleBos V.circ *
          Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
          bosStageVec V ⟨r.val + 1, by omega⟩
       else 0) +
      (if hbwd : 0 < r.val then
        ((effKrawtchoukScaleBos V.circ *
          Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
          bosStageVec V ⟨r.val - 1, by omega⟩
       else 0) := by
  intro M ε
  have hM_def : M = 2 * n + L_circ := rfl
  let N := modesBos n L_circ
  let S3c : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    ∑ c_out : Fin N, ∑ q : Fin N, ∑ c_in : Fin N,
      if ε c_out + ε q - ε c_in = 0 then
        w3w V.circ c_out q c_in • ((bosonAnnih c_out)ᴴ * (bosonAnnih q)ᴴ * bosonAnnih c_in)
      else 0
  let S3a : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    ∑ c_out : Fin N, ∑ c_in : Fin N, ∑ q : Fin N,
      if ε c_out - ε c_in - ε q = 0 then
        w3w V.circ c_out q c_in • ((bosonAnnih c_out)ᴴ * bosonAnnih c_in * bosonAnnih q)
      else 0
  let S4 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    ∑ c_out : Fin N, ∑ c_in : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N,
      if (ε c_out - ε c_in) + (ε q1 - ε q2) = 0 then
        w4w V.circ c_out c_in q1 q2 • (((bosonAnnih c_out)ᴴ * bosonAnnih c_in) * ((bosonAnnih q1)ᴴ * bosonAnnih q2))
      else 0
  let S6 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    ∑ c_out : Fin N, ∑ c_in : Fin N, ∑ q1 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ q4 : Fin N,
      if (ε c_out - ε c_in) + ((ε q1 - ε q2) + (ε q3 - ε q4)) = 0 then
        w6w V.circ c_out c_in q1 q2 q3 q4 •
          (((bosonAnnih c_out)ᴴ * bosonAnnih c_in) *
            (((bosonAnnih q1)ᴴ * bosonAnnih q2) * ((bosonAnnih q3)ᴴ * bosonAnnih q4)))
      else 0
  have hexp : resPart ε (fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)) =
      (S3c + S3a) + (S4 + S6) := by
    rw [resPart_fixedBosonImpurity12_expand V ε]; abel
  have hterm : ∀ x : Fin n → Bool,
      circuitPrefixU V.circ (stageCircuitStep r) x (fun _ => false) •
        (resPart ε (fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)) *ᵥ
          (fockBasisVec (encBos V.circ r x)).ofLp) =
      circuitPrefixU V.circ (stageCircuitStep r) x (fun _ => false) •
        ((if hfwd : r.val < n ∨ (n + L_circ ≤ r.val ∧ r.val < M) then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              (fockBasisVec (encBos V.circ ⟨r.val + 1, by rcases hfwd with h | ⟨_, h⟩ <;> omega⟩ x)).ofLp
          else if hfwd2 : n ≤ r.val ∧ r.val < n + L_circ then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              ∑ y : Fin n → Bool, stepGateMat V.circ ⟨r.val - n, by omega⟩ y x •
                (fockBasisVec (encBos V.circ ⟨r.val + 1, by omega⟩ y)).ofLp
          else 0) +
         (if hbwd : (0 < r.val ∧ r.val ≤ n) ∨ n + L_circ < r.val then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ x)).ofLp
          else if hbwd2 : n < r.val ∧ r.val ≤ n + L_circ then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              ∑ y : Fin n → Bool, (stepGateMat V.circ ⟨r.val - n - 1, by omega⟩)ᴴ y x •
                (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ y)).ofLp
          else 0)) := by
    intro x
    by_cases hamp : circuitPrefixU V.circ (stageCircuitStep r) x (fun _ => false) = 0
    · simp [hamp]
    · congr 1
      have hrx : r.val ≤ n → x = fun _ => false := fun hrn => by
        have hst0 : stageCircuitStep r = 0 := by
          unfold stageCircuitStep
          by_cases h1 : r.val < n
          · rw [ite_eq_left h1]
          · rw [ite_eq_right h1, dite_eq_left (by omega)]; exact Fin.ext (by simp; omega)
        rw [hst0, circuitPrefixU_zero, Matrix.one_apply] at hamp
        by_contra hne; exact hamp (if_neg hne)
      rw [hexp, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
          resPart_S3_mulVec_encBos V k E_tot hk_sep hk_3w Δ_det hΔ hE_const r x hrx,
          resPart_S4_S6_mulVec_encBos V k E_tot hk_sep hk_4w hk_6w Δ_det hΔ hE_const r x]
      have hfwd_comb :
          (if hfwd : r.val < n ∨ (n + L_circ ≤ r.val ∧ r.val < M) then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              (fockBasisVec (encBos V.circ ⟨r.val + 1, by rcases hfwd with h | ⟨_, h⟩ <;> omega⟩ x)).ofLp
           else 0) +
          (if hfwd2 : n ≤ r.val ∧ r.val < n + L_circ then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              ∑ y : Fin n → Bool, stepGateMat V.circ ⟨r.val - n, by omega⟩ y x •
                (fockBasisVec (encBos V.circ ⟨r.val + 1, by omega⟩ y)).ofLp
           else 0) =
          (if hfwd : r.val < n ∨ (n + L_circ ≤ r.val ∧ r.val < M) then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              (fockBasisVec (encBos V.circ ⟨r.val + 1, by rcases hfwd with h | ⟨_, h⟩ <;> omega⟩ x)).ofLp
          else if hfwd2 : n ≤ r.val ∧ r.val < n + L_circ then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              ∑ y : Fin n → Bool, stepGateMat V.circ ⟨r.val - n, by omega⟩ y x •
                (fockBasisVec (encBos V.circ ⟨r.val + 1, by omega⟩ y)).ofLp
          else 0) := by
        by_cases h1 : r.val < n ∨ (n + L_circ ≤ r.val ∧ r.val < M)
        · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_right (by rcases h1 with h | ⟨h, _⟩ <;> omega), add_zero]
        · rw [dite_eq_right h1, dite_eq_right h1, zero_add]
      have hbwd_comb :
          (if hbwd : (0 < r.val ∧ r.val ≤ n) ∨ n + L_circ < r.val then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ x)).ofLp
           else 0) +
          (if hbwd2 : n < r.val ∧ r.val ≤ n + L_circ then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              ∑ y : Fin n → Bool, (stepGateMat V.circ ⟨r.val - n - 1, by omega⟩)ᴴ y x •
                (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ y)).ofLp
           else 0) =
          (if hbwd : (0 < r.val ∧ r.val ≤ n) ∨ n + L_circ < r.val then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ x)).ofLp
          else if hbwd2 : n < r.val ∧ r.val ≤ n + L_circ then
            ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              ∑ y : Fin n → Bool, (stepGateMat V.circ ⟨r.val - n - 1, by omega⟩)ᴴ y x •
                (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ y)).ofLp
          else 0) := by
        by_cases h1 : (0 < r.val ∧ r.val ≤ n) ∨ n + L_circ < r.val
        · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_right (by rcases h1 with ⟨_, h⟩ | h <;> omega), add_zero]
        · rw [dite_eq_right h1, dite_eq_right h1, zero_add]
      rw [← hfwd_comb, ← hbwd_comb]; abel
  unfold bosStageVec
  rw [Matrix.mulVec_sum]
  have hrew : ∑ x : Fin n → Bool,
      resPart ε (fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)) *ᵥ
        (circuitPrefixU V.circ (stageCircuitStep r) x (fun _ => false) • (fockBasisVec (encBos V.circ r x)).ofLp) =
      ∑ x : Fin n → Bool,
        circuitPrefixU V.circ (stageCircuitStep r) x (fun _ => false) •
          ((if hfwd : r.val < n ∨ (n + L_circ ≤ r.val ∧ r.val < M) then
              ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                (fockBasisVec (encBos V.circ ⟨r.val + 1, by rcases hfwd with h | ⟨_, h⟩ <;> omega⟩ x)).ofLp
            else if hfwd2 : n ≤ r.val ∧ r.val < n + L_circ then
              ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                ∑ y : Fin n → Bool, stepGateMat V.circ ⟨r.val - n, by omega⟩ y x •
                  (fockBasisVec (encBos V.circ ⟨r.val + 1, by omega⟩ y)).ofLp
            else 0) +
           (if hbwd : (0 < r.val ∧ r.val ≤ n) ∨ n + L_circ < r.val then
              ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ x)).ofLp
            else if hbwd2 : n < r.val ∧ r.val ≤ n + L_circ then
              ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                ∑ y : Fin n → Bool, (stepGateMat V.circ ⟨r.val - n - 1, by omega⟩)ᴴ y x •
                  (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ y)).ofLp
            else 0)) :=
    Finset.sum_congr rfl fun x _ => by rw [Matrix.mulVec_smul]; exact hterm x
  rw [hrew]; simp only [smul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases hfwd : r.val < M
    · rw [dite_eq_left hfwd]
      by_cases h13 : r.val < n ∨ (n + L_circ ≤ r.val ∧ r.val < M)
      · simp only [dite_eq_left h13]
        have hst_eq : stageCircuitStep (n := n) (L_circ := L_circ) ⟨r.val + 1, by omega⟩ = stageCircuitStep r := by
          unfold stageCircuitStep
          rcases h13 with h1 | ⟨h3, _⟩
          · rw [ite_eq_left h1]
            by_cases h1' : r.val + 1 < n
            · rw [ite_eq_left (by simp; omega)]
            · rw [ite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]; exact Fin.ext (by simp; omega)
          · rw [ite_eq_right (by simp; omega), dite_eq_right (by simp; omega), ite_eq_right (by omega)]
            by_cases h3' : r.val ≤ n + L_circ
            · rw [dite_eq_left h3']; exact Fin.ext (by simp; omega)
            · rw [dite_eq_right h3']
        rw [hst_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [smul_comm]
      · have h2 : n ≤ r.val ∧ r.val < n + L_circ := by omega
        simp only [dite_eq_right h13, dite_eq_left h2]
        let t : Fin L_circ := ⟨r.val - n, by omega⟩
        have hst_r : stageCircuitStep r = t.castSucc := by
          unfold stageCircuitStep; rw [ite_eq_right (by omega), dite_eq_left (by omega)]; rfl
        have hst_r1 : stageCircuitStep (n := n) (L_circ := L_circ) ⟨r.val + 1, by omega⟩ = t.succ := by
          unfold stageCircuitStep; rw [ite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]; exact Fin.ext (by simp [t]; omega)
        rw [hst_r, hst_r1, Finset.smul_sum]
        calc ∑ x : Fin n → Bool,
              circuitPrefixU V.circ t.castSucc x (fun _ => false) •
                (((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                  ∑ y : Fin n → Bool, stepGateMat V.circ t y x • (fockBasisVec (encBos V.circ ⟨r.val + 1, by omega⟩ y)).ofLp)
            = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
                (((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) *
                  (stepGateMat V.circ t y x * circuitPrefixU V.circ t.castSucc x (fun _ => false))) •
                  (fockBasisVec (encBos V.circ ⟨r.val + 1, by omega⟩ y)).ofLp := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.smul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun y _ => by rw [smul_smul, smul_smul]; congr 1; ring
          _ = ∑ y : Fin n → Bool,
                (((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) *
                  (∑ x : Fin n → Bool, stepGateMat V.circ t y x * circuitPrefixU V.circ t.castSucc x (fun _ => false))) •
                  (fockBasisVec (encBos V.circ ⟨r.val + 1, by omega⟩ y)).ofLp := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum, Finset.sum_smul]
          _ = ∑ y : Fin n → Bool,
                ((effKrawtchoukScaleBos V.circ * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                  (circuitPrefixU V.circ t.succ y (fun _ => false) • (fockBasisVec (encBos V.circ ⟨r.val + 1, by omega⟩ y)).ofLp) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              have hmul : (∑ x : Fin n → Bool, stepGateMat V.circ t y x * circuitPrefixU V.circ t.castSucc x (fun _ => false)) =
                  circuitPrefixU V.circ t.succ y (fun _ => false) := by
                change (stepGateMat V.circ t * circuitPrefixU V.circ t.castSucc) y (fun _ => false) = _
                rw [circuitPrefixU_step V.circ t]
              rw [hmul, smul_smul]
    · simp only [dite_eq_right hfwd, dite_eq_right (show ¬(r.val < n ∨ (n + L_circ ≤ r.val ∧ r.val < M)) by omega),
        dite_eq_right (show ¬(n ≤ r.val ∧ r.val < n + L_circ) by omega), smul_zero, Finset.sum_const_zero]
  · by_cases hbwd : 0 < r.val
    · rw [dite_eq_left hbwd]
      by_cases h13 : (0 < r.val ∧ r.val ≤ n) ∨ n + L_circ < r.val
      · simp only [dite_eq_left h13]
        have hst_eq : stageCircuitStep (n := n) (L_circ := L_circ) ⟨r.val - 1, by omega⟩ = stageCircuitStep r := by
          rcases h13 with ⟨_, h1⟩ | h3
          · unfold stageCircuitStep
            rw [ite_eq_left (by simp; omega)]
            by_cases h1' : r.val < n
            · rw [ite_eq_left h1']
            · rw [ite_eq_right h1', dite_eq_left (by omega)]; exact Fin.ext (by simp; omega)
          · have hR : stageCircuitStep r = Fin.last L_circ := by
              unfold stageCircuitStep; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
            have hL : stageCircuitStep (n := n) (L_circ := L_circ) ⟨r.val - 1, by omega⟩ = Fin.last L_circ := by
              unfold stageCircuitStep; rw [ite_eq_right (by simp; omega)]
              by_cases h3' : r.val - 1 ≤ n + L_circ
              · rw [dite_eq_left (by simp; omega)]; exact Fin.ext (by simp; omega)
              · rw [dite_eq_right (by simp; omega)]
            exact hL.trans hR.symm
        rw [hst_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [smul_comm]
      · have h2 : n < r.val ∧ r.val ≤ n + L_circ := by omega
        simp only [dite_eq_right h13, dite_eq_left h2]
        let t_prev : Fin L_circ := ⟨r.val - n - 1, by omega⟩
        have hst_r : stageCircuitStep r = t_prev.succ := by
          unfold stageCircuitStep; rw [ite_eq_right (by omega), dite_eq_left (by omega)]; exact Fin.ext (by simp [t_prev]; omega)
        have hst_r1 : stageCircuitStep (n := n) (L_circ := L_circ) ⟨r.val - 1, by omega⟩ = t_prev.castSucc := by
          unfold stageCircuitStep; rw [ite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]; exact Fin.ext (by simp [t_prev]; omega)
        rw [hst_r, hst_r1, Finset.smul_sum]
        calc ∑ x : Fin n → Bool,
              circuitPrefixU V.circ t_prev.succ x (fun _ => false) •
                (((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                  ∑ y : Fin n → Bool, (stepGateMat V.circ t_prev)ᴴ y x • (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ y)).ofLp)
            = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
                (((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) *
                  ((stepGateMat V.circ t_prev)ᴴ y x * circuitPrefixU V.circ t_prev.succ x (fun _ => false))) •
                  (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ y)).ofLp := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.smul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun y _ => by rw [smul_smul, smul_smul]; congr 1; ring
          _ = ∑ y : Fin n → Bool,
                (((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) *
                  (∑ x : Fin n → Bool, (stepGateMat V.circ t_prev)ᴴ y x * circuitPrefixU V.circ t_prev.succ x (fun _ => false))) •
                  (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ y)).ofLp := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum, Finset.sum_smul]
          _ = ∑ y : Fin n → Bool,
                ((effKrawtchoukScaleBos V.circ * Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
                  (circuitPrefixU V.circ t_prev.castSucc y (fun _ => false) • (fockBasisVec (encBos V.circ ⟨r.val - 1, by omega⟩ y)).ofLp) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              have hmul : (∑ x : Fin n → Bool, (stepGateMat V.circ t_prev)ᴴ y x * circuitPrefixU V.circ t_prev.succ x (fun _ => false)) =
                  circuitPrefixU V.circ t_prev.castSucc y (fun _ => false) := by
                change ((stepGateMat V.circ t_prev)ᴴ * circuitPrefixU V.circ t_prev.succ) y (fun _ => false) = _
                rw [circuitPrefixU_step_adj V.circ t_prev]
              rw [hmul, smul_smul]
    · simp only [dite_eq_right hbwd, dite_eq_right (show ¬((0 < r.val ∧ r.val ≤ n) ∨ n + L_circ < r.val) by omega),
        dite_eq_right (show ¬(n < r.val ∧ r.val ≤ n + L_circ) by omega), smul_zero, Finset.sum_const_zero]

/-- Exact 3-stage Krawtchouk trajectory `bosonTraj V E_enc ω t` inside the resonant subspace. -/
noncomputable def bosonTraj {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (E_enc ω t : ℝ) : (Fin (modesBos n L_circ) → Bool) → ℂ :=
  ∑ r : Fin (totalStepsBos n L_circ + 1),
    (Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) * krawtchoukVec (totalStepsBos n L_circ) (ω * t) r) •
      bosStageVec V r

private lemma bosonTraj_zero {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ) (E_enc ω : ℝ) :
    bosonTraj V E_enc ω 0 = bosStageVec V 0 := by
  unfold bosonTraj
  rw [Finset.sum_eq_single (0 : Fin (totalStepsBos n L_circ + 1))]
  · simp [krawtchoukVec]
  · intro r _ hr
    have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
    have hkv0 : krawtchoukVec (totalStepsBos n L_circ) (ω * 0) r = 0 := by
      unfold krawtchoukVec; simp [hr0]
    rw [hkv0, mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma H0_diag_mulVec_bosonTraj {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (k : Fin (modesBos n L_circ) → ℕ) (E_tot : ℕ) (Δ_det ω t : ℝ)
    (hE_const : ∀ r' x', fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encBos V.circ r' x') = (E_tot : ℝ) * Δ_det) :
    let ε : Fin (modesBos n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    let E_enc : ℝ := (E_tot : ℝ) * Δ_det
    Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ)) *ᵥ bosonTraj V E_enc ω t =
      (E_enc : ℂ) • bosonTraj V E_enc ω t := by
  intro ε E_enc
  unfold bosonTraj bosStageVec
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mulVec_smul, smul_comm]
  congr 1
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_smul, smul_comm]
  congr 1
  ext cfg
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : cfg = encBos V.circ r x
  · subst h; rw [hE_const r x]
  · simp [fockBasisVec, h]

private lemma resPart_fixedBosonImpurity12_mulVec_bosonTraj {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (k : Fin (modesBos n L_circ) → ℕ) (E_tot : ℕ)
    (hk_sep : ∀ c q1 q2 q3 : Fin (modesBos n L_circ), isClkModeBos c = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false → isClkModeBos q3 = false →
      k q1 + k q2 + k q3 < k c)
    (hk_3w : ∀ c_out c_in q : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true → isClkModeBos q = false →
      (((k c_out : ℤ) + k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i = negClkForm V.circ c_in i + modeLinFormBos V.circ q i) ∧
       ((k c_out : ℤ) - k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i + modeLinFormBos V.circ q i = negClkForm V.circ c_in i)))
    (hk_4w : ∀ c_out c_in q1 q2 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      (((k c_out : ℤ) - k c_in) + ((k q1 : ℤ) - k q2) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i))
    (hk_6w : ∀ c_out c_in q1 q2 q3 q4 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      isClkModeBos q3 = false → isClkModeBos q4 = false →
      (((k c_out : ℤ) - k c_in) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          (modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) +
          (modeLinFormBos V.circ q3 i - modeLinFormBos V.circ q4 i)))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (hE_const : ∀ r' x', fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encBos V.circ r' x') = (E_tot : ℝ) * Δ_det)
    (E_enc ω t : ℝ) :
    let M := totalStepsBos n L_circ
    let ε : Fin (modesBos n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    resPart ε (fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)) *ᵥ bosonTraj V E_enc ω t =
      (effKrawtchoukScaleBos V.circ : ℂ) •
        ∑ r : Fin (M + 1),
          (Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
            (krawtchoukMatrix M *ᵥ krawtchoukVec M (ω * t)) r) •
            bosStageVec V r := by
  intro M ε
  set ph : ℂ := Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ))))
  set kv : Fin (M + 1) → ℂ := krawtchoukVec M (ω * t)
  set sc : ℂ := (effKrawtchoukScaleBos V.circ : ℂ)
  have hL : resPart ε (fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)) *ᵥ bosonTraj V E_enc ω t =
      (∑ r : Fin (M + 1), if h : r.val < M then
        (sc * ph * kv r * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℂ)) •
          bosStageVec V ⟨r.val + 1, by omega⟩ else 0) +
      (∑ r : Fin (M + 1), if h : 0 < r.val then
        (sc * ph * kv r * (Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℂ)) •
          bosStageVec V ⟨r.val - 1, by omega⟩ else 0) := by
    unfold bosonTraj
    rw [Matrix.mulVec_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mulVec_smul,
        resPart_fixedBosonImpurity12_mulVec_bosStageVec V k E_tot hk_sep hk_3w hk_4w hk_6w Δ_det hΔ hE_const r,
        smul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs with h
      · rw [smul_smul]; congr 1; push_cast; ring
      · simp
    · split_ifs with h
      · rw [smul_smul]; congr 1; push_cast; ring
      · simp
  rw [hL]
  have hfwd_re :
      (∑ r : Fin (M + 1), if h : r.val < M then
        (sc * ph * kv r * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℂ)) •
          bosStageVec V ⟨r.val + 1, by omega⟩ else 0) =
      ∑ r' : Fin (M + 1), if h : 0 < r'.val then
        (sc * ph * kv ⟨r'.val - 1, by omega⟩ *
          (Real.sqrt ((r'.val : ℝ) * ((M + 1 - r'.val : ℕ) : ℝ)) : ℂ)) •
          bosStageVec V r' else 0 := by
    have h1 : ∀ r : Fin (M + 1),
        (if h : r.val < M then
          (sc * ph * kv r * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℂ)) •
            bosStageVec V ⟨r.val + 1, by omega⟩ else 0) =
        ∑ r' : Fin (M + 1), if h : r.val + 1 = r'.val then
          (sc * ph * kv r * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℂ)) •
            bosStageVec V r' else 0 := fun r => by
      by_cases h : r.val < M
      · rw [dite_eq_left h, Finset.sum_eq_single (⟨r.val + 1, by omega⟩ : Fin (M + 1))]
        · simp
        · intro r' _ hne; rw [dite_eq_right (fun heq => hne (Fin.ext (by simp; omega)))]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dite_eq_right h]; symm; refine Finset.sum_eq_zero fun r' _ => ?_
        rw [dite_eq_right (by have := r'.isLt; omega)]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    by_cases h : 0 < r'.val
    · rw [dite_eq_left h, Finset.sum_eq_single (⟨r'.val - 1, by omega⟩ : Fin (M + 1))]
      · rw [dite_eq_left (by simp; omega)]
        congr 1; congr 1
        have h1' : (⟨r'.val - 1, by omega⟩ : Fin (M + 1)).val + 1 = r'.val := by simp; omega
        have h2' : M - (⟨r'.val - 1, by omega⟩ : Fin (M + 1)).val = M + 1 - r'.val := by simp; omega
        rw [h1', h2']
      · intro r _ hne; rw [dite_eq_right (fun heq => hne (Fin.ext (by simp; omega)))]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dite_eq_right h]; refine Finset.sum_eq_zero fun r _ => ?_
      rw [dite_eq_right (by omega)]
  have hbwd_re :
      (∑ r : Fin (M + 1), if h : 0 < r.val then
        (sc * ph * kv r * (Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℂ)) •
          bosStageVec V ⟨r.val - 1, by omega⟩ else 0) =
      ∑ r' : Fin (M + 1), if h : r'.val < M then
        (sc * ph * kv ⟨r'.val + 1, by omega⟩ *
          (Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((M - r'.val : ℕ) : ℝ)) : ℂ)) •
          bosStageVec V r' else 0 := by
    have h1 : ∀ r : Fin (M + 1),
        (if h : 0 < r.val then
          (sc * ph * kv r * (Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℂ)) •
            bosStageVec V ⟨r.val - 1, by omega⟩ else 0) =
        ∑ r' : Fin (M + 1), if h : r.val = r'.val + 1 then
          (sc * ph * kv r * (Real.sqrt ((r.val : ℝ) * ((M + 1 - r.val : ℕ) : ℝ)) : ℂ)) •
            bosStageVec V r' else 0 := fun r => by
      by_cases h : 0 < r.val
      · rw [dite_eq_left h, Finset.sum_eq_single (⟨r.val - 1, by omega⟩ : Fin (M + 1))]
        · rw [dite_eq_left (by simp; omega)]
        · intro r' _ hne; rw [dite_eq_right (fun heq => hne (Fin.ext (by simp; omega)))]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dite_eq_right h]; symm; refine Finset.sum_eq_zero fun r' _ => ?_
        rw [dite_eq_right (by omega)]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    by_cases h : r'.val < M
    · rw [dite_eq_left h, Finset.sum_eq_single (⟨r'.val + 1, by omega⟩ : Fin (M + 1))]
      · rw [dite_eq_left (by simp)]
        congr 1; congr 1
        have h1' : (⟨r'.val + 1, by omega⟩ : Fin (M + 1)).val = r'.val + 1 := rfl
        have h2' : M + 1 - (⟨r'.val + 1, by omega⟩ : Fin (M + 1)).val = M - r'.val := by simp
        rw [h1', h2']
      · intro r _ hne; rw [dite_eq_right (fun heq => hne (Fin.ext (by simp; omega)))]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dite_eq_right h]; refine Finset.sum_eq_zero fun r _ => ?_
      rw [dite_eq_right (by have := r.isLt; omega)]
  rw [hfwd_re, hbwd_re, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [smul_smul]
  have hkm : (krawtchoukMatrix M *ᵥ kv) r' =
      (if h : 0 < r'.val then (Real.sqrt ((r'.val : ℝ) * ((M + 1 - r'.val : ℕ) : ℝ)) : ℂ) * kv ⟨r'.val - 1, by omega⟩ else 0) +
      (if h : r'.val < M then (Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((M - r'.val : ℕ) : ℝ)) : ℂ) * kv ⟨r'.val + 1, by omega⟩ else 0) := by
    change ∑ j : Fin (M + 1), krawtchoukMatrix M r' j * kv j = _
    unfold krawtchoukMatrix
    simp only [Nat.cast_mul]
    have hsplit : ∀ j : Fin (M + 1),
        ((if j.val = r'.val + 1 then (Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((M - r'.val : ℕ) : ℝ)) : ℂ)
          else if r'.val = j.val + 1 then (Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((M - j.val : ℕ) : ℝ)) : ℂ)
          else 0) * kv j) =
        (if r'.val = j.val + 1 then (Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((M - j.val : ℕ) : ℝ)) : ℂ) * kv j else 0) +
        (if j.val = r'.val + 1 then (Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((M - r'.val : ℕ) : ℝ)) : ℂ) * kv j else 0) := fun j => by
      by_cases h1 : j.val = r'.val + 1
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), zero_add]
      · rw [ite_eq_right h1, ite_eq_right h1, add_zero]
        by_cases h2 : r'.val = j.val + 1
        · rw [ite_eq_left h2, ite_eq_left h2]
        · rw [ite_eq_right h2, ite_eq_right h2, zero_mul]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h : 0 < r'.val
      · rw [dite_eq_left h, Finset.sum_eq_single (⟨r'.val - 1, by omega⟩ : Fin (M + 1))]
        · rw [ite_eq_left (by simp; omega)]
          have h1' : (⟨r'.val - 1, by omega⟩ : Fin (M + 1)).val + 1 = r'.val := by simp; omega
          have h2' : M - (⟨r'.val - 1, by omega⟩ : Fin (M + 1)).val = M + 1 - r'.val := by simp; omega
          rw [h1', h2']
        · intro j _ hne; rw [ite_eq_right (fun heq => hne (Fin.ext (by simp; omega)))]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dite_eq_right h]; refine Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega)]
    · by_cases h : r'.val < M
      · rw [dite_eq_left h, Finset.sum_eq_single (⟨r'.val + 1, by omega⟩ : Fin (M + 1))]
        · rw [ite_eq_left rfl]
        · intro j _ hne; rw [ite_eq_right (fun heq => hne (Fin.ext (by simp; omega)))]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dite_eq_right h]; refine Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by have := j.isLt; omega)]
  rw [hkm, mul_add, mul_add, add_smul]
  refine congrArg₂ (· + ·) ?_ ?_ <;> (split_ifs <;> simp; try (congr 1; ring))

private lemma hasDerivAt_bosonTraj_coord {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (k : Fin (modesBos n L_circ) → ℕ) (E_tot : ℕ)
    (hk_sep : ∀ c q1 q2 q3 : Fin (modesBos n L_circ), isClkModeBos c = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false → isClkModeBos q3 = false →
      k q1 + k q2 + k q3 < k c)
    (hk_3w : ∀ c_out c_in q : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true → isClkModeBos q = false →
      (((k c_out : ℤ) + k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i = negClkForm V.circ c_in i + modeLinFormBos V.circ q i) ∧
       ((k c_out : ℤ) - k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i + modeLinFormBos V.circ q i = negClkForm V.circ c_in i)))
    (hk_4w : ∀ c_out c_in q1 q2 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      (((k c_out : ℤ) - k c_in) + ((k q1 : ℤ) - k q2) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i))
    (hk_6w : ∀ c_out c_in q1 q2 q3 q4 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      isClkModeBos q3 = false → isClkModeBos q4 = false →
      (((k c_out : ℤ) - k c_in) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          (modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) +
          (modeLinFormBos V.circ q3 i - modeLinFormBos V.circ q4 i)))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (hE_const : ∀ r' x', fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encBos V.circ r' x') = (E_tot : ℝ) * Δ_det)
    (g t : ℝ) (cfg : Fin (modesBos n L_circ) → Bool) :
    let ε : Fin (modesBos n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    let E_enc : ℝ := (E_tot : ℝ) * Δ_det
    let H₀_diag : Matrix (Fin (modesBos n L_circ) → Bool) (Fin (modesBos n L_circ) → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
    let H_res := H₀_diag + (g : ℂ) • resPart ε (fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ))
    HasDerivAt (fun s : ℝ => bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) s cfg)
      ((((-I) • H_res) *ᵥ bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) t) cfg) t := by
  intro ε E_enc H₀_diag H_res
  let M := totalStepsBos n L_circ
  set ω_eff : ℝ := g * effKrawtchoukScaleBos V.circ
  have hphase_deriv :
      HasDerivAt (fun s : ℝ => Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))))
        ((-(I * (E_enc : ℂ))) * Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ))))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(I * ((E_enc : ℂ) * (s : ℂ)))) (-(I * (E_enc : ℂ))) t := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(I * (E_enc : ℂ)))
      convert h1 using 1
      · funext s; simp [Complex.ofRealCLM_apply]; ring
      · simp
    simpa [mul_comm] using hlin.cexp
  have hkv_deriv : ∀ r : Fin (M + 1),
      HasDerivAt (fun s : ℝ => krawtchoukVec M (ω_eff * s) r)
        ((ω_eff : ℂ) * ((((-I) • krawtchoukMatrix M) *ᵥ krawtchoukVec M (ω_eff * t)) r)) t := by
    intro r
    have hmul : HasDerivAt (fun s : ℝ => ω_eff * s) ω_eff t := by
      simpa using (hasDerivAt_id t).const_mul ω_eff
    have hcomp := (hasDerivAt_krawtchoukVec_coord M (ω_eff * t) r).scomp t hmul
    exact hcomp.congr_deriv (by rw [Complex.real_smul])
  have hsum :
      HasDerivAt
        (fun s : ℝ => ∑ r : Fin (M + 1),
          Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))) *
            krawtchoukVec M (ω_eff * s) r * bosStageVec V r cfg)
        (∑ r : Fin (M + 1),
          (((-(I * (E_enc : ℂ))) * Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
              krawtchoukVec M (ω_eff * t) r +
            Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
              ((ω_eff : ℂ) * ((((-I) • krawtchoukMatrix M) *ᵥ krawtchoukVec M (ω_eff * t)) r))) *
            bosStageVec V r cfg)) t := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    exact (hphase_deriv.fun_mul (hkv_deriv r)).mul_const (bosStageVec V r cfg)
  have hfun_eq : (fun s : ℝ => bosonTraj V E_enc ω_eff s cfg) =
      (fun s : ℝ => ∑ r : Fin (M + 1),
        Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))) *
          krawtchoukVec M (ω_eff * s) r * bosStageVec V r cfg) := by
    funext s; simp only [bosonTraj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M]
  rw [hfun_eq]
  convert hsum using 1
  dsimp only [H_res]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      H0_diag_mulVec_bosonTraj V k E_tot Δ_det ω_eff t hE_const,
      resPart_fixedBosonImpurity12_mulVec_bosonTraj V k E_tot hk_sep hk_3w hk_4w hk_6w Δ_det hΔ hE_const E_enc ω_eff t]
  have hωC : (ω_eff : ℂ) = (g : ℂ) * (effKrawtchoukScaleBos V.circ : ℂ) := Complex.ofReal_mul g _
  simp only [bosonTraj, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
    Matrix.smul_mulVec, hωC, M]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only [ω_eff]; ring

/-- **Exact Real-Time Evolution Under the Resonant 12-Mode Bosonic Hamiltonian**:
    `e^{-i H_res t} (d_in† |0⟩) = bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) t`. -/
theorem fockEvol_resPart_fixedBosonImpurity12_mulVec_init {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (k : Fin (modesBos n L_circ) → ℕ) (E_tot : ℕ)
    (hk_sep : ∀ c q1 q2 q3 : Fin (modesBos n L_circ), isClkModeBos c = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false → isClkModeBos q3 = false →
      k q1 + k q2 + k q3 < k c)
    (hk_3w : ∀ c_out c_in q : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true → isClkModeBos q = false →
      (((k c_out : ℤ) + k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i = negClkForm V.circ c_in i + modeLinFormBos V.circ q i) ∧
       ((k c_out : ℤ) - k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i + modeLinFormBos V.circ q i = negClkForm V.circ c_in i)))
    (hk_4w : ∀ c_out c_in q1 q2 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      (((k c_out : ℤ) - k c_in) + ((k q1 : ℤ) - k q2) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i))
    (hk_6w : ∀ c_out c_in q1 q2 q3 q4 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      isClkModeBos q3 = false → isClkModeBos q4 = false →
      (((k c_out : ℤ) - k c_in) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          (modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) +
          (modeLinFormBos V.circ q3 i - modeLinFormBos V.circ q4 i)))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (hE_const : ∀ r' x', fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encBos V.circ r' x') = (E_tot : ℝ) * Δ_det)
    (g t : ℝ) :
    let ε : Fin (modesBos n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    let E_enc : ℝ := (E_tot : ℝ) * Δ_det
    let H₀_diag : Matrix (Fin (modesBos n L_circ) → Bool) (Fin (modesBos n L_circ) → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
    let H_res := H₀_diag + (g : ℂ) • resPart ε (fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ))
    fockEvol H_res t *ᵥ ((bosonAnnih (mainClkModeBos 0))ᴴ *ᵥ (fockBasisVec (fun _ => false)).ofLp) =
      bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) t := by
  intro ε E_enc H₀_diag H_res
  let w : ℝ → (Fin (modesBos n L_circ) → Bool) → ℂ := fun s =>
    NormedSpace.exp ((I * (s : ℂ)) • H_res) *ᵥ bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) s
  have hw_deriv : ∀ s : ℝ, ∀ cfg : Fin (modesBos n L_circ) → Bool,
      HasDerivAt (fun u : ℝ => w u cfg) 0 s := by
    intro s cfg
    have hmat_deriv : HasDerivAt (fun u : ℝ => NormedSpace.exp ((I * (u : ℂ)) • H_res))
        (NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) s := by
      have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H_res)))
          (NormedSpace.exp ((s : ℂ) • (I • H_res)) * (I • H_res)) (s : ℂ) :=
        hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H_res) (s : ℂ)
      have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
      convert h2 using 1
      · funext u; simp [smul_smul, mul_comm]
      · simp [smul_smul, mul_comm]
    have hentry : ∀ c,
        HasDerivAt (fun u : ℝ => NormedSpace.exp ((I * (u : ℂ)) • H_res) cfg c)
          ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c) s := fun c => by
      let ev : Matrix (Fin (modesBos n L_circ) → Bool) (Fin (modesBos n L_circ) → Bool) ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A => A cfg c
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      exact (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hmat_deriv
    have hsum_deriv : HasDerivAt (fun u : ℝ => ∑ c,
        NormedSpace.exp ((I * (u : ℂ)) • H_res) cfg c *
          bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) u c)
        (∑ c, ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c *
            bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) s c +
          NormedSpace.exp ((I * (s : ℂ)) • H_res) cfg c *
            ((((-I) • H_res) *ᵥ bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) s) c))) s :=
      HasDerivAt.fun_sum fun c _ => (hentry c).fun_mul
        (hasDerivAt_bosonTraj_coord V k E_tot hk_sep hk_3w hk_4w hk_6w Δ_det hΔ hE_const g s c)
    have hzero :
        (∑ c, ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c *
            bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) s c +
          NormedSpace.exp ((I * (s : ℂ)) • H_res) cfg c *
            ((((-I) • H_res) *ᵥ bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) s) c))) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ c, (NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c *
            bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) s c =
          ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) *ᵥ
            bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) s) cfg := rfl
      have h2 : ∑ c, NormedSpace.exp ((I * (s : ℂ)) • H_res) cfg c *
            ((((-I) • H_res) *ᵥ bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) s) c) =
          (NormedSpace.exp ((I * (s : ℂ)) • H_res) *ᵥ
            (((-I) • H_res) *ᵥ bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) s)) cfg := rfl
      rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
      ring
    rw [hzero] at hsum_deriv
    exact hsum_deriv
  have hw_eq : w t = w 0 := funext fun cfg =>
    is_const_of_deriv_eq_zero (fun s => (hw_deriv s cfg).differentiableAt)
      (fun s => (hw_deriv s cfg).deriv) t 0
  have hw0 : w 0 = (bosonAnnih (mainClkModeBos 0))ᴴ *ᵥ (fockBasisVec (fun _ => false)).ofLp := by
    simp [w, bosonTraj_zero, bosStageVec_zero]
  rw [hw0] at hw_eq
  have hinv : fockEvol H_res t * NormedSpace.exp ((I * (t : ℂ)) • H_res) = 1 := by
    unfold fockEvol heat
    rw [smul_neg, ← neg_smul,
        ← exp_add_commute (Commute.smul_left (Commute.smul_right (Commute.refl H_res) _) _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  calc fockEvol H_res t *ᵥ ((bosonAnnih (mainClkModeBos 0))ᴴ *ᵥ (fockBasisVec (fun _ => false)).ofLp)
      = fockEvol H_res t *ᵥ w t := by rw [hw_eq]
    _ = (fockEvol H_res t * NormedSpace.exp ((I * (t : ℂ)) • H_res)) *ᵥ
          bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) t := by
        simp [w, Matrix.mulVec_mulVec]
    _ = bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) t := by rw [hinv, Matrix.one_mulVec]

/-- **Exact Ideal Bosonic Single-Particle Greater Green's Function Amplitude**:
    At `T = (π / 2) / (g * effKrawtchoukScaleBos V.circ)`, starting from the vacuum `|0⟩`,
    applying `d_in†`, evolving under `H_res`, and applying `d_out` annihilates all `r < M` steps
    and all `w > 0` mirror branches with ZERO Jordan–Wigner signs, returning
    `exp(-i ε(a_0) T) (-i)^M ⟨0^n | U_C | 0^n⟩`. -/
theorem ideal_green_function_boson {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    (k : Fin (modesBos n L_circ) → ℕ) (E_tot : ℕ)
    (hk_sep : ∀ c q1 q2 q3 : Fin (modesBos n L_circ), isClkModeBos c = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false → isClkModeBos q3 = false →
      k q1 + k q2 + k q3 < k c)
    (hk_3w : ∀ c_out c_in q : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true → isClkModeBos q = false →
      (((k c_out : ℤ) + k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i = negClkForm V.circ c_in i + modeLinFormBos V.circ q i) ∧
       ((k c_out : ℤ) - k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i + modeLinFormBos V.circ q i = negClkForm V.circ c_in i)))
    (hk_4w : ∀ c_out c_in q1 q2 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      (((k c_out : ℤ) - k c_in) + ((k q1 : ℤ) - k q2) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i))
    (hk_6w : ∀ c_out c_in q1 q2 q3 q4 : Fin (modesBos n L_circ),
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      isClkModeBos q3 = false → isClkModeBos q4 = false →
      (((k c_out : ℤ) - k c_in) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          (modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) +
          (modeLinFormBos V.circ q3 i - modeLinFormBos V.circ q4 i)))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (hE_const : ∀ r' x', fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encBos V.circ r' x') = (E_tot : ℝ) * Δ_det)
    (g : ℝ) (hg : 0 < g) :
    let M := totalStepsBos n L_circ
    let ε : Fin (modesBos n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    let H₀_diag : Matrix (Fin (modesBos n L_circ) → Bool) (Fin (modesBos n L_circ) → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
    let H_res := H₀_diag + (g : ℂ) • resPart ε (fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ))
    let T : ℝ := (Real.pi / 2) / (g * effKrawtchoukScaleBos V.circ)
    Complex.exp (I * ((fermiSeaEnergy ε (fun _ => false) * T : ℝ) : ℂ)) *
      @inner ℂ _ _ (fockBasisVec (fun _ => false))
        (Matrix.toEuclideanLin
          (bosonAnnih (mainClkModeBos (Fin.last M)) * fockEvol H_res T *
           (bosonAnnih (mainClkModeBos 0))ᴴ)
          (fockBasisVec (fun _ => false))) =
    Complex.exp (-(I * ((ε (mainClkModeBos 0) : ℂ) * (T : ℂ)))) * (-I) ^ M *
      circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false) := by
  intro M ε H₀_diag H_res T
  set E_enc : ℝ := (E_tot : ℝ) * Δ_det
  have hE_vac : fermiSeaEnergy ε (fun _ => false) = 0 := by simp [fermiSeaEnergy]
  have hE0_eq : E_enc = ε (mainClkModeBos 0) := by
    have h0 := hE_const 0 (fun _ => false)
    have hcfg0 : encBos V.circ 0 (fun _ => false) = Function.update (fun _ => false) (mainClkModeBos 0) true := by
      have hn : 0 < n := by have := V.hn_ge; omega
      funext p; unfold encBos clkOfBos
      rw [dite_eq_right (show ¬(n + L_circ < (0 : Fin (M + 1)).val) by simp),
          dite_eq_left (show (0 : Fin (M + 1)).val < n by simp [hn])]
      by_cases hp : p = mainClkModeBos 0
      · subst hp; simp
      · simp [hp]
    rw [hcfg0] at h0
    have hsum0 : fermiSeaEnergy ε (Function.update (fun _ => false) (mainClkModeBos 0) true) = ε (mainClkModeBos 0) := by
      unfold fermiSeaEnergy
      rw [Finset.sum_eq_single (mainClkModeBos 0)]
      · simp
      · intro p _ hp; simp [Function.update_of_ne hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    linarith [h0, hsum0]
  have hgT : g * effKrawtchoukScaleBos V.circ * T = Real.pi / 2 :=
    mul_div_cancel₀ _ (ne_of_gt (mul_pos hg (effKrawtchoukScaleBos_pos V.circ)))
  have hkv_last : krawtchoukVec M (g * effKrawtchoukScaleBos V.circ * T) (Fin.last M) = (-I) ^ M := by
    rw [hgT]; simp [krawtchoukVec, Real.cos_pi_div_two, Real.sin_pi_div_two, Nat.choose_self]
  have hd_out_traj : bosonAnnih (mainClkModeBos (Fin.last M)) *ᵥ
      bosonTraj V E_enc (g * effKrawtchoukScaleBos V.circ) T =
      (Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ M *
        circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false)) •
        (fockBasisVec (fun _ => false)).ofLp := by
    unfold bosonTraj
    rw [Matrix.mulVec_sum, Finset.sum_eq_single (Fin.last M)]
    · rw [Matrix.mulVec_smul, bosonAnnih_last_bosStageVec_last V, smul_smul, hkv_last]
    · intro r _ hr
      rw [Matrix.mulVec_smul, bosonAnnih_last_bosStageVec_lt V (r := r) (by
        have := r.isLt; have hne : r.val ≠ M := fun h => hr (Fin.ext h); omega), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hact :
      Matrix.toEuclideanLin
        (bosonAnnih (mainClkModeBos (Fin.last M)) * fockEvol H_res T * (bosonAnnih (mainClkModeBos 0))ᴴ)
        (fockBasisVec (fun _ => false)) =
      (Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ M *
        circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false)) •
        fockBasisVec (fun _ => false) := by
    ext cfg
    change ((bosonAnnih (mainClkModeBos (Fin.last M)) * fockEvol H_res T *
        (bosonAnnih (mainClkModeBos 0))ᴴ) *ᵥ (fockBasisVec (fun _ => false)).ofLp) cfg = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        fockEvol_resPart_fixedBosonImpurity12_mulVec_init V k E_tot hk_sep hk_3w hk_4w hk_6w Δ_det hΔ hE_const g T,
        hd_out_traj]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [hact, inner_smul_right]
  have hnorm1 : @inner ℂ _ _ (fockBasisVec (fun _ : Fin (modesBos n L_circ) => false)) (fockBasisVec (fun _ => false)) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_fockBasisVec]; simp
  rw [hnorm1, mul_one, hE_vac, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hE0_eq]

end BosonResonantReadout

/-! ## Part 4d: End-to-End Discrete-Bath Bosonic Single-Particle Greater Green's Function Theorems -/

section BosonEndToEnd

private lemma resPartBos_isHermitian {N : ℕ} (ε : Fin N → ℝ)
    (W : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hW : W.IsHermitian) :
    (resPart ε W).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, resPart, Matrix.of_apply]
  by_cases h : fermiSeaEnergy ε a = fermiSeaEnergy ε b
  · rw [ite_eq_left h, ite_eq_left h.symm]
    exact congrFun (congrFun hW.eq a) b
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

private lemma resPartBos_norm_le {N : ℕ} (ε : Fin N → ℝ)
    (W : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (a b : Fin N → Bool) :
    ‖resPart ε W a b‖ ≤ ‖W a b‖ := by
  simp only [resPart, Matrix.of_apply]
  split_ifs
  · exact le_rfl
  · simp

private lemma offResPartBos_norm_le {N : ℕ} (ε : Fin N → ℝ)
    (W : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (a b : Fin N → Bool) :
    ‖offResPart ε W a b‖ ≤ ‖W a b‖ := by
  simp only [offResPart, Matrix.of_apply]
  split_ifs
  · simp
  · exact le_rfl

private lemma boson_abs_phase_real_err {G_gt ideal : ℂ} {ω₀ T p_acc η : ℝ} {M : ℕ}
    (hG : ‖G_gt - ideal‖ ≤ η)
    (hideal : ideal = Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)) :
    |(I ^ M * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * G_gt).re - (1 - 2 * p_acc)| ≤ η := by
  have hunit1 : ‖(I : ℂ) ^ M‖ = 1 := by simp [norm_pow]
  have hunit2 : ‖Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ)))‖ = 1 := by
    have : I * ((ω₀ : ℂ) * (T : ℂ)) = ((ω₀ * T : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hcancel :
      I ^ M * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * ideal = ((1 - 2 * p_acc : ℝ) : ℂ) := by
    rw [hideal]
    have hpow : (I : ℂ) ^ M * (-I) ^ M = 1 := by rw [← mul_pow]; simp
    have hexp : Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc I ^ M * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) *
          (Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ))
        = (I ^ M * (-I) ^ M) *
          (Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ))))) *
          ((1 - 2 * p_acc : ℝ) : ℂ) := by ring
      _ = ((1 - 2 * p_acc : ℝ) : ℂ) := by rw [hpow, hexp, one_mul, one_mul]
  have hre : ((I ^ M * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * G_gt) -
      ((1 - 2 * p_acc : ℝ) : ℂ)).re =
      (I ^ M * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * G_gt).re - (1 - 2 * p_acc) := by simp
  calc |(I ^ M * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * G_gt).re - (1 - 2 * p_acc)|
      = |((I ^ M * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * G_gt) - ((1 - 2 * p_acc : ℝ) : ℂ)).re| := by rw [← hre]
    _ ≤ ‖I ^ M * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * G_gt - ((1 - 2 * p_acc : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    _ = ‖I ^ M * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * (G_gt - ideal)‖ := by rw [← hcancel, mul_sub]
    _ = ‖(I : ℂ) ^ M‖ * ‖Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ)))‖ * ‖G_gt - ideal‖ := by rw [norm_mul, norm_mul]
    _ = ‖G_gt - ideal‖ := by rw [hunit1, hunit2, one_mul, one_mul]
    _ ≤ η := hG

set_option maxHeartbeats 800000 in
/-- **Part 3 Master Theorem — Exact 3-Stage Bosonic Krawtchouk Trajectory & Single-Particle Green's Function Readout (`boson_three_stage_krawtchouk_readout`)**:
    For ANY `V : ValidBosonCircuit n L_circ`, any `Δ_det > 0`, any `0 < η_err ≤ 1`, and any
    many-body unitary `U` (relating eigenbasis to bare star-graph basis), there exist:
    - **strictly positive** polynomially bounded integer mode energies `k : Fin N → ℕ` (`1 ≤ k p`),
    - an exact 12-channel disjoint star-graph single-particle Hamiltonian `h_quad = W_sp * diag(ε) * W_spᴴ`
      with strictly unhybridized `d_in` (`chan 10`) and `d_out` (`chan 11`),
    - strictly positive polynomial parameters `β, g, T > 0`,
    such that the strictly time-independent bosonic Hamiltonian `H_bare = U * H₀_diag * Uᴴ + g * U * fixedBosonImpurity12 * Uᴴ`
    is Hermitian, positive semidefinite, annihilates the vacuum `|0⟩` with exact unique ground-state
    spectral gap `≥ Δ_det / 2`, AND its equilibrium single-particle greater Green's function
    `G^>_{out,in}(T) = Tr(ρ_β(H_bare) e^{i H_bare T} d_out_bare e^{-i H_bare T} d_in_bare†)`
    satisfies
    `‖G^>_{out,in}(T) - exp(-i ε(a_0) T) (-i)^M ⟨0^n | U_C | 0^n⟩‖ ≤ η_err`! -/
theorem boson_three_stage_krawtchouk_readout
    {n L_circ : ℕ} (V : ValidBosonCircuit n L_circ)
    {Δ_det η_err : ℝ} (hΔ : 0 < Δ_det) (hη_pos : 0 < η_err) (hη_le : η_err ≤ 1)
    (U : Matrix (Fin (modesBos n L_circ) → Bool) (Fin (modesBos n L_circ) → Bool) ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    let N := modesBos n L_circ
    let M := totalStepsBos n L_circ
    ∃ (k : Fin N → ℕ)
      (impIdx : Fin 12 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (β g T : ℝ),
      (∀ p : Fin N, 1 ≤ k p ∧ k p ≤ (2 * n + 5) * (2 * N ^ 3 + N ^ 4 + N ^ 6 + 1) + 1) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      (∀ p : Fin N, Δ_det ≤ ε p) ∧
      fermiSeaEnergy ε (fun _ => false) = 0 ∧
      (∀ c : Fin N → Bool, c ≠ (fun _ => false) → Δ_det ≤ fermiSeaEnergy ε c) ∧
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W_sp (impIdx α) p = etaBosC V.circ α p) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β_, j ≠ impIdx β_) → h_quad i j = 0) ∧
      (∀ α β_ : Fin 12, α ≠ β_ → h_quad (impIdx α) (impIdx β_) = 0) ∧
      impIdx 10 = mainClkModeBos 0 ∧
      (∀ j : Fin N, j ≠ mainClkModeBos 0 → h_quad (mainClkModeBos 0) j = 0) ∧
      impIdx 11 = mainClkModeBos (Fin.last M) ∧
      (∀ j : Fin N, j ≠ mainClkModeBos (Fin.last M) → h_quad (mainClkModeBos (Fin.last M)) j = 0) ∧
      fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ) *ᵥ
        (fockBasisVec (fun _ => false)).ofLp = 0 ∧
      0 < β ∧ β ≤ ((N : ℝ) + 4 + Real.log (1 / η_err)) / Δ_det ∧
      let B_0 : ℝ := 2 * (N : ℝ) * (26 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
      0 < g ∧ 1 / g = (2 / η_err) * (2 * B_0 * β + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScaleBos V.circ)) ∧
      0 < T ∧ T = (Real.pi / 2) / (g * effKrawtchoukScaleBos V.circ) ∧
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
      let H_dr := H₀_diag + (g : ℂ) • fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)
      let W_bare := U * ((g : ℂ) • fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)) * Uᴴ
      let H_bare := U * H₀_diag * Uᴴ + W_bare
      let d_in_bare := U * dressedBosonAnnih (etaBosC V.circ 10) * Uᴴ
      let d_out_bare := U * dressedBosonAnnih (etaBosC V.circ 11) * Uᴴ
      let G_gt := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * d_out_bare * fockEvol H_bare T * d_in_bareᴴ)).trace
      H_dr.IsHermitian ∧
      H_dr *ᵥ (fockBasisVec (fun _ => false)).ofLp = 0 ∧
      H_dr.PosSemidef ∧
      (∀ ψ : EuclideanSpace ℂ (Fin N → Bool), ψ (fun _ => false) = 0 →
        (Δ_det / 2) * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H_dr ψ)).re) ∧
      ‖G_gt -
        Complex.exp (-(I * ((ε (mainClkModeBos 0) : ℂ) * (T : ℂ)))) * (-I) ^ M *
          circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false)‖ ≤ η_err := by
  intro N M
  have hM_pos : 0 < M := by dsimp [M, totalStepsBos]; have := V.hn_ge; omega
  have hN_pos_nat : 0 < N := by dsimp [N, modesBos]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  -- 1. Strictly positive polynomial non-resonant integer energies
  obtain ⟨k, E_tot, hk_bnd, hk_sep, hk_0, hk_M, hk_3w_raw, hk_4w_raw, hk_6w_raw⟩ :=
    exists_boson_positive_energies V.circ
  have hk_3w : ∀ c_out c_in q : Fin N,
      isClkModeBos c_out = true → isClkModeBos c_in = true → isClkModeBos q = false →
      (((k c_out : ℤ) + k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i = negClkForm V.circ c_in i + modeLinFormBos V.circ q i) ∧
       ((k c_out : ℤ) - k q - k c_in = 0 ↔
          ∀ i, negClkForm V.circ c_out i + modeLinFormBos V.circ q i = negClkForm V.circ c_in i)) := by
    intro c_out c_in q hco hci hq
    obtain ⟨h1, h2⟩ := hk_3w_raw c_out c_in q hco hci hq
    constructor
    · rw [show (k c_out : ℤ) + k q - k c_in = (k c_out : ℤ) - k c_in + k q by ring, h1]
      exact ⟨fun h i => by have := h i; unfold negClkForm; omega,
             fun h i => by have := h i; unfold negClkForm at this; omega⟩
    · rw [show (k c_out : ℤ) - k q - k c_in = (k c_out : ℤ) - k c_in - k q by ring, h2]
      exact ⟨fun h i => by have := h i; unfold negClkForm; omega,
             fun h i => by have := h i; unfold negClkForm at this; omega⟩
  have hk_4w : ∀ c_out c_in q1 q2 : Fin N,
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      (((k c_out : ℤ) - k c_in) + ((k q1 : ℤ) - k q2) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) := by
    intro c_out c_in q1 q2 hco hci hq1 hq2
    rw [hk_4w_raw c_out c_in q1 q2 hco hci hq1 hq2]
    exact ⟨fun h i => by have := h i; unfold negClkForm; omega,
           fun h i => by have := h i; unfold negClkForm at this; omega⟩
  have hk_6w : ∀ c_out c_in q1 q2 q3 q4 : Fin N,
      isClkModeBos c_out = true → isClkModeBos c_in = true →
      isClkModeBos q1 = false → isClkModeBos q2 = false →
      isClkModeBos q3 = false → isClkModeBos q4 = false →
      (((k c_out : ℤ) - k c_in) + (((k q1 : ℤ) - k q2) + ((k q3 : ℤ) - k q4)) = 0 ↔
        ∀ i, negClkForm V.circ c_out i - negClkForm V.circ c_in i =
          (modeLinFormBos V.circ q1 i - modeLinFormBos V.circ q2 i) +
          (modeLinFormBos V.circ q3 i - modeLinFormBos V.circ q4 i)) := by
    intro c_out c_in q1 q2 q3 q4 hco hci hq1 hq2 hq3 hq4
    rw [hk_6w_raw c_out c_in q1 q2 q3 q4 hco hci hq1 hq2 hq3 hq4]
    exact ⟨fun h i => by have := h i; unfold negClkForm; omega,
           fun h i => by have := h i; unfold negClkForm at this; omega⟩
  set ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
  have hε_ge : ∀ p : Fin N, Δ_det ≤ ε p := fun p => by
    have h1 : (1 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast (hk_bnd p).1
    dsimp only [ε]; nlinarith
  have hE0 : fermiSeaEnergy ε (fun _ => false) = 0 := by simp [fermiSeaEnergy]
  have hgap : ∀ c : Fin N → Bool, c ≠ (fun _ => false) → Δ_det ≤ fermiSeaEnergy ε c := by
    intro c hc
    have hex : ∃ p : Fin N, c p = true := by
      by_contra hnone; push Not at hnone
      apply hc; funext p; exact Bool.eq_false_iff.mpr (hnone p)
    obtain ⟨p0, hp0⟩ := hex
    unfold fermiSeaEnergy
    have hsingle : (if c p0 then ε p0 else 0) ≤ ∑ p : Fin N, if c p then ε p else 0 :=
      Finset.single_le_sum (f := fun p => if c p then ε p else 0)
        (fun p _ => by
          split_ifs
          · exact le_trans (le_of_lt hΔ) (hε_ge p)
          · exact le_rfl)
        (Finset.mem_univ p0)
    rw [ite_eq_left hp0] at hsingle
    exact le_trans (hε_ge p0) hsingle
  have hE_const : ∀ r' x', fermiSeaEnergy ε (encBos V.circ r' x') = (E_tot : ℝ) * Δ_det :=
    encBos_energy V k E_tot hk_0 hk_3w_raw hk_4w_raw hk_6w_raw Δ_det
  -- 2. Exact 12-channel disjoint star-graph with strictly unhybridized d_in (chan 10) and d_out (chan 11)
  obtain ⟨impIdx, W_sp, h_quad, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta,
      hbb_zero, hii_zero, hsing⟩ :=
    exists_disjoint_star_graph_channels_12 ε (chanBos V.circ) (etaBos V.circ)
      (etaBos_supp V.circ hM_pos) (etaBos_unit V.circ hM_pos) (chanBos_nonempty V.circ hM_pos)
  obtain ⟨himp10, hquad10⟩ := hsing 10 (mainClkModeBos 0) (chanBos_eq_10_iff V.circ)
  obtain ⟨himp11, hquad11⟩ := hsing 11 (mainClkModeBos (Fin.last M)) (chanBos_eq_11_iff V.circ hM_pos)
  -- 3. Vacuum annihilation
  have hW0_ann : fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ) *ᵥ
      (fockBasisVec (fun _ => false)).ofLp = 0 :=
    fixedBosonImpurity12_annihilates_vacuum (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)
  -- 4. Explicit polynomial β, g, T
  set C_card : ℝ := (Fintype.card (Fin N → Bool) : ℝ)
  have hC_card_eq : C_card = (2 : ℝ) ^ N := by
    simp only [C_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hC_pos : (0 : ℝ) < 6 * (C_card + 1) / η_err := by positivity
  set β : ℝ := (Real.log (6 * (C_card + 1) / η_err) + 1) / Δ_det
  have hlog_nn : 0 ≤ Real.log (6 * (C_card + 1) / η_err) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hη_pos]
    have h1 : (0 : ℝ) ≤ C_card := Nat.cast_nonneg _; nlinarith
  have hβ_pos : 0 < β := div_pos (by linarith) hΔ
  have hβ_le : β ≤ ((N : ℝ) + 4 + Real.log (1 / η_err)) / Δ_det := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hΔ)
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have h6_le : 6 * (C_card + 1) / η_err ≤ 12 * (2 : ℝ) ^ N * (1 / η_err) := by
      rw [hC_card_eq, div_eq_mul_inv, one_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith
    have hlog_le : Real.log (6 * (C_card + 1) / η_err) ≤
        Real.log 12 + (N : ℝ) * Real.log 2 + Real.log (1 / η_err) := by
      calc Real.log (6 * (C_card + 1) / η_err)
          ≤ Real.log (12 * (2 : ℝ) ^ N * (1 / η_err)) := Real.log_le_log hC_pos h6_le
        _ = Real.log (12 * (2 : ℝ) ^ N) + Real.log (1 / η_err) := Real.log_mul (by positivity) (by positivity)
        _ = Real.log 12 + Real.log ((2 : ℝ) ^ N) + Real.log (1 / η_err) := by rw [Real.log_mul (by norm_num) (by positivity)]
        _ = Real.log 12 + (N : ℝ) * Real.log 2 + Real.log (1 / η_err) := by rw [Real.log_pow]
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog12_le : Real.log 12 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have he3 : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
      rw [← Real.exp_natCast_mul] at he3; norm_num at he3 ⊢; linarith
    nlinarith
  set effSc : ℝ := effKrawtchoukScaleBos V.circ
  have heff_pos : 0 < effSc := effKrawtchoukScaleBos_pos V.circ
  set B_0 : ℝ := 2 * (N : ℝ) * (26 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
  have hB0_pos : 0 < B_0 := by positivity
  set D_g : ℝ := 2 * B_0 * β + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)
  have hDg_pos : 0 < D_g := by positivity
  set g : ℝ := (η_err / 2) / D_g
  have hg_pos : 0 < g := div_pos (half_pos hη_pos) hDg_pos
  have hinv_g : 1 / g = (2 / η_err) * D_g := by dsimp only [g]; field_simp
  set T : ℝ := (Real.pi / 2) / (g * effSc)
  have hT_pos : 0 < T := div_pos (half_pos Real.pi_pos) (mul_pos hg_pos heff_pos)
  refine ⟨k, impIdx, W_sp, h_quad, β, g, T,
    hk_bnd, hε_ge, hE0, hgap, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm,
    fun α p => by simpa [etaBosC] using hWsp_eta α p, hbb_zero, hii_zero,
    himp10, hquad10, himp11, hquad11, hW0_ann, hβ_pos, hβ_le, hg_pos, hinv_g, hT_pos, rfl, ?_⟩
  intro E H₀_diag H_dr W_bare H_bare d_in_bare d_out_bare G_gt
  -- 5. Operator norm & Schur bounds on fixedBosonImpurity12
  set W0 := fixedBosonImpurity12 (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)
  set W_dr : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • W0
  set W_res : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • resPart ε W0
  set W_off : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • offResPart ε W0
  have hW0_herm : W0.IsHermitian := fixedBosonImpurity12_isHermitian (uInBos V.circ) (uOutBos V.circ) (etaBosC V.circ)
  have hWdr_herm : W_dr.IsHermitian := by
    show ((g : ℂ) • W0)ᴴ = (g : ℂ) • W0
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hW0_herm.eq]
  have hW_herm : W_bare.IsHermitian := by
    show (U * W_dr * Uᴴ)ᴴ = U * W_dr * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hWdr_herm.eq, Matrix.mul_assoc]
  have hWres_herm : W_res.IsHermitian := by
    show ((g : ℂ) • resPart ε W0)ᴴ = (g : ℂ) • resPart ε W0
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (resPartBos_isHermitian ε W0 hW0_herm).eq]
  have hWoff_herm : W_off.IsHermitian := by
    show ((g : ℂ) • offResPart ε W0)ᴴ = (g : ℂ) • offResPart ε W0
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (offResPart_isHermitian ε hW0_herm).eq]
  have hη_l1_le : ∀ α : Fin 12, ∑ p : Fin N, ‖etaBosC V.circ α p‖ ≤ Real.sqrt (N : ℝ) := by
    intro α
    have hcs : (∑ p : Fin N, ‖etaBosC V.circ α p‖) ^ 2 ≤
        ((Finset.univ : Finset (Fin N)).card : ℝ) * ∑ p : Fin N, ‖etaBosC V.circ α p‖ ^ 2 := by
      simpa [nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin N)) (fun _ => (1 : ℝ)) (fun p => ‖etaBosC V.circ α p‖)
    have hsq1 : ∑ p : Fin N, ‖etaBosC V.circ α p‖ ^ 2 = 1 := by
      have h2 : ∑ p : Fin N, ‖etaBosC V.circ α p‖ ^ 2 = ∑ p : Fin N, (etaBos V.circ α p) ^ 2 :=
        Finset.sum_congr rfl fun p _ => by simp [etaBosC, Complex.norm_real, sq_abs]
      rw [h2, etaBos_unit V.circ hM_pos α]
    have hcs' : (∑ p : Fin N, ‖etaBosC V.circ α p‖) ^ 2 ≤ (N : ℝ) := by
      simpa [hsq1, Finset.card_univ, Fintype.card_fin] using hcs
    have hnn : 0 ≤ ∑ p : Fin N, ‖etaBosC V.circ α p‖ := Finset.sum_nonneg fun p _ => norm_nonneg _
    rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hcs'
  have huin_abs : |uInBos V.circ| ≤ 1 := by
    have ⟨h1, h2⟩ := uInBos_bounds V.circ; rw [abs_of_pos h1]; linarith
  have huout_abs : |uOutBos V.circ| ≤ 1 := by
    have ⟨h1, h2⟩ := uOutBos_bounds V.circ; rw [abs_of_pos h1]; linarith
  have hW0_l1_raw := fixedBosonImpurity12_row_col_l1 huin_abs huout_abs (etaBosC V.circ) (Real.sqrt_nonneg (N : ℝ)) hη_l1_le
  have hB0_le : 2 * (Real.sqrt (N : ℝ)) ^ 2 * (8 * Real.sqrt (N : ℝ) + 18 * (Real.sqrt (N : ℝ)) ^ 2 + 4 * (Real.sqrt (N : ℝ)) ^ 4) ≤ B_0 := by
    have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_pos)
    have h4 : (Real.sqrt (N : ℝ)) ^ 4 = (N : ℝ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
    have hrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left (le_of_lt hN_pos) hN_ge1)
        _ = (N : ℝ) := Real.sqrt_sq (le_of_lt hN_pos)
    rw [hsq, h4]; dsimp only [B_0]; nlinarith
  have hW0_l1 : (∀ a, ∑ b, ‖W0 a b‖ ≤ B_0) ∧ (∀ b, ∑ a, ‖W0 a b‖ ≤ B_0) :=
    ⟨fun a => le_trans (hW0_l1_raw.1 a) hB0_le, fun b => le_trans (hW0_l1_raw.2 b) hB0_le⟩
  have hW0_norm : ‖W0‖ ≤ B_0 := by
    have h := schur_test_opNorm_le W0 (R := B_0) (C := B_0) (le_of_lt hB0_pos) (le_of_lt hB0_pos) hW0_l1.1 hW0_l1.2
    simpa [Real.sqrt_mul_self (le_of_lt hB0_pos)] using h
  have hWdr_norm : ‖W_dr‖ ≤ B_0 * g := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos), mul_comm]
    exact mul_le_mul_of_nonneg_right hW0_norm (le_of_lt hg_pos)
  have hB0g_le_half : B_0 * g ≤ Δ_det / 2 := by
    have hDg_ge : 2 * B_0 / Δ_det ≤ D_g := by
      dsimp only [D_g]
      have h1 : 0 ≤ 2 * B_0 * β := by positivity
      have h2 : 0 ≤ (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc) := by positivity
      linarith
    have h1 : B_0 * g = (η_err / 2) * (B_0 / D_g) := by dsimp only [g]; ring
    have h2 : B_0 / D_g ≤ Δ_det / 2 := by
      rw [div_le_iff₀ hDg_pos]
      have := mul_le_mul_of_nonneg_left hDg_ge (le_of_lt (half_pos hΔ))
      have hsimp : Δ_det / 2 * (2 * B_0 / Δ_det) = B_0 := by field_simp
      linarith
    rw [h1]
    have hη2 : η_err / 2 ≤ 1 := by linarith
    calc (η_err / 2) * (B_0 / D_g) ≤ 1 * (Δ_det / 2) :=
          mul_le_mul hη2 h2 (by positivity) (by norm_num)
      _ = Δ_det / 2 := one_mul _
  -- 6. Vacuum ground state, PSD, and spectral gap ≥ Δ_det / 2 via Part 1 theorem `boson_vacuum_exact_ground_state`!
  have hWdr_vac : W_dr *ᵥ (fockBasisVec (fun _ => false)).ofLp = 0 := by
    rw [Matrix.smul_mulVec, hW0_ann, smul_zero]
  obtain ⟨hHdr_herm, hHdr_vac, hHdr_psd, hHdr_gap⟩ :=
    boson_vacuum_exact_ground_state E (fun _ => false) hΔ hE0 hgap W_dr hWdr_herm hWdr_vac
      (le_trans hWdr_norm hB0g_le_half)
  refine ⟨hHdr_herm, hHdr_vac, hHdr_psd, hHdr_gap, ?_⟩
  -- 7. Apply theorem_eight_bare_basis_rwa_assembly + ideal_green_function_boson!
  have hconj_W : Uᴴ * W_bare * U = W_dr := by
    calc Uᴴ * (U * W_dr * Uᴴ) * U = (Uᴴ * U) * W_dr * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = W_dr := by rw [hU2]; simp
  have hconj_out : Uᴴ * d_out_bare * U = bosonAnnih (mainClkModeBos (Fin.last M)) := by
    calc Uᴴ * (U * dressedBosonAnnih (etaBosC V.circ 11) * Uᴴ) * U
        = (Uᴴ * U) * dressedBosonAnnih (etaBosC V.circ 11) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = dressedBosonAnnih (etaBosC V.circ 11) := by rw [hU2]; simp
      _ = bosonAnnih (mainClkModeBos (Fin.last M)) := dressedBosonAnnih_etaBosC_11 V.circ hM_pos
  have hconj_in : Uᴴ * d_in_bareᴴ * U = (bosonAnnih (mainClkModeBos 0))ᴴ := by
    have hd_adj : d_in_bareᴴ = U * (dressedBosonAnnih (etaBosC V.circ 10))ᴴ * Uᴴ := by
      dsimp only [d_in_bare]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hd_adj]
    calc Uᴴ * (U * (dressedBosonAnnih (etaBosC V.circ 10))ᴴ * Uᴴ) * U
        = (Uᴴ * U) * (dressedBosonAnnih (etaBosC V.circ 10))ᴴ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = (dressedBosonAnnih (etaBosC V.circ 10))ᴴ := by rw [hU2]; simp
      _ = (bosonAnnih (mainClkModeBos 0))ᴴ := by rw [dressedBosonAnnih_etaBosC_10 V.circ hM_pos]
  have hU_norm : ‖U‖ ≤ 1 := norm_unitary_le_one U hU2
  have hUh_norm : ‖Uᴴ‖ ≤ 1 := norm_unitary_le_one Uᴴ (by simpa using hU1)
  have hA_norm : ‖d_out_bare‖ ≤ 1 := by
    dsimp only [d_out_bare]; rw [dressedBosonAnnih_etaBosC_11 V.circ hM_pos]
    calc ‖U * bosonAnnih (mainClkModeBos (Fin.last M)) * Uᴴ‖
        ≤ ‖U * bosonAnnih (mainClkModeBos (Fin.last M))‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖bosonAnnih (mainClkModeBos (Fin.last M))‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU_norm (norm_bosonAnnih_le_one _) (norm_nonneg _) (by norm_num))
          hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hB_norm : ‖d_in_bareᴴ‖ ≤ 1 := by
    have hd_adj : d_in_bareᴴ = U * (bosonAnnih (mainClkModeBos 0))ᴴ * Uᴴ := by
      dsimp only [d_in_bare]; rw [dressedBosonAnnih_etaBosC_10 V.circ hM_pos,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hd_adj]
    calc ‖U * (bosonAnnih (mainClkModeBos 0))ᴴ * Uᴴ‖
        ≤ ‖U * (bosonAnnih (mainClkModeBos 0))ᴴ‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖(bosonAnnih (mainClkModeBos 0))ᴴ‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU_norm (norm_bosonCreate_le_one _) (norm_nonneg _) (by norm_num))
          hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hW_ann : (Uᴴ * W_bare * U) *ᵥ (fockBasisVec (fun _ => false)).ofLp = 0 := by
    rw [hconj_W]; exact hWdr_vac
  have hsplit_W : Uᴴ * W_bare * U = W_res + W_off := by
    rw [hconj_W]; dsimp only [W_dr, W_res, W_off]; rw [← smul_add, resPart_add_offResPart]
  have hWbare_norm : ‖W_bare‖ ≤ B_0 * g := by
    calc ‖U * W_dr * Uᴴ‖
        ≤ ‖U * W_dr‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖W_dr‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * (B_0 * g)) * 1 := mul_le_mul (mul_le_mul hU_norm hWdr_norm (norm_nonneg _) (by norm_num))
          hUh_norm (norm_nonneg _) (by positivity)
      _ = B_0 * g := by ring
  have hWres_row : ∀ a, ∑ b, ‖W_res a b‖ ≤ B_0 * g := fun a => by
    calc ∑ b, ‖W_res a b‖
        = g * ∑ b, ‖resPart ε W0 a b‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            simp [W_res, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ ≤ g * ∑ b, ‖W0 a b‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => resPartBos_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.1 a) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWres_col : ∀ b, ∑ a, ‖W_res a b‖ ≤ B_0 * g := fun b => by
    calc ∑ a, ‖W_res a b‖
        = g * ∑ a, ‖resPart ε W0 a b‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            simp [W_res, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ ≤ g * ∑ a, ‖W0 a b‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => resPartBos_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.2 b) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWres_norm : ‖W_res‖ ≤ B_0 * g := by
    have h := schur_test_opNorm_le W_res (R := B_0 * g) (C := B_0 * g) (by positivity) (by positivity) hWres_row hWres_col
    simpa [Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ B_0 * g)] using h
  have hWoff_row : ∀ a, ∑ b, ‖W_off a b‖ ≤ B_0 * g := fun a => by
    calc ∑ b, ‖W_off a b‖
        = g * ∑ b, ‖offResPart ε W0 a b‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            simp [W_off, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ ≤ g * ∑ b, ‖W0 a b‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => offResPartBos_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.1 a) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWoff_col : ∀ b, ∑ a, ‖W_off a b‖ ≤ B_0 * g := fun b => by
    calc ∑ a, ‖W_off a b‖
        = g * ∑ a, ‖offResPart ε W0 a b‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            simp [W_off, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ ≤ g * ∑ a, ‖W0 a b‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => offResPartBos_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.2 b) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWoff_det : ∀ a b, W_off a b ≠ 0 → Δ_det ≤ |E a - E b| := by
    intro a b hab
    have hab0 : offResPart ε W0 a b ≠ 0 := fun h0 => hab (by simp [W_off, h0])
    have hk_int : ε = fun p => ((k p : ℤ) : ℝ) * Δ_det := by funext p; simp [ε]
    rw [show E = fermiSeaEnergy (fun p => ((k p : ℤ) : ℝ) * Δ_det) from by dsimp [E]; exact congrArg fermiSeaEnergy hk_int]
    exact offResPart_detuned_of_int_spectrum (fun p => (k p : ℤ)) hΔ W0 a b (by rwa [← hk_int])
  have hOneNorm : ‖(1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)‖ ≤ 1 := norm_unitary_le_one 1 (by simp)
  have hgap' : ∀ c : Fin N → Bool, c ≠ (fun _ => false) → E (fun _ => false) + Δ_det ≤ E c := fun c hc => by
    rw [show E (fun _ => false) = 0 from hE0, zero_add]; exact hgap c hc
  have hbase := theorem_eight_bare_basis_rwa_assembly U hU1 hU2 E (fun _ => false)
    (le_of_lt hβ_pos) hΔ hgap'
    W_bare d_out_bare d_in_bareᴴ hW_herm hA_norm hB_norm hW_ann
    (M := 1) (fun _ => T) (fun _ => le_of_lt hT_pos)
    (fun _ => W_res) (fun _ => W_off) (fun _ => hWres_herm) (fun _ => hWoff_herm)
    (fun _ => hsplit_W)
    (fun _ => B_0 * g) (fun _ => by positivity)
    (fun _ a b h => hWoff_det a b h) (fun _ a => hWoff_row a) (fun _ b => hWoff_col b)
    (fun _ => 1) (fun _ => hOneNorm) (fun _ => by simp) (by simp)
  have hA_ideal_eq :
      Complex.exp (I * ((E (fun _ => false) * (∑ _ : Fin 1, T) : ℝ) : ℂ)) *
        @inner ℂ _ _ (fockBasisVec (fun _ => false))
          (Matrix.toEuclideanLin
            ((Uᴴ * d_out_bare * U) * gateProd 1 (fun _ => fockEvol (H₀_diag + W_res) T) * (Uᴴ * d_in_bareᴴ * U))
            (fockBasisVec (fun _ => false))) =
      Complex.exp (-(I * ((ε (mainClkModeBos 0) : ℂ) * (T : ℂ)))) * (-I) ^ M *
        circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false) := by
    have hgp1 : gateProd 1 (fun _ => fockEvol (H₀_diag + W_res) T) = fockEvol (H₀_diag + W_res) T := by simp [gateProd]
    have hsum1 : (∑ _ : Fin 1, T) = T := by simp
    rw [hsum1, hgp1, hconj_out, hconj_in]
    exact ideal_green_function_boson V k E_tot hk_sep hk_3w hk_4w hk_6w Δ_det hΔ hE_const g hg_pos
  dsimp only at hbase
  rw [hA_ideal_eq] at hbase
  have hsum1 : (∑ _ : Fin 1, T) = T := by simp
  simp only [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at hbase
  have hterm2 : 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ_det)) ≤ η_err / 3 := by
    have hβΔ : β * Δ_det = Real.log (6 * (C_card + 1) / η_err) + 1 := div_mul_cancel₀ _ (ne_of_gt hΔ)
    have hexp : Real.exp (-(β * Δ_det)) ≤ 1 / (6 * (C_card + 1) / η_err) := by
      rw [hβΔ, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hC_pos]
      have he : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      calc (6 * (C_card + 1) / η_err)⁻¹ * Real.exp (-1)
          ≤ (6 * (C_card + 1) / η_err)⁻¹ * 1 := mul_le_mul_of_nonneg_left he (by positivity)
        _ = 1 / (6 * (C_card + 1) / η_err) := by rw [mul_one, one_div]
    have hcard_le : ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) ≤ C_card + 1 := by
      have h1 : ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) ≤ (Fintype.card (Fin N → Bool) : ℝ) := by
        exact_mod_cast Nat.sub_le (Fintype.card (Fin N → Bool)) 1
      dsimp only [C_card]; linarith
    calc 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ_det))
        ≤ 2 * (C_card + 1) * (1 / (6 * (C_card + 1) / η_err)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcard_le (by norm_num)) hexp (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = η_err / 3 := by
          have hne : C_card + 1 ≠ 0 := by positivity
          field_simp; ring
  have hterm13 :
      2 * β * ‖W_bare‖ +
      (2 * (B_0 * g / Δ_det) + T * (B_0 * g / Δ_det * (2 * ‖W_res‖ + B_0 * g))) ≤ η_err / 2 := by
    have h1 : 2 * β * ‖W_bare‖ ≤ 2 * B_0 * β * g := by
      calc 2 * β * ‖W_bare‖ ≤ 2 * β * (B_0 * g) := mul_le_mul_of_nonneg_left hWbare_norm (by positivity)
        _ = 2 * B_0 * β * g := by ring
    have h3 : T * (B_0 * g / Δ_det * (2 * ‖W_res‖ + B_0 * g)) ≤ ((3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)) * g := by
      have hTg : T * g = (Real.pi / 2) / effSc := by dsimp only [T]; field_simp
      have hinner : 2 * ‖W_res‖ + B_0 * g ≤ 3 * B_0 * g := by linarith
      calc T * (B_0 * g / Δ_det * (2 * ‖W_res‖ + B_0 * g))
          ≤ T * (B_0 * g / Δ_det * (3 * B_0 * g)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by positivity)) (le_of_lt hT_pos)
        _ = (T * g) * (3 * B_0 ^ 2 / Δ_det) * g := by ring
        _ = ((Real.pi / 2) / effSc) * (3 * B_0 ^ 2 / Δ_det) * g := by rw [hTg]
        _ = ((3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)) * g := by ring
    have hsum_Dg : 2 * B_0 * β * g + (2 * (B_0 * g / Δ_det) + ((3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)) * g) = D_g * g := by
      dsimp only [D_g]; ring
    have hDg_g : D_g * g = η_err / 2 := mul_div_cancel₀ _ (ne_of_gt hDg_pos)
    linarith
  linarith

set_option maxHeartbeats 600000 in
/-- **Bosonic Theorem 8 (Universal BQP-Hardness of Equilibrium Single-Particle Bosonic Green's Function)**:
    Takes ONLY an arbitrary universal quantum circuit `V : List (UnivGate n_log)` over `{H, T, T†, CZ}`,
    an output qubit `out : Fin n_log`, and a detuning unit `Δ_det > 0` (ZERO circuit-structure hypotheses!).
    Constructs a **fixed 12-mode Kerr-stabilized 3-wave-mixing bosonic impurity** coupled linearly
    to a **strictly positive-frequency** discrete bosonic bath (`∀ p, Δ_det ≤ ε p`, `H_bos ⪰ 0` with
    unique vacuum ground state `H_bos |0⟩ = 0` and spectral gap `≥ Δ_det / 2`) at polynomial
    `β, 1/g, T = poly(n_log, V.length, 1/Δ_det)` whose strictly time-independent equilibrium
    single-particle greater Green's function `G^>_{out,in}(T)` estimates `1 - 2 * acceptProb V out 0^n`
    to error `≤ 1 / 10` and separates BQP YES/NO instances by `±7 / 30`! -/
theorem theorem_boson_equilibrium_bqp_universal
    {n_log : ℕ} (V : List (UnivGate n_log)) (out : Fin n_log)
    {Δ_det : ℝ} (hΔ : 0 < Δ_det) :
    let n_tot := bosQubits n_log
    let L_ext := bosCompiledLength V out
    let Vb := compileBosonCircuit V out
    let N := modesBos n_tot L_ext
    let M := totalStepsBos n_tot L_ext
    let D := 4 * n_tot * (L_ext + 1) + 4 * n_tot * n_tot + 4
    let S_poly : ℝ := 4 * ((M + n_tot * n_tot + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 3 * (D : ℝ) ^ 7
    let B_0 : ℝ := 2 * (N : ℝ) * (26 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
    L_ext ≤ 36 * V.length + 2 * n_tot + 81 ∧
    ∃ (k : Fin N → ℕ)
      (impIdx : Fin 12 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (β g T : ℝ),
      (∀ p : Fin N, 1 ≤ k p ∧ k p ≤ (2 * n_tot + 5) * (2 * N ^ 3 + N ^ 4 + N ^ 6 + 1) + 1) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      (∀ p : Fin N, Δ_det ≤ ε p) ∧
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      impIdx 10 = mainClkModeBos 0 ∧
      (∀ j : Fin N, j ≠ mainClkModeBos 0 → h_quad (mainClkModeBos 0) j = 0) ∧
      impIdx 11 = mainClkModeBos (Fin.last M) ∧
      (∀ j : Fin N, j ≠ mainClkModeBos (Fin.last M) → h_quad (mainClkModeBos (Fin.last M)) j = 0) ∧
      0 < β ∧ β ≤ ((N : ℝ) + 7) / Δ_det ∧
      0 < g ∧
      1 / g ≤ 20 * (2 * B_0 * ((N : ℝ) + 7) / Δ_det + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 * S_poly / Δ_det) ∧
      0 < T ∧
      T ≤ (Real.pi / 2) * (20 * (2 * B_0 * ((N : ℝ) + 7) / Δ_det + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 * S_poly / Δ_det)) * S_poly ∧
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
      let H_bos := H₀_diag + (g : ℂ) • fixedBosonImpurity12 (uInBos Vb.circ) (uOutBos Vb.circ) (etaBosC Vb.circ)
      let d_in := dressedBosonAnnih (etaBosC Vb.circ 10)
      let d_out := dressedBosonAnnih (etaBosC Vb.circ 11)
      let G_gt := (gibbs H_bos β * ((fockEvol H_bos T)ᴴ * d_out * fockEvol H_bos T * d_inᴴ)).trace
      let r := (I ^ M * Complex.exp (I * ((ε (mainClkModeBos 0) : ℂ) * (T : ℂ))) * G_gt).re
      H_bos.IsHermitian ∧
      H_bos *ᵥ (fockBasisVec (fun _ => false)).ofLp = 0 ∧
      H_bos.PosSemidef ∧
      (∀ ψ : EuclideanSpace ℂ (Fin N → Bool), ψ (fun _ => false) = 0 →
        (Δ_det / 2) * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H_bos ψ)).re) ∧
      |r - (1 - 2 * acceptProb V out (fun _ => false))| ≤ 1 / 10 ∧
      (2 / 3 ≤ acceptProb V out (fun _ => false) → r ≤ -(7 / 30)) ∧
      (acceptProb V out (fun _ => false) ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro n_tot L_ext Vb N M D S_poly B_0
  refine ⟨compileBosonCircuit_length_le V out, ?_⟩
  obtain ⟨k, impIdx, W_sp, h_quad, β, g, T,
    hk_bnd, hε_ge, _, _, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, _, _, _,
    himp10, hquad10, himp11, hquad11, _, hβ_pos, hβ_le_raw, hg_pos, hinv_g_eq, hT_pos, hT_eq,
    hH_herm, hH_vac, hH_psd, hH_gap, hG_err⟩ :=
    boson_three_stage_krawtchouk_readout Vb hΔ (η_err := 1 / 10) (by norm_num) (by norm_num)
      1 (by simp) (by simp)
  have hlog10 : Real.log (1 / (1 / 10 : ℝ)) ≤ 3 := by
    norm_num
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have he3 : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
    rw [← Real.exp_natCast_mul] at he3; norm_num at he3 ⊢; linarith
  have hβ_le : β ≤ ((N : ℝ) + 7) / Δ_det :=
    le_trans hβ_le_raw (div_le_div_of_nonneg_right (by linarith) (le_of_lt hΔ))
  have hinv_eff : 1 / effKrawtchoukScaleBos Vb.circ ≤ S_poly :=
    effKrawtchoukScaleBos_inv_poly_of_balanced Vb (compileBosonCircuit_balanced V out)
  have heff_pos : 0 < effKrawtchoukScaleBos Vb.circ := effKrawtchoukScaleBos_pos Vb.circ
  have hB0_nn : 0 ≤ B_0 := by dsimp only [B_0]; positivity
  have hinv_g_le : 1 / g ≤ 20 * (2 * B_0 * ((N : ℝ) + 7) / Δ_det + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 * S_poly / Δ_det) := by
    rw [hinv_g_eq]
    have h20 : (2 : ℝ) / (1 / 10 : ℝ) = 20 := by norm_num
    rw [h20]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 : 2 * B_0 * β ≤ 2 * B_0 * ((N : ℝ) + 7) / Δ_det := by
      calc 2 * B_0 * β ≤ 2 * B_0 * (((N : ℝ) + 7) / Δ_det) := mul_le_mul_of_nonneg_left hβ_le (by positivity)
        _ = 2 * B_0 * ((N : ℝ) + 7) / Δ_det := by ring
    have h3 : (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScaleBos Vb.circ) ≤
        (3 * Real.pi / 2) * B_0 ^ 2 * S_poly / Δ_det := by
      have hrew : (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScaleBos Vb.circ) =
          ((3 * Real.pi / 2) * B_0 ^ 2 / Δ_det) * (1 / effKrawtchoukScaleBos Vb.circ) := by ring
      have hrew2 : (3 * Real.pi / 2) * B_0 ^ 2 * S_poly / Δ_det =
          ((3 * Real.pi / 2) * B_0 ^ 2 / Δ_det) * S_poly := by ring
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_left hinv_eff (by positivity)
    linarith
  have hT_le : T ≤ (Real.pi / 2) * (20 * (2 * B_0 * ((N : ℝ) + 7) / Δ_det + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 * S_poly / Δ_det)) * S_poly := by
    rw [hT_eq]
    have hrew : (Real.pi / 2) / (g * effKrawtchoukScaleBos Vb.circ) =
        (Real.pi / 2) * (1 / g) * (1 / effKrawtchoukScaleBos Vb.circ) := by field_simp
    rw [hrew]
    have hS_nn : 0 ≤ S_poly := by dsimp only [S_poly]; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_g_le (by positivity)) hinv_eff (by positivity) (by positivity)
  have hdiag : circuitPrefixU Vb.circ (Fin.last (bosCompiledLength V out)) (fun _ => false) (fun _ => false) =
      ((1 - 2 * acceptProb V out (fun _ => false) : ℝ) : ℂ) :=
    compileBosonCircuit_diag V out
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hG_err
  rw [hdiag] at hG_err
  refine ⟨k, impIdx, W_sp, h_quad, β, g, T,
    hk_bnd, hε_ge, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm,
    himp10, hquad10, himp11, hquad11, hβ_pos, hβ_le, hg_pos, hinv_g_le, hT_pos, hT_le,
    hH_herm, hH_vac, hH_psd, hH_gap, ?_, ?_, ?_⟩
  · exact boson_abs_phase_real_err (M := M) (ω₀ := (k (mainClkModeBos 0) : ℝ) * Δ_det) (T := T)
      (p_acc := acceptProb V out (fun _ => false)) hG_err rfl
  · have hgap_bqp := bqp_decision_gap (M := M) (ω₀ := (k (mainClkModeBos 0) : ℝ) * Δ_det) (t := T)
      (p_acc := acceptProb V out (fun _ => false)) (δ := 1 / 10)
      (by simpa only [Complex.ofReal_mul] using hG_err) le_rfl
    simpa only [Complex.ofReal_mul] using hgap_bqp.1
  · have hgap_bqp := bqp_decision_gap (M := M) (ω₀ := (k (mainClkModeBos 0) : ℝ) * Δ_det) (t := T)
      (p_acc := acceptProb V out (fun _ => false)) (δ := 1 / 10)
      (by simpa only [Complex.ofReal_mul] using hG_err) le_rfl
    simpa only [Complex.ofReal_mul] using hgap_bqp.2

end BosonEndToEnd

/-! ## Part 5: Continuous Lorentzian Bosonic Bath Extension -/

section BosonLorentzianExtension

/-- Strictly positive continuous Lorentzian bosonic bath spectral density
    `J_γ(ω) = ∑_p w_p * γ / ((ω - ω_p)^2 + γ^2)`. -/
noncomputable def bosonLorentzianJ {L_b : ℕ} (ω w : Fin L_b → ℝ) (γ u : ℝ) : ℝ :=
  ∑ p : Fin L_b, w p * γ / ((u - ω p) ^ 2 + γ ^ 2)

/-- Positivity of the continuous Lorentzian bosonic bath spectral density for `γ > 0`, `w_p > 0`. -/
theorem bosonLorentzianJ_pos {L_b : ℕ} (hL : 0 < L_b) (ω w : Fin L_b → ℝ)
    (hw : ∀ p : Fin L_b, 0 < w p) {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    0 < bosonLorentzianJ ω w γ u := by
  unfold bosonLorentzianJ
  refine Finset.sum_pos (fun p _ => ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩)
  exact div_pos (mul_pos (hw p) hγ) (by positivity)

/-- Elementary bosonic contour exponential stability bound:
    `exp(x) - 1 ≤ 2 * x` for all `0 ≤ x ≤ 1 / 2`. -/
theorem boson_exp_stability_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  linarith

private lemma boson_lorentzian_triangle {G_disc G_lor : ℂ} {ω₀ T p_acc : ℝ} {M : ℕ}
    (hG_disc : ‖G_disc - Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)‖ ≤ 1 / 20)
    (hG_lor : ‖G_lor - G_disc‖ ≤ 1 / 20) :
    let r_lor := (I ^ M * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * G_lor).re
    |r_lor - (1 - 2 * p_acc)| ≤ 1 / 10 ∧
    (2 / 3 ≤ p_acc → r_lor ≤ -(7 / 30)) ∧
    (p_acc ≤ 1 / 3 → 7 / 30 ≤ r_lor) := by
  intro r_lor
  have hG_tot : ‖G_lor - Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) * (-I) ^ M *
      ((1 - 2 * p_acc : ℝ) : ℂ)‖ ≤ 1 / 10 := by
    calc ‖G_lor - Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)‖
        = ‖(G_lor - G_disc) + (G_disc - Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) * (-I) ^ M *
            ((1 - 2 * p_acc : ℝ) : ℂ))‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖G_lor - G_disc‖ + ‖G_disc - Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) * (-I) ^ M *
            ((1 - 2 * p_acc : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 20 + 1 / 20 := add_le_add hG_lor hG_disc
      _ = 1 / 10 := by norm_num
  have hgap_bqp := bqp_decision_gap (M := M) (ω₀ := ω₀) (t := T) (p_acc := p_acc) (δ := 1 / 10)
    (by simpa only [Complex.ofReal_mul] using hG_tot) le_rfl
  have hre_err := boson_abs_phase_real_err (M := M) (ω₀ := ω₀) (T := T) (p_acc := p_acc) hG_tot rfl
  exact ⟨hre_err, by simpa only [r_lor, Complex.ofReal_mul] using hgap_bqp.1,
    by simpa only [r_lor, Complex.ofReal_mul] using hgap_bqp.2⟩

/-- **Part 4 Master Theorem — Continuous Lorentzian Bosonic Bath Extension (`boson_lorentzian_bqp_extension`)**:
    For ANY universal quantum circuit `V : List (UnivGate n_log)`, output qubit `out : Fin n_log`,
    and `Δ_det > 0`, choosing inverse-polynomial Lorentzian linewidth
    `γ = (1 / 40) / (4 * L_C^2 * N * T)` (where `L_C = 2 * T + β = poly(n_log, V.length, 1/Δ_det)`)
    yields a strictly positive continuous Lorentzian bosonic bath `J_γ(ω) > 0` whose damped contour
    kernel satisfies `|exp(-γ |s|) - 1| ≤ γ * T` for `|s| ≤ T` and bosonic exponential contour
    stability `exp(2 * L_C^2 * (N * γ * T)) - 1 ≤ 1 / 20`, preserving the `≤ 1 / 10` readout error
    and `±7 / 30` BQP decision gap for any broadened Green's function within the contour bound! -/
theorem boson_lorentzian_bqp_extension
    {n_log : ℕ} (V : List (UnivGate n_log)) (out : Fin n_log)
    {Δ_det : ℝ} (hΔ : 0 < Δ_det) :
    let n_tot := bosQubits n_log
    let L_ext := bosCompiledLength V out
    let Vb := compileBosonCircuit V out
    let N := modesBos n_tot L_ext
    let M := totalStepsBos n_tot L_ext
    ∃ (k : Fin N → ℕ) (β g T γ : ℝ),
      (∀ p : Fin N, 1 ≤ k p ∧ k p ≤ (2 * n_tot + 5) * (2 * N ^ 3 + N ^ 4 + N ^ 6 + 1) + 1) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      (∀ p : Fin N, Δ_det ≤ ε p) ∧
      0 < β ∧ 0 < g ∧ 0 < T ∧ 0 < γ ∧
      let L_C : ℝ := 2 * T + β
      1 / γ = 160 * L_C ^ 2 * (N : ℝ) * T ∧
      (∀ u : ℝ, 0 < bosonLorentzianJ ε (fun _ => 1) γ u) ∧
      (∀ s : ℝ, |s| ≤ T → |Real.exp (-(γ * |s|)) - 1| ≤ γ * T) ∧
      Real.exp (2 * L_C ^ 2 * ((N : ℝ) * γ * T)) - 1 ≤ 1 / 20 ∧
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
      let H_bos := H₀_diag + (g : ℂ) • fixedBosonImpurity12 (uInBos Vb.circ) (uOutBos Vb.circ) (etaBosC Vb.circ)
      let d_in := dressedBosonAnnih (etaBosC Vb.circ 10)
      let d_out := dressedBosonAnnih (etaBosC Vb.circ 11)
      let G_disc := (gibbs H_bos β * ((fockEvol H_bos T)ᴴ * d_out * fockEvol H_bos T * d_inᴴ)).trace
      ∀ G_lor : ℂ,
        ‖G_lor - G_disc‖ ≤ Real.exp (2 * L_C ^ 2 * ((N : ℝ) * γ * T)) - 1 →
        let r_lor := (I ^ M * Complex.exp (I * ((ε (mainClkModeBos 0) : ℂ) * (T : ℂ))) * G_lor).re
        |r_lor - (1 - 2 * acceptProb V out (fun _ => false))| ≤ 1 / 10 ∧
        (2 / 3 ≤ acceptProb V out (fun _ => false) → r_lor ≤ -(7 / 30)) ∧
        (acceptProb V out (fun _ => false) ≤ 1 / 3 → 7 / 30 ≤ r_lor) := by
  intro n_tot L_ext Vb N M
  have hN_pos_nat : 0 < N := by dsimp [N, modesBos]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  obtain ⟨k, _, _, _, β, g, T,
    hk_bnd, hε_ge, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hβ_pos, _, hg_pos, _, hT_pos, _, _, _, _, _, hG_err⟩ :=
    boson_three_stage_krawtchouk_readout Vb hΔ (η_err := 1 / 20) (by norm_num) (by norm_num)
      1 (by simp) (by simp)
  set ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
  set L_C : ℝ := 2 * T + β
  have hLC_pos : 0 < L_C := by dsimp only [L_C]; linarith
  set γ : ℝ := 1 / (160 * L_C ^ 2 * (N : ℝ) * T)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hinv_γ : 1 / γ = 160 * L_C ^ 2 * (N : ℝ) * T := by dsimp only [γ]; field_simp
  have hJ_pos : ∀ u : ℝ, 0 < bosonLorentzianJ ε (fun _ => 1) γ u :=
    fun u => bosonLorentzianJ_pos hN_pos_nat ε (fun _ => 1) (fun _ => by norm_num) hγ_pos u
  have hdamp : ∀ s : ℝ, |s| ≤ T → |Real.exp (-(γ * |s|)) - 1| ≤ γ * T :=
    fun s hs => lorentzian_damping_error_le (le_of_lt hγ_pos) hs
  have hx_eq : 2 * L_C ^ 2 * ((N : ℝ) * γ * T) = 1 / 80 := by
    dsimp only [γ]; field_simp; ring
  have hexp_le : Real.exp (2 * L_C ^ 2 * ((N : ℝ) * γ * T)) - 1 ≤ 1 / 20 := by
    rw [hx_eq]
    have h := boson_exp_stability_le (x := 1 / 80) (by norm_num) (by norm_num)
    linarith
  have hdiag : circuitPrefixU Vb.circ (Fin.last (bosCompiledLength V out)) (fun _ => false) (fun _ => false) =
      ((1 - 2 * acceptProb V out (fun _ => false) : ℝ) : ℂ) :=
    compileBosonCircuit_diag V out
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hG_err
  rw [hdiag] at hG_err
  refine ⟨k, β, g, T, γ, hk_bnd, hε_ge, hβ_pos, hg_pos, hT_pos, hγ_pos, hinv_γ, hJ_pos, hdamp, hexp_le, ?_⟩
  intro _ _ _ _ _ G_lor hG_lor
  exact boson_lorentzian_triangle hG_err (le_trans hG_lor hexp_le)

end BosonLorentzianExtension

/-! ## Part 6: Concrete Nonvacuous Witness (`theorem_boson_equilibrium_bqp_witness`) -/

section BosonWitness

/-- **Part 5 — Concrete Zero-Hypothesis Bosonic Theorem 8 Witness (`theorem_boson_equilibrium_bqp_witness`)**:
    Instantiates `theorem_boson_equilibrium_bqp_universal` on the concrete 2-qubit universal circuit
    `witnessCircuit` (containing all 4 gates `H, T, T†, CZ`, with `acceptProb witnessCircuit 0 0^2 = 1`)
    at `Δ_det = 1`, certifying strictly positive integer mode energies `∀ p, 1 ≤ k p`,
    positive-semidefinite bosonic Hamiltonian `H_bos ⪰ 0` with unique vacuum ground state `H_bos |0⟩ = 0`
    and gap `≥ 1 / 2`, and verified YES-instance single-particle greater Green's function readout
    `r ≤ -(7 / 30)` with ZERO unproved hypotheses! -/
theorem theorem_boson_equilibrium_bqp_witness :
    let n_tot := bosQubits 2
    let L_ext := bosCompiledLength witnessCircuit 0
    let Vb := compileBosonCircuit witnessCircuit 0
    let N := modesBos n_tot L_ext
    let M := totalStepsBos n_tot L_ext
    ∃ (k : Fin N → ℕ)
      (impIdx : Fin 12 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (β g T : ℝ),
      (∀ p : Fin N, 1 ≤ k p) ∧
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => ((k p : ℝ) : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      impIdx 10 = mainClkModeBos 0 ∧
      impIdx 11 = mainClkModeBos (Fin.last M) ∧
      0 < β ∧ 0 < g ∧ 0 < T ∧
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        Matrix.diagonal (fun c => (fermiSeaEnergy (fun p => (k p : ℝ)) c : ℂ))
      let H_bos := H₀_diag + (g : ℂ) • fixedBosonImpurity12 (uInBos Vb.circ) (uOutBos Vb.circ) (etaBosC Vb.circ)
      let d_in := dressedBosonAnnih (etaBosC Vb.circ 10)
      let d_out := dressedBosonAnnih (etaBosC Vb.circ 11)
      let G_gt := (gibbs H_bos β * ((fockEvol H_bos T)ᴴ * d_out * fockEvol H_bos T * d_inᴴ)).trace
      let r := (I ^ M * Complex.exp (I * (((k (mainClkModeBos 0) : ℝ) : ℂ) * (T : ℂ))) * G_gt).re
      H_bos.IsHermitian ∧
      H_bos *ᵥ (fockBasisVec (fun _ => false)).ofLp = 0 ∧
      H_bos.PosSemidef ∧
      (∀ ψ : EuclideanSpace ℂ (Fin N → Bool), ψ (fun _ => false) = 0 →
        (1 / 2 : ℝ) * ‖ψ‖ ^ 2 ≤ (@inner ℂ _ _ ψ (Matrix.toEuclideanLin H_bos ψ)).re) ∧
      r ≤ -(7 / 30) := by
  intro n_tot L_ext Vb N M
  obtain ⟨_, k, impIdx, W_sp, h_quad, β, g, T,
    hk_bnd, _, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm,
    himp10, _, himp11, _, hβ_pos, _, hg_pos, _, hT_pos, _,
    hH_herm, hH_vac, hH_psd, hH_gap, _, hyes, _⟩ :=
    theorem_boson_equilibrium_bqp_universal witnessCircuit 0 (Δ_det := 1) (by norm_num)
  have hacc : (2 / 3 : ℝ) ≤ acceptProb witnessCircuit 0 (fun _ => false) := by
    rw [witnessCircuit_acceptProb]; norm_num
  have hr_yes := hyes hacc
  refine ⟨k, impIdx, W_sp, h_quad, β, g, T,
    fun p => (hk_bnd p).1, himp_inj, hWsp1, hWsp2,
    by simpa using hquad_eq, hquad_herm, himp10, himp11, hβ_pos, hg_pos, hT_pos,
    by simpa using hH_herm, by simpa using hH_vac, by simpa using hH_psd,
    by simpa using hH_gap, by simpa using hr_yes⟩

end BosonWitness

end ImpurityComplexity.BosonEquilibrium
