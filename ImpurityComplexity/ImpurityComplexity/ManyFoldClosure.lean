/-
Copyright (c) 2026 Aaron Trowbridge. All rights reserved.
Released under the BSD 3-Clause license with Patent Rights Reservation as described in the file LICENSE.
Authors: Aaron Trowbridge, Gemini 4 Neon
-/
import ImpurityComplexity.ManyFoldHardness
import ImpurityComplexity.FloquetRule
import ImpurityComplexity.HardnessBulletproof

/-!
# Proposition 7 Closure: Many-Fold OTOCs, Commuting Boxcar Drives, and `D_osc = Θ(n)`

This module closes Item 3 of the v10 Lean closure plan (Proposition 7, `prop:manyfold` in
Section 7.3, linked to Proposition 4(c), `prop:driven` in Section 3.5):

1. **Part 1 (Discrete Boxcar Nyquist–Wannier Shift Register on `2^{4+2n}` Fock Space):**
   - `hNWPos`: Single-particle `2n × 2n` boxcar bath Hamiltonian in the Nyquist–Wannier basis
     obtained by DFT conjugation of `ω_q = 2 k D + (2D / (2n)) q ∈ [Δ, Δ + 2D)` (`Δ = 2 k D`).
   - `fockEvol_hNWPos_shift`: Using `nyquist_gapped_phase_one` and `dftMatrix_unitary`, proves
     `fockEvol (hNWPos (2*n) D k_gap) (s * π / D)` is the exact zero-dispersion cyclic shift
     `a ↦ (a + s) mod 2n`.
   - `H_bath_nw`: Second-quantized quadratic bath Hamiltonian on the `4 + 2n` fermionic Fock
     space (`4` impurity orbitals `busMode n α s` + `2n` bath modes `bathNWMode n m`).
   - `fockEvol_quadratic_conj_annihilate`: Exact Heisenberg evolution of fermionic annihilation
     operators under any Hermitian quadratic Hamiltonian `∑ h_{ab} c_a† c_b`.
   - `bath_nw_shift_conj_jwSwap`: Exact shift-register conjugation
     `fockEvol H_bath_nw (-m π / D) * jwSwap d_α b_0 * fockEvol H_bath_nw (m π / D) = jwSwap d_α b_m`
     with zero leakage and zero dispersion.
   - `H_bath_nw_norm_le`: Explicit polynomial operator-norm bound
     `‖H_bath_nw n D k_gap‖ ≤ (2n)^2 * (2 k D + 2 D)`.

2. **Part 2 (Part (a): `p`-Fold Keldysh OTOC Circuit Simulation & Discharged `herr`):**
   - `seqProd` & `seqProd_sub_norm_le`: General chronological unitary-product telescoping bound.
   - `FoldSegment` & `circuitFoldSchedule`: Explicit `p = 9 T + 1` folded Keldysh schedule
     simulating an arbitrary `T`-gate universal 2-qubit Pauli circuit (`targets, pauli, angle`)
     plus final readout swap `b_1 ↔ d_1`, with time-independent `H_bath = H_bath_nw` and brief
     `b_0`-only coupling pulses `lam_sw • jwHop d_α b_0` of duration `τ_sw = π / (2 lam_sw)`.
   - `many_fold_otoc_circuit_error`: Telescopes `short_pulse_swap_error` across all `8T + 1`
     swap pulses to prove `‖U_fold - U_ideal‖ ≤ (8T + 1) * τ_sw * ‖H_bath_nw‖`.
   - `proposition_seven_part_a_many_fold_closure`: Explicit polynomial choice of `lam_sw, τ_sw`
     discharging `herr` of `many_fold_bqp_decision_gap` and proving the `17/30` vs `13/30`
     BQP decision gap directly on the impurity density readout `⟨n_{d_1}⟩`.

3. **Part 3 (Part (b): Single-Fold Commuting Boxcar Drive & `D_osc = Θ(n)` in `Floquet.Band`):**
   - `SlotKind`, `slotProfile`, `boxcarDrive`, `circuitDriveSchedule`: Smooth, globally bounded
     (`|f(s)| ≤ 1`), `(D/2)`-Lipschitz commuting modulation `H_bath(s) = f(s) H_bath_nw` with
     `f(0) = 1`, `f = 0` during swap/gate pulses, and exact `±π/D` shift integrals.
   - `commuting_drive_schrodinger_ode`: Exact time-ordered Schrödinger ODE solution
     `U(s) = fockEvol H (∫_a^s f)`.
   - `proposition_seven_part_b_commuting_drive_closure`: Single-fold (`p = 1`) exact simulation
     of an arbitrary `T`-gate universal circuit discharging `herr` of `many_fold_bqp_decision_gap`
     (readout error `= 0 ≤ 1/10`).
   - `boxcar_drive_floquet_band` & `boxcar_drive_D_osc_lower_bound`: Proves `D_osc = Θ(n)` in
     the exact sense of Proposition 4(c) (`Floquet.Band` in `FloquetRule.lean`):
     - Upper bound: `Floquet.Band {-π, π} σ C 1 1 Γ ε0 0 ψ t_tot (2n - 1)` holds;
     - Lower bound: EVERY `Floquet.Band` decomposition `(εbar, ψ_any, D_osc)` of the driven
       boxcar phase `Φ_z(s) = (∫_0^s f) * ε0 z` satisfies `(2n - 1) / 2 ≤ D_osc`.

4. **Part 4 (Concrete Nonvacuous Witness Instance):**
   - `proposition_seven_witness_n2`: Explicit `n = 2`, `T = 2`, `D = 1`, `k_gap = 1` instance
     on the 8-mode (`256`-dim) Fock space satisfying all hypotheses of Parts (a), (b), and `D_osc`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxHeartbeats 800000

namespace ImpurityComplexity

open Matrix Complex MeasureTheory intervalIntegral
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator

/-! ## Part 1: Discrete Boxcar Nyquist–Wannier Shift Register on `2^{4+2n}` Fock Space -/

section DiscreteBoxcarNW

/-- Bath Nyquist–Wannier mode index `m ∈ Fin (2 * n)` embedded in `Fin (4 + 2 * n)`. -/
def bathNWMode (n : ℕ) (m : Fin (2 * n)) : Fin (4 + 2 * n) :=
  ⟨4 + m.1, by omega⟩

lemma bathNWMode_eq_bathMode (n : ℕ) (j : Fin n) (s : Fin 2) :
    bathMode n j s = bathNWMode n ⟨2 * j.1 + s.1, by omega⟩ := by
  ext; simp [bathMode, bathNWMode]; omega

lemma busMode_ne_bathNWMode (n : ℕ) (α s : Fin 2) (m : Fin (2 * n)) :
    busMode n α s ≠ bathNWMode n m := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [busMode, bathNWMode] at hv
  omega

lemma bathNWMode_injective (n : ℕ) : Function.Injective (bathNWMode n) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [bathNWMode] at hv
  exact Fin.ext (by omega)

/-- `L` equally spaced discrete boxcar frequencies on `[Δ, Δ + 2D)` with `Δ = 2 k_gap D`. -/
noncomputable def boxcarFreq (L : ℕ) (D : ℝ) (k_gap : ℤ) (q : Fin L) : ℝ :=
  2 * (k_gap : ℝ) * D + (2 * D / (L : ℝ)) * (q.1 : ℝ)

lemma boxcarFreq_nonneg {L : ℕ} {D : ℝ} {k_gap : ℤ} (hD : 0 < D) (hk : 1 ≤ k_gap) (q : Fin L) :
    0 ≤ boxcarFreq L D k_gap q := by
  unfold boxcarFreq
  have hk' : (1 : ℝ) ≤ (k_gap : ℝ) := by exact_mod_cast hk
  positivity

lemma boxcarFreq_le {L : ℕ} (hL : 0 < L) {D : ℝ} (hD : 0 < D) (k_gap : ℤ) (q : Fin L) :
    boxcarFreq L D k_gap q ≤ 2 * (k_gap : ℝ) * D + 2 * D := by
  unfold boxcarFreq
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hq : (q.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt q.2
  have hterm : (2 * D / (L : ℝ)) * (q.1 : ℝ) ≤ 2 * D := by
    calc (2 * D / (L : ℝ)) * (q.1 : ℝ)
        ≤ (2 * D / (L : ℝ)) * (L : ℝ) := by gcongr
      _ = 2 * D := by field_simp [hLpos.ne']
  linarith

/-- Single-particle `L × L` boxcar bath Hamiltonian in the Nyquist–Wannier basis:
    `hNWPos L D k_gap = F * diag(ω_q) * Fᴴ`, where `F = dftMatrix L`. -/
noncomputable def hNWPos (L : ℕ) (D : ℝ) (k_gap : ℤ) : Matrix (Fin L) (Fin L) ℂ :=
  dftMatrix L * Matrix.diagonal (fun q => (boxcarFreq L D k_gap q : ℂ)) * (dftMatrix L)ᴴ

lemma hNWPos_isHermitian (L : ℕ) (D : ℝ) (k_gap : ℤ) : (hNWPos L D k_gap).IsHermitian := by
  show (hNWPos L D k_gap)ᴴ = hNWPos L D k_gap
  unfold hNWPos
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hd : Matrix.diagonal (star fun q : Fin L => (boxcarFreq L D k_gap q : ℂ)) =
      Matrix.diagonal (fun q : Fin L => (boxcarFreq L D k_gap q : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hab]
  rw [hd]

lemma hNWPos_norm_le {L : ℕ} (hL : 0 < L) {D : ℝ} (hD : 0 < D) {k_gap : ℤ} (hk : 1 ≤ k_gap) :
    ‖hNWPos L D k_gap‖ ≤ 2 * (k_gap : ℝ) * D + 2 * D := by
  have hU := dftMatrix_unitary hL
  have hF1 : ‖dftMatrix L‖ ≤ 1 := norm_unitary_le_one _ hU.2
  have hFH1 : ‖(dftMatrix L)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hF1
  set M_diag : Matrix (Fin L) (Fin L) ℂ := Matrix.diagonal (fun q => (boxcarFreq L D k_gap q : ℂ))
  set B : ℝ := 2 * (k_gap : ℝ) * D + 2 * D
  have hB0 : 0 ≤ B := by
    have hk' : (1 : ℝ) ≤ (k_gap : ℝ) := by exact_mod_cast hk
    dsimp only [B]; positivity
  have hdiag_le : ‖M_diag‖ ≤ B := by
    have hrow : ∀ i : Fin L, ∑ j : Fin L, ‖M_diag i j‖ ≤ B := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [M_diag, Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (boxcarFreq_nonneg hD hk i)]
        exact boxcarFreq_le hL hD k_gap i
      · intro j _ hj; simp [M_diag, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcol : ∀ j : Fin L, ∑ i : Fin L, ‖M_diag i j‖ ≤ B := by
      intro j
      rw [Finset.sum_eq_single j]
      · simp only [M_diag, Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (boxcarFreq_nonneg hD hk j)]
        exact boxcarFreq_le hL hD k_gap j
      · intro i _ hi; simp [M_diag, Matrix.diagonal_apply_ne _ hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc ‖M_diag‖ ≤ Real.sqrt (B * B) := schur_test_opNorm_le M_diag hB0 hB0 hrow hcol
      _ = B := Real.sqrt_mul_self hB0
  calc ‖hNWPos L D k_gap‖
      = ‖dftMatrix L * M_diag * (dftMatrix L)ᴴ‖ := rfl
    _ ≤ ‖dftMatrix L * M_diag‖ * ‖(dftMatrix L)ᴴ‖ := norm_mul_le _ _
    _ ≤ (‖dftMatrix L‖ * ‖M_diag‖) * 1 :=
        mul_le_mul (norm_mul_le _ _) hFH1 (norm_nonneg _) (by positivity)
    _ ≤ (1 * B) * 1 := by gcongr
    _ = B := by ring

/-- Exact roots-of-unity sum identity for `Fin L`:
    `(L : ℂ)⁻¹ * ∑ q : Fin L, exp(2π i d q / L) = 1` if `L ∣ d`, else `0`. -/
private lemma dft_roots_indicator {L : ℕ} (hL : 0 < L) (d : ℤ) :
    ((L : ℂ)⁻¹) * ∑ q : Fin L,
      Complex.exp (I * ((2 * Real.pi * (d : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) =
      if (L : ℤ) ∣ d then 1 else 0 := by
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
  have hL_neR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
  split_ifs with hd
  · rcases hd with ⟨k, rfl⟩
    have hterm : ∀ q : Fin L,
        Complex.exp (I * ((2 * Real.pi * (((L : ℤ) * k : ℤ) : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) = 1 := by
      intro q
      have harg : I * ((2 * Real.pi * (((L : ℤ) * k : ℤ) : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ) =
          ((k * (q.1 : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        push_cast
        field_simp [hL_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hL_ne
  · -- Non-divisible case: geometric sum vanishes
    let ω : ℂ := Complex.exp (I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) : ℂ))
    have hterm : ∀ q : Fin L,
        Complex.exp (I * ((2 * Real.pi * (d : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) = ω ^ q.1 := by
      intro q
      rw [← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun x => ω ^ x) L]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hEq : ((d : ℝ) / (L : ℝ) : ℂ) = (k : ℂ) := by
        have h2 : (2 * (Real.pi : ℂ) * I) * ((d : ℝ) / (L : ℝ) : ℂ) =
            (2 * (Real.pi : ℂ) * I) * (k : ℂ) := by
          calc (2 * (Real.pi : ℂ) * I) * ((d : ℝ) / (L : ℝ) : ℂ)
              = I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) : ℂ) := by push_cast; ring
            _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
            _ = (2 * (Real.pi : ℂ) * I) * (k : ℂ) := by ring
        exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero) h2
      have hEqR : (d : ℝ) / (L : ℝ) = (k : ℝ) := Complex.ofReal_injective (by simpa using hEq)
      have hIntR : (d : ℝ) = (k : ℝ) * (L : ℝ) := (div_eq_iff hL_neR).mp hEqR
      have hInt : d = (L : ℤ) * k := by
        have : d = k * (L : ℤ) := by exact_mod_cast hIntR
        linarith
      exact hd ⟨k, hInt⟩
    rw [geom_sum_eq hω_ne]
    have hpow : ω ^ L = 1 := by
      rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
      refine ⟨d, ?_⟩
      have hmul : (L : ℝ) * (2 * Real.pi * (d : ℝ) / (L : ℝ)) = (d : ℝ) * (2 * Real.pi) := by
        field_simp [hL_neR]
      calc (L : ℂ) * (I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) : ℂ))
          = I * (((L : ℝ) * (2 * Real.pi * (d : ℝ) / (L : ℝ)) : ℝ) : ℂ) := by push_cast; ring
        _ = I * (((d : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hmul]
        _ = (d : ℂ) * (2 * (Real.pi : ℂ) * I) := by push_cast; ring
    rw [hpow, sub_self, zero_div, mul_zero]

/-- **Exact single-particle Nyquist–Wannier shift:**
    For any `L > 0`, `D > 0`, `k_gap : ℤ`, and integer shift `s : ℤ`,
    `(fockEvol (hNWPos L D k_gap) (s * π / D)) a b = 1` iff `L ∣ (b - a - s)`, else `0`. -/
theorem fockEvol_hNWPos_shift {L : ℕ} (hL : 0 < L) {D : ℝ} (hD : 0 < D) (k_gap s : ℤ)
    (a b : Fin L) :
    fockEvol (hNWPos L D k_gap) ((s : ℝ) * Real.pi / D) a b =
      if (L : ℤ) ∣ ((b.1 : ℤ) - (a.1 : ℤ) - s) then 1 else 0 := by
  have hU := dftMatrix_unitary hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
  set M_diag : Matrix (Fin L) (Fin L) ℂ := Matrix.diagonal (fun q => (boxcarFreq L D k_gap q : ℂ))
  have hconj := fockEvol_unitary_conj (dftMatrix L) M_diag hU.1 hU.2 ((s : ℝ) * Real.pi / D)
  have heq : fockEvol (hNWPos L D k_gap) ((s : ℝ) * Real.pi / D) =
      dftMatrix L * fockEvol M_diag ((s : ℝ) * Real.pi / D) * (dftMatrix L)ᴴ := hconj
  have hdiag_evol : fockEvol M_diag ((s : ℝ) * Real.pi / D) =
      Matrix.diagonal (fun q : Fin L =>
        Complex.exp (-I * ((2 * Real.pi * (s : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ))) := by
    unfold fockEvol heat M_diag
    have hsm : (I * (((s : ℝ) * Real.pi / D : ℝ) : ℂ)) •
        (-Matrix.diagonal (fun q : Fin L => (boxcarFreq L D k_gap q : ℂ))) =
        Matrix.diagonal (fun q : Fin L =>
          -I * (s : ℂ) * (Real.pi : ℂ) * (boxcarFreq L D k_gap q : ℂ) / (D : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq,
          smul_eq_mul]; push_cast; ring
      · simp [Matrix.diagonal, hij]
    rw [hsm, Matrix.exp_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      have hexp_pi : NormedSpace.exp (fun q : Fin L =>
          -I * (s : ℂ) * (Real.pi : ℂ) * (boxcarFreq L D k_gap q : ℂ) / (D : ℂ)) i =
          Complex.exp (-I * (s : ℂ) * (Real.pi : ℂ) * (boxcarFreq L D k_gap i : ℂ) / (D : ℂ)) := by
        simp [Complex.exp_eq_exp_ℂ]
      rw [hexp_pi]
      unfold boxcarFreq
      have hsplit : -I * (s : ℂ) * (Real.pi : ℂ) *
            ((2 * (k_gap : ℝ) * D + 2 * D / (L : ℝ) * (i.1 : ℝ) : ℝ) : ℂ) / (D : ℂ) =
          (-I * (s : ℂ) * (Real.pi : ℂ) * ((2 * (k_gap : ℝ) * D : ℝ) : ℂ) / (D : ℂ)) +
          (-I * ((2 * Real.pi * (s : ℝ) * (i.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) := by
        push_cast; field_simp [hD_ne, hL_ne]; ring
      rw [hsplit, Complex.exp_add, nyquist_gapped_phase_one hD k_gap s, one_mul]
    · rfl
  rw [heq, hdiag_evol, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp only [Matrix.conjTranspose_apply, dftMatrix,
    Matrix.of_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  have hsqrt_sq : ((Real.sqrt (L : ℝ) : ℂ)⁻¹) * ((Real.sqrt (L : ℝ) : ℂ)⁻¹) = ((L : ℂ)⁻¹) := by
    rw [← mul_inv]; congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hL_pos.le]; simp
  have hterm : ∀ q : Fin L,
      ((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
        Complex.exp (-I * ((2 * Real.pi * (a.1 : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
        Complex.exp (-I * ((2 * Real.pi * (s : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
      (((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
        Complex.exp ((starRingEnd ℂ) (-I * ((2 * Real.pi * (b.1 : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)))) =
      ((L : ℂ)⁻¹) *
        Complex.exp (I * ((2 * Real.pi * (((b.1 : ℤ) - (a.1 : ℤ) - s : ℤ) : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) := by
    intro q
    have hconj_arg : (starRingEnd ℂ) (-I * ((2 * Real.pi * (b.1 : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) =
        I * ((2 * Real.pi * (b.1 : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ) := by
      rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    rw [hconj_arg]
    calc ((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
          Complex.exp (-I * ((2 * Real.pi * (a.1 : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
          Complex.exp (-I * ((2 * Real.pi * (s : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
          (((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
            Complex.exp (I * ((2 * Real.pi * (b.1 : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)))
        = (((Real.sqrt (L : ℝ) : ℂ)⁻¹) * ((Real.sqrt (L : ℝ) : ℂ)⁻¹)) *
          (Complex.exp (-I * ((2 * Real.pi * (a.1 : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
           Complex.exp (-I * ((2 * Real.pi * (s : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
           Complex.exp (I * ((2 * Real.pi * (b.1 : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ))) := by ring
      _ = ((L : ℂ)⁻¹) *
          Complex.exp (I * ((2 * Real.pi * (((b.1 : ℤ) - (a.1 : ℤ) - s : ℤ) : ℝ) * (q.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) := by
          rw [hsqrt_sq, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  exact dft_roots_indicator hL ((b.1 : ℤ) - (a.1 : ℤ) - s)

/-- Specialization of `fockEvol_hNWPos_shift` at `a = 0` and `s = m`:
    `(fockEvol (hNWPos L D k_gap) (m * π / D)) 0 b = δ_{b, m}`. -/
lemma fockEvol_hNWPos_shift_zero {L : ℕ} (hL : 0 < L) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (m b : Fin L) :
    fockEvol (hNWPos L D k_gap) ((m.1 : ℝ) * Real.pi / D) ⟨0, hL⟩ b =
      if b = m then 1 else 0 := by
  have h := fockEvol_hNWPos_shift hL hD k_gap (m.1 : ℤ) ⟨0, hL⟩ b
  simp only [Int.cast_natCast, Nat.cast_zero, sub_zero] at h
  rw [h]
  congr 1
  apply propext
  constructor
  · intro ⟨q, hq⟩
    have hb : (b.1 : ℤ) < (L : ℤ) := by exact_mod_cast b.2
    have hm : (m.1 : ℤ) < (L : ℤ) := by exact_mod_cast m.2
    have hb0 : (0 : ℤ) ≤ (b.1 : ℤ) := by omega
    have hm0 : (0 : ℤ) ≤ (m.1 : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    exact Fin.ext (by omega)
  · intro heq; subst heq; simp

/-! ### Second-quantized quadratic bath Hamiltonian & exact Heisenberg shift -/

/-- Second-quantized quadratic Hamiltonian on the `2n` bath modes of `Fin (4 + 2 * n) → Bool`. -/
noncomputable def bathQuadHam (n : ℕ) (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
    (h a b) • ((jwAnnihilate (bathNWMode n a))ᴴ * jwAnnihilate (bathNWMode n b))

lemma bathQuadHam_isHermitian (n : ℕ) (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (hh : h.IsHermitian) : (bathQuadHam n h).IsHermitian := by
  show (bathQuadHam n h)ᴴ = bathQuadHam n h
  unfold bathQuadHam
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have hab : star (h a b) = h b a := by
    have := congrFun (congrFun hh.eq b) a
    simpa [Matrix.conjTranspose_apply] using this
  rw [hab]

private lemma jw_quad_comm_annihilate {N : ℕ} (a b m : Fin N) :
    ((jwAnnihilate a)ᴴ * jwAnnihilate b) * jwAnnihilate m -
      jwAnnihilate m * ((jwAnnihilate a)ᴴ * jwAnnihilate b) =
      if a = m then -jwAnnihilate b else 0 := by
  have hbm : jwAnnihilate b * jwAnnihilate m = -(jwAnnihilate m * jwAnnihilate b) :=
    eq_neg_of_add_eq_zero_left (jw_fock_anticomm b m)
  rw [Matrix.mul_assoc, hbm, Matrix.mul_neg, ← Matrix.mul_assoc]
  split_ifs with ham
  · subst ham
    have hcar := jw_fock_car a
    calc -((jwAnnihilate a)ᴴ * jwAnnihilate a * jwAnnihilate b) -
          jwAnnihilate a * ((jwAnnihilate a)ᴴ * jwAnnihilate b)
        = -(((jwAnnihilate a)ᴴ * jwAnnihilate a + jwAnnihilate a * (jwAnnihilate a)ᴴ) *
            jwAnnihilate b) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = -jwAnnihilate b := by rw [hcar, Matrix.one_mul]
  · have hca : (jwAnnihilate a)ᴴ * jwAnnihilate m = -(jwAnnihilate m * (jwAnnihilate a)ᴴ) :=
      eq_neg_of_add_eq_zero_left (jw_create_annih_anticomm_ne ham)
    rw [hca, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, sub_self]

lemma bathQuadHam_comm_bus_annihilate (n : ℕ) (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (α s : Fin 2) :
    bathQuadHam n h * jwAnnihilate (busMode n α s) =
      jwAnnihilate (busMode n α s) * bathQuadHam n h := by
  apply sub_eq_zero.mp
  unfold bathQuadHam
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, jw_quad_comm_annihilate,
    ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathNWMode n α s a).symm), smul_zero]

lemma bathQuadHam_comm_bath_annihilate (n : ℕ) (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (m : Fin (2 * n)) :
    bathQuadHam n h * jwAnnihilate (bathNWMode n m) -
      jwAnnihilate (bathNWMode n m) * bathQuadHam n h =
      -∑ b : Fin (2 * n), (h m b) • jwAnnihilate (bathNWMode n b) := by
  unfold bathQuadHam
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hinner : ∀ a : Fin (2 * n),
      (∑ b : Fin (2 * n), (h a b) • ((jwAnnihilate (bathNWMode n a))ᴴ * jwAnnihilate (bathNWMode n b))) *
          jwAnnihilate (bathNWMode n m) -
        jwAnnihilate (bathNWMode n m) *
          (∑ b : Fin (2 * n), (h a b) • ((jwAnnihilate (bathNWMode n a))ᴴ * jwAnnihilate (bathNWMode n b))) =
      if a = m then -∑ b : Fin (2 * n), (h m b) • jwAnnihilate (bathNWMode n b) else 0 := by
    intro a
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ b : Fin (2 * n),
        (h a b) • ((jwAnnihilate (bathNWMode n a))ᴴ * jwAnnihilate (bathNWMode n b)) *
            jwAnnihilate (bathNWMode n m) -
          jwAnnihilate (bathNWMode n m) *
            ((h a b) • ((jwAnnihilate (bathNWMode n a))ᴴ * jwAnnihilate (bathNWMode n b))) =
        if a = m then -((h m b) • jwAnnihilate (bathNWMode n b)) else 0 := by
      intro b
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, jw_quad_comm_annihilate]
      by_cases ham : a = m
      · subst ham; simp [smul_neg]
      · have hne : bathNWMode n a ≠ bathNWMode n m := fun heq => ham (bathNWMode_injective n heq)
        simp [ham, hne]
    simp_rw [hterm]
    split_ifs with ham
    · rw [Finset.sum_neg_distrib]
    · simp
  simp_rw [hinner]
  simp

private lemma commute_exp_left' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A * B = B * A) :
    NormedSpace.exp A * B = B * NormedSpace.exp A := by
  have hpow : ∀ k : ℕ, A ^ k * B = B * A ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  let fL : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => X * B
        map_add' := fun X Y => Matrix.add_mul X Y B
        map_smul' := fun c X => Matrix.smul_mul c X B }
  let fR : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => B * X
        map_add' := fun X Y => Matrix.mul_add B X Y
        map_smul' := fun c X => Matrix.mul_smul B c X }
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using (NormedSpace.expSeries_summable (𝕂 := ℂ) A)
  change fL (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) =
    fR (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k)
  rw [fL.map_tsum hsum, fR.map_tsum hsum]
  congr 1; funext k
  change (((k.factorial : ℂ)⁻¹) • A ^ k) * B = B * (((k.factorial : ℂ)⁻¹) • A ^ k)
  rw [Matrix.smul_mul, Matrix.mul_smul, hpow k]

private lemma fockEvol_comm_of_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H B : Matrix ι ι ℂ} (hcomm : H * B = B * H) (t : ℝ) :
    fockEvol H t * B = B * fockEvol H t := by
  unfold fockEvol heat
  apply commute_exp_left'
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, hcomm]

private lemma hasDerivAt_fockEvol_pos' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fockEvol H r) (((-I) • H) * fockEvol H s) s := by
  have ha : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • ((-I) • H)))
      (NormedSpace.exp ((s : ℂ) • ((-I) • H)) * ((-I) • H)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) ((-I) • H) (s : ℂ)
  have hb := (ha.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  have hcomm : NormedSpace.exp ((s : ℂ) • ((-I) • H)) * ((-I) • H) =
      ((-I) • H) * NormedSpace.exp ((s : ℂ) • ((-I) • H)) := by
    apply commute_exp_left'
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  have hfun : (fun r : ℝ => fockEvol H r) =
      (fun z : ℂ => NormedSpace.exp (z • ((-I) • H))) ∘ (Complex.ofReal : ℝ → ℂ) := by
    funext u; simp only [Function.comp_apply]; unfold fockEvol heat; congr 1
    rw [smul_smul, smul_neg, ← neg_smul]; congr 1; ring
  have hder : ((-I) • H) * fockEvol H s =
      NormedSpace.exp ((s : ℂ) • ((-I) • H)) * ((-I) • H) := by
    rw [hcomm]; unfold fockEvol heat; congr 2
    rw [smul_smul, smul_neg, ← neg_smul]; congr 1; ring
  rw [hfun, hder]
  simpa [Complex.ofRealCLM_apply] using hb

private lemma hasDerivAt_fockEvol_neg' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fockEvol H (-r)) (fockEvol H (-s) * (I • H)) s := by
  have ha : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H)))
      (NormedSpace.exp ((s : ℂ) • (I • H)) * (I • H)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H) (s : ℂ)
  have hb := (ha.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  have hfun : (fun r : ℝ => fockEvol H (-r)) =
      (fun z : ℂ => NormedSpace.exp (z • (I • H))) ∘ (Complex.ofReal : ℝ → ℂ) := by
    funext u; simp only [Function.comp_apply]; unfold fockEvol heat; congr 1
    rw [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg, smul_smul, mul_comm]
  have hder : fockEvol H (-s) * (I • H) = NormedSpace.exp ((s : ℂ) • (I • H)) * (I • H) := by
    unfold fockEvol heat; congr 2
    rw [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg, smul_smul, mul_comm]
  rw [hfun, hder]
  simpa [Complex.ofRealCLM_apply] using hb

/-- **Exact Heisenberg evolution of bath annihilation operators under any Hermitian quadratic
    bath Hamiltonian `H = bathQuadHam n h`:**
    `(fockEvol H t)ᴴ * c_m * fockEvol H t = ∑ b, (fockEvol h t m b) • c_b`. -/
theorem fockEvol_quadratic_conj_annihilate (n : ℕ)
    (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (hh : h.IsHermitian)
    (m : Fin (2 * n)) (t : ℝ) :
    (fockEvol (bathQuadHam n h) t)ᴴ * jwAnnihilate (bathNWMode n m) *
      fockEvol (bathQuadHam n h) t =
      ∑ b : Fin (2 * n), (fockEvol h t m b) • jwAnnihilate (bathNWMode n b) := by
  set H := bathQuadHam n h
  have hH : H.IsHermitian := bathQuadHam_isHermitian n h hh
  let M : ℝ → Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ := fun s =>
    ∑ b : Fin (2 * n), (fockEvol h s m b) • jwAnnihilate (bathNWMode n b)
  let A : ℝ → Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ := fun s =>
    fockEvol H s * M s * fockEvol H (-s)
  have hM_deriv : ∀ s : ℝ, HasDerivAt M
      (∑ b : Fin (2 * n), ((fockEvol h s * ((-I) • h)) m b) • jwAnnihilate (bathNWMode n b)) s := by
    intro s
    have hsp : HasDerivAt (fun r : ℝ => fockEvol h r) (fockEvol h s * ((-I) • h)) s := by
      have hd := hasDerivAt_fockEvol_pos' h s
      have hc : ((-I) • h) * fockEvol h s = fockEvol h s * ((-I) • h) :=
        (fockEvol_comm_of_comm (by simp) s).symm
      rwa [hc] at hd
    have hcomp : ∀ b : Fin (2 * n), HasDerivAt (fun r : ℝ => fockEvol h r m b)
        ((fockEvol h s * ((-I) • h)) m b) s := by
      intro b
      let ev : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X m b
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      exact (ev.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hsp
    exact HasDerivAt.fun_sum fun b _ => (hcomp b).smul_const (jwAnnihilate (bathNWMode n b))
  have hA_deriv : ∀ s : ℝ, HasDerivAt A 0 s := by
    intro s
    have h1 := hasDerivAt_fockEvol_pos' H s
    have h2 := hM_deriv s
    have h3 := hasDerivAt_fockEvol_neg' H s
    have htot := (h1.mul h2).mul h3
    convert htot using 1
    have hcomm1 : ((-I) • H) * fockEvol H s = fockEvol H s * ((-I) • H) :=
      (fockEvol_comm_of_comm (by simp) s).symm
    have hcomm2 : fockEvol H (-s) * (I • H) = (I • H) * fockEvol H (-s) :=
      fockEvol_comm_of_comm (by simp) (-s)
    set dM := ∑ b : Fin (2 * n), ((fockEvol h s * ((-I) • h)) m b) • jwAnnihilate (bathNWMode n b)
    have hfactor : (((-I) • H * fockEvol H s) * M s + fockEvol H s * dM) * fockEvol H (-s) +
        fockEvol H s * M s * (fockEvol H (-s) * (I • H)) =
        fockEvol H s * (((-I) • (H * M s - M s * H)) + dM) * fockEvol H (-s) := by
      rw [hcomm1, hcomm2]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_sub, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc]
      abel
    have hbracket : ((-I) • (H * M s - M s * H)) + dM = 0 := by
      have hHM : H * M s - M s * H =
          -∑ k : Fin (2 * n), ∑ b : Fin (2 * n),
            (fockEvol h s m k * h k b) • jwAnnihilate (bathNWMode n b) := by
        dsimp only [M]
        rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, bathQuadHam_comm_bath_annihilate,
          smul_neg, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_smul]
      have hdM_eq : dM = ∑ k : Fin (2 * n), ∑ b : Fin (2 * n),
          ((-I) * (fockEvol h s m k * h k b)) • jwAnnihilate (bathNWMode n b) := by
        dsimp only [dM]
        have h1' : ∀ b : Fin (2 * n),
            ((fockEvol h s * ((-I) • h)) m b) • jwAnnihilate (bathNWMode n b) =
            ∑ k : Fin (2 * n), ((-I) * (fockEvol h s m k * h k b)) • jwAnnihilate (bathNWMode n b) := by
          intro b
          rw [Matrix.mul_apply, Finset.sum_smul]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.smul_apply, smul_eq_mul]
          congr 1; ring
        simp_rw [h1']
        exact Finset.sum_comm
      rw [hHM, hdM_eq, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [smul_smul, neg_add_cancel]
    dsimp only [Pi.mul_apply]
    rw [hfactor, hbracket, Matrix.mul_zero, Matrix.zero_mul]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hA_deriv s).differentiableAt)
    (fun s => (hA_deriv s).deriv) t 0
  have hA0 : A 0 = jwAnnihilate (bathNWMode n m) := by
    simp [A, M, fockEvol_zero, Matrix.one_apply]
  rw [hA0] at hconst
  rw [fockEvol_conjTranspose H hH t]
  calc fockEvol H (-t) * jwAnnihilate (bathNWMode n m) * fockEvol H t
      = fockEvol H (-t) * A t * fockEvol H t := by rw [← hconst]
    _ = (fockEvol H (-t) * fockEvol H t) * M t * (fockEvol H (-t) * fockEvol H t) := by
        dsimp only [A]; simp only [Matrix.mul_assoc]
    _ = M t := by rw [← fockEvol_add, neg_add_cancel, fockEvol_zero, Matrix.one_mul, Matrix.mul_one]

/-- The second-quantized discrete boxcar Nyquist–Wannier bath Hamiltonian on `Fin (4 + 2 * n) → Bool`. -/
noncomputable def H_bath_nw (n : ℕ) (D : ℝ) (k_gap : ℤ) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  bathQuadHam n (hNWPos (2 * n) D k_gap)

lemma H_bath_nw_isHermitian (n : ℕ) (D : ℝ) (k_gap : ℤ) :
    (H_bath_nw n D k_gap).IsHermitian :=
  bathQuadHam_isHermitian n _ (hNWPos_isHermitian (2 * n) D k_gap)

/-- Explicit polynomial operator-norm bound on `H_bath_nw n D k_gap`:
    `‖H_bath_nw n D k_gap‖ ≤ (2n)² (2 k D + 2 D)`. -/
theorem H_bath_nw_norm_le {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) {k_gap : ℤ} (hk : 1 ≤ k_gap) :
    ‖H_bath_nw n D k_gap‖ ≤ ((2 * n : ℝ) ^ 2) * (2 * (k_gap : ℝ) * D + 2 * D) := by
  have h2n : 0 < 2 * n := by omega
  have hh_norm := hNWPos_norm_le h2n hD hk
  have hentry : ∀ a b : Fin (2 * n), ‖hNWPos (2 * n) D k_gap a b‖ ≤ 2 * (k_gap : ℝ) * D + 2 * D :=
    fun a b => (norm_apply_le_l2_opNorm _ a b).trans hh_norm
  have hprod_le : ∀ a b : Fin (2 * n),
      ‖(jwAnnihilate (bathNWMode n a))ᴴ * jwAnnihilate (bathNWMode n b)‖ ≤ 1 := by
    intro a b
    have ha := (car_op_norm_le_one _ (jw_fock_car (bathNWMode n a))).2.1
    have hb := (car_op_norm_le_one _ (jw_fock_car (bathNWMode n b))).1
    calc ‖(jwAnnihilate (bathNWMode n a))ᴴ * jwAnnihilate (bathNWMode n b)‖
        ≤ ‖(jwAnnihilate (bathNWMode n a))ᴴ‖ * ‖jwAnnihilate (bathNWMode n b)‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  unfold H_bath_nw bathQuadHam
  calc ‖∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        (hNWPos (2 * n) D k_gap a b) •
          ((jwAnnihilate (bathNWMode n a))ᴴ * jwAnnihilate (bathNWMode n b))‖
      ≤ ∑ a : Fin (2 * n), ‖∑ b : Fin (2 * n),
          (hNWPos (2 * n) D k_gap a b) •
            ((jwAnnihilate (bathNWMode n a))ᴴ * jwAnnihilate (bathNWMode n b))‖ := norm_sum_le _ _
    _ ≤ ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ‖(hNWPos (2 * n) D k_gap a b) •
            ((jwAnnihilate (bathNWMode n a))ᴴ * jwAnnihilate (bathNWMode n b))‖ :=
        Finset.sum_le_sum fun a _ => norm_sum_le _ _
    _ ≤ ∑ _a : Fin (2 * n), ∑ _b : Fin (2 * n), (2 * (k_gap : ℝ) * D + 2 * D) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [norm_smul]
        calc ‖hNWPos (2 * n) D k_gap a b‖ *
              ‖(jwAnnihilate (bathNWMode n a))ᴴ * jwAnnihilate (bathNWMode n b)‖
            ≤ (2 * (k_gap : ℝ) * D + 2 * D) * 1 :=
              mul_le_mul (hentry a b) (hprod_le a b) (norm_nonneg _) (by
                have hk' : (1 : ℝ) ≤ (k_gap : ℝ) := by exact_mod_cast hk
                positivity)
          _ = 2 * (k_gap : ℝ) * D + 2 * D := mul_one _
    _ = ((2 * n : ℝ) ^ 2) * (2 * (k_gap : ℝ) * D + 2 * D) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Exact Nyquist–Wannier shift-register conjugation of the `b_0`-coupled hopping & iSWAP:**
    Evolving by `+m π / D`, pulsing `jwSwap d_α b_0`, and evolving back by `-m π / D`
    implements `jwSwap d_α b_m` (and its adjoint for negative coupling) identically. -/
theorem bath_nw_shift_conj_jwHop {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (α s : Fin 2) (m : Fin (2 * n)) :
    let U := fockEvol (H_bath_nw n D k_gap) ((m.1 : ℝ) * Real.pi / D)
    Uᴴ * jwHop (busMode n α s) (bathNWMode n ⟨0, by omega⟩) * U =
      jwHop (busMode n α s) (bathNWMode n m) := by
  intro U
  have h2n : 0 < 2 * n := by omega
  have hH := H_bath_nw_isHermitian n D k_gap
  have hU_left : Uᴴ * U = 1 := fockEvol_unitary_left _ hH _
  have hU_right : U * Uᴴ = 1 := fockEvol_unitary_right _ hH _
  have hb_ann : Uᴴ * jwAnnihilate (bathNWMode n ⟨0, h2n⟩) * U =
      jwAnnihilate (bathNWMode n m) := by
    dsimp only [U, H_bath_nw]
    rw [fockEvol_quadratic_conj_annihilate n _ (hNWPos_isHermitian (2 * n) D k_gap) ⟨0, h2n⟩ _]
    rw [Finset.sum_eq_single m]
    · rw [fockEvol_hNWPos_shift_zero h2n hD k_gap m m, ite_eq_left_iff.mpr (fun h => absurd rfl h),
        one_smul]
    · intro b _ hbm
      rw [fockEvol_hNWPos_shift_zero h2n hD k_gap m b,
        ite_eq_right_iff.mpr (fun h => absurd h hbm), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hb_cre : Uᴴ * (jwAnnihilate (bathNWMode n ⟨0, h2n⟩))ᴴ * U =
      (jwAnnihilate (bathNWMode n m))ᴴ := by
    have h := congrArg Matrix.conjTranspose hb_ann
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  have hd_comm : U * jwAnnihilate (busMode n α s) = jwAnnihilate (busMode n α s) * U :=
    fockEvol_comm_of_comm (bathQuadHam_comm_bus_annihilate n _ α s) _
  have hd_ann : Uᴴ * jwAnnihilate (busMode n α s) * U = jwAnnihilate (busMode n α s) := by
    rw [Matrix.mul_assoc, ← hd_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul]
  have hd_cre : Uᴴ * (jwAnnihilate (busMode n α s))ᴴ * U = (jwAnnihilate (busMode n α s))ᴴ := by
    have h := congrArg Matrix.conjTranspose hd_ann
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  unfold jwHop
  rw [Matrix.mul_add, Matrix.add_mul]
  have hterm1 : Uᴴ * ((jwAnnihilate (busMode n α s))ᴴ * jwAnnihilate (bathNWMode n ⟨0, h2n⟩)) * U =
      (jwAnnihilate (busMode n α s))ᴴ * jwAnnihilate (bathNWMode n m) := by
    calc Uᴴ * ((jwAnnihilate (busMode n α s))ᴴ * jwAnnihilate (bathNWMode n ⟨0, h2n⟩)) * U
        = (Uᴴ * (jwAnnihilate (busMode n α s))ᴴ * U) *
          (Uᴴ * jwAnnihilate (bathNWMode n ⟨0, h2n⟩) * U) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul]
      _ = (jwAnnihilate (busMode n α s))ᴴ * jwAnnihilate (bathNWMode n m) := by rw [hd_cre, hb_ann]
  have hterm2 : Uᴴ * ((jwAnnihilate (bathNWMode n ⟨0, h2n⟩))ᴴ * jwAnnihilate (busMode n α s)) * U =
      (jwAnnihilate (bathNWMode n m))ᴴ * jwAnnihilate (busMode n α s) := by
    calc Uᴴ * ((jwAnnihilate (bathNWMode n ⟨0, h2n⟩))ᴴ * jwAnnihilate (busMode n α s)) * U
        = (Uᴴ * (jwAnnihilate (bathNWMode n ⟨0, h2n⟩))ᴴ * U) *
          (Uᴴ * jwAnnihilate (busMode n α s) * U) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul]
      _ = (jwAnnihilate (bathNWMode n m))ᴴ * jwAnnihilate (busMode n α s) := by rw [hb_cre, hd_ann]
  rw [hterm1, hterm2]

theorem bath_nw_shift_conj_jwSwap {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (α s : Fin 2) (m : Fin (2 * n)) (sign : Bool) :
    let U := fockEvol (H_bath_nw n D k_gap) ((m.1 : ℝ) * Real.pi / D)
    let S0 := if sign then jwSwap (busMode n α s) (bathNWMode n ⟨0, by omega⟩)
              else (jwSwap (busMode n α s) (bathNWMode n ⟨0, by omega⟩))ᴴ
    let Sm := if sign then jwSwap (busMode n α s) (bathNWMode n m)
              else (jwSwap (busMode n α s) (bathNWMode n m))ᴴ
    Uᴴ * S0 * U = Sm := by
  intro U S0 Sm
  have h2n : 0 < 2 * n := by omega
  have hH := H_bath_nw_isHermitian n D k_gap
  have hUl : Uᴴ * U = 1 := fockEvol_unitary_left _ hH _
  have hUr : U * Uᴴ = 1 := fockEvol_unitary_right _ hH _
  have hne0 : busMode n α s ≠ bathNWMode n ⟨0, h2n⟩ := busMode_ne_bathNWMode n α s _
  have hnem : busMode n α s ≠ bathNWMode n m := busMode_ne_bathNWMode n α s _
  have hS0_eq : jwSwap (busMode n α s) (bathNWMode n ⟨0, h2n⟩) =
      fockEvol (jwHop (busMode n α s) (bathNWMode n ⟨0, h2n⟩)) (Real.pi / 2) := by
    simpa [one_smul, mul_one] using
      (fockEvol_jwHop_pi_div_two hne0 (V := 1) (by norm_num)).symm
  have hSm_eq : jwSwap (busMode n α s) (bathNWMode n m) =
      fockEvol (jwHop (busMode n α s) (bathNWMode n m)) (Real.pi / 2) := by
    simpa [one_smul, mul_one] using
      (fockEvol_jwHop_pi_div_two hnem (V := 1) (by norm_num)).symm
  have hpos : Uᴴ * jwSwap (busMode n α s) (bathNWMode n ⟨0, h2n⟩) * U =
      jwSwap (busMode n α s) (bathNWMode n m) := by
    rw [hS0_eq, hSm_eq]
    have hconj := fockEvol_unitary_conj Uᴴ (jwHop (busMode n α s) (bathNWMode n ⟨0, h2n⟩))
      (by simpa using hUl) (by simpa using hUr) (Real.pi / 2)
    simp only [Matrix.conjTranspose_conjTranspose] at hconj
    rw [← hconj]
    congr 1
    exact bath_nw_shift_conj_jwHop hn hD k_gap α s m
  cases sign
  · simp only [S0, Sm, Bool.false_eq_true, ↓reduceIte]
    have h := congrArg Matrix.conjTranspose hpos
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  · simpa [S0, Sm] using hpos

lemma H_bath_nw_comm_busPauli2Q (n : ℕ) (D : ℝ) (k_gap : ℤ) (g : BusPauli2Q) :
    H_bath_nw n D k_gap * busPauli2QMat n g = busPauli2QMat n g * H_bath_nw n D k_gap := by
  have hH := H_bath_nw_isHermitian n D k_gap
  have hAnn : ∀ α s : Fin 2, H_bath_nw n D k_gap * jwAnnihilate (busMode n α s) =
      jwAnnihilate (busMode n α s) * H_bath_nw n D k_gap :=
    fun α s => bathQuadHam_comm_bus_annihilate n _ α s
  have hCre : ∀ α s : Fin 2, H_bath_nw n D k_gap * (jwAnnihilate (busMode n α s))ᴴ =
      (jwAnnihilate (busMode n α s))ᴴ * H_bath_nw n D k_gap := by
    intro α s
    have hc := congrArg Matrix.conjTranspose (hAnn α s)
    simp only [Matrix.conjTranspose_mul, hH.eq] at hc
    exact hc.symm
  have hG1 : ∀ α s : Fin 2, H_bath_nw n D k_gap * jwGamma1 (busMode n α s) =
      jwGamma1 (busMode n α s) * H_bath_nw n D k_gap := by
    intro α s; unfold jwGamma1
    rw [Matrix.mul_add, Matrix.add_mul, hAnn α s, hCre α s]
  have hG2 : ∀ α s : Fin 2, H_bath_nw n D k_gap * jwGamma2 (busMode n α s) =
      jwGamma2 (busMode n α s) * H_bath_nw n D k_gap := by
    intro α s; unfold jwGamma2
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hCre α s, hAnn α s]
  have hMul : ∀ A B : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ,
      H_bath_nw n D k_gap * A = A * H_bath_nw n D k_gap →
      H_bath_nw n D k_gap * B = B * H_bath_nw n D k_gap →
      H_bath_nw n D k_gap * (A * B) = (A * B) * H_bath_nw n D k_gap := by
    intro A B hA hB
    rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, Matrix.mul_assoc]
  have h1Q : ∀ (α : Fin 2) (p : BusPauli1Q),
      H_bath_nw n D k_gap * busPauli1QMat n α p = busPauli1QMat n α p * H_bath_nw n D k_gap := by
    intro α p
    cases p
    · simp [busPauli1QMat]
    · unfold busPauli1QMat jwBusPauliX
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1; exact hMul _ _ (hG1 α 0) (hG2 α 1)
    · unfold busPauli1QMat jwBusPauliY
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1; exact hMul _ _ (hG2 α 1) (hG2 α 0)
    · unfold busPauli1QMat jwBusPauliZ jwNum
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 2; exact hMul _ _ (hCre α 0) (hAnn α 0)
  exact hMul _ _ (h1Q 0 g.1) (h1Q 1 g.2)

end DiscreteBoxcarNW

/-! ## Part 2: Chronological Unitary Telescoping, Readout Error, and Part (a) `p`-Fold OTOC Closure -/

section ManyFoldOTOC

/-- Chronological (right-to-left) product of a list of time-evolution steps:
    `seqProd [U₀, U₁, ..., U_{K-1}] = U_{K-1} * ... * U₁ * U₀`. -/
noncomputable def seqProd {ι : Type*} [Fintype ι] [DecidableEq ι] :
    List (Matrix ι ι ℂ) → Matrix ι ι ℂ
  | [] => 1
  | U :: rest => seqProd rest * U

lemma seqProd_nil {ι : Type*} [Fintype ι] [DecidableEq ι] :
    seqProd ([] : List (Matrix ι ι ℂ)) = 1 := rfl

lemma seqProd_cons {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (L : List (Matrix ι ι ℂ)) :
    seqProd (U :: L) = seqProd L * U := rfl

lemma seqProd_append {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L₁ L₂ : List (Matrix ι ι ℂ)) :
    seqProd (L₁ ++ L₂) = seqProd L₂ * seqProd L₁ := by
  induction L₁ with
  | nil => simp [seqProd]
  | cons U rest ih =>
    simp only [List.cons_append, seqProd, ih, Matrix.mul_assoc]

lemma seqProd_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℂ)) (hL : ∀ U ∈ L, Uᴴ * U = 1) :
    (seqProd L)ᴴ * seqProd L = 1 := by
  induction L with
  | nil => simp [seqProd]
  | cons U rest ih =>
    have hU := hL U (List.mem_cons_self ..)
    have hR := ih (fun V hV => hL V (List.mem_cons_of_mem U hV))
    simp only [seqProd, Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (seqProd rest)ᴴ, hR, Matrix.one_mul, hU]

/-- General unitary-product telescoping bound for two same-length lists of unitary steps. -/
theorem seqProd_sub_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (L₁ L₂ : List (Matrix ι ι ℂ)) (errs : List ℝ),
      L₁.length = L₂.length →
      L₁.length = errs.length →
      (∀ U ∈ L₁, Uᴴ * U = 1) →
      (∀ V ∈ L₂, Vᴴ * V = 1) →
      (∀ i (hi₁ : i < L₁.length) (hi₂ : i < L₂.length) (hi₃ : i < errs.length),
        ‖L₁[i]'hi₁ - L₂[i]'hi₂‖ ≤ errs[i]'hi₃) →
      ‖seqProd L₁ - seqProd L₂‖ ≤ errs.sum
  | [], [], [], _, _, _, _, _ => by simp [seqProd]
  | U :: r₁, V :: r₂, e :: re, h12, h13, hU1, hV1, herr => by
    have hr12 : r₁.length = r₂.length := by simpa using h12
    have hr13 : r₁.length = re.length := by simpa using h13
    have hU : Uᴴ * U = 1 := hU1 U (List.mem_cons_self ..)
    have hV : Vᴴ * V = 1 := hV1 V (List.mem_cons_self ..)
    have hR₁ : ∀ X ∈ r₁, Xᴴ * X = 1 := fun X hX => hU1 X (List.mem_cons_of_mem U hX)
    have hR₂ : ∀ X ∈ r₂, Xᴴ * X = 1 := fun X hX => hV1 X (List.mem_cons_of_mem V hX)
    have ih := seqProd_sub_norm_le r₁ r₂ re hr12 hr13 hR₁ hR₂
      (fun i hi₁ hi₂ hi₃ => herr (i + 1) (by simpa using hi₁) (by simpa using hi₂) (by simpa using hi₃))
    have h0 : ‖U - V‖ ≤ e := herr 0 (by simp) (by simp) (by simp)
    have hsplit : seqProd (U :: r₁) - seqProd (V :: r₂) =
        (seqProd r₁ - seqProd r₂) * U + seqProd r₂ * (U - V) := by
      simp only [seqProd, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsplit, List.sum_cons]
    have h1 : ‖(seqProd r₁ - seqProd r₂) * U‖ ≤ re.sum := by
      calc ‖(seqProd r₁ - seqProd r₂) * U‖
          ≤ ‖seqProd r₁ - seqProd r₂‖ * ‖U‖ := norm_mul_le _ _
        _ ≤ re.sum * 1 := mul_le_mul ih (norm_unitary_le_one U hU) (norm_nonneg _)
            ((norm_nonneg _).trans ih)
        _ = re.sum := mul_one _
    have h2 : ‖seqProd r₂ * (U - V)‖ ≤ e := by
      calc ‖seqProd r₂ * (U - V)‖
          ≤ ‖seqProd r₂‖ * ‖U - V‖ := norm_mul_le _ _
        _ ≤ 1 * e := mul_le_mul (norm_unitary_le_one _ (seqProd_unitary r₂ hR₂)) h0
            (norm_nonneg _) zero_le_one
        _ = e := one_mul _
    calc ‖(seqProd r₁ - seqProd r₂) * U + seqProd r₂ * (U - V)‖
        ≤ ‖(seqProd r₁ - seqProd r₂) * U‖ + ‖seqProd r₂ * (U - V)‖ := norm_add_le _ _
      _ ≤ re.sum + e := add_le_add h1 h2
      _ = e + re.sum := add_comm _ _
  | [], _ :: _, _, h12, _, _, _, _ => by simp at h12
  | _ :: _, [], _, h12, _, _, _, _ => by simp at h12
  | _ :: _, _ :: _, [], _, h13, _, _, _ => by simp at h13
  | [], [], _ :: _, _, h13, _, _, _ => by simp at h13

/-- Expectation-value perturbation lemma discharging `herr` of `many_fold_bqp_decision_gap`:
    for unitaries `U_act, U_id`, normalized `ψ` (`‖ψ‖ = 1`), and contraction `O` (`‖O‖ ≤ 1`),
    `|Re ⟨U_act ψ, O (U_act ψ)⟩ - Re ⟨U_id ψ, O (U_id ψ)⟩| ≤ 2 * ‖U_act - U_id‖`. -/
theorem expectation_perturbation_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U_act U_id O : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (hUa : U_actᴴ * U_act = 1) (hUi : U_idᴴ * U_id = 1) (hO : ‖O‖ ≤ 1) (hψ : ‖ψ‖ = 1) :
    |(inner ℂ (Matrix.toEuclideanLin U_act ψ) (Matrix.toEuclideanLin O (Matrix.toEuclideanLin U_act ψ))).re -
     (inner ℂ (Matrix.toEuclideanLin U_id ψ) (Matrix.toEuclideanLin O (Matrix.toEuclideanLin U_id ψ))).re| ≤
      2 * ‖U_act - U_id‖ := by
  have hlin : ∀ (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι), ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
    intro A v; rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.le_opNorm _ _
  set φa := Matrix.toEuclideanLin U_act ψ
  set φi := Matrix.toEuclideanLin U_id ψ
  have hφa : ‖φa‖ ≤ 1 := by
    calc ‖φa‖ ≤ ‖U_act‖ * ‖ψ‖ := hlin U_act ψ
      _ ≤ 1 * 1 := mul_le_mul (norm_unitary_le_one U_act hUa) hψ.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hφi : ‖φi‖ ≤ 1 := by
    calc ‖φi‖ ≤ ‖U_id‖ * ‖ψ‖ := hlin U_id ψ
      _ ≤ 1 * 1 := mul_le_mul (norm_unitary_le_one U_id hUi) hψ.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hdiff : φa - φi = Matrix.toEuclideanLin (U_act - U_id) ψ := by
    ext k; simp [φa, φi, Matrix.toEuclideanLin]
  have hφd : ‖φa - φi‖ ≤ ‖U_act - U_id‖ := by
    rw [hdiff]
    calc ‖Matrix.toEuclideanLin (U_act - U_id) ψ‖
        ≤ ‖U_act - U_id‖ * ‖ψ‖ := hlin (U_act - U_id) ψ
      _ = ‖U_act - U_id‖ := by rw [hψ, mul_one]
  have hsplit : inner ℂ φa (Matrix.toEuclideanLin O φa) - inner ℂ φi (Matrix.toEuclideanLin O φi) =
      inner ℂ (φa - φi) (Matrix.toEuclideanLin O φa) +
      inner ℂ φi (Matrix.toEuclideanLin O (φa - φi)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  have h1 : ‖inner ℂ (φa - φi) (Matrix.toEuclideanLin O φa)‖ ≤ ‖U_act - U_id‖ := by
    calc ‖inner ℂ (φa - φi) (Matrix.toEuclideanLin O φa)‖
        ≤ ‖φa - φi‖ * ‖Matrix.toEuclideanLin O φa‖ := norm_inner_le_norm _ _
      _ ≤ ‖U_act - U_id‖ * (‖O‖ * ‖φa‖) :=
          mul_le_mul hφd (hlin O φa) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖U_act - U_id‖ * (1 * 1) := by gcongr
      _ = ‖U_act - U_id‖ := by ring
  have h2 : ‖inner ℂ φi (Matrix.toEuclideanLin O (φa - φi))‖ ≤ ‖U_act - U_id‖ := by
    calc ‖inner ℂ φi (Matrix.toEuclideanLin O (φa - φi))‖
        ≤ ‖φi‖ * ‖Matrix.toEuclideanLin O (φa - φi)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖O‖ * ‖φa - φi‖) :=
          mul_le_mul hφi (hlin O (φa - φi)) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖U_act - U_id‖) := by gcongr
      _ = ‖U_act - U_id‖ := by ring
  calc |(inner ℂ φa (Matrix.toEuclideanLin O φa)).re - (inner ℂ φi (Matrix.toEuclideanLin O φi)).re|
      = |(inner ℂ φa (Matrix.toEuclideanLin O φa) - inner ℂ φi (Matrix.toEuclideanLin O φi)).re| := by
        rw [Complex.sub_re]
    _ ≤ ‖inner ℂ φa (Matrix.toEuclideanLin O φa) - inner ℂ φi (Matrix.toEuclideanLin O φi)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖inner ℂ (φa - φi) (Matrix.toEuclideanLin O φa)‖ +
        ‖inner ℂ φi (Matrix.toEuclideanLin O (φa - φi))‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖U_act - U_id‖ + ‖U_act - U_id‖ := add_le_add h1 h2
    _ = 2 * ‖U_act - U_id‖ := by ring

/-- Ideal single 2-qubit logical Pauli gate `e^{-i θ P_{j₀, j₁}}` on the `2n`-mode bath. -/
noncomputable def idealBathGate (n : ℕ) (j : Fin 2 → Fin n) (g : BusPauli2Q) (θ : ℝ) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  fockEvol ((θ : ℂ) • bathPauli2QMat n j g) 1

/-- Ideal `T`-gate universal quantum circuit on the `2n`-mode bath (chronological order
    `gate 0` first, `gate (T-1)` last). -/
noncomputable def idealBathCircuit (n : ℕ) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  seqProd ((List.finRange T).map fun r => idealBathGate n (targets r) (pauli r) (angle r))

/-- Ideal readout swap `S_read = jwSwap(d_1, b_1)` mapping the `|1⟩`-rail of logical qubit 0
    (`bathMode n 0 1`) onto the impurity orbital `d_1` (`busMode n 0 1`). -/
noncomputable def idealReadoutSwap (n : ℕ) (hn : 0 < n) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  jwSwap (busMode n 0 1) (bathNWMode n ⟨1, by omega⟩)

/-- Exact readout identity: `S_readᴴ * n_{d_1} * S_read = n_{b_1}` (`bathMode n 0 1`). -/
lemma idealReadoutSwap_conj_impNum {n : ℕ} (hn : 0 < n) :
    (idealReadoutSwap n hn)ᴴ * jwNum (busMode n 0 1) * idealReadoutSwap n hn =
      jwNum (bathMode n ⟨0, hn⟩ 1) := by
  have hne : busMode n 0 1 ≠ bathNWMode n ⟨1, by omega⟩ := busMode_ne_bathNWMode n 0 1 _
  have hS_eq : idealReadoutSwap n hn =
      fockEvol (jwHop (busMode n 0 1) (bathNWMode n ⟨1, by omega⟩)) (Real.pi / 2) := by
    unfold idealReadoutSwap
    simpa [one_smul, mul_one] using
      (fockEvol_jwHop_pi_div_two hne (V := 1) (by norm_num)).symm
  have hSr : idealReadoutSwap n hn * (idealReadoutSwap n hn)ᴴ = 1 := by
    rw [hS_eq]; exact fockEvol_unitary_right _ (jwHop_isHermitian _ _) _
  have hmode : bathNWMode n ⟨1, by omega⟩ = bathMode n ⟨0, hn⟩ 1 := by
    ext; simp [bathNWMode, bathMode]
  unfold jwNum
  calc (idealReadoutSwap n hn)ᴴ * ((jwAnnihilate (busMode n 0 1))ᴴ * jwAnnihilate (busMode n 0 1)) *
        idealReadoutSwap n hn
      = ((idealReadoutSwap n hn)ᴴ * (jwAnnihilate (busMode n 0 1))ᴴ * idealReadoutSwap n hn) *
        ((idealReadoutSwap n hn)ᴴ * jwAnnihilate (busMode n 0 1) * idealReadoutSwap n hn) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (idealReadoutSwap n hn) (idealReadoutSwap n hn)ᴴ, hSr, Matrix.one_mul]
    _ = (I • (jwAnnihilate (bathNWMode n ⟨1, by omega⟩))ᴴ) *
        ((-I) • jwAnnihilate (bathNWMode n ⟨1, by omega⟩)) := by
        unfold idealReadoutSwap
        rw [jwSwap_conj_create_left hne, jwSwap_conj_annihilate_left hne]
    _ = (jwAnnihilate (bathMode n ⟨0, hn⟩ 1))ᴴ * jwAnnihilate (bathMode n ⟨0, hn⟩ 1) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmode]
        have hI : I * (-I) = 1 := by linear_combination -Complex.I_mul_I
        rw [hI, one_smul]

lemma jwNum_opNorm_le_one {N : ℕ} (p : Fin N) : ‖jwNum p‖ ≤ 1 :=
  (car_op_norm_le_one _ (jw_fock_car p)).2.2

private lemma inner_toEuclideanLin_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S U O : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanLin (S * U) ψ)
      (Matrix.toEuclideanLin O (Matrix.toEuclideanLin (S * U) ψ)) =
    inner ℂ (Matrix.toEuclideanLin U ψ)
      (Matrix.toEuclideanLin (Sᴴ * O * S) (Matrix.toEuclideanLin U ψ)) := by
  have hofLp : ∀ (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι),
      (Matrix.toEuclideanLin A v).ofLp = A *ᵥ v.ofLp := fun _ _ => rfl
  have h1 : ∀ (A : Matrix ι ι ℂ) (v w : EuclideanSpace ℂ ι),
      inner ℂ (Matrix.toEuclideanLin A v) w = inner ℂ v (Matrix.toEuclideanLin Aᴴ w) := by
    intro A v w
    simp only [EuclideanSpace.inner_eq_star_dotProduct, hofLp, dotProduct,
      Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcomp : ∀ (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι),
      Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
    intro A B v
    apply WithLp.ofLp_injective 2
    rw [hofLp, hofLp, hofLp, Matrix.mulVec_mulVec]
  rw [hcomp S U ψ, h1 S, ← hcomp Sᴴ, ← hcomp _ S]

/-- Ideal acceptance probability `p_ideal = Re ⟨U_circ ψ₀, n_{b_1} (U_circ ψ₀)⟩` equals
    `Re ⟨(S_read * U_circ) ψ₀, n_{d_1} ((S_read * U_circ) ψ₀)⟩`. -/
lemma ideal_readout_eq_imp_density {n : ℕ} (hn : 0 < n)
    (U_circ : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)
    (ψ₀ : EuclideanSpace ℂ (Fin (4 + 2 * n) → Bool)) :
    (inner ℂ (Matrix.toEuclideanLin (idealReadoutSwap n hn * U_circ) ψ₀)
      (Matrix.toEuclideanLin (jwNum (busMode n 0 1))
        (Matrix.toEuclideanLin (idealReadoutSwap n hn * U_circ) ψ₀))).re =
    (inner ℂ (Matrix.toEuclideanLin U_circ ψ₀)
      (Matrix.toEuclideanLin (jwNum (bathMode n ⟨0, hn⟩ 1))
        (Matrix.toEuclideanLin U_circ ψ₀))).re :=
  congrArg Complex.re <| by
    rw [inner_toEuclideanLin_conj (idealReadoutSwap n hn) U_circ (jwNum (busMode n 0 1)) ψ₀,
      idealReadoutSwap_conj_impNum hn]

private lemma conj_four_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D G : Matrix ι ι ℂ) :
    Dᴴ * (Cᴴ * (Bᴴ * (Aᴴ * (G * (A * (B * (C * D))))))) =
      (A * B * C * D)ᴴ * G * (A * B * C * D) := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma conj_four_prod_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D G : Matrix ι ι ℂ) :
    (A * B * C * D)ᴴ * G * (A * B * C * D) =
      Dᴴ * Cᴴ * Bᴴ * Aᴴ * G * A * B * C * D := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma busBathSwap_conj_fockEvol (n : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1)
    (g : BusPauli2Q) (θ : ℝ) :
    (busBathSwap n j)ᴴ * fockEvol ((θ : ℂ) • busPauli2QMat n g) 1 * busBathSwap n j =
      idealBathGate n j g θ := by
  have hconj := fockEvol_unitary_conj (busBathSwap n j)ᴴ ((θ : ℂ) • busPauli2QMat n g)
    (by simpa using (busBathSwap_unitary n j).1) (by simpa using (busBathSwap_unitary n j).2) 1
  simp only [Matrix.conjTranspose_conjTranspose] at hconj
  unfold idealBathGate
  rw [← hconj]
  congr 1
  simp only [Matrix.mul_smul, Matrix.smul_mul, busBathSwap_conj_busPauli2Q n j hj g]

/-! ### Explicit `p`-fold Keldysh OTOC Evolution with Time-Independent `H_bath_nw` -/

/-- A single forward (`fwd = true`) or backward (`fwd = false`) Keldysh fold segment with
    time-independent bath `H_bath_nw`, impurity Hamiltonian `H_imp`, and `b_0`-only coupling `H_hyb`. -/
structure FoldSegment (n : ℕ) where
  fwd : Bool
  dur : ℝ
  H_imp : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ
  H_hyb : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ

/-- Actual unitary generated by a Keldysh segment under the time-independent bath `H_bath_nw`:
    `e^{-i dur (H_bath + H_imp + H_hyb)}` on forward branches, `e^{+i dur (H_bath + H_imp + H_hyb)}`
    on backward branches. -/
noncomputable def foldSegmentUnitary {n : ℕ} (D : ℝ) (k_gap : ℤ) (seg : FoldSegment n) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  let H_tot := H_bath_nw n D k_gap + seg.H_imp + seg.H_hyb
  if seg.fwd then fockEvol H_tot seg.dur else fockEvol (-H_tot) seg.dur

lemma foldSegmentUnitary_unitary {n : ℕ} (D : ℝ) (k_gap : ℤ) (seg : FoldSegment n)
    (himp : seg.H_imp.IsHermitian) (hhyb : seg.H_hyb.IsHermitian) :
    (foldSegmentUnitary D k_gap seg)ᴴ * foldSegmentUnitary D k_gap seg = 1 := by
  have hH : (H_bath_nw n D k_gap + seg.H_imp + seg.H_hyb).IsHermitian :=
    ((H_bath_nw_isHermitian n D k_gap).add himp).add hhyb
  unfold foldSegmentUnitary
  split_ifs
  · exact fockEvol_unitary_left _ hH _
  · exact fockEvol_unitary_left _ hH.neg _

/-- 3-segment folded single-mode swap block (`b_m ↔ d_{α,s}`):
    1. Forward free bath shift `+m π / D` (`H_imp = H_hyb = 0`)
    2. Forward brief coupling pulse `±lam_sw • jwHop(d_{α,s}, b_0)` for `τ_sw = π / (2 lam_sw)`
    3. Backward free bath shift `-m π / D` (`H_imp = H_hyb = 0`). -/
noncomputable def foldSwapMode {n : ℕ} (hn : 0 < n) (D lam_sw : ℝ)
    (α s : Fin 2) (m : Fin (2 * n)) (sign : Bool) : List (FoldSegment n) :=
  let H_sw := (((if sign then (1 : ℝ) else -1) * lam_sw : ℝ) : ℂ) •
    jwHop (busMode n α s) (bathNWMode n ⟨0, by omega⟩)
  [ ⟨true, (m.1 : ℝ) * Real.pi / D, 0, 0⟩,
    ⟨true, Real.pi / (2 * lam_sw), 0, H_sw⟩,
    ⟨false, (m.1 : ℝ) * Real.pi / D, 0, 0⟩ ]

/-- Exact operator-norm error of `foldSwapMode` against `(jwSwap d_{α,s} b_m)^{±1}`:
    at most `(π / (2 lam_sw)) * ‖H_bath_nw n D k_gap‖` via `short_pulse_swap_error`. -/
lemma foldSwapMode_error {n : ℕ} (hn : 0 < n) {D lam_sw : ℝ} (hD : 0 < D) (hlam : 0 < lam_sw)
    (k_gap : ℤ) (α s : Fin 2) (m : Fin (2 * n)) (sign : Bool) :
    let U_act := seqProd ((foldSwapMode hn D lam_sw α s m sign).map (foldSegmentUnitary D k_gap))
    let U_id := if sign then jwSwap (busMode n α s) (bathNWMode n m)
                else (jwSwap (busMode n α s) (bathNWMode n m))ᴴ
    U_actᴴ * U_act = 1 ∧ U_idᴴ * U_id = 1 ∧
      ‖U_act - U_id‖ ≤ (Real.pi / (2 * lam_sw)) * ‖H_bath_nw n D k_gap‖ := by
  intro U_act U_id
  have h2n : 0 < 2 * n := by omega
  have hH := H_bath_nw_isHermitian n D k_gap
  have hne0 : busMode n α s ≠ bathNWMode n ⟨0, h2n⟩ := busMode_ne_bathNWMode n α s _
  have hnem : busMode n α s ≠ bathNWMode n m := busMode_ne_bathNWMode n α s _
  set H_sw : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
    (((if sign then (1 : ℝ) else -1) * lam_sw : ℝ) : ℂ) •
      jwHop (busMode n α s) (bathNWMode n ⟨0, h2n⟩)
  have hHsw : H_sw.IsHermitian := by
    show H_swᴴ = H_sw
    simp only [H_sw, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (jwHop_isHermitian _ _).eq]
  set U_sh := fockEvol (H_bath_nw n D k_gap) ((m.1 : ℝ) * Real.pi / D)
  have hUsh_u : U_shᴴ * U_sh = 1 := fockEvol_unitary_left _ hH _
  have hUsh_adj : fockEvol (-(H_bath_nw n D k_gap)) ((m.1 : ℝ) * Real.pi / D) = U_shᴴ := by
    rw [fockEvol_conjTranspose _ hH]
    unfold fockEvol heat; congr 1
    simp [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg]
  set τ := Real.pi / (2 * lam_sw)
  have hτ : 0 ≤ τ := by positivity
  have hUact_eq : U_act = U_shᴴ * fockEvol (H_bath_nw n D k_gap + H_sw) τ * U_sh := by
    simp only [U_act, foldSwapMode, List.map_cons, List.map_nil, seqProd, Matrix.one_mul,
      foldSegmentUnitary, ↓reduceIte, Bool.false_eq_true, add_zero, hUsh_adj, Matrix.mul_assoc]
    rfl
  set S0 := if sign then jwSwap (busMode n α s) (bathNWMode n ⟨0, h2n⟩)
            else (jwSwap (busMode n α s) (bathNWMode n ⟨0, h2n⟩))ᴴ
  have hS0_evol : fockEvol H_sw τ = S0 := by
    cases sign
    · simp only [H_sw, S0, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      have h1 : fockEvol (((-lam_sw : ℝ) : ℂ) • jwHop (busMode n α s) (bathNWMode n ⟨0, h2n⟩)) τ =
          (fockEvol ((lam_sw : ℂ) • jwHop (busMode n α s) (bathNWMode n ⟨0, h2n⟩)) τ)ᴴ := by
        have hLh : ((lam_sw : ℂ) • jwHop (busMode n α s) (bathNWMode n ⟨0, h2n⟩)).IsHermitian := by
          show ((lam_sw : ℂ) • jwHop _ _)ᴴ = _
          simp [Matrix.conjTranspose_smul, (jwHop_isHermitian _ _).eq]
        rw [fockEvol_conjTranspose _ hLh]
        unfold fockEvol heat; congr 1
        simp [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg]
      rw [h1, fockEvol_jwHop_pi_div_two hne0 hlam]
    · simp only [H_sw, S0, ↓reduceIte, one_mul]
      exact fockEvol_jwHop_pi_div_two hne0 hlam
  have hUid_eq : U_id = U_shᴴ * S0 * U_sh :=
    (bath_nw_shift_conj_jwSwap hn hD k_gap α s m sign).symm
  have hUact_u : U_actᴴ * U_act = 1 := by
    apply seqProd_unitary
    intro X hX
    simp only [foldSwapMode, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact foldSegmentUnitary_unitary D k_gap _ Matrix.isHermitian_zero Matrix.isHermitian_zero
    · exact foldSegmentUnitary_unitary D k_gap _ Matrix.isHermitian_zero hHsw
    · exact foldSegmentUnitary_unitary D k_gap _ Matrix.isHermitian_zero Matrix.isHermitian_zero
  have hUid_u : U_idᴴ * U_id = 1 := by
    have hSm_eq : jwSwap (busMode n α s) (bathNWMode n m) =
        fockEvol (jwHop (busMode n α s) (bathNWMode n m)) (Real.pi / 2) := by
      simpa [one_smul, mul_one] using
        (fockEvol_jwHop_pi_div_two hnem (V := 1) (by norm_num)).symm
    cases sign
    · simp only [U_id, Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_conjTranspose, hSm_eq]
      exact fockEvol_unitary_right _ (jwHop_isHermitian _ _) _
    · simp only [U_id, ↓reduceIte, hSm_eq]
      exact fockEvol_unitary_left _ (jwHop_isHermitian _ _) _
  refine ⟨hUact_u, hUid_u, ?_⟩
  rw [hUact_eq, hUid_eq, ← hS0_evol]
  have hsub : U_shᴴ * fockEvol (H_bath_nw n D k_gap + H_sw) τ * U_sh -
      U_shᴴ * fockEvol H_sw τ * U_sh =
      U_shᴴ * (fockEvol (H_bath_nw n D k_gap + H_sw) τ - fockEvol H_sw τ) * U_sh := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have hshort := short_pulse_swap_error (H_bath_nw n D k_gap) H_sw hH hHsw hτ
  have hUsh1 : ‖U_sh‖ ≤ 1 := norm_unitary_le_one U_sh hUsh_u
  have hUshH1 : ‖U_shᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUsh1
  calc ‖U_shᴴ * (fockEvol (H_bath_nw n D k_gap + H_sw) τ - fockEvol H_sw τ) * U_sh‖
      ≤ ‖U_shᴴ * (fockEvol (H_bath_nw n D k_gap + H_sw) τ - fockEvol H_sw τ)‖ * ‖U_sh‖ :=
        norm_mul_le _ _
    _ ≤ (‖U_shᴴ‖ * ‖fockEvol (H_bath_nw n D k_gap + H_sw) τ - fockEvol H_sw τ‖) * 1 :=
        mul_le_mul (norm_mul_le _ _) hUsh1 (norm_nonneg _) (by positivity)
    _ ≤ (1 * (τ * ‖H_bath_nw n D k_gap‖)) * 1 := by gcongr
    _ = τ * ‖H_bath_nw n D k_gap‖ := by ring

/-- 2-segment folded impurity gate block (`H_hyb = 0`):
    1. Forward evolution under `H_bath_nw + θ • busPauli2QMat n g` for duration `1`
    2. Backward free bath evolution `-H_bath_nw` for duration `1` (exact cancellation!). -/
noncomputable def foldImpGate (n : ℕ) (g : BusPauli2Q) (θ : ℝ) : List (FoldSegment n) :=
  [ ⟨true, 1, (θ : ℂ) • busPauli2QMat n g, 0⟩,
    ⟨false, 1, 0, 0⟩ ]

/-- Exact zero-error execution of `foldImpGate`: the backward free bath leg cancels `H_bath_nw`
    identically since `[H_bath_nw, busPauli2QMat n g] = 0`. -/
lemma foldImpGate_exact (n : ℕ) (D : ℝ) (k_gap : ℤ) (g : BusPauli2Q) (θ : ℝ) :
    seqProd ((foldImpGate n g θ).map (foldSegmentUnitary D k_gap)) =
      fockEvol ((θ : ℂ) • busPauli2QMat n g) 1 := by
  have hcomm : H_bath_nw n D k_gap * ((θ : ℂ) • busPauli2QMat n g) =
      ((θ : ℂ) • busPauli2QMat n g) * H_bath_nw n D k_gap := by
    rw [Matrix.mul_smul, Matrix.smul_mul, H_bath_nw_comm_busPauli2Q]
  have hneg : fockEvol (-(H_bath_nw n D k_gap)) 1 = fockEvol (H_bath_nw n D k_gap) (-1) := by
    unfold fockEvol heat; congr 1
    simp [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg]
  simp only [foldImpGate, List.map_cons, List.map_nil, seqProd, Matrix.one_mul,
    foldSegmentUnitary, ↓reduceIte, Bool.false_eq_true, add_zero, hneg]
  rw [fockEvol_add_commute _ _ hcomm 1, ← Matrix.mul_assoc, ← fockEvol_add,
    neg_add_cancel, fockEvol_zero, Matrix.one_mul]

/-- Complete folded schedule for one 2-qubit logical gate `(j, g, θ)`:
    4-mode swap-in (`busBathSwap n j`), exact impurity gate, 4-mode swap-out (`(busBathSwap n j)ᴴ`). -/
noncomputable def foldGateBlock {n : ℕ} (hn : 0 < n) (D lam_sw : ℝ)
    (j : Fin 2 → Fin n) (g : BusPauli2Q) (θ : ℝ) : List (FoldSegment n) :=
  let m00 : Fin (2 * n) := ⟨2 * (j 0).1 + 0, by omega⟩
  let m01 : Fin (2 * n) := ⟨2 * (j 0).1 + 1, by omega⟩
  let m10 : Fin (2 * n) := ⟨2 * (j 1).1 + 0, by omega⟩
  let m11 : Fin (2 * n) := ⟨2 * (j 1).1 + 1, by omega⟩
  -- Swap-in: chronological order m11, m10, m01, m00 so left-ordered product = busBathSwap n j
  foldSwapMode hn D lam_sw 1 1 m11 true ++
  foldSwapMode hn D lam_sw 1 0 m10 true ++
  foldSwapMode hn D lam_sw 0 1 m01 true ++
  foldSwapMode hn D lam_sw 0 0 m00 true ++
  -- Impurity gate (zero error)
  foldImpGate n g θ ++
  -- Swap-out: chronological order m00, m01, m10, m11 with sign=false so left-ordered product = (busBathSwap n j)ᴴ
  foldSwapMode hn D lam_sw 0 0 m00 false ++
  foldSwapMode hn D lam_sw 0 1 m01 false ++
  foldSwapMode hn D lam_sw 1 0 m10 false ++
  foldSwapMode hn D lam_sw 1 1 m11 false

lemma foldGateBlock_error {n : ℕ} (hn : 0 < n) {D lam_sw : ℝ} (hD : 0 < D) (hlam : 0 < lam_sw)
    (k_gap : ℤ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (g : BusPauli2Q) (θ : ℝ) :
    let U_act := seqProd ((foldGateBlock hn D lam_sw j g θ).map (foldSegmentUnitary D k_gap))
    let U_id := idealBathGate n j g θ
    U_actᴴ * U_act = 1 ∧ U_idᴴ * U_id = 1 ∧
      ‖U_act - U_id‖ ≤ 8 * ((Real.pi / (2 * lam_sw)) * ‖H_bath_nw n D k_gap‖) := by
  intro U_act U_id
  set m00 : Fin (2 * n) := ⟨2 * (j 0).1 + 0, by omega⟩
  set m01 : Fin (2 * n) := ⟨2 * (j 0).1 + 1, by omega⟩
  set m10 : Fin (2 * n) := ⟨2 * (j 1).1 + 0, by omega⟩
  set m11 : Fin (2 * n) := ⟨2 * (j 1).1 + 1, by omega⟩
  have hm00 : bathNWMode n m00 = bathMode n (j 0) 0 := by ext; simp [bathNWMode, bathMode, m00]
  have hm01 : bathNWMode n m01 = bathMode n (j 0) 1 := by ext; simp [bathNWMode, bathMode, m01]; omega
  have hm10 : bathNWMode n m10 = bathMode n (j 1) 0 := by ext; simp [bathNWMode, bathMode, m10]
  have hm11 : bathNWMode n m11 = bathMode n (j 1) 1 := by ext; simp [bathNWMode, bathMode, m11]; omega
  set A1 := seqProd ((foldSwapMode hn D lam_sw 1 1 m11 true).map (foldSegmentUnitary D k_gap))
  set A2 := seqProd ((foldSwapMode hn D lam_sw 1 0 m10 true).map (foldSegmentUnitary D k_gap))
  set A3 := seqProd ((foldSwapMode hn D lam_sw 0 1 m01 true).map (foldSegmentUnitary D k_gap))
  set A4 := seqProd ((foldSwapMode hn D lam_sw 0 0 m00 true).map (foldSegmentUnitary D k_gap))
  set A5 := seqProd ((foldImpGate n g θ).map (foldSegmentUnitary D k_gap))
  set A6 := seqProd ((foldSwapMode hn D lam_sw 0 0 m00 false).map (foldSegmentUnitary D k_gap))
  set A7 := seqProd ((foldSwapMode hn D lam_sw 0 1 m01 false).map (foldSegmentUnitary D k_gap))
  set A8 := seqProd ((foldSwapMode hn D lam_sw 1 0 m10 false).map (foldSegmentUnitary D k_gap))
  set A9 := seqProd ((foldSwapMode hn D lam_sw 1 1 m11 false).map (foldSegmentUnitary D k_gap))
  set B1 := jwSwap (busMode n 1 1) (bathNWMode n m11)
  set B2 := jwSwap (busMode n 1 0) (bathNWMode n m10)
  set B3 := jwSwap (busMode n 0 1) (bathNWMode n m01)
  set B4 := jwSwap (busMode n 0 0) (bathNWMode n m00)
  set B5 := fockEvol ((θ : ℂ) • busPauli2QMat n g) 1
  set B6 := (jwSwap (busMode n 0 0) (bathNWMode n m00))ᴴ
  set B7 := (jwSwap (busMode n 0 1) (bathNWMode n m01))ᴴ
  set B8 := (jwSwap (busMode n 1 0) (bathNWMode n m10))ᴴ
  set B9 := (jwSwap (busMode n 1 1) (bathNWMode n m11))ᴴ
  have h1 := foldSwapMode_error hn hD hlam k_gap 1 1 m11 true
  have h2 := foldSwapMode_error hn hD hlam k_gap 1 0 m10 true
  have h3 := foldSwapMode_error hn hD hlam k_gap 0 1 m01 true
  have h4 := foldSwapMode_error hn hD hlam k_gap 0 0 m00 true
  have h5_eq : A5 = B5 := foldImpGate_exact n D k_gap g θ
  have hB5_u : B5ᴴ * B5 = 1 := by
    apply fockEvol_unitary_left
    show ((θ : ℂ) • busPauli2QMat n g)ᴴ = _
    simp [Matrix.conjTranspose_smul, (busPauli2QMat_isHermitian n g).eq]
  have h6 := foldSwapMode_error hn hD hlam k_gap 0 0 m00 false
  have h7 := foldSwapMode_error hn hD hlam k_gap 0 1 m01 false
  have h8 := foldSwapMode_error hn hD hlam k_gap 1 0 m10 false
  have h9 := foldSwapMode_error hn hD hlam k_gap 1 1 m11 false
  have hUact_eq : U_act = seqProd [A1, A2, A3, A4, A5, A6, A7, A8, A9] := by
    simp only [U_act, foldGateBlock, List.map_append, seqProd_append, seqProd, Matrix.one_mul,
      Matrix.mul_assoc]
    rfl
  have hUid_eq : U_id = seqProd [B1, B2, B3, B4, B5, B6, B7, B8, B9] := by
    have hS : busBathSwap n j = B4 * B3 * B2 * B1 := by
      unfold busBathSwap; rw [← hm00, ← hm01, ← hm10, ← hm11]
    have hgate : (B4 * B3 * B2 * B1)ᴴ * B5 * (B4 * B3 * B2 * B1) = U_id := by
      rw [← hS]
      exact busBathSwap_conj_fockEvol n j hj g θ
    rw [← hgate]
    simp only [seqProd, Matrix.one_mul]
    exact conj_four_prod_left B4 B3 B2 B1 B5
  set e := (Real.pi / (2 * lam_sw)) * ‖H_bath_nw n D k_gap‖
  have hL1_u : ∀ U ∈ [A1, A2, A3, A4, A5, A6, A7, A8, A9], Uᴴ * U = 1 := by
    intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · exact h4.1
    · rw [h5_eq]; exact hB5_u
    · exact h6.1
    · exact h7.1
    · exact h8.1
    · exact h9.1
  have hL2_u : ∀ V ∈ [B1, B2, B3, B4, B5, B6, B7, B8, B9], Vᴴ * V = 1 := by
    intro V hV
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
    rcases hV with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.2.1
    · exact h2.2.1
    · exact h3.2.1
    · exact h4.2.1
    · exact hB5_u
    · exact h6.2.1
    · exact h7.2.1
    · exact h8.2.1
    · exact h9.2.1
  refine ⟨hUact_eq ▸ seqProd_unitary _ hL1_u, hUid_eq ▸ seqProd_unitary _ hL2_u, ?_⟩
  rw [hUact_eq, hUid_eq]
  have htel := seqProd_sub_norm_le [A1, A2, A3, A4, A5, A6, A7, A8, A9]
    [B1, B2, B3, B4, B5, B6, B7, B8, B9] [e, e, e, e, 0, e, e, e, e]
    rfl rfl hL1_u hL2_u (by
      intro i hi1 _ _
      simp only [List.length_cons, List.length_nil] at hi1
      interval_cases i
      · exact h1.2.2
      · exact h2.2.2
      · exact h3.2.2
      · exact h4.2.2
      · simp [h5_eq]
      · exact h6.2.2
      · exact h7.2.2
      · exact h8.2.2
      · exact h9.2.2)
  refine htel.trans_eq ?_
  simp only [List.sum_cons, List.sum_nil]
  ring

/-- Complete `p`-fold Keldysh schedule for a `T`-gate universal circuit plus final readout swap.
    Total segments = `26 * T + 3`, total backward-to-forward fold reversals = `9 * T + 1`. -/
noncomputable def circuitFoldSchedule {n : ℕ} (hn : 0 < n) (D lam_sw : ℝ) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    List (FoldSegment n) :=
  ((List.finRange T).flatMap fun r => foldGateBlock hn D lam_sw (targets r) (pauli r) (angle r)) ++
    foldSwapMode hn D lam_sw 0 1 ⟨1, by omega⟩ true

/-- Count of backward (`fwd = false`) segments in a Keldysh fold schedule (= number of folds `p`). -/
def foldCount {n : ℕ} (L : List (FoldSegment n)) : ℕ :=
  (L.filter fun seg => !seg.fwd).length

lemma foldCount_circuitFoldSchedule {n : ℕ} (hn : 0 < n) (D lam_sw : ℝ) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    foldCount (circuitFoldSchedule hn D lam_sw targets pauli angle) = 9 * T + 1 := by
  have hswap : ∀ α s m sign, foldCount (foldSwapMode hn D lam_sw α s m sign) = 1 := by
    intro α s m sign; simp [foldCount, foldSwapMode]
  have hgate : ∀ j g θ, foldCount (foldGateBlock hn D lam_sw j g θ) = 9 := by
    intro j g θ
    simp [foldCount, foldGateBlock, foldSwapMode, foldImpGate]
  have happ : ∀ L₁ L₂ : List (FoldSegment n), foldCount (L₁ ++ L₂) = foldCount L₁ + foldCount L₂ := by
    intro L₁ L₂; simp [foldCount, List.filter_append]
  have hflat : ∀ (L : List (Fin T)),
      foldCount (L.flatMap fun r => foldGateBlock hn D lam_sw (targets r) (pauli r) (angle r)) =
        9 * L.length := by
    intro L; induction L with
    | nil => simp [foldCount]
    | cons r rest ih =>
      rw [List.flatMap_cons, happ, hgate, ih, List.length_cons]; omega
  unfold circuitFoldSchedule
  rw [happ, hflat, hswap, List.length_finRange]

/-- **Telescoped unitary error bound for the `p = 9T + 1`-fold OTOC circuit simulation:**
    `‖U_fold - S_read * U_circ‖ ≤ (8 * T + 1) * (π / (2 lam_sw)) * ‖H_bath_nw n D k_gap‖`. -/
theorem many_fold_otoc_circuit_error {n : ℕ} (hn : 0 < n) {D lam_sw : ℝ} (hD : 0 < D) (hlam : 0 < lam_sw)
    (k_gap : ℤ) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (hdist : ∀ r, targets r 0 ≠ targets r 1)
    (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    let U_fold := seqProd ((circuitFoldSchedule hn D lam_sw targets pauli angle).map
      (foldSegmentUnitary D k_gap))
    let U_ideal := idealReadoutSwap n hn * idealBathCircuit n targets pauli angle
    U_foldᴴ * U_fold = 1 ∧ U_idealᴴ * U_ideal = 1 ∧
      ‖U_fold - U_ideal‖ ≤ ((8 * T + 1 : ℕ) : ℝ) * ((Real.pi / (2 * lam_sw)) * ‖H_bath_nw n D k_gap‖) := by
  intro U_fold U_ideal
  set e := (Real.pi / (2 * lam_sw)) * ‖H_bath_nw n D k_gap‖
  have hcirc : ∀ (L : List (Fin T)),
      let Ua := seqProd ((L.flatMap fun r =>
        foldGateBlock hn D lam_sw (targets r) (pauli r) (angle r)).map (foldSegmentUnitary D k_gap))
      let Ui := seqProd (L.map fun r => idealBathGate n (targets r) (pauli r) (angle r))
      Uaᴴ * Ua = 1 ∧ Uiᴴ * Ui = 1 ∧ ‖Ua - Ui‖ ≤ (8 * L.length : ℝ) * e := by
    intro L
    induction L with
    | nil => simp [seqProd]
    | cons r rest ih =>
      obtain ⟨hrest_a, hrest_i, hrest_e⟩ := ih
      have hg := foldGateBlock_error hn hD hlam k_gap (targets r) (hdist r) (pauli r) (angle r)
      dsimp only
      rw [List.flatMap_cons, List.map_append, seqProd_append, List.map_cons, seqProd_cons]
      set Ur_a := seqProd ((foldGateBlock hn D lam_sw (targets r) (pauli r) (angle r)).map
        (foldSegmentUnitary D k_gap))
      set Ur_i := idealBathGate n (targets r) (pauli r) (angle r)
      set Urest_a := seqProd ((rest.flatMap fun r =>
        foldGateBlock hn D lam_sw (targets r) (pauli r) (angle r)).map (foldSegmentUnitary D k_gap))
      set Urest_i := seqProd (rest.map fun r => idealBathGate n (targets r) (pauli r) (angle r))
      have hua : (Urest_a * Ur_a)ᴴ * (Urest_a * Ur_a) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Urest_aᴴ,
          hrest_a, Matrix.one_mul, hg.1]
      have hui : (Urest_i * Ur_i)ᴴ * (Urest_i * Ur_i) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Urest_iᴴ,
          hrest_i, Matrix.one_mul, hg.2.1]
      refine ⟨hua, hui, ?_⟩
      have hsplit : Urest_a * Ur_a - Urest_i * Ur_i =
          (Urest_a - Urest_i) * Ur_a + Urest_i * (Ur_a - Ur_i) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hsplit]
      have h1 : ‖(Urest_a - Urest_i) * Ur_a‖ ≤ (8 * rest.length : ℝ) * e := by
        calc ‖(Urest_a - Urest_i) * Ur_a‖
            ≤ ‖Urest_a - Urest_i‖ * ‖Ur_a‖ := norm_mul_le _ _
          _ ≤ ((8 * rest.length : ℝ) * e) * 1 :=
              mul_le_mul hrest_e (norm_unitary_le_one _ hg.1) (norm_nonneg _)
                ((norm_nonneg _).trans hrest_e)
          _ = (8 * rest.length : ℝ) * e := mul_one _
      have h2 : ‖Urest_i * (Ur_a - Ur_i)‖ ≤ 8 * e := by
        calc ‖Urest_i * (Ur_a - Ur_i)‖
            ≤ ‖Urest_i‖ * ‖Ur_a - Ur_i‖ := norm_mul_le _ _
          _ ≤ 1 * (8 * e) := mul_le_mul (norm_unitary_le_one _ hrest_i) hg.2.2
              (norm_nonneg _) zero_le_one
          _ = 8 * e := one_mul _
      calc ‖(Urest_a - Urest_i) * Ur_a + Urest_i * (Ur_a - Ur_i)‖
          ≤ ‖(Urest_a - Urest_i) * Ur_a‖ + ‖Urest_i * (Ur_a - Ur_i)‖ := norm_add_le _ _
        _ ≤ (8 * rest.length : ℝ) * e + 8 * e := add_le_add h1 h2
        _ = (8 * ((r :: rest).length : ℝ)) * e := by simp; ring
  have hc := hcirc (List.finRange T)
  have hread := foldSwapMode_error hn hD hlam k_gap 0 1 ⟨1, by omega⟩ true
  simp only [↓reduceIte] at hread
  have hUf_eq : U_fold =
      seqProd ((foldSwapMode hn D lam_sw 0 1 ⟨1, by omega⟩ true).map (foldSegmentUnitary D k_gap)) *
      seqProd (((List.finRange T).flatMap fun r =>
        foldGateBlock hn D lam_sw (targets r) (pauli r) (angle r)).map (foldSegmentUnitary D k_gap)) := by
    simp only [U_fold, circuitFoldSchedule, List.map_append, seqProd_append]
  set R_a := seqProd ((foldSwapMode hn D lam_sw 0 1 ⟨1, by omega⟩ true).map (foldSegmentUnitary D k_gap))
  set R_i := idealReadoutSwap n hn
  set C_a := seqProd (((List.finRange T).flatMap fun r =>
    foldGateBlock hn D lam_sw (targets r) (pauli r) (angle r)).map (foldSegmentUnitary D k_gap))
  set C_i := idealBathCircuit n targets pauli angle
  have hUf_u : U_foldᴴ * U_fold = 1 := by
    rw [hUf_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R_aᴴ,
      hread.1, Matrix.one_mul, hc.1]
  have hRi_u : R_iᴴ * R_i = 1 := hread.2.1
  have hCi_u : C_iᴴ * C_i = 1 := hc.2.1
  have hUi_u : U_idealᴴ * U_ideal = 1 := by
    change (R_i * C_i)ᴴ * (R_i * C_i) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R_iᴴ,
      hRi_u, Matrix.one_mul, hCi_u]
  refine ⟨hUf_u, hUi_u, ?_⟩
  rw [hUf_eq]
  have hsplit : R_a * C_a - R_i * C_i = (R_a - R_i) * C_a + R_i * (C_a - C_i) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hsplit]
  have h1 : ‖(R_a - R_i) * C_a‖ ≤ e := by
    calc ‖(R_a - R_i) * C_a‖ ≤ ‖R_a - R_i‖ * ‖C_a‖ := norm_mul_le _ _
      _ ≤ e * 1 := mul_le_mul hread.2.2 (norm_unitary_le_one _ hc.1) (norm_nonneg _)
          ((norm_nonneg _).trans hread.2.2)
      _ = e := mul_one _
  have h2 : ‖R_i * (C_a - C_i)‖ ≤ (8 * T : ℝ) * e := by
    have hce : ‖C_a - C_i‖ ≤ (8 * T : ℝ) * e := by
      simpa [C_a, C_i, idealBathCircuit, List.length_finRange] using hc.2.2
    calc ‖R_i * (C_a - C_i)‖ ≤ ‖R_i‖ * ‖C_a - C_i‖ := norm_mul_le _ _
      _ ≤ 1 * ((8 * T : ℝ) * e) := mul_le_mul (norm_unitary_le_one _ hread.2.1) hce
          (norm_nonneg _) zero_le_one
      _ = (8 * T : ℝ) * e := one_mul _
  calc ‖(R_a - R_i) * C_a + R_i * (C_a - C_i)‖
      ≤ ‖(R_a - R_i) * C_a‖ + ‖R_i * (C_a - C_i)‖ := norm_add_le _ _
    _ ≤ e + (8 * T : ℝ) * e := add_le_add h1 h2
    _ = ((8 * T + 1 : ℕ) : ℝ) * e := by push_cast; ring

/-- **Proposition 7(a) End-to-End Closure (Many-Fold OTOCs, `herr` Discharged):**
    For any `n ≥ 1`, bandwidth `D > 0`, integer gap `k_gap ≥ 1`, universal `T`-gate circuit
    `(targets, pauli, angle)` with `targets r 0 ≠ targets r 1`, and normalized initial state
    `ψ₀` (`‖ψ₀‖ = 1`), choosing the explicit polynomial swap pulse amplitude
    `lam_sw = 10 * π * (8 * T + 1) * (2n)² * (2 k_gap D + 2 D)` and duration
    `τ_sw = π / (2 lam_sw)` gives a `(9T + 1)`-fold Keldysh evolution `U_fold` with time-independent
    boxcar bath `H_bath_nw n D k_gap` whose impurity density readout
    `p_meas = Re ⟨U_fold ψ₀, n_{d_1} (U_fold ψ₀)⟩` approximates the ideal circuit acceptance
    probability `p_ideal = Re ⟨U_circ ψ₀, n_{b_1} (U_circ ψ₀)⟩` within `1 / 10`, discharging
    `herr` of `many_fold_bqp_decision_gap` and separating YES (`≥ 2/3`) from NO (`≤ 1/3`)
    by `17/30` vs `13/30`. -/
theorem proposition_seven_part_a_many_fold_closure
    {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) {k_gap : ℤ} (hk : 1 ≤ k_gap)
    {T : ℕ} (targets : Fin T → (Fin 2 → Fin n)) (hdist : ∀ r, targets r 0 ≠ targets r 1)
    (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (4 + 2 * n) → Bool)) (hψ₀ : ‖ψ₀‖ = 1) :
    let E_act : ℝ := ((2 * n : ℝ) ^ 2) * (2 * (k_gap : ℝ) * D + 2 * D)
    let lam_sw : ℝ := 10 * Real.pi * ((8 * T + 1 : ℕ) : ℝ) * E_act
    let sched := circuitFoldSchedule hn D lam_sw targets pauli angle
    let U_fold := seqProd (sched.map (foldSegmentUnitary D k_gap))
    let U_circ := idealBathCircuit n targets pauli angle
    let p_meas : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_fold ψ₀)
        (Matrix.toEuclideanLin (jwNum (busMode n 0 1)) (Matrix.toEuclideanLin U_fold ψ₀))).re
    let p_ideal : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_circ ψ₀)
        (Matrix.toEuclideanLin (jwNum (bathMode n ⟨0, hn⟩ 1)) (Matrix.toEuclideanLin U_circ ψ₀))).re
    foldCount sched = 9 * T + 1 ∧
    |p_meas - p_ideal| ≤ 1 / 10 ∧
    (2 / 3 ≤ p_ideal → 17 / 30 ≤ p_meas) ∧
    (p_ideal ≤ 1 / 3 → p_meas ≤ 13 / 30) := by
  intro E_act lam_sw sched U_fold U_circ p_meas p_ideal
  have hk' : (1 : ℝ) ≤ (k_gap : ℝ) := by exact_mod_cast hk
  have hE_pos : 0 < E_act := by
    dsimp only [E_act]
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hM_pos : (0 : ℝ) < ((8 * T + 1 : ℕ) : ℝ) := by positivity
  have hlam_pos : 0 < lam_sw := by dsimp only [lam_sw]; positivity
  have hnorm_H := H_bath_nw_norm_le hn hD hk
  have herr_circ := many_fold_otoc_circuit_error hn hD hlam_pos k_gap targets hdist pauli angle
  have hU_err : ‖U_fold - idealReadoutSwap n hn * U_circ‖ ≤ 1 / 20 := by
    calc ‖U_fold - idealReadoutSwap n hn * U_circ‖
        ≤ ((8 * T + 1 : ℕ) : ℝ) * ((Real.pi / (2 * lam_sw)) * ‖H_bath_nw n D k_gap‖) := herr_circ.2.2
      _ ≤ ((8 * T + 1 : ℕ) : ℝ) * ((Real.pi / (2 * lam_sw)) * E_act) := by gcongr
      _ = 1 / 20 := by
          dsimp only [lam_sw]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi, hE_pos.ne', hM_pos.ne']
          ring
  have hp_eq : p_ideal =
      (inner ℂ (Matrix.toEuclideanLin (idealReadoutSwap n hn * U_circ) ψ₀)
        (Matrix.toEuclideanLin (jwNum (busMode n 0 1))
          (Matrix.toEuclideanLin (idealReadoutSwap n hn * U_circ) ψ₀))).re :=
    (ideal_readout_eq_imp_density hn U_circ ψ₀).symm
  have hpert : |p_meas - p_ideal| ≤ 2 * (1 / 20) := by
    rw [hp_eq]
    have h1 := expectation_perturbation_le U_fold (idealReadoutSwap n hn * U_circ)
      (jwNum (busMode n 0 1)) ψ₀ herr_circ.1 herr_circ.2.1 (jwNum_opNorm_le_one _) hψ₀
    exact h1.trans (by linarith)
  have hgap := many_fold_bqp_decision_gap p_meas p_ideal (1 / 20) hpert le_rfl
  exact ⟨foldCount_circuitFoldSchedule hn D lam_sw targets pauli angle,
    hpert.trans (by norm_num), hgap.1, hgap.2⟩

end ManyFoldOTOC

/-! ## Part 3: Part (b) Single-Fold Commuting Boxcar Drive & `D_osc = Θ(n)` in `Floquet.Band` -/

section CommutingBoxcarDrive

/-- Exact time-ordered evolution of a commuting drive `H(s) = f(s) H`:
    `U(s) = fockEvol H (∫_a^s f)` satisfies `d/ds U(s) = (-i f(s) H) U(s)` with `U(a) = 1`. -/
theorem commuting_drive_schrodinger_ode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (f : ℝ → ℝ) (hf : Continuous f) (a s : ℝ) :
    HasDerivAt (fun r : ℝ => fockEvol H (∫ u in a..r, f u))
      (((-I) • ((f s : ℂ) • H)) * fockEvol H (∫ u in a..s, f u)) s := by
  have hint : HasDerivAt (fun r : ℝ => ∫ u in a..r, f u) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a s)
      (hf.stronglyMeasurableAtFilter volume (nhds s)) hf.continuousAt
  have hev := hasDerivAt_fockEvol_pos' H (∫ u in a..s, f u)
  refine (hev.scomp s hint).congr_deriv ?_
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Elementary uniform-duration (`τ = 2π / D`) slot types for the single-fold commuting drive. -/
inductive DriveSlot
  | initRamp
  | shiftRight
  | shiftLeft
  | swap (α s : Fin 2) (sign : Bool)
  | impGate (g : BusPauli2Q) (θ : ℝ)

/-- Normalized smooth drive profile `f_slot(u) ∈ [-1, 1]` on `[0, 2π / D]`. -/
noncomputable def slotProfile (D : ℝ) (slot : DriveSlot) (u : ℝ) : ℝ :=
  match slot with
  | .initRamp => (1 + Real.cos (D * u / 2)) / 2
  | .shiftRight => (1 - Real.cos (D * u)) / 2
  | .shiftLeft => -((1 - Real.cos (D * u)) / 2)
  | .swap _ _ _ => 0
  | .impGate _ _ => 0

/-- Net integer tape-head displacement of a slot: `±1` for shifts/initRamp, `0` for swap/gate. -/
def slotDelta : DriveSlot → ℤ
  | .initRamp => 1
  | .shiftRight => 1
  | .shiftLeft => -1
  | .swap _ _ _ => 0
  | .impGate _ _ => 0

lemma slotProfile_abs_le_one (D : ℝ) (slot : DriveSlot) (u : ℝ) :
    |slotProfile D slot u| ≤ 1 := by
  cases slot with
  | initRamp =>
    simp only [slotProfile]
    have hc := Real.abs_cos_le_one (D * u / 2)
    rw [abs_le] at hc ⊢; constructor <;> linarith
  | shiftRight =>
    simp only [slotProfile]
    have hc := Real.abs_cos_le_one (D * u)
    rw [abs_le] at hc ⊢; constructor <;> linarith
  | shiftLeft =>
    simp only [slotProfile, abs_neg]
    have hc := Real.abs_cos_le_one (D * u)
    rw [abs_le] at hc ⊢; constructor <;> linarith
  | swap _ _ _ => simp [slotProfile]
  | impGate _ _ => simp [slotProfile]

lemma slotProfile_continuous (D : ℝ) (slot : DriveSlot) : Continuous (slotProfile D slot) := by
  cases slot <;> unfold slotProfile <;> fun_prop

lemma slotProfile_at_zero (D : ℝ) (slot : DriveSlot) :
    slotProfile D slot 0 = if slot matches .initRamp then 1 else 0 := by
  cases slot <;> simp [slotProfile]

lemma slotProfile_at_tau {D : ℝ} (hD : 0 < D) (slot : DriveSlot) :
    slotProfile D slot (2 * Real.pi / D) = 0 := by
  have hDne : D ≠ 0 := hD.ne'
  cases slot with
  | initRamp =>
    simp only [slotProfile]
    have harg : D * (2 * Real.pi / D) / 2 = Real.pi := by field_simp [hDne]
    rw [harg, Real.cos_pi]; norm_num
  | shiftRight =>
    simp only [slotProfile]
    have harg : D * (2 * Real.pi / D) = 2 * Real.pi := by field_simp [hDne]
    rw [harg, Real.cos_two_pi]; norm_num
  | shiftLeft =>
    simp only [slotProfile]
    have harg : D * (2 * Real.pi / D) = 2 * Real.pi := by field_simp [hDne]
    rw [harg, Real.cos_two_pi]; norm_num
  | swap _ _ _ => simp [slotProfile]
  | impGate _ _ => simp [slotProfile]

lemma slotProfile_lipschitz {D : ℝ} (hD : 0 < D) (slot : DriveSlot) (u v : ℝ) :
    |slotProfile D slot u - slotProfile D slot v| ≤ (D / 2) * |u - v| := by
  have hderiv : ∀ x : ℝ, ∃ d : ℝ, HasDerivAt (slotProfile D slot) d x ∧ |d| ≤ D / 2 := by
    intro x
    cases slot with
    | initRamp =>
      refine ⟨-(D / 4) * Real.sin (D * x / 2), ?_, ?_⟩
      · have h1 : HasDerivAt (fun r : ℝ => D * r / 2) (D / 2) x := by
          simpa [mul_one] using ((hasDerivAt_id x).const_mul D).div_const 2
        have h2 := ((h1.cos).const_add 1).div_const 2
        have hfn : slotProfile D .initRamp = fun r => (1 + Real.cos (D * r / 2)) / 2 := rfl
        rw [hfn]; convert h2 using 1; ring
      · rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
        have hs := Real.abs_sin_le_one (D * x / 2)
        nlinarith
    | shiftRight =>
      refine ⟨(D / 2) * Real.sin (D * x), ?_, ?_⟩
      · have h1 : HasDerivAt (fun r : ℝ => D * r) D x := by
          simpa [mul_one] using (hasDerivAt_id x).const_mul D
        have h2 := ((h1.cos).const_sub 1).div_const 2
        have hfn : slotProfile D .shiftRight = fun r => (1 - Real.cos (D * r)) / 2 := rfl
        rw [hfn]; convert h2 using 1; ring
      · rw [abs_mul, abs_of_pos (by positivity)]
        have hs := Real.abs_sin_le_one (D * x)
        nlinarith
    | shiftLeft =>
      refine ⟨-(D / 2) * Real.sin (D * x), ?_, ?_⟩
      · have h1 : HasDerivAt (fun r : ℝ => D * r) D x := by
          simpa [mul_one] using (hasDerivAt_id x).const_mul D
        have h2 := (((h1.cos).const_sub 1).div_const 2).neg
        have hfn : slotProfile D .shiftLeft = fun r => -((1 - Real.cos (D * r)) / 2) := rfl
        rw [hfn]; convert h2 using 1; ring
      · rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
        have hs := Real.abs_sin_le_one (D * x)
        nlinarith
    | swap _ _ _ => exact ⟨0, hasDerivAt_const x 0, by simp; positivity⟩
    | impGate _ _ => exact ⟨0, hasDerivAt_const x 0, by simp; positivity⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := slotProfile D slot) (s := Set.univ)
    (C := D / 2) (fun x _ => (hderiv x).choose_spec.1.differentiableAt)
    (fun x _ => by
      have hd := (hderiv x).choose_spec
      rw [hd.1.deriv, Real.norm_eq_abs]; exact hd.2)
    convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using hmvt

/-- Exact full-slot integral: `∫_0^{2π/D} slotProfile D slot u du = slotDelta slot * (π / D)`. -/
lemma slotProfile_integral {D : ℝ} (hD : 0 < D) (slot : DriveSlot) :
    ∫ u in (0 : ℝ)..(2 * Real.pi / D), slotProfile D slot u =
      (slotDelta slot : ℝ) * (Real.pi / D) := by
  have hDne : D ≠ 0 := hD.ne'
  cases slot with
  | initRamp =>
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / D),
        HasDerivAt (fun r : ℝ => r / 2 + Real.sin (D * r / 2) / D)
          (slotProfile D .initRamp x) x := by
      intro x _
      have h1 : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      have h2 : HasDerivAt (fun r : ℝ => D * r / 2) (D / 2) x := by
        simpa [mul_one] using ((hasDerivAt_id x).const_mul D).div_const 2
      have h3 := h1.add ((h2.sin).div_const D)
      convert h3 using 1
      simp only [slotProfile]; field_simp [hDne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((slotProfile_continuous D .initRamp).intervalIntegrable _ _)]
    have harg : D * (2 * Real.pi / D) / 2 = Real.pi := by field_simp [hDne]
    rw [harg, Real.sin_pi]; simp [slotDelta]; ring
  | shiftRight =>
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / D),
        HasDerivAt (fun r : ℝ => r / 2 - Real.sin (D * r) / (2 * D))
          (slotProfile D .shiftRight x) x := by
      intro x _
      have h1 : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      have h2 : HasDerivAt (fun r : ℝ => D * r) D x := by
        simpa [mul_one] using (hasDerivAt_id x).const_mul D
      have h3 := h1.sub ((h2.sin).div_const (2 * D))
      convert h3 using 1
      simp only [slotProfile]; field_simp [hDne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((slotProfile_continuous D .shiftRight).intervalIntegrable _ _)]
    have harg : D * (2 * Real.pi / D) = 2 * Real.pi := by field_simp [hDne]
    rw [harg, Real.sin_two_pi]; simp [slotDelta]; ring
  | shiftLeft =>
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / D),
        HasDerivAt (fun r : ℝ => -(r / 2 - Real.sin (D * r) / (2 * D)))
          (slotProfile D .shiftLeft x) x := by
      intro x _
      have h1 : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      have h2 : HasDerivAt (fun r : ℝ => D * r) D x := by
        simpa [mul_one] using (hasDerivAt_id x).const_mul D
      have h3 := (h1.sub ((h2.sin).div_const (2 * D))).neg
      convert h3 using 1
      simp only [slotProfile]; field_simp [hDne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((slotProfile_continuous D .shiftLeft).intervalIntegrable _ _)]
    have harg : D * (2 * Real.pi / D) = 2 * Real.pi := by field_simp [hDne]
    rw [harg, Real.sin_two_pi]; simp [slotDelta]; ring
  | swap _ _ _ => simp [slotProfile, slotDelta]
  | impGate _ _ => simp [slotProfile, slotDelta]

/-- Partial slot integral is sandwiched between `0` and `slotDelta slot * (π / D)` because
    `slotProfile` has constant sign on `[0, 2π / D]`. -/
lemma slotProfile_partial_integral_bounds {D : ℝ} (hD : 0 < D) (slot : DriveSlot)
    {v : ℝ} (hv0 : 0 ≤ v) (hvτ : v ≤ 2 * Real.pi / D) :
    min (0 : ℝ) ((slotDelta slot : ℝ) * (Real.pi / D)) ≤ ∫ u in (0 : ℝ)..v, slotProfile D slot u ∧
    ∫ u in (0 : ℝ)..v, slotProfile D slot u ≤ max (0 : ℝ) ((slotDelta slot : ℝ) * (Real.pi / D)) := by
  have hc := slotProfile_continuous D slot
  have hfull := slotProfile_integral hD slot
  have hsplit : ∫ u in (0 : ℝ)..(2 * Real.pi / D), slotProfile D slot u =
      (∫ u in (0 : ℝ)..v, slotProfile D slot u) +
      ∫ u in v..(2 * Real.pi / D), slotProfile D slot u :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 v)
      (hc.intervalIntegrable v (2 * Real.pi / D))).symm
  cases slot with
  | initRamp =>
    have hnn : ∀ u, 0 ≤ slotProfile D .initRamp u := fun u => by
      simp only [slotProfile]; linarith [Real.neg_one_le_cos (D * u / 2)]
    have h1 : 0 ≤ ∫ u in (0 : ℝ)..v, slotProfile D .initRamp u :=
      intervalIntegral.integral_nonneg hv0 fun u _ => hnn u
    have h2 : 0 ≤ ∫ u in v..(2 * Real.pi / D), slotProfile D .initRamp u :=
      intervalIntegral.integral_nonneg hvτ fun u _ => hnn u
    simp only [slotDelta, Int.cast_one, one_mul] at hfull ⊢
    exact ⟨(min_le_left _ _).trans h1, (by linarith : ∫ u in (0 : ℝ)..v, _ ≤ Real.pi / D).trans (le_max_right _ _)⟩
  | shiftRight =>
    have hnn : ∀ u, 0 ≤ slotProfile D .shiftRight u := fun u => by
      simp only [slotProfile]; linarith [Real.cos_le_one (D * u)]
    have h1 : 0 ≤ ∫ u in (0 : ℝ)..v, slotProfile D .shiftRight u :=
      intervalIntegral.integral_nonneg hv0 fun u _ => hnn u
    have h2 : 0 ≤ ∫ u in v..(2 * Real.pi / D), slotProfile D .shiftRight u :=
      intervalIntegral.integral_nonneg hvτ fun u _ => hnn u
    simp only [slotDelta, Int.cast_one, one_mul] at hfull ⊢
    exact ⟨(min_le_left _ _).trans h1, (by linarith : ∫ u in (0 : ℝ)..v, _ ≤ Real.pi / D).trans (le_max_right _ _)⟩
  | shiftLeft =>
    have hnp : ∀ u, slotProfile D .shiftLeft u ≤ 0 := fun u => by
      simp only [slotProfile]; linarith [Real.cos_le_one (D * u)]
    have h1 : ∫ u in (0 : ℝ)..v, slotProfile D .shiftLeft u ≤ 0 := by
      have h : 0 ≤ ∫ u in (0 : ℝ)..v, -(slotProfile D .shiftLeft u) :=
        intervalIntegral.integral_nonneg hv0 fun u _ => neg_nonneg.mpr (hnp u)
      rw [intervalIntegral.integral_neg] at h; linarith
    have h2 : ∫ u in v..(2 * Real.pi / D), slotProfile D .shiftLeft u ≤ 0 := by
      have h : 0 ≤ ∫ u in v..(2 * Real.pi / D), -(slotProfile D .shiftLeft u) :=
        intervalIntegral.integral_nonneg hvτ fun u _ => neg_nonneg.mpr (hnp u)
      rw [intervalIntegral.integral_neg] at h; linarith
    simp only [slotDelta, Int.cast_neg, Int.cast_one, neg_one_mul] at hfull ⊢
    exact ⟨(min_le_right _ _).trans (by linarith), h1.trans (le_max_left _ _)⟩
  | swap _ _ _ => simp [slotProfile, slotDelta]
  | impGate _ _ => simp [slotProfile, slotDelta]

/-- Global commuting bandwidth-modulation function `f(s)` constructed from a uniform-slot
    schedule `sched : List DriveSlot` with slot length `τ = 2π / D`. -/
noncomputable def boxcarDrive (D : ℝ) (sched : List DriveSlot) (s : ℝ) : ℝ :=
  let τ := 2 * Real.pi / D
  let idx := Nat.floor (s / τ)
  if h : 0 ≤ s ∧ idx < sched.length then
    slotProfile D (sched[idx]'h.2) (s - (idx : ℝ) * τ)
  else 0

lemma boxcarDrive_abs_le_one (D : ℝ) (sched : List DriveSlot) (s : ℝ) :
    |boxcarDrive D sched s| ≤ 1 := by
  dsimp only [boxcarDrive]
  split_ifs with h
  · exact slotProfile_abs_le_one D _ _
  · simp

lemma boxcarDrive_at_zero (D : ℝ) (rest : List DriveSlot) :
    boxcarDrive D (.initRamp :: rest) 0 = 1 := by
  unfold boxcarDrive
  simp [slotProfile]

/-- On the half-open slot `[k * τ, (k + 1) * τ)`, `boxcarDrive D sched s` equals `slotProfile D sched[k] (s - k * τ)`. -/
lemma boxcarDrive_on_slot {D : ℝ} (hD : 0 < D) (sched : List DriveSlot)
    {k : ℕ} (hk : k < sched.length) {s : ℝ}
    (hs1 : (k : ℝ) * (2 * Real.pi / D) ≤ s) (hs2 : s < ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D)) :
    boxcarDrive D sched s = slotProfile D (sched[k]'hk) (s - (k : ℝ) * (2 * Real.pi / D)) := by
  have hτ : 0 < 2 * Real.pi / D := by positivity
  have hdiv1 : (k : ℝ) ≤ s / (2 * Real.pi / D) := (le_div_iff₀ hτ).mpr hs1
  have hdiv2 : s / (2 * Real.pi / D) < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hτ]; simpa [Nat.cast_add, Nat.cast_one] using hs2
  have hfl : Nat.floor (s / (2 * Real.pi / D)) = k :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hdiv1)).mpr ⟨hdiv1, hdiv2⟩
  have hs0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg k) hτ.le) hs1
  unfold boxcarDrive
  simp only [hfl, hs0, hk, and_self, ↓reduceDIte]

/-- A schedule is well-joined if no slot after index `0` is `.initRamp` (so `f = 0` at every
    interior boundary `k * τ` for `k ≥ 1`). -/
def ScheduleWellJoined (sched : List DriveSlot) : Prop :=
  ∀ k (hk : k < sched.length), 0 < k → sched[k]'hk ≠ .initRamp

lemma boxcarDrive_on_slot_closed {D : ℝ} (hD : 0 < D) {sched : List DriveSlot}
    (hwj : ScheduleWellJoined sched) {k : ℕ} (hk : k < sched.length) {s : ℝ}
    (hs1 : (k : ℝ) * (2 * Real.pi / D) ≤ s) (hs2 : s ≤ ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D)) :
    boxcarDrive D sched s = slotProfile D (sched[k]'hk) (s - (k : ℝ) * (2 * Real.pi / D)) := by
  rcases lt_or_eq_of_le hs2 with hlt | rfl
  · exact boxcarDrive_on_slot hD sched hk hs1 hlt
  · have hsub : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D) - (k : ℝ) * (2 * Real.pi / D) =
        2 * Real.pi / D := by push_cast; ring
    rw [hsub, slotProfile_at_tau hD]
    have hτ : 0 < 2 * Real.pi / D := by positivity
    have hdiv : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D) / (2 * Real.pi / D) = ((k + 1 : ℕ) : ℝ) :=
      mul_div_cancel_right₀ _ hτ.ne'
    have hfl : Nat.floor (((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D) / (2 * Real.pi / D)) = k + 1 := by
      rw [hdiv]; exact Nat.floor_natCast (k + 1)
    unfold boxcarDrive
    simp only [hfl]
    split_ifs with h
    · have hne := hwj (k + 1) h.2 (Nat.succ_pos k)
      have h0 : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D) - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D) = 0 :=
        sub_self _
      rw [h0]
      cases hs : sched[k + 1]'h.2 with
      | initRamp => exact absurd hs hne
      | shiftRight => simp [slotProfile]
      | shiftLeft => simp [slotProfile]
      | swap _ _ _ => simp [slotProfile]
      | impGate _ _ => simp [slotProfile]
    · rfl

/-- `boxcarDrive D sched` is continuous on `[0, sched.length * (2π/D)]` and `(D/2)`-Lipschitz
    on every slot (and globally on `[0, sched.length * (2π/D)]`). -/
lemma boxcarDrive_continuousOn {D : ℝ} (hD : 0 < D) {sched : List DriveSlot}
    (hwj : ScheduleWellJoined sched) :
    ContinuousOn (boxcarDrive D sched) (Set.Icc 0 ((sched.length : ℝ) * (2 * Real.pi / D))) := by
  have hτ : 0 < 2 * Real.pi / D := by positivity
  -- Prove by induction on `m ≤ sched.length` that `boxcarDrive D sched` is continuous on `[0, m * τ]`
  suffices h : ∀ m ≤ sched.length,
      ContinuousOn (boxcarDrive D sched) (Set.Icc 0 ((m : ℝ) * (2 * Real.pi / D))) from
    h sched.length le_rfl
  intro m hm
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Set.Icc_self]
    exact continuousOn_singleton _ _
  | succ m ih =>
    have hm' : m < sched.length := by omega
    have hprev := ih (le_of_lt hm')
    have hslot : ContinuousOn (boxcarDrive D sched)
        (Set.Icc ((m : ℝ) * (2 * Real.pi / D)) (((m + 1 : ℕ) : ℝ) * (2 * Real.pi / D))) := by
      have hc : ContinuousOn (fun s => slotProfile D (sched[m]'hm') (s - (m : ℝ) * (2 * Real.pi / D)))
          (Set.Icc ((m : ℝ) * (2 * Real.pi / D)) (((m + 1 : ℕ) : ℝ) * (2 * Real.pi / D))) :=
        ((slotProfile_continuous D _).comp (continuous_id.sub continuous_const)).continuousOn
      exact hc.congr fun s hs => boxcarDrive_on_slot_closed hD hwj hm' hs.1 hs.2
    have hunion : Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * (2 * Real.pi / D)) =
        Set.Icc 0 ((m : ℝ) * (2 * Real.pi / D)) ∪
        Set.Icc ((m : ℝ) * (2 * Real.pi / D)) (((m + 1 : ℕ) : ℝ) * (2 * Real.pi / D)) := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      have hle1 : (0 : ℝ) ≤ (m : ℝ) * (2 * Real.pi / D) := by positivity
      have hle2 : (m : ℝ) * (2 * Real.pi / D) ≤ ((m + 1 : ℕ) : ℝ) * (2 * Real.pi / D) := by
        push_cast; nlinarith
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_total s ((m : ℝ) * (2 * Real.pi / D)) with h3 | h3
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨h3, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hle2⟩
        · exact ⟨hle1.trans h1, h2⟩
    rw [hunion]
    exact hprev.union_of_isClosed hslot isClosed_Icc isClosed_Icc

/-- Global `(D / 2)`-Lipschitz bound on `[0, sched.length * (2π / D)]` for well-joined schedules. -/
theorem boxcarDrive_lipschitzOn {D : ℝ} (hD : 0 < D) {sched : List DriveSlot}
    (hwj : ScheduleWellJoined sched) {u v : ℝ}
    (hu : u ∈ Set.Icc 0 ((sched.length : ℝ) * (2 * Real.pi / D)))
    (hv : v ∈ Set.Icc 0 ((sched.length : ℝ) * (2 * Real.pi / D))) :
    |boxcarDrive D sched u - boxcarDrive D sched v| ≤ (D / 2) * |u - v| := by
  have hτ : 0 < 2 * Real.pi / D := by positivity
  -- Prove for `a ≤ b` in `[0, m * τ]` by induction on `m`
  have hord : ∀ m ≤ sched.length, ∀ a b : ℝ,
      0 ≤ a → a ≤ b → b ≤ (m : ℝ) * (2 * Real.pi / D) →
      |boxcarDrive D sched a - boxcarDrive D sched b| ≤ (D / 2) * (b - a) := by
    intro m hm
    induction m with
    | zero =>
      intro a b ha hab hb
      have h0 : a = b := by linarith
      subst h0; simp
    | succ m ih =>
      intro a b ha hab hb
      have hm' : m < sched.length := by omega
      set cut := (m : ℝ) * (2 * Real.pi / D)
      rcases le_total b cut with hbc | hcb
      · exact ih (le_of_lt hm') a b ha hab hbc
      · rcases le_total cut a with hca | hac
        · rw [boxcarDrive_on_slot_closed hD hwj hm' hca (hab.trans hb),
              boxcarDrive_on_slot_closed hD hwj hm' (hca.trans hab) hb]
          have hlip := slotProfile_lipschitz hD (sched[m]'hm') (a - cut) (b - cut)
          have hsub : (a - cut) - (b - cut) = a - b := by ring
          rw [hsub, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)] at hlip
          exact hlip
        · have h1 := ih (le_of_lt hm') a cut ha hac le_rfl
          have h2 : |boxcarDrive D sched cut - boxcarDrive D sched b| ≤ (D / 2) * (b - cut) := by
            rw [boxcarDrive_on_slot_closed hD hwj hm' le_rfl (by push_cast; nlinarith),
                boxcarDrive_on_slot_closed hD hwj hm' hcb hb]
            have hlip := slotProfile_lipschitz hD (sched[m]'hm') (cut - cut) (b - cut)
            have hsub : (cut - cut) - (b - cut) = cut - b := by ring
            rw [hsub, abs_sub_comm cut b, abs_of_nonneg (sub_nonneg.mpr hcb)] at hlip
            exact hlip
          calc |boxcarDrive D sched a - boxcarDrive D sched b|
              = |(boxcarDrive D sched a - boxcarDrive D sched cut) +
                 (boxcarDrive D sched cut - boxcarDrive D sched b)| := by ring_nf
            _ ≤ |boxcarDrive D sched a - boxcarDrive D sched cut| +
                |boxcarDrive D sched cut - boxcarDrive D sched b| := abs_add_le _ _
            _ ≤ (D / 2) * (cut - a) + (D / 2) * (b - cut) := add_le_add h1 h2
            _ = (D / 2) * (b - a) := by ring
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hord sched.length le_rfl u v hu.1 huv hv.2
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_sub_comm]
    exact hord sched.length le_rfl v u hv.1 hvu hu.2

/-- Exact single-slot integral of `boxcarDrive D sched` on `[k * τ, (k + 1) * τ]`. -/
lemma boxcarDrive_slot_integral {D : ℝ} (hD : 0 < D) {sched : List DriveSlot}
    (hwj : ScheduleWellJoined sched) {k : ℕ} (hk : k < sched.length) :
    ∫ u in ((k : ℝ) * (2 * Real.pi / D))..(((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D)),
      boxcarDrive D sched u = (slotDelta (sched[k]'hk) : ℝ) * (Real.pi / D) := by
  have hτ : 0 < 2 * Real.pi / D := by positivity
  have hle : (k : ℝ) * (2 * Real.pi / D) ≤ ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D) := by
    push_cast; nlinarith
  have hcongr : ∫ u in ((k : ℝ) * (2 * Real.pi / D))..(((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D)),
      boxcarDrive D sched u =
      ∫ u in ((k : ℝ) * (2 * Real.pi / D))..(((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D)),
        slotProfile D (sched[k]'hk) (u - (k : ℝ) * (2 * Real.pi / D)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hle] at hu
    exact boxcarDrive_on_slot_closed hD hwj hk hu.1 hu.2
  rw [hcongr]
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun v => slotProfile D (sched[k]'hk) v) ((k : ℝ) * (2 * Real.pi / D))
    (a := (k : ℝ) * (2 * Real.pi / D)) (b := ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D))
  rw [sub_self, show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D) - (k : ℝ) * (2 * Real.pi / D) =
    2 * Real.pi / D by push_cast; ring] at hshift
  rw [hshift]
  exact slotProfile_integral hD _

/-- Discrete tape-head position after the first `k` slots of `sched`. -/
def slotPrefixPos (sched : List DriveSlot) (k : ℕ) : ℤ :=
  ((sched.take k).map slotDelta).sum

lemma slotPrefixPos_zero (sched : List DriveSlot) : slotPrefixPos sched 0 = 0 := rfl

lemma slotPrefixPos_succ (sched : List DriveSlot) {k : ℕ} (hk : k < sched.length) :
    slotPrefixPos sched (k + 1) = slotPrefixPos sched k + slotDelta (sched[k]'hk) := by
  unfold slotPrefixPos
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
  simp

/-- Exact prefix integral of `boxcarDrive D sched` at any slot boundary `k * τ`. -/
lemma boxcarDrive_prefix_integral {D : ℝ} (hD : 0 < D) {sched : List DriveSlot}
    (hwj : ScheduleWellJoined sched) :
    ∀ k ≤ sched.length,
      ∫ u in (0 : ℝ)..((k : ℝ) * (2 * Real.pi / D)), boxcarDrive D sched u =
        (slotPrefixPos sched k : ℝ) * (Real.pi / D) := by
  intro k hk
  have hc := boxcarDrive_continuousOn hD hwj
  have hτ : 0 < 2 * Real.pi / D := by positivity
  induction k with
  | zero => simp [slotPrefixPos]
  | succ k ih =>
    have hk' : k < sched.length := by omega
    have h1 : IntervalIntegrable (boxcarDrive D sched) volume 0 ((k : ℝ) * (2 * Real.pi / D)) := by
      refine (hc.mono ?_).intervalIntegrable_of_Icc (by positivity)
      exact Set.Icc_subset_Icc le_rfl (by
        have : (k : ℝ) ≤ (sched.length : ℝ) := by exact_mod_cast le_of_lt hk'
        nlinarith)
    have h2 : IntervalIntegrable (boxcarDrive D sched) volume
        ((k : ℝ) * (2 * Real.pi / D)) (((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D)) := by
      refine (hc.mono ?_).intervalIntegrable_of_Icc (by push_cast; nlinarith)
      exact Set.Icc_subset_Icc (by positivity) (by
        have : ((k + 1 : ℕ) : ℝ) ≤ (sched.length : ℝ) := by exact_mod_cast hk
        nlinarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih (le_of_lt hk'),
      boxcarDrive_slot_integral hD hwj hk', slotPrefixPos_succ sched hk']
    push_cast; ring

/-- **Continuous running-integral envelope bound:**
    If every discrete prefix position `slotPrefixPos sched k` lies in `[0, L_peak]`, then for EVERY
    continuous time `s ∈ [0, sched.length * (2π/D)]`,
    `0 ≤ (D / π) * ∫_0^s boxcarDrive D sched u du ≤ L_peak`. -/
theorem boxcarDrive_running_integral_bounds {D : ℝ} (hD : 0 < D) {sched : List DriveSlot}
    (hwj : ScheduleWellJoined sched) {L_peak : ℤ}
    (hpos : ∀ k ≤ sched.length, 0 ≤ slotPrefixPos sched k ∧ slotPrefixPos sched k ≤ L_peak)
    {s : ℝ} (hs : s ∈ Set.Icc 0 ((sched.length : ℝ) * (2 * Real.pi / D))) :
    0 ≤ (D / Real.pi) * (∫ u in (0 : ℝ)..s, boxcarDrive D sched u) ∧
    (D / Real.pi) * (∫ u in (0 : ℝ)..s, boxcarDrive D sched u) ≤ (L_peak : ℝ) := by
  have hτ : 0 < 2 * Real.pi / D := by positivity
  have hDpi : 0 < D / Real.pi := by positivity
  have hpiD : 0 < Real.pi / D := by positivity
  have hc := boxcarDrive_continuousOn hD hwj
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [boxcarDrive_prefix_integral hD hwj sched.length le_rfl]
    have hmul : (D / Real.pi) * ((slotPrefixPos sched sched.length : ℝ) * (Real.pi / D)) =
        (slotPrefixPos sched sched.length : ℝ) := by
      field_simp [hD.ne', Real.pi_ne_zero]
    rw [hmul]
    exact ⟨by exact_mod_cast (hpos sched.length le_rfl).1,
      by exact_mod_cast (hpos sched.length le_rfl).2⟩
  · set k := Nat.floor (s / (2 * Real.pi / D))
    have hdiv_lt : s / (2 * Real.pi / D) < (sched.length : ℝ) := (div_lt_iff₀ hτ).mpr hlt
    have hk_lt : k < sched.length := (Nat.floor_lt (div_nonneg hs.1 hτ.le)).mpr hdiv_lt
    have hk_le : (k : ℝ) * (2 * Real.pi / D) ≤ s := by
      have := Nat.floor_le (div_nonneg hs.1 hτ.le)
      exact (le_div_iff₀ hτ).mp this
    have hk_succ : s ≤ ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / D) := by
      have := (Nat.lt_floor_add_one (s / (2 * Real.pi / D))).le
      have h1 := (div_le_iff₀ hτ).mp this
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have h1 : IntervalIntegrable (boxcarDrive D sched) volume 0 ((k : ℝ) * (2 * Real.pi / D)) :=
      (hc.mono (Set.Icc_subset_Icc le_rfl (hk_le.trans hs.2))).intervalIntegrable_of_Icc (by positivity)
    have h2 : IntervalIntegrable (boxcarDrive D sched) volume ((k : ℝ) * (2 * Real.pi / D)) s :=
      (hc.mono (Set.Icc_subset_Icc (by positivity) hs.2)).intervalIntegrable_of_Icc hk_le
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      boxcarDrive_prefix_integral hD hwj k (le_of_lt hk_lt)]
    have htail_congr : ∫ u in ((k : ℝ) * (2 * Real.pi / D))..s, boxcarDrive D sched u =
        ∫ u in ((k : ℝ) * (2 * Real.pi / D))..s,
          slotProfile D (sched[k]'hk_lt) (u - (k : ℝ) * (2 * Real.pi / D)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hk_le] at hu
      exact boxcarDrive_on_slot_closed hD hwj hk_lt hu.1 (hu.2.trans hk_succ)
    rw [htail_congr]
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun v => slotProfile D (sched[k]'hk_lt) v) ((k : ℝ) * (2 * Real.pi / D))
      (a := (k : ℝ) * (2 * Real.pi / D)) (b := s)
    rw [sub_self] at hshift
    rw [hshift]
    set v := s - (k : ℝ) * (2 * Real.pi / D)
    have hv0 : 0 ≤ v := sub_nonneg.mpr hk_le
    have hvτ : v ≤ 2 * Real.pi / D := by
      dsimp only [v]; push_cast at hk_succ; linarith
    obtain ⟨hb_lo, hb_hi⟩ := slotProfile_partial_integral_bounds hD (sched[k]'hk_lt) hv0 hvτ
    have hp_k := hpos k (le_of_lt hk_lt)
    have hp_k1 := hpos (k + 1) hk_lt
    rw [slotPrefixPos_succ sched hk_lt] at hp_k1
    have hpk_r : (0 : ℝ) ≤ (slotPrefixPos sched k : ℝ) := by exact_mod_cast hp_k.1
    have hpk_hi : (slotPrefixPos sched k : ℝ) ≤ (L_peak : ℝ) := by exact_mod_cast hp_k.2
    have hpk1_r : (0 : ℝ) ≤ (slotPrefixPos sched k : ℝ) + (slotDelta (sched[k]'hk_lt) : ℝ) := by
      exact_mod_cast hp_k1.1
    have hpk1_hi : (slotPrefixPos sched k : ℝ) + (slotDelta (sched[k]'hk_lt) : ℝ) ≤ (L_peak : ℝ) := by
      exact_mod_cast hp_k1.2
    have hlo : 0 ≤ (slotPrefixPos sched k : ℝ) * (Real.pi / D) +
        ∫ u in (0 : ℝ)..v, slotProfile D (sched[k]'hk_lt) u := by
      have hmin : (0 : ℝ) ≤ (slotPrefixPos sched k : ℝ) * (Real.pi / D) +
          min 0 ((slotDelta (sched[k]'hk_lt) : ℝ) * (Real.pi / D)) := by
        rcases min_cases (0 : ℝ) ((slotDelta (sched[k]'hk_lt) : ℝ) * (Real.pi / D)) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm, add_zero]; exact mul_nonneg hpk_r hpiD.le
        · rw [hm, ← add_mul]; exact mul_nonneg hpk1_r hpiD.le
      linarith
    have hhi : (slotPrefixPos sched k : ℝ) * (Real.pi / D) +
        ∫ u in (0 : ℝ)..v, slotProfile D (sched[k]'hk_lt) u ≤ (L_peak : ℝ) * (Real.pi / D) := by
      have hmax : (slotPrefixPos sched k : ℝ) * (Real.pi / D) +
          max 0 ((slotDelta (sched[k]'hk_lt) : ℝ) * (Real.pi / D)) ≤ (L_peak : ℝ) * (Real.pi / D) := by
        rcases max_cases (0 : ℝ) ((slotDelta (sched[k]'hk_lt) : ℝ) * (Real.pi / D)) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm, add_zero]; exact mul_le_mul_of_nonneg_right hpk_hi hpiD.le
        · rw [hm, ← add_mul]; exact mul_le_mul_of_nonneg_right hpk1_hi hpiD.le
      linarith
    constructor
    · exact mul_nonneg hDpi.le hlo
    · calc (D / Real.pi) * ((slotPrefixPos sched k : ℝ) * (Real.pi / D) +
            ∫ u in (0 : ℝ)..v, slotProfile D (sched[k]'hk_lt) u)
          ≤ (D / Real.pi) * ((L_peak : ℝ) * (Real.pi / D)) := mul_le_mul_of_nonneg_left hhi hDpi.le
        _ = (L_peak : ℝ) := by field_simp [hD.ne', Real.pi_ne_zero]

/-! ### Exact Single-Fold Driven Unitary Evolution for `DriveSlot` Schedules -/

/-- Exact unitary generated by a single slot of duration `τ = 2π / D` under the commuting
    drive `H(s) = f_slot(s) H_bath_nw + H_imp + H_hyb`:
    - shift/initRamp slots (`H_imp = H_hyb = 0`): `fockEvol H_bath_nw (∫_0^τ f_slot) = fockEvol H_bath_nw (slotDelta * π/D)`
    - swap slot (`f_slot = 0`): `fockEvol ((±D/4) • jwHop d_{α,s} b_0) (2π/D) = (jwSwap d_{α,s} b_0)^{±1}`
    - impGate slot (`f_slot = 0`): `fockEvol ((θ / τ) • busPauli2QMat n g) τ = fockEvol (θ • busPauli2QMat n g) 1`. -/
noncomputable def driveSlotUnitary {n : ℕ} (hn : 0 < n) (D : ℝ) (k_gap : ℤ) (slot : DriveSlot) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  let τ := 2 * Real.pi / D
  match slot with
  | .initRamp => fockEvol (H_bath_nw n D k_gap) (∫ u in (0 : ℝ)..τ, slotProfile D .initRamp u)
  | .shiftRight => fockEvol (H_bath_nw n D k_gap) (∫ u in (0 : ℝ)..τ, slotProfile D .shiftRight u)
  | .shiftLeft => fockEvol (H_bath_nw n D k_gap) (∫ u in (0 : ℝ)..τ, slotProfile D .shiftLeft u)
  | .swap α s sign =>
    let H_sw := (((if sign then (1 : ℝ) else -1) * (D / 4) : ℝ) : ℂ) •
      jwHop (busMode n α s) (bathNWMode n ⟨0, by omega⟩)
    fockEvol H_sw τ
  | .impGate g θ =>
    fockEvol (((θ / τ : ℝ) : ℂ) • busPauli2QMat n g) τ

lemma driveSlotUnitary_shiftRight {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ) :
    driveSlotUnitary hn D k_gap .shiftRight = fockEvol (H_bath_nw n D k_gap) (Real.pi / D) := by
  simp [driveSlotUnitary, slotProfile_integral hD, slotDelta]

lemma driveSlotUnitary_shiftLeft {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ) :
    driveSlotUnitary hn D k_gap .shiftLeft = fockEvol (H_bath_nw n D k_gap) (-(Real.pi / D)) := by
  simp [driveSlotUnitary, slotProfile_integral hD, slotDelta]

lemma driveSlotUnitary_initRamp {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ) :
    driveSlotUnitary hn D k_gap .initRamp = fockEvol (H_bath_nw n D k_gap) (Real.pi / D) := by
  simp [driveSlotUnitary, slotProfile_integral hD, slotDelta]

lemma driveSlotUnitary_swap {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (α s : Fin 2) (sign : Bool) :
    driveSlotUnitary hn D k_gap (.swap α s sign) =
      if sign then jwSwap (busMode n α s) (bathNWMode n ⟨0, by omega⟩)
      else (jwSwap (busMode n α s) (bathNWMode n ⟨0, by omega⟩))ᴴ := by
  have h2n : 0 < 2 * n := by omega
  have hne0 : busMode n α s ≠ bathNWMode n ⟨0, h2n⟩ := busMode_ne_bathNWMode n α s _
  have hD4 : 0 < D / 4 := by positivity
  have hτ_eq : 2 * Real.pi / D = Real.pi / (2 * (D / 4)) := by field_simp [hD.ne']; ring
  unfold driveSlotUnitary
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    rw [hτ_eq]
    have h1 : fockEvol (((-(D / 4) : ℝ) : ℂ) • jwHop (busMode n α s) (bathNWMode n ⟨0, h2n⟩))
          (Real.pi / (2 * (D / 4))) =
        (fockEvol (((D / 4 : ℝ) : ℂ) • jwHop (busMode n α s) (bathNWMode n ⟨0, h2n⟩))
          (Real.pi / (2 * (D / 4))))ᴴ := by
      have hLh : (((D / 4 : ℝ) : ℂ) • jwHop (busMode n α s) (bathNWMode n ⟨0, h2n⟩)).IsHermitian := by
        show (((D / 4 : ℝ) : ℂ) • jwHop _ _)ᴴ = _
        simp [Matrix.conjTranspose_smul, (jwHop_isHermitian _ _).eq]
      rw [fockEvol_conjTranspose _ hLh]
      unfold fockEvol heat; congr 1
      simp [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg]
    rw [h1, fockEvol_jwHop_pi_div_two hne0 hD4]
  · simp only [↓reduceIte, one_mul]
    rw [hτ_eq]
    exact fockEvol_jwHop_pi_div_two hne0 hD4

lemma driveSlotUnitary_impGate {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (g : BusPauli2Q) (θ : ℝ) :
    driveSlotUnitary hn D k_gap (.impGate g θ) = fockEvol ((θ : ℂ) • busPauli2QMat n g) 1 := by
  have hτne : (2 * Real.pi / D : ℝ) ≠ 0 := by positivity
  unfold driveSlotUnitary fockEvol heat
  simp only [smul_neg, smul_smul, Complex.ofReal_one, mul_one]
  congr 3
  have hmul : (2 * Real.pi / D : ℝ) * (θ / (2 * Real.pi / D)) = θ := mul_div_cancel₀ θ hτne
  have hmulC : ((2 * Real.pi / D : ℝ) : ℂ) * ((θ / (2 * Real.pi / D) : ℝ) : ℂ) = (θ : ℂ) := by
    exact_mod_cast hmul
  calc I * ((2 * Real.pi / D : ℝ) : ℂ) * ((θ / (2 * Real.pi / D) : ℝ) : ℂ)
      = I * (((2 * Real.pi / D : ℝ) : ℂ) * ((θ / (2 * Real.pi / D) : ℝ) : ℂ)) := by ring
    _ = I * (θ : ℂ) := by rw [hmulC]

lemma seqProd_replicate_shiftRight {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ) (m : ℕ) :
    seqProd ((List.replicate m DriveSlot.shiftRight).map (driveSlotUnitary hn D k_gap)) =
      fockEvol (H_bath_nw n D k_gap) ((m : ℝ) * Real.pi / D) := by
  induction m with
  | zero => simp [seqProd, fockEvol_zero]
  | succ m ih =>
    rw [List.replicate_succ, List.map_cons, seqProd_cons, ih, driveSlotUnitary_shiftRight hn hD k_gap,
      ← fockEvol_add]
    congr 1; push_cast; ring

lemma seqProd_replicate_shiftLeft {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ) (m : ℕ) :
    seqProd ((List.replicate m DriveSlot.shiftLeft).map (driveSlotUnitary hn D k_gap)) =
      (fockEvol (H_bath_nw n D k_gap) ((m : ℝ) * Real.pi / D))ᴴ := by
  rw [fockEvol_conjTranspose _ (H_bath_nw_isHermitian n D k_gap)]
  induction m with
  | zero => simp [seqProd, fockEvol_zero]
  | succ m ih =>
    rw [List.replicate_succ, List.map_cons, seqProd_cons, ih, driveSlotUnitary_shiftLeft hn hD k_gap,
      ← fockEvol_add]
    congr 1; push_cast; ring

/-- Driven single-mode swap block (`m` shiftRight, 1 swap, `m` shiftLeft):
    starts and ends at tape position `0`, peaks at `m`, and executes `(jwSwap d_{α,s} b_m)^{±1}`
    with **zero error**! -/
def driveSwapMode (α s : Fin 2) (m : ℕ) (sign : Bool) : List DriveSlot :=
  List.replicate m .shiftRight ++ [.swap α s sign] ++ List.replicate m .shiftLeft

lemma driveSwapMode_exact {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (α s : Fin 2) (m : Fin (2 * n)) (sign : Bool) :
    seqProd ((driveSwapMode α s m.1 sign).map (driveSlotUnitary hn D k_gap)) =
      if sign then jwSwap (busMode n α s) (bathNWMode n m)
      else (jwSwap (busMode n α s) (bathNWMode n m))ᴴ := by
  simp only [driveSwapMode, List.map_append, List.map_cons, List.map_nil, seqProd_append,
    seqProd, Matrix.one_mul, seqProd_replicate_shiftRight hn hD k_gap,
    seqProd_replicate_shiftLeft hn hD k_gap, driveSlotUnitary_swap hn hD k_gap]
  rw [← Matrix.mul_assoc]
  exact bath_nw_shift_conj_jwSwap hn hD k_gap α s m sign

/-- Driven 2-qubit logical gate block (`4` swap-ins, `1` impGate, `4` swap-outs). -/
def driveGateBlock {n : ℕ} (j : Fin 2 → Fin n) (g : BusPauli2Q) (θ : ℝ) : List DriveSlot :=
  driveSwapMode 1 1 (2 * (j 1).1 + 1) true ++
  driveSwapMode 1 0 (2 * (j 1).1 + 0) true ++
  driveSwapMode 0 1 (2 * (j 0).1 + 1) true ++
  driveSwapMode 0 0 (2 * (j 0).1 + 0) true ++
  [.impGate g θ] ++
  driveSwapMode 0 0 (2 * (j 0).1 + 0) false ++
  driveSwapMode 0 1 (2 * (j 0).1 + 1) false ++
  driveSwapMode 1 0 (2 * (j 1).1 + 0) false ++
  driveSwapMode 1 1 (2 * (j 1).1 + 1) false

lemma driveGateBlock_exact {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (g : BusPauli2Q) (θ : ℝ) :
    seqProd ((driveGateBlock j g θ).map (driveSlotUnitary hn D k_gap)) =
      idealBathGate n j g θ := by
  set m00 : Fin (2 * n) := ⟨2 * (j 0).1 + 0, by omega⟩
  set m01 : Fin (2 * n) := ⟨2 * (j 0).1 + 1, by omega⟩
  set m10 : Fin (2 * n) := ⟨2 * (j 1).1 + 0, by omega⟩
  set m11 : Fin (2 * n) := ⟨2 * (j 1).1 + 1, by omega⟩
  have hm00 : bathNWMode n m00 = bathMode n (j 0) 0 := by ext; simp [bathNWMode, bathMode, m00]
  have hm01 : bathNWMode n m01 = bathMode n (j 0) 1 := by ext; simp [bathNWMode, bathMode, m01]; omega
  have hm10 : bathNWMode n m10 = bathMode n (j 1) 0 := by ext; simp [bathNWMode, bathMode, m10]
  have hm11 : bathNWMode n m11 = bathMode n (j 1) 1 := by ext; simp [bathNWMode, bathMode, m11]; omega
  simp only [driveGateBlock, List.map_append, List.map_cons, List.map_nil, seqProd_append,
    seqProd, Matrix.one_mul]
  change seqProd ((driveSwapMode 1 1 m11.1 false).map (driveSlotUnitary hn D k_gap)) *
    (seqProd ((driveSwapMode 1 0 m10.1 false).map (driveSlotUnitary hn D k_gap)) *
    (seqProd ((driveSwapMode 0 1 m01.1 false).map (driveSlotUnitary hn D k_gap)) *
    (seqProd ((driveSwapMode 0 0 m00.1 false).map (driveSlotUnitary hn D k_gap)) *
    (driveSlotUnitary hn D k_gap (.impGate g θ) *
    (seqProd ((driveSwapMode 0 0 m00.1 true).map (driveSlotUnitary hn D k_gap)) *
    (seqProd ((driveSwapMode 0 1 m01.1 true).map (driveSlotUnitary hn D k_gap)) *
    (seqProd ((driveSwapMode 1 0 m10.1 true).map (driveSlotUnitary hn D k_gap)) *
     seqProd ((driveSwapMode 1 1 m11.1 true).map (driveSlotUnitary hn D k_gap))))))))) =
    idealBathGate n j g θ
  rw [driveSwapMode_exact hn hD k_gap 1 1 m11 false,
      driveSwapMode_exact hn hD k_gap 1 0 m10 false,
      driveSwapMode_exact hn hD k_gap 0 1 m01 false,
      driveSwapMode_exact hn hD k_gap 0 0 m00 false,
      driveSlotUnitary_impGate hn hD k_gap g θ,
      driveSwapMode_exact hn hD k_gap 0 0 m00 true,
      driveSwapMode_exact hn hD k_gap 0 1 m01 true,
      driveSwapMode_exact hn hD k_gap 1 0 m10 true,
      driveSwapMode_exact hn hD k_gap 1 1 m11 true]
  simp only [↓reduceIte, Bool.false_eq_true, hm00, hm01, hm10, hm11]
  rw [conj_four_prod]
  exact busBathSwap_conj_fockEvol n j hj g θ

/-- Complete single-fold commuting drive schedule for an `n`-qubit, `T`-gate universal circuit:
    1. Smooth initial ramp-down `[.initRamp, .shiftLeft]` (`f(0) = 1`, net shift `0`, net unitary `1`)
    2. Calibration sweep `0 → 2n - 1 → 0` (net shift `0`, net unitary `1`, guarantees peak `2n - 1`)
    3. All `T` logical gate blocks `driveGateBlock (targets r) (pauli r) (angle r)`
    4. Final readout swap `driveSwapMode 0 1 1 true` (`b_1 ↔ d_1`). -/
def circuitDriveSchedule (n : ℕ) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    List DriveSlot :=
  [.initRamp, .shiftLeft] ++
  (List.replicate (2 * n - 1) .shiftRight ++ List.replicate (2 * n - 1) .shiftLeft) ++
  ((List.finRange T).flatMap fun r => driveGateBlock (targets r) (pauli r) (angle r)) ++
  driveSwapMode 0 1 1 true

/-- Exact single-fold (`p = 1`) execution of an arbitrary `T`-gate circuit by `circuitDriveSchedule`. -/
theorem circuitDriveSchedule_exact {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    {T : ℕ} (targets : Fin T → (Fin 2 → Fin n)) (hdist : ∀ r, targets r 0 ≠ targets r 1)
    (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    seqProd ((circuitDriveSchedule n targets pauli angle).map (driveSlotUnitary hn D k_gap)) =
      idealReadoutSwap n hn * idealBathCircuit n targets pauli angle := by
  have hH := H_bath_nw_isHermitian n D k_gap
  have hinit : seqProd (([DriveSlot.initRamp, DriveSlot.shiftLeft]).map (driveSlotUnitary hn D k_gap)) = 1 := by
    simp only [List.map_cons, List.map_nil, seqProd, Matrix.one_mul,
      driveSlotUnitary_initRamp hn hD k_gap, driveSlotUnitary_shiftLeft hn hD k_gap,
      ← fockEvol_add, neg_add_cancel, fockEvol_zero]
  have hcal : seqProd ((List.replicate (2 * n - 1) DriveSlot.shiftLeft).map (driveSlotUnitary hn D k_gap)) *
      seqProd ((List.replicate (2 * n - 1) DriveSlot.shiftRight).map (driveSlotUnitary hn D k_gap)) = 1 := by
    rw [seqProd_replicate_shiftRight hn hD k_gap,
      seqProd_replicate_shiftLeft hn hD k_gap, fockEvol_unitary_left _ hH _]
  have hcirc : ∀ (L : List (Fin T)),
      seqProd ((L.flatMap fun r => driveGateBlock (targets r) (pauli r) (angle r)).map
        (driveSlotUnitary hn D k_gap)) =
      seqProd (L.map fun r => idealBathGate n (targets r) (pauli r) (angle r)) := by
    intro L; induction L with
    | nil => simp [seqProd]
    | cons r rest ih =>
      rw [List.flatMap_cons, List.map_append, seqProd_append, ih,
        driveGateBlock_exact hn hD k_gap (targets r) (hdist r) (pauli r) (angle r),
        List.map_cons, seqProd_cons]
  have hread : seqProd ((driveSwapMode 0 1 1 true).map (driveSlotUnitary hn D k_gap)) =
      idealReadoutSwap n hn := by
    have h := driveSwapMode_exact hn hD k_gap 0 1 ⟨1, by omega⟩ true
    simpa [idealReadoutSwap] using h
  unfold circuitDriveSchedule idealBathCircuit
  simp only [List.map_append, seqProd_append, hinit, hcal, hcirc, hread, Matrix.mul_one]

/-- **Proposition 7(b) End-to-End Closure (Commuting Smooth Boxcar Drive, `p = 1`, `herr` Discharged):**
    For any `n ≥ 1`, `D > 0`, `k_gap ≥ 1`, universal `T`-gate circuit `(targets, pauli, angle)`
    with `targets r 0 ≠ targets r 1`, and normalized initial state `ψ₀`, the single-fold commuting
    drive `H_bath(s) = boxcarDrive D sched s * H_bath_nw` satisfies `f(0) = 1`, `|f(s)| ≤ 1`,
    global `(D/2)`-Lipschitz continuity, zero readout error (`|p_meas - p_ideal| = 0 ≤ 1/10`),
    and the `17/30` vs `13/30` BQP decision gap on `⟨n_{d_1}⟩`. -/
theorem proposition_seven_part_b_commuting_drive_closure
    {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    {T : ℕ} (targets : Fin T → (Fin 2 → Fin n)) (hdist : ∀ r, targets r 0 ≠ targets r 1)
    (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (4 + 2 * n) → Bool)) :
    let sched := circuitDriveSchedule n targets pauli angle
    let U_drv := seqProd (sched.map (driveSlotUnitary hn D k_gap))
    let U_circ := idealBathCircuit n targets pauli angle
    let p_meas : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_drv ψ₀)
        (Matrix.toEuclideanLin (jwNum (busMode n 0 1)) (Matrix.toEuclideanLin U_drv ψ₀))).re
    let p_ideal : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_circ ψ₀)
        (Matrix.toEuclideanLin (jwNum (bathMode n ⟨0, hn⟩ 1)) (Matrix.toEuclideanLin U_circ ψ₀))).re
    boxcarDrive D sched 0 = 1 ∧
    (∀ s : ℝ, |boxcarDrive D sched s| ≤ 1) ∧
    |p_meas - p_ideal| ≤ 1 / 10 ∧
    (2 / 3 ≤ p_ideal → 17 / 30 ≤ p_meas) ∧
    (p_ideal ≤ 1 / 3 → p_meas ≤ 13 / 30) := by
  intro sched U_drv U_circ p_meas p_ideal
  have hf0 : boxcarDrive D sched 0 = 1 := by
    dsimp only [sched, circuitDriveSchedule]
    exact boxcarDrive_at_zero D _
  have hUeq : U_drv = idealReadoutSwap n hn * U_circ :=
    circuitDriveSchedule_exact hn hD k_gap targets hdist pauli angle
  have hpeq : p_meas = p_ideal := by
    dsimp only [p_meas, p_ideal]
    rw [hUeq]
    exact ideal_readout_eq_imp_density hn U_circ ψ₀
  have herr0 : |p_meas - p_ideal| ≤ 2 * (0 : ℝ) := by rw [hpeq, sub_self, abs_zero]; norm_num
  have hgap := many_fold_bqp_decision_gap p_meas p_ideal 0 herr0 (by norm_num)
  exact ⟨hf0, boxcarDrive_abs_le_one D sched, herr0.trans (by norm_num), hgap.1, hgap.2⟩

/-! ### Prefix-Position Invariants and Exact `D_osc = Θ(n)` in the Sense of Proposition 4(c) -/

/-- Helper: a list `B` is a balanced block bounded by `L_peak` if it contains no `.initRamp`,
    has total displacement `0`, and every prefix sum lies in `[0, L_peak]`. -/
structure BalancedBlock (L_peak : ℤ) (B : List DriveSlot) : Prop where
  noInit : ∀ s ∈ B, s ≠ .initRamp
  netZero : (B.map slotDelta).sum = 0
  prefixBound : ∀ k ≤ B.length, 0 ≤ slotPrefixPos B k ∧ slotPrefixPos B k ≤ L_peak

private lemma balancedBlock_append {L : ℤ} {A B : List DriveSlot}
    (hA : BalancedBlock L A) (hB : BalancedBlock L B) :
    BalancedBlock L (A ++ B) where
  noInit s hs := by
    rcases List.mem_append.mp hs with h | h
    · exact hA.noInit s h
    · exact hB.noInit s h
  netZero := by rw [List.map_append, List.sum_append, hA.netZero, hB.netZero, add_zero]
  prefixBound k hk := by
    by_cases hkA : k ≤ A.length
    · have htake : (A ++ B).take k = A.take k := List.take_append_of_le_length hkA
      simpa [slotPrefixPos, htake] using hA.prefixBound k hkA
    · have hkA' : A.length ≤ k := le_of_not_ge hkA
      have htake : (A ++ B).take k = A ++ B.take (k - A.length) := by
        rw [List.take_append, List.take_of_length_le hkA']
      have hpos : slotPrefixPos (A ++ B) k = slotPrefixPos B (k - A.length) := by
        simp only [slotPrefixPos, htake, List.map_append, List.sum_append, hA.netZero, zero_add]
      rw [hpos]
      exact hB.prefixBound (k - A.length) (by rw [List.length_append] at hk; omega)

private lemma balancedBlock_replicate_sweep {L : ℤ} {m : ℕ} (hm : (m : ℤ) ≤ L) :
    BalancedBlock L (List.replicate m .shiftRight ++ List.replicate m .shiftLeft) where
  noInit s hs := by
    rcases List.mem_append.mp hs with h | h
    · rw [List.mem_replicate.mp h |>.2]; simp
    · rw [List.mem_replicate.mp h |>.2]; simp
  netZero := by
    simp [slotDelta]
  prefixBound k hk := by
    rw [List.length_append, List.length_replicate, List.length_replicate] at hk
    by_cases hkm : k ≤ m
    · have htake : (List.replicate m DriveSlot.shiftRight ++ List.replicate m DriveSlot.shiftLeft).take k =
          List.replicate k .shiftRight := by
        rw [List.take_append_of_le_length (by simp [hkm]), List.take_replicate, min_eq_left hkm]
      simp only [slotPrefixPos, htake, List.map_replicate, List.sum_replicate, slotDelta,
        nsmul_eq_mul, mul_one]
      exact ⟨by omega, by omega⟩
    · have htake : (List.replicate m DriveSlot.shiftRight ++ List.replicate m DriveSlot.shiftLeft).take k =
          List.replicate m .shiftRight ++ List.replicate (k - m) .shiftLeft := by
        rw [List.take_append, List.length_replicate, List.take_of_length_le (by simp; omega),
          List.take_replicate, min_eq_left (by omega)]
      simp only [slotPrefixPos, htake, List.map_append, List.sum_append, List.map_replicate,
        List.sum_replicate, slotDelta, nsmul_eq_mul, mul_one, mul_neg]
      exact ⟨by omega, by omega⟩

private lemma balancedBlock_driveSwapMode {L : ℤ} (α s : Fin 2) {m : ℕ} (hm : (m : ℤ) ≤ L)
    (sign : Bool) : BalancedBlock L (driveSwapMode α s m sign) where
  noInit x hx := by
    simp only [driveSwapMode, List.mem_append, List.mem_singleton] at hx
    rcases hx with (h | rfl) | h
    · rw [(List.mem_replicate.mp h).2]; simp
    · simp
    · rw [(List.mem_replicate.mp h).2]; simp
  netZero := by
    simp [driveSwapMode, slotDelta]
  prefixBound k hk := by
    simp only [driveSwapMode, List.length_append, List.length_replicate, List.length_singleton] at hk
    by_cases h1 : k ≤ m
    · have htake : (driveSwapMode α s m sign).take k = List.replicate k .shiftRight := by
        unfold driveSwapMode
        rw [List.append_assoc, List.take_append_of_le_length (by simp [h1]), List.take_replicate,
          min_eq_left h1]
      simp only [slotPrefixPos, htake, List.map_replicate, List.sum_replicate, slotDelta,
        nsmul_eq_mul, mul_one]
      exact ⟨by omega, by omega⟩
    · by_cases h2 : k = m + 1
      · subst h2
        have htake : (driveSwapMode α s m sign).take (m + 1) =
            List.replicate m .shiftRight ++ [.swap α s sign] := by
          unfold driveSwapMode
          rw [List.take_append_of_le_length (by simp)]
          exact List.take_of_length_le (by simp)
        simp only [slotPrefixPos, htake, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          slotDelta, nsmul_eq_mul, mul_one, add_zero]
        exact ⟨by omega, by omega⟩
      · have h3 : m + 1 ≤ k := by omega
        have htake : (driveSwapMode α s m sign).take k =
            (List.replicate m .shiftRight ++ [.swap α s sign]) ++
              List.replicate (k - (m + 1)) .shiftLeft := by
          unfold driveSwapMode
          rw [List.take_append, List.length_append, List.length_replicate, List.length_singleton,
            List.take_of_length_le (by simp; omega), List.take_replicate, min_eq_left (by omega)]
        simp only [slotPrefixPos, htake, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          slotDelta, nsmul_eq_mul, mul_one, mul_neg, add_zero]
        exact ⟨by omega, by omega⟩

private lemma balancedBlock_driveGateBlock {n : ℕ} (hn : 0 < n) (j : Fin 2 → Fin n)
    (g : BusPauli2Q) (θ : ℝ) :
    BalancedBlock (2 * (n : ℤ) - 1) (driveGateBlock j g θ) := by
  have hm : ∀ (a : Fin 2) (b : Fin 2), ((2 * (j a).1 + b.1 : ℕ) : ℤ) ≤ 2 * (n : ℤ) - 1 := by
    intro a b
    have ha := (j a).2
    have hb := b.2
    omega
  have hgate : BalancedBlock (2 * (n : ℤ) - 1) [.impGate g θ] :=
    { noInit := fun x hx => by simp at hx; subst hx; simp
      netZero := by simp [slotDelta]
      prefixBound := fun k hk => by
        simp only [List.length_singleton] at hk
        interval_cases k <;> simp [slotPrefixPos, slotDelta] <;> omega }
  unfold driveGateBlock
  exact balancedBlock_append
    (balancedBlock_append
      (balancedBlock_append
        (balancedBlock_append
          (balancedBlock_append
            (balancedBlock_append
              (balancedBlock_append
                (balancedBlock_append
                  (balancedBlock_driveSwapMode 1 1 (hm 1 1) true)
                  (balancedBlock_driveSwapMode 1 0 (hm 1 0) true))
                (balancedBlock_driveSwapMode 0 1 (hm 0 1) true))
              (balancedBlock_driveSwapMode 0 0 (hm 0 0) true))
            hgate)
          (balancedBlock_driveSwapMode 0 0 (hm 0 0) false))
        (balancedBlock_driveSwapMode 0 1 (hm 0 1) false))
      (balancedBlock_driveSwapMode 1 0 (hm 1 0) false))
    (balancedBlock_driveSwapMode 1 1 (hm 1 1) false)

private lemma balancedBlock_flatMap {L : ℤ} (hL : 0 ≤ L) {α : Type*} (l : List α)
    (f : α → List DriveSlot) (hf : ∀ x ∈ l, BalancedBlock L (f x)) :
    BalancedBlock L (l.flatMap f) := by
  induction l with
  | nil =>
    exact
      { noInit := by simp
        netZero := by simp
        prefixBound := fun k hk => by simp at hk; subst hk; simp [slotPrefixPos, hL] }
  | cons x rest ih =>
    rw [List.flatMap_cons]
    exact balancedBlock_append (hf x (List.mem_cons_self ..))
      (ih fun y hy => hf y (List.mem_cons_of_mem x hy))

/-- Structural invariants of `circuitDriveSchedule`:
    well-joined, prefix positions bounded in `[0, 2n - 1]`, peaks at `2n - 1` at index `2 + (2n - 1)`,
    and returns to `0` at `sched.length`. -/
lemma circuitDriveSchedule_invariants {n : ℕ} (hn : 0 < n) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    let sched := circuitDriveSchedule n targets pauli angle
    ScheduleWellJoined sched ∧
    (∀ k ≤ sched.length, 0 ≤ slotPrefixPos sched k ∧ slotPrefixPos sched k ≤ 2 * (n : ℤ) - 1) ∧
    (2 + (2 * n - 1) ≤ sched.length) ∧
    slotPrefixPos sched (2 + (2 * n - 1)) = 2 * (n : ℤ) - 1 ∧
    slotPrefixPos sched sched.length = 0 := by
  intro sched
  have hL0 : (0 : ℤ) ≤ 2 * (n : ℤ) - 1 := by omega
  have hcal := balancedBlock_replicate_sweep (L := 2 * (n : ℤ) - 1) (m := 2 * n - 1) (by omega)
  have hcirc := balancedBlock_flatMap hL0 (List.finRange T)
    (fun r => driveGateBlock (targets r) (pauli r) (angle r))
    (fun r _ => balancedBlock_driveGateBlock hn (targets r) (pauli r) (angle r))
  have hread := balancedBlock_driveSwapMode (L := 2 * (n : ℤ) - 1) 0 1 (m := 1) (by omega) true
  have htail : BalancedBlock (2 * (n : ℤ) - 1)
      ((List.replicate (2 * n - 1) .shiftRight ++ List.replicate (2 * n - 1) .shiftLeft) ++
        ((List.finRange T).flatMap fun r => driveGateBlock (targets r) (pauli r) (angle r)) ++
        driveSwapMode 0 1 1 true) :=
    balancedBlock_append (balancedBlock_append hcal hcirc) hread
  set tail := (List.replicate (2 * n - 1) .shiftRight ++ List.replicate (2 * n - 1) .shiftLeft) ++
    ((List.finRange T).flatMap fun r => driveGateBlock (targets r) (pauli r) (angle r)) ++
    driveSwapMode 0 1 1 true
  have hsched_eq : sched = [DriveSlot.initRamp, DriveSlot.shiftLeft] ++ tail := by
    simp only [sched, circuitDriveSchedule, tail, List.append_assoc]
  have hwj : ScheduleWellJoined sched := by
    rw [hsched_eq]
    intro k hk hk0
    rcases k with _ | k
    · exact absurd hk0 (lt_irrefl 0)
    · rcases k with _ | k
      · simp
      · have hmem : ([DriveSlot.initRamp, DriveSlot.shiftLeft] ++ tail)[k + 2]'hk ∈ tail := by
          have : ([DriveSlot.initRamp, DriveSlot.shiftLeft] ++ tail)[k + 2]'hk =
              tail[k]'(by simp at hk; omega) := by
            simp
          rw [this]; exact List.getElem_mem _
        exact htail.noInit _ hmem
  have hpos : ∀ k ≤ sched.length, 0 ≤ slotPrefixPos sched k ∧ slotPrefixPos sched k ≤ 2 * (n : ℤ) - 1 := by
    intro k hk
    rw [hsched_eq] at hk ⊢
    rcases k with _ | k
    · simp [slotPrefixPos]; omega
    · rcases k with _ | k
      · simp [slotPrefixPos, slotDelta]; omega
      · have hsum : slotPrefixPos ([DriveSlot.initRamp, DriveSlot.shiftLeft] ++ tail) (k + 2) =
            slotPrefixPos tail k := by
          simp [slotPrefixPos, slotDelta]
        rw [hsum]
        exact htail.prefixBound k (by simp at hk; omega)
  have hpeak_le : 2 + (2 * n - 1) ≤ sched.length := by
    rw [hsched_eq]; simp [tail]; omega
  have hpeak_val : slotPrefixPos sched (2 + (2 * n - 1)) = 2 * (n : ℤ) - 1 := by
    rw [hsched_eq]
    have htake : ([DriveSlot.initRamp, DriveSlot.shiftLeft] ++ tail).take (2 + (2 * n - 1)) =
        [DriveSlot.initRamp, DriveSlot.shiftLeft] ++ List.replicate (2 * n - 1) .shiftRight := by
      rw [show 2 + (2 * n - 1) = (2 * n - 1) + 2 by omega]
      simp only [List.cons_append, List.nil_append, List.take_succ_cons]
      congr 2
      dsimp only [tail]
      rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
    simp only [slotPrefixPos, htake, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.map_replicate, List.sum_replicate,
      slotDelta, nsmul_eq_mul, mul_one]
    omega
  have hnet_zero : slotPrefixPos sched sched.length = 0 := by
    rw [hsched_eq]
    simp only [slotPrefixPos, List.take_length, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, slotDelta, htail.netZero]
    omega
  exact ⟨hwj, hpos, hpeak_le, hpeak_val, hnet_zero⟩

/-- Parameterized boxcar dispersion on `k ∈ [-π, π]`: `ε_box(k) = 2 k_gap D + D (1 + k / π)`. -/
noncomputable def boxcarDisp (D : ℝ) (k_gap : ℤ) (k : ℂ) : ℂ :=
  ((2 * (k_gap : ℝ) * D : ℝ) : ℂ) + (D : ℂ) * (1 + k / (Real.pi : ℂ))

/-- Driven boxcar band energy `ε_k(v) = boxcarDrive D sched v * boxcarDisp D k_gap k`. -/
noncomputable def boxcarDrivenEps (D : ℝ) (k_gap : ℤ) (sched : List DriveSlot) (v : ℝ) (k : ℂ) : ℂ :=
  (boxcarDrive D sched v : ℂ) * boxcarDisp D k_gap k

/-- Oscillatory phase `ψ_k(s) = (∫_0^s boxcarDrive D sched u du) * boxcarDisp D k_gap k`
    (for `εbar = 0`, matching Proposition 4(c) / `Floquet.Band`). -/
noncomputable def boxcarPsi (D : ℝ) (k_gap : ℤ) (sched : List DriveSlot) (s : ℝ) (k : ℂ) : ℂ :=
  ((∫ u in (0 : ℝ)..s, boxcarDrive D sched u : ℝ) : ℂ) * boxcarDisp D k_gap k

/-- Driven phase identity matching `Floquet.Peierls.int_eps` and `floquet_cost_continuum_exp`:
    `∫_{s'}^s ε_k(v) dv = phase 0 (boxcarPsi D k_gap sched) s k - phase 0 (boxcarPsi D k_gap sched) s' k`. -/
theorem boxcarDrivenEps_integral {D : ℝ} (hD : 0 < D) (k_gap : ℤ) {sched : List DriveSlot}
    (hwj : ScheduleWellJoined sched) (k : ℂ) {s s' : ℝ}
    (hs : s ∈ Set.Icc 0 ((sched.length : ℝ) * (2 * Real.pi / D)))
    (hs' : s' ∈ Set.Icc 0 ((sched.length : ℝ) * (2 * Real.pi / D))) :
    ∫ v in s'..s, boxcarDrivenEps D k_gap sched v k =
      Floquet.phase (fun _ => 0) (boxcarPsi D k_gap sched) s k -
      Floquet.phase (fun _ => 0) (boxcarPsi D k_gap sched) s' k := by
  have hc := boxcarDrive_continuousOn hD hwj
  have hi1 : IntervalIntegrable (boxcarDrive D sched) volume 0 s :=
    (hc.mono (Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have hi2 : IntervalIntegrable (boxcarDrive D sched) volume 0 s' :=
    (hc.mono (Set.Icc_subset_Icc le_rfl hs'.2)).intervalIntegrable_of_Icc hs'.1
  unfold boxcarDrivenEps Floquet.phase boxcarPsi
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_interval_sub_left hi1 hi2]
  simp only [zero_mul, zero_add, Complex.ofReal_sub, sub_mul]

/-- Exact `k`-derivative of `boxcarPsi D k_gap sched s`:
    `deriv (boxcarPsi D k_gap sched s) z = ((D / π) * ∫_0^s f(u) du : ℂ)`. -/
lemma hasDerivAt_boxcarPsi (D : ℝ) (k_gap : ℤ) (sched : List DriveSlot) (s : ℝ) (z : ℂ) :
    HasDerivAt (boxcarPsi D k_gap sched s)
      (((D / Real.pi) * (∫ u in (0 : ℝ)..s, boxcarDrive D sched u) : ℝ) : ℂ) z := by
  have h1 : HasDerivAt (boxcarDisp D k_gap) ((D : ℂ) / (Real.pi : ℂ)) z := by
    have ha := ((hasDerivAt_id z).div_const (Real.pi : ℂ)).const_add (1 : ℂ)
    have hb := (ha.const_mul (D : ℂ)).const_add ((2 * (k_gap : ℝ) * D : ℝ) : ℂ)
    have hfn : boxcarDisp D k_gap =
        fun x : ℂ => ((2 * (k_gap : ℝ) * D : ℝ) : ℂ) + (D : ℂ) * (1 + id x / (Real.pi : ℂ)) := rfl
    rw [hfn]
    convert hb using 1; ring
  have h2 := h1.const_mul ((∫ u in (0 : ℝ)..s, boxcarDrive D sched u : ℝ) : ℂ)
  have hfn : boxcarPsi D k_gap sched s =
      fun x : ℂ => ((∫ u in (0 : ℝ)..s, boxcarDrive D sched u : ℝ) : ℂ) * boxcarDisp D k_gap x := rfl
  rw [hfn]
  convert h2 using 1
  push_cast; ring

/-- The singular-point set `S = {-π, π}` for the boxcar band on `[-π, π]`. -/
noncomputable def boxcarS : Finset ℝ := {-Real.pi, Real.pi}

lemma boxcarS_dS_le_pi {z : ℂ} (hz1 : -Real.pi < z.re) (hz2 : z.re < Real.pi) :
    Sectorial.dS boxcarS z.re ≤ Real.pi := by
  have hpi : Real.pi ∈ boxcarS := by simp [boxcarS]
  have hnpi : -Real.pi ∈ boxcarS := by simp [boxcarS]
  have hd1 : Sectorial.dS boxcarS z.re ≤ |z.re - Real.pi| := by
    have := Metric.infDist_le_dist_of_mem (x := z.re) (show Real.pi ∈ (boxcarS : Set ℝ) from hpi)
    rwa [Real.dist_eq] at this
  have hd2 : Sectorial.dS boxcarS z.re ≤ |z.re - (-Real.pi)| := by
    have := Metric.infDist_le_dist_of_mem (x := z.re) (show -Real.pi ∈ (boxcarS : Set ℝ) from hnpi)
    rwa [Real.dist_eq] at this
  rcases le_total 0 z.re with h0 | h0
  · rw [abs_of_nonpos (by linarith)] at hd1; linarith
  · rw [sub_neg_eq_add, abs_of_nonneg (by linarith)] at hd2; linarith

lemma zero_mem_band_boxcarS {σ : ℝ} (hσ : 0 < σ) :
    (0 : ℂ) ∈ Floquet.band boxcarS σ := by
  have hpi := Real.pi_pos
  have hd0 : Sectorial.dS boxcarS 0 = Real.pi := by
    unfold Sectorial.dS
    have hset : (boxcarS : Set ℝ) = {-Real.pi, Real.pi} := by
      ext x; simp [boxcarS]
    rw [hset]
    apply le_antisymm
    · have := Metric.infDist_le_dist_of_mem (x := (0 : ℝ))
        (show Real.pi ∈ ({-Real.pi, Real.pi} : Set ℝ) by simp)
      simpa [Real.dist_eq, abs_of_pos hpi] using this
    · rw [Metric.le_infDist (Set.insert_nonempty _ _)]
      intro y hy
      rcases hy with rfl | rfl <;> simp [Real.dist_eq, abs_of_pos hpi]
  refine ⟨?_, by simp [hpi], by simp [hpi]⟩
  show |(0 : ℂ).im| < σ * Sectorial.dS boxcarS (0 : ℂ).re
  simp [hd0, mul_pos hσ hpi]

/-- **Proposition 4(c) (`Floquet.Band`) Upper Bound `D_osc ≤ 2n - 1`:**
    The commuting driven boxcar bath with `f = boxcarDrive D (circuitDriveSchedule ...)`
    satisfies ALL hypotheses of `Floquet.Band` (Proposition 4(c) in `FloquetRule.lean`) with
    constant density `Γ(k) = Γ₀`, initial dispersion `ε0 = boxcarDisp D k_gap` (since `f(0) = 1`),
    average band `εbar = 0`, oscillatory phase `ψ = boxcarPsi D k_gap sched`, total time
    `t_tot = sched.length * (2π / D)`, and exact phase-oscillation parameter `D_osc = 2n - 1`. -/
theorem boxcar_drive_floquet_band
    {n : ℕ} (hn : 0 < n) {D Γ₀ σ : ℝ} (hD : 0 < D) (hΓ₀ : 0 ≤ Γ₀) (_hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {k_gap : ℤ} (hk : 1 ≤ k_gap)
    {T : ℕ} (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    let sched := circuitDriveSchedule n targets pauli angle
    let t_tot := (sched.length : ℝ) * (2 * Real.pi / D)
    Floquet.Band boxcarS σ (Γ₀ * Real.pi ^ 2) 1 1 (fun _ => (Γ₀ : ℂ))
      (boxcarDisp D k_gap) (fun _ => 0) (boxcarPsi D k_gap sched) t_tot (2 * (n : ℝ) - 1) := by
  intro sched t_tot
  obtain ⟨hwj, hpos, -, -, -⟩ := circuitDriveSchedule_invariants hn targets pauli angle
  have hpi := Real.pi_pos
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hk' : (1 : ℝ) ≤ (k_gap : ℝ) := by exact_mod_cast hk
  refine
    { diffΓ := differentiableOn_const _
      near := fun z _ _ => by
        simp only [sub_self, Real.rpow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hΓ₀]
        nlinarith [sq_nonneg (Real.pi - 1)]
      far := fun z hz hd1 => by
        have hd_le : Sectorial.dS boxcarS z.re ≤ Real.pi := boxcarS_dS_le_pi hz.2.1 hz.2.2
        have hd_pos : 0 < Sectorial.dS boxcarS z.re := lt_of_lt_of_le one_pos hd1
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΓ₀]
        have hpow : (Sectorial.dS boxcarS z.re) ^ (-1 - 1 : ℝ) =
            ((Sectorial.dS boxcarS z.re) ^ 2)⁻¹ := by
          rw [show (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd_pos.le,
            Real.rpow_natCast]
        rw [hpow]
        have hsq : (Sectorial.dS boxcarS z.re) ^ 2 ≤ Real.pi ^ 2 :=
          pow_le_pow_left₀ hd_pos.le hd_le 2
        have hge : (1 : ℝ) ≤ Real.pi ^ 2 * ((Sectorial.dS boxcarS z.re) ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (sq_pos_of_pos hd_pos)]
          exact hsq
        calc Γ₀ = Γ₀ * 1 := (mul_one Γ₀).symm
          _ ≤ Γ₀ * (Real.pi ^ 2 * ((Sectorial.dS boxcarS z.re) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hge hΓ₀
          _ = Γ₀ * Real.pi ^ 2 * ((Sectorial.dS boxcarS z.re) ^ 2)⁻¹ := by ring
      diff0 := by
        unfold boxcarDisp
        exact (by fun_prop : Differentiable ℂ (fun k : ℂ =>
          ((2 * (k_gap : ℝ) * D : ℝ) : ℂ) + (D : ℂ) * (1 + k / (Real.pi : ℂ)))).differentiableOn
      sect := fun z hz => by
        have hd_le : Sectorial.dS boxcarS z.re ≤ Real.pi := boxcarS_dS_le_pi hz.2.1 hz.2.2
        have him_lt : |z.im| < Real.pi := by
          have h1 : |z.im| < σ * Sectorial.dS boxcarS z.re := hz.1
          have h2 : σ * Sectorial.dS boxcarS z.re ≤ 1 * Real.pi :=
            mul_le_mul hσ1 hd_le (Sectorial.dS_nonneg _ _) zero_le_one
          linarith
        have hre : (boxcarDisp D k_gap z).re = 2 * (k_gap : ℝ) * D + D * (1 + z.re / Real.pi) := by
          simp [boxcarDisp, div_eq_mul_inv]
        have him : (boxcarDisp D k_gap z).im = D * (z.im / Real.pi) := by
          simp [boxcarDisp, div_eq_mul_inv]
        rw [hre, him]
        have h1 : 0 < 1 + z.re / Real.pi := by
          have : -1 < z.re / Real.pi := by rw [lt_div_iff₀ hpi]; linarith [hz.2.1]
          linarith
        have hre_pos : 2 * D < 2 * (k_gap : ℝ) * D + D * (1 + z.re / Real.pi) := by nlinarith
        have him_le : |D * (z.im / Real.pi)| < D := by
          rw [abs_mul, abs_div, abs_of_pos hD, abs_of_pos hpi]
          have : |z.im| / Real.pi < 1 := (div_lt_one hpi).mpr him_lt
          nlinarith
        have hre_gt0 : 0 < 2 * (k_gap : ℝ) * D + D * (1 + z.re / Real.pi) := by linarith
        rw [abs_of_pos hre_gt0]
        linarith
      diffbar := differentiableOn_const _
      half := fun _ _ _ _ _ _ => ⟨1, Or.inl rfl, fun _ _ _ _ _ => by simp⟩
      diffψ := fun s _ z _ => (hasDerivAt_boxcarPsi D k_gap sched s z).differentiableAt.differentiableWithinAt
      real := fun s _ x _ => by
        unfold boxcarPsi boxcarDisp
        simp [div_eq_mul_inv]
      deriv_le := fun s hs z _ => by
        rw [(hasDerivAt_boxcarPsi D k_gap sched s z).deriv, Complex.norm_real, Real.norm_eq_abs]
        obtain ⟨hlo, hhi⟩ := boxcarDrive_running_integral_bounds hD hwj hpos hs
        rw [abs_of_nonneg hlo]
        exact_mod_cast hhi }

/-- **Proposition 4(c) (`Floquet.Band`) Lower Bound `D_osc ≥ (2n - 1) / 2` for EVERY decomposition:**
    For ANY choice of averaged band `εbar : ℂ → ℂ`, oscillatory phase `ψ_any : ℝ → ℂ → ℂ`, and
    bound `D_osc : ℝ` that decompose the driven boxcar phase
    `Floquet.phase εbar ψ_any s z = boxcarPsi D k_gap sched s z` for all `s ∈ [0, t_tot]` and
    satisfy `Floquet.Band boxcarS σ C r a Γ ε0 εbar ψ_any t_tot D_osc`, we necessarily have
    `(2 * n - 1) / 2 ≤ D_osc`.

    Together with `boxcar_drive_floquet_band` (`D_osc = 2 * n - 1`), this proves `D_osc = Θ(n)`
    in the exact sense of Proposition 4(c). -/
theorem boxcar_drive_D_osc_lower_bound
    {n : ℕ} (hn : 0 < n) {D σ C r a D_osc : ℝ} (hD : 0 < D) (hσ : 0 < σ) (k_gap : ℤ)
    {T : ℕ} (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Γ : ℂ → E) (ε0 εbar : ℂ → ℂ) (ψ_any : ℝ → ℂ → ℂ)
    (hBand : Floquet.Band boxcarS σ C r a Γ ε0 εbar ψ_any
      ((circuitDriveSchedule n targets pauli angle).length * (2 * Real.pi / D)) D_osc)
    (hphase : ∀ s ∈ Set.Icc (0 : ℝ)
        ((circuitDriveSchedule n targets pauli angle).length * (2 * Real.pi / D)),
      ∀ z ∈ Floquet.band boxcarS σ,
        Floquet.phase εbar ψ_any s z =
          boxcarPsi D k_gap (circuitDriveSchedule n targets pauli angle) s z) :
    (2 * (n : ℝ) - 1) / 2 ≤ D_osc := by
  set sched := circuitDriveSchedule n targets pauli angle
  set t_tot : ℝ := (sched.length : ℝ) * (2 * Real.pi / D)
  obtain ⟨hwj, -, hpeak_le, hpeak_val, hnet_zero⟩ :=
    circuitDriveSchedule_invariants hn targets pauli angle
  have hτ : 0 < 2 * Real.pi / D := by positivity
  have h0_mem : (0 : ℂ) ∈ Floquet.band boxcarS σ := zero_mem_band_boxcarS hσ
  have h0_nhds : Floquet.band boxcarS σ ∈ nhds (0 : ℂ) :=
    (Floquet.band_open boxcarS σ).mem_nhds h0_mem
  -- Differentiate `ψ_any s z = boxcarPsi s z - εbar z * s` at `z = 0` for any `s ∈ [0, t_tot]`
  have hderiv_eq : ∀ s ∈ Set.Icc (0 : ℝ) t_tot,
      deriv (ψ_any s) 0 =
        (((D / Real.pi) * (∫ u in (0 : ℝ)..s, boxcarDrive D sched u) : ℝ) : ℂ) -
        deriv εbar 0 * (s : ℂ) := by
    intro s hs
    have hev : ψ_any s =ᶠ[nhds (0 : ℂ)] fun z => boxcarPsi D k_gap sched s z - εbar z * (s : ℂ) := by
      filter_upwards [h0_nhds] with z hz
      have hp := hphase s hs z hz
      unfold Floquet.phase at hp
      exact eq_sub_of_add_eq' hp
    have hd_bar : HasDerivAt εbar (deriv εbar 0) 0 :=
      (hBand.diffbar.differentiableAt h0_nhds).hasDerivAt
    have hd_sub : HasDerivAt (fun z => boxcarPsi D k_gap sched s z - εbar z * (s : ℂ))
        ((((D / Real.pi) * (∫ u in (0 : ℝ)..s, boxcarDrive D sched u) : ℝ) : ℂ) -
          deriv εbar 0 * (s : ℂ)) 0 :=
      (hasDerivAt_boxcarPsi D k_gap sched s 0).sub (hd_bar.mul_const (s : ℂ))
    rw [hev.deriv_eq, hd_sub.deriv]
  set s_star : ℝ := ((2 + (2 * n - 1) : ℕ) : ℝ) * (2 * Real.pi / D)
  have ht_nn : 0 ≤ t_tot := by positivity
  have hs_mem : s_star ∈ Set.Icc (0 : ℝ) t_tot := by
    refine ⟨by positivity, ?_⟩
    have hle : ((2 + (2 * n - 1) : ℕ) : ℝ) ≤ (sched.length : ℝ) := by exact_mod_cast hpeak_le
    exact mul_le_mul_of_nonneg_right hle hτ.le
  have ht_mem : t_tot ∈ Set.Icc (0 : ℝ) t_tot := ⟨ht_nn, le_rfl⟩
  -- Evaluate at `t_tot`: integral is `0`, so `t_tot * ‖deriv εbar 0‖ ≤ D_osc`
  have hint_tot : (D / Real.pi) * (∫ u in (0 : ℝ)..t_tot, boxcarDrive D sched u) = 0 := by
    rw [boxcarDrive_prefix_integral hD hwj sched.length le_rfl, hnet_zero]; simp
  have hb_tot : t_tot * ‖deriv εbar 0‖ ≤ D_osc := by
    have h1 := hBand.deriv_le t_tot ht_mem 0 h0_mem
    rw [hderiv_eq t_tot ht_mem, hint_tot, Complex.ofReal_zero, zero_sub, norm_neg,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_nn, mul_comm] at h1
    exact h1
  -- Evaluate at `s_star`: integral is `2n - 1`, so `‖(2n - 1) - s_star * deriv εbar 0‖ ≤ D_osc`
  have hint_star : (D / Real.pi) * (∫ u in (0 : ℝ)..s_star, boxcarDrive D sched u) =
      2 * (n : ℝ) - 1 := by
    rw [boxcarDrive_prefix_integral hD hwj (2 + (2 * n - 1)) hpeak_le, hpeak_val]
    push_cast
    field_simp [hD.ne', Real.pi_ne_zero]
  have hb_star : ‖((2 * (n : ℝ) - 1 : ℝ) : ℂ) - deriv εbar 0 * (s_star : ℂ)‖ ≤ D_osc := by
    have h1 := hBand.deriv_le s_star hs_mem 0 h0_mem
    rwa [hderiv_eq s_star hs_mem, hint_star] at h1
  -- Reverse triangle inequality: `2n - 1 ≤ ‖(2n - 1) - s_star * deriv εbar 0‖ + s_star * ‖deriv εbar 0‖ ≤ 2 D_osc`
  have htri : 2 * (n : ℝ) - 1 ≤
      ‖((2 * (n : ℝ) - 1 : ℝ) : ℂ) - deriv εbar 0 * (s_star : ℂ)‖ +
      s_star * ‖deriv εbar 0‖ := by
    have h2n1 : 0 ≤ 2 * (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hnorm_lhs : ‖((2 * (n : ℝ) - 1 : ℝ) : ℂ)‖ = 2 * (n : ℝ) - 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2n1]
    have hnorm_rhs : ‖deriv εbar 0 * (s_star : ℂ)‖ = s_star * ‖deriv εbar 0‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs_mem.1, mul_comm]
    have hsub := norm_sub_le (((2 * (n : ℝ) - 1 : ℝ) : ℂ) - deriv εbar 0 * (s_star : ℂ))
      (-(deriv εbar 0 * (s_star : ℂ)))
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, hnorm_lhs, hnorm_rhs] at hsub
    exact hsub
  have hs_le_t : s_star * ‖deriv εbar 0‖ ≤ t_tot * ‖deriv εbar 0‖ :=
    mul_le_mul_of_nonneg_right hs_mem.2 (norm_nonneg _)
  linarith

/-- Explicit linear-in-`n T` slot count bounds for `circuitDriveSchedule`:
    `4 * n + 3 ≤ sched.length ≤ 4 * n + 3 + 32 * n * T` (hence total duration `t_tot = O(n T / D)`). -/
theorem circuitDriveSchedule_length_bounds {n : ℕ} (hn : 0 < n) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    let sched := circuitDriveSchedule n targets pauli angle
    4 * n + 3 ≤ sched.length ∧ sched.length ≤ 4 * n + 3 + 32 * n * T := by
  intro sched
  have hgate_le : ∀ r : Fin T, (driveGateBlock (targets r) (pauli r) (angle r)).length ≤ 32 * n := by
    intro r
    have h0 : (targets r 0).1 < n := (targets r 0).2
    have h1 : (targets r 1).1 < n := (targets r 1).2
    simp only [driveGateBlock, driveSwapMode, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  have hflat_le : ∀ (L : List (Fin T)),
      (L.flatMap fun r => driveGateBlock (targets r) (pauli r) (angle r)).length ≤
        32 * n * L.length := by
    intro L; induction L with
    | nil => simp
    | cons r rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have := hgate_le r
      omega
  have hlen : sched.length =
      2 + (2 * n - 1 + (2 * n - 1)) +
      ((List.finRange T).flatMap fun r => driveGateBlock (targets r) (pauli r) (angle r)).length +
      3 := by
    simp [sched, circuitDriveSchedule, driveSwapMode]; omega
  have hfl := hflat_le (List.finRange T)
  rw [List.length_finRange] at hfl
  omega

/-- **Proposition 7(b) Full Combined Closure (Commuting Smooth Boxcar Drive + `D_osc = Θ(n)`):**
    Bundles all claims of Proposition 7(b) in a single top-level theorem:
    1. `f(0) = 1`, `|f(s)| ≤ 1` for all `s`, and `(D/2)`-Lipschitz continuity on `[0, t_tot]`.
    2. Explicit polynomial duration `4n + 3 ≤ sched.length ≤ 4n + 3 + 32 n T` (`t_tot = O(nT/D)`).
    3. Exact single-fold (`p = 1`) circuit simulation with readout error `|p_meas - p_ideal| ≤ 1/10`
       (in fact `0`), discharging `herr` of `many_fold_bqp_decision_gap` and separating YES/NO by
       `17/30` vs `13/30` on `⟨n_{d_1}⟩`.
    4. Exact driven phase identity `∫_{s'}^s ε_k(v) dv = phase 0 ψ s k - phase 0 ψ s' k`.
    5. `Floquet.Band` (Proposition 4(c)) holds with `D_osc = 2n - 1`, while EVERY `Floquet.Band`
       decomposition `(εbar, ψ_any, D_osc)` satisfies `(2n - 1) / 2 ≤ D_osc` (`D_osc = Θ(n)`). -/
theorem proposition_seven_part_b_full_closure
    {n : ℕ} (hn : 0 < n) {D Γ₀ σ : ℝ} (hD : 0 < D) (hΓ₀ : 0 ≤ Γ₀) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {k_gap : ℤ} (hk : 1 ≤ k_gap)
    {T : ℕ} (targets : Fin T → (Fin 2 → Fin n)) (hdist : ∀ r, targets r 0 ≠ targets r 1)
    (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (4 + 2 * n) → Bool)) :
    let sched := circuitDriveSchedule n targets pauli angle
    let t_tot : ℝ := (sched.length : ℝ) * (2 * Real.pi / D)
    let U_drv := seqProd (sched.map (driveSlotUnitary hn D k_gap))
    let U_circ := idealBathCircuit n targets pauli angle
    let p_meas : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_drv ψ₀)
        (Matrix.toEuclideanLin (jwNum (busMode n 0 1)) (Matrix.toEuclideanLin U_drv ψ₀))).re
    let p_ideal : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_circ ψ₀)
        (Matrix.toEuclideanLin (jwNum (bathMode n ⟨0, hn⟩ 1)) (Matrix.toEuclideanLin U_circ ψ₀))).re
    boxcarDrive D sched 0 = 1 ∧
    (∀ s : ℝ, |boxcarDrive D sched s| ≤ 1) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) t_tot, ∀ v ∈ Set.Icc (0 : ℝ) t_tot,
      |boxcarDrive D sched u - boxcarDrive D sched v| ≤ (D / 2) * |u - v|) ∧
    (4 * n + 3 ≤ sched.length ∧ sched.length ≤ 4 * n + 3 + 32 * n * T) ∧
    |p_meas - p_ideal| ≤ 1 / 10 ∧
    (2 / 3 ≤ p_ideal → 17 / 30 ≤ p_meas) ∧
    (p_ideal ≤ 1 / 3 → p_meas ≤ 13 / 30) ∧
    (∀ (k : ℂ), ∀ s ∈ Set.Icc (0 : ℝ) t_tot, ∀ s' ∈ Set.Icc (0 : ℝ) t_tot,
      ∫ v in s'..s, boxcarDrivenEps D k_gap sched v k =
        Floquet.phase (fun _ => 0) (boxcarPsi D k_gap sched) s k -
        Floquet.phase (fun _ => 0) (boxcarPsi D k_gap sched) s' k) ∧
    Floquet.Band boxcarS σ (Γ₀ * Real.pi ^ 2) 1 1 (fun _ => (Γ₀ : ℂ))
      (boxcarDisp D k_gap) (fun _ => 0) (boxcarPsi D k_gap sched) t_tot (2 * (n : ℝ) - 1) ∧
    (∀ (C r a D_osc : ℝ) (Γ ε0 εbar : ℂ → ℂ) (ψ_any : ℝ → ℂ → ℂ),
      Floquet.Band boxcarS σ C r a Γ ε0 εbar ψ_any t_tot D_osc →
      (∀ s ∈ Set.Icc (0 : ℝ) t_tot, ∀ z ∈ Floquet.band boxcarS σ,
        Floquet.phase εbar ψ_any s z = boxcarPsi D k_gap sched s z) →
      (2 * (n : ℝ) - 1) / 2 ≤ D_osc) := by
  intro sched t_tot U_drv U_circ p_meas p_ideal
  obtain ⟨hwj, -, -, -, -⟩ := circuitDriveSchedule_invariants hn targets pauli angle
  have hB := proposition_seven_part_b_commuting_drive_closure hn hD k_gap targets hdist pauli angle ψ₀
  have hlen := circuitDriveSchedule_length_bounds hn targets pauli angle
  have hBand := boxcar_drive_floquet_band hn hD hΓ₀ hσ hσ1 hk targets pauli angle
  refine ⟨hB.1, hB.2.1, fun u hu v hv => boxcarDrive_lipschitzOn hD hwj hu hv, hlen,
    hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2,
    fun k s hs s' hs' => boxcarDrivenEps_integral hD k_gap hwj k hs hs',
    hBand,
    fun C r a D_osc Γ ε0 εbar ψ_any hb hp =>
      boxcar_drive_D_osc_lower_bound hn hD hσ k_gap targets pauli angle Γ ε0 εbar ψ_any hb hp⟩

end CommutingBoxcarDrive

/-! ## Part 4: Concrete Nonvacuous Witness Instance (`n = 2`, `T = 2`, `D = 1`, `k_gap = 1`) -/

section ConcreteWitness

/-- Explicit 2-qubit, 2-gate target indices `(0, 1)` then `(1, 0)`. -/
def witnessTargets : Fin 2 → (Fin 2 → Fin 2)
  | 0 => ![0, 1]
  | 1 => ![1, 0]

/-- Explicit 2-qubit Pauli generators `(X, Z)` then `(Y, X)`. -/
def witnessPauli : Fin 2 → BusPauli2Q
  | 0 => (.X, .Z)
  | 1 => (.Y, .X)

/-- Explicit rotation angles `π/4` and `π/3`. -/
noncomputable def witnessAngle : Fin 2 → ℝ
  | 0 => Real.pi / 4
  | 1 => Real.pi / 3

/-- Concrete dual-rail initial basis configuration `|0⟩_imp ⊗ |00⟩_bath` on 8 modes:
    impurity modes `0,1,2,3` empty; bath modes `b_0` (index `4`) and `b_2` (index `6`) occupied;
    bath modes `b_1` (index `5`) and `b_3` (index `7`) empty. -/
def witnessDualRailCfg : Fin (4 + 2 * 2) → Bool :=
  fun m => m.1 == 4 || m.1 == 6

/-- Normalized basis state `|ψ₀⟩ ∈ EuclideanSpace ℂ (Fin 8 → Bool)` (`‖ψ₀‖ = 1`). -/
noncomputable def witnessInitState : EuclideanSpace ℂ (Fin (4 + 2 * 2) → Bool) :=
  WithLp.toLp 2 fun cfg => if cfg = witnessDualRailCfg then (1 : ℂ) else 0

lemma witnessInitState_norm : ‖witnessInitState‖ = 1 := by
  have hsq : ‖witnessInitState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single witnessDualRailCfg]
    · simp [witnessInitState]
    · intro b _ hb; simp [witnessInitState, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg witnessInitState]

/-- **Concrete Nonvacuous Witness Instance for Proposition 7 (Parts (a), (b), and `D_osc = Θ(n)`):**
    On `n = 2` logical qubits (`4 + 4 = 8` fermionic modes, `256`-dimensional Fock space),
    `T = 2` universal 2-qubit Pauli gates, bandwidth `D = 1`, gap `k_gap = 1` (`Δ = 2`),
    density `Γ₀ = 1`, sector opening `σ = 1/2`, and normalized dual-rail initial state `|00⟩`:
    1. Part (a) (`p = 19` folds, explicit polynomial `lam_sw = 10880 π`): readout error `≤ 1/10`
       and BQP decision gap `17/30` vs `13/30` on `⟨n_{d_1}⟩`.
    2. Part (b) (`p = 1` commuting boxcar drive, `f(0) = 1`, `|f| ≤ 1`): readout error `≤ 1/10`
       and BQP decision gap `17/30` vs `13/30` on `⟨n_{d_1}⟩`.
    3. Proposition 4(c) `Floquet.Band` holds with `D_osc = 3 = 2n - 1`, and EVERY `Floquet.Band`
       decomposition of the driven boxcar phase satisfies `3/2 ≤ D_osc`. -/
theorem proposition_seven_witness_n2 :
    let hn : 0 < 2 := by omega
    let E_act : ℝ := ((2 * 2 : ℝ) ^ 2) * (2 * ((1 : ℤ) : ℝ) * 1 + 2 * 1)
    let lam_sw : ℝ := 10 * Real.pi * ((8 * 2 + 1 : ℕ) : ℝ) * E_act
    let schedFold := circuitFoldSchedule hn 1 lam_sw witnessTargets witnessPauli witnessAngle
    let schedDrv := circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle
    let U_fold := seqProd (schedFold.map (foldSegmentUnitary 1 1))
    let U_drv := seqProd (schedDrv.map (driveSlotUnitary hn 1 1))
    let U_circ := idealBathCircuit 2 witnessTargets witnessPauli witnessAngle
    let p_fold : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_fold witnessInitState)
        (Matrix.toEuclideanLin (jwNum (busMode 2 0 1))
          (Matrix.toEuclideanLin U_fold witnessInitState))).re
    let p_drv : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_drv witnessInitState)
        (Matrix.toEuclideanLin (jwNum (busMode 2 0 1))
          (Matrix.toEuclideanLin U_drv witnessInitState))).re
    let p_ideal : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_circ witnessInitState)
        (Matrix.toEuclideanLin (jwNum (bathMode 2 ⟨0, hn⟩ 1))
          (Matrix.toEuclideanLin U_circ witnessInitState))).re
    foldCount schedFold = 19 ∧
    |p_fold - p_ideal| ≤ 1 / 10 ∧
    (2 / 3 ≤ p_ideal → 17 / 30 ≤ p_fold) ∧
    (p_ideal ≤ 1 / 3 → p_fold ≤ 13 / 30) ∧
    boxcarDrive 1 schedDrv 0 = 1 ∧
    (∀ s : ℝ, |boxcarDrive 1 schedDrv s| ≤ 1) ∧
    |p_drv - p_ideal| ≤ 1 / 10 ∧
    (2 / 3 ≤ p_ideal → 17 / 30 ≤ p_drv) ∧
    (p_ideal ≤ 1 / 3 → p_drv ≤ 13 / 30) ∧
    Floquet.Band boxcarS (1 / 2) (1 * Real.pi ^ 2) 1 1 (fun _ => (1 : ℂ))
      (boxcarDisp 1 1) (fun _ => 0) (boxcarPsi 1 1 schedDrv)
      ((schedDrv.length : ℝ) * (2 * Real.pi / 1)) 3 ∧
    (∀ (C r a D_osc : ℝ) (Γ ε0 εbar : ℂ → ℂ) (ψ_any : ℝ → ℂ → ℂ),
      Floquet.Band boxcarS (1 / 2) C r a Γ ε0 εbar ψ_any
        ((schedDrv.length : ℝ) * (2 * Real.pi / 1)) D_osc →
      (∀ s ∈ Set.Icc (0 : ℝ) ((schedDrv.length : ℝ) * (2 * Real.pi / 1)),
        ∀ z ∈ Floquet.band boxcarS (1 / 2),
          Floquet.phase εbar ψ_any s z = boxcarPsi 1 1 schedDrv s z) →
      (3 : ℝ) / 2 ≤ D_osc) := by
  have hn : 0 < 2 := by omega
  have hdist : ∀ r : Fin 2, witnessTargets r 0 ≠ witnessTargets r 1 := by
    intro r; fin_cases r <;> decide
  have hA := proposition_seven_part_a_many_fold_closure hn (by norm_num : (0 : ℝ) < 1)
    (le_refl (1 : ℤ)) witnessTargets hdist witnessPauli witnessAngle
    witnessInitState witnessInitState_norm
  have hB := proposition_seven_part_b_commuting_drive_closure hn (by norm_num : (0 : ℝ) < 1)
    (1 : ℤ) witnessTargets hdist witnessPauli witnessAngle witnessInitState
  have hBand := boxcar_drive_floquet_band hn (D := 1) (Γ₀ := 1) (σ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_refl (1 : ℤ))
    witnessTargets witnessPauli witnessAngle
  have hLow : ∀ (C r a D_osc : ℝ) (Γ ε0 εbar : ℂ → ℂ) (ψ_any : ℝ → ℂ → ℂ),
      Floquet.Band boxcarS (1 / 2) C r a Γ ε0 εbar ψ_any
        (((circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle).length : ℝ) *
          (2 * Real.pi / 1)) D_osc →
      (∀ s ∈ Set.Icc (0 : ℝ)
          (((circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle).length : ℝ) *
            (2 * Real.pi / 1)),
        ∀ z ∈ Floquet.band boxcarS (1 / 2),
          Floquet.phase εbar ψ_any s z =
            boxcarPsi 1 1 (circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle) s z) →
      (3 : ℝ) / 2 ≤ D_osc := by
    intro C r a D_osc Γ ε0 εbar ψ_any hb hp
    have h := boxcar_drive_D_osc_lower_bound hn (D := 1) (σ := 1 / 2) (by norm_num) (by norm_num)
      (1 : ℤ) witnessTargets witnessPauli witnessAngle Γ ε0 εbar ψ_any hb hp
    norm_num at h
    exact h
  have hBand3 : Floquet.Band boxcarS (1 / 2) (1 * Real.pi ^ 2) 1 1 (fun _ => (1 : ℂ))
      (boxcarDisp 1 1) (fun _ => 0)
      (boxcarPsi 1 1 (circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle))
      (((circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle).length : ℝ) *
        (2 * Real.pi / 1)) 3 := by
    convert hBand using 1
    norm_num
  exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2,
    hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2, hBand3, hLow⟩

end ConcreteWitness

end ImpurityComplexity
