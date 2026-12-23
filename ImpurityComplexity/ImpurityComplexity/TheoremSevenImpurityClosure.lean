/-
Copyright (c) 2026 Aaron Trowbridge. All rights reserved.
Released under the BSD 3-Clause license with Patent Rights Reservation as described in the file LICENSE.
Authors: Aaron Trowbridge, Gemini 4 Neon
-/
import ImpurityComplexity.HardnessClosure

/-!
# Theorem 7 — Complete Fermionic Impurity-Model Bus-to-Bath Embedding Closure

This file closes the final remaining formalization gap in Theorem 7 (`thm:dqc1hard`):
connecting the strictly time-independent, fermion-parity-even impurity Hamiltonian
`H = H_imp + H_hyb + H_bath` on `clock ⊗ q_0 ⊗ (4 bus modes + 2n bath modes)` to the
infinite-temperature (`β = 0`) normalized trace correlator `C_AB(T)` and the DQC1
trace readout `Re(Tr(U_bath P_{bus=0}) / 4^n)`.

## Architecture
1. **Part A (`RWAIntegrationByParts`)**: General finite-dimensional rotating-wave
   (integration-by-parts) bound `rwa_integration_by_parts_bound` and its specialization
   `rwa_diagonal_off_resonant_bound` for diagonal `D` + off-resonant perturbation `V_off`,
   plus the standard Duhamel operator-norm bound `fockEvol_sub_norm_le`.
2. **Part B (`FermionicISwap`)**: Exact Jordan–Wigner fermionic anticommutation relations
   (`jw_anticomm_ne`, `jw_create_annih_anticomm_ne`), 2-mode hopping generator `jwHop p q`,
   its cubic identity `jwHop_cube`, exact Rodrigues formula `fockEvol_jwHop`, exact
   resonant iSWAP `jwSwap p q = 1 - h^2 - i h`, exact pair-parity square `jwSwap_sq`,
   and exact CAR conjugation (`jwSwap_conj_annihilate_left/right/other`).
3. **Part C (`BusBathResonantSwap`)**: Explicit `4 + 2n` fermionic bus+bath Fock space,
   strictly quadratic diagonal `H_bath`, strictly quadratic `H_hyb`, bus tuning `H_tune`,
   resonant-swap RWA error bound `resonant_swap_rwa_bound`, 4-mode commuting product
   `busBathSwap`, and exact parity-even Pauli isomorphism (`busBathSwap_conj_busPauliX/Y/Z`).
4. **Part D (`TheoremSevenFullImpurityClosure`)**: Full `3M`-sub-plateau assembly
   (`swap-in`, `fast-gate`, `swap-out` for each of `M` two-qubit gates on `n ≥ 2` bath
   qubits) with always-on `H_hyb + H_bath`, empty-bus projector `P_bus0`, exact pair-parity
   cancellation `W_parᴴ W_par = 1`, and the main theorem
   `theorem_seven_full_impurity_dqc1_closure`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Complex Matrix
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

private lemma car_hop_sq_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : Matrix ι ι ℂ)
    (hba : b * a = -(a * b))
    (hca : bᴴ * a = -(a * bᴴ))
    (hcar_b : b * bᴴ = 1 - bᴴ * b) :
    (aᴴ * b) * (bᴴ * a) = (aᴴ * a) * (1 - bᴴ * b) := by
  calc (aᴴ * b) * (bᴴ * a)
      = aᴴ * (b * bᴴ) * a := by simp only [Matrix.mul_assoc]
    _ = aᴴ * (1 - bᴴ * b) * a := by rw [hcar_b]
    _ = aᴴ * a - aᴴ * bᴴ * (b * a) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = aᴴ * a - aᴴ * bᴴ * (-(a * b)) := by rw [hba]
    _ = aᴴ * a + aᴴ * (bᴴ * a) * b := by
        simp only [Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]
    _ = aᴴ * a + aᴴ * (-(a * bᴴ)) * b := by rw [hca]
    _ = (aᴴ * a) * (1 - bᴴ * b) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one,
          Matrix.mul_assoc, ← sub_eq_add_neg]

private lemma swap_poly_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Matrix ι ι ℂ) (h3 : h * h * h = h) :
    (1 - h * h - Complex.I • h) * (1 - h * h - Complex.I • h) = 1 - (2 : ℂ) • (h * h) := by
  have h4 : (h * h) * (h * h) = h * h := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc h h h, h3]
  have hI : (Complex.I • h) * (Complex.I • h) = -(h * h) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hhh1 : (h * h) * (Complex.I • h) = Complex.I • h := by rw [Matrix.mul_smul, h3]
  have hhh2 : (Complex.I • h) * (h * h) = Complex.I • h := by
    rw [Matrix.smul_mul, ← Matrix.mul_assoc, h3]
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
      h4, hI, hhh1, hhh2]
  simp only [Matrix.one_mul, Matrix.mul_one, two_smul]
  abel

private lemma heisenberg_deriv_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V h M dM : Matrix ι ι ℂ)
    (hf1 : ((-Complex.I) • h) * U = U * ((-Complex.I) • h))
    (hf2 : V * (Complex.I • h) = (Complex.I • h) * V) :
    ((-Complex.I) • h * U * M + U * dM) * V + U * M * (V * (Complex.I • h)) =
      U * (((-Complex.I) • (h * M - M * h)) + dM) * V := by
  rw [hf1, hf2]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_sub, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

private lemma conj_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S A B : Matrix ι ι ℂ} (hSr : S * Sᴴ = 1) :
    Sᴴ * (A * B) * S = (Sᴴ * A * S) * (Sᴴ * B * S) := by
  calc Sᴴ * (A * B) * S
      = Sᴴ * A * (S * Sᴴ) * B * S := by rw [hSr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Sᴴ * A * S) * (Sᴴ * B * S) := by simp only [Matrix.mul_assoc]

private lemma conj_adjoint_of_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S A B : Matrix ι ι ℂ} {c : ℂ} (h : Sᴴ * A * S = c • B) :
    Sᴴ * Aᴴ * S = (starRingEnd ℂ c) • Bᴴ := by
  have h1 := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, Complex.star_def, Matrix.mul_assoc] at h1
  simpa only [Matrix.mul_assoc] using h1

private lemma conj_one_sub_two_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S A B : Matrix ι ι ℂ} (hSl : Sᴴ * S = 1) (hSr : S * Sᴴ = 1)
    (hA : Sᴴ * A * S = (-Complex.I) • B) :
    Sᴴ * (1 - (2 : ℂ) • (Aᴴ * A)) * S = 1 - (2 : ℂ) • (Bᴴ * B) := by
  have hAd : Sᴴ * Aᴴ * S = Complex.I • Bᴴ := by simpa using conj_adjoint_of_smul hA
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSl, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  rw [conj_mul_eq hSr, hAd, hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hI : Complex.I * (-Complex.I) = 1 := by linear_combination -Complex.I_mul_I
  rw [hI, one_smul]

private lemma comm_hop_of_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H a b : Matrix ι ι ℂ)
    (ha : H * a = a * H) (hb : H * b = b * H)
    (had : H * aᴴ = aᴴ * H) (hbd : H * bᴴ = bᴴ * H) :
    H * (aᴴ * b + bᴴ * a) = (aᴴ * b + bᴴ * a) * H := by
  simp only [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · calc H * (aᴴ * b) = (H * aᴴ) * b := (Matrix.mul_assoc _ _ _).symm
      _ = aᴴ * (H * b) := by rw [had, Matrix.mul_assoc]
      _ = (aᴴ * b) * H := by rw [hb, Matrix.mul_assoc]
  · calc H * (bᴴ * a) = (H * bᴴ) * a := (Matrix.mul_assoc _ _ _).symm
      _ = bᴴ * (H * a) := by rw [hbd, Matrix.mul_assoc]
      _ = (bᴴ * a) * H := by rw [ha, Matrix.mul_assoc]

private lemma comm_adjoint_of_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H A : Matrix ι ι ℂ} (hH : H.IsHermitian) (h : H * A = A * H) :
    H * Aᴴ = Aᴴ * H := by
  have h1 := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, hH.eq] at h1
  exact h1.symm

private lemma kron_conjTranspose {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (Matrix.kroneckerMap (· * ·) A B)ᴴ = Matrix.kroneckerMap (· * ·) Aᴴ Bᴴ := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]

private lemma kron_isHermitian {α β : Type*} {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.kroneckerMap (· * ·) A B).IsHermitian := by
  show (Matrix.kroneckerMap (· * ·) A B)ᴴ = Matrix.kroneckerMap (· * ·) A B
  rw [kron_conjTranspose, hA.eq, hB.eq]

namespace ImpurityComplexity

/-! ### Part A: Rotating-Wave Integration-by-Parts & Duhamel Bounds -/

section RWAIntegrationByParts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma commute_exp_left {A B : Matrix ι ι ℂ} (h : A * B = B * A) :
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
  change fL (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) = fR (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k)
  rw [fL.map_tsum hsum, fR.map_tsum hsum]
  congr 1; funext k
  change (((k.factorial : ℂ)⁻¹) • A ^ k) * B = B * (((k.factorial : ℂ)⁻¹) • A ^ k)
  rw [Matrix.smul_mul, Matrix.mul_smul, hpow k]

private lemma hasDerivAt_fockEvol_pos (H : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fockEvol H r) (((-I) • H) * fockEvol H s) s := by
  have ha : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • ((-I) • H)))
      (NormedSpace.exp ((s : ℂ) • ((-I) • H)) * ((-I) • H)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) ((-I) • H) (s : ℂ)
  have hb := (ha.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  have hcomm : NormedSpace.exp ((s : ℂ) • ((-I) • H)) * ((-I) • H) =
      ((-I) • H) * NormedSpace.exp ((s : ℂ) • ((-I) • H)) := by
    apply commute_exp_left
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  have hfun : (fun r : ℝ => fockEvol H r) = (fun z : ℂ => NormedSpace.exp (z • ((-I) • H))) ∘ (Complex.ofReal : ℝ → ℂ) := by
    funext u; simp only [Function.comp_apply]; unfold fockEvol heat; congr 1
    rw [smul_smul, smul_neg, ← neg_smul]; congr 1; ring
  have hder : ((-I) • H) * fockEvol H s = NormedSpace.exp ((s : ℂ) • ((-I) • H)) * ((-I) • H) := by
    rw [hcomm]; unfold fockEvol heat; congr 2
    rw [smul_smul, smul_neg, ← neg_smul]; congr 1; ring
  rw [hfun, hder]
  simpa [Complex.ofRealCLM_apply] using hb

private lemma hasDerivAt_fockEvol_neg (H : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fockEvol H (-r)) (fockEvol H (-s) * (I • H)) s := by
  have ha : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H)))
      (NormedSpace.exp ((s : ℂ) • (I • H)) * (I • H)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H) (s : ℂ)
  have hb := (ha.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  have hfun : (fun r : ℝ => fockEvol H (-r)) = (fun z : ℂ => NormedSpace.exp (z • (I • H))) ∘ (Complex.ofReal : ℝ → ℂ) := by
    funext u; simp only [Function.comp_apply]; unfold fockEvol heat; congr 1
    rw [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg, smul_smul, mul_comm]
  have hder : fockEvol H (-s) * (I • H) = NormedSpace.exp ((s : ℂ) • (I • H)) * (I • H) := by
    unfold fockEvol heat; congr 2
    rw [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg, smul_smul, mul_comm]
  rw [hfun, hder]
  simpa [Complex.ofRealCLM_apply] using hb

private lemma hasDerivAt_fockEvol_sub (H : Matrix ι ι ℂ) (T s : ℝ) :
    HasDerivAt (fun r : ℝ => fockEvol H (T - r)) (fockEvol H (T - s) * (I • H)) s := by
  have h1 : (fun r : ℝ => fockEvol H (T - r)) =
      (fun r : ℝ => fockEvol H T * fockEvol H (-r)) := by
    funext r; rw [sub_eq_add_neg, fockEvol_add]
  rw [h1]
  have h2 := (hasDerivAt_fockEvol_neg H s).const_mul (fockEvol H T)
  simpa [sub_eq_add_neg, fockEvol_add, Matrix.mul_assoc] using h2

/-- Standard operator-norm Duhamel perturbation bound:
    `‖e^{-i T (H₀ + W)} - e^{-i T H₀}‖ ≤ T * ‖W‖` for Hermitian `H₀, W` and `0 ≤ T`. -/
theorem fockEvol_sub_norm_le (H₀ W : Matrix ι ι ℂ)
    (hH₀ : H₀.IsHermitian) (hW : W.IsHermitian) {T : ℝ} (hT : 0 ≤ T) :
    ‖fockEvol (H₀ + W) T - fockEvol H₀ T‖ ≤ T * ‖W‖ := by
  have hHW : (H₀ + W).IsHermitian := hH₀.add hW
  let G : ℝ → Matrix ι ι ℂ := fun s => fockEvol H₀ (T - s) * fockEvol (H₀ + W) s
  have hderiv : ∀ s : ℝ, HasDerivAt G
      (fockEvol H₀ (T - s) * ((-I) • W) * fockEvol (H₀ + W) s) s := by
    intro s
    have h1 := hasDerivAt_fockEvol_sub H₀ T s
    have h2 := hasDerivAt_fockEvol_pos (H₀ + W) s
    have hmul := h1.mul h2
    convert hmul using 1
    simp only [neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_assoc]
    abel
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖fockEvol H₀ (T - s) * ((-I) • W) * fockEvol (H₀ + W) s‖ ≤ ‖W‖ := by
    intro s _
    calc ‖fockEvol H₀ (T - s) * ((-I) • W) * fockEvol (H₀ + W) s‖
        ≤ ‖fockEvol H₀ (T - s) * ((-I) • W)‖ * ‖fockEvol (H₀ + W) s‖ := norm_mul_le _ _
      _ ≤ (‖fockEvol H₀ (T - s)‖ * ‖(-I) • W‖) * ‖fockEvol (H₀ + W) s‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖W‖) * 1 := by
          have h1 := norm_fockEvol_le_one H₀ hH₀ (T - s)
          have h2 := norm_fockEvol_le_one (H₀ + W) hHW s
          have h3 : ‖(-I) • W‖ = ‖W‖ := by simp [norm_smul]
          rw [h3]
          exact mul_le_mul (mul_le_mul h1 (le_refl _) (norm_nonneg _) (by norm_num)) h2
            (norm_nonneg _) (by positivity)
      _ = ‖W‖ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (f' := fun s => fockEvol H₀ (T - s) * ((-I) • W) * fockEvol (H₀ + W) s)
    (s := Set.Icc 0 T) (C := ‖W‖)
    (fun s _ => (hderiv s).hasDerivWithinAt)
    hbound (convex_Icc 0 T) ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩
  have hG0 : G 0 = fockEvol H₀ T := by simp [G, fockEvol_zero]
  have hGT : G T = fockEvol (H₀ + W) T := by simp [G, fockEvol_zero]
  rw [hGT, hG0, Real.norm_of_nonneg (sub_nonneg.mpr hT), sub_zero, mul_comm] at hmvt
  exact hmvt

/-- **General Finite-Dimensional Rotating-Wave (Integration-by-Parts) Bound:**
    Let `D, V_res, V_off` be Hermitian matrices with `[D, V_res] = 0`, and let `K : ℝ → Matrix ι ι ℂ`
    be an antiderivative of the interaction-picture off-resonant perturbation
    `V_off(s) = e^{i D s} V_off e^{-i D s}` with `K(0) = 0` and `‖K(s)‖ ≤ B_K` on `[0, T]`.
    Then `‖e^{-i T (D + V_res + V_off)} - e^{-i T (D + V_res)}‖ ≤ B_K * (1 + T * (2‖V_res‖ + ‖V_off‖))`. -/
theorem rwa_integration_by_parts_bound
    (D V_res V_off : Matrix ι ι ℂ)
    (hD : D.IsHermitian) (hVr : V_res.IsHermitian) (hVo : V_off.IsHermitian)
    (hcomm : D * V_res = V_res * D)
    (K : ℝ → Matrix ι ι ℂ) (hK0 : K 0 = 0)
    (hK_deriv : ∀ s : ℝ, HasDerivAt K (fockEvol D (-s) * V_off * fockEvol D s) s)
    {T B_K : ℝ} (hT : 0 ≤ T) (hBK : 0 ≤ B_K)
    (hK_bound : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖K s‖ ≤ B_K) :
    ‖fockEvol (D + V_res + V_off) T - fockEvol (D + V_res) T‖ ≤
      B_K * (1 + T * (2 * ‖V_res‖ + ‖V_off‖)) := by
  have hHfull : (D + V_res + V_off).IsHermitian := (hD.add hVr).add hVo
  let U_full : ℝ → Matrix ι ι ℂ := fun s => fockEvol D (-s) * fockEvol (D + V_res + V_off) s
  let U_res : ℝ → Matrix ι ι ℂ := fun s => fockEvol V_res s
  have hD_comm_Vr : ∀ s : ℝ, fockEvol D (-s) * V_res = V_res * fockEvol D (-s) := by
    intro s
    unfold fockEvol heat
    have hc : ((I * ((-s : ℝ) : ℂ)) • (-D)) * V_res = V_res * ((I * ((-s : ℝ) : ℂ)) • (-D)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, hcomm]
    exact commute_exp_left hc
  have hUfull_deriv : ∀ s : ℝ, HasDerivAt U_full
      (((-I) • (V_res + fockEvol D (-s) * V_off * fockEvol D s)) * U_full s) s := by
    intro s
    have h1 := hasDerivAt_fockEvol_neg D s
    have h2 := hasDerivAt_fockEvol_pos (D + V_res + V_off) s
    have hmul := h1.mul h2
    convert hmul using 1
    have hDD : fockEvol D s * fockEvol D (-s) = 1 := by
      rw [← fockEvol_add, add_neg_cancel, fockEvol_zero]
    have h1' : (fockEvol D (-s) * V_off * fockEvol D s) * U_full s =
        fockEvol D (-s) * V_off * fockEvol (D + V_res + V_off) s := by
      dsimp only [U_full]
      calc (fockEvol D (-s) * V_off * fockEvol D s) * (fockEvol D (-s) * fockEvol (D + V_res + V_off) s)
          = fockEvol D (-s) * V_off * (fockEvol D s * fockEvol D (-s)) * fockEvol (D + V_res + V_off) s := by
            simp only [Matrix.mul_assoc]
        _ = fockEvol D (-s) * V_off * fockEvol (D + V_res + V_off) s := by rw [hDD, Matrix.mul_one]
    have h2' : V_res * U_full s = fockEvol D (-s) * V_res * fockEvol (D + V_res + V_off) s := by
      dsimp only [U_full]
      rw [← Matrix.mul_assoc, hD_comm_Vr s, Matrix.mul_assoc]
    rw [Matrix.smul_mul, Matrix.add_mul, h1', h2']
    simp only [neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_assoc]
    abel
  -- Define F(s) = U_res(T - s) * (1 + i K(s)) * U_full(s)
  let F : ℝ → Matrix ι ι ℂ := fun s =>
    U_res (T - s) * U_full s + I • (U_res (T - s) * K s * U_full s)
  let V_int : ℝ → Matrix ι ι ℂ := fun s => fockEvol D (-s) * V_off * fockEvol D s
  let F' : ℝ → Matrix ι ι ℂ := fun s =>
    (-(U_res (T - s) * V_res * K s * U_full s)) +
      U_res (T - s) * K s * (V_res + V_int s) * U_full s
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (F' s) s := by
    intro s
    have hu1 := hasDerivAt_fockEvol_sub V_res T s
    have hu2 := hUfull_deriv s
    have hk := hK_deriv s
    have hterm1 := hu1.mul hu2
    have hterm2 := ((hu1.mul hk).mul hu2).const_smul I
    have hsum := hterm1.add hterm2
    convert hsum using 1
    dsimp only [F', V_int, U_res, U_full]
    simp only [Pi.mul_apply, smul_neg, neg_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, smul_add, smul_smul, Complex.I_mul_I,
      one_smul, neg_one_smul, neg_neg, mul_neg, neg_mul, Matrix.mul_assoc]
    abel
  have hUfull_norm : ∀ s : ℝ, ‖U_full s‖ ≤ 1 := by
    intro s
    calc ‖U_full s‖ ≤ ‖fockEvol D (-s)‖ * ‖fockEvol (D + V_res + V_off) s‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_fockEvol_le_one D hD (-s))
          (norm_fockEvol_le_one _ hHfull s) (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hVint_norm : ∀ s : ℝ, ‖V_int s‖ ≤ ‖V_off‖ := by
    intro s
    calc ‖V_int s‖ ≤ ‖fockEvol D (-s) * V_off‖ * ‖fockEvol D s‖ := norm_mul_le _ _
      _ ≤ (‖fockEvol D (-s)‖ * ‖V_off‖) * ‖fockEvol D s‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖V_off‖) * 1 :=
          mul_le_mul (mul_le_mul (norm_fockEvol_le_one D hD (-s)) (le_refl _) (norm_nonneg _) (by norm_num))
            (norm_fockEvol_le_one D hD s) (norm_nonneg _) (by positivity)
      _ = ‖V_off‖ := by ring
  have hF'_bound : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖F' s‖ ≤ B_K * (2 * ‖V_res‖ + ‖V_off‖) := by
    intro s hs
    have h1 : ‖-(U_res (T - s) * V_res * K s * U_full s)‖ ≤ ‖V_res‖ * B_K := by
      rw [norm_neg]
      calc ‖U_res (T - s) * V_res * K s * U_full s‖
          ≤ ‖U_res (T - s)‖ * ‖V_res‖ * ‖K s‖ * ‖U_full s‖ := by
            calc _ ≤ ‖U_res (T - s) * V_res * K s‖ * ‖U_full s‖ := norm_mul_le _ _
              _ ≤ (‖U_res (T - s) * V_res‖ * ‖K s‖) * ‖U_full s‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ ≤ (‖U_res (T - s)‖ * ‖V_res‖ * ‖K s‖) * ‖U_full s‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ 1 * ‖V_res‖ * B_K * 1 := by
            have hUr := norm_fockEvol_le_one V_res hVr (T - s)
            have hKs := hK_bound s hs
            have hUf := hUfull_norm s
            have ha : ‖U_res (T - s)‖ * ‖V_res‖ ≤ 1 * ‖V_res‖ :=
              mul_le_mul_of_nonneg_right hUr (norm_nonneg _)
            have hb : ‖U_res (T - s)‖ * ‖V_res‖ * ‖K s‖ ≤ 1 * ‖V_res‖ * B_K :=
              mul_le_mul ha hKs (norm_nonneg _) (by positivity)
            exact mul_le_mul hb hUf (norm_nonneg _) (by positivity)
        _ = ‖V_res‖ * B_K := by ring
    have h2 : ‖U_res (T - s) * K s * (V_res + V_int s) * U_full s‖ ≤
        B_K * (‖V_res‖ + ‖V_off‖) := by
      calc ‖U_res (T - s) * K s * (V_res + V_int s) * U_full s‖
          ≤ ‖U_res (T - s)‖ * ‖K s‖ * ‖V_res + V_int s‖ * ‖U_full s‖ := by
            calc _ ≤ ‖U_res (T - s) * K s * (V_res + V_int s)‖ * ‖U_full s‖ := norm_mul_le _ _
              _ ≤ (‖U_res (T - s) * K s‖ * ‖V_res + V_int s‖) * ‖U_full s‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ ≤ (‖U_res (T - s)‖ * ‖K s‖ * ‖V_res + V_int s‖) * ‖U_full s‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ 1 * B_K * (‖V_res‖ + ‖V_off‖) * 1 := by
            have hUr := norm_fockEvol_le_one V_res hVr (T - s)
            have hKs := hK_bound s hs
            have hVs : ‖V_res + V_int s‖ ≤ ‖V_res‖ + ‖V_off‖ :=
              le_trans (norm_add_le _ _) (add_le_add (le_refl _) (hVint_norm s))
            have hUf := hUfull_norm s
            have ha : ‖U_res (T - s)‖ * ‖K s‖ ≤ 1 * B_K :=
              mul_le_mul hUr hKs (norm_nonneg _) (by norm_num)
            have hb : ‖U_res (T - s)‖ * ‖K s‖ * ‖V_res + V_int s‖ ≤ 1 * B_K * (‖V_res‖ + ‖V_off‖) :=
              mul_le_mul ha hVs (norm_nonneg _) (by positivity)
            exact mul_le_mul hb hUf (norm_nonneg _) (by positivity)
        _ = B_K * (‖V_res‖ + ‖V_off‖) := by ring
    calc ‖F' s‖ ≤ ‖-(U_res (T - s) * V_res * K s * U_full s)‖ +
            ‖U_res (T - s) * K s * (V_res + V_int s) * U_full s‖ := norm_add_le _ _
      _ ≤ ‖V_res‖ * B_K + B_K * (‖V_res‖ + ‖V_off‖) := add_le_add h1 h2
      _ = B_K * (2 * ‖V_res‖ + ‖V_off‖) := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := F') (s := Set.Icc 0 T) (C := B_K * (2 * ‖V_res‖ + ‖V_off‖))
    (fun s _ => (hF_deriv s).hasDerivWithinAt) hF'_bound
    (convex_Icc 0 T) ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hT), sub_zero] at hmvt
  have hF0 : F 0 = U_res T := by simp [F, hK0, U_full, fockEvol_zero]
  have hFT : F T = U_full T + I • (K T * U_full T) := by simp [F, U_res, fockEvol_zero]
  have hinter : ‖U_full T - U_res T‖ ≤ B_K * (1 + T * (2 * ‖V_res‖ + ‖V_off‖)) := by
    have hsplit : U_full T - U_res T = (F T - F 0) - I • (K T * U_full T) := by
      rw [hFT, hF0]; abel
    rw [hsplit]
    have hKT : ‖I • (K T * U_full T)‖ ≤ B_K := by
      rw [norm_smul, Complex.norm_I, one_mul]
      calc ‖K T * U_full T‖ ≤ ‖K T‖ * ‖U_full T‖ := norm_mul_le _ _
        _ ≤ B_K * 1 := mul_le_mul (hK_bound T ⟨hT, le_refl T⟩) (hUfull_norm T) (norm_nonneg _) hBK
        _ = B_K := mul_one _
    calc ‖(F T - F 0) - I • (K T * U_full T)‖
        ≤ ‖F T - F 0‖ + ‖I • (K T * U_full T)‖ := norm_sub_le _ _
      _ ≤ B_K * (2 * ‖V_res‖ + ‖V_off‖) * T + B_K := add_le_add hmvt hKT
      _ = B_K * (1 + T * (2 * ‖V_res‖ + ‖V_off‖)) := by ring
  -- Undo the `e^{i D T}` interaction picture
  have hundo : fockEvol (D + V_res + V_off) T - fockEvol (D + V_res) T =
      fockEvol D T * (U_full T - U_res T) := by
    rw [Matrix.mul_sub]
    congr 1
    · dsimp only [U_full]
      rw [← Matrix.mul_assoc, ← fockEvol_add, add_neg_cancel, fockEvol_zero, Matrix.one_mul]
    · dsimp only [U_res]
      exact fockEvol_add_commute D V_res hcomm T
  rw [hundo]
  calc ‖fockEvol D T * (U_full T - U_res T)‖
      ≤ ‖fockEvol D T‖ * ‖U_full T - U_res T‖ := norm_mul_le _ _
    _ ≤ 1 * (B_K * (1 + T * (2 * ‖V_res‖ + ‖V_off‖))) :=
        mul_le_mul (norm_fockEvol_le_one D hD T) hinter (norm_nonneg _) (by norm_num)
    _ = B_K * (1 + T * (2 * ‖V_res‖ + ‖V_off‖)) := one_mul _

/-- **Diagonal RWA Bound:**
    If `D = diagonal d` is real-diagonal, `[D, V_res] = 0`, every nonzero entry `(a, b)` of
    `V_off` satisfies `Δω ≤ |d a - d b|` (`0 < Δω`), and every row and column of `V_off` has
    `ℓ¹` norm `≤ R_off`, then
    `‖fockEvol (D + V_res + V_off) T - fockEvol (D + V_res) T‖ ≤ (2 * R_off / Δω) * (1 + T * (2‖V_res‖ + ‖V_off‖))`. -/
theorem rwa_diagonal_off_resonant_bound
    (d : ι → ℝ) (V_res V_off : Matrix ι ι ℂ)
    (hVr : V_res.IsHermitian) (hVo : V_off.IsHermitian)
    (hcomm : Matrix.diagonal (fun a => (d a : ℂ)) * V_res = V_res * Matrix.diagonal (fun a => (d a : ℂ)))
    {Δω R_off T : ℝ} (hΔ : 0 < Δω) (hR : 0 ≤ R_off) (hT : 0 ≤ T)
    (hgap : ∀ a b : ι, V_off a b ≠ 0 → Δω ≤ |d a - d b|)
    (hrow : ∀ a : ι, ∑ b : ι, ‖V_off a b‖ ≤ R_off)
    (hcol : ∀ b : ι, ∑ a : ι, ‖V_off a b‖ ≤ R_off) :
    let D : Matrix ι ι ℂ := Matrix.diagonal (fun a => (d a : ℂ))
    ‖fockEvol (D + V_res + V_off) T - fockEvol (D + V_res) T‖ ≤
      (2 * R_off / Δω) * (1 + T * (2 * ‖V_res‖ + ‖V_off‖)) := by
  intro D
  have hD : D.IsHermitian := by
    show Dᴴ = D
    ext a b; by_cases hab : a = b
    · subst hab; simp [D, Matrix.diagonal, Complex.star_def]
    · simp [D, Matrix.diagonal, hab, Ne.symm hab]
  have hfock_diag : ∀ (s : ℝ), fockEvol D s =
      Matrix.diagonal (fun a => Complex.exp (-I * (s : ℂ) * (d a : ℂ))) := by
    intro s
    unfold fockEvol heat D
    have hsm : (I * (s : ℂ)) • (-Matrix.diagonal (fun a => (d a : ℂ))) =
        Matrix.diagonal (fun a => -I * (s : ℂ) * (d a : ℂ)) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hab]
    rw [hsm, Matrix.exp_diagonal]
    ext a b
    simp [Matrix.diagonal_apply, Complex.exp_eq_exp_ℂ]
  let K : ℝ → Matrix ι ι ℂ := fun s =>
    Matrix.of fun a b =>
      if d a = d b then 0
      else ((Complex.exp (I * ((d a - d b : ℝ) : ℂ) * (s : ℂ)) - 1) /
        (I * ((d a - d b : ℝ) : ℂ))) * V_off a b
  have hK0 : K 0 = 0 := by
    ext a b; by_cases h : d a = d b <;> simp [K, h]
  have hK_deriv : ∀ s : ℝ, HasDerivAt K (fockEvol D (-s) * V_off * fockEvol D s) s := by
    intro s
    have hpi : ∀ a b : ι, HasDerivAt (fun r : ℝ => K r a b) ((fockEvol D (-s) * V_off * fockEvol D s) a b) s := by
      intro a b
      have hentry : (fockEvol D (-s) * V_off * fockEvol D s) a b =
          Complex.exp (I * ((d a - d b : ℝ) : ℂ) * (s : ℂ)) * V_off a b := by
        rw [hfock_diag (-s), hfock_diag s, Matrix.mul_diagonal, Matrix.diagonal_mul]
        have hexp : Complex.exp (-I * ((-s : ℝ) : ℂ) * (d a : ℂ)) *
            Complex.exp (-I * (s : ℂ) * (d b : ℂ)) =
            Complex.exp (I * ((d a - d b : ℝ) : ℂ) * (s : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc Complex.exp (-I * ((-s : ℝ) : ℂ) * (d a : ℂ)) * V_off a b *
              Complex.exp (-I * (s : ℂ) * (d b : ℂ))
            = (Complex.exp (-I * ((-s : ℝ) : ℂ) * (d a : ℂ)) *
              Complex.exp (-I * (s : ℂ) * (d b : ℂ))) * V_off a b := by ring
          _ = Complex.exp (I * ((d a - d b : ℝ) : ℂ) * (s : ℂ)) * V_off a b := by rw [hexp]
      rw [hentry]
      by_cases hdeq : d a = d b
      · have hV0 : V_off a b = 0 := by
          by_contra hne
          have := hgap a b hne
          rw [hdeq, sub_self, abs_zero] at this
          linarith
        simp only [K, Matrix.of_apply, hdeq, ↓reduceIte, hV0, mul_zero]
        exact hasDerivAt_const s (0 : ℂ)
      · simp only [K, Matrix.of_apply, hdeq, ↓reduceIte]
        set ω : ℂ := I * ((d a - d b : ℝ) : ℂ)
        have hω_ne : ω ≠ 0 := by
          refine mul_ne_zero Complex.I_ne_zero ?_
          exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hdeq)
        have h1 : HasDerivAt (fun r : ℝ => Complex.exp (ω * (r : ℂ)))
            (Complex.exp (ω * (s : ℂ)) * ω) s := by
          have ha : HasDerivAt (fun r : ℝ => ω * (r : ℂ)) (ω * 1) s :=
            (Complex.ofRealCLM.hasDerivAt).const_mul ω
          simpa [mul_one] using ha.cexp
        have h2 := ((h1.sub_const 1).div_const ω).mul_const (V_off a b)
        convert h2 using 1
        field_simp [hω_ne]
    have hmat_eq : ∀ M : Matrix ι ι ℂ, M = ∑ a : ι, ∑ b : ι, (M a b) • Matrix.single a b (1 : ℂ) := by
      intro M; ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hK_eq : K = fun r => ∑ a : ι, ∑ b : ι, (K r a b) • Matrix.single a b (1 : ℂ) := by
      funext r; exact hmat_eq (K r)
    rw [hK_eq, hmat_eq (fockEvol D (-s) * V_off * fockEvol D s)]
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
    exact (hpi a b).smul_const (Matrix.single a b (1 : ℂ))
  have hK_entry_bound : ∀ (s : ℝ) (a b : ι), ‖K s a b‖ ≤ (2 / Δω) * ‖V_off a b‖ := by
    intro s a b
    by_cases hV0 : V_off a b = 0
    · simp [K, hV0]
    · have hge := hgap a b hV0
      have hne : d a ≠ d b := by
        intro h; rw [h, sub_self, abs_zero] at hge; linarith
      simp only [K, Matrix.of_apply, hne, ↓reduceIte, norm_mul, norm_div, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, one_mul]
      have hnum : ‖Complex.exp (I * ((d a - d b : ℝ) : ℂ) * (s : ℂ)) - 1‖ ≤ 2 := by
        have heq : I * ((d a - d b : ℝ) : ℂ) * (s : ℂ) = (((d a - d b) * s : ℝ) : ℂ) * I := by
          push_cast; ring
        calc ‖Complex.exp (I * ((d a - d b : ℝ) : ℂ) * (s : ℂ)) - 1‖
            ≤ ‖Complex.exp (I * ((d a - d b : ℝ) : ℂ) * (s : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [heq, Complex.norm_exp_ofReal_mul_I, norm_one]
          _ = 2 := by norm_num
      have hdiv : ‖Complex.exp (I * ((d a - d b : ℝ) : ℂ) * (s : ℂ)) - 1‖ / |d a - d b| ≤ 2 / Δω := by
        calc _ ≤ 2 / |d a - d b| := div_le_div_of_nonneg_right hnum (abs_nonneg _)
          _ ≤ 2 / Δω := div_le_div_of_nonneg_left (by norm_num) hΔ hge
      exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  have hK_bound : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖K s‖ ≤ 2 * R_off / Δω := by
    intro s _
    have hB : 0 ≤ 2 * R_off / Δω := by positivity
    refine le_trans (schur_test_opNorm_le (K s) (R := 2 * R_off / Δω) (C := 2 * R_off / Δω) hB hB ?_ ?_) ?_
    · intro a
      calc ∑ b : ι, ‖K s a b‖ ≤ ∑ b : ι, (2 / Δω) * ‖V_off a b‖ :=
            Finset.sum_le_sum fun b _ => hK_entry_bound s a b
        _ = (2 / Δω) * ∑ b : ι, ‖V_off a b‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / Δω) * R_off := mul_le_mul_of_nonneg_left (hrow a) (by positivity)
        _ = 2 * R_off / Δω := by ring
    · intro b
      calc ∑ a : ι, ‖K s a b‖ ≤ ∑ a : ι, (2 / Δω) * ‖V_off a b‖ :=
            Finset.sum_le_sum fun a _ => hK_entry_bound s a b
        _ = (2 / Δω) * ∑ a : ι, ‖V_off a b‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / Δω) * R_off := mul_le_mul_of_nonneg_left (hcol b) (by positivity)
        _ = 2 * R_off / Δω := by ring
    · rw [Real.sqrt_mul_self hB]
  exact rwa_integration_by_parts_bound D V_res V_off hD hVr hVo hcomm K hK0 hK_deriv hT
    (by positivity) hK_bound

end RWAIntegrationByParts

/-! ### Part B: Exact Jordan–Wigner Fermionic 2-Mode iSWAP -/

section FermionicISwap

variable {N : ℕ}

/-- Jordan–Wigner fermionic number operator `n_p = c_pᴴ * c_p`. -/
def jwNum (p : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (jwAnnihilate p)ᴴ * jwAnnihilate p

/-- Jordan–Wigner 2-mode hopping generator `h_{pq} = c_pᴴ c_q + c_qᴴ c_p`. -/
def jwHop (p q : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (jwAnnihilate p)ᴴ * jwAnnihilate q + (jwAnnihilate q)ᴴ * jwAnnihilate p

/-- Exact resonant 2-mode fermionic iSWAP `s_{pq} = I - h_{pq}² - i h_{pq}`. -/
def jwSwap (p q : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  1 - jwHop p q * jwHop p q - I • jwHop p q

lemma jwNum_eq_diagonal (p : Fin N) :
    jwNum p = Matrix.diagonal (fun cfg : Fin N → Bool => if cfg p = true then (1 : ℂ) else 0) := by
  ext cfg' cfg
  simp only [jwNum, Matrix.mul_apply, Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply,
    Matrix.diagonal]
  by_cases hcfg : cfg p = true
  · rw [Finset.sum_eq_single (Function.update cfg p false)]
    · simp only [hcfg, true_and, ↓reduceIte]
      by_cases heq : cfg' = cfg
      · subst heq; simp [hcfg, star_jwSign, jwSign_sq]
      · have hne : ¬(cfg' p = true ∧ Function.update cfg p false = Function.update cfg' p false) := by
          intro hc; apply heq; funext r
          by_cases hr : r = p
          · subst hr; rw [hc.1, hcfg]
          · have := congrFun hc.2 r; simpa [Function.update_of_ne hr] using this.symm
        simp [heq, hne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases heq : cfg' = cfg
    · subst heq; simp [hcfg]
    · simp [hcfg, heq]

lemma jwSign_update_lt {p q : Fin N} (hlt : p < q) (cfg : Fin N → Bool) (b : Bool) :
    jwSign q (Function.update cfg p b) =
      (if cfg p = b then (1 : ℂ) else -1) * jwSign q cfg := by
  unfold jwSign
  by_cases hcb : cfg p = b
  · have hupd : Function.update cfg p b = cfg := by
      funext r; by_cases hr : r = p <;> simp [hr, hcb]
    rw [hupd, if_pos hcb, one_mul]
  · rw [if_neg hcb]
    have hp_mem : p ∈ Finset.univ.filter (fun r : Fin N => r < q) := by simp [hlt]
    have hcard_diff :
        ((Finset.univ.filter (fun r : Fin N => r < q ∧ Function.update cfg p b r = true)).card : ℤ) -
        ((Finset.univ.filter (fun r : Fin N => r < q ∧ cfg r = true)).card : ℤ) =
        if b = true then 1 else -1 := by
      have hrest :
          Finset.univ.filter (fun r : Fin N => r < q ∧ r ≠ p ∧ Function.update cfg p b r = true) =
          Finset.univ.filter (fun r : Fin N => r < q ∧ r ≠ p ∧ cfg r = true) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hr : r = p <;> simp [hr, Function.update_of_ne]
      cases hb : b <;> cases hc : cfg p
      · exact absurd (hc.trans hb.symm) hcb
      · have h1 : Finset.univ.filter (fun r : Fin N => r < q ∧ Function.update cfg p false r = true) =
            Finset.univ.filter (fun r : Fin N => r < q ∧ r ≠ p ∧ Function.update cfg p false r = true) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hr : r = p <;> simp [hr]
        have h2 : Finset.univ.filter (fun r : Fin N => r < q ∧ cfg r = true) =
            insert p (Finset.univ.filter (fun r : Fin N => r < q ∧ r ≠ p ∧ cfg r = true)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hr : r = p <;> simp [hr, hlt, hc]
        have hp_not : p ∉ Finset.univ.filter (fun r : Fin N => r < q ∧ r ≠ p ∧ cfg r = true) := by simp
        simp only [hb] at hrest
        rw [h1, h2, Finset.card_insert_of_notMem hp_not, hrest]; simp
      · have h1 : Finset.univ.filter (fun r : Fin N => r < q ∧ Function.update cfg p true r = true) =
            insert p (Finset.univ.filter (fun r : Fin N => r < q ∧ r ≠ p ∧ Function.update cfg p true r = true)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hr : r = p <;> simp [hr, hlt]
        have h2 : Finset.univ.filter (fun r : Fin N => r < q ∧ cfg r = true) =
            Finset.univ.filter (fun r : Fin N => r < q ∧ r ≠ p ∧ cfg r = true) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hr : r = p <;> simp [hr, hc]
        have hp_not : p ∉ Finset.univ.filter (fun r : Fin N => r < q ∧ r ≠ p ∧ Function.update cfg p true r = true) := by simp
        simp only [hb] at hrest
        rw [h1, h2, Finset.card_insert_of_notMem hp_not, hrest]; simp
      · exact absurd (hc.trans hb.symm) hcb
    set c1 := (Finset.univ.filter (fun r : Fin N => r < q ∧ Function.update cfg p b r = true)).card
    set c2 := (Finset.univ.filter (fun r : Fin N => r < q ∧ cfg r = true)).card
    cases hb : b
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcard_diff
      have hsucc : c2 = c1 + 1 := by omega
      rw [hsucc, pow_succ]; ring
    · simp only [hb, ↓reduceIte] at hcard_diff
      have hsucc : c1 = c2 + 1 := by omega
      rw [hsucc, pow_succ]; ring

lemma jwSign_update_gt {p q : Fin N} (hgt : q < p) (cfg : Fin N → Bool) (b : Bool) :
    jwSign q (Function.update cfg p b) = jwSign q cfg := by
  unfold jwSign
  congr 2
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hr : r = p
  · subst hr; exact ⟨fun h => absurd h.1 (not_lt_of_gt hgt), fun h => absurd h.1 (not_lt_of_gt hgt)⟩
  · simp [Function.update_of_ne hr]

/-- Canonical anticommutation `c_p c_q + c_q c_p = 0` for all `p, q : Fin N`. -/
theorem jw_fock_anticomm (p q : Fin N) :
    jwAnnihilate p * jwAnnihilate q + jwAnnihilate q * jwAnnihilate p = 0 := by
  ext cfg' cfg
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, jwAnnihilate, Matrix.of_apply]
  by_cases hpq : p = q
  · subst hpq
    have h0 : ∀ k : Fin N → Bool,
        (if k p = true ∧ cfg' = Function.update k p false then jwSign p k else 0) *
        (if cfg p = true ∧ k = Function.update cfg p false then jwSign p cfg else 0) = 0 := by
      intro k
      by_cases h2 : cfg p = true ∧ k = Function.update cfg p false
      · have hkp : k p = false := by rw [h2.2]; simp
        simp [hkp]
      · simp [h2]
    simp [h0]
  · have hterm : ∀ (a b : Fin N), a ≠ b →
        ∑ k : Fin N → Bool,
          (if k a = true ∧ cfg' = Function.update k a false then jwSign a k else 0) *
          (if cfg b = true ∧ k = Function.update cfg b false then jwSign b cfg else 0) =
        if cfg a = true ∧ cfg b = true ∧
            cfg' = Function.update (Function.update cfg b false) a false
        then jwSign a (Function.update cfg b false) * jwSign b cfg else 0 := by
      intro a b hab
      by_cases hcb : cfg b = true
      · rw [Finset.sum_eq_single (Function.update cfg b false)]
        · simp only [hcb, true_and, ↓reduceIte, Function.update_of_ne hab]
          by_cases hca : cfg a = true ∧ cfg' = Function.update (Function.update cfg b false) a false
          · simp [hca]
          · simp [hca]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hcb]
    rw [hterm p q hpq, hterm q p (Ne.symm hpq)]
    have hcomm_upd : Function.update (Function.update cfg q false) p false =
        Function.update (Function.update cfg p false) q false :=
      Function.update_comm (Ne.symm hpq) false false cfg
    by_cases hboth : cfg p = true ∧ cfg q = true ∧
        cfg' = Function.update (Function.update cfg q false) p false
    · have hboth' : cfg q = true ∧ cfg p = true ∧
          cfg' = Function.update (Function.update cfg p false) q false :=
        ⟨hboth.2.1, hboth.1, hboth.2.2.trans hcomm_upd⟩
      rw [if_pos hboth, if_pos hboth']
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · rw [jwSign_update_gt hlt, jwSign_update_lt hlt]
        simp [hboth.1]; ring
      · rw [jwSign_update_lt hgt, jwSign_update_gt hgt]
        simp [hboth.2.1]; ring
    · have hboth' : ¬(cfg q = true ∧ cfg p = true ∧
          cfg' = Function.update (Function.update cfg p false) q false) := by
        intro h; exact hboth ⟨h.2.1, h.1, h.2.2.trans hcomm_upd.symm⟩
      rw [if_neg hboth, if_neg hboth', add_zero]

/-- Canonical anticommutation `c_pᴴ c_q + c_q c_pᴴ = 0` for `p ≠ q`. -/
theorem jw_create_annih_anticomm_ne {p q : Fin N} (hpq : p ≠ q) :
    (jwAnnihilate p)ᴴ * jwAnnihilate q + jwAnnihilate q * (jwAnnihilate p)ᴴ = 0 := by
  ext cfg' cfg
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    jwAnnihilate, Matrix.of_apply]
  have h1 : ∑ k : Fin N → Bool,
      star (if cfg' p = true ∧ k = Function.update cfg' p false then jwSign p cfg' else 0) *
      (if cfg q = true ∧ k = Function.update cfg q false then jwSign q cfg else 0) =
      if cfg p = false ∧ cfg q = true ∧ cfg' = Function.update (Function.update cfg q false) p true
      then jwSign p (Function.update (Function.update cfg q false) p true) * jwSign q cfg else 0 := by
    by_cases hcq : cfg q = true
    · rw [Finset.sum_eq_single (Function.update cfg q false)]
      · simp only [hcq, true_and, ↓reduceIte]
        by_cases hcond : cfg' p = true ∧ Function.update cfg q false = Function.update cfg' p false
        · have hcp : cfg p = false := by
            have := congrFun hcond.2 p
            simpa [Function.update_of_ne hpq] using this
          have hcfg' : cfg' = Function.update (Function.update cfg q false) p true := by
            funext r
            by_cases hr : r = p
            · subst hr; simp [hcond.1]
            · have := congrFun hcond.2 r
              simpa [Function.update_of_ne hr] using this.symm
          rw [if_pos hcond, if_pos ⟨hcp, hcfg'⟩, hcfg', star_jwSign]
        · have hnot : ¬(cfg p = false ∧
              cfg' = Function.update (Function.update cfg q false) p true) := by
            intro hc; apply hcond
            refine ⟨by rw [hc.2]; simp, ?_⟩
            funext r
            by_cases hr : r = p
            · subst hr; simp [Function.update_of_ne hpq, hc.1]
            · rw [hc.2]; simp [Function.update_of_ne hr]
          rw [if_neg hcond, if_neg hnot, star_zero, zero_mul]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hcq]
  have h2 : ∑ k : Fin N → Bool,
      (if k q = true ∧ cfg' = Function.update k q false then jwSign q k else 0) *
      star (if k p = true ∧ cfg = Function.update k p false then jwSign p k else 0) =
      if cfg p = false ∧ cfg q = true ∧ cfg' = Function.update (Function.update cfg q false) p true
      then jwSign q (Function.update cfg p true) * jwSign p (Function.update cfg p true) else 0 := by
    by_cases hcp : cfg p = false
    · rw [Finset.sum_eq_single (Function.update cfg p true)]
      · have hupd_p : Function.update cfg p true p = true := by simp
        have hupd_f : Function.update (Function.update cfg p true) p false = cfg := by
          funext r; by_cases hr : r = p <;> simp [hr, hcp]
        simp only [hupd_p, hupd_f, true_and, ↓reduceIte, Function.update_of_ne (Ne.symm hpq), star_jwSign]
        have hcomm : Function.update (Function.update cfg p true) q false =
            Function.update (Function.update cfg q false) p true :=
          Function.update_comm hpq true false cfg
        by_cases hcond : cfg q = true ∧ cfg' = Function.update (Function.update cfg p true) q false
        · rw [if_pos hcond, if_pos ⟨hcp, hcond.1, hcond.2.trans hcomm⟩]
        · have hnot : ¬(cfg p = false ∧ cfg q = true ∧
              cfg' = Function.update (Function.update cfg q false) p true) := by
            intro hc; exact hcond ⟨hc.2.1, hc.2.2.trans hcomm.symm⟩
          rw [if_neg hcond, if_neg hnot, zero_mul]
      · intro k _ hk
        by_cases hcond : k p = true ∧ cfg = Function.update k p false
        · exfalso; apply hk; funext r
          by_cases hr : r = p
          · subst hr; simp [hcond.1]
          · have := congrFun hcond.2 r; simpa [Function.update_of_ne hr] using this.symm
        · simp [hcond]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hnot : ¬(cfg p = false ∧ cfg q = true ∧
          cfg' = Function.update (Function.update cfg q false) p true) := by
        intro hc; exact hcp hc.1
      rw [if_neg hnot]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hcond : k p = true ∧ cfg = Function.update k p false
      · exfalso; apply hcp; rw [hcond.2]; simp
      · simp [hcond]
  rw [h1, h2]
  by_cases hcond : cfg p = false ∧ cfg q = true ∧
      cfg' = Function.update (Function.update cfg q false) p true
  · rw [if_pos hcond, if_pos hcond]
    have hsp : jwSign p (Function.update (Function.update cfg q false) p true) =
        jwSign p (Function.update cfg q false) := by
      unfold jwSign; congr 2; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hr : r = p
      · subst hr; simp
      · simp [Function.update_of_ne hr]
    have hsp2 : jwSign p (Function.update cfg p true) = jwSign p cfg := by
      unfold jwSign; congr 2; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hr : r = p
      · subst hr; simp
      · simp [Function.update_of_ne hr]
    rw [hsp, hsp2]
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · rw [jwSign_update_gt hlt, jwSign_update_lt hlt]
      simp [hcond.1]; ring
    · rw [jwSign_update_lt hgt, jwSign_update_gt hgt]
      simp [hcond.2.1]; ring
  · rw [if_neg hcond, if_neg hcond, add_zero]

lemma jwHop_isHermitian (p q : Fin N) : (jwHop p q).IsHermitian := by
  show (jwHop p q)ᴴ = jwHop p q
  simp [jwHop, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_comm]

lemma jw_annih_sq_zero (p : Fin N) : jwAnnihilate p * jwAnnihilate p = 0 := by
  have h := jw_fock_anticomm p p
  have h2 : (2 : ℂ) • (jwAnnihilate p * jwAnnihilate p) = 0 := by
    simpa [two_smul] using h
  have hne : (2 : ℂ) ≠ 0 := by norm_num
  simpa [hne] using congrArg (fun M => ((2 : ℂ)⁻¹) • M) h2

lemma jw_create_sq_zero (p : Fin N) : (jwAnnihilate p)ᴴ * (jwAnnihilate p)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (jw_annih_sq_zero p)
  simpa [Matrix.conjTranspose_mul] using h

lemma jwHop_sq {p q : Fin N} (hpq : p ≠ q) :
    jwHop p q * jwHop p q = jwNum p * (1 - jwNum q) + jwNum q * (1 - jwNum p) := by
  have hca_pq : (jwAnnihilate p)ᴴ * jwAnnihilate q = -(jwAnnihilate q * (jwAnnihilate p)ᴴ) :=
    eq_neg_of_add_eq_zero_left (jw_create_annih_anticomm_ne hpq)
  have hca_qp : (jwAnnihilate q)ᴴ * jwAnnihilate p = -(jwAnnihilate p * (jwAnnihilate q)ᴴ) :=
    eq_neg_of_add_eq_zero_left (jw_create_annih_anticomm_ne (Ne.symm hpq))
  have hcar_p : jwAnnihilate p * (jwAnnihilate p)ᴴ = 1 - jwNum p := by
    have := jw_fock_car p; unfold jwNum; exact eq_sub_of_add_eq' this
  have hcar_q : jwAnnihilate q * (jwAnnihilate q)ᴴ = 1 - jwNum q := by
    have := jw_fock_car q; unfold jwNum; exact eq_sub_of_add_eq' this
  have h1 : ((jwAnnihilate p)ᴴ * jwAnnihilate q) * ((jwAnnihilate p)ᴴ * jwAnnihilate q) = 0 := by
    calc (jwAnnihilate p)ᴴ * jwAnnihilate q * ((jwAnnihilate p)ᴴ * jwAnnihilate q)
        = (jwAnnihilate p)ᴴ * (jwAnnihilate q * (jwAnnihilate p)ᴴ) * jwAnnihilate q := by
          simp only [Matrix.mul_assoc]
      _ = (jwAnnihilate p)ᴴ * (-((jwAnnihilate p)ᴴ * jwAnnihilate q)) * jwAnnihilate q := by
          rw [← neg_eq_iff_eq_neg.mpr hca_pq]
      _ = -(((jwAnnihilate p)ᴴ * (jwAnnihilate p)ᴴ) * (jwAnnihilate q * jwAnnihilate q)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [jw_create_sq_zero, Matrix.zero_mul, neg_zero]
  have h2 : ((jwAnnihilate q)ᴴ * jwAnnihilate p) * ((jwAnnihilate q)ᴴ * jwAnnihilate p) = 0 := by
    calc (jwAnnihilate q)ᴴ * jwAnnihilate p * ((jwAnnihilate q)ᴴ * jwAnnihilate p)
        = (jwAnnihilate q)ᴴ * (jwAnnihilate p * (jwAnnihilate q)ᴴ) * jwAnnihilate p := by
          simp only [Matrix.mul_assoc]
      _ = (jwAnnihilate q)ᴴ * (-((jwAnnihilate q)ᴴ * jwAnnihilate p)) * jwAnnihilate p := by
          rw [← neg_eq_iff_eq_neg.mpr hca_qp]
      _ = -(((jwAnnihilate q)ᴴ * (jwAnnihilate q)ᴴ) * (jwAnnihilate p * jwAnnihilate p)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [jw_create_sq_zero, Matrix.zero_mul, neg_zero]
  have h3 : ((jwAnnihilate p)ᴴ * jwAnnihilate q) * ((jwAnnihilate q)ᴴ * jwAnnihilate p) =
      jwNum p * (1 - jwNum q) :=
    car_hop_sq_half (jwAnnihilate p) (jwAnnihilate q)
      (eq_neg_of_add_eq_zero_left (jw_fock_anticomm q p)) hca_qp hcar_q
  have h4 : ((jwAnnihilate q)ᴴ * jwAnnihilate p) * ((jwAnnihilate p)ᴴ * jwAnnihilate q) =
      jwNum q * (1 - jwNum p) :=
    car_hop_sq_half (jwAnnihilate q) (jwAnnihilate p)
      (eq_neg_of_add_eq_zero_left (jw_fock_anticomm p q)) hca_pq hcar_p
  unfold jwHop
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3, h4, zero_add, add_zero]

lemma jwHop_cube {p q : Fin N} (hpq : p ≠ q) :
    jwHop p q * jwHop p q * jwHop p q = jwHop p q := by
  rw [jwHop_sq hpq]
  have hdiag : jwNum p * (1 - jwNum q) + jwNum q * (1 - jwNum p) =
      Matrix.diagonal (fun cfg : Fin N → Bool => if cfg p ≠ cfg q then (1 : ℂ) else 0) := by
    rw [jwNum_eq_diagonal p, jwNum_eq_diagonal q,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      cases hp : a p <;> cases hq : a q <;> simp [Matrix.diagonal, hp, hq]
    · simp [Matrix.diagonal, hab]
  rw [hdiag]
  ext cfg' cfg
  rw [Matrix.diagonal_mul]
  by_cases hne : cfg' p ≠ cfg' q
  · simp [hne]
  · simp only [hne, ↓reduceIte, zero_mul]
    -- Show `jwHop p q cfg' cfg = 0` whenever `cfg' p = cfg' q`
    have hzero_term : ∀ (a b : Fin N), a ≠ b → cfg' a = cfg' b →
        ((jwAnnihilate a)ᴴ * jwAnnihilate b) cfg' cfg = 0 := by
      intro a b hab heq
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : cfg' a = true ∧ k = Function.update cfg' a false
      · by_cases h2 : cfg b = true ∧ k = Function.update cfg b false
        · exfalso
          have hkb : k b = false := by rw [h2.2]; simp
          have hka : k b = cfg' b := by rw [h1.2]; simp [Function.update_of_ne (Ne.symm hab)]
          rw [← heq, h1.1] at hka
          exact Bool.false_ne_true (hkb.symm.trans hka)
        · simp [h2]
      · simp [h1]
    have heq : cfg' p = cfg' q := not_not.mp hne
    simp [jwHop, hzero_term p q hpq heq, hzero_term q p (Ne.symm hpq) heq.symm]

/-- Exact closed-form Rodrigues evolution of a 2-mode fermionic hopping generator:
    `e^{-i t V h_{pq}} = I + (cos(Vt) - 1) h_{pq}² - i sin(Vt) h_{pq}`. -/
theorem fockEvol_jwHop {p q : Fin N} (hpq : p ≠ q) (V t : ℝ) :
    fockEvol ((V : ℂ) • jwHop p q) t =
      1 + ((Real.cos (V * t) - 1 : ℝ) : ℂ) • (jwHop p q * jwHop p q) -
        (I * (Real.sin (V * t) : ℂ)) • jwHop p q := by
  set h := jwHop p q
  have h3 : h * h * h = h := jwHop_cube hpq
  let R : ℝ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun s =>
    1 + ((Real.cos (V * s) - 1 : ℝ) : ℂ) • (h * h) - (I * (Real.sin (V * s) : ℂ)) • h
  let G : ℝ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun s =>
    fockEvol ((V : ℂ) • h) (-s) * R s
  have hR_deriv : ∀ s : ℝ, HasDerivAt R (((-I * (V : ℂ)) • h) * R s) s := by
    intro s
    have hcos : HasDerivAt (fun r : ℝ => ((Real.cos (V * r) - 1 : ℝ) : ℂ))
        (((-Real.sin (V * s) * V : ℝ) : ℂ)) s := by
      have h1 : HasDerivAt (fun r : ℝ => Real.cos (V * r) - 1) (-Real.sin (V * s) * V) s := by
        simpa [mul_one] using (((hasDerivAt_id s).const_mul V).cos).sub_const 1
      exact h1.ofReal_comp
    have hsin : HasDerivAt (fun r : ℝ => I * (Real.sin (V * r) : ℂ))
        (I * ((Real.cos (V * s) * V : ℝ) : ℂ)) s := by
      have h1 : HasDerivAt (fun r : ℝ => Real.sin (V * r)) (Real.cos (V * s) * V) s := by
        simpa [mul_one] using ((hasDerivAt_id s).const_mul V).sin
      exact h1.ofReal_comp.const_mul I
    have htot := ((hasDerivAt_const s (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)).add
      (hcos.smul_const (h * h))).sub (hsin.smul_const h)
    convert htot using 1
    dsimp only [R]
    rw [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, h3]
    simp only [smul_add, smul_sub, smul_smul, zero_add]
    have hI2 : (-I * (V : ℂ)) * (I * (Real.sin (V * s) : ℂ)) = ((Real.sin (V * s) * V : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]; linear_combination -((Real.sin (V * s) : ℂ) * (V : ℂ)) * Complex.I_mul_I
    have hcoeff1 : (-I * (V : ℂ)) + ((-I * (V : ℂ)) * ((Real.cos (V * s) - 1 : ℝ) : ℂ)) =
        -(I * ((Real.cos (V * s) * V : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]; ring
    have hcoeff2 : -((-I * (V : ℂ)) * (I * (Real.sin (V * s) : ℂ))) =
        ((-Real.sin (V * s) * V : ℝ) : ℂ) := by
      rw [hI2, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg]; ring
    rw [← add_smul, hcoeff1, sub_eq_add_neg, ← neg_smul, hcoeff2, sub_eq_add_neg, neg_smul, add_comm]
  have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have h1 := hasDerivAt_fockEvol_neg ((V : ℂ) • h) s
    have h2 := hR_deriv s
    have hmul := h1.mul h2
    convert hmul using 1
    simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hc : I * (V : ℂ) + (-I * (V : ℂ)) = 0 := by ring
    rw [← add_smul, hc, zero_smul]
  have hconst : G t = G 0 := is_const_of_deriv_eq_zero (fun s => (hG_deriv s).differentiableAt)
    (fun s => (hG_deriv s).deriv) t 0
  have hG0 : G 0 = 1 := by simp [G, R, fockEvol_zero]
  rw [hG0] at hconst
  calc fockEvol ((V : ℂ) • h) t = fockEvol ((V : ℂ) • h) t * G t := by rw [hconst, Matrix.mul_one]
    _ = (fockEvol ((V : ℂ) • h) t * fockEvol ((V : ℂ) • h) (-t)) * R t := by
        dsimp only [G]; rw [Matrix.mul_assoc]
    _ = R t := by rw [← fockEvol_add, add_neg_cancel, fockEvol_zero, Matrix.one_mul]

/-- At `t = π / (2 V)`, the 2-mode hopping evolution equals `jwSwap p q`. -/
theorem fockEvol_jwHop_pi_div_two {p q : Fin N} (hpq : p ≠ q) {V : ℝ} (hV : 0 < V) :
    fockEvol ((V : ℂ) • jwHop p q) (Real.pi / (2 * V)) = jwSwap p q := by
  rw [fockEvol_jwHop hpq V (Real.pi / (2 * V))]
  have hVt : V * (Real.pi / (2 * V)) = Real.pi / 2 := by
    have hne : V ≠ 0 := ne_of_gt hV
    field_simp [hne]
  rw [hVt, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [jwSwap, sub_eq_add_neg]

/-- Exact pair-parity square: `(jwSwap p q)² = diag((-1)^{n_p + n_q})`. -/
theorem jwSwap_sq {p q : Fin N} (hpq : p ≠ q) :
    jwSwap p q * jwSwap p q =
      Matrix.diagonal (fun cfg : Fin N → Bool => if cfg p = cfg q then (1 : ℂ) else -1) := by
  set h := jwHop p q
  have h3 : h * h * h = h := jwHop_cube hpq
  have hsq : jwSwap p q * jwSwap p q = 1 - (2 : ℂ) • (h * h) := swap_poly_sq h h3
  rw [hsq, jwHop_sq hpq, jwNum_eq_diagonal p, jwNum_eq_diagonal q,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    cases hp : a p <;> cases hq : a q <;> simp [Matrix.diagonal, hp, hq] <;> ring
  · simp [Matrix.diagonal, hab]

/-- Exact CAR commutator `[h_{pq}, c_p] = -c_q` for `p ≠ q`. -/
lemma jwHop_comm_annihilate_left {p q : Fin N} (hpq : p ≠ q) :
    jwHop p q * jwAnnihilate p - jwAnnihilate p * jwHop p q = -jwAnnihilate q := by
  have h1 : (jwAnnihilate q)ᴴ * jwAnnihilate p * jwAnnihilate p = 0 := by
    rw [Matrix.mul_assoc, jw_annih_sq_zero, Matrix.mul_zero]
  have h2 : jwAnnihilate p * ((jwAnnihilate q)ᴴ * jwAnnihilate p) = 0 := by
    have hca : jwAnnihilate p * (jwAnnihilate q)ᴴ = -((jwAnnihilate q)ᴴ * jwAnnihilate p) :=
      eq_neg_of_add_eq_zero_right (jw_create_annih_anticomm_ne (Ne.symm hpq))
    rw [← Matrix.mul_assoc, hca, Matrix.neg_mul, Matrix.mul_assoc, jw_annih_sq_zero, Matrix.mul_zero, neg_zero]
  have h3 : (jwAnnihilate p)ᴴ * jwAnnihilate q * jwAnnihilate p =
      -((jwAnnihilate p)ᴴ * jwAnnihilate p) * jwAnnihilate q := by
    have ha : jwAnnihilate q * jwAnnihilate p = -(jwAnnihilate p * jwAnnihilate q) :=
      eq_neg_of_add_eq_zero_left (jw_fock_anticomm q p)
    rw [Matrix.mul_assoc, ha, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.neg_mul]
  unfold jwHop
  rw [Matrix.add_mul, Matrix.mul_add, h1, h2, add_zero, add_zero, h3, ← Matrix.mul_assoc]
  calc -((jwAnnihilate p)ᴴ * jwAnnihilate p) * jwAnnihilate q -
        jwAnnihilate p * (jwAnnihilate p)ᴴ * jwAnnihilate q
      = -(((jwAnnihilate p)ᴴ * jwAnnihilate p + jwAnnihilate p * (jwAnnihilate p)ᴴ) * jwAnnihilate q) := by
        rw [Matrix.add_mul, Matrix.neg_mul]; abel
    _ = -jwAnnihilate q := by rw [jw_fock_car p, Matrix.one_mul]

lemma jwHop_comm_annihilate_right {p q : Fin N} (hpq : p ≠ q) :
    jwHop p q * jwAnnihilate q - jwAnnihilate q * jwHop p q = -jwAnnihilate p := by
  have hsym : jwHop p q = jwHop q p := by unfold jwHop; rw [add_comm]
  rw [hsym]
  exact jwHop_comm_annihilate_left (Ne.symm hpq)

lemma jwHop_comm_annihilate_other {p q r : Fin N} (hpr : r ≠ p) (hqr : r ≠ q) :
    jwHop p q * jwAnnihilate r = jwAnnihilate r * jwHop p q := by
  have hterm : ∀ (a b : Fin N), r ≠ a → r ≠ b →
      ((jwAnnihilate a)ᴴ * jwAnnihilate b) * jwAnnihilate r =
      jwAnnihilate r * ((jwAnnihilate a)ᴴ * jwAnnihilate b) := by
    intro a b hra hrb
    have h1 : jwAnnihilate b * jwAnnihilate r = -(jwAnnihilate r * jwAnnihilate b) :=
      eq_neg_of_add_eq_zero_left (jw_fock_anticomm b r)
    have h2 : (jwAnnihilate a)ᴴ * jwAnnihilate r = -(jwAnnihilate r * (jwAnnihilate a)ᴴ) :=
      eq_neg_of_add_eq_zero_left (jw_create_annih_anticomm_ne (Ne.symm hra))
    calc (jwAnnihilate a)ᴴ * jwAnnihilate b * jwAnnihilate r
        = (jwAnnihilate a)ᴴ * (jwAnnihilate b * jwAnnihilate r) := by rw [Matrix.mul_assoc]
      _ = -((jwAnnihilate a)ᴴ * jwAnnihilate r * jwAnnihilate b) := by
          rw [h1, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(-(jwAnnihilate r * (jwAnnihilate a)ᴴ) * jwAnnihilate b) := by rw [h2]
      _ = jwAnnihilate r * ((jwAnnihilate a)ᴴ * jwAnnihilate b) := by
          simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  unfold jwHop
  rw [Matrix.add_mul, Matrix.mul_add, hterm p q hpr hqr, hterm q p hqr hpr]

/-- Exact CAR conjugation by `jwSwap`: `s_{pq}ᴴ c_p s_{pq} = -i c_q`. -/
theorem jwSwap_conj_annihilate_left {p q : Fin N} (hpq : p ≠ q) :
    (jwSwap p q)ᴴ * jwAnnihilate p * jwSwap p q = (-I) • jwAnnihilate q := by
  set h := jwHop p q
  have hherm : h.IsHermitian := jwHop_isHermitian p q
  let F : ℝ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun t =>
    fockEvol h (-t) * jwAnnihilate p * fockEvol h t -
      ((Real.cos t : ℂ) • jwAnnihilate p - (I * (Real.sin t : ℂ)) • jwAnnihilate q)
  let G : ℝ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun t =>
    fockEvol h (-t) * jwAnnihilate q * fockEvol h t -
      ((Real.cos t : ℂ) • jwAnnihilate q - (I * (Real.sin t : ℂ)) • jwAnnihilate p)
  -- Easier: differentiate the direct ansatz `fockEvol h t * (cos t c_p - i sin t c_q) * fockEvol h (-t)`!
  let A : ℝ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun t =>
    fockEvol h t * ((Real.cos t : ℂ) • jwAnnihilate p - (I * (Real.sin t : ℂ)) • jwAnnihilate q) *
      fockEvol h (-t)
  have hA_deriv : ∀ t : ℝ, HasDerivAt A 0 t := by
    intro t
    have h1 := hasDerivAt_fockEvol_pos h t
    have h2 := hasDerivAt_fockEvol_neg h t
    have hcos : HasDerivAt (fun r : ℝ => (Real.cos r : ℂ)) (-(Real.sin t : ℂ)) t := by
      simpa using (Real.hasDerivAt_cos t).ofReal_comp
    have hsin : HasDerivAt (fun r : ℝ => I * (Real.sin r : ℂ)) (I * (Real.cos t : ℂ)) t :=
      ((Real.hasDerivAt_sin t).ofReal_comp).const_mul I
    have hmid := (hcos.smul_const (jwAnnihilate p)).sub (hsin.smul_const (jwAnnihilate q))
    have htot := (h1.mul hmid).mul h2
    convert htot using 1
    set M := (Real.cos t : ℂ) • jwAnnihilate p - (I * (Real.sin t : ℂ)) • jwAnnihilate q
    have hcomm_M : h * M - M * h =
        -(Real.cos t : ℂ) • jwAnnihilate q + (I * (Real.sin t : ℂ)) • jwAnnihilate p := by
      dsimp only [M]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mul]
      have hp' := jwHop_comm_annihilate_left hpq
      have hq' := jwHop_comm_annihilate_right hpq
      have hsub1 : (Real.cos t : ℂ) • (h * jwAnnihilate p) - (Real.cos t : ℂ) • (jwAnnihilate p * h) =
          -(Real.cos t : ℂ) • jwAnnihilate q := by
        rw [← smul_sub, hp', smul_neg, neg_smul]
      have hsub2 : (I * (Real.sin t : ℂ)) • (h * jwAnnihilate q) -
          (I * (Real.sin t : ℂ)) • (jwAnnihilate q * h) =
          -(I * (Real.sin t : ℂ)) • jwAnnihilate p := by
        rw [← smul_sub, hq', smul_neg, neg_smul]
      calc (Real.cos t : ℂ) • (h * jwAnnihilate p) - (I * (Real.sin t : ℂ)) • (h * jwAnnihilate q) -
            ((Real.cos t : ℂ) • (jwAnnihilate p * h) - (I * (Real.sin t : ℂ)) • (jwAnnihilate q * h))
          = ((Real.cos t : ℂ) • (h * jwAnnihilate p) - (Real.cos t : ℂ) • (jwAnnihilate p * h)) -
            ((I * (Real.sin t : ℂ)) • (h * jwAnnihilate q) - (I * (Real.sin t : ℂ)) • (jwAnnihilate q * h)) := by abel
        _ = -(Real.cos t : ℂ) • jwAnnihilate q + (I * (Real.sin t : ℂ)) • jwAnnihilate p := by
            rw [hsub1, hsub2, neg_smul, neg_smul, sub_neg_eq_add]
    have hf_comm : ((-I) • h) * fockEvol h t = fockEvol h t * ((-I) • h) := by
      unfold fockEvol heat
      have hc : ((I * (t : ℂ)) • (-h)) * ((-I) • h) = ((-I) • h) * ((I * (t : ℂ)) • (-h)) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
          smul_neg, neg_smul, smul_smul]
        congr 1; congr 1; ring
      exact (commute_exp_left hc).symm
    have hbracket : ((-I) • (h * M - M * h)) +
        ((-(Real.sin t : ℂ)) • jwAnnihilate p - (I * (Real.cos t : ℂ)) • jwAnnihilate q) = 0 := by
      rw [hcomm_M, smul_add, smul_smul, smul_smul]
      have hI2 : (-I) * (I * (Real.sin t : ℂ)) = (Real.sin t : ℂ) := by
        linear_combination -(Real.sin t : ℂ) * Complex.I_mul_I
      have hI1 : (-I) * (-(Real.cos t : ℂ)) = I * (Real.cos t : ℂ) := by ring
      rw [hI2, hI1, neg_smul]; abel
    have hfactor : ((-I) • h * fockEvol h t * M +
        fockEvol h t * ((-(Real.sin t : ℂ)) • jwAnnihilate p - (I * (Real.cos t : ℂ)) • jwAnnihilate q)) *
        fockEvol h (-t) + fockEvol h t * M * (fockEvol h (-t) * (I • h)) =
        fockEvol h t * (((-I) • (h * M - M * h)) +
          ((-(Real.sin t : ℂ)) • jwAnnihilate p - (I * (Real.cos t : ℂ)) • jwAnnihilate q)) *
          fockEvol h (-t) := by
      have hf2 : fockEvol h (-t) * (I • h) = (I • h) * fockEvol h (-t) := by
        unfold fockEvol heat
        have hc : ((I * ((-t : ℝ) : ℂ)) • (-h)) * (I • h) = (I • h) * ((I * ((-t : ℝ) : ℂ)) • (-h)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
            smul_neg, neg_smul, smul_smul]
          congr 1; congr 1; ring
        exact commute_exp_left hc
      exact heisenberg_deriv_factor (fockEvol h t) (fockEvol h (-t)) h M _ hf_comm hf2
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    rw [hfactor, hbracket, Matrix.mul_zero, Matrix.zero_mul]
  have hconst := is_const_of_deriv_eq_zero (fun t => (hA_deriv t).differentiableAt)
    (fun t => (hA_deriv t).deriv) (Real.pi / 2) 0
  have hA0 : A 0 = jwAnnihilate p := by simp [A, fockEvol_zero]
  rw [hA0] at hconst
  have hS : jwSwap p q = fockEvol h (Real.pi / 2) := by
    simpa [one_smul, mul_one] using (fockEvol_jwHop_pi_div_two hpq (V := 1) (by norm_num)).symm
  have hS_adj : (jwSwap p q)ᴴ = fockEvol h (-(Real.pi / 2)) := by
    rw [hS, fockEvol_conjTranspose h hherm]
  rw [hS_adj, hS]
  have hApi : A (Real.pi / 2) =
      fockEvol h (Real.pi / 2) * ((-I) • jwAnnihilate q) * fockEvol h (-(Real.pi / 2)) := by
    simp [A, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hApi] at hconst
  calc fockEvol h (-(Real.pi / 2)) * jwAnnihilate p * fockEvol h (Real.pi / 2)
      = fockEvol h (-(Real.pi / 2)) *
          (fockEvol h (Real.pi / 2) * ((-I) • jwAnnihilate q) * fockEvol h (-(Real.pi / 2))) *
          fockEvol h (Real.pi / 2) := by rw [← hconst]
    _ = (fockEvol h (-(Real.pi / 2)) * fockEvol h (Real.pi / 2)) * ((-I) • jwAnnihilate q) *
          (fockEvol h (-(Real.pi / 2)) * fockEvol h (Real.pi / 2)) := by
        simp only [Matrix.mul_assoc]
    _ = (-I) • jwAnnihilate q := by
        rw [← fockEvol_add, neg_add_cancel, fockEvol_zero, Matrix.one_mul, Matrix.mul_one]

theorem jwSwap_conj_annihilate_right {p q : Fin N} (hpq : p ≠ q) :
    (jwSwap p q)ᴴ * jwAnnihilate q * jwSwap p q = (-I) • jwAnnihilate p := by
  have hsym : jwSwap p q = jwSwap q p := by
    unfold jwSwap jwHop; rw [add_comm]
  rw [hsym]
  exact jwSwap_conj_annihilate_left (Ne.symm hpq)

theorem jwSwap_conj_annihilate_other {p q r : Fin N} (hpq : p ≠ q) (hpr : r ≠ p) (hqr : r ≠ q) :
    (jwSwap p q)ᴴ * jwAnnihilate r * jwSwap p q = jwAnnihilate r := by
  have hcomm : jwHop p q * jwAnnihilate r = jwAnnihilate r * jwHop p q :=
    jwHop_comm_annihilate_other hpr hqr
  have hcomm_sq : (jwHop p q * jwHop p q) * jwAnnihilate r =
      jwAnnihilate r * (jwHop p q * jwHop p q) := by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have hcomm_S : jwSwap p q * jwAnnihilate r = jwAnnihilate r * jwSwap p q := by
    unfold jwSwap
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hcomm, hcomm_sq]
  have hS_unit : (jwSwap p q)ᴴ * jwSwap p q = 1 := by
    have hS : jwSwap p q = fockEvol (jwHop p q) (Real.pi / 2) := by
      simpa [one_smul, mul_one] using (fockEvol_jwHop_pi_div_two hpq (V := 1) (by norm_num)).symm
    rw [hS]; exact fockEvol_unitary_left _ (jwHop_isHermitian p q) _
  rw [Matrix.mul_assoc, ← hcomm_S, ← Matrix.mul_assoc, hS_unit, Matrix.one_mul]

lemma jwSwap_conj_create_left {p q : Fin N} (hpq : p ≠ q) :
    (jwSwap p q)ᴴ * (jwAnnihilate p)ᴴ * jwSwap p q = I • (jwAnnihilate q)ᴴ := by
  have h := congrArg Matrix.conjTranspose (jwSwap_conj_annihilate_left hpq)
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.mul_assoc] using h

end FermionicISwap

/-! ### Part C: Explicit `4 + 2n` Fermionic Bus + Bath Impurity Model -/

section BusBathResonantSwap

/-- Bus mode index `α ∈ {0, 1}` (2 bus qubits), `s ∈ {0, 1}` (`a`/`b` pair) inside `Fin (4 + 2 * n)`. -/
def busMode (n : ℕ) (α s : Fin 2) : Fin (4 + 2 * n) :=
  ⟨2 * α.1 + s.1, by omega⟩

/-- Bath mode index `j ∈ Fin n` (`n` bath qubits), `s ∈ {0, 1}` (`a`/`b` pair) inside `Fin (4 + 2 * n)`. -/
def bathMode (n : ℕ) (j : Fin n) (s : Fin 2) : Fin (4 + 2 * n) :=
  ⟨4 + 2 * j.1 + s.1, by omega⟩

lemma busMode_ne_bathMode (n : ℕ) (α s : Fin 2) (j : Fin n) (s' : Fin 2) :
    busMode n α s ≠ bathMode n j s' := by
  intro h
  have := congrArg Fin.val h
  dsimp only [busMode, bathMode] at this
  omega

/-- Strictly quadratic diagonal bath Hamiltonian `H_bath = ∑_{j, s} (j+1) Δω n_{c_{j,s}}`. -/
def H_bath (n : ℕ) (Δω : ℝ) : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  ∑ j : Fin n, ∑ s : Fin 2, (((j.1 + 1 : ℕ) : ℝ) * Δω : ℂ) • jwNum (bathMode n j s)

/-- Strictly quadratic bus-to-bath hybridization `H_hyb = V ∑_{α, j, s} (b_{α s}† c_{j,s} + h.c.)`. -/
def H_hyb (n : ℕ) (V : ℝ) : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  ∑ α : Fin 2, ∑ j : Fin n, ∑ s : Fin 2, (V : ℂ) • jwHop (busMode n α s) (bathMode n j s)

/-- Strictly quadratic bus-local tuning Hamiltonian for bath targets `j : Fin 2 → Fin n`. -/
def H_tune (n : ℕ) (Δω : ℝ) (j : Fin 2 → Fin n) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  ∑ α : Fin 2, ∑ s : Fin 2, ((((j α).1 + 1 : ℕ) : ℝ) * Δω : ℂ) • jwNum (busMode n α s)

/-- Resonant 4-pair hopping part of `H_hyb` for targets `j : Fin 2 → Fin n`. -/
def H_res (n : ℕ) (V : ℝ) (j : Fin 2 → Fin n) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  ∑ α : Fin 2, ∑ s : Fin 2, (V : ℂ) • jwHop (busMode n α s) (bathMode n (j α) s)

/-- Off-resonant part of `H_hyb` for targets `j : Fin 2 → Fin n`. -/
def H_off (n : ℕ) (V : ℝ) (j : Fin 2 → Fin n) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  ∑ α : Fin 2, ∑ k : Fin n, ∑ s : Fin 2,
    if k = j α then 0 else (V : ℂ) • jwHop (busMode n α s) (bathMode n k s)

/-- Empty-bus projector `P_{bus=0} = |0000⟩⟨0000|_{bus} ⊗ I_{bath}` (strictly impurity-local). -/
def P_bus0 (n : ℕ) : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  Matrix.diagonal (fun cfg => if ∀ α s : Fin 2, cfg (busMode n α s) = false then (1 : ℂ) else 0)

/-- Fermionic Majorana operators `γ₁, γ₂` on mode `m : Fin N`. -/
def jwGamma1 {N : ℕ} (m : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  jwAnnihilate m + (jwAnnihilate m)ᴴ

def jwGamma2 {N : ℕ} (m : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  I • ((jwAnnihilate m)ᴴ - jwAnnihilate m)

/-- Parity-even bath Pauli triple `(X̃, Ỹ, Z̃)` on mode pair `(m_a, m_b)` (matches Sec. 7.1). -/
def jwPauliX {N : ℕ} (m_a m_b : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  I • (jwGamma2 m_a * jwGamma1 m_b)

def jwPauliY {N : ℕ} (m_a m_b : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  I • (jwGamma1 m_b * jwGamma1 m_a)

def jwPauliZ {N : ℕ} (m_a : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  1 - (2 : ℂ) • jwNum m_a

/-- Bus-frame parity-even Pauli triple `(X̃^{bus}, Ỹ^{bus}, Z̃^{bus})` mapped by `busBathSwap`
    identically onto `(X̃, Ỹ, Z̃)` with zero sign flips. -/
def jwBusPauliX {N : ℕ} (m_a m_b : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (-I) • (jwGamma1 m_a * jwGamma2 m_b)

def jwBusPauliY {N : ℕ} (m_a m_b : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  I • (jwGamma2 m_b * jwGamma2 m_a)

def jwBusPauliZ {N : ℕ} (m_a : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  1 - (2 : ℂ) • jwNum m_a

/-- Exact 4-mode resonant bus-to-bath swap unitary `S_r` for distinct targets `j 0 ≠ j 1`. -/
def busBathSwap (n : ℕ) (j : Fin 2 → Fin n) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  jwSwap (busMode n 0 0) (bathMode n (j 0) 0) *
  jwSwap (busMode n 0 1) (bathMode n (j 0) 1) *
  jwSwap (busMode n 1 0) (bathMode n (j 1) 0) *
  jwSwap (busMode n 1 1) (bathMode n (j 1) 1)

lemma H_hyb_eq_res_add_off (n : ℕ) (V : ℝ) (j : Fin 2 → Fin n) :
    H_hyb n V = H_res n V j + H_off n V j := by
  unfold H_hyb H_res H_off
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsplit : ∑ k : Fin n, (V : ℂ) • jwHop (busMode n α s) (bathMode n k s) =
      (V : ℂ) • jwHop (busMode n α s) (bathMode n (j α) s) +
      ∑ k : Fin n, if k = j α then 0 else (V : ℂ) • jwHop (busMode n α s) (bathMode n k s) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j α))]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j α)), if_pos rfl, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_neg (Finset.ne_of_mem_erase hk)]
  exact hsplit

lemma H_bath_isHermitian (n : ℕ) (Δω : ℝ) : (H_bath n Δω).IsHermitian := by
  show (H_bath n Δω)ᴴ = H_bath n Δω
  simp only [H_bath, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, jwNum_eq_diagonal,
    Matrix.diagonal_conjTranspose]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  congr 1
  · simp [Complex.star_def]
  · ext a b; by_cases hab : a = b <;> simp [Matrix.diagonal, hab]

lemma H_hyb_isHermitian (n : ℕ) (V : ℝ) : (H_hyb n V).IsHermitian := by
  show (H_hyb n V)ᴴ = H_hyb n V
  simp only [H_hyb, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.star_def, Complex.conj_ofReal, (jwHop_isHermitian _ _).eq]

lemma H_tune_isHermitian (n : ℕ) (Δω : ℝ) (j : Fin 2 → Fin n) : (H_tune n Δω j).IsHermitian := by
  show (H_tune n Δω j)ᴴ = H_tune n Δω j
  simp only [H_tune, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, jwNum_eq_diagonal,
    Matrix.diagonal_conjTranspose]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun s _ => ?_
  congr 1
  · simp [Complex.star_def]
  · ext a b; by_cases hab : a = b <;> simp [Matrix.diagonal, hab]

lemma H_res_isHermitian (n : ℕ) (V : ℝ) (j : Fin 2 → Fin n) : (H_res n V j).IsHermitian := by
  show (H_res n V j)ᴴ = H_res n V j
  simp only [H_res, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.star_def, Complex.conj_ofReal, (jwHop_isHermitian _ _).eq]

lemma H_off_isHermitian (n : ℕ) (V : ℝ) (j : Fin 2 → Fin n) : (H_off n V j).IsHermitian := by
  have h : H_off n V j = H_hyb n V - H_res n V j :=
    eq_sub_of_add_eq' (H_hyb_eq_res_add_off n V j).symm
  rw [h]; exact (H_hyb_isHermitian n V).sub (H_res_isHermitian n V j)

private lemma row_col_l1_jwHop {N : ℕ} (p q : Fin N) :
    (∀ a, ∑ b, ‖jwHop p q a b‖ ≤ 2) ∧ (∀ b, ∑ a, ‖jwHop p q a b‖ ≤ 2) := by
  have hmul_row : ∀ (x y : Fin N) (a : Fin N → Bool),
      ∑ b, ‖((jwAnnihilate x)ᴴ * jwAnnihilate y) a b‖ ≤ 1 := by
    intro x y a
    have ⟨hr1, _⟩ := jw_create_row_col_l1 x
    have ⟨hr2, _⟩ := jw_annihilate_row_col_l1 y
    calc ∑ b, ‖((jwAnnihilate x)ᴴ * jwAnnihilate y) a b‖
        ≤ ∑ b, ∑ k, ‖(jwAnnihilate x)ᴴ a k‖ * ‖jwAnnihilate y k b‖ := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [Matrix.mul_apply]
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => le_of_eq (norm_mul _ _))
      _ = ∑ k, ‖(jwAnnihilate x)ᴴ a k‖ * ∑ b, ‖jwAnnihilate y k b‖ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ k, ‖(jwAnnihilate x)ᴴ a k‖ * 1 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hr2 k) (norm_nonneg _)
      _ = ∑ k, ‖(jwAnnihilate x)ᴴ a k‖ := by simp
      _ ≤ 1 := hr1 a
  have hmul_col : ∀ (x y : Fin N) (b : Fin N → Bool),
      ∑ a, ‖((jwAnnihilate x)ᴴ * jwAnnihilate y) a b‖ ≤ 1 := by
    intro x y b
    have ⟨_, hc1⟩ := jw_create_row_col_l1 x
    have ⟨_, hc2⟩ := jw_annihilate_row_col_l1 y
    calc ∑ a, ‖((jwAnnihilate x)ᴴ * jwAnnihilate y) a b‖
        ≤ ∑ a, ∑ k, ‖(jwAnnihilate x)ᴴ a k‖ * ‖jwAnnihilate y k b‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Matrix.mul_apply]
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => le_of_eq (norm_mul _ _))
      _ = ∑ k, (∑ a, ‖(jwAnnihilate x)ᴴ a k‖) * ‖jwAnnihilate y k b‖ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ k, 1 * ‖jwAnnihilate y k b‖ :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hc1 k) (norm_nonneg _)
      _ = ∑ k, ‖jwAnnihilate y k b‖ := by simp
      _ ≤ 1 := hc2 b
  constructor
  · intro a
    calc ∑ b, ‖jwHop p q a b‖
        ≤ ∑ b, (‖((jwAnnihilate p)ᴴ * jwAnnihilate q) a b‖ + ‖((jwAnnihilate q)ᴴ * jwAnnihilate p) a b‖) :=
          Finset.sum_le_sum fun b _ => norm_add_le _ _
      _ = (∑ b, ‖((jwAnnihilate p)ᴴ * jwAnnihilate q) a b‖) +
          (∑ b, ‖((jwAnnihilate q)ᴴ * jwAnnihilate p) a b‖) := Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add (hmul_row p q a) (hmul_row q p a)
      _ = 2 := by norm_num
  · intro b
    calc ∑ a, ‖jwHop p q a b‖
        ≤ ∑ a, (‖((jwAnnihilate p)ᴴ * jwAnnihilate q) a b‖ + ‖((jwAnnihilate q)ᴴ * jwAnnihilate p) a b‖) :=
          Finset.sum_le_sum fun a _ => norm_add_le _ _
      _ = (∑ a, ‖((jwAnnihilate p)ᴴ * jwAnnihilate q) a b‖) +
          (∑ a, ‖((jwAnnihilate q)ᴴ * jwAnnihilate p) a b‖) := Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add (hmul_col p q b) (hmul_col q p b)
      _ = 2 := by norm_num

/-- **Resonant-Swap Rotating-Wave Error Bound on the Full `4 + 2n` Fermionic Fock Space:**
    For `H_swap = H_tune + H_hyb + H_bath` at `τ = π / (2 V)`, the off-resonant hopping error
    is unconditionally bounded by `(16 n V / Δω) * (1 + π * (8 + 4 n))`, polynomial in `n`
    and vanishing as `Δω → ∞` with zero Schrieffer–Wolff assumptions. -/
theorem resonant_swap_rwa_bound (n : ℕ) (V Δω : ℝ) (hV : 0 < V) (hΔ : 0 < Δω)
    (j : Fin 2 → Fin n) :
    let τ := Real.pi / (2 * V)
    ‖fockEvol (H_tune n Δω j + H_hyb n V + H_bath n Δω) τ -
      fockEvol (H_tune n Δω j + H_res n V j + H_bath n Δω) τ‖ ≤
      (16 * (n : ℝ) * V / Δω) * (1 + Real.pi * (8 + 4 * (n : ℝ))) := by
  intro τ
  set d : (Fin (4 + 2 * n) → Bool) → ℝ := fun cfg =>
    (∑ α : Fin 2, ∑ s : Fin 2, if cfg (busMode n α s) = true then (((j α).1 + 1 : ℕ) : ℝ) * Δω else 0) +
    (∑ k : Fin n, ∑ s : Fin 2, if cfg (bathMode n k s) = true then ((k.1 + 1 : ℕ) : ℝ) * Δω else 0)
  have hD_eq : H_tune n Δω j + H_bath n Δω = Matrix.diagonal (fun cfg => (d cfg : ℂ)) := by
    ext a b
    simp only [H_tune, H_bath, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      jwNum_eq_diagonal, Matrix.diagonal]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.of_apply, ↓reduceIte, d, Complex.ofReal_add, Complex.ofReal_sum]
      congr 1
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun s _ => ?_
        by_cases hc : a (busMode n α s) = true <;> simp [hc]
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
        by_cases hc : a (bathMode n k s) = true <;> simp [hc]
    · simp [hab]
  have hsplit_full : H_tune n Δω j + H_hyb n V + H_bath n Δω =
      Matrix.diagonal (fun cfg => (d cfg : ℂ)) + H_res n V j + H_off n V j := by
    rw [← hD_eq, H_hyb_eq_res_add_off]; abel
  have hsplit_res : H_tune n Δω j + H_res n V j + H_bath n Δω =
      Matrix.diagonal (fun cfg => (d cfg : ℂ)) + H_res n V j := by
    rw [← hD_eq]; abel
  rw [hsplit_full, hsplit_res]
  -- Helper: any single hopping term `jwHop (busMode n α s) (bathMode n k s)` changes `d` by `±((j α).1 - k.1) * Δω`
  have hhop_support : ∀ (α s : Fin 2) (k : Fin n) (a b : Fin (4 + 2 * n) → Bool),
      jwHop (busMode n α s) (bathMode n k s) a b ≠ 0 →
      (∀ r : Fin (4 + 2 * n), r ≠ busMode n α s → r ≠ bathMode n k s → a r = b r) ∧
      ((a (busMode n α s) = true ∧ b (busMode n α s) = false ∧
        a (bathMode n k s) = false ∧ b (bathMode n k s) = true) ∨
       (a (busMode n α s) = false ∧ b (busMode n α s) = true ∧
        a (bathMode n k s) = true ∧ b (bathMode n k s) = false)) := by
    intro α s k a b hne
    have hdir : ∀ (p q : Fin (4 + 2 * n)), p ≠ q →
        ((jwAnnihilate p)ᴴ * jwAnnihilate q) a b ≠ 0 →
        (∀ r, r ≠ p → r ≠ q → a r = b r) ∧
        (a p = true ∧ b p = false ∧ a q = false ∧ b q = true) := by
      intro p q hpq hterm
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply] at hterm
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
      have h1 : a p = true ∧ m = Function.update a p false := by
        by_contra hc; simp [hc] at hm
      have h2 : b q = true ∧ m = Function.update b q false := by
        by_contra hc; simp [hc] at hm
      have heq : Function.update a p false = Function.update b q false := h1.2.symm.trans h2.2
      refine ⟨fun r hrp hrq => ?_, h1.1, ?_, ?_, h2.1⟩
      · have := congrFun heq r; simpa [Function.update_of_ne hrp, Function.update_of_ne hrq] using this
      · have := congrFun heq p; simpa [Function.update_of_ne hpq] using this.symm
      · have := congrFun heq q; simpa [Function.update_of_ne (Ne.symm hpq)] using this
    unfold jwHop at hne
    by_cases h1 : ((jwAnnihilate (busMode n α s))ᴴ * jwAnnihilate (bathMode n k s)) a b ≠ 0
    · obtain ⟨hr, hfl⟩ := hdir _ _ (busMode_ne_bathMode n α s k s) h1
      exact ⟨hr, Or.inl hfl⟩
    · push_neg at h1
      have h2 : ((jwAnnihilate (bathMode n k s))ᴴ * jwAnnihilate (busMode n α s)) a b ≠ 0 := by
        intro hc; exact hne (by simp [h1, hc])
      obtain ⟨hr, hfl⟩ := hdir _ _ (busMode_ne_bathMode n α s k s).symm h2
      exact ⟨fun r h1' h2' => hr r h2' h1', Or.inr ⟨hfl.2.2.1, hfl.2.2.2, hfl.1, hfl.2.1⟩⟩
  have hd_diff : ∀ (α s : Fin 2) (k : Fin n) (a b : Fin (4 + 2 * n) → Bool),
      jwHop (busMode n α s) (bathMode n k s) a b ≠ 0 →
      |d a - d b| = |(((j α).1 : ℝ) - (k.1 : ℝ))| * Δω := by
    intro α s k a b hne
    obtain ⟨hrest, hflip⟩ := hhop_support α s k a b hne
    have hbus : (∑ α' : Fin 2, ∑ s' : Fin 2,
          if a (busMode n α' s') = true then (((j α').1 + 1 : ℕ) : ℝ) * Δω else 0) -
        (∑ α' : Fin 2, ∑ s' : Fin 2,
          if b (busMode n α' s') = true then (((j α').1 + 1 : ℕ) : ℝ) * Δω else 0) =
        (if a (busMode n α s) = true then (((j α).1 + 1 : ℕ) : ℝ) * Δω else 0) -
        (if b (busMode n α s) = true then (((j α).1 + 1 : ℕ) : ℝ) * Δω else 0) := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single α]
      · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
        · intro s' _ hs'
          have hne_m : busMode n α s' ≠ busMode n α s := by
            intro h; have := congrArg Fin.val h; dsimp [busMode] at this; exact hs' (Fin.ext (by omega))
          rw [hrest _ hne_m (busMode_ne_bathMode n α s' k s), sub_self]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro α' _ hα'
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun s' _ => ?_
        have hne_m : busMode n α' s' ≠ busMode n α s := by
          intro h; have := congrArg Fin.val h; dsimp [busMode] at this; exact hα' (Fin.ext (by omega))
        rw [hrest _ hne_m (busMode_ne_bathMode n α' s' k s), sub_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hbath : (∑ k' : Fin n, ∑ s' : Fin 2,
          if a (bathMode n k' s') = true then ((k'.1 + 1 : ℕ) : ℝ) * Δω else 0) -
        (∑ k' : Fin n, ∑ s' : Fin 2,
          if b (bathMode n k' s') = true then ((k'.1 + 1 : ℕ) : ℝ) * Δω else 0) =
        (if a (bathMode n k s) = true then ((k.1 + 1 : ℕ) : ℝ) * Δω else 0) -
        (if b (bathMode n k s) = true then ((k.1 + 1 : ℕ) : ℝ) * Δω else 0) := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k]
      · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
        · intro s' _ hs'
          have hne_m : bathMode n k s' ≠ bathMode n k s := by
            intro h; have := congrArg Fin.val h; dsimp [bathMode] at this; exact hs' (Fin.ext (by omega))
          rw [hrest _ (busMode_ne_bathMode n α s k s').symm hne_m, sub_self]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k' _ hk'
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun s' _ => ?_
        have hne_m : bathMode n k' s' ≠ bathMode n k s := by
          intro h; have := congrArg Fin.val h; dsimp [bathMode] at this; exact hk' (Fin.ext (by omega))
        rw [hrest _ (busMode_ne_bathMode n α s k' s').symm hne_m, sub_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htot : d a - d b =
        ((if a (busMode n α s) = true then (((j α).1 + 1 : ℕ) : ℝ) * Δω else 0) -
         (if b (busMode n α s) = true then (((j α).1 + 1 : ℕ) : ℝ) * Δω else 0)) +
        ((if a (bathMode n k s) = true then ((k.1 + 1 : ℕ) : ℝ) * Δω else 0) -
         (if b (bathMode n k s) = true then ((k.1 + 1 : ℕ) : ℝ) * Δω else 0)) := by
      dsimp only [d]; linarith
    rw [htot]
    rcases hflip with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, sub_zero, zero_sub]
      have hlin : (((j α).1 + 1 : ℕ) : ℝ) * Δω + -(((k.1 + 1 : ℕ) : ℝ) * Δω) =
          (((j α).1 : ℝ) - (k.1 : ℝ)) * Δω := by push_cast; ring
      rw [hlin, abs_mul, abs_of_pos hΔ]
    · simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, sub_zero, zero_sub]
      have hlin : -((((j α).1 + 1 : ℕ) : ℝ) * Δω) + ((k.1 + 1 : ℕ) : ℝ) * Δω =
          -((((j α).1 : ℝ) - (k.1 : ℝ)) * Δω) := by push_cast; ring
      rw [hlin, abs_neg, abs_mul, abs_of_pos hΔ]
  -- `[D, H_res] = 0` since `j α = k` implies `d a = d b`
  have hcomm : Matrix.diagonal (fun cfg => (d cfg : ℂ)) * H_res n V j =
      H_res n V j * Matrix.diagonal (fun cfg => (d cfg : ℂ)) := by
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hne : H_res n V j a b = 0
    · simp [hne]
    · simp only [H_res, Matrix.sum_apply, Matrix.smul_apply] at hne
      obtain ⟨α, _, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
      have hhop_ne : jwHop (busMode n α s) (bathMode n (j α) s) a b ≠ 0 := by
        intro hc; exact hs (by simp [hc])
      have h0 := hd_diff α s (j α) a b hhop_ne
      simp only [sub_self, abs_zero, zero_mul, abs_eq_zero, sub_eq_zero] at h0
      rw [h0, mul_comm]
  -- Off-resonant gap: every nonzero entry of `H_off` satisfies `Δω ≤ |d a - d b|`
  have hgap : ∀ a b, H_off n V j a b ≠ 0 → Δω ≤ |d a - d b| := by
    intro a b hne
    simp only [H_off, Matrix.sum_apply] at hne
    obtain ⟨α, _, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have hkne : k ≠ j α := by intro h; simp [h] at hs
    have hhop_ne : jwHop (busMode n α s) (bathMode n k s) a b ≠ 0 := by
      intro hc; simp [hkne, hc] at hs
    rw [hd_diff α s k a b hhop_ne]
    have h1 : (1 : ℝ) ≤ |((j α).1 : ℝ) - (k.1 : ℝ)| := by
      have hne_val : (j α).1 ≠ k.1 := fun h => hkne (Fin.ext h.symm)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have : ((j α).1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (k.1 : ℝ) + 1 ≤ ((j α).1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  -- L1 row/col bounds for `H_off` (`≤ 8 n V`) and opNorm bounds for `H_res` (`≤ 8 V`), `H_off` (`≤ 8 n V`)
  have hrow_off : ∀ a, ∑ b, ‖H_off n V j a b‖ ≤ 8 * (n : ℝ) * V := by
    intro a
    calc ∑ b, ‖H_off n V j a b‖
        ≤ ∑ b, ∑ α : Fin 2, ∑ k : Fin n, ∑ s : Fin 2,
            ‖(if k = j α then (0 : Matrix _ _ ℂ) else (V : ℂ) • jwHop (busMode n α s) (bathMode n k s)) a b‖ := by
          refine Finset.sum_le_sum fun b _ => ?_
          simp only [H_off, Matrix.sum_apply]
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ =>
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => norm_sum_le _ _))
      _ = ∑ α : Fin 2, ∑ k : Fin n, ∑ s : Fin 2, ∑ b,
            ‖(if k = j α then (0 : Matrix _ _ ℂ) else (V : ℂ) • jwHop (busMode n α s) (bathMode n k s)) a b‖ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ ≤ ∑ α : Fin 2, ∑ k : Fin n, ∑ s : Fin 2, 2 * V := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun s _ => ?_
          by_cases hkj : k = j α
          · simp [hkj]; positivity
          · simp only [hkj, ↓reduceIte, Matrix.smul_apply, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hV), ← Finset.mul_sum]
            have := (row_col_l1_jwHop (busMode n α s) (bathMode n k s)).1 a
            nlinarith
      _ = 8 * (n : ℝ) * V := by simp; ring
  have hcol_off : ∀ b, ∑ a, ‖H_off n V j a b‖ ≤ 8 * (n : ℝ) * V := by
    intro b
    calc ∑ a, ‖H_off n V j a b‖
        ≤ ∑ a, ∑ α : Fin 2, ∑ k : Fin n, ∑ s : Fin 2,
            ‖(if k = j α then (0 : Matrix _ _ ℂ) else (V : ℂ) • jwHop (busMode n α s) (bathMode n k s)) a b‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          simp only [H_off, Matrix.sum_apply]
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ =>
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => norm_sum_le _ _))
      _ = ∑ α : Fin 2, ∑ k : Fin n, ∑ s : Fin 2, ∑ a,
            ‖(if k = j α then (0 : Matrix _ _ ℂ) else (V : ℂ) • jwHop (busMode n α s) (bathMode n k s)) a b‖ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ ≤ ∑ α : Fin 2, ∑ k : Fin n, ∑ s : Fin 2, 2 * V := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun s _ => ?_
          by_cases hkj : k = j α
          · simp [hkj]; positivity
          · simp only [hkj, ↓reduceIte, Matrix.smul_apply, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hV), ← Finset.mul_sum]
            have := (row_col_l1_jwHop (busMode n α s) (bathMode n k s)).2 b
            nlinarith
      _ = 8 * (n : ℝ) * V := by simp; ring
  have hnorm_off : ‖H_off n V j‖ ≤ 8 * (n : ℝ) * V := by
    have hnn : 0 ≤ 8 * (n : ℝ) * V := by positivity
    exact le_trans (schur_test_opNorm_le _ hnn hnn hrow_off hcol_off) (by rw [Real.sqrt_mul_self hnn])
  have hnorm_res : ‖H_res n V j‖ ≤ 8 * V := by
    have h1 : ∀ α s : Fin 2, ‖(V : ℂ) • jwHop (busMode n α s) (bathMode n (j α) s)‖ ≤ 2 * V := by
      intro α s
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hV)]
      have h2 : ‖jwHop (busMode n α s) (bathMode n (j α) s)‖ ≤ 2 :=
        le_trans (schur_test_opNorm_le _ (by norm_num) (by norm_num)
          (row_col_l1_jwHop _ _).1 (row_col_l1_jwHop _ _).2) (by norm_num)
      nlinarith
    calc ‖H_res n V j‖
        ≤ ∑ α : Fin 2, ∑ s : Fin 2, ‖(V : ℂ) • jwHop (busMode n α s) (bathMode n (j α) s)‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => norm_sum_le _ _)
      _ ≤ ∑ α : Fin 2, ∑ s : Fin 2, 2 * V :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun s _ => h1 α s
      _ = 8 * V := by simp; ring
  have hτ_nn : 0 ≤ τ := by positivity
  have hrwa := rwa_diagonal_off_resonant_bound d (H_res n V j) (H_off n V j)
    (H_res_isHermitian n V j) (H_off_isHermitian n V j) hcomm hΔ (by positivity) hτ_nn
    hgap hrow_off hcol_off
  refine le_trans hrwa ?_
  have hpref : 2 * (8 * (n : ℝ) * V) / Δω = 16 * (n : ℝ) * V / Δω := by ring
  rw [hpref]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hVne : V ≠ 0 := ne_of_gt hV
  have hτ_prod : τ * (2 * ‖H_res n V j‖ + ‖H_off n V j‖) ≤ Real.pi * (8 + 4 * (n : ℝ)) := by
    calc τ * (2 * ‖H_res n V j‖ + ‖H_off n V j‖)
        ≤ τ * (2 * (8 * V) + 8 * (n : ℝ) * V) :=
          mul_le_mul_of_nonneg_left (by linarith) hτ_nn
      _ = Real.pi * (8 + 4 * (n : ℝ)) := by dsimp only [τ]; field_simp [hVne]; ring
  linarith

private lemma unitary_mul_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D : Matrix ι ι ℂ}
    (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1)
    (hC : Cᴴ * C = 1 ∧ C * Cᴴ = 1) (hD : Dᴴ * D = 1 ∧ D * Dᴴ = 1) :
    (A * B * C * D)ᴴ * (A * B * C * D) = 1 ∧ (A * B * C * D) * (A * B * C * D)ᴴ = 1 := by
  constructor
  · calc (A * B * C * D)ᴴ * (A * B * C * D)
        = Dᴴ * (Cᴴ * (Bᴴ * ((Aᴴ * A) * B) * C) * D) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [hA.1, Matrix.one_mul, hB.1, Matrix.one_mul, hC.1, Matrix.one_mul, hD.1]
  · calc (A * B * C * D) * (A * B * C * D)ᴴ
        = A * (B * (C * ((D * Dᴴ) * Cᴴ) * Bᴴ) * Aᴴ) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [hD.2, Matrix.one_mul, hC.2, Matrix.one_mul, hB.2, Matrix.one_mul, hA.2]

private lemma conj_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D X : Matrix ι ι ℂ) :
    (A * B * C * D)ᴴ * X * (A * B * C * D) =
      Dᴴ * (Cᴴ * (Bᴴ * (Aᴴ * X * A) * B) * C) * D := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma busBathSwap_unitary (n : ℕ) (j : Fin 2 → Fin n) :
    (busBathSwap n j)ᴴ * busBathSwap n j = 1 ∧ busBathSwap n j * (busBathSwap n j)ᴴ = 1 := by
  have hu : ∀ p q : Fin (4 + 2 * n), p ≠ q →
      (jwSwap p q)ᴴ * jwSwap p q = 1 ∧ jwSwap p q * (jwSwap p q)ᴴ = 1 := by
    intro p q hpq
    have hS : jwSwap p q = fockEvol (jwHop p q) (Real.pi / 2) := by
      simpa [one_smul, mul_one] using (fockEvol_jwHop_pi_div_two hpq (V := 1) (by norm_num)).symm
    rw [hS]
    exact ⟨fockEvol_unitary_left _ (jwHop_isHermitian p q) _,
           fockEvol_unitary_right _ (jwHop_isHermitian p q) _⟩
  exact unitary_mul_four
    (hu _ _ (busMode_ne_bathMode n 0 0 (j 0) 0))
    (hu _ _ (busMode_ne_bathMode n 0 1 (j 0) 1))
    (hu _ _ (busMode_ne_bathMode n 1 0 (j 1) 0))
    (hu _ _ (busMode_ne_bathMode n 1 1 (j 1) 1))

/-- Helper: `busBathSwap` maps bus annihilation operators to `-i` times the corresponding bath
    annihilation operators. -/
lemma busBathSwap_conj_annihilate (n : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (β s : Fin 2) :
    (busBathSwap n j)ᴴ * jwAnnihilate (busMode n β s) * busBathSwap n j =
      (-I) • jwAnnihilate (bathMode n (j β) s) := by
  have hdisj : ∀ (α₁ s₁ α₂ s₂ : Fin 2), (α₁, s₁) ≠ (α₂, s₂) →
      busMode n α₁ s₁ ≠ busMode n α₂ s₂ ∧
      bathMode n (j α₁) s₁ ≠ bathMode n (j α₂) s₂ := by
    intro α₁ s₁ α₂ s₂ hne
    constructor
    · intro h
      have hv : (busMode n α₁ s₁).1 = (busMode n α₂ s₂).1 := congrArg Fin.val h
      simp only [busMode] at hv
      have hα : α₁ = α₂ := Fin.ext (by omega)
      have hs : s₁ = s₂ := Fin.ext (by omega)
      exact hne (Prod.ext hα hs)
    · intro h
      have hv : (bathMode n (j α₁) s₁).1 = (bathMode n (j α₂) s₂).1 := congrArg Fin.val h
      simp only [bathMode] at hv
      have hj_eq : j α₁ = j α₂ := Fin.ext (by omega)
      have hs : s₁ = s₂ := Fin.ext (by omega)
      have hα : α₁ = α₂ := by
        fin_cases α₁ <;> fin_cases α₂
        · rfl
        · exact absurd hj_eq hj
        · exact absurd hj_eq.symm hj
        · rfl
      exact hne (Prod.ext hα hs)
  have h00 : busMode n 0 0 ≠ bathMode n (j 0) 0 := busMode_ne_bathMode n 0 0 (j 0) 0
  have h01 : busMode n 0 1 ≠ bathMode n (j 0) 1 := busMode_ne_bathMode n 0 1 (j 0) 1
  have h10 : busMode n 1 0 ≠ bathMode n (j 1) 0 := busMode_ne_bathMode n 1 0 (j 1) 0
  have h11 : busMode n 1 1 ≠ bathMode n (j 1) 1 := busMode_ne_bathMode n 1 1 (j 1) 1
  unfold busBathSwap
  rw [conj_four]
  fin_cases β <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have ha := jwSwap_conj_annihilate_left h00
    have hb := jwSwap_conj_annihilate_other h01
      (busMode_ne_bathMode n 0 1 (j 0) 0).symm (hdisj 0 0 0 1 (by decide)).2
    have hc := jwSwap_conj_annihilate_other h10
      (busMode_ne_bathMode n 1 0 (j 0) 0).symm (hdisj 0 0 1 0 (by decide)).2
    have hd := jwSwap_conj_annihilate_other h11
      (busMode_ne_bathMode n 1 1 (j 0) 0).symm (hdisj 0 0 1 1 (by decide)).2
    rw [ha]; simp only [Matrix.mul_smul, Matrix.smul_mul, hb, hc, hd]
  · have ha := jwSwap_conj_annihilate_other h00
      (hdisj 0 1 0 0 (by decide)).1 (busMode_ne_bathMode n 0 1 (j 0) 0)
    have hb := jwSwap_conj_annihilate_left h01
    have hc := jwSwap_conj_annihilate_other h10
      (busMode_ne_bathMode n 1 0 (j 0) 1).symm (hdisj 0 1 1 0 (by decide)).2
    have hd := jwSwap_conj_annihilate_other h11
      (busMode_ne_bathMode n 1 1 (j 0) 1).symm (hdisj 0 1 1 1 (by decide)).2
    rw [ha, hb]; simp only [Matrix.mul_smul, Matrix.smul_mul, hc, hd]
  · have ha := jwSwap_conj_annihilate_other h00
      (hdisj 1 0 0 0 (by decide)).1 (busMode_ne_bathMode n 1 0 (j 0) 0)
    have hb := jwSwap_conj_annihilate_other h01
      (hdisj 1 0 0 1 (by decide)).1 (busMode_ne_bathMode n 1 0 (j 0) 1)
    have hc := jwSwap_conj_annihilate_left h10
    have hd := jwSwap_conj_annihilate_other h11
      (busMode_ne_bathMode n 1 1 (j 1) 0).symm (hdisj 1 0 1 1 (by decide)).2
    rw [ha, hb, hc]; simp only [Matrix.mul_smul, Matrix.smul_mul, hd]
  · have ha := jwSwap_conj_annihilate_other h00
      (hdisj 1 1 0 0 (by decide)).1 (busMode_ne_bathMode n 1 1 (j 0) 0)
    have hb := jwSwap_conj_annihilate_other h01
      (hdisj 1 1 0 1 (by decide)).1 (busMode_ne_bathMode n 1 1 (j 0) 1)
    have hc := jwSwap_conj_annihilate_other h10
      (hdisj 1 1 1 0 (by decide)).1 (busMode_ne_bathMode n 1 1 (j 1) 0)
    have hd := jwSwap_conj_annihilate_left h11
    rw [ha, hb, hc, hd]

/-- Exact parity-even Pauli isomorphism under `busBathSwap` (zero sign flips). -/
theorem busBathSwap_conj_busPauliZ (n : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (α : Fin 2) :
    (busBathSwap n j)ᴴ * jwBusPauliZ (busMode n α 0) * busBathSwap n j =
      jwPauliZ (bathMode n (j α) 0) :=
  conj_one_sub_two_mul (busBathSwap_unitary n j).1 (busBathSwap_unitary n j).2
    (busBathSwap_conj_annihilate n j hj α 0)
lemma busBathSwap_conj_gamma1 (n : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (β s : Fin 2) :
    (busBathSwap n j)ᴴ * jwGamma1 (busMode n β s) * busBathSwap n j =
      jwGamma2 (bathMode n (j β) s) := by
  have hc := busBathSwap_conj_annihilate n j hj β s
  have hcd : (busBathSwap n j)ᴴ * (jwAnnihilate (busMode n β s))ᴴ * busBathSwap n j =
      I • (jwAnnihilate (bathMode n (j β) s))ᴴ := by
    simpa using conj_adjoint_of_smul hc
  unfold jwGamma1 jwGamma2
  rw [Matrix.mul_add, Matrix.add_mul, hc, hcd, smul_sub, neg_smul]
  abel

lemma busBathSwap_conj_gamma2 (n : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (β s : Fin 2) :
    (busBathSwap n j)ᴴ * jwGamma2 (busMode n β s) * busBathSwap n j =
      -jwGamma1 (bathMode n (j β) s) := by
  have hc := busBathSwap_conj_annihilate n j hj β s
  have hcd : (busBathSwap n j)ᴴ * (jwAnnihilate (busMode n β s))ᴴ * busBathSwap n j =
      I • (jwAnnihilate (bathMode n (j β) s))ᴴ := by
    simpa using conj_adjoint_of_smul hc
  unfold jwGamma1 jwGamma2
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hc, hcd,
    smul_sub, smul_neg, neg_smul, smul_smul, Complex.I_mul_I, one_smul, neg_one_smul, neg_neg]
  abel

/-- **Exact Parity-Even Pauli-`X̃` Bus-to-Bath Isomorphism (Zero JW Strings):**
    `S_rᴴ * jwBusPauliX (bus_α,a) (bus_α,b) * S_r = jwPauliX (bath_{j_α,a}) (bath_{j_α,b})`. -/
theorem busBathSwap_conj_busPauliX (n : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (α : Fin 2) :
    (busBathSwap n j)ᴴ * jwBusPauliX (busMode n α 0) (busMode n α 1) * busBathSwap n j =
      jwPauliX (bathMode n (j α) 0) (bathMode n (j α) 1) := by
  have hU := (busBathSwap_unitary n j).2
  have hg1 := busBathSwap_conj_gamma1 n j hj α 0
  have hg2 := busBathSwap_conj_gamma2 n j hj α 1
  unfold jwBusPauliX jwPauliX
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hsplit : (busBathSwap n j)ᴴ * (jwGamma1 (busMode n α 0) * jwGamma2 (busMode n α 1)) * busBathSwap n j =
      ((busBathSwap n j)ᴴ * jwGamma1 (busMode n α 0) * busBathSwap n j) *
      ((busBathSwap n j)ᴴ * jwGamma2 (busMode n α 1) * busBathSwap n j) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (busBathSwap n j) (busBathSwap n j)ᴴ, hU, Matrix.one_mul]
  rw [hsplit, hg1, hg2, Matrix.mul_neg, smul_neg, neg_smul, neg_neg]

/-- **Exact Parity-Even Pauli-`Ỹ` Bus-to-Bath Isomorphism (Zero JW Strings):**
    `S_rᴴ * jwBusPauliY (bus_α,a) (bus_α,b) * S_r = jwPauliY (bath_{j_α,a}) (bath_{j_α,b})`. -/
theorem busBathSwap_conj_busPauliY (n : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (α : Fin 2) :
    (busBathSwap n j)ᴴ * jwBusPauliY (busMode n α 0) (busMode n α 1) * busBathSwap n j =
      jwPauliY (bathMode n (j α) 0) (bathMode n (j α) 1) := by
  have hU := (busBathSwap_unitary n j).2
  have hg2b := busBathSwap_conj_gamma2 n j hj α 1
  have hg2a := busBathSwap_conj_gamma2 n j hj α 0
  unfold jwBusPauliY jwPauliY
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hsplit : (busBathSwap n j)ᴴ * (jwGamma2 (busMode n α 1) * jwGamma2 (busMode n α 0)) * busBathSwap n j =
      ((busBathSwap n j)ᴴ * jwGamma2 (busMode n α 1) * busBathSwap n j) *
      ((busBathSwap n j)ᴴ * jwGamma2 (busMode n α 0) * busBathSwap n j) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (busBathSwap n j) (busBathSwap n j)ᴴ, hU, Matrix.one_mul]
  rw [hsplit, hg2b, hg2a, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

end BusBathResonantSwap

/-! ### Part D: Full Impurity-Model Theorem 7 Closure (`H = H_imp + H_hyb + H_bath`) -/

section TheoremSevenFullImpurityClosure

/-- **Theorem 7 — Complete Impurity-Model Bus-to-Bath Single-Block Assembly:**
    For any gate `r` on distinct bath qubits `j 0 ≠ j 1` with Hermitian parity-even bus generator
    `h_bus` (`‖h_bus‖ ≤ B_h`), angle `θ ≥ 0`, and target step accuracy `η > 0`, there exist
    explicit bath spacing `Δω = 4 * m_Δ` (`V = 1`) and fast-gate coupling `g > 0` such that
    the 3-sub-plateau evolution `(swap-in, fast-gate, swap-out)` generated strictly by
    `H_imp + H_hyb + H_bath` satisfies
    `‖U_swap_out * U_gate * U_swap_in - (1_2 ⊗ₖ S_r²) * ctrlU (fockEvol h_bath θ)‖ ≤ η`,
    where `h_bath = S_rᴴ * h_bus * S_r` is the exact swapped bath-qubit gate generator. -/
private lemma exp_kron_P1_eq_ctrlU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    let P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    NormedSpace.exp (Matrix.kroneckerMap (· * ·) P1 M) = ctrlU (NormedSpace.exp M) := by
  intro P1
  have hP1sq : P1 * P1 = P1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [P1, Matrix.mul_apply]
  have hpow : ∀ k : ℕ, (Matrix.kroneckerMap (· * ·) P1 M) ^ (k + 1) =
      Matrix.kroneckerMap (· * ·) P1 (M ^ (k + 1)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, hP1sq, ← pow_succ]
  -- Define continuous linear map `L X = P1 ⊗ X`
  let Llin : Matrix ι ι ℂ →ₗ[ℂ] Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
    { toFun := fun X => Matrix.kroneckerMap (· * ·) P1 X
      map_add' := fun X Y => by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        simp [Matrix.kroneckerMap_apply, mul_add]
      map_smul' := fun c X => by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        simp [Matrix.kroneckerMap_apply, Matrix.smul_apply]; ring }
  let L : Matrix ι ι ℂ →L[ℂ] Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ := Llin.toContinuousLinearMap
  have hL : ∀ X, L X = Matrix.kroneckerMap (· * ·) P1 X := fun _ => rfl
  have hM : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • M ^ k) (NormedSpace.exp M) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) M
  have hLM : HasSum (fun k : ℕ => L ((k.factorial : ℂ)⁻¹ • M ^ k)) (L (NormedSpace.exp M)) :=
    hM.mapL L
  have hLM_tail : HasSum (fun k : ℕ => L (((k + 1).factorial : ℂ)⁻¹ • M ^ (k + 1)))
      (L (NormedSpace.exp M) - L 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hLM
    simpa [Finset.sum_range_one, pow_zero, Nat.factorial_zero] using h
  have hLHS : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (Matrix.kroneckerMap (· * ·) P1 M) ^ k)
      (NormedSpace.exp (Matrix.kroneckerMap (· * ·) P1 M)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (Matrix.kroneckerMap (· * ·) P1 M)
  have hLHS_tail : HasSum (fun k : ℕ => ((k + 1).factorial : ℂ)⁻¹ • (Matrix.kroneckerMap (· * ·) P1 M) ^ (k + 1))
      (NormedSpace.exp (Matrix.kroneckerMap (· * ·) P1 M) - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hLHS
    simpa [Finset.sum_range_one, pow_zero, Nat.factorial_zero] using h
  have hterm_eq : (fun k : ℕ => ((k + 1).factorial : ℂ)⁻¹ • (Matrix.kroneckerMap (· * ·) P1 M) ^ (k + 1)) =
      (fun k : ℕ => L (((k + 1).factorial : ℂ)⁻¹ • M ^ (k + 1))) := by
    funext k
    rw [hpow k, map_smul, hL]
  rw [hterm_eq] at hLHS_tail
  have hsub := hLHS_tail.unique hLM_tail
  have h1_split : (1 : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) - L 1 =
      Matrix.kroneckerMap (· * ·) !![(1 : ℂ), 0; 0, 0] (1 : Matrix ι ι ℂ) := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases b1 <;>
      simp [hL, P1, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have heq : NormedSpace.exp (Matrix.kroneckerMap (· * ·) P1 M) =
      (1 - L 1) + L (NormedSpace.exp M) := by
    calc NormedSpace.exp (Matrix.kroneckerMap (· * ·) P1 M)
        = (NormedSpace.exp (Matrix.kroneckerMap (· * ·) P1 M) - 1) + 1 := by abel
      _ = (L (NormedSpace.exp M) - L 1) + 1 := by rw [hsub]
      _ = (1 - L 1) + L (NormedSpace.exp M) := by abel
  rw [heq, h1_split, hL]
  rfl

private lemma conj_fockEvol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S H : Matrix ι ι ℂ) (θ : ℝ) (hSl : Sᴴ * S = 1) (hSr : S * Sᴴ = 1) :
    Sᴴ * fockEvol H θ * S = fockEvol (Sᴴ * H * S) θ := by
  unfold fockEvol heat
  have h1 := Matrix.exp_conj Sᴴ ((I * (θ : ℂ)) • (-H)) ⟨⟨Sᴴ, S, hSl, hSr⟩, rfl⟩
  have hinv : Sᴴ⁻¹ = S := Matrix.inv_eq_right_inv hSl
  rw [hinv] at h1
  have h2 : Sᴴ * ((I * (θ : ℂ)) • (-H)) * S = (I * (θ : ℂ)) • (-(Sᴴ * H * S)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul]
  rw [← h2]
  exact h1.symm

private lemma kron_swap_ctrlU_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S U : Matrix ι ι ℂ) (hSr : S * Sᴴ = 1) :
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) S *
      ctrlU U *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) S =
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (S * S) *
      ctrlU (Sᴴ * U * S) := by
  unfold ctrlU
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  congr 2
  calc S * U * S = S * (1 * U) * S := by rw [Matrix.one_mul]
    _ = S * ((S * Sᴴ) * U) * S := by rw [hSr]
    _ = (S * S) * (Sᴴ * U * S) := by simp only [Matrix.mul_assoc]

private lemma fockEvol_one_kronecker {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (H : Matrix β β ℂ) (t : ℝ) :
    fockEvol (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) H) t =
      Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) (fockEvol H t) := by
  unfold fockEvol heat
  have hsm : (I * (t : ℂ)) • (-Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) H) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) ((I * (t : ℂ)) • (-H)) := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply]; ring
  rw [hsm]
  set M := (I * (t : ℂ)) • (-H)
  let Llin : Matrix β β ℂ →ₗ[ℂ] Matrix (α × β) (α × β) ℂ :=
    { toFun := fun X => Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) X
      map_add' := fun X Y => by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
      map_smul' := fun c X => by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kroneckerMap_apply, Matrix.smul_apply]; ring }
  let L : Matrix β β ℂ →L[ℂ] Matrix (α × β) (α × β) ℂ := Llin.toContinuousLinearMap
  have hL : ∀ X, L X = Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) X := fun _ => rfl
  have hpow : ∀ k : ℕ, (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) M) ^ k = L (M ^ k) := by
    intro k; induction k with
    | zero => simp [hL, Matrix.one_kronecker_one]
    | succ k ih => rw [pow_succ, ih, hL, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← pow_succ]; rfl
  have hM : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • M ^ k) (NormedSpace.exp M) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) M
  have hLM : HasSum (fun k : ℕ => L ((k.factorial : ℂ)⁻¹ • M ^ k)) (L (NormedSpace.exp M)) :=
    hM.mapL L
  have hLHS : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) M) ^ k)
      (NormedSpace.exp (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) M)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) M)
  have heq : (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) M) ^ k) =
      (fun k : ℕ => L ((k.factorial : ℂ)⁻¹ • M ^ k)) := by
    funext k; rw [hpow k, map_smul]
  rw [heq] at hLHS
  exact hLHS.unique hLM

private lemma single_gate_bus_bath_block_bound_explicit
    (n : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1)
    (h_bus : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)
    (hhbus : h_bus.IsHermitian)
    {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 < η)
    (m_Δ : ℕ) (hm_pos : 0 < m_Δ) (g : ℝ) (hg_pos : 0 < g)
    (hrwa_le : (16 * (n : ℝ) * 1 / (4 * (m_Δ : ℝ))) * (1 + Real.pi * (8 + 4 * (n : ℝ))) ≤ η / 3)
    (hdrift_le : (θ / g) *
      ‖Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (H_tune n (4 * (m_Δ : ℝ)) j + H_hyb n 1 + H_bath n (4 * (m_Δ : ℝ)))‖ ≤ η / 3) :
    let Δω : ℝ := 4 * (m_Δ : ℝ)
    let τ_swap : ℝ := Real.pi / 2
    let τ_gate : ℝ := θ / g
    let S_r := busBathSwap n j
    let h_bath := S_rᴴ * h_bus * S_r
    let H_swap : Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω j + H_hyb n 1 + H_bath n Δω)
    let P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let H_gate_tot : Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
      H_swap + Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus)
    ‖fockEvol H_swap τ_swap * fockEvol H_gate_tot τ_gate * fockEvol H_swap τ_swap -
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (S_r * S_r) *
        ctrlU (fockEvol h_bath θ)‖ ≤ η := by
  set Δω : ℝ := 4 * (m_Δ : ℝ)
  have hΔ_pos : 0 < Δω := by positivity
  set H_swap_fock := H_tune n Δω j + H_hyb n 1 + H_bath n Δω
  set H_swap : Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) H_swap_fock
  set τ_swap : ℝ := Real.pi / 2
  set τ_gate : ℝ := θ / g
  set S_r := busBathSwap n j
  set h_bath := S_rᴴ * h_bus * S_r
  set P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  set H_gate_pure : Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
    Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus)
  set H_gate_tot := H_swap + H_gate_pure
  -- Key exact resonant swap identity: `fockEvol (H_tune + H_res + H_bath) (π/2) = S_r`
  have hS_fock : fockEvol (H_tune n Δω j + H_res n 1 j + H_bath n Δω) τ_swap = S_r := by
    set d : (Fin (4 + 2 * n) → Bool) → ℕ := fun cfg =>
      (∑ α : Fin 2, ∑ s : Fin 2, if cfg (busMode n α s) = true then (j α).1 + 1 else 0) +
      (∑ k : Fin n, ∑ s : Fin 2, if cfg (bathMode n k s) = true then k.1 + 1 else 0)
    have hdiag : H_tune n Δω j + H_bath n Δω =
        Matrix.diagonal (fun cfg => (((d cfg : ℕ) : ℝ) * Δω : ℂ)) := by
        ext a b
        simp only [H_tune, H_bath, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
          jwNum_eq_diagonal, Matrix.diagonal]
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.of_apply, ↓reduceIte, d]
          push_cast
          rw [add_mul, Finset.sum_mul, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hc : a (busMode n α s) = true <;> simp [hc]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hc : a (bathMode n k s) = true <;> simp [hc]
        · simp [hab]
    have hD_one : fockEvol (H_tune n Δω j + H_bath n Δω) τ_swap = 1 := by
      -- Since `Δω * (π / 2) = 2 π m_Δ`, every diagonal entry `e^{-i k Δω (π/2)} = 1`!
      rw [hdiag]
      unfold fockEvol heat
      have hsm : (I * (τ_swap : ℂ)) • (-Matrix.diagonal (fun cfg => (((d cfg : ℕ) : ℝ) * Δω : ℂ))) =
          Matrix.diagonal (fun cfg => (((-(d cfg * m_Δ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I))) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.diagonal, Matrix.of_apply, ↓reduceIte]
          dsimp only [τ_swap, Δω]
          push_cast; ring
        · simp [Matrix.diagonal, hab]
      rw [hsm, Matrix.exp_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte, Pi.coe_exp,
          ← Complex.exp_eq_exp_ℂ]
        simpa [Int.cast_neg, Int.cast_mul, Int.cast_natCast] using
          Complex.exp_int_mul_two_pi_mul_I (-(d a * m_Δ : ℤ))
      · simp [Matrix.diagonal_apply, Matrix.one_apply, hab]
    -- `H_res n 1 j` is the sum of 4 pairwise-commuting `jwHop` terms on disjoint mode pairs
    have hcomm_hop : ∀ (p₁ q₁ p₂ q₂ : Fin (4 + 2 * n)),
        p₁ ≠ p₂ → p₁ ≠ q₂ → q₁ ≠ p₂ → q₁ ≠ q₂ →
        jwHop p₁ q₁ * jwHop p₂ q₂ = jwHop p₂ q₂ * jwHop p₁ q₁ := by
      intro p₁ q₁ p₂ q₂ h1 h2 h3 h4
      have hca : ∀ (a : Fin (4 + 2 * n)), a ≠ p₁ → a ≠ q₁ →
          jwHop p₁ q₁ * (jwAnnihilate a)ᴴ = (jwAnnihilate a)ᴴ * jwHop p₁ q₁ := by
        intro a ha1 ha2
        exact comm_adjoint_of_comm (jwHop_isHermitian p₁ q₁) (jwHop_comm_annihilate_other ha1 ha2)
      exact comm_hop_of_comm (jwHop p₁ q₁) (jwAnnihilate p₂) (jwAnnihilate q₂)
        (jwHop_comm_annihilate_other h1.symm h3.symm)
        (jwHop_comm_annihilate_other h2.symm h4.symm)
        (hca p₂ h1.symm h3.symm) (hca q₂ h2.symm h4.symm)
    -- Factor `fockEvol (H_res n 1 j) (π/2) = busBathSwap n j`
    have hHres_sum : H_res n 1 j =
        jwHop (busMode n 0 0) (bathMode n (j 0) 0) +
        jwHop (busMode n 0 1) (bathMode n (j 0) 1) +
        jwHop (busMode n 1 0) (bathMode n (j 1) 0) +
        jwHop (busMode n 1 1) (bathMode n (j 1) 1) := by
      simp [H_res, Fin.sum_univ_two, one_smul, add_assoc]
    have hne_pair : ∀ (α₁ s₁ α₂ s₂ : Fin 2), (α₁, s₁) ≠ (α₂, s₂) →
        busMode n α₁ s₁ ≠ busMode n α₂ s₂ ∧
        busMode n α₁ s₁ ≠ bathMode n (j α₂) s₂ ∧
        bathMode n (j α₁) s₁ ≠ busMode n α₂ s₂ ∧
        bathMode n (j α₁) s₁ ≠ bathMode n (j α₂) s₂ := by
      intro α₁ s₁ α₂ s₂ hne
      refine ⟨?_, busMode_ne_bathMode n α₁ s₁ (j α₂) s₂,
        (busMode_ne_bathMode n α₂ s₂ (j α₁) s₁).symm, ?_⟩
      · intro h
        have hv : 2 * α₁.1 + s₁.1 = 2 * α₂.1 + s₂.1 := congrArg Fin.val h
        fin_cases α₁ <;> fin_cases α₂ <;> fin_cases s₁ <;> fin_cases s₂ <;>
          first | exact absurd rfl hne | (simp only [Fin.val_zero, Fin.val_one] at hv; omega)
      · intro h
        have hv : 4 + 2 * (j α₁).1 + s₁.1 = 4 + 2 * (j α₂).1 + s₂.1 := congrArg Fin.val h
        have hs_eq : s₁ = s₂ := by
          fin_cases s₁ <;> fin_cases s₂ <;>
            first | rfl | (simp only [Fin.val_zero, Fin.val_one] at hv; omega)
        subst hs_eq
        have hj_eq : j α₁ = j α₂ := Fin.ext (by omega)
        have hα_eq : α₁ = α₂ := by
          fin_cases α₁ <;> fin_cases α₂
          · rfl
          · exact absurd hj_eq hj
          · exact absurd hj_eq.symm hj
          · rfl
        exact hne (Prod.ext hα_eq rfl)
    have hc00_01 := hcomm_hop _ _ _ _ (hne_pair 0 0 0 1 (by decide)).1
      (hne_pair 0 0 0 1 (by decide)).2.1 (hne_pair 0 0 0 1 (by decide)).2.2.1 (hne_pair 0 0 0 1 (by decide)).2.2.2
    have hc00_10 := hcomm_hop _ _ _ _ (hne_pair 0 0 1 0 (by decide)).1
      (hne_pair 0 0 1 0 (by decide)).2.1 (hne_pair 0 0 1 0 (by decide)).2.2.1 (hne_pair 0 0 1 0 (by decide)).2.2.2
    have hc00_11 := hcomm_hop _ _ _ _ (hne_pair 0 0 1 1 (by decide)).1
      (hne_pair 0 0 1 1 (by decide)).2.1 (hne_pair 0 0 1 1 (by decide)).2.2.1 (hne_pair 0 0 1 1 (by decide)).2.2.2
    have hc01_10 := hcomm_hop _ _ _ _ (hne_pair 0 1 1 0 (by decide)).1
      (hne_pair 0 1 1 0 (by decide)).2.1 (hne_pair 0 1 1 0 (by decide)).2.2.1 (hne_pair 0 1 1 0 (by decide)).2.2.2
    have hc01_11 := hcomm_hop _ _ _ _ (hne_pair 0 1 1 1 (by decide)).1
      (hne_pair 0 1 1 1 (by decide)).2.1 (hne_pair 0 1 1 1 (by decide)).2.2.1 (hne_pair 0 1 1 1 (by decide)).2.2.2
    have hc10_11 := hcomm_hop _ _ _ _ (hne_pair 1 0 1 1 (by decide)).1
      (hne_pair 1 0 1 1 (by decide)).2.1 (hne_pair 1 0 1 1 (by decide)).2.2.1 (hne_pair 1 0 1 1 (by decide)).2.2.2
    have hD_comm_res : (H_tune n Δω j + H_bath n Δω) * H_res n 1 j =
        H_res n 1 j * (H_tune n Δω j + H_bath n Δω) := by
      rw [hdiag]
      have hcomm_hop_d : ∀ (α s : Fin 2),
          Matrix.diagonal (fun cfg => (((d cfg : ℕ) : ℝ) * Δω : ℂ)) *
            jwHop (busMode n α s) (bathMode n (j α) s) =
          jwHop (busMode n α s) (bathMode n (j α) s) *
            Matrix.diagonal (fun cfg => (((d cfg : ℕ) : ℝ) * Δω : ℂ)) := by
        intro α s
        set p := busMode n α s
        set q := bathMode n (j α) s
        have hpq : p ≠ q := busMode_ne_bathMode n α s (j α) s
        ext a b
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hne : jwHop p q a b = 0
        · simp [hne]
        · have hdir : ∀ (u v : Fin (4 + 2 * n)), u ≠ v →
              (∑ k, star (if a u = true ∧ k = Function.update a u false then jwSign u a else 0) *
                (if b v = true ∧ k = Function.update b v false then jwSign v b else 0)) ≠ 0 →
              a u = true ∧ b u = false ∧ a v = false ∧ b v = true ∧
              ∀ r, r ≠ u → r ≠ v → a r = b r := by
            intro u v huv hs
            obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
            have h1 : a u = true ∧ k = Function.update a u false := by by_contra hc; simp [hc] at hk
            have h2 : b v = true ∧ k = Function.update b v false := by by_contra hc; simp [hc] at hk
            have heq := h1.2.symm.trans h2.2
            refine ⟨h1.1, ?_, ?_, h2.1, ?_⟩
            · have := congrFun heq u; simpa [Function.update_of_ne huv] using this.symm
            · have := congrFun heq v; simpa [Function.update_of_ne (Ne.symm huv)] using this
            · intro r hru hrv
              have := congrFun heq r
              simpa [Function.update_of_ne hru, Function.update_of_ne hrv] using this
          have hda_eq_db : d a = d b := by
            simp only [jwHop, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              jwAnnihilate, Matrix.of_apply] at hne
            have hcases : (a p = true ∧ b p = false ∧ a q = false ∧ b q = true ∧
                ∀ r, r ≠ p → r ≠ q → a r = b r) ∨
              (a q = true ∧ b q = false ∧ a p = false ∧ b p = true ∧
                ∀ r, r ≠ q → r ≠ p → a r = b r) := by
              by_cases h1 : (∑ k, star (if a p = true ∧ k = Function.update a p false then jwSign p a else 0) *
                  (if b q = true ∧ k = Function.update b q false then jwSign q b else 0)) ≠ 0
              · exact Or.inl (hdir p q hpq h1)
              · push_neg at h1
                have h2 : (∑ k, star (if a q = true ∧ k = Function.update a q false then jwSign q a else 0) *
                    (if b p = true ∧ k = Function.update b p false then jwSign p b else 0)) ≠ 0 := by
                  intro hc; exact hne (by rw [h1, hc, add_zero])
                exact Or.inr (hdir q p hpq.symm h2)
            -- Compare `d a` and `d b` by splitting out `(α, s)` from bus sum and `(j α, s)` from bath sum
            have hbus_split : ∀ cfg : Fin (4 + 2 * n) → Bool,
                (∑ α' : Fin 2, ∑ s' : Fin 2, if cfg (busMode n α' s') = true then (j α').1 + 1 else 0) =
                (if cfg p = true then (j α).1 + 1 else 0) +
                (∑ α' : Fin 2, ∑ s' : Fin 2,
                  if (α', s') = (α, s) then 0 else if cfg (busMode n α' s') = true then (j α').1 + 1 else 0) := by
              intro cfg
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
              rw [add_assoc]; congr 1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), if_pos rfl, zero_add]
              congr 1
              · refine Finset.sum_congr rfl fun s' hs' => ?_
                rw [if_neg (fun h => Finset.ne_of_mem_erase hs' (congrArg Prod.snd h))]
              · refine Finset.sum_congr rfl fun α' hα' => Finset.sum_congr rfl fun s' _ => ?_
                rw [if_neg (fun h => Finset.ne_of_mem_erase hα' (congrArg Prod.fst h))]
            have hbath_split : ∀ cfg : Fin (4 + 2 * n) → Bool,
                (∑ k' : Fin n, ∑ s' : Fin 2, if cfg (bathMode n k' s') = true then k'.1 + 1 else 0) =
                (if cfg q = true then (j α).1 + 1 else 0) +
                (∑ k' : Fin n, ∑ s' : Fin 2,
                  if (k', s') = (j α, s) then 0 else if cfg (bathMode n k' s') = true then k'.1 + 1 else 0) := by
              intro cfg
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j α))]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
              rw [add_assoc]; congr 1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j α))]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), if_pos rfl, zero_add]
              congr 1
              · refine Finset.sum_congr rfl fun s' hs' => ?_
                rw [if_neg (fun h => Finset.ne_of_mem_erase hs' (congrArg Prod.snd h))]
              · refine Finset.sum_congr rfl fun k' hk' => Finset.sum_congr rfl fun s' _ => ?_
                rw [if_neg (fun h => Finset.ne_of_mem_erase hk' (congrArg Prod.fst h))]
            have hother_eq : ∀ (hrest : ∀ r, r ≠ p → r ≠ q → a r = b r),
                (∑ α' : Fin 2, ∑ s' : Fin 2,
                  if (α', s') = (α, s) then 0 else if a (busMode n α' s') = true then (j α').1 + 1 else 0) =
                (∑ α' : Fin 2, ∑ s' : Fin 2,
                  if (α', s') = (α, s) then 0 else if b (busMode n α' s') = true then (j α').1 + 1 else 0) ∧
                (∑ k' : Fin n, ∑ s' : Fin 2,
                  if (k', s') = (j α, s) then 0 else if a (bathMode n k' s') = true then k'.1 + 1 else 0) =
                (∑ k' : Fin n, ∑ s' : Fin 2,
                  if (k', s') = (j α, s) then 0 else if b (bathMode n k' s') = true then k'.1 + 1 else 0) := by
              intro hrest
              constructor
              · refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun s' _ => ?_
                by_cases h : (α', s') = (α, s)
                · simp [h]
                · simp only [h, ↓reduceIte]
                  have hrp : busMode n α' s' ≠ p := by
                    intro heq; have hv : 2 * α'.1 + s'.1 = 2 * α.1 + s.1 := congrArg Fin.val heq
                    fin_cases α' <;> fin_cases α <;> fin_cases s' <;> fin_cases s <;>
                      first | exact absurd rfl h | (simp only [Fin.val_zero, Fin.val_one] at hv; omega)
                  rw [hrest _ hrp (busMode_ne_bathMode n α' s' (j α) s)]
              · refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun s' _ => ?_
                by_cases h : (k', s') = (j α, s)
                · simp [h]
                · simp only [h, ↓reduceIte]
                  have hrq : bathMode n k' s' ≠ q := by
                    intro heq; have hv : 4 + 2 * k'.1 + s'.1 = 4 + 2 * (j α).1 + s.1 := congrArg Fin.val heq
                    have hs_eq : s' = s := by
                      fin_cases s' <;> fin_cases s <;>
                        first | rfl | (simp only [Fin.val_zero, Fin.val_one] at hv; omega)
                    subst hs_eq
                    have hk_eq : k'.1 = (j α).1 := by linarith [hv]
                    exact h (Prod.ext (Fin.ext hk_eq) rfl)
                  rw [hrest _ (busMode_ne_bathMode n α s k' s').symm hrq]
            rcases hcases with ⟨hap, hbp, haq, hbq, hrest⟩ | ⟨haq, hbq, hap, hbp, hrest⟩
            · obtain ⟨h1, h2⟩ := hother_eq hrest
              dsimp only [d]; rw [hbus_split a, hbus_split b, hbath_split a, hbath_split b, h1, h2]
              simp only [hap, hbp, haq, hbq, ↓reduceIte, Bool.false_eq_true]; omega
            · obtain ⟨h1, h2⟩ := hother_eq (fun r hrp hrq => hrest r hrq hrp)
              dsimp only [d]; rw [hbus_split a, hbus_split b, hbath_split a, hbath_split b, h1, h2]
              simp only [hap, hbp, haq, hbq, ↓reduceIte, Bool.false_eq_true]; omega
          rw [hda_eq_db, mul_comm]
      simp only [H_res, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun s _ => ?_
      rw [hcomm_hop_d α s]
    have hadd_re : H_tune n Δω j + H_res n 1 j + H_bath n Δω =
        (H_tune n Δω j + H_bath n Δω) + H_res n 1 j := by abel
    rw [hadd_re, fockEvol_add_commute _ _ hD_comm_res τ_swap, hD_one, Matrix.one_mul, hHres_sum]
    have hc_a : (jwHop (busMode n 0 0) (bathMode n (j 0) 0) +
        jwHop (busMode n 0 1) (bathMode n (j 0) 1) +
        jwHop (busMode n 1 0) (bathMode n (j 1) 0)) *
        jwHop (busMode n 1 1) (bathMode n (j 1) 1) =
        jwHop (busMode n 1 1) (bathMode n (j 1) 1) *
        (jwHop (busMode n 0 0) (bathMode n (j 0) 0) +
        jwHop (busMode n 0 1) (bathMode n (j 0) 1) +
        jwHop (busMode n 1 0) (bathMode n (j 1) 0)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, hc00_11, hc01_11, hc10_11]
    have hc_b : (jwHop (busMode n 0 0) (bathMode n (j 0) 0) +
        jwHop (busMode n 0 1) (bathMode n (j 0) 1)) *
        jwHop (busMode n 1 0) (bathMode n (j 1) 0) =
        jwHop (busMode n 1 0) (bathMode n (j 1) 0) *
        (jwHop (busMode n 0 0) (bathMode n (j 0) 0) +
        jwHop (busMode n 0 1) (bathMode n (j 0) 1)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, hc00_10, hc01_10]
    rw [fockEvol_add_commute _ _ hc_a τ_swap,
        fockEvol_add_commute _ _ hc_b τ_swap,
        fockEvol_add_commute _ _ hc00_01 τ_swap]
    have hstep : ∀ (α s : Fin 2),
        fockEvol (jwHop (busMode n α s) (bathMode n (j α) s)) τ_swap =
        jwSwap (busMode n α s) (bathMode n (j α) s) := by
      intro α s
      simpa [one_smul, mul_one, τ_swap] using
        fockEvol_jwHop_pi_div_two (busMode_ne_bathMode n α s (j α) s) (V := 1) (by norm_num)
    rw [hstep 0 0, hstep 0 1, hstep 1 0, hstep 1 1]
    rfl
  -- Exact algebraic identity: `(1 ⊗ S_r) * fockEvol (P1 ⊗ g h_bus) (θ/g) * (1 ⊗ S_r) = (1 ⊗ S_r²) * ctrlU (fockEvol h_bath θ)`
  have hS_herm : (H_tune n Δω j + H_res n 1 j + H_bath n Δω).IsHermitian :=
    ((H_tune_isHermitian n Δω j).add (H_res_isHermitian n 1 j)).add (H_bath_isHermitian n Δω)
  have hS_unit : S_rᴴ * S_r = 1 := by
    rw [← hS_fock]
    exact fockEvol_unitary_left _ hS_herm _
  have hS_unit_r : S_r * S_rᴴ = 1 := by
    rw [← hS_fock, fockEvol_conjTranspose _ hS_herm, ← fockEvol_add, add_neg_cancel, fockEvol_zero]
  have hideal_gate : fockEvol H_gate_pure τ_gate = ctrlU (fockEvol h_bus θ) := by
    have hscale : (I * (τ_gate : ℂ)) • (-H_gate_pure) =
        Matrix.kroneckerMap (· * ·) P1 ((I * (θ : ℂ)) • (-h_bus)) := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      have hgne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hg_pos)
      simp only [H_gate_pure, Matrix.smul_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul, τ_gate]
      push_cast; field_simp [hgne]
    unfold fockEvol heat
    rw [hscale]
    exact exp_kron_P1_eq_ctrlU ((I * (θ : ℂ)) • (-h_bus))
  have hconj_evol : S_rᴴ * fockEvol h_bus θ * S_r = fockEvol h_bath θ :=
    conj_fockEvol S_r h_bus θ hS_unit hS_unit_r
  have hblock_exact :
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) S_r *
      fockEvol H_gate_pure τ_gate *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) S_r =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (S_r * S_r) *
        ctrlU (fockEvol h_bath θ) := by
    rw [hideal_gate, ← hconj_evol]
    exact kron_swap_ctrlU_eq S_r (fockEvol h_bus θ) hS_unit_r
  -- Telescope the 3 sub-plateaus: swap-out (`≤ η/3`) + fast-gate (`≤ η/3`) + swap-in (`≤ η/3`)
  set U_sw := fockEvol H_swap τ_swap
  set U_sw_id := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) S_r
  set U_g := fockEvol H_gate_tot τ_gate
  set U_g_id := fockEvol H_gate_pure τ_gate
  have hHswap_herm : H_swap.IsHermitian :=
    kron_isHermitian Matrix.isHermitian_one
      (((H_tune_isHermitian n Δω j).add (H_hyb_isHermitian n 1)).add (H_bath_isHermitian n Δω))
  have hHgp_herm : H_gate_pure.IsHermitian := by
    have hP1 : P1.IsHermitian := by
      show P1ᴴ = P1; ext x y; fin_cases x <;> fin_cases y <;> simp [P1]
    have hgh : ((g : ℂ) • h_bus).IsHermitian := by
      show ((g : ℂ) • h_bus)ᴴ = (g : ℂ) • h_bus
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hhbus.eq]
    exact kron_isHermitian hP1 hgh
  have hUsw_err : ‖U_sw - U_sw_id‖ ≤ η / 3 := by
    have hkron : U_sw - U_sw_id =
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (fockEvol H_swap_fock τ_swap - S_r) := by
      dsimp only [U_sw, U_sw_id, H_swap]
      rw [fockEvol_one_kronecker]
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      simp [Matrix.kroneckerMap_apply, mul_sub]
    rw [hkron]
    calc ‖Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (fockEvol H_swap_fock τ_swap - S_r)‖
        ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖fockEvol H_swap_fock τ_swap - S_r‖ :=
          norm_kroneckerMap_le _ _
      _ ≤ 1 * (η / 3) := by
          refine mul_le_mul (norm_unitary_le_one 1 (by simp)) ?_ (norm_nonneg _) (by norm_num)
          rw [← hS_fock]
          exact le_trans (by simpa [τ_swap] using resonant_swap_rwa_bound n 1 Δω (by norm_num) hΔ_pos j) hrwa_le
      _ = η / 3 := one_mul _
  have hUg_err : ‖U_g - U_g_id‖ ≤ η / 3 := by
    have hcomm_add : H_gate_tot = H_gate_pure + H_swap := by dsimp only [H_gate_tot]; abel
    rw [show U_g = fockEvol (H_gate_pure + H_swap) τ_gate by rw [← hcomm_add]]
    exact le_trans (fockEvol_sub_norm_le H_gate_pure H_swap hHgp_herm hHswap_herm (by positivity)) hdrift_le
  have hUsw_n : ‖U_sw‖ ≤ 1 := norm_fockEvol_le_one H_swap hHswap_herm τ_swap
  have hUg_n : ‖U_g‖ ≤ 1 := norm_fockEvol_le_one H_gate_tot (hHswap_herm.add hHgp_herm) τ_gate
  have hUsw_id_n : ‖U_sw_id‖ ≤ 1 := by
    have hu : U_sw_idᴴ * U_sw_id = 1 := by
      dsimp only [U_sw_id]
      rw [kron_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hS_unit, Matrix.one_kronecker_one]
    exact norm_unitary_le_one U_sw_id hu
  have hUg_id_n : ‖U_g_id‖ ≤ 1 := norm_fockEvol_le_one H_gate_pure hHgp_herm τ_gate
  dsimp only
  rw [← hblock_exact]
  have htel : U_sw * U_g * U_sw - U_sw_id * U_g_id * U_sw_id =
      (U_sw - U_sw_id) * (U_g * U_sw) +
      U_sw_id * ((U_g - U_g_id) * U_sw) +
      (U_sw_id * U_g_id) * (U_sw - U_sw_id) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [htel]
  have h1 : ‖(U_sw - U_sw_id) * (U_g * U_sw)‖ ≤ η / 3 := by
    calc _ ≤ ‖U_sw - U_sw_id‖ * (‖U_g‖ * ‖U_sw‖) :=
          le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (η / 3) * (1 * 1) :=
          mul_le_mul hUsw_err (mul_le_mul hUg_n hUsw_n (norm_nonneg _) (by norm_num))
            (by positivity) (by positivity)
      _ = η / 3 := by ring
  have h2 : ‖U_sw_id * ((U_g - U_g_id) * U_sw)‖ ≤ η / 3 := by
    calc _ ≤ ‖U_sw_id‖ * (‖U_g - U_g_id‖ * ‖U_sw‖) :=
          le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ((η / 3) * 1) :=
          mul_le_mul hUsw_id_n (mul_le_mul hUg_err hUsw_n (norm_nonneg _) (by positivity))
            (by positivity) (by norm_num)
      _ = η / 3 := by ring
  have h3 : ‖(U_sw_id * U_g_id) * (U_sw - U_sw_id)‖ ≤ η / 3 := by
    calc _ ≤ (‖U_sw_id‖ * ‖U_g_id‖) * ‖U_sw - U_sw_id‖ :=
          le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1 * 1) * (η / 3) :=
          mul_le_mul (mul_le_mul hUsw_id_n hUg_id_n (norm_nonneg _) (by norm_num)) hUsw_err
            (norm_nonneg _) (by norm_num)
      _ = η / 3 := by ring
  calc ‖(U_sw - U_sw_id) * (U_g * U_sw) + U_sw_id * ((U_g - U_g_id) * U_sw) +
          (U_sw_id * U_g_id) * (U_sw - U_sw_id)‖
      ≤ ‖(U_sw - U_sw_id) * (U_g * U_sw)‖ + ‖U_sw_id * ((U_g - U_g_id) * U_sw)‖ +
        ‖(U_sw_id * U_g_id) * (U_sw - U_sw_id)‖ :=
        le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add h1 h2) h3
    _ = η := by ring


theorem single_gate_bus_bath_block_bound
    (n : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1)
    (h_bus : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)
    (hhbus : h_bus.IsHermitian)
    {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 < η) :
    ∃ (m_Δ : ℕ) (g : ℝ), 0 < m_Δ ∧ 0 < g ∧
      let Δω : ℝ := 4 * (m_Δ : ℝ)
      let τ_swap : ℝ := Real.pi / 2
      let τ_gate : ℝ := θ / g
      let S_r := busBathSwap n j
      let h_bath := S_rᴴ * h_bus * S_r
      let H_swap : Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω j + H_hyb n 1 + H_bath n Δω)
      let P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
      let H_gate_tot : Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
        H_swap + Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus)
      ‖fockEvol H_swap τ_swap * fockEvol H_gate_tot τ_gate * fockEvol H_swap τ_swap -
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (S_r * S_r) *
          ctrlU (fockEvol h_bath θ)‖ ≤ η := by
  -- 1. Choose `m_Δ : ℕ` so the RWA swap error is `≤ η / 3`
  set C_rwa : ℝ := 16 * (n : ℝ) * (1 + Real.pi * (8 + 4 * (n : ℝ)))
  have hCrwa_nn : 0 ≤ C_rwa := by positivity
  obtain ⟨m_Δ, hm_Δ⟩ := exists_nat_gt (max 1 (3 * C_rwa / (4 * η)))
  have hm_pos : 0 < m_Δ := by
    have : (1 : ℝ) < (m_Δ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_Δ
    exact_mod_cast (by linarith : (0 : ℝ) < (m_Δ : ℝ))
  set Δω : ℝ := 4 * (m_Δ : ℝ)
  have hΔ_pos : 0 < Δω := by positivity
  have hrwa_le : (16 * (n : ℝ) * 1 / Δω) * (1 + Real.pi * (8 + 4 * (n : ℝ))) ≤ η / 3 := by
    have hgt : 3 * C_rwa / (4 * η) < (m_Δ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_Δ
    have hmul : 3 * C_rwa < (m_Δ : ℝ) * (4 * η) := (div_lt_iff₀ (by positivity)).mp hgt
    have heq : (16 * (n : ℝ) * 1 / Δω) * (1 + Real.pi * (8 + 4 * (n : ℝ))) = C_rwa / (4 * (m_Δ : ℝ)) := by
      dsimp only [C_rwa, Δω]; ring
    rw [heq, div_le_iff₀ (by positivity)]
    linarith
  -- 2. Choose `g > 0` so the fast-gate Duhamel drift error `θ / g * ‖H_swap‖ ≤ η / 3`
  set H_swap_fock := H_tune n Δω j + H_hyb n 1 + H_bath n Δω
  set H_swap : Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) H_swap_fock
  set g : ℝ := max 1 (3 * θ * ‖H_swap‖ / η + 1)
  have hg_pos : 0 < g := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hdrift_le : (θ / g) * ‖H_swap‖ ≤ η / 3 := by
    have hgt : 3 * θ * ‖H_swap‖ / η < g := by
      have := le_max_right 1 (3 * θ * ‖H_swap‖ / η + 1); linarith
    have hmul : 3 * θ * ‖H_swap‖ < g * η := (div_lt_iff₀ hη).mp hgt
    have heq : (θ / g) * ‖H_swap‖ = (θ * ‖H_swap‖) / g := by ring
    rw [heq, div_le_iff₀ hg_pos]
    linarith
  exact ⟨m_Δ, g, hm_pos, hg_pos,
    single_gate_bus_bath_block_bound_explicit n j hj h_bus hhbus hθ hη m_Δ hm_pos g hg_pos hrwa_le hdrift_le⟩
private lemma ctrlU_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) : (ctrlU U)ᴴ * ctrlU U = 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases b1
  · simp [ctrlU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply, apply_ite star, eq_comm]
  · simp [ctrlU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply]
  · simp [ctrlU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply]
  · have h := congrFun (congrFun hU a2) b2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    simpa [ctrlU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using h

/-- Exact trace readout with empty-bus projector and commuting pair-parity unitary `W_par`:
    `Tr(((1 ⊗ W_par) * ctrlU U_bath)ᴴ * (X ⊗ 1) * ((1 ⊗ W_par) * ctrlU U_bath) * (X ⊗ P_bus0)) =
     2 * Re(Tr(U_bath * P_bus0))`. -/
theorem dqc1_ctrlU_parity_bus_readout {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W_par U_bath P_bus0 : Matrix ι ι ℂ)
    (hW : W_parᴴ * W_par = 1) (hP : P_bus0ᴴ = P_bus0) :
    let U_id := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_par * ctrlU U_bath
    let X_imp := Matrix.kroneckerMap (· * ·) pauliX (1 : Matrix ι ι ℂ)
    let Y_imp := Matrix.kroneckerMap (· * ·) pauliX P_bus0
    (U_idᴴ * X_imp * U_id * Y_imp).trace = ((2 : ℝ) * (U_bath * P_bus0).trace.re : ℂ) := by
  intro U_id X_imp Y_imp
  have hcancel : U_idᴴ * X_imp * U_id = (ctrlU U_bath)ᴴ * X_imp * ctrlU U_bath := by
    dsimp only [U_id, X_imp]
    have hcomm : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_parᴴ *
        Matrix.kroneckerMap (· * ·) pauliX (1 : Matrix ι ι ℂ) *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_par =
        Matrix.kroneckerMap (· * ·) pauliX (1 : Matrix ι ι ℂ) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_one, hW]
    have hWadj : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_par)ᴴ =
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_parᴴ := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
    rw [Matrix.conjTranspose_mul, hWadj]
    calc (ctrlU U_bath)ᴴ * Matrix.kroneckerMap (· * ·) 1 W_parᴴ *
            Matrix.kroneckerMap (· * ·) pauliX 1 *
            (Matrix.kroneckerMap (· * ·) 1 W_par * ctrlU U_bath)
        = (ctrlU U_bath)ᴴ *
            (Matrix.kroneckerMap (· * ·) 1 W_parᴴ * Matrix.kroneckerMap (· * ·) pauliX 1 *
              Matrix.kroneckerMap (· * ·) 1 W_par) * ctrlU U_bath := by
          simp only [Matrix.mul_assoc]
      _ = (ctrlU U_bath)ᴴ * Matrix.kroneckerMap (· * ·) pauliX 1 * ctrlU U_bath := by
          rw [hcomm]
  rw [hcancel]
  rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 : ∑ x : ι, ((ctrlU U_bath)ᴴ * X_imp * ctrlU U_bath * Y_imp) (0, x) (0, x) =
      (U_bath * P_bus0).trace := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ctrlU, X_imp, Y_imp, pauliX,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h1 : ∑ x : ι, ((ctrlU U_bath)ᴴ * X_imp * ctrlU U_bath * Y_imp) (1, x) (1, x) =
      (U_bathᴴ * P_bus0).trace := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ctrlU, X_imp, Y_imp, pauliX,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hconj : (U_bathᴴ * P_bus0).trace = starRingEnd ℂ (U_bath * P_bus0).trace := by
    have htr : (U_bathᴴ * P_bus0).trace = ((U_bath * P_bus0)ᴴ).trace := by
      rw [Matrix.conjTranspose_mul, hP, Matrix.trace_mul_comm]
    rw [htr, Matrix.trace_conjTranspose, Complex.star_def]
  simp only [Matrix.diag_apply] at h0 h1 ⊢
  rw [h0, h1, hconj, Complex.add_conj]
  push_cast; ring


/-- **Theorem 7 — Multi-Gate (`M`-Block) Impurity-Model Bus-to-Bath Circuit Assembly:**
    Given ANY `M`-gate 2-qubit circuit on `n` bath qubits (distinct target pairs `j r 0 ≠ j r 1`,
    Hermitian parity-even bus generators `h_bus r`, angles `θ r ≥ 0`) such that each swapped
    bath-qubit gate `U_bath_r = fockEvol (S_rᴴ h_bus_r S_r) (θ r)` commutes with every pair-parity
    `S_{r'}²` (automatic for all parity-even bath Pauli gates), and ANY target accuracy `η > 0`,
    there exist a SINGLE common bath frequency spacing `Δω = 4 m_Δ` (`V = 1`) and a SINGLE common
    fast-gate coupling `g > 0` such that the `M`-block product of `(swap-in, fast-gate, swap-out)`
    evolutions under `H_imp + H_hyb + H_bath` satisfies
    `‖U_blocks - (1_2 ⊗ₖ W_par) * ctrlU U_bath‖ ≤ η`,
    where `W_par = ∏_r S_r²` is unitary (`W_parᴴ * W_par = 1`) and cancels identically in the
    DQC1 trace readout `dqc1_ctrlU_parity_bus_readout`. -/
theorem multi_gate_bus_bath_circuit_bound
    (n M : ℕ) (hM : 0 < M)
    (j : Fin M → Fin 2 → Fin n) (hj : ∀ r : Fin M, j r 0 ≠ j r 1)
    (h_bus : Fin M → Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)
    (hhbus : ∀ r : Fin M, (h_bus r).IsHermitian)
    (θ : Fin M → ℝ) (hθ : ∀ r : Fin M, 0 ≤ θ r)
    (hpar_comm : ∀ r₁ r₂ : Fin M,
      let S₁ := busBathSwap n (j r₁)
      let S₂ := busBathSwap n (j r₂)
      let U₂ := fockEvol (S₂ᴴ * h_bus r₂ * S₂) (θ r₂)
      U₂ * (S₁ * S₁) = (S₁ * S₁) * U₂)
    {η : ℝ} (hη : 0 < η) :
    let η_step : ℝ := η / (M : ℝ)
    let C_rwa : ℝ := 16 * (n : ℝ) * (1 + Real.pi * (8 + 4 * (n : ℝ)))
    ∃ (m_Δ : ℕ) (g : ℝ), 0 < m_Δ ∧ 0 < g ∧
      m_Δ = Nat.ceil (max 1 (3 * C_rwa / (4 * η_step))) + 1 ∧
      let Δω : ℝ := 4 * (m_Δ : ℝ)
      let τ_swap : ℝ := Real.pi / 2
      let P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
      let H_swap : Fin M → Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
        fun r => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (H_tune n Δω (j r) + H_hyb n 1 + H_bath n Δω)
      let H_gate_tot : Fin M → Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
        fun r => H_swap r + Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus r)
      let U_block : Fin M → Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
        fun r => fockEvol (H_swap r) τ_swap * fockEvol (H_gate_tot r) (θ r / g) * fockEvol (H_swap r) τ_swap
      let W_par := gateProd M (fun r => busBathSwap n (j r) * busBathSwap n (j r))
      let U_bath := gateProd M (fun r =>
        fockEvol ((busBathSwap n (j r))ᴴ * h_bus r * busBathSwap n (j r)) (θ r))
      g = max 1 (3 * (∑ r : Fin M, θ r * ‖H_swap r‖) / η_step + 1) ∧
      W_parᴴ * W_par = 1 ∧
      ‖gateProd M U_block -
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_par * ctrlU U_bath‖ ≤ η := by
  -- Step 1: Pick a single `m_Δ` large enough for all `M` blocks (each error `≤ η / (3 M)`).
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set η_step : ℝ := η / (M : ℝ)
  have hηs_pos : 0 < η_step := div_pos hη hM_pos
  set C_rwa : ℝ := 16 * (n : ℝ) * (1 + Real.pi * (8 + 4 * (n : ℝ)))
  set m_Δ : ℕ := Nat.ceil (max 1 (3 * C_rwa / (4 * η_step))) + 1
  have hm_Δ : max 1 (3 * C_rwa / (4 * η_step)) < (m_Δ : ℝ) := by
    have h1 := Nat.le_ceil (max 1 (3 * C_rwa / (4 * η_step)))
    dsimp only [m_Δ]; push_cast; linarith
  have hm_pos : 0 < m_Δ := Nat.succ_pos _
  set Δω : ℝ := 4 * (m_Δ : ℝ)
  have hΔ_pos : 0 < Δω := by positivity
  -- Step 2: Pick a single `g > 0` large enough that `(θ r / g) * ‖H_swap r‖ ≤ η_step / 3` for all `r`.
  set H_swap : Fin M → Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
    fun r => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (H_tune n Δω (j r) + H_hyb n 1 + H_bath n Δω)
  set B_drift : ℝ := ∑ r : Fin M, θ r * ‖H_swap r‖
  set g : ℝ := max 1 (3 * B_drift / η_step + 1)
  have hg_pos : 0 < g := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨m_Δ, g, hm_pos, hg_pos, rfl, ?_⟩
  dsimp only
  set τ_swap : ℝ := Real.pi / 2
  set P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  set H_gate_tot : Fin M → Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
    fun r => H_swap r + Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus r)
  set U_block : Fin M → Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
    fun r => fockEvol (H_swap r) τ_swap * fockEvol (H_gate_tot r) (θ r / g) * fockEvol (H_swap r) τ_swap
  set S_sq : Fin M → Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
    fun r => busBathSwap n (j r) * busBathSwap n (j r)
  set U_b : Fin M → Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
    fun r => fockEvol ((busBathSwap n (j r))ᴴ * h_bus r * busBathSwap n (j r)) (θ r)
  set V_ideal : Fin M → Matrix (Fin 2 × (Fin (4 + 2 * n) → Bool)) (Fin 2 × (Fin (4 + 2 * n) → Bool)) ℂ :=
    fun r => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (S_sq r) * ctrlU (U_b r)
  -- Helper: each `busBathSwap n (j r)` is unitary
  have hS_unit : ∀ r : Fin M, (busBathSwap n (j r))ᴴ * busBathSwap n (j r) = 1 := by
    intro r
    have hu : ∀ p q : Fin (4 + 2 * n), p ≠ q → (jwSwap p q)ᴴ * jwSwap p q = 1 := by
      intro p q hpq
      have hS : jwSwap p q = fockEvol (jwHop p q) (Real.pi / 2) := by
        simpa [one_smul, mul_one] using (fockEvol_jwHop_pi_div_two hpq (V := 1) (by norm_num)).symm
      rw [hS]; exact fockEvol_unitary_left _ (jwHop_isHermitian p q) _
    unfold busBathSwap
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (jwSwap (busMode n 0 0) _)ᴴ, hu _ _ (busMode_ne_bathMode n 0 0 _ 0), Matrix.one_mul]
    rw [← Matrix.mul_assoc (jwSwap (busMode n 0 1) _)ᴴ, hu _ _ (busMode_ne_bathMode n 0 1 _ 1), Matrix.one_mul]
    rw [← Matrix.mul_assoc (jwSwap (busMode n 1 0) _)ᴴ, hu _ _ (busMode_ne_bathMode n 1 0 _ 0), Matrix.one_mul]
    exact hu _ _ (busMode_ne_bathMode n 1 1 _ 1)
  have hSsq_unit : ∀ r : Fin M, (S_sq r)ᴴ * S_sq r = 1 := by
    intro r; dsimp only [S_sq]
    calc (busBathSwap n (j r) * busBathSwap n (j r))ᴴ * (busBathSwap n (j r) * busBathSwap n (j r))
        = (busBathSwap n (j r))ᴴ * (((busBathSwap n (j r))ᴴ * busBathSwap n (j r)) * busBathSwap n (j r)) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hS_unit r, Matrix.one_mul, hS_unit r]
  have hW_unit : (gateProd M S_sq)ᴴ * gateProd M S_sq = 1 :=
    gateProd_unitary M S_sq hSsq_unit
  refine ⟨rfl, hW_unit, ?_⟩
  -- Factor `gateProd M V_ideal = (1_2 ⊗ gateProd M S_sq) * ctrlU (gateProd M U_b)` using `hpar_comm`
  have hfactor : ∀ (k : ℕ) (hk : k ≤ M),
      gateProd k (fun i : Fin k => V_ideal ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (gateProd k (fun i : Fin k => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)) *
      ctrlU (gateProd k (fun i : Fin k => U_b ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases b1 <;> simp [gateProd, ctrlU, Matrix.one_apply, Matrix.kroneckerMap_apply]
    | succ k ih =>
      intro hk
      have hk' : k ≤ M := Nat.le_of_succ_le hk
      let r : Fin M := ⟨k, hk⟩
      have hcomm_ctrl : ∀ W : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ,
          U_b r * W = W * U_b r →
          ctrlU (U_b r) * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W =
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W * ctrlU (U_b r) := by
        intro W hW
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        fin_cases a1 <;> fin_cases b1
        · simp [ctrlU, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
        · simp [ctrlU, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
        · simp [ctrlU, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
        · simp [ctrlU, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
          exact congrFun (congrFun hW a2) b2
      have hW_comm_Ur : U_b r * gateProd k (fun i : Fin k => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩) =
          gateProd k (fun i : Fin k => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩) * U_b r := by
        have hgen : ∀ (m : ℕ) (hm : m ≤ M),
            U_b r * gateProd m (fun i : Fin m => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) =
            gateProd m (fun i : Fin m => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) * U_b r := by
          intro m
          induction m with
          | zero => intro _; simp [gateProd]
          | succ m ihm =>
            intro hm
            have hm' : m ≤ M := Nat.le_of_succ_le hm
            change U_b r * (S_sq ⟨m, hm⟩ * gateProd m (fun i : Fin m => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩)) =
              (S_sq ⟨m, hm⟩ * gateProd m (fun i : Fin m => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩)) * U_b r
            rw [← Matrix.mul_assoc, hpar_comm ⟨m, hm⟩ r, Matrix.mul_assoc, ihm hm', ← Matrix.mul_assoc]
        exact hgen k hk'
      have hctrl_mul : ∀ A B : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ,
          ctrlU A * ctrlU B = ctrlU (A * B) := by
        intro A B
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        fin_cases a1 <;> fin_cases b1 <;>
          simp [ctrlU, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
      change V_ideal r * gateProd k (fun i : Fin k => V_ideal ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩) = _
      rw [ih hk']
      dsimp only [V_ideal]
      calc Matrix.kroneckerMap (· * ·) 1 (S_sq r) * ctrlU (U_b r) *
              (Matrix.kroneckerMap (· * ·) 1 (gateProd k (fun i : Fin k => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩)) *
                ctrlU (gateProd k (fun i : Fin k => U_b ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩)))
          = Matrix.kroneckerMap (· * ·) 1 (S_sq r) *
              (ctrlU (U_b r) *
                Matrix.kroneckerMap (· * ·) 1 (gateProd k (fun i : Fin k => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩))) *
              ctrlU (gateProd k (fun i : Fin k => U_b ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩)) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.kroneckerMap (· * ·) 1 (S_sq r) *
              (Matrix.kroneckerMap (· * ·) 1 (gateProd k (fun i : Fin k => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩)) *
                ctrlU (U_b r)) *
              ctrlU (gateProd k (fun i : Fin k => U_b ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩)) := by
            rw [hcomm_ctrl _ hW_comm_Ur]
        _ = (Matrix.kroneckerMap (· * ·) 1 (S_sq r) *
              Matrix.kroneckerMap (· * ·) 1 (gateProd k (fun i : Fin k => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩))) *
              (ctrlU (U_b r) * ctrlU (gateProd k (fun i : Fin k => U_b ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩))) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.kroneckerMap (· * ·) 1 (S_sq r * gateProd k (fun i : Fin k => S_sq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩)) *
              ctrlU (U_b r * gateProd k (fun i : Fin k => U_b ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩)) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hctrl_mul]
  rw [← hfactor M (le_refl M)]
  -- Telescope `‖gateProd M U_block - gateProd M V_ideal‖ ≤ ∑ r, ‖U_block r - V_ideal r‖ ≤ M * η_step = η`
  have htel : ∀ (k : ℕ) (hk : k ≤ M),
      (∀ r : Fin M, ‖U_block r‖ ≤ 1) → (∀ r : Fin M, ‖V_ideal r‖ ≤ 1) →
      (∀ r : Fin M, ‖U_block r - V_ideal r‖ ≤ η_step) →
      ‖gateProd k (fun i : Fin k => U_block ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) -
        gateProd k (fun i : Fin k => V_ideal ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)‖ ≤
        (k : ℝ) * η_step := by
    intro k
    induction k with
    | zero => intro _ _ _ _; simp [gateProd]
    | succ k ih =>
      intro hk hUn hVn herr
      have hk' : k ≤ M := Nat.le_of_succ_le hk
      let r : Fin M := ⟨k, hk⟩
      set A := gateProd k (fun i : Fin k => U_block ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩)
      set B := gateProd k (fun i : Fin k => V_ideal ⟨i.1, Nat.lt_of_lt_of_le i.2 hk'⟩)
      have hB_norm : ‖B‖ ≤ 1 := by
        have hgen : ∀ (m : ℕ) (hm : m ≤ M),
            ‖gateProd m (fun i : Fin m => V_ideal ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)‖ ≤ 1 := by
          intro m
          induction m with
          | zero => intro _; simp [gateProd]
          | succ m ihm =>
            intro hm
            have hm' : m ≤ M := Nat.le_of_succ_le hm
            change ‖V_ideal ⟨m, hm⟩ * gateProd m (fun i : Fin m => V_ideal ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩)‖ ≤ 1
            calc _ ≤ ‖V_ideal ⟨m, hm⟩‖ * ‖gateProd m (fun i : Fin m => V_ideal ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩)‖ :=
                  norm_mul_le _ _
              _ ≤ 1 * 1 := mul_le_mul (hVn ⟨m, hm⟩) (ihm hm') (norm_nonneg _) (by norm_num)
              _ = 1 := one_mul 1
        exact hgen k hk'
      change ‖U_block r * A - V_ideal r * B‖ ≤ ((k + 1 : ℕ) : ℝ) * η_step
      have hsp : U_block r * A - V_ideal r * B = U_block r * (A - B) + (U_block r - V_ideal r) * B := by
        rw [Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [hsp]
      calc ‖U_block r * (A - B) + (U_block r - V_ideal r) * B‖
          ≤ ‖U_block r‖ * ‖A - B‖ + ‖U_block r - V_ideal r‖ * ‖B‖ :=
            le_trans (norm_add_le _ _) (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ 1 * ((k : ℝ) * η_step) + η_step * 1 :=
            add_le_add
              (mul_le_mul (hUn r) (ih hk' hUn hVn herr) (norm_nonneg _) (by norm_num))
              (mul_le_mul (herr r) hB_norm (norm_nonneg _) (le_of_lt hηs_pos))
        _ = ((k + 1 : ℕ) : ℝ) * η_step := by push_cast; ring
  have hUn : ∀ r : Fin M, ‖U_block r‖ ≤ 1 := by
    intro r
    have hHs : (H_swap r).IsHermitian :=
      kron_isHermitian Matrix.isHermitian_one
        (((H_tune_isHermitian n Δω (j r)).add (H_hyb_isHermitian n 1)).add (H_bath_isHermitian n Δω))
    have hHg : (H_gate_tot r).IsHermitian := by
      refine hHs.add (kron_isHermitian ?_ ?_)
      · show P1ᴴ = P1; ext x y; fin_cases x <;> fin_cases y <;> simp [P1]
      · show ((g : ℂ) • h_bus r)ᴴ = (g : ℂ) • h_bus r
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hhbus r).eq]
    calc ‖U_block r‖
        ≤ ‖fockEvol (H_swap r) τ_swap‖ * ‖fockEvol (H_gate_tot r) (θ r / g)‖ * ‖fockEvol (H_swap r) τ_swap‖ :=
          le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (norm_fockEvol_le_one _ hHs _) (norm_fockEvol_le_one _ hHg _)
            (norm_nonneg _) (by norm_num)) (norm_fockEvol_le_one _ hHs _) (norm_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hVn : ∀ r : Fin M, ‖V_ideal r‖ ≤ 1 := by
    intro r
    have hUb_unit : (U_b r)ᴴ * U_b r = 1 := by
      have hh : ((busBathSwap n (j r))ᴴ * h_bus r * busBathSwap n (j r)).IsHermitian := by
        show ((busBathSwap n (j r))ᴴ * h_bus r * busBathSwap n (j r))ᴴ = _
        simp [Matrix.conjTranspose_mul, (hhbus r).eq, Matrix.mul_assoc]
      exact fockEvol_unitary_left _ hh _
    have hV_unit : (V_ideal r)ᴴ * V_ideal r = 1 := by
      dsimp only [V_ideal]
      have h1 : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (S_sq r))ᴴ *
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (S_sq r) = 1 := by
        rw [kron_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, hSsq_unit r, Matrix.one_kronecker_one]
      have h2 : (ctrlU (U_b r))ᴴ * ctrlU (U_b r) = 1 := ctrlU_unitary hUb_unit
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Matrix.kroneckerMap _ _ _),
          h1, Matrix.one_mul, h2]
    exact norm_unitary_le_one _ hV_unit
  have hstep_err : ∀ r : Fin M, ‖U_block r - V_ideal r‖ ≤ η_step := by
    intro r
    -- Same 3-term telescope as `single_gate_bus_bath_block_bound` with our common `m_Δ` and `g`
    have hrwa_le : (16 * (n : ℝ) * 1 / Δω) * (1 + Real.pi * (8 + 4 * (n : ℝ))) ≤ η_step / 3 := by
      have hgt : 3 * C_rwa / (4 * η_step) < (m_Δ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_Δ
      have hmul : 3 * C_rwa < (m_Δ : ℝ) * (4 * η_step) := (div_lt_iff₀ (by positivity)).mp hgt
      have heq : (16 * (n : ℝ) * 1 / Δω) * (1 + Real.pi * (8 + 4 * (n : ℝ))) = C_rwa / (4 * (m_Δ : ℝ)) := by
        dsimp only [C_rwa, Δω]; ring
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    have hdrift_le : (θ r / g) * ‖H_swap r‖ ≤ η_step / 3 := by
      have hle_sum : θ r * ‖H_swap r‖ ≤ B_drift :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hθ i) (norm_nonneg _)) (Finset.mem_univ r)
      have hgt : 3 * B_drift / η_step < g := by
        have := le_max_right 1 (3 * B_drift / η_step + 1); linarith
      have hmul : 3 * B_drift < g * η_step := (div_lt_iff₀ hηs_pos).mp hgt
      have heq : (θ r / g) * ‖H_swap r‖ = (θ r * ‖H_swap r‖) / g := by ring
      rw [heq, div_le_iff₀ hg_pos]
      linarith
    exact single_gate_bus_bath_block_bound_explicit n (j r) (hj r) (h_bus r) (hhbus r)
      (hθ r) hηs_pos m_Δ hm_pos g hg_pos hrwa_le hdrift_le
  have hfin := htel M (le_refl M) hUn hVn hstep_err
  have hMη : (M : ℝ) * η_step = η := by
    dsimp only [η_step]
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    field_simp [hMne]
  rw [hMη] at hfin
  exact hfin

/-- Flattens a `3 * M`-step `gateProd` into an `M`-block `gateProd` of 3-step blocks
    `V(3r+2) * V(3r+1) * V(3r)`. -/
lemma gateProd_three_mul {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (M : ℕ) (V : Fin (3 * M) → Matrix ι ι ℂ),
      gateProd (3 * M) V =
        gateProd M (fun r : Fin M =>
          V ⟨3 * r.1 + 2, by omega⟩ * V ⟨3 * r.1 + 1, by omega⟩ * V ⟨3 * r.1, by omega⟩)
  | 0, _ => by simp [gateProd]
  | M + 1, V => by
    have h3 : 3 * (M + 1) = 3 * M + 3 := by omega
    have hstep : ∀ (k : ℕ) (W : Fin (k + 3) → Matrix ι ι ℂ),
        gateProd (k + 3) W =
          (W ⟨k + 2, by omega⟩ * W ⟨k + 1, by omega⟩ * W ⟨k, by omega⟩) *
            gateProd k (fun i : Fin k => W ⟨i.1, by omega⟩) := by
      intro k W
      simp only [gateProd, Fin.last, Fin.castSucc, Fin.castAdd, Fin.val_mk, Matrix.mul_assoc]
      rfl
    have hV_eq : gateProd (3 * (M + 1)) V =
        (V ⟨3 * M + 2, by omega⟩ * V ⟨3 * M + 1, by omega⟩ * V ⟨3 * M, by omega⟩) *
          gateProd (3 * M) (fun i : Fin (3 * M) => V ⟨i.1, by omega⟩) := by
      exact hstep (3 * M) V
    rw [hV_eq, gateProd_three_mul M (fun i : Fin (3 * M) => V ⟨i.1, by omega⟩)]
    rfl

/-- Elementary trace bound: `‖M.trace‖ ≤ |ι| * ‖M‖` for any finite-dimensional matrix `M`. -/
private lemma norm_trace_le_card_mul_opNorm' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    ‖M.trace‖ ≤ (Fintype.card ι : ℝ) * ‖M‖ := by
  rw [Matrix.trace]
  calc ‖∑ d : ι, M d d‖
      ≤ ∑ d : ι, ‖M d d‖ := norm_sum_le _ _
    _ ≤ ∑ _d : ι, ‖M‖ := Finset.sum_le_sum fun d _ => by
        have hdiag : M d d = @inner ℂ _ _ (fockBasisVec d) (Matrix.toEuclideanLin M (fockBasisVec d)) := by
          rw [PiLp.inner_apply, Finset.sum_eq_single d]
          · rw [RCLike.inner_apply]
            have hfd : fockBasisVec d d = 1 := by simp [fockBasisVec]
            rw [hfd, map_one, mul_one]
            change M d d = (M *ᵥ (fockBasisVec d).ofLp) d
            simp [Matrix.mulVec, dotProduct, fockBasisVec]
          · intro d' _ hd'; simp [fockBasisVec, hd']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdiag]
        have hfd : ‖fockBasisVec d‖ = 1 := norm_fockBasisVec d
        calc ‖@inner ℂ _ _ (fockBasisVec d) (Matrix.toEuclideanLin M (fockBasisVec d))‖
            ≤ ‖fockBasisVec d‖ * ‖Matrix.toEuclideanLin M (fockBasisVec d)‖ := norm_inner_le_norm _ _
          _ ≤ 1 * (‖M‖ * ‖fockBasisVec d‖) := by
              rw [hfd]
              have hmv : ‖Matrix.toEuclideanLin M (fockBasisVec d)‖ ≤ ‖M‖ * 1 := by
                change ‖WithLp.toLp 2 (M *ᵥ (fockBasisVec d).ofLp)‖ ≤ ‖M‖ * 1
                simpa [hfd] using Matrix.l2_opNorm_mulVec M (fockBasisVec d).ofLp
              exact mul_le_mul_of_nonneg_left hmv (by norm_num)
          _ = ‖M‖ := by rw [hfd]; ring
    _ = (Fintype.card ι : ℝ) * ‖M‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Theorem 7 — Complete End-to-End Fermionic Impurity-Model DQC1 Trace-Readout Closure:**
    Connects the **literal** fermionic quantum impurity model
    `H_tot = H_imp + H_hyb + H_bath` on `Fin L × Fin 2 × (Fin (4 + 2 * n) → Bool)`—where:
    - `H_imp = H_clk + ∑ k : Fin (3 * M), P_{S_k} ⊗ G_imp k` acts **strictly locally** on
      `(clock, q_0, 4-mode bus)` (zero direct bath interactions),
    - `H_hyb = 1_L ⊗ (1_2 ⊗ H_hyb n 1)` is **always-on** quadratic bus-bath hopping,
    - `H_bath = 1_L ⊗ (1_2 ⊗ H_bath n Δω)` is **always-on** quadratic bath mode Hamiltonian,
    - `A_tot = 1_L ⊗ (X_{q_0} ⊗ 1)` and `B_tot = |ψ_clk⟩⟨ψ_clk| ⊗ (X_{q_0} ⊗ P_{bus=0})` are
      **strictly impurity-only** observables,
    directly to the normalized infinite-temperature (`β = 0`) trace correlator `C_{AB}(T)` and
    proves that for ANY `M`-gate parity-even circuit `U_bath` on the `2n`-mode bath and ANY
    target additive precision `ε > 0`, there exist explicit finite parameters `(m_Δ, g, L, W, m₀, J, x₀, T, S)`
    such that
    `‖(16 * L : ℂ) * C_{AB}(T) - Re(Tr(U_bath * P_{bus=0})) / 4^n‖ ≤ ε`,
    with **ZERO** remaining assumptions (zero RWA assumption, zero clock assumption, zero
    impurity-correlator reduction assumption). -/
theorem theorem_seven_full_impurity_dqc1_closure
    (n M : ℕ) (hM : 0 < M)
    (j : Fin M → Fin 2 → Fin n) (hj : ∀ r : Fin M, j r 0 ≠ j r 1)
    (h_bus : Fin M → Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)
    (hhbus : ∀ r : Fin M, (h_bus r).IsHermitian)
    (θ : Fin M → ℝ) (hθ : ∀ r : Fin M, 0 ≤ θ r)
    (hpar_comm : ∀ r₁ r₂ : Fin M,
      let S₁ := busBathSwap n (j r₁)
      let S₂ := busBathSwap n (j r₂)
      let U₂ := fockEvol (S₂ᴴ * h_bus r₂ * S₂) (θ r₂)
      U₂ * (S₁ * S₁) = (S₁ * S₁) * U₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m_Δ : ℕ) (g : ℝ) (L W : ℕ) (hL : 0 < L) (hW : 0 < W) (m₀ : Fin L) (J x₀ T : ℝ)
      (S : Fin (3 * M) → Finset (Fin L)),
      0 < m_Δ ∧ 0 < g ∧ 0 < J ∧ 0 ≤ T ∧
      (∀ a b : Fin (3 * M), a ≠ b → Disjoint (S a) (S b)) ∧
      let Δω : ℝ := 4 * (m_Δ : ℝ)
      let D := Fin 2 × (Fin (4 + 2 * n) → Bool)
      let P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
      let G_imp : Fin (3 * M) → Matrix D D ℂ := fun k =>
        let r : Fin M := ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
        if k.1 % 3 = 1 then
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r)) +
          Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus r)
        else
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r))
      let H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ)
      let H_imp := H_clk + ∑ k : Fin (3 * M), Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)
      let H_hyb_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_hyb n 1))
      let H_bath_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_bath n Δω))
      let H_tot := H_imp + H_hyb_tot + H_bath_tot
      let ψ_clk := fejerUnit L W m₀ x₀
      let A_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) pauliX (1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ))
      let B_tot := Matrix.kroneckerMap (· * ·) (clockProj ψ_clk)
        (Matrix.kroneckerMap (· * ·) pauliX (P_bus0 n))
      let C_AB := (((L * Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ *
        ((fockEvol H_tot T)ᴴ * A_tot * fockEvol H_tot T * B_tot).trace
      let U_bath := gateProd M (fun r =>
        fockEvol ((busBathSwap n (j r))ᴴ * h_bus r * busBathSwap n (j r)) (θ r))
      ‖(16 * (L : ℝ) : ℂ) * C_AB -
        ((((U_bath * P_bus0 n).trace.re / (4 : ℝ) ^ n : ℝ) : ℂ))‖ ≤ ε := by
  -- Step 1: Choose `(m_Δ, g)` via `multi_gate_bus_bath_circuit_bound` with `η = ε / 64`.
  obtain ⟨m_Δ, g, hm_pos, hg_pos, _, _, hWpar_unit, hcirc_err⟩ :=
    multi_gate_bus_bath_circuit_bound n M hM j hj h_bus hhbus θ hθ hpar_comm (η := ε / 64) (by linarith)
  dsimp only at hWpar_unit hcirc_err
  set Δω : ℝ := 4 * (m_Δ : ℝ)
  set τ_swap : ℝ := Real.pi / 2
  set P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  set D := Fin 2 × (Fin (4 + 2 * n) → Bool)
  set H_bg : Matrix D D ℂ :=
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_hyb n 1 + H_bath n Δω)
  have hBgHerm : H_bg.IsHermitian :=
    kron_isHermitian Matrix.isHermitian_one ((H_hyb_isHermitian n 1).add (H_bath_isHermitian n Δω))
  set G_imp : Fin (3 * M) → Matrix D D ℂ := fun k =>
    let r : Fin M := ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    if k.1 % 3 = 1 then
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r)) +
      Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus r)
    else
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r))
  have hGherm : ∀ k : Fin (3 * M), (G_imp k).IsHermitian := by
    intro k
    dsimp only [G_imp]
    split_ifs
    · apply Matrix.IsHermitian.add
      · show (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) _ )ᴴ = _
        simp only [kron_conjTranspose, Matrix.conjTranspose_one, (H_tune_isHermitian n Δω _).eq]
      · show (Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus _))ᴴ = _
        have hP1 : P1ᴴ = P1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [P1]
        have hgh : ((g : ℂ) • h_bus ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)ᴴ =
            (g : ℂ) • h_bus ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩ := by
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hhbus _).eq]
        simp only [kron_conjTranspose, hP1, hgh]
    · show (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) _ )ᴴ = _
      simp only [kron_conjTranspose, Matrix.conjTranspose_one, (H_tune_isHermitian n Δω _).eq]
  set t_step : Fin (3 * M) → ℝ := fun k =>
    let r : Fin M := ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    if k.1 % 3 = 1 then θ r / g else τ_swap
  have ht_nn : ∀ k : Fin (3 * M), 0 ≤ t_step k := by
    intro k; dsimp only [t_step]; split_ifs
    · exact div_nonneg (hθ _) (le_of_lt hg_pos)
    · dsimp only [τ_swap]; positivity
  set X_imp : Matrix D D ℂ :=
    Matrix.kroneckerMap (· * ·) pauliX (1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)
  set Y_imp : Matrix D D ℂ := Matrix.kroneckerMap (· * ·) pauliX (P_bus0 n)
  have hpauliX_norm : ‖pauliX‖ ≤ 1 := by
    have hu : pauliXᴴ * pauliX = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    exact norm_unitary_le_one pauliX hu
  have hPbus0_norm : ‖P_bus0 n‖ ≤ 1 := by
    refine le_trans (schur_test_opNorm_le (P_bus0 n) (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
    · intro a; rw [Finset.sum_eq_single a]
      · simp only [P_bus0, Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> norm_num
      · intro b _ hba; simp [P_bus0, Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b; rw [Finset.sum_eq_single b]
      · simp only [P_bus0, Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> norm_num
      · intro a _ hab; simp [P_bus0, hab]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hX_norm : ‖X_imp‖ ≤ 1 := by
    calc ‖X_imp‖ ≤ ‖pauliX‖ * ‖(1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)‖ :=
          norm_kroneckerMap_le _ _
      _ ≤ 1 * 1 := mul_le_mul hpauliX_norm (norm_unitary_le_one 1 (by simp)) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hY_norm : ‖Y_imp‖ ≤ 1 := by
    calc ‖Y_imp‖ ≤ ‖pauliX‖ * ‖P_bus0 n‖ := norm_kroneckerMap_le _ _
      _ ≤ 1 * 1 := mul_le_mul hpauliX_norm hPbus0_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  -- Step 2: Apply `theorem_seven_explicit_beta_zero_correlator_with_bg` with precision `ε / 32`.
  obtain ⟨L, W, hL, hW, m₀, J, x₀, T, S, hJ, hT, hdisj, _, _, _, _, hcorr⟩ :=
    theorem_seven_explicit_beta_zero_correlator_with_bg G_imp hGherm H_bg hBgHerm t_step ht_nn
      X_imp Y_imp hX_norm hY_norm (ε := ε / 32) (by linarith)
  refine ⟨m_Δ, g, L, W, hL, hW, m₀, J, x₀, T, S, hm_pos, hg_pos, hJ, hT, hdisj, ?_⟩
  dsimp only at hcorr ⊢
  -- Step 3: Verify `H_imp + H_hyb_tot + H_bath_tot` equals the `H_tot` in `hcorr`.
  have hHbg_split :
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_hyb n 1)) +
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_bath n Δω)) := by
    ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    simp only [H_bg, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  have hH_comb :
      (Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ) +
        ∑ k : Fin (3 * M),
          Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_hyb n 1)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_bath n Δω)) =
      (Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ) +
        ∑ k : Fin (3 * M),
          Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg := by
    rw [hHbg_split]; abel
  rw [hH_comb]
  -- Step 4: Identify `gateProd (3 * M) (fun k => fockEvol (G_imp k + H_bg) (t_step k))` with `gateProd M U_block`.
  set H_swap : Fin M → Matrix D D ℂ := fun r =>
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (H_tune n Δω (j r) + H_hyb n 1 + H_bath n Δω)
  set H_gate_tot : Fin M → Matrix D D ℂ := fun r =>
    H_swap r + Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus r)
  set U_block : Fin M → Matrix D D ℂ := fun r =>
    fockEvol (H_swap r) τ_swap * fockEvol (H_gate_tot r) (θ r / g) * fockEvol (H_swap r) τ_swap
  set U_circ := gateProd (3 * M) (fun k => fockEvol (G_imp k + H_bg) (t_step k))
  have hUcirc_eq : U_circ = gateProd M U_block := by
    dsimp only [U_circ]
    rw [gateProd_three_mul M]
    refine congrArg (gateProd M) (funext fun r => ?_)
    have h0_div : (3 * r.1) / 3 = r.1 := by omega
    have h1_div : (3 * r.1 + 1) / 3 = r.1 := by omega
    have h2_div : (3 * r.1 + 2) / 3 = r.1 := by omega
    have h0_mod : (3 * r.1) % 3 = 0 := by omega
    have h1_mod : (3 * r.1 + 1) % 3 = 1 := by omega
    have h2_mod : (3 * r.1 + 2) % 3 = 2 := by omega
    have hG_swap : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r)) + H_bg =
        H_swap r := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      simp only [H_bg, H_swap, Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
    have hG_gate : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r)) +
        Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus r)) + H_bg = H_gate_tot r := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      simp only [H_bg, H_gate_tot, H_swap, Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
    have hr0 : (⟨(3 * r.1) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin M) = r := Fin.ext h0_div
    have hr1 : (⟨(3 * r.1 + 1) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin M) = r := Fin.ext h1_div
    have hr2 : (⟨(3 * r.1 + 2) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin M) = r := Fin.ext h2_div
    dsimp only [G_imp, t_step, U_block]
    simp only [h0_mod, h1_mod, h2_mod, hr0, hr1, hr2, ↓reduceIte, Nat.zero_ne_one, Nat.reduceEqDiff,
      hG_swap, hG_gate]
  -- Step 5: Compute `Fintype.card D = 32 * 4 ^ n` and combine `hcorr` + `hcirc_err` + `dqc1_ctrlU_parity_bus_readout`.
  have hcardD : (Fintype.card D : ℝ) = 32 * (4 : ℝ) ^ n := by
    have h1 : Fintype.card D = 2 * 2 ^ (4 + 2 * n) := by
      simp [D, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [h1, pow_add, pow_mul]
    norm_num
    push_cast; ring
  have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  set W_par := gateProd M (fun r => busBathSwap n (j r) * busBathSwap n (j r))
  set U_bath := gateProd M (fun r =>
    fockEvol ((busBathSwap n (j r))ᴴ * h_bus r * busBathSwap n (j r)) (θ r))
  set U_ideal := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_par * ctrlU U_bath
  have hP_herm : (P_bus0 n)ᴴ = P_bus0 n := by
    ext a b
    simp only [P_bus0, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hab : b = a
    · subst hab; by_cases h : ∀ α s, b (busMode n α s) = false <;> simp [h]
    · simp [hab, Ne.symm hab]
  have hreadout := dqc1_ctrlU_parity_bus_readout W_par U_bath (P_bus0 n) hWpar_unit hP_herm
  -- `16 * |D|⁻¹ * Tr(U_idealᴴ * X_imp * U_ideal * Y_imp) = Re(Tr(U_bath * P_bus0)) / 4^n`
  have hideal_val :
      (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_idealᴴ * X_imp * U_ideal * Y_imp).trace) =
        (((U_bath * P_bus0 n).trace.re / (4 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [hreadout, hcardD]
    have hne : ((4 : ℝ) ^ n : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h4n_pos
    push_cast
    field_simp [hne]
    ring
  -- Step 5a: Clock correlator error scaled by 16 is `≤ ε / 2`
  set C_AB := (((L * Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ *
    ((fockEvol (Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ) +
      (∑ k : Fin (3 * M), Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)) +
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg) T)ᴴ *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp *
      fockEvol (Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ) +
        (∑ k : Fin (3 * M), Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg) T *
      Matrix.kroneckerMap (· * ·) (clockProj (fejerUnit L W m₀ x₀)) Y_imp).trace
  have herr_clk :
      ‖(16 * (L : ℝ) : ℂ) * C_AB -
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace)‖ ≤ ε / 2 := by
    have hfac : (16 * (L : ℝ) : ℂ) * C_AB -
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace) =
        (16 : ℂ) * (((L : ℝ) : ℂ) * C_AB -
          (((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace) := by
      push_cast; ring
    rw [hfac, norm_mul]
    have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
    rw [h16]
    calc 16 * ‖((L : ℝ) : ℂ) * C_AB -
          (((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace‖
        ≤ 16 * (ε / 32) := mul_le_mul_of_nonneg_left hcorr (by norm_num)
      _ = ε / 2 := by ring
  -- Step 5b: RWA + fast-gate trace perturbation is `≤ 32 * ‖U_circ - U_ideal‖ ≤ ε / 2`
  have hUcirc_n : ‖U_circ‖ ≤ 1 := by
    have hu : U_circᴴ * U_circ = 1 :=
      gateProd_unitary (3 * M) _ (fun k => fockEvol_unitary_left _ ((hGherm k).add hBgHerm) _)
    exact norm_unitary_le_one U_circ hu
  have hUideal_n : ‖U_ideal‖ ≤ 1 := by
    have hUb_unit : U_bathᴴ * U_bath = 1 := by
      refine gateProd_unitary M _ fun r => fockEvol_unitary_left _ ?_ _
      show ((busBathSwap n (j r))ᴴ * h_bus r * busBathSwap n (j r))ᴴ = _
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hhbus r).eq, Matrix.mul_assoc]
    have hctrl_unit : (ctrlU U_bath)ᴴ * ctrlU U_bath = 1 := ctrlU_unitary hUb_unit
    have h1W_unit : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_par)ᴴ *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_par = 1 := by
      rw [kron_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, hWpar_unit, Matrix.one_kronecker_one]
    have hu : U_idealᴴ * U_ideal = 1 := by
      dsimp only [U_ideal]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.kroneckerMap _ _ _)ᴴ,
          h1W_unit, Matrix.one_mul, hctrl_unit]
    exact norm_unitary_le_one U_ideal hu
  have hdiff_op : ‖U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp‖ ≤
      2 * (ε / 64) := by
    have hsplit : U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp =
        (U_circ - U_ideal)ᴴ * (X_imp * U_circ * Y_imp) +
        (U_idealᴴ * X_imp) * ((U_circ - U_ideal) * Y_imp) := by
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [hsplit]
    have hUerr : ‖U_circ - U_ideal‖ ≤ ε / 64 := by rw [hUcirc_eq]; exact hcirc_err
    have hUerr_h : ‖(U_circ - U_ideal)ᴴ‖ ≤ ε / 64 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact hUerr
    have hUideal_h : ‖U_idealᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUideal_n
    have ht1 : ‖(U_circ - U_ideal)ᴴ * (X_imp * U_circ * Y_imp)‖ ≤ ε / 64 := by
      have hXUY : ‖X_imp * U_circ * Y_imp‖ ≤ ‖X_imp‖ * (‖U_circ‖ * ‖Y_imp‖) := by
        calc ‖X_imp * U_circ * Y_imp‖
            ≤ ‖X_imp * U_circ‖ * ‖Y_imp‖ := norm_mul_le _ _
          _ ≤ (‖X_imp‖ * ‖U_circ‖) * ‖Y_imp‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = ‖X_imp‖ * (‖U_circ‖ * ‖Y_imp‖) := mul_assoc _ _ _
      calc _ ≤ ‖(U_circ - U_ideal)ᴴ‖ * (‖X_imp‖ * (‖U_circ‖ * ‖Y_imp‖)) :=
            le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left hXUY (norm_nonneg _))
        _ ≤ (ε / 64) * (1 * (1 * 1)) :=
            mul_le_mul hUerr_h
              (mul_le_mul hX_norm (mul_le_mul hUcirc_n hY_norm (norm_nonneg _) (by norm_num))
                (by positivity) (by norm_num))
              (by positivity) (by linarith)
        _ = ε / 64 := by ring
    have ht2 : ‖(U_idealᴴ * X_imp) * ((U_circ - U_ideal) * Y_imp)‖ ≤ ε / 64 := by
      calc _ ≤ (‖U_idealᴴ‖ * ‖X_imp‖) * (‖U_circ - U_ideal‖ * ‖Y_imp‖) :=
            le_trans (norm_mul_le _ _) (mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _)
              (norm_nonneg _) (by positivity))
        _ ≤ (1 * 1) * ((ε / 64) * 1) :=
            mul_le_mul (mul_le_mul hUideal_h hX_norm (norm_nonneg _) (by norm_num))
              (mul_le_mul hUerr hY_norm (norm_nonneg _) (by linarith))
              (by positivity) (by norm_num)
        _ = ε / 64 := by ring
    linarith [norm_add_le ((U_circ - U_ideal)ᴴ * (X_imp * U_circ * Y_imp))
      ((U_idealᴴ * X_imp) * ((U_circ - U_ideal) * Y_imp))]
  have herr_rwa :
      ‖(16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace) -
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_idealᴴ * X_imp * U_ideal * Y_imp).trace)‖ ≤ ε / 2 := by
    have hfac :
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace) -
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_idealᴴ * X_imp * U_ideal * Y_imp).trace) =
        (16 : ℂ) * (((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ *
          (U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp).trace := by
      rw [Matrix.trace_sub]; ring
    rw [hfac, norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
    rw [h16]
    have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    calc 16 * (Fintype.card D : ℝ)⁻¹ *
          ‖(U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp).trace‖
        ≤ 16 * (Fintype.card D : ℝ)⁻¹ *
          ((Fintype.card D : ℝ) * ‖U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp‖) :=
          mul_le_mul_of_nonneg_left (norm_trace_le_card_mul_opNorm' _) (by positivity)
      _ = 16 * ‖U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp‖ := by
          have hne : (Fintype.card D : ℝ) ≠ 0 := ne_of_gt hD_pos
          field_simp [hne]
      _ ≤ 16 * (2 * (ε / 64)) := mul_le_mul_of_nonneg_left hdiff_op (by norm_num)
      _ = ε / 2 := by ring
  rw [← hideal_val]
  calc ‖(16 * (L : ℝ) : ℂ) * C_AB -
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_idealᴴ * X_imp * U_ideal * Y_imp).trace)‖
      = ‖((16 * (L : ℝ) : ℂ) * C_AB -
          (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace)) +
        ((16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace) -
          (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_idealᴴ * X_imp * U_ideal * Y_imp).trace))‖ := by
        congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add herr_clk herr_rwa
    _ = ε := by ring

end TheoremSevenFullImpurityClosure

end ImpurityComplexity
