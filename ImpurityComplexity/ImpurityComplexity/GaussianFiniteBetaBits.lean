import ImpurityComplexity.GaussianFiniteBeta
import ImpurityComplexity.GaussianCorrelatorCost
import ImpurityComplexity.ModesBits

/-!
# Straight-Line Operation-Count and Bit-Complexity Programs for Finite-`β` Gaussian Baths

This module formalizes the straight-line operation-count (`Arith.Computes`) and bit-complexity
(`Arith.BitComputes` and `Arith.LevelBits`) programs for the finite-temperature (`β > 0`)
pole-corrected Gaussian bath algorithm (Proposition `prop:gaussian_poly`, Part (b)):

1. **Quadrature-sum programs (`gaussian_finite_beta_quad_bits` / `gaussian_finite_beta_quad_cost`):**
   Evaluating the pole-corrected shifted trapezoidal sum `gaussianBathJApprox Γ₀ W β ε (s ω) (u ω)`
   takes at most `n ≤ 12 log(1/ε) + 6 β W √(log(1/ε)) + 15` arithmetic operations (polynomial in
   `log(1/ε)` and `β W`, with zero `log log(1/ε)` factor) at bit precision
   `b ≤ 2 ((12 L + 6 β W √L + 15)(3 L + log(1 + β W) + log(1 + Γ₀ W) + 8) + (L + 1)) + 1`,
   with rounding error at most `ε`, input modulus at most `2^b`, and quadrature error at most
   `2 Γ₀ W ε` uniformly for all `s ≥ 0` and `u ∈ [0, β]`.

2. **Full driven `p`-fold thermal correlator programs (`gaussian_finite_beta_correlator_bits`,
   `gaussian_finite_beta_correlator_level_bits`, `gaussian_finite_beta_correlator_cost`):**
   Using the Matsubara pole-limit representation (`matsubara_pole_limit_occ` /
   `matsubara_pole_contour_identity`), perturbing each Matsubara pole `-i ν_j` by a polynomially
   small real shift `η > 0` with weight `-c_j β η` yields a pole-free complex-frequency quadrature
   rule in the lower half-plane with `M ≤ 4 log(1/ε) + 2 β W √(log(1/ε)) + 4` modes and polynomial
   node, weight, and Fermi-factor bounds. Wiring this rule into `ModesSparse` produces a single
   straight-line program computing every driven `(P + 1)`-fold thermal correlator to accuracy `δ`
   with `BitComputes`, `LevelBits`, and `Computes` bounds polynomial in `(2 + T) / δ` and
   `(n + 1)(1 + B)(1 + ℓ)` at any fixed `m > 0`, `P`, `Γ₀ > 0`, `W > 0`, `β > 0`.

3. **Concrete witness (`gaussian_finite_beta_bits_witness`):**
   Non-vacuous instantiation of both the quadrature-sum and full driven-correlator programs.
-/

namespace ImpurityComplexity.GaussianFiniteBetaBits

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

open Complex MeasureTheory Matrix
open ImpurityComplexity.Arith
open ImpurityComplexity.Folds
open ImpurityComplexity.GaussianBath
open ImpurityComplexity.Exchange
open ImpurityComplexity.DiscreteModel
open ImpurityComplexity.Sectorial
open scoped Matrix.Norms.L2Operator ComplexOrder

universe u

/-! ### Section 1: Finite-`β` pole-corrected quadrature sum (`BitComputes` & `Computes`) -/

section QuadSumBits

/-- Input set for the finite-`β` pole-corrected Gaussian quadrature sum:
    the `2 M₀ + 1` trapezoidal weights and `(s, u)` factors, together with the `M_pole`
    Matsubara pole weights and `(s, u)` exponential factors. -/
noncomputable def finiteBetaQuadIn {Ω : Type*} (Γ₀ W β ε : ℝ) (s u : Ω → ℝ) : Set (Ω → ℂ) :=
  {f | (∃ m ∈ Finset.Icc (-(M0Param (β * W) ε : ℤ)) (M0Param (β * W) ε : ℤ),
          f = (fun _ => trapWeight Γ₀ W β ε m) ∨
          f = (fun ω => fermiThermal β (u ω) (trapNode W β ε m)) ∨
          f = (fun ω => Complex.exp (-I * trapNode W β ε m * (s ω : ℂ)))) ∨
       (∃ j ∈ poleFinset β W ε,
          f = (fun _ => poleWeight Γ₀ W β ε j) ∨
          f = (fun ω => Complex.exp (-I * (u ω : ℂ) * (matsubaraFreq β j : ℂ))) ∨
          f = (fun ω => Complex.exp (-(matsubaraFreq β j * s ω : ℝ) : ℂ)))}

lemma trap_fermiThermal_norm_le_one {W β ε u : ℝ} (hW : 0 < W) (hβ : 0 < β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hu : u ∈ Set.Icc 0 β) (m : ℤ) :
    ‖fermiThermal β u (trapNode W β ε m)‖ ≤ 1 := by
  have hβW : 0 < β * W := mul_pos hβ hW
  obtain ⟨hcos_α, _, _, _, _, _, _, _, _, _, _⟩ := rounding_params_spec hβW hε0 hε1
  have hnode : trapNode W β ε m =
      ((W * ((m : ℝ) * hParam (β * W) ε) : ℝ) : ℂ) - I * ((W * alphaParam (β * W) ε : ℝ) : ℂ) := by
    unfold trapNode
    push_cast
    ring
  rw [hnode]
  have hcos : 0 ≤ Real.cos (β * (W * alphaParam (β * W) ε)) := by
    have : β * (W * alphaParam (β * W) ε) = (β * W) * alphaParam (β * W) ε := by ring
    rw [this]; exact hcos_α
  exact fermiThermal_norm_le_one hcos hu (W * ((m : ℝ) * hParam (β * W) ε))

lemma trap_exp_norm_le_one {W β ε s : ℝ} (hW : 0 < W) (hβ : 0 < β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hs : 0 ≤ s) (m : ℤ) :
    ‖Complex.exp (-I * trapNode W β ε m * (s : ℂ))‖ ≤ 1 := by
  have hβW : 0 < β * W := mul_pos hβ hW
  have hL_pos : 0 < Real.log (1 / ε) := log_one_div_pos hε0 hε1
  obtain ⟨_, hα_lo, _, _, _, _, _, _, _, _, _⟩ := rounding_params_spec hβW hε0 hε1
  have hα_pos : 0 < alphaParam (β * W) ε :=
    lt_trans (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 3 * Real.log (1 / ε) / 32))) hα_lo
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (-I * trapNode W β ε m * (s : ℂ)).re = -(W * alphaParam (β * W) ε * s) := by
    unfold trapNode
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have hprod : 0 ≤ W * alphaParam (β * W) ε * s := by positivity
  linarith

lemma pole_osc_norm_eq_one (β u : ℝ) (j : ℕ) :
    ‖Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

lemma pole_decay_norm_le_one {β s : ℝ} (hβ : 0 < β) (hs : 0 ≤ s) (j : ℕ) :
    ‖Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_le_one_iff]
  have hν : 0 ≤ matsubaraFreq β j := by unfold matsubaraFreq; positivity
  nlinarith

lemma rpow_neg_three_div_32_le_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ε ^ (-(3 : ℝ) / 32) ≤ 1 / ε := by
  have hL : 0 < Real.log (1 / ε) := log_one_div_pos hε0 hε1
  have h1 : ε ^ (-(3 : ℝ) / 32) = Real.exp (3 * Real.log (1 / ε) / 32) := by
    rw [Real.rpow_def_of_pos hε0]
    congr 1
    simp only [one_div, Real.log_inv]
    ring
  calc ε ^ (-(3 : ℝ) / 32)
      = Real.exp (3 * Real.log (1 / ε) / 32) := h1
    _ ≤ Real.exp (Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / ε := Real.exp_log (by positivity)

/-- **Part (a): Bit complexity of the finite-`β` pole-corrected Gaussian quadrature sum.**
    For any `Γ₀ > 0`, `W > 0`, `β > 0`, `ε ∈ (0, 1/4]`, and any family of evaluation points
    `s ≥ 0`, `u ∈ [0, β]`, one straight-line program computes `gaussianBathJApprox Γ₀ W β ε (s ω) (u ω)`
    in `n ≤ 12 log(1/ε) + 6 β W √(log(1/ε)) + 15` operations at precision
    `b ≤ 2 ((12 L + 6 β W √L + 15)(3 L + log(1 + β W) + log(1 + Γ₀ W) + 8) + (L + 1)) + 1`
    with rounding error at most `ε`, input modulus at most `2^b`, and quadrature error at most
    `2 Γ₀ W ε` uniformly in `(s, u)`. -/
theorem gaussian_finite_beta_quad_bits {Ω : Type*} {Γ₀ W β ε : ℝ}
    (hΓ₀ : 0 < Γ₀) (hW : 0 < W) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (s u : Ω → ℝ) (hs : ∀ ω, 0 ≤ s ω) (hu : ∀ ω, u ω ∈ Set.Icc 0 β) :
    let L := Real.log (1 / ε)
    ∃ (n b : ℕ),
      BitComputes (finiteBetaQuadIn Γ₀ W β ε s u)
        {fun ω => gaussianBathJApprox Γ₀ W β ε (s ω) (u ω)} n b ε ∧
      (n : ℝ) ≤ 12 * L + 6 * β * W * Real.sqrt L + 15 ∧
      (b : ℝ) ≤ 2 * ((12 * L + 6 * β * W * Real.sqrt L + 15) *
        (3 * L + Real.log (1 + β * W) + Real.log (1 + Γ₀ * W) + 8) + (L + 1)) + 1 ∧
      (∀ x ∈ finiteBetaQuadIn Γ₀ W β ε s u, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
      ∀ ω, ‖gaussianBathJ Γ₀ W β (s ω) (u ω) - gaussianBathJApprox Γ₀ W β ε (s ω) (u ω)‖ ≤
        2 * Γ₀ * W * ε := by
  intro L
  have hL_gt1 : 1 < L := log_one_div_gt_one hε0 hε1
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt1
  set M₀ : ℕ := M0Param (β * W) ε with hM0def
  set I_trap : Finset ℤ := Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ) with hItrap
  set I_pole : Finset ℕ := poleFinset β W ε with hIpole
  have hcard_trap : I_trap.card = trapModeCount β W ε := by
    rw [hItrap, trapModeCount, Int.card_Icc]; omega
  have hcard_pole : I_pole.card = poleModeCount β W ε := rfl
  set M_tot : ℕ := trapModeCount β W ε + poleModeCount β W ε with hMtot
  have hM_tot_ge1 : (1 : ℝ) ≤ M_tot := by
    have : 1 ≤ M_tot := by rw [hMtot, trapModeCount]; omega
    exact_mod_cast this
  set Wmax : ℝ := 6 * Γ₀ * W * Real.sqrt L * ε ^ (-(3 : ℝ) / 32) with hWmax
  have hWmax_pos : 0 < Wmax := by
    have : 0 < ε ^ (-(3 : ℝ) / 32) := Real.rpow_pos_of_pos hε0 _
    positivity
  set R : ℝ := (M_tot : ℝ) * Wmax + 1 with hRdef
  have hWmax_le_R : Wmax ≤ R := by
    rw [hRdef]
    have h1 : 1 * Wmax ≤ (M_tot : ℝ) * Wmax := mul_le_mul_of_nonneg_right hM_tot_ge1 hWmax_pos.le
    linarith
  have hR1 : 1 ≤ R := by
    rw [hRdef]
    have hnn : 0 ≤ (M_tot : ℝ) * Wmax := by positivity
    linarith
  -- Term bounds for trapezoidal and pole modes
  have htrap_wt : ∀ m : ℤ, ‖trapWeight Γ₀ W β ε m‖ ≤ Wmax := fun m =>
    (gaussian_finite_beta_trap_weight_bound hΓ₀ hW hβ hε0 hε1 m).2
  have hpole_wt : ∀ j ∈ I_pole, ‖poleWeight Γ₀ W β ε j‖ ≤ Wmax := fun j hj =>
    gaussian_finite_beta_pole_weight_bound hΓ₀ hW hβ hε0 hε1 hj
  have htrap_term_le : ∀ m : ℤ, ∀ ω : Ω,
      ‖trapWeight Γ₀ W β ε m * fermiThermal β (u ω) (trapNode W β ε m) *
        Complex.exp (-I * trapNode W β ε m * (s ω : ℂ))‖ ≤ Wmax := fun m ω => by
    rw [norm_mul, norm_mul]
    have h1 := htrap_wt m
    have h2 := trap_fermiThermal_norm_le_one hW hβ hε0 hε1 (hu ω) m
    have h3 := trap_exp_norm_le_one hW hβ hε0 hε1 (hs ω) m
    calc ‖trapWeight Γ₀ W β ε m‖ * ‖fermiThermal β (u ω) (trapNode W β ε m)‖ *
          ‖Complex.exp (-I * trapNode W β ε m * (s ω : ℂ))‖
        ≤ Wmax * 1 * 1 := by
          exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hWmax_pos.le) h3 (norm_nonneg _)
            (by positivity)
      _ = Wmax := by ring
  have hpole_term_le : ∀ j ∈ I_pole, ∀ ω : Ω,
      ‖poleWeight Γ₀ W β ε j * Complex.exp (-I * (u ω : ℂ) * (matsubaraFreq β j : ℂ)) *
        Complex.exp (-(matsubaraFreq β j * s ω : ℝ) : ℂ)‖ ≤ Wmax := fun j hj ω => by
    rw [norm_mul, norm_mul, pole_osc_norm_eq_one, mul_one]
    have h1 := hpole_wt j hj
    have h2 := pole_decay_norm_le_one hβ (hs ω) j
    calc ‖poleWeight Γ₀ W β ε j‖ * ‖Complex.exp (-(matsubaraFreq β j * s ω : ℝ) : ℂ)‖
        ≤ Wmax * 1 := mul_le_mul h1 h2 (norm_nonneg _) hWmax_pos.le
      _ = Wmax := mul_one _
  -- Build BComputes program for trapezoidal sum
  set S_in := finiteBetaQuadIn Γ₀ W β ε s u with hSin
  have htrap_term_prog : ∀ m ∈ I_trap,
      BComputes R 1 S_in
        {fun ω => trapWeight Γ₀ W β ε m * fermiThermal β (u ω) (trapNode W β ε m) *
          Complex.exp (-I * trapNode W β ε m * (s ω : ℂ))} 2 := by
    intro m hm
    have h1 : BComputes R 1 S_in
        {fun ω => trapWeight Γ₀ W β ε m * fermiThermal β (u ω) (trapNode W β ε m)} 1 := by
      refine bcost_mul (Or.inl ⟨m, hm, Or.inl rfl⟩) (Or.inl ⟨m, hm, Or.inr (Or.inl rfl)⟩) fun ω => ?_
      rw [norm_mul]
      calc ‖trapWeight Γ₀ W β ε m‖ * ‖fermiThermal β (u ω) (trapNode W β ε m)‖
          ≤ Wmax * 1 := mul_le_mul (htrap_wt m)
            (trap_fermiThermal_norm_le_one hW hβ hε0 hε1 (hu ω) m) (norm_nonneg _) hWmax_pos.le
        _ ≤ R := by linarith
    refine h1.bind (k' := 1) fun S' hS' h1' => ?_
    exact bcost_mul (sub_single.mp h1') (hS' (Or.inl ⟨m, hm, Or.inr (Or.inr rfl)⟩)) fun ω =>
      (htrap_term_le m ω).trans hWmax_le_R
  have htrap_sum_prog : BComputes R 1 S_in
      {fun ω => ∑ m ∈ I_trap,
        trapWeight Γ₀ W β ε m * fermiThermal β (u ω) (trapNode W β ε m) *
          Complex.exp (-I * trapNode W β ε m * (s ω : ℂ))}
      (I_trap.card * (2 + 1) + 1) := by
    refine bcost_sum I_trap htrap_term_prog fun ω => ?_
    calc ∑ m ∈ I_trap, ‖trapWeight Γ₀ W β ε m * fermiThermal β (u ω) (trapNode W β ε m) *
          Complex.exp (-I * trapNode W β ε m * (s ω : ℂ))‖
        ≤ ∑ _m ∈ I_trap, Wmax := Finset.sum_le_sum fun m _ => htrap_term_le m ω
      _ = (I_trap.card : ℝ) * Wmax := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M_tot : ℝ) * Wmax := by
          rw [hcard_trap, hMtot]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) hWmax_pos.le
      _ ≤ R := by rw [hRdef]; linarith
  -- Build BComputes program for Matsubara pole sum
  have hpole_term_prog : ∀ j ∈ I_pole,
      BComputes R 1 S_in
        {fun ω => poleWeight Γ₀ W β ε j *
          Complex.exp (-I * (u ω : ℂ) * (matsubaraFreq β j : ℂ)) *
          Complex.exp (-(matsubaraFreq β j * s ω : ℝ) : ℂ)} 2 := by
    intro j hj
    have h1 : BComputes R 1 S_in
        {fun ω => poleWeight Γ₀ W β ε j *
          Complex.exp (-I * (u ω : ℂ) * (matsubaraFreq β j : ℂ))} 1 := by
      refine bcost_mul (Or.inr ⟨j, hj, Or.inl rfl⟩) (Or.inr ⟨j, hj, Or.inr (Or.inl rfl)⟩) fun ω => ?_
      rw [norm_mul, pole_osc_norm_eq_one, mul_one]
      exact (hpole_wt j hj).trans hWmax_le_R
    refine h1.bind (k' := 1) fun S' hS' h1' => ?_
    exact bcost_mul (sub_single.mp h1') (hS' (Or.inr ⟨j, hj, Or.inr (Or.inr rfl)⟩)) fun ω =>
      (hpole_term_le j hj ω).trans hWmax_le_R
  have hpole_sum_prog : BComputes R 1 S_in
      {fun ω => ∑ j ∈ I_pole,
        poleWeight Γ₀ W β ε j *
          Complex.exp (-I * (u ω : ℂ) * (matsubaraFreq β j : ℂ)) *
          Complex.exp (-(matsubaraFreq β j * s ω : ℝ) : ℂ)}
      (I_pole.card * (2 + 1) + 1) := by
    refine bcost_sum I_pole hpole_term_prog fun ω => ?_
    calc ∑ j ∈ I_pole, ‖poleWeight Γ₀ W β ε j *
          Complex.exp (-I * (u ω : ℂ) * (matsubaraFreq β j : ℂ)) *
          Complex.exp (-(matsubaraFreq β j * s ω : ℝ) : ℂ)‖
        ≤ ∑ _j ∈ I_pole, Wmax := Finset.sum_le_sum fun j hj => hpole_term_le j hj ω
      _ = (I_pole.card : ℝ) * Wmax := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M_tot : ℝ) * Wmax := by
          rw [hcard_pole, hMtot]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ _) hWmax_pos.le
      _ ≤ R := by rw [hRdef]; linarith
  -- Add the two sums
  set n : ℕ := 3 * M_tot + 3 with hndef
  have hn_eq : I_trap.card * (2 + 1) + 1 + (I_pole.card * (2 + 1) + 1 + 1) = n := by
    rw [hcard_trap, hcard_pole, hndef, hMtot]; ring
  have hprog : BComputes R 1 S_in {fun ω => gaussianBathJApprox Γ₀ W β ε (s ω) (u ω)} n := by
    rw [← hn_eq]
    refine htrap_sum_prog.bind fun S₁ hS₁ h1 =>
      (hpole_sum_prog.mono hS₁ subset_rfl le_rfl le_rfl).bind fun S₂ hS₂ h2 => ?_
    refine bcost_add (hS₂ (sub_single.mp h1)) (sub_single.mp h2) fun ω => ?_
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖∑ m ∈ I_trap,
        trapWeight Γ₀ W β ε m * fermiThermal β (u ω) (trapNode W β ε m) *
          Complex.exp (-I * trapNode W β ε m * (s ω : ℂ))‖ ≤ (I_trap.card : ℝ) * Wmax := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _m ∈ I_trap, Wmax := Finset.sum_le_sum fun m _ => htrap_term_le m ω
        _ = (I_trap.card : ℝ) * Wmax := by rw [Finset.sum_const, nsmul_eq_mul]
    have ht2 : ‖∑ j ∈ I_pole,
        poleWeight Γ₀ W β ε j *
          Complex.exp (-I * (u ω : ℂ) * (matsubaraFreq β j : ℂ)) *
          Complex.exp (-(matsubaraFreq β j * s ω : ℝ) : ℂ)‖ ≤ (I_pole.card : ℝ) * Wmax := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _j ∈ I_pole, Wmax := Finset.sum_le_sum fun j hj => hpole_term_le j hj ω
        _ = (I_pole.card : ℝ) * Wmax := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_card : (I_trap.card : ℝ) + (I_pole.card : ℝ) = (M_tot : ℝ) := by
      rw [hcard_trap, hcard_pole, hMtot]; push_cast; rfl
    rw [hRdef]; nlinarith
  -- Input norm bound
  have hSin_le : ∀ x ∈ S_in, ∀ ω, ‖x ω‖ ≤ R := by
    rintro x (⟨m, _, rfl | rfl | rfl⟩ | ⟨j, hj, rfl | rfl | rfl⟩) ω
    · exact (htrap_wt m).trans hWmax_le_R
    · exact (trap_fermiThermal_norm_le_one hW hβ hε0 hε1 (hu ω) m).trans hR1
    · exact (trap_exp_norm_le_one hW hβ hε0 hε1 (hs ω) m).trans hR1
    · exact (hpole_wt j hj).trans hWmax_le_R
    · rw [pole_osc_norm_eq_one]; exact hR1
    · exact (pole_decay_norm_le_one hβ (hs ω) j).trans hR1
  have hn_pos : n ≠ 0 := by rw [hndef]; omega
  have hbit := hprog.bitComputes hSin_le hR1 one_pos le_rfl hε0 (by linarith)
  have hb_le := bits_le n hR1 one_pos le_rfl hε0 (by linarith)
  have hb_spec := (bits_spec n hR1 one_pos le_rfl hε0 (by linarith)).2 hn_pos
  -- Operation-count bound
  have hM_bound : (M_tot : ℝ) ≤ 4 * L + 2 * β * W * Real.sqrt L + 4 :=
    gaussian_finite_beta_mode_count hβ hW hε0 hε1
  have hn_bound : (n : ℝ) ≤ 12 * L + 6 * β * W * Real.sqrt L + 15 := by
    rw [hndef]; push_cast; linarith
  -- Bit-precision bound
  have hsqrtL_le : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left hL_pos.le]; nlinarith
  have hM_simple : (M_tot : ℝ) ≤ 8 * (1 + β * W) * L := by
    have h1 : 4 * L + 2 * β * W * Real.sqrt L + 4 ≤ 4 * L + 2 * β * W * L + 4 * L := by
      have : 2 * β * W * Real.sqrt L ≤ 2 * β * W * L :=
        mul_le_mul_of_nonneg_left hsqrtL_le (by positivity)
      linarith
    have h2 : 0 ≤ β * W * L := by positivity
    linarith
  have hWmax_simple : Wmax ≤ 6 * (1 + Γ₀ * W) * L * Real.exp L := by
    have hrpow : ε ^ (-(3 : ℝ) / 32) ≤ Real.exp L := by
      have h1 := rpow_neg_three_div_32_le_inv hε0 hε1
      rwa [← Real.exp_log (show 0 < 1 / ε by positivity)] at h1
    rw [hWmax]
    have h1 : 6 * Γ₀ * W * Real.sqrt L ≤ 6 * (1 + Γ₀ * W) * L := by
      have h2 : Γ₀ * W * Real.sqrt L ≤ (1 + Γ₀ * W) * L :=
        mul_le_mul (by linarith) hsqrtL_le (Real.sqrt_nonneg _) (by positivity)
      linarith
    exact mul_le_mul h1 hrpow (Real.rpow_pos_of_pos hε0 _).le (by positivity)
  have hR_exp : 5 * R ≤ Real.exp (3 * L + 8) * (1 + β * W) * (1 + Γ₀ * W) := by
    have h5R : 5 * R ≤ 245 * (1 + β * W) * (1 + Γ₀ * W) * (L ^ 2 * Real.exp L) := by
      have hprod : (M_tot : ℝ) * Wmax ≤ 48 * (1 + β * W) * (1 + Γ₀ * W) * (L ^ 2 * Real.exp L) := by
        calc (M_tot : ℝ) * Wmax
            ≤ (8 * (1 + β * W) * L) * (6 * (1 + Γ₀ * W) * L * Real.exp L) :=
              mul_le_mul hM_simple hWmax_simple hWmax_pos.le (by positivity)
          _ = 48 * (1 + β * W) * (1 + Γ₀ * W) * (L ^ 2 * Real.exp L) := by ring
      have hge1 : 1 ≤ (1 + β * W) * (1 + Γ₀ * W) * (L ^ 2 * Real.exp L) := by
        have h1 : 1 ≤ 1 + β * W := by linarith [mul_pos hβ hW]
        have h2 : 1 ≤ 1 + Γ₀ * W := by linarith [mul_pos hΓ₀ hW]
        have h3 : 1 ≤ L ^ 2 := by nlinarith
        have h4 : 1 ≤ Real.exp L := Real.one_le_exp hL_pos.le
        calc (1 : ℝ) = 1 * 1 * (1 * 1) := by ring
          _ ≤ _ := by gcongr
      rw [hRdef]; linarith
    have h245 : (245 : ℝ) ≤ Real.exp 8 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (245 : ℝ) ≤ 2 ^ 8 := by norm_num
        _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) he 8
        _ = Real.exp 8 := by rw [← Real.exp_natCast_mul]; norm_num
    have hL2 : L ^ 2 ≤ Real.exp (2 * L) := by
      have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
      calc L ^ 2 ≤ Real.exp L ^ 2 := pow_le_pow_left₀ hL_pos.le hLexp 2
        _ = Real.exp (2 * L) := by rw [← Real.exp_natCast_mul]; norm_num
    have hL2e : L ^ 2 * Real.exp L ≤ Real.exp (3 * L) := by
      calc L ^ 2 * Real.exp L ≤ Real.exp (2 * L) * Real.exp L := by gcongr
        _ = Real.exp (3 * L) := by rw [← Real.exp_add]; congr 1; ring
    have h245L : 245 * (L ^ 2 * Real.exp L) ≤ Real.exp (3 * L + 8) := by
      calc 245 * (L ^ 2 * Real.exp L) ≤ Real.exp 8 * Real.exp (3 * L) :=
            mul_le_mul h245 hL2e (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 * L + 8) := by rw [← Real.exp_add]; congr 1; ring
    calc 5 * R ≤ (245 * (L ^ 2 * Real.exp L)) * ((1 + β * W) * (1 + Γ₀ * W)) := by linarith
      _ ≤ Real.exp (3 * L + 8) * ((1 + β * W) * (1 + Γ₀ * W)) :=
            mul_le_mul_of_nonneg_right h245L (by positivity)
      _ = Real.exp (3 * L + 8) * (1 + β * W) * (1 + Γ₀ * W) := by ring
  have hlogR : Real.log (5 * R / 1 ^ 2) ≤ 3 * L + Real.log (1 + β * W) + Real.log (1 + Γ₀ * W) + 8 := by
    rw [one_pow, div_one]
    have hpos1 : 0 < 1 + β * W := by positivity
    have hpos2 : 0 < 1 + Γ₀ * W := by positivity
    calc Real.log (5 * R)
        ≤ Real.log (Real.exp (3 * L + 8) * (1 + β * W) * (1 + Γ₀ * W)) :=
          Real.log_le_log (by positivity) hR_exp
      _ = Real.log (Real.exp (3 * L + 8) * (1 + β * W)) + Real.log (1 + Γ₀ * W) :=
          Real.log_mul (by positivity) hpos2.ne'
      _ = Real.log (Real.exp (3 * L + 8)) + Real.log (1 + β * W) + Real.log (1 + Γ₀ * W) := by
          rw [Real.log_mul (Real.exp_pos _).ne' hpos1.ne']
      _ = 3 * L + Real.log (1 + β * W) + Real.log (1 + Γ₀ * W) + 8 := by
          rw [Real.log_exp]; ring
  have hlog2e : Real.log (2 / (1 * ε)) ≤ L + 1 := by
    rw [one_mul, show 2 / ε = 2 * (1 / ε) by ring, Real.log_mul two_ne_zero (by positivity)]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
    linarith
  have hb_bound : (bits n R 1 ε : ℝ) ≤
      2 * ((12 * L + 6 * β * W * Real.sqrt L + 15) *
        (3 * L + Real.log (1 + β * W) + Real.log (1 + Γ₀ * W) + 8) + (L + 1)) + 1 := by
    have hlogR_nn : 0 ≤ Real.log (5 * R / 1 ^ 2) :=
      Real.log_nonneg (by rw [one_pow, div_one]; linarith)
    have h1 : (n : ℝ) * Real.log (5 * R / 1 ^ 2) ≤
        (12 * L + 6 * β * W * Real.sqrt L + 15) *
          (3 * L + Real.log (1 + β * W) + Real.log (1 + Γ₀ * W) + 8) :=
      mul_le_mul hn_bound hlogR hlogR_nn (by positivity)
    linarith
  exact ⟨n, bits n R 1 ε, hbit, hn_bound, hb_bound,
    fun x hx ω => (hSin_le x hx ω).trans hb_spec,
    fun ω => gaussian_finite_beta_quadrature_bound hΓ₀ hW hβ hε0 hε1 (hs ω) (hu ω)⟩

/-- **Part (a): Exact-arithmetic operation count (`Computes`) for the finite-`β` pole-corrected
    Gaussian quadrature sum.** -/
theorem gaussian_finite_beta_quad_cost {Ω : Type*} {Γ₀ W β ε : ℝ}
    (hΓ₀ : 0 < Γ₀) (hW : 0 < W) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (s u : Ω → ℝ) (hs : ∀ ω, 0 ≤ s ω) (hu : ∀ ω, u ω ∈ Set.Icc 0 β) :
    let L := Real.log (1 / ε)
    ∃ n : ℕ,
      Computes (finiteBetaQuadIn Γ₀ W β ε s u)
        {fun ω => gaussianBathJApprox Γ₀ W β ε (s ω) (u ω)} n ∧
      (n : ℝ) ≤ 12 * L + 6 * β * W * Real.sqrt L + 15 ∧
      ∀ ω, ‖gaussianBathJ Γ₀ W β (s ω) (u ω) - gaussianBathJApprox Γ₀ W β ε (s ω) (u ω)‖ ≤
        2 * Γ₀ * W * ε := by
  intro L
  obtain ⟨n, _, hbit, hn, _, _, herr⟩ :=
    gaussian_finite_beta_quad_bits hΓ₀ hW hβ hε0 hε1 s u hs hu
  exact ⟨n, computes_of_bits hbit, hn, herr⟩

end QuadSumBits

/-! ### Section 2: Perturbed-pole complex-frequency node rule for `gaussΓ` -/

section PolePerturbedRule

/-- `KΓ (gaussΓ m Γ₀ W) β s u = gaussianBathJ Γ₀ W β s u • 1`. -/
lemma KΓ_gauss_eq_gaussianBathJ (m : ℕ) (Γ₀ W β s u : ℝ) :
    KΓ (gaussΓ m Γ₀ W) β s u = gaussianBathJ Γ₀ W β s u • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have h1 : ∀ x : ℝ, (gu β u (x : ℂ) * Complex.exp (-I * (x : ℂ) * (s : ℂ))) •
      gaussΓ m Γ₀ W (x : ℂ) =
      ((((Γ₀ / Real.pi : ℝ) : ℂ) *
        (Complex.exp (-(((x / W : ℝ) : ℂ) ^ 2)) * fermiThermal β u (x : ℂ) *
          Complex.exp (-I * (x : ℂ) * (s : ℂ)))) • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    intro x
    rw [gaussΓ, smul_smul]
    refine congrArg (· • (1 : Matrix (Fin m) (Fin m) ℂ)) ?_
    have hgu : gu β u (x : ℂ) = fermiThermal β u (x : ℂ) := rfl
    rw [hgu]
    push_cast
    ring
  rw [KΓ, gaussianBathJ]
  simp only [h1]
  rw [integral_smul_const, integral_const_mul]

/-- The L¹ mass of `gaussΓ m Γ₀ W` is at most `Γ₀ * W`. -/
lemma integral_norm_gaussΓ_le (m : ℕ) {Γ₀ W : ℝ} (hΓ₀ : 0 < Γ₀) (hW : 0 < W) :
    ∫ x : ℝ, ‖gaussΓ m Γ₀ W (x : ℂ)‖ ≤ Γ₀ * W := by
  have hpt : ∀ x : ℝ, ‖gaussΓ m Γ₀ W (x : ℂ)‖ ≤ (Γ₀ / Real.pi) * Real.exp (-(1 / W ^ 2) * x ^ 2) := by
    intro x
    rw [gaussΓ_ofReal, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg hΓ₀.le Real.pi_pos.le) (Real.exp_pos _).le)]
    calc Γ₀ / Real.pi * Real.exp (-(x / W) ^ 2) * ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖
        ≤ Γ₀ / Real.pi * Real.exp (-(x / W) ^ 2) * 1 := by
          gcongr; exact norm_one_matrix_le
      _ = (Γ₀ / Real.pi) * Real.exp (-(1 / W ^ 2) * x ^ 2) := by rw [mul_one, neg_div_sq]
  have hint_dom : Integrable (fun x : ℝ => (Γ₀ / Real.pi) * Real.exp (-(1 / W ^ 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hint_norm : Integrable (fun x : ℝ => ‖gaussΓ m Γ₀ W (x : ℂ)‖) :=
    (gaussΓ_integrable (m := m) (Γ₀ := Γ₀) hW).norm
  have hmono := integral_mono hint_norm hint_dom hpt
  rw [integral_const_mul, integral_gaussian (1 / W ^ 2)] at hmono
  have hsqrt : Real.sqrt (Real.pi / (1 / W ^ 2)) = W * Real.sqrt Real.pi := by
    have hEq : Real.pi / (1 / W ^ 2) = Real.pi * W ^ 2 := by field_simp [hW.ne']
    rw [hEq, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hW.le, mul_comm]
  rw [hsqrt] at hmono
  have hsqrt_pi_ge : 1 ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hdiv : Γ₀ / Real.pi * (W * Real.sqrt Real.pi) = Γ₀ * W / Real.sqrt Real.pi := by
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [Real.pi_ne_zero, hsp]
    nlinarith [hsq]
  rw [hdiv] at hmono
  exact hmono.trans (div_le_self (by positivity) hsqrt_pi_ge)

/-- Elementary Lipschitz bound `‖exp(i θ) - 1‖ ≤ |θ|` for real `θ`. -/
lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp (I * (θ : ℂ)) - 1 =
      (((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I) := by
    rw [mul_comm, Complex.exp_mul_I]
    push_cast
    ring
  have hsq : ‖Complex.exp (I * (θ : ℂ)) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [h1, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero, add_zero, zero_add,
      mul_one]
    have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h
        have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      nlinarith
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have hsq1 : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by ring
    rw [hsq1, htrig, sq_abs]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

/-- `1 + exp(β (-i ν_j + η)) = 1 - exp(β η) ≠ 0` for any `β > 0, η > 0`. -/
lemma matsubara_pole_perturb_no_pole {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (j : ℕ) :
    1 + Complex.exp ((β : ℂ) * (-I * (matsubaraFreq β j : ℂ) + (η : ℂ))) ≠ 0 := by
  have hexp : 1 + Complex.exp ((β : ℂ) * (-I * (matsubaraFreq β j : ℂ) + (η : ℂ))) =
      ((1 - Real.exp (β * η) : ℝ) : ℂ) := by
    rw [mul_add, Complex.exp_add, exp_matsubara_eq_neg_one hβ j]
    push_cast
    ring
  rw [hexp]
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  have hgt : 1 < Real.exp (β * η) := Real.one_lt_exp_iff.mpr (mul_pos hβ hη)
  linarith

/-- Fermi factor bound at a perturbed Matsubara pole: `‖gu β 0 (-i ν_j + η)‖ ≤ 1 / (β η)`. -/
lemma matsubara_pole_perturb_fermi_le {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (j : ℕ) :
    ‖gu β 0 (-I * (matsubaraFreq β j : ℂ) + (η : ℂ))‖ ≤ 1 / (β * η) := by
  unfold gu
  have hexp : 1 + Complex.exp ((β : ℂ) * (-I * (matsubaraFreq β j : ℂ) + (η : ℂ))) =
      ((1 - Real.exp (β * η) : ℝ) : ℂ) := by
    rw [mul_add, Complex.exp_add, exp_matsubara_eq_neg_one hβ j]
    push_cast
    ring
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, hexp, norm_div, norm_one,
    Complex.norm_real, Real.norm_eq_abs]
  have hgt : 1 < Real.exp (β * η) := Real.one_lt_exp_iff.mpr (mul_pos hβ hη)
  rw [abs_of_neg (by linarith)]
  have hle : β * η ≤ -(1 - Real.exp (β * η)) := by linarith [Real.add_one_le_exp (β * η)]
  exact one_div_le_one_div_of_le (mul_pos hβ hη) hle

/-- Quantitative pole-limit error bound: replacing the exact Matsubara pole term
    `c_j * exp(-i u ν_j) * exp(-ν_j s)` by the pole-free auxiliary mode
    `(ω_{j,η}, W_{j,η}) = (-i ν_j + η, -c_j β η)` incurs error at most `‖c_j‖ * ((2 β + T) η)`
    uniformly for `0 ≤ s ≤ T` and `0 ≤ u ≤ β`, provided `0 < β η ≤ 1 / 2`. -/
lemma matsubara_pole_perturb_err {β η T s u : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hβη : β * η ≤ 1 / 2) (hs : 0 ≤ s) (hsT : s ≤ T) (hu : 0 ≤ u) (huβ : u ≤ β)
    (j : ℕ) (c_j : ℂ) :
    ‖(gu β u (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) *
        Complex.exp (-I * (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) * (s : ℂ))) *
        (-c_j * ((β * η : ℝ) : ℂ)) -
      c_j * Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
        Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ)‖ ≤
      ‖c_j‖ * ((2 * β + T) * η) := by
  set νj : ℝ := matsubaraFreq β j with hνj
  set x : ℝ := β * η with hxdef
  have hx_pos : 0 < x := mul_pos hβ hη
  have hx_le : x ≤ 1 / 2 := hβη
  have hexp_den : 1 + Complex.exp ((β : ℂ) * (-I * (νj : ℂ) + (η : ℂ))) =
      -((Real.exp x - 1 : ℝ) : ℂ) := by
    rw [mul_add, Complex.exp_add, exp_matsubara_eq_neg_one hβ j, hxdef]
    push_cast
    ring
  have hden_pos : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx_pos)
  set a : ℝ := x * Real.exp (u * η) / (Real.exp x - 1) with hadef
  set b : ℂ := Complex.exp (-I * (η : ℂ) * (s : ℂ)) with hbdef
  have hfact : (gu β u (-I * (νj : ℂ) + (η : ℂ)) *
        Complex.exp (-I * (-I * (νj : ℂ) + (η : ℂ)) * (s : ℂ))) *
        (-c_j * ((x : ℝ) : ℂ)) =
      c_j * Complex.exp (-I * (u : ℂ) * (νj : ℂ)) *
        Complex.exp (-(νj * s : ℝ) : ℂ) * ((a : ℂ) * b) := by
    unfold gu
    rw [hexp_den]
    have hgu_num : Complex.exp ((u : ℂ) * (-I * (νj : ℂ) + (η : ℂ))) =
        Complex.exp (-I * (u : ℂ) * (νj : ℂ)) * ((Real.exp (u * η) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hs_exp : Complex.exp (-I * (-I * (νj : ℂ) + (η : ℂ)) * (s : ℂ)) =
        Complex.exp (-(νj * s : ℝ) : ℂ) * b := by
      rw [hbdef, ← Complex.exp_add]
      congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hgu_num, hs_exp, hadef]
    have hdenC : ((Real.exp x - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    push_cast
    field_simp [hdenC]
  rw [hfact]
  have hsub : c_j * Complex.exp (-I * (u : ℂ) * (νj : ℂ)) *
        Complex.exp (-(νj * s : ℝ) : ℂ) * ((a : ℂ) * b) -
      c_j * Complex.exp (-I * (u : ℂ) * (νj : ℂ)) *
        Complex.exp (-(νj * s : ℝ) : ℂ) =
      (c_j * Complex.exp (-I * (u : ℂ) * (νj : ℂ)) *
        Complex.exp (-(νj * s : ℝ) : ℂ)) * ((a : ℂ) * b - 1) := by ring
  rw [hsub, norm_mul, norm_mul, norm_mul, pole_osc_norm_eq_one, mul_one]
  -- Bound `|a - 1| ≤ 2 x`
  have ha_err : |a - 1| ≤ 2 * x := by
    have hexp_lo : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    have hexp_hi : Real.exp x - 1 ≤ x * Real.exp x := by
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h2 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have hexp_half : Real.exp x ≤ 2 := by
      have hsq : Real.exp x ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]
        have h2x : (2 : ℝ) * x ≤ 1 := by linarith
        have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        calc Real.exp ((2 : ℕ) * x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by push_cast; linarith)
          _ ≤ 2 ^ 2 := by norm_num; linarith
      exact (sq_le_sq₀ (Real.exp_pos x).le (by norm_num)).mp hsq
    have hu_lo : 1 ≤ Real.exp (u * η) := Real.one_le_exp (mul_nonneg hu hη.le)
    have hu_hi : Real.exp (u * η) ≤ Real.exp x :=
      Real.exp_le_exp.mpr (by rw [hxdef]; exact mul_le_mul_of_nonneg_right huβ hη.le)
    have ha_lo : 1 - x ≤ a := by
      have h1 : Real.exp (-x) ≤ a := by
        rw [hadef, le_div_iff₀ hden_pos]
        calc Real.exp (-x) * (Real.exp x - 1)
            ≤ Real.exp (-x) * (x * Real.exp x) :=
              mul_le_mul_of_nonneg_left hexp_hi (Real.exp_pos _).le
          _ = x * (Real.exp (-x) * Real.exp x) := by ring
          _ = x * 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          _ ≤ x * Real.exp (u * η) := mul_le_mul_of_nonneg_left hu_lo hx_pos.le
      linarith [Real.add_one_le_exp (-x)]
    have ha_hi : a ≤ 1 + 2 * x := by
      have h1 : a ≤ Real.exp x := by
        rw [hadef, div_le_iff₀ hden_pos]
        calc x * Real.exp (u * η) ≤ x * Real.exp x := mul_le_mul_of_nonneg_left hu_hi hx_pos.le
          _ ≤ (Real.exp x - 1) * Real.exp x := mul_le_mul_of_nonneg_right hexp_lo (Real.exp_pos _).le
          _ = Real.exp x * (Real.exp x - 1) := by ring
      nlinarith
    rw [abs_le]; constructor <;> linarith
  -- Bound `‖b - 1‖ ≤ η * T`
  have hb_norm : ‖b‖ = 1 := by
    rw [hbdef, Complex.norm_exp]
    have hre : (-I * (η : ℂ) * (s : ℂ)).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hb_err : ‖b - 1‖ ≤ η * T := by
    have hb_eq : b = Complex.exp (I * ((-(η * s) : ℝ) : ℂ)) := by
      rw [hbdef]; congr 1; push_cast; ring
    rw [hb_eq]
    calc ‖Complex.exp (I * ((-(η * s) : ℝ) : ℂ)) - 1‖
        ≤ |-(η * s)| := norm_exp_I_mul_sub_one_le (-(η * s))
      _ = η * s := by rw [abs_neg, abs_of_nonneg (mul_nonneg hη.le hs)]
      _ ≤ η * T := mul_le_mul_of_nonneg_left hsT hη.le
  -- Combine via triangle inequality
  have hab_err : ‖(a : ℂ) * b - 1‖ ≤ (2 * β + T) * η := by
    have hsplit : (a : ℂ) * b - 1 = ((a : ℂ) - 1) * b + (b - 1) := by ring
    rw [hsplit]
    calc ‖((a : ℂ) - 1) * b + (b - 1)‖
        ≤ ‖((a : ℂ) - 1) * b‖ + ‖b - 1‖ := norm_add_le _ _
      _ = |a - 1| * 1 + ‖b - 1‖ := by
          rw [norm_mul, hb_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * x + η * T := by linarith
      _ = (2 * β + T) * η := by rw [hxdef]; ring
  have hdec : ‖Complex.exp (-(νj * s : ℝ) : ℂ)‖ ≤ 1 := pole_decay_norm_le_one hβ hs j
  calc ‖c_j‖ * ‖Complex.exp (-(νj * s : ℝ) : ℂ)‖ * ‖(a : ℂ) * b - 1‖
      ≤ (‖c_j‖ * 1) * ((2 * β + T) * η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdec (norm_nonneg _)) hab_err (norm_nonneg _)
          (by positivity)
    _ = ‖c_j‖ * ((2 * β + T) * η) := by ring

/-- Total mode count `M = M_trap + M_pole` for the finite-`β` pole-corrected rule. -/
noncomputable def finiteBetaModeCount (β W ε : ℝ) : ℕ :=
  trapModeCount β W ε + poleModeCount β W ε

/-- Sorted list of Matsubara pole indices in `poleFinset β W ε`. -/
noncomputable def poleList (β W ε : ℝ) : List ℕ :=
  (poleFinset β W ε).sort (· ≤ ·)

lemma poleList_length (β W ε : ℝ) : (poleList β W ε).length = poleModeCount β W ε := by
  unfold poleList poleModeCount
  exact Finset.length_sort (· ≤ ·)

lemma mem_poleList_iff {β W ε : ℝ} {j : ℕ} :
    j ∈ poleList β W ε ↔ j ∈ poleFinset β W ε :=
  Finset.mem_sort (· ≤ ·)

/-- Pole index lookup for indices `i.1 ≥ trapModeCount β W ε`. -/
noncomputable def poleIdx (β W ε : ℝ) (i : Fin (finiteBetaModeCount β W ε))
    (h : ¬ i.1 < trapModeCount β W ε) : ℕ :=
  (poleList β W ε).get ⟨i.1 - trapModeCount β W ε, by
    rw [poleList_length]
    have := i.2
    unfold finiteBetaModeCount at this
    omega⟩

lemma poleIdx_mem {β W ε : ℝ} (i : Fin (finiteBetaModeCount β W ε))
    (h : ¬ i.1 < trapModeCount β W ε) :
    poleIdx β W ε i h ∈ poleFinset β W ε :=
  mem_poleList_iff.mp (List.get_mem _ _)

/-- Combined complex-frequency nodes (trapezoidal + perturbed Matsubara poles). -/
noncomputable def finiteBetaNode (W β ε η : ℝ)
    (i : Fin (finiteBetaModeCount β W ε)) : ℂ :=
  if h : i.1 < trapModeCount β W ε then
    trapNode W β ε ((i.1 : ℤ) - (M0Param (β * W) ε : ℤ))
  else
    -I * (matsubaraFreq β (poleIdx β W ε i h) : ℂ) + (η : ℂ)

/-- Combined scalar weights (trapezoidal + pole-limit weights `-c_j β η`). -/
noncomputable def finiteBetaScalarWeight (Γ₀ W β ε η : ℝ)
    (i : Fin (finiteBetaModeCount β W ε)) : ℂ :=
  if h : i.1 < trapModeCount β W ε then
    trapWeight Γ₀ W β ε ((i.1 : ℤ) - (M0Param (β * W) ε : ℤ))
  else
    -poleWeight Γ₀ W β ε (poleIdx β W ε i h) * ((β * η : ℝ) : ℂ)

/-- Combined matrix weights `w_i • 1` on `Fin m`. -/
noncomputable def finiteBetaWeight (m : ℕ) (Γ₀ W β ε η : ℝ)
    (i : Fin (finiteBetaModeCount β W ε)) : Matrix (Fin m) (Fin m) ℂ :=
  finiteBetaScalarWeight Γ₀ W β ε η i • (1 : Matrix (Fin m) (Fin m) ℂ)

lemma finiteBeta_node_im_neg {W β ε η : ℝ} (hW : 0 < W) (hβ : 0 < β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (i : Fin (finiteBetaModeCount β W ε)) :
    (finiteBetaNode W β ε η i).im < 0 := by
  unfold finiteBetaNode
  split_ifs with h
  · have hβW : 0 < β * W := mul_pos hβ hW
    have hL_pos : 0 < Real.log (1 / ε) := log_one_div_pos hε0 hε1
    obtain ⟨_, hα_lo, _, _, _, _, _, _, _, _, _⟩ := rounding_params_spec hβW hε0 hε1
    have hα_pos : 0 < alphaParam (β * W) ε :=
      lt_trans (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 3 * Real.log (1 / ε) / 32))) hα_lo
    unfold trapNode
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      zero_sub, one_mul, add_zero]
    nlinarith
  · simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, neg_zero, add_zero]
    have hν : 0 < matsubaraFreq β (poleIdx β W ε i h) := by unfold matsubaraFreq; positivity
    linarith

lemma finiteBeta_no_pole {W β ε η : ℝ} (hW : 0 < W) (hβ : 0 < β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hη : 0 < η) (i : Fin (finiteBetaModeCount β W ε)) :
    1 + Complex.exp ((β : ℂ) * finiteBetaNode W β ε η i) ≠ 0 := by
  unfold finiteBetaNode
  split_ifs with h
  · have hβW : 0 < β * W := mul_pos hβ hW
    obtain ⟨hcos_α, _, _, _, _, _, _, _, _, _, _⟩ := rounding_params_spec hβW hε0 hε1
    have harg : (β : ℂ) * trapNode W β ε ((i.1 : ℤ) - (M0Param (β * W) ε : ℤ)) =
        ((β * W : ℝ) : ℂ) *
          ((((((i.1 : ℤ) - (M0Param (β * W) ε : ℤ) : ℤ) : ℝ) * hParam (β * W) ε : ℝ) : ℂ) -
            I * (alphaParam (β * W) ε : ℂ)) := by
      unfold trapNode; push_cast; ring
    rw [harg]
    exact one_add_exp_ne_zero_of_cos_nonneg hcos_α _
  · exact matsubara_pole_perturb_no_pole hβ hη (poleIdx β W ε i h)

lemma finiteBeta_fermi_le {W β ε η : ℝ} (hW : 0 < W) (hβ : 0 < β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hη : 0 < η) (i : Fin (finiteBetaModeCount β W ε)) :
    ‖gu β 0 (finiteBetaNode W β ε η i)‖ ≤ max 1 (1 / (β * η)) := by
  unfold finiteBetaNode
  split_ifs with h
  · have h1 : ‖gu β 0 (trapNode W β ε ((i.1 : ℤ) - (M0Param (β * W) ε : ℤ)))‖ ≤ 1 :=
      trap_fermiThermal_norm_le_one hW hβ hε0 hε1 ⟨le_rfl, hβ.le⟩ _
    exact h1.trans (le_max_left _ _)
  · exact (matsubara_pole_perturb_fermi_le hβ hη (poleIdx β W ε i h)).trans (le_max_right _ _)

lemma finiteBeta_node_norm_le {W β ε η : ℝ} (hW : 0 < W) (hβ : 0 < β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hη : 0 < η) (i : Fin (finiteBetaModeCount β W ε)) :
    ‖finiteBetaNode W β ε η i‖ ≤ 8 * W * Real.log (1 / ε) + η := by
  set L : ℝ := Real.log (1 / ε)
  have hL_gt1 : 1 < L := log_one_div_gt_one hε0 hε1
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt1
  have hβW : 0 < β * W := mul_pos hβ hW
  obtain ⟨_, hα_lo, hα_hi, hh_pos, hνopt_eq, _, _, _, _, _, hdist_half⟩ :=
    rounding_params_spec hβW hε0 hε1
  set α : ℝ := alphaParam (β * W) ε
  set h : ℝ := hParam (β * W) ε
  set ν_opt : ℝ := nuOptParam (β * W) ε
  set ν_s : ℝ := nuStarParam (β * W) ε
  have hα_pos : 0 < α :=
    lt_trans (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 3 * L / 32))) hα_lo
  have hα_sq : α ^ 2 ≤ 3 * L / 32 := by
    calc α ^ 2 ≤ (alphaTarget ε) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_hi 2
      _ = 3 * L / 32 := Real.sq_sqrt (by positivity)
  unfold finiteBetaNode
  split_ifs with htr
  · set m : ℤ := (i.1 : ℤ) - (M0Param (β * W) ε : ℤ)
    have hm_abs : |(m : ℝ)| ≤ (M0Param (β * W) ε : ℝ) := by
      have hm_le : m.natAbs ≤ M0Param (β * W) ε := by
        unfold trapModeCount at htr; omega
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hm_le
    have hM0_le : (M0Param (β * W) ε : ℝ) * h ≤ Real.sqrt (L + α ^ 2) + h := by
      have hceil : (M0Param (β * W) ε : ℝ) ≤ Real.sqrt (L + α ^ 2) / h + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      calc (M0Param (β * W) ε : ℝ) * h ≤ (Real.sqrt (L + α ^ 2) / h + 1) * h :=
            mul_le_mul_of_nonneg_right hceil hh_pos.le
        _ = Real.sqrt (L + α ^ 2) + h := by field_simp [hh_pos.ne']
    have hsqrt_le : Real.sqrt (L + α ^ 2) ≤ 2 * L := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hα_le : α ≤ L := by nlinarith
    have hh_le : h ≤ 4 * L := by
      have h1 : h = 2 * Real.pi * α / L := rfl
      rw [h1, div_le_iff₀ hL_pos]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have h2 : 2 * Real.pi * α ≤ 2 * 4 * L := by nlinarith
      have hsq : α ≤ (1 / 2) * L := by nlinarith
      nlinarith
    have hnorm : ‖trapNode W β ε m‖ ≤ W * (|(m : ℝ)| * h + α) := by
      unfold trapNode
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW.le]
      refine mul_le_mul_of_nonneg_left ?_ hW.le
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hh_pos.le,
        Real.norm_of_nonneg hα_pos.le]
    have hmh : |(m : ℝ)| * h ≤ (M0Param (β * W) ε : ℝ) * h :=
      mul_le_mul_of_nonneg_right hm_abs hh_pos.le
    calc ‖trapNode W β ε m‖ ≤ W * (|(m : ℝ)| * h + α) := hnorm
      _ ≤ W * (Real.sqrt (L + α ^ 2) + h + α) := mul_le_mul_of_nonneg_left (by linarith) hW.le
      _ ≤ W * (2 * L + 4 * L + L) := mul_le_mul_of_nonneg_left (by linarith) hW.le
      _ ≤ 8 * W * L + η := by nlinarith
  · set j : ℕ := poleIdx β W ε i htr
    have hj_mem : j ∈ poleFinset β W ε := poleIdx_mem i htr
    have hνj_lt : matsubaraFreq (β * W) j < ν_s := ((mem_stripPoleFinset_iff hβW j).mp hj_mem).2
    have hνj_scale : matsubaraFreq β j = W * matsubaraFreq (β * W) j := by
      unfold matsubaraFreq; field_simp [hβ.ne', hW.ne']
    have hαt_pos : 0 < alphaTarget ε := Real.sqrt_pos.mpr (by positivity)
    have hνs_le : ν_s ≤ 8 * L := by
      have h1 : ν_s ≤ (3 / 2) * ν_opt := by linarith [(abs_le.mp hdist_half).2]
      have h2 : ν_opt ≤ Real.sqrt (24 * L) := by
        rw [hνopt_eq]
        have h2a : L / (2 * α) ≤ L / (2 * ((1 / 3) * alphaTarget ε)) :=
          div_le_div_of_nonneg_left hL_pos.le (by positivity) (by linarith)
        have h2b : L / (2 * ((1 / 3) * alphaTarget ε)) = Real.sqrt (24 * L) := by
          have hpos1 : 0 < L / (2 * ((1 / 3) * alphaTarget ε)) := by positivity
          rw [← Real.sqrt_sq hpos1.le]
          congr 1
          rw [div_pow, mul_pow, mul_pow,
            show (alphaTarget ε) ^ 2 = 3 * L / 32 from Real.sq_sqrt (by positivity)]
          field_simp [hL_pos.ne']; ring
        linarith
      have h3 : (3 / 2) * Real.sqrt (24 * L) ≤ 8 * L := by
        have hsq : ((3 / 2) * Real.sqrt (24 * L)) ^ 2 ≤ (8 * L) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      linarith
    have hνj_pos : 0 ≤ matsubaraFreq β j := by unfold matsubaraFreq; positivity
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hνj_pos, Real.norm_of_nonneg hη.le, hνj_scale]
    nlinarith

lemma finiteBeta_weight_norm_le {m : ℕ} {Γ₀ W β ε η : ℝ} (hΓ₀ : 0 < Γ₀) (hW : 0 < W)
    (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hη : 0 < η) (hβη : β * η ≤ 1)
    (i : Fin (finiteBetaModeCount β W ε)) :
    ‖finiteBetaWeight m Γ₀ W β ε η i‖ ≤ 6 * Γ₀ * W * (1 / ε) ^ 2 := by
  have hL_pos : 0 < Real.log (1 / ε) := log_one_div_pos hε0 hε1
  have hL_gt1 : 1 < Real.log (1 / ε) := log_one_div_gt_one hε0 hε1
  have hsqrtL_le : Real.sqrt (Real.log (1 / ε)) ≤ 1 / ε := by
    have h1 : Real.sqrt (Real.log (1 / ε)) ≤ Real.log (1 / ε) := by
      rw [Real.sqrt_le_left hL_pos.le]; nlinarith
    have h2 : Real.log (1 / ε) ≤ 1 / ε := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 / ε by positivity)]
    linarith
  have hrpow : ε ^ (-(3 : ℝ) / 32) ≤ 1 / ε := rpow_neg_three_div_32_le_inv hε0 hε1
  have hWmax_le : 6 * Γ₀ * W * Real.sqrt (Real.log (1 / ε)) * ε ^ (-(3 : ℝ) / 32) ≤
      6 * Γ₀ * W * (1 / ε) ^ 2 := by
    calc 6 * Γ₀ * W * Real.sqrt (Real.log (1 / ε)) * ε ^ (-(3 : ℝ) / 32)
        = (6 * Γ₀ * W) * (Real.sqrt (Real.log (1 / ε)) * ε ^ (-(3 : ℝ) / 32)) := by ring
      _ ≤ (6 * Γ₀ * W) * ((1 / ε) * (1 / ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsqrtL_le hrpow (Real.rpow_pos_of_pos hε0 _).le (by positivity))
            (by positivity)
      _ = 6 * Γ₀ * W * (1 / ε) ^ 2 := by ring
  unfold finiteBetaWeight
  rw [norm_smul]
  have hscalar : ‖finiteBetaScalarWeight Γ₀ W β ε η i‖ ≤ 6 * Γ₀ * W * (1 / ε) ^ 2 := by
    unfold finiteBetaScalarWeight
    split_ifs with h
    · exact (gaussian_finite_beta_trap_weight_bound hΓ₀ hW hβ hε0 hε1 _).2.trans hWmax_le
    · have hj_mem : poleIdx β W ε i h ∈ poleFinset β W ε := poleIdx_mem i h
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_pos hβ hη).le]
      have h1 := (gaussian_finite_beta_pole_weight_bound hΓ₀ hW hβ hε0 hε1 hj_mem).trans hWmax_le
      calc ‖poleWeight Γ₀ W β ε (poleIdx β W ε i h)‖ * (β * η)
          ≤ 6 * Γ₀ * W * (1 / ε) ^ 2 * 1 := mul_le_mul h1 hβη (mul_pos hβ hη).le (by positivity)
        _ = 6 * Γ₀ * W * (1 / ε) ^ 2 := mul_one _
  calc ‖finiteBetaScalarWeight Γ₀ W β ε η i‖ * ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖
      ≤ 6 * Γ₀ * W * (1 / ε) ^ 2 * 1 :=
        mul_le_mul hscalar norm_one_matrix_le (norm_nonneg _) (by positivity)
    _ = 6 * Γ₀ * W * (1 / ε) ^ 2 := mul_one _

/-- **Quadrature error bound (`IsNodeQuad`) for the finite-`β` perturbed-pole complex-frequency
    node rule.** -/
theorem finiteBeta_isNodeQuad (m : ℕ) {Γ₀ W β ε η T : ℝ} (hΓ₀ : 0 < Γ₀) (hW : 0 < W)
    (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hη : 0 < η) (hβη : β * η ≤ 1 / 2) :
    IsNodeQuad (gaussΓ m Γ₀ W) β T
      (2 * Γ₀ * W * ε + (poleModeCount β W ε : ℝ) * (6 * Γ₀ * W * (1 / ε) ^ 2) * ((2 * β + T) * η))
      (finiteBetaNode W β ε η) (finiteBetaWeight m Γ₀ W β ε η) := by
  intro s u hs hsT hu huβ
  rw [KΓ_gauss_eq_gaussianBathJ]
  have hsum_mat :
      (∑ i : Fin (finiteBetaModeCount β W ε),
        (gu β u (finiteBetaNode W β ε η i) * Complex.exp (-I * finiteBetaNode W β ε η i * (s : ℂ))) •
          finiteBetaWeight m Γ₀ W β ε η i) =
      (∑ i : Fin (finiteBetaModeCount β W ε),
        (gu β u (finiteBetaNode W β ε η i) * Complex.exp (-I * finiteBetaNode W β ε η i * (s : ℂ))) *
          finiteBetaScalarWeight Γ₀ W β ε η i) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold finiteBetaWeight
    rw [smul_smul]
  rw [hsum_mat, ← sub_smul, norm_smul]
  -- Split the `Fin (M_trap + M_pole)` sum into trapezoidal + perturbed-pole sums
  set M_trap : ℕ := trapModeCount β W ε
  set M_pole : ℕ := poleModeCount β W ε
  have hsplit :
      (∑ i : Fin (finiteBetaModeCount β W ε),
        (gu β u (finiteBetaNode W β ε η i) * Complex.exp (-I * finiteBetaNode W β ε η i * (s : ℂ))) *
          finiteBetaScalarWeight Γ₀ W β ε η i) =
      (∑ k ∈ Finset.Icc (-(M0Param (β * W) ε : ℤ)) (M0Param (β * W) ε : ℤ),
        trapWeight Γ₀ W β ε k * fermiThermal β u (trapNode W β ε k) *
          Complex.exp (-I * trapNode W β ε k * (s : ℂ))) +
      (∑ j ∈ poleFinset β W ε,
        (gu β u (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) *
          Complex.exp (-I * (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) * (s : ℂ))) *
          (-poleWeight Γ₀ W β ε j * ((β * η : ℝ) : ℂ))) := by
    change (∑ i : Fin (M_trap + M_pole),
        (gu β u (finiteBetaNode W β ε η i) * Complex.exp (-I * finiteBetaNode W β ε η i * (s : ℂ))) *
          finiteBetaScalarWeight Γ₀ W β ε η i) = _
    rw [Fin.sum_univ_add]
    apply congrArg₂ (· + ·)
    · -- Trapezoidal part
      have hbi : (∑ i : Fin M_trap,
          (gu β u (finiteBetaNode W β ε η (Fin.castAdd M_pole i)) *
            Complex.exp (-I * finiteBetaNode W β ε η (Fin.castAdd M_pole i) * (s : ℂ))) *
            finiteBetaScalarWeight Γ₀ W β ε η (Fin.castAdd M_pole i)) =
        ∑ i ∈ Finset.range M_trap,
          trapWeight Γ₀ W β ε ((i : ℤ) - (M0Param (β * W) ε : ℤ)) *
            fermiThermal β u (trapNode W β ε ((i : ℤ) - (M0Param (β * W) ε : ℤ))) *
            Complex.exp (-I * trapNode W β ε ((i : ℤ) - (M0Param (β * W) ε : ℤ)) * (s : ℂ)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i =>
          trapWeight Γ₀ W β ε ((i : ℤ) - (M0Param (β * W) ε : ℤ)) *
            fermiThermal β u (trapNode W β ε ((i : ℤ) - (M0Param (β * W) ε : ℤ))) *
            Complex.exp (-I * trapNode W β ε ((i : ℤ) - (M0Param (β * W) ε : ℤ)) * (s : ℂ)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold finiteBetaNode finiteBetaScalarWeight
        have hi_lt : (Fin.castAdd M_pole i).1 < trapModeCount β W ε := i.2
        rw [dite_eq_left hi_lt, dite_eq_left hi_lt]
        simp only [Fin.val_castAdd]
        have hgu : gu β u (trapNode W β ε ((i.1 : ℤ) - (M0Param (β * W) ε : ℤ))) =
            fermiThermal β u (trapNode W β ε ((i.1 : ℤ) - (M0Param (β * W) ε : ℤ))) := rfl
        rw [hgu]; ring
      rw [hbi]
      refine Finset.sum_nbij' (fun i : ℕ => (i : ℤ) - (M0Param (β * W) ε : ℤ))
        (fun k : ℤ => (k + (M0Param (β * W) ε : ℤ)).toNat) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; unfold M_trap trapModeCount at hi; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; unfold M_trap trapModeCount; omega
      · intro i _; simp
      · intro k hk
        rw [Finset.mem_Icc] at hk
        show (((k + (M0Param (β * W) ε : ℤ)).toNat : ℕ) : ℤ) - (M0Param (β * W) ε : ℤ) = k
        omega
      · intro i _; rfl
    · -- Perturbed Matsubara pole part
      set f : ℕ → ℂ := fun j =>
        (gu β u (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) *
          Complex.exp (-I * (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) * (s : ℂ))) *
          (-poleWeight Γ₀ W β ε j * ((β * η : ℝ) : ℂ))
      have h1 : (∑ i : Fin M_pole,
          (gu β u (finiteBetaNode W β ε η (Fin.natAdd M_trap i)) *
            Complex.exp (-I * finiteBetaNode W β ε η (Fin.natAdd M_trap i) * (s : ℂ))) *
            finiteBetaScalarWeight Γ₀ W β ε η (Fin.natAdd M_trap i)) =
        ∑ i : Fin (poleList β W ε).length, f ((poleList β W ε).get i) := by
        refine Fintype.sum_equiv (finCongr (poleList_length β W ε).symm) _ _ fun i => ?_
        have hnot : ¬ (Fin.natAdd M_trap i).1 < trapModeCount β W ε := by
          simp only [Fin.val_natAdd, M_trap]; omega
        have hj_eq : poleIdx β W ε (Fin.natAdd M_trap i) hnot =
            (poleList β W ε).get (finCongr (poleList_length β W ε).symm i) := by
          unfold poleIdx
          congr 1
          apply Fin.ext
          simp only [Fin.val_natAdd, finCongr_apply, Fin.val_cast, M_trap]
          omega
        unfold finiteBetaNode finiteBetaScalarWeight
        rw [dite_eq_right hnot, dite_eq_right hnot, hj_eq]
      rw [h1]
      have hlist_sum : ∀ (l : List ℕ), (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.sum_cons, ← ih]
          exact Fin.sum_univ_succ (fun i : Fin (l.length + 1) => f ((a :: l).get i))
      have hnodup_sum : ∀ (l : List ℕ), l.Nodup → (l.map f).sum = ∑ j ∈ l.toFinset, f j := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1), ih hnd.2]
      have htoFinset : (poleList β W ε).toFinset = poleFinset β W ε := by
        ext j
        rw [List.mem_toFinset, mem_poleList_iff]
      have hnd : (poleList β W ε).Nodup := Finset.sort_nodup (poleFinset β W ε) (· ≤ ·)
      rw [hlist_sum, hnodup_sum (poleList β W ε) hnd, htoFinset]
  -- Now bound the scalar difference via triangle inequality
  have hscalar_err :
      ‖gaussianBathJ Γ₀ W β s u -
        ∑ i : Fin (finiteBetaModeCount β W ε),
          (gu β u (finiteBetaNode W β ε η i) * Complex.exp (-I * finiteBetaNode W β ε η i * (s : ℂ))) *
            finiteBetaScalarWeight Γ₀ W β ε η i‖ ≤
      2 * Γ₀ * W * ε + (M_pole : ℝ) * (6 * Γ₀ * W * (1 / ε) ^ 2) * ((2 * β + T) * η) := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (gaussianBathJ Γ₀ W β s u)
      (gaussianBathJApprox Γ₀ W β ε s u)
      (∑ i : Fin (finiteBetaModeCount β W ε),
        (gu β u (finiteBetaNode W β ε η i) * Complex.exp (-I * finiteBetaNode W β ε η i * (s : ℂ))) *
          finiteBetaScalarWeight Γ₀ W β ε η i)
    have hquad := gaussian_finite_beta_quadrature_bound hΓ₀ hW hβ hε0 hε1 hs ⟨hu, huβ⟩
    have hpert :
        ‖gaussianBathJApprox Γ₀ W β ε s u -
          ∑ i : Fin (finiteBetaModeCount β W ε),
            (gu β u (finiteBetaNode W β ε η i) * Complex.exp (-I * finiteBetaNode W β ε η i * (s : ℂ))) *
              finiteBetaScalarWeight Γ₀ W β ε η i‖ ≤
        (M_pole : ℝ) * (6 * Γ₀ * W * (1 / ε) ^ 2) * ((2 * β + T) * η) := by
      rw [hsplit]
      unfold gaussianBathJApprox
      have hcancel :
          ((∑ m ∈ Finset.Icc (-(M0Param (β * W) ε : ℤ)) (M0Param (β * W) ε : ℤ),
              trapWeight Γ₀ W β ε m * fermiThermal β u (trapNode W β ε m) *
                Complex.exp (-I * trapNode W β ε m * (s : ℂ))) +
            (∑ j ∈ poleFinset β W ε,
              poleWeight Γ₀ W β ε j * Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
                Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ))) -
          ((∑ k ∈ Finset.Icc (-(M0Param (β * W) ε : ℤ)) (M0Param (β * W) ε : ℤ),
              trapWeight Γ₀ W β ε k * fermiThermal β u (trapNode W β ε k) *
                Complex.exp (-I * trapNode W β ε k * (s : ℂ))) +
            (∑ j ∈ poleFinset β W ε,
              (gu β u (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) *
                Complex.exp (-I * (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) * (s : ℂ))) *
                (-poleWeight Γ₀ W β ε j * ((β * η : ℝ) : ℂ)))) =
          -(∑ j ∈ poleFinset β W ε,
              ((gu β u (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) *
                Complex.exp (-I * (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) * (s : ℂ))) *
                (-poleWeight Γ₀ W β ε j * ((β * η : ℝ) : ℂ)) -
              poleWeight Γ₀ W β ε j * Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
                Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ))) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hcancel, norm_neg]
      have hL_pos : 0 < Real.log (1 / ε) := log_one_div_pos hε0 hε1
      have hL_gt1 : 1 < Real.log (1 / ε) := log_one_div_gt_one hε0 hε1
      have hsqrtL_le : Real.sqrt (Real.log (1 / ε)) ≤ 1 / ε := by
        have h1 : Real.sqrt (Real.log (1 / ε)) ≤ Real.log (1 / ε) := by
          rw [Real.sqrt_le_left hL_pos.le]; nlinarith
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 / ε by positivity)]
      have hWmax_le : 6 * Γ₀ * W * Real.sqrt (Real.log (1 / ε)) * ε ^ (-(3 : ℝ) / 32) ≤
          6 * Γ₀ * W * (1 / ε) ^ 2 := by
        calc 6 * Γ₀ * W * Real.sqrt (Real.log (1 / ε)) * ε ^ (-(3 : ℝ) / 32)
            = (6 * Γ₀ * W) * (Real.sqrt (Real.log (1 / ε)) * ε ^ (-(3 : ℝ) / 32)) := by ring
          _ ≤ (6 * Γ₀ * W) * ((1 / ε) * (1 / ε)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hsqrtL_le (rpow_neg_three_div_32_le_inv hε0 hε1)
                  (Real.rpow_pos_of_pos hε0 _).le (by positivity)) (by positivity)
          _ = 6 * Γ₀ * W * (1 / ε) ^ 2 := by ring
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ poleFinset β W ε,
            ‖(gu β u (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) *
                Complex.exp (-I * (-I * (matsubaraFreq β j : ℂ) + (η : ℂ)) * (s : ℂ))) *
                (-poleWeight Γ₀ W β ε j * ((β * η : ℝ) : ℂ)) -
              poleWeight Γ₀ W β ε j * Complex.exp (-I * (u : ℂ) * (matsubaraFreq β j : ℂ)) *
                Complex.exp (-(matsubaraFreq β j * s : ℝ) : ℂ)‖
          ≤ ∑ _j ∈ poleFinset β W ε, (6 * Γ₀ * W * (1 / ε) ^ 2 * ((2 * β + T) * η)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have h1 := matsubara_pole_perturb_err hβ hη hβη hs hsT hu huβ j (poleWeight Γ₀ W β ε j)
            have h2 := (gaussian_finite_beta_pole_weight_bound hΓ₀ hW hβ hε0 hε1 hj).trans hWmax_le
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (by have := hs.trans hsT; positivity))
        _ = (M_pole : ℝ) * (6 * Γ₀ * W * (1 / ε) ^ 2) * ((2 * β + T) * η) := by
            rw [Finset.sum_const, nsmul_eq_mul]; unfold M_pole poleModeCount; ring
    linarith
  calc _ ≤ (2 * Γ₀ * W * ε + (M_pole : ℝ) * (6 * Γ₀ * W * (1 / ε) ^ 2) * ((2 * β + T) * η)) * 1 :=
        mul_le_mul hscalar_err norm_one_matrix_le (norm_nonneg _)
          (by have := hs.trans hsT; positivity)
    _ = _ := mul_one _

end PolePerturbedRule

/-! ### Section 3: Simultaneous `LevelBits` and `BitComputes` from `ModeData` -/

section ModesBitBridge

/-- Comparing `bits k` against `bits d`: for `k ≥ 1`, `d ≥ 1`, `bits k R μ ε ≤ k * bits d R μ ε + 1`. -/
lemma bits_mul_le_of_pos {k d : ℕ} {R μ ε : ℝ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (bits k R μ ε : ℝ) ≤ (k : ℝ) * (bits d R μ ε : ℝ) + 1 := by
  have hA : 0 ≤ Real.log (5 * R / μ ^ 2) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hB : 0 ≤ Real.log (2 / (μ * ε)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := bits_le k hR hμ hμ1 hε hε1
  have h2 : 2 * ((d : ℝ) * Real.log (5 * R / μ ^ 2) + Real.log (2 / (μ * ε))) ≤
      (bits d R μ ε : ℝ) := Nat.le_ceil _
  have h3 : 2 * (Real.log (5 * R / μ ^ 2) + Real.log (2 / (μ * ε))) ≤ (bits d R μ ε : ℝ) := by
    have : Real.log (5 * R / μ ^ 2) ≤ (d : ℝ) * Real.log (5 * R / μ ^ 2) :=
      le_mul_of_one_le_left hA hdR
    linarith
  have h4 : 2 * ((k : ℝ) * Real.log (5 * R / μ ^ 2) + Real.log (2 / (μ * ε))) ≤
      (k : ℝ) * (2 * (Real.log (5 * R / μ ^ 2) + Real.log (2 / (μ * ε)))) := by
    have : Real.log (2 / (μ * ε)) ≤ (k : ℝ) * Real.log (2 / (μ * ε)) :=
      le_mul_of_one_le_left hB hkR
    linarith
  have h5 : (k : ℝ) * (2 * (Real.log (5 * R / μ ^ 2) + Real.log (2 / (μ * ε)))) ≤
      (k : ℝ) * (bits d R μ ε : ℝ) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

set_option maxHeartbeats 600000 in
/-- **Simultaneous `LevelBits` and `BitComputes` from `ModeData`.**
    Mirrors `Folds.prop_modes` and additionally extracts the unleveled `Arith.BitComputes`
    certificate via `DComputes.bcomputes` and `BComputes.bitComputes`, with
    `b_bit ≤ k * b_level + 1`. -/
theorem prop_modes_bitComputes :
    ∃ K : ℕ, ∀ (m P M : ℕ) (T L δ Q B ℓ : ℝ), 0 ≤ T → 1 ≤ L → 0 < δ → δ < 1 / 2 →
      1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → 0 ≤ ℓ → ∀ (Ω : Type u) (β : Ω → ℝ)
        (Γ : Ω → ℂ → Matrix (Fin m) (Fin m) ℂ) (z : Ω → Fin M → ℂ)
        (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)),
        ModeData P T L δ Q β Γ z W → DriveAdmissible T B ℓ h₀ l →
          ∃ (N : ℕ) (out : Ω → ℂ) (k b_level b_bit : ℕ),
            LevelBits (modeInputs β z W h₀ l N) {out} k b_level (δ / 2) ∧
            BitComputes (modeInputs β z W h₀ l N) {out} k b_bit (δ / 2) ∧
            (∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b_level ∧ ‖x ω‖ ≤ 2 ^ b_bit) ∧
            (k : ℝ) ≤ 2 ^ m * 4 ^ ((P + 1) * (m * (M + 1))) *
              ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
            (b_level : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
            (b_bit : ℝ) ≤ (k : ℝ) * (b_level : ℝ) + 1 ∧
            (N : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF (Γ ω) (β ω) T (h₀ ω) (l.map fun g => g ω) c ∧
              ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K, hK⟩ := MPar.poly
  refine ⟨K, fun m P M T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ Ω β Γ z W h₀ l A H => ?_⟩
  let θ : MPar := ⟨l.length, P, m, M, L, δ, Q, B, ℓ, hL, hδ, hδ2, hQ, hM, hB, hℓ⟩
  have hNs : θ.Ns ≠ 0 := by unfold MPar.Ns; omega
  obtain ⟨h1R, hR1, hR2⟩ := θ.one_le_R
  obtain ⟨d1, d2, d3⟩ := θ.D_ok
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hTL : ∀ ω, T ≤ L ∧ β ω ≤ L ∧ T + β ω ≤ L := fun ω => by
    have h1 := A.len ω
    have h2 := A.β_pos ω
    have h3 : 0 ≤ P * T := mul_nonneg hP hT
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hq0 : 0 ≤ Q * (1 + Q) := by nlinarith
  have hqR : Q * (1 + Q) ≤ θ.R := by
    have e1 : 0 ≤ θ.B := hB
    have e2 : 1 ≤ θ.L := hL
    have e3 : θ.Q * (1 + θ.Q) = Q * (1 + Q) := rfl
    linarith
  have hKn : NKnown (fun ω => nodeFam (z ω) (W ω)) (modeInputs β z W h₀ l θ.Ns) β Q θ.R θ.μ :=
    A.toNodeData.known hQ hqR θ.Ns
  have hR := H.refine hNs
  have hin := modeInputs_le (N := θ.Ns) A.toNodeData hT hB hQ H
  have hz := θ.z₀_pos
  have hlen : (l.flatMap (famRefine θ.Ns)).length = θ.J := by
    rw [length_famRefine_flatMap]; rfl
  obtain ⟨za, zb, hc, hval⟩ := sparse_values (P := P) (E := θ.E) (D := θ.D) (T := L) (δ := θ.δ')
    hKn (fun ω => (A.β_pos ω).le) (.inl rfl) (h₀ := h₀)
    (fun x hx => .inr (.inr (.inr (.inr (.inl hx))))) (l := l.flatMap (famRefine θ.Ns))
    (fun s hs => ⟨stepIn_sub β z W h₀ l hNs hs, hR.kind s hs⟩) (card_auxG m P M m)
    (card_mode m P M) rfl d1 d2 d3 θ.N_eq.le hB θ.δ'_pos θ.δ'_lt (fun ω => (H.prep ω).2.2)
    (fun ω s hs => (hR.step ω s hs).2) (fun ω => by
      have := hR.time ω; linarith [(hTL ω).2.2]) (by rw [hlen]; exact hR1)
  rw [hlen] at hc
  obtain ⟨-, c₀', hc₀', hsgn'⟩ := sgn_const (l.flatMap (famRefine θ.Ns)) hR.kind
  obtain ⟨c₀, hc₀, hs1, hsgn⟩ : ∃ c₀ ∈ gauss, ‖c₀‖ ≤ 1 ∧
      ∀ ω, sgnF ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) = c₀ := by
    by_cases h : ‖c₀'‖ ≤ 1
    · exact ⟨c₀', hc₀', h, hsgn'⟩
    · refine ⟨1, gauss.one_mem, by simp, fun ω => absurd ?_ h⟩
      rw [← hsgn' ω]; exact (norm_sgnF _).le
  have hT0 : ∀ ω, ∃ c, IsDrivenCorrF (Γ ω) (β ω) T (h₀ ω) (l.map fun g => g ω) c ∧
      (Real.exp (-β ω * ‖h₀ ω‖) / 2 ≤
        ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ ∧
        ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
          ((l.map fun g => g ω).flatMap (FLeg.refine θ.Ns))‖ ≤
            2 * ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖) ∧
      ‖auxCorrF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
        ((l.map fun g => g ω).flatMap (FLeg.refine θ.Ns)) - c‖ ≤ δ / 4 := by
    intro ω
    have hβ := A.β_pos ω
    obtain ⟨c, hcω⟩ := exists_corrD (A.int ω) (A.pos ω) hβ hT (H.prep ω).1 (H.prep ω).2.1 hℓ
      (H.good ω) (H.time' ω)
    obtain ⟨hε0, hεW⟩ := eps_len (m := m) (P := P) hT hβ hδ
    obtain ⟨a1, a3⟩ := node_driven (A.int ω) (A.pos ω) hβ hT (A.quad ω) hε0 (by linarith)
      (H.prep ω).1 (H.prep ω).2.1 hℓ (H.good ω) (H.time' ω) hcω hNs
    refine ⟨c, hcω, a1, a3.trans ?_⟩
    have hb : bΓ (Γ ω) ≤ m * (4 * Q + 2) := by
      unfold bΓ
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h2 : 4 * (∫ x : ℝ, ‖Γ ω x‖) + 2 ≤ 4 * Q + 2 := by linarith [A.mass ω]
      refine (Real.sqrt_le_sqrt h2).trans ?_
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hNK : 32 * (P + 1) * ℓ * (1 + m * (4 * Q + 2)) * L ^ 2 / δ ≤ θ.Ns := by
      refine (Nat.le_ceil _).trans ?_
      show _ ≤ ((⌈_⌉₊ + 1 : ℕ) : ℝ)
      push_cast
      exact le_add_of_nonneg_right zero_le_one
    have := steps_small (P := P) (m := m) hT (A.len ω) hβ hδ hℓ (bΓ_nonneg (Γ ω)) hb hNs hNK
    linarith
  have key : ∀ ω, θ.μ ≤ ‖zb ω‖ ∧ ‖za ω / zb ω‖ ≤ 3 ∧
      ∃ c, IsDrivenCorrF (Γ ω) (β ω) T (h₀ ω) (l.map fun g => g ω) c ∧
        ‖c₀ * (za ω / zb ω) - c‖ ≤ δ / 2 := fun ω => by
    obtain ⟨c, hcω, ⟨a1, a2⟩, a3⟩ := hT0 ω
    rw [← famRefine_flatMap] at a2 a3
    have hz2 : θ.z₀ ≤ ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ := by
      refine le_trans ?_ a1
      unfold MPar.z₀
      gcongr ?_ / 2
      refine Real.exp_le_exp.mpr ?_
      have h5 : β ω * ‖h₀ ω‖ ≤ L * B :=
        mul_le_mul (hTL ω).2.1 (H.prep ω).2.2 (norm_nonneg _) (by linarith)
      show -(L * B) ≤ _
      linarith
    have hδ4 : δ / 4 < 1 / 2 := by linarith
    obtain ⟨e1, e2⟩ := norm_div_sub_div_le hz (show 0 < δ / 4 by positivity) hδ4 hz2 a2
      (hval ω).1 (hval ω).2
    have hb0 : 0 < ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ :=
      hz.trans_le hz2
    have hab : ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
        ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
        auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ ≤ 2 := by
      rw [norm_div, div_le_iff₀ hb0]; exact a2
    have hzb : θ.μ ≤ ‖zb ω‖ := by
      have h1 := norm_sub_norm_le (auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
        ([] : List (FStep m P))) (zb ω)
      rw [norm_sub_rev] at h1
      have h2 := (hval ω).2
      have h3 : θ.δ' ≤ θ.z₀ / 2 := by
        have : θ.δ' = θ.z₀ * (δ / 4) / 8 := rfl
        rw [this]; nlinarith
      unfold MPar.μ; linarith
    refine ⟨hzb, ?_, c, hcω, ?_⟩
    · have := norm_sub_norm_le (za ω / zb ω) (auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
        ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
          auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P)))
      linarith
    · have e : c₀ * (za ω / zb ω) - c = c₀ * (za ω / zb ω - auxValF (nodeFam (z ω) (W ω)) (β ω)
          (h₀ ω) ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
            auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))) +
          (auxCorrF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
            ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) - c) := by
        rw [auxCorrF, hsgn ω]; ring
      rw [e]
      have f1 : ‖c₀ * (za ω / zb ω - auxValF (nodeFam (z ω) (W ω)) (β ω)
          (h₀ ω) ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
            auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P)))‖ ≤ δ / 4 := by
        rw [norm_mul]
        exact (mul_le_mul hs1 e2 (norm_nonneg _) zero_le_one).trans (one_mul _).le
      refine (norm_add_le_of_le f1 a3).trans ?_
      linarith
  have h3R : (3 : ℝ) ≤ θ.R := by
    have e1 : 0 ≤ θ.B := hB
    have e2 : 1 ≤ θ.L := hL
    have e3 : 0 ≤ θ.Q * (1 + θ.Q) := hq0
    linarith
  have hprog : DComputes θ.R θ.μ (modeInputs β z W h₀ l θ.Ns) {fun ω => c₀ * (za ω / zb ω)}
      θ.k θ.d :=
    hc.bind (k' := 3) (d' := 2) fun S₁ _ g1 =>
      (((dcost_gauss hc₀ (hs1.trans h1R)).le le_rfl (Nat.zero_le _)).mul
        (dcost_div (g1 (.inl rfl)) (g1 (.inr rfl)) (fun ω => (key ω).1)
          fun ω => (key ω).2.1.trans h3R) fun ω => by
            rw [norm_mul]
            exact (mul_le_mul hs1 (key ω).2.1 (norm_nonneg _) zero_le_one).trans
              (by linarith)).le (by omega) le_rfl
  have hinR : ∀ x ∈ modeInputs β z W h₀ l θ.Ns, ∀ ω, ‖x ω‖ ≤ θ.R := fun x hx ω =>
    (hin x hx ω).trans hR2
  have hd0 : θ.d ≠ 0 := by unfold MPar.d; omega
  have hk0 : θ.k ≠ 0 := by unfold MPar.k; omega
  have hLevelBit := hprog.levelBits hinR h1R θ.μ_pos θ.μ_le (show 0 < δ / 2 by positivity)
    (by linarith) hd0
  have hBitComp := hprog.bcomputes.bitComputes hinR h1R θ.μ_pos θ.μ_le
    (show 0 < δ / 2 by positivity) (by linarith)
  obtain ⟨-, hpow_d⟩ := bits_spec θ.d h1R θ.μ_pos θ.μ_le (show 0 < δ / 2 by positivity)
    (by linarith)
  obtain ⟨-, hpow_k⟩ := bits_spec θ.k h1R θ.μ_pos θ.μ_le (show 0 < δ / 2 by positivity)
    (by linarith)
  have hbb := bits_mul_le_of_pos (k := θ.k) (d := θ.d) (by unfold MPar.k; omega)
    (by unfold MPar.d; omega) h1R θ.μ_pos θ.μ_le (show 0 < δ / 2 by positivity) (by linarith)
  obtain ⟨k1, k2, k3⟩ := hK θ
  have eN : (θ.N : ℝ) = 4 ^ ((P + 1) * (m * (M + 1))) := by
    have : θ.N = 4 ^ ((P + 1) * (m * (M + 1))) := by
      show 4 ^ ((P + 1) * (m + M * m)) = _
      congr 1; ring
    rw [this]; push_cast; rfl
  rw [eN] at k1
  exact ⟨θ.Ns, fun ω => c₀ * (za ω / zb ω), θ.k, θ.b, bits θ.k θ.R θ.μ (δ / 2),
    hLevelBit, hBitComp,
    fun x hx ω => ⟨(hinR x hx ω).trans (hpow_d hd0), (hinR x hx ω).trans (hpow_k hk0)⟩,
    k1, k2, hbb, k3, fun ω => (key ω).2.2⟩

end ModesBitBridge

/-! ### Section 4: Part (b) — Full driven `(P + 1)`-fold thermal correlator at fixed `β > 0` -/

section CorrelatorBits

/-- Contour length upper bound `L = 1 + 2 (P + 1) T + β ≥ 1`. -/
noncomputable def finiteBetaL (P : ℕ) (β T : ℝ) : ℝ :=
  1 + 2 * ((P : ℝ) + 1) * T + β

/-- Quadrature tolerance `ε` for the finite-`β` pole-corrected Gaussian rule. -/
noncomputable def finiteBetaTol (m P : ℕ) (Γ₀ W β T δ : ℝ) : ℝ :=
  δ / (128 * (m : ℝ) ^ 2 * finiteBetaL P β T ^ 2 * (1 + Γ₀ * W))

/-- Matsubara pole perturbation `η > 0` so the pole-limit approximation error is `≤ δ / (64 m² L²)`. -/
noncomputable def finiteBetaEta (m P : ℕ) (Γ₀ W β T δ : ℝ) : ℝ :=
  let ε := finiteBetaTol m P Γ₀ W β T δ
  δ / (128 * (m : ℝ) ^ 2 * finiteBetaL P β T ^ 2 *
    ((poleModeCount β W ε : ℝ) + 1) * (6 * Γ₀ * W * (1 / ε) ^ 2 + 1) *
    (2 * β + T + 1) * (2 * β + 1))

/-- Inputs for the finite-`β` pole-corrected Gaussian correlator program. -/
noncomputable def finiteBetaInputs {Ω : Type*} {m P : ℕ} (Γ₀ W β T δ : ℝ)
    (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)) (N : ℕ) : Set (Ω → ℂ) :=
  let ε := finiteBetaTol m P Γ₀ W β T δ
  let η := finiteBetaEta m P Γ₀ W β T δ
  modeInputs (fun _ => β) (fun _ => finiteBetaNode W β ε η)
    (fun _ => finiteBetaWeight m Γ₀ W β ε η) h₀ l N

set_option maxHeartbeats 800000 in
/-- **Part (b): Full driven `(P + 1)`-fold thermal correlator at fixed `β > 0` with both
    `BitComputes` and `LevelBits` guarantees.**
    For any fixed `m > 0`, `P : ℕ`, `Γ₀ > 0`, `W > 0`, and `β > 0`, there is a constant `K`
    (depending only on `m, P, Γ₀, W, β`) such that for all `T ≥ 0` and `0 < δ < 1/2`:
    - the tolerance `ε = finiteBetaTol m P Γ₀ W β T δ` satisfies `0 < ε ≤ 1/4` and
      `1 / ε ≤ ((2 + T) / δ)^K`,
    - the pole-corrected mode set has `M ≤ 4 log(1/ε) + 2 β W √(log(1/ε)) + 4` modes, all in the
      open lower half-plane,
    - for every admissible family of `n` driven legs (`DriveAdmissible T B ℓ h₀ l`), one
      straight-line program computes every driven `(P + 1)`-fold thermal correlator to accuracy
      `δ / 2` in exact arithmetic and within `δ / 2` under rounding to `2^{-b}` (total error `≤ δ`),
      with operation count `k`, bit precision `b` (both `BitComputes` and `LevelBits`), and step
      count `N` all bounded by `((2 + T) / δ)^K ((n + 1)(1 + B)(1 + ℓ))^K`, and all inputs of
      modulus at most `2^b`. -/
theorem gaussian_finite_beta_correlator_bits {m : ℕ} (hm : 0 < m) (P : ℕ)
    {Γ₀ W β : ℝ} (hΓ₀ : 0 < Γ₀) (hW : 0 < W) (hβ : 0 < β) :
    ∃ K : ℕ, ∀ (T δ : ℝ), 0 ≤ T → 0 < δ → δ < 1 / 2 →
      let ε := finiteBetaTol m P Γ₀ W β T δ
      let η := finiteBetaEta m P Γ₀ W β T δ
      0 < ε ∧ ε ≤ 1 / 4 ∧ 1 / ε ≤ ((2 + T) / δ) ^ K ∧
      ((finiteBetaModeCount β W ε : ℝ) ≤
        4 * Real.log (1 / ε) + 2 * β * W * Real.sqrt (Real.log (1 / ε)) + 4) ∧
      (∀ i : Fin (finiteBetaModeCount β W ε), (finiteBetaNode W β ε η i).im < 0) ∧
      ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)),
        0 ≤ B → 0 ≤ ℓ → DriveAdmissible T B ℓ h₀ l →
          ∃ (N : ℕ) (out : Ω → ℂ) (k b_level b : ℕ),
            BitComputes (finiteBetaInputs Γ₀ W β T δ h₀ l N) {out} k b (δ / 2) ∧
            LevelBits (finiteBetaInputs Γ₀ W β T δ h₀ l N) {out} k b_level (δ / 2) ∧
            (k : ℝ) ≤ ((2 + T) / δ) ^ K * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            (b : ℝ) ≤ ((2 + T) / δ) ^ K * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            (b_level : ℝ) ≤ ((2 + T) / δ) ^ K * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            (N : ℝ) ≤ ((2 + T) / δ) ^ K * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            (∀ x ∈ finiteBetaInputs Γ₀ W β T δ h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b_level ∧ ‖x ω‖ ≤ 2 ^ b) ∧
            ∀ ω, ∃ c, IsDrivenCorrF (gaussΓ m Γ₀ W) β T (h₀ ω) (l.map fun g => g ω) c ∧
              ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K₀, hK₀⟩ := prop_modes_bitComputes.{u}
  -- Precompute uniform polynomial exponents depending ONLY on `m, P, Γ₀, W, β`
  set kL : ℕ := ⌈1 + 2 * ((P : ℝ) + 1) + β⌉₊ + 1 with hkL
  set kE : ℕ := ⌈128 * (m : ℝ) ^ 2 * (1 + Γ₀ * W)⌉₊ + (2 * kL + 1) with hkE
  set kM : ℕ := ⌈9 + 2 * β * W⌉₊ + kE with hkM
  set kNode : ℕ := ⌈8 * W + 1 / (2 * β)⌉₊ + kE with hkNode
  set kW : ℕ := ⌈6 * Γ₀ * W⌉₊ + 2 * kE with hkW
  set cEta : ℝ := 128 * (m : ℝ) ^ 2 * (6 * Γ₀ * W + 1) * (2 * β + 1) ^ 2 / β with hcEta
  set kEta : ℕ := ⌈cEta⌉₊ + (2 * kL + kM + 2 * kE + 2) with hkEta
  set kQ : ℕ := max (max (max (max (max 1 kM) ⌈Γ₀ * W⌉₊) kNode) kW) kEta with hkQ
  set cN : ℕ := ⌈2 * ((P : ℝ) + 1) * m * (9 + 2 * β * W)⌉₊ with hcN
  set kN : ℕ := m + kE * cN with hkN
  set kX : ℕ := ⌈((P : ℝ) + 1) * (m + 1)⌉₊ + (kL + kQ + 1) with hkX
  set K : ℕ := max (max kE (kN + 2 * (kX * K₀) + 1)) (2 * K₀) with hKdef
  refine ⟨K, fun T δ hT hδ hδ2 => ?_⟩
  set Y : ℝ := (2 + T) / δ with hYdef
  have hY2 : 2 ≤ Y := by rw [hYdef, le_div_iff₀ hδ]; linarith
  have hY1 : 1 ≤ Y := by linarith
  have h1_le_invδ : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have h2T_le_Y : 2 + T ≤ Y := by
    rw [hYdef, div_eq_mul_one_div]; exact le_mul_of_one_le_right (by linarith) h1_le_invδ
  have hinvδ_le_Y : 1 / δ ≤ Y := by
    rw [hYdef]; exact div_le_div_of_nonneg_right (by linarith) hδ.le
  set L : ℝ := finiteBetaL P β T with hLdef
  have hL_ge1 : 1 ≤ L := by
    rw [hLdef, finiteBetaL]
    have hnn : 0 ≤ 2 * ((P : ℝ) + 1) * T := by positivity
    linarith
  have hL_pos : 0 < L := by linarith
  have hL_len : 2 * ((P : ℝ) + 1) * T + β ≤ L := by rw [hLdef, finiteBetaL]; linarith
  have hL_le_Y : L ≤ Y ^ kL := by
    have h1 : L ≤ (1 + 2 * ((P : ℝ) + 1) + β) * Y := by
      rw [hLdef, finiteBetaL]
      have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
      have hT_le : T ≤ Y := by linarith
      nlinarith
    have h2 := const_mul_pow_le (c := 1 + 2 * ((P : ℝ) + 1) + β) 1 hY2
    rw [pow_one] at h2
    exact h1.trans h2
  set ε : ℝ := finiteBetaTol m P Γ₀ W β T δ with hεdef
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdenε_ge : 128 ≤ 128 * (m : ℝ) ^ 2 * L ^ 2 * (1 + Γ₀ * W) := by
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL_ge1
    have hGW : 1 ≤ 1 + Γ₀ * W := by linarith [mul_pos hΓ₀ hW]
    calc (128 : ℝ) = 128 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hε0 : 0 < ε := by rw [hεdef, finiteBetaTol]; positivity
  have hε1 : ε ≤ 1 / 4 := by
    rw [hεdef, finiteBetaTol, div_le_iff₀ (by positivity)]
    linarith
  have hinvε_le : 1 / ε ≤ Y ^ kE := by
    have h1 : 1 / ε = 128 * (m : ℝ) ^ 2 * (1 + Γ₀ * W) * (L ^ 2 * (1 / δ)) := by
      rw [hεdef, finiteBetaTol, ← hLdef, one_div_div]; ring
    rw [h1]
    have h2 : L ^ 2 * (1 / δ) ≤ Y ^ (2 * kL + 1) := by
      calc L ^ 2 * (1 / δ) ≤ (Y ^ kL) ^ 2 * Y := by gcongr
        _ = Y ^ (2 * kL + 1) := by rw [← pow_mul, mul_comm kL 2, pow_succ]
    calc 128 * (m : ℝ) ^ 2 * (1 + Γ₀ * W) * (L ^ 2 * (1 / δ))
        ≤ 128 * (m : ℝ) ^ 2 * (1 + Γ₀ * W) * Y ^ (2 * kL + 1) := by gcongr
      _ ≤ Y ^ kE := const_mul_pow_le _ hY2
  have hinvε_le_K : 1 / ε ≤ Y ^ K :=
    hinvε_le.trans (pow_le_pow_right₀ hY1 ((le_max_left _ _).trans (le_max_left _ _)))
  set M : ℕ := finiteBetaModeCount β W ε with hMdef
  have hM_bound : (M : ℝ) ≤ 4 * Real.log (1 / ε) + 2 * β * W * Real.sqrt (Real.log (1 / ε)) + 4 :=
    gaussian_finite_beta_mode_count hβ hW hε0 hε1
  have hLε_gt1 : 1 < Real.log (1 / ε) := log_one_div_gt_one hε0 hε1
  have hLε_pos : 0 < Real.log (1 / ε) := lt_trans zero_lt_one hLε_gt1
  have hsqrtLε_le : Real.sqrt (Real.log (1 / ε)) ≤ Real.log (1 / ε) := by
    rw [Real.sqrt_le_left hLε_pos.le]; nlinarith
  have hLε_le_inv : Real.log (1 / ε) ≤ 1 / ε := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 / ε by positivity)]
  have hM1_log : (M : ℝ) + 1 ≤ (9 + 2 * β * W) * Real.log (1 / ε) := by
    have h1 : 2 * β * W * Real.sqrt (Real.log (1 / ε)) ≤ 2 * β * W * Real.log (1 / ε) :=
      mul_le_mul_of_nonneg_left hsqrtLε_le (by positivity)
    nlinarith
  have hM1_le : (M : ℝ) + 1 ≤ Y ^ kM := by
    calc (M : ℝ) + 1 ≤ (9 + 2 * β * W) * Real.log (1 / ε) := hM1_log
      _ ≤ (9 + 2 * β * W) * (1 / ε) := by gcongr
      _ ≤ (9 + 2 * β * W) * Y ^ kE := by gcongr
      _ ≤ Y ^ kM := const_mul_pow_le _ hY2
  have hM_le : (M : ℝ) ≤ Y ^ kM := by linarith
  have hMpole1_le : (poleModeCount β W ε : ℝ) + 1 ≤ Y ^ kM := by
    have : (poleModeCount β W ε : ℝ) ≤ M := by
      rw [hMdef, finiteBetaModeCount]; exact_mod_cast Nat.le_add_left _ _
    linarith
  set η : ℝ := finiteBetaEta m P Γ₀ W β T δ with hηdef
  have hη_pos : 0 < η := by rw [hηdef, finiteBetaEta]; positivity
  have hβη_le : β * η ≤ 1 / 2 := by
    rw [hηdef, finiteBetaEta]
    set D : ℝ := 128 * (m : ℝ) ^ 2 * L ^ 2 * ((poleModeCount β W ε : ℝ) + 1) *
      (6 * Γ₀ * W * (1 / ε) ^ 2 + 1) * (2 * β + T + 1) * (2 * β + 1)
    have hD_pos : 0 < D := by positivity
    have h1 : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    have h2 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
    have h3 : 1 ≤ (poleModeCount β W ε : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (poleModeCount β W ε)]
    have h4 : 1 ≤ 6 * Γ₀ * W * (1 / ε) ^ 2 + 1 := by linarith [show 0 ≤ 6 * Γ₀ * W * (1 / ε) ^ 2 by positivity]
    have h5 : 1 ≤ 2 * β + T + 1 := by linarith
    have h6 : β ≤ 2 * β + 1 := by linarith
    have hD_ge : 128 * β ≤ D := by
      calc 128 * β = 128 * 1 * 1 * 1 * 1 * 1 * β := by ring
        _ ≤ 128 * (m : ℝ) ^ 2 * L ^ 2 * ((poleModeCount β W ε : ℝ) + 1) *
              (6 * Γ₀ * W * (1 / ε) ^ 2 + 1) * (2 * β + T + 1) * (2 * β + 1) := by gcongr
    show β * (δ / D) ≤ 1 / 2
    rw [mul_div_assoc', div_le_iff₀ hD_pos]
    nlinarith
  have hinvβη_le : 1 / (β * η) ≤ Y ^ kEta := by
    have heq : 1 / (β * η) =
        (128 * (m : ℝ) ^ 2 / β) * L ^ 2 * ((poleModeCount β W ε : ℝ) + 1) *
          (6 * Γ₀ * W * (1 / ε) ^ 2 + 1) * (2 * β + T + 1) * (2 * β + 1) * (1 / δ) := by
      rw [hηdef, finiteBetaEta, ← hLdef, ← hεdef]
      have hδne : δ ≠ 0 := hδ.ne'
      have hβne : β ≠ 0 := hβ.ne'
      field_simp [hδne, hβne]
    rw [heq]
    have h1 : 6 * Γ₀ * W * (1 / ε) ^ 2 + 1 ≤ (6 * Γ₀ * W + 1) * Y ^ (2 * kE) := by
      have h1e : 1 ≤ (1 / ε) ^ 2 := one_le_pow₀ (by rw [le_div_iff₀ hε0]; linarith)
      have hsq : (1 / ε) ^ 2 ≤ Y ^ (2 * kE) := by
        calc (1 / ε) ^ 2 ≤ (Y ^ kE) ^ 2 := pow_le_pow_left₀ (by positivity) hinvε_le 2
          _ = Y ^ (2 * kE) := by rw [← pow_mul, mul_comm]
      calc 6 * Γ₀ * W * (1 / ε) ^ 2 + 1 ≤ (6 * Γ₀ * W + 1) * (1 / ε) ^ 2 := by nlinarith
        _ ≤ (6 * Γ₀ * W + 1) * Y ^ (2 * kE) := by gcongr
    have h2 : 2 * β + T + 1 ≤ (2 * β + 1) * Y := by
      have : T + 1 ≤ Y := by linarith
      nlinarith
    have h3 : L ^ 2 ≤ Y ^ (2 * kL) := by
      calc L ^ 2 ≤ (Y ^ kL) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_Y 2
        _ = Y ^ (2 * kL) := by rw [← pow_mul, mul_comm]
    have hpow_eq : Y ^ (2 * kL) * Y ^ kM * Y ^ (2 * kE) * Y * Y =
        Y ^ (2 * kL + kM + 2 * kE + 2) := by
      rw [← pow_add, ← pow_add, ← pow_succ, ← pow_succ]
    calc (128 * (m : ℝ) ^ 2 / β) * L ^ 2 * ((poleModeCount β W ε : ℝ) + 1) *
            (6 * Γ₀ * W * (1 / ε) ^ 2 + 1) * (2 * β + T + 1) * (2 * β + 1) * (1 / δ)
        ≤ (128 * (m : ℝ) ^ 2 / β) * Y ^ (2 * kL) * Y ^ kM *
            ((6 * Γ₀ * W + 1) * Y ^ (2 * kE)) * ((2 * β + 1) * Y) * (2 * β + 1) * Y := by
          gcongr
      _ = cEta * (Y ^ (2 * kL) * Y ^ kM * Y ^ (2 * kE) * Y * Y) := by rw [hcEta]; ring
      _ = cEta * Y ^ (2 * kL + kM + 2 * kE + 2) := by rw [hpow_eq]
      _ ≤ Y ^ kEta := const_mul_pow_le _ hY2
  -- Build `ModeData` with `Q = Y ^ kQ`
  set Q : ℝ := Y ^ kQ with hQdef
  have hQ1 : 1 ≤ Q := one_le_pow₀ hY1
  have hMQ : (M : ℝ) ≤ Q :=
    hM_le.trans (pow_le_pow_right₀ hY1
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
        ((le_max_left _ _).trans (le_max_left _ _))))))
  have hmass_Q : ∫ x : ℝ, ‖gaussΓ m Γ₀ W (x : ℂ)‖ ≤ Q := by
    have h1 := integral_norm_gaussΓ_le m hΓ₀ hW
    have h2 : Γ₀ * W ≤ Y ^ ⌈Γ₀ * W⌉₊ := by
      simpa using const_mul_pow_le (c := Γ₀ * W) 0 hY2
    exact (h1.trans h2).trans (pow_le_pow_right₀ hY1
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))))
  have hnode_Q : ∀ i : Fin M, ‖finiteBetaNode W β ε η i‖ ≤ Q := fun i => by
    have h1 := finiteBeta_node_norm_le hW hβ hε0 hε1 hη_pos i
    have hη_le : η ≤ 1 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : 8 * W * Real.log (1 / ε) + η ≤ (8 * W + 1 / (2 * β)) * Y ^ kE := by
      have h1e : 1 ≤ Y ^ kE := one_le_pow₀ hY1
      have h3 : 8 * W * Real.log (1 / ε) ≤ 8 * W * Y ^ kE := by
        exact mul_le_mul_of_nonneg_left (hLε_le_inv.trans hinvε_le) (by positivity)
      have h4 : η ≤ (1 / (2 * β)) * Y ^ kE :=
        hη_le.trans (le_mul_of_one_le_right (by positivity) h1e)
      linarith
    exact (h1.trans (h2.trans (const_mul_pow_le _ hY2))).trans (pow_le_pow_right₀ hY1
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  have hwt_Q : ∀ i : Fin M, ‖finiteBetaWeight m Γ₀ W β ε η i‖ ≤ Q := fun i => by
    have h1 := finiteBeta_weight_norm_le (m := m) hΓ₀ hW hβ hε0 hε1 hη_pos (by linarith) i
    have hsq : (1 / ε) ^ 2 ≤ Y ^ (2 * kE) := by
      calc (1 / ε) ^ 2 ≤ (Y ^ kE) ^ 2 := pow_le_pow_left₀ (by positivity) hinvε_le 2
        _ = Y ^ (2 * kE) := by rw [← pow_mul, mul_comm]
    have h2 : 6 * Γ₀ * W * (1 / ε) ^ 2 ≤ Y ^ kW :=
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (const_mul_pow_le _ hY2)
    exact (h1.trans h2).trans (pow_le_pow_right₀ hY1 ((le_max_right _ _).trans (le_max_left _ _)))
  have hfermi_Q : ∀ i : Fin M, ‖gu β 0 (finiteBetaNode W β ε η i)‖ ≤ Q := fun i => by
    have h1 := finiteBeta_fermi_le hW hβ hε0 hε1 hη_pos i
    have h2 : max 1 (1 / (β * η)) ≤ Y ^ kEta :=
      max_le (one_le_pow₀ hY1) hinvβη_le
    exact (h1.trans h2).trans (pow_le_pow_right₀ hY1 (le_max_right _ _))
  -- Quadrature accuracy check for `ModeData.quad`
  have hquad_err :
      2 * Γ₀ * W * ε + (poleModeCount β W ε : ℝ) * (6 * Γ₀ * W * (1 / ε) ^ 2) * ((2 * β + T) * η) ≤
        δ / (32 * (m : ℝ) ^ 2 * (2 * ((P : ℝ) + 1) * T + β) ^ 2) := by
    have hterm1 : 2 * Γ₀ * W * ε ≤ δ / (64 * (m : ℝ) ^ 2 * L ^ 2) := by
      rw [hεdef, finiteBetaTol, ← hLdef]
      have h1 : 2 * Γ₀ * W ≤ 2 * (1 + Γ₀ * W) := by linarith
      calc 2 * Γ₀ * W * (δ / (128 * (m : ℝ) ^ 2 * L ^ 2 * (1 + Γ₀ * W)))
          ≤ 2 * (1 + Γ₀ * W) * (δ / (128 * (m : ℝ) ^ 2 * L ^ 2 * (1 + Γ₀ * W))) := by gcongr
        _ = δ / (64 * (m : ℝ) ^ 2 * L ^ 2) := by
            have hGW : 1 + Γ₀ * W ≠ 0 := by positivity
            field_simp [hGW]; ring
    have hterm2 : (poleModeCount β W ε : ℝ) * (6 * Γ₀ * W * (1 / ε) ^ 2) * ((2 * β + T) * η) ≤
        δ / (64 * (m : ℝ) ^ 2 * L ^ 2) := by
      rw [hηdef, finiteBetaEta, ← hLdef, ← hεdef]
      set D1 : ℝ := (poleModeCount β W ε : ℝ) + 1
      set D2 : ℝ := 6 * Γ₀ * W * (1 / ε) ^ 2 + 1
      set D3 : ℝ := 2 * β + T + 1
      set D4 : ℝ := 2 * β + 1
      have hD1 : 0 < D1 := by positivity
      have hD2 : 0 < D2 := by positivity
      have hD3 : 0 < D3 := by positivity
      have hD4 : 1 ≤ D4 := by linarith
      have hnum : (poleModeCount β W ε : ℝ) * (6 * Γ₀ * W * (1 / ε) ^ 2) * (2 * β + T) ≤
          D1 * D2 * D3 * D4 := by
        calc (poleModeCount β W ε : ℝ) * (6 * Γ₀ * W * (1 / ε) ^ 2) * (2 * β + T)
            ≤ D1 * D2 * D3 := by gcongr <;> linarith
          _ ≤ D1 * D2 * D3 * D4 := le_mul_of_one_le_right (by positivity) hD4
      calc (poleModeCount β W ε : ℝ) * (6 * Γ₀ * W * (1 / ε) ^ 2) *
              ((2 * β + T) * (δ / (128 * (m : ℝ) ^ 2 * L ^ 2 * D1 * D2 * D3 * D4)))
          = ((poleModeCount β W ε : ℝ) * (6 * Γ₀ * W * (1 / ε) ^ 2) * (2 * β + T)) *
              (δ / (128 * (m : ℝ) ^ 2 * L ^ 2 * D1 * D2 * D3 * D4)) := by ring
        _ ≤ (D1 * D2 * D3 * D4) * (δ / (128 * (m : ℝ) ^ 2 * L ^ 2 * D1 * D2 * D3 * D4)) := by
              gcongr
        _ = δ / (128 * (m : ℝ) ^ 2 * L ^ 2) := by
              have hne1 : D1 ≠ 0 := hD1.ne'
              have hne2 : D2 ≠ 0 := hD2.ne'
              have hne3 : D3 ≠ 0 := hD3.ne'
              have hne4 : D4 ≠ 0 := by linarith
              field_simp [hne1, hne2, hne3, hne4]
        _ ≤ δ / (64 * (m : ℝ) ^ 2 * L ^ 2) := by
              exact div_le_div_of_nonneg_left hδ.le (by positivity)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by norm_num : (64 : ℝ) ≤ 128) (sq_nonneg _))
                  (sq_nonneg _))
    have hL_cmp : δ / (32 * (m : ℝ) ^ 2 * L ^ 2) ≤
        δ / (32 * (m : ℝ) ^ 2 * (2 * ((P : ℝ) + 1) * T + β) ^ 2) := by
      have hpos_len : 0 < 2 * ((P : ℝ) + 1) * T + β := by positivity
      exact div_le_div_of_nonneg_left hδ.le (by positivity) (by gcongr)
    have hhalf : δ / (64 * (m : ℝ) ^ 2 * L ^ 2) + δ / (64 * (m : ℝ) ^ 2 * L ^ 2) =
        δ / (32 * (m : ℝ) ^ 2 * L ^ 2) := by ring
    exact (add_le_add hterm1 hterm2).trans (by rw [hhalf]; exact hL_cmp)
  have hquad_node : IsNodeQuad (gaussΓ m Γ₀ W) β T
      (δ / (32 * (m : ℝ) ^ 2 * (2 * ((P : ℝ) + 1) * T + β) ^ 2))
      (finiteBetaNode W β ε η) (finiteBetaWeight m Γ₀ W β ε η) := fun s u hs hsT hu huβ =>
    (finiteBeta_isNodeQuad m hΓ₀ hW hβ hε0 hε1 hη_pos hβη_le s u hs hsT hu huβ).trans hquad_err
  -- Dimension bound `2^m * 4^((P+1)*m*(M+1)) ≤ Y^kN`
  have hdim_le : (2 : ℝ) ^ m * (4 : ℝ) ^ ((P + 1) * (m * (M + 1))) ≤ Y ^ kN := by
    have h2m : (2 : ℝ) ^ m ≤ Y ^ m := pow_le_pow_left₀ zero_le_two hY2 m
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := by gcongr
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have h4pow : (4 : ℝ) ^ ((P + 1) * (m * (M + 1))) ≤ Y ^ (kE * cN) := by
      calc (4 : ℝ) ^ ((P + 1) * (m * (M + 1)))
          ≤ Real.exp 2 ^ ((P + 1) * (m * (M + 1))) := by gcongr
        _ = Real.exp (2 * ((P : ℝ) + 1) * m * ((M : ℝ) + 1)) := by
            rw [← Real.exp_natCast_mul]; push_cast; ring_nf
        _ ≤ Real.exp (2 * ((P : ℝ) + 1) * m * ((9 + 2 * β * W) * Real.log (1 / ε))) := by
            gcongr
        _ = Real.exp ((2 * ((P : ℝ) + 1) * m * (9 + 2 * β * W)) * Real.log (1 / ε)) := by
            congr 1; ring
        _ ≤ Real.exp ((cN : ℝ) * Real.log (1 / ε)) := by
            gcongr; exact Nat.le_ceil _
        _ = (1 / ε) ^ cN := by
            rw [Real.exp_natCast_mul, Real.exp_log (show 0 < 1 / ε by positivity)]
        _ ≤ (Y ^ kE) ^ cN := pow_le_pow_left₀ (by positivity) hinvε_le cN
        _ = Y ^ (kE * cN) := by rw [← pow_mul]
    rw [hkN, pow_add]
    exact mul_le_mul h2m h4pow (by positivity) (by positivity)
  refine ⟨hε0, hε1, hinvε_le_K, hM_bound, finiteBeta_node_im_neg hW hβ hε0 hε1,
    fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  have hMD : ModeData (Ω := Ω) P T L δ Q (fun _ => β) (fun _ => gaussΓ m Γ₀ W)
      (fun _ => finiteBetaNode W β ε η) (fun _ => finiteBetaWeight m Γ₀ W β ε η) :=
    { β_pos := fun _ => hβ
      len := fun _ => hL_len
      node_le := fun _ => hnode_Q
      weight_le := fun _ => hwt_Q
      fermi_le := fun _ => hfermi_Q
      no_pole := fun _ => finiteBeta_no_pole hW hβ hε0 hε1 hη_pos
      int := fun _ => gaussΓ_integrable hW
      pos := fun _ => gaussΓ_posSemidef hΓ₀.le
      mass := fun _ => hmass_Q
      quad := fun _ => hquad_node }
  obtain ⟨N, out, k, b_level, b_bit, rLevel, rBit, rIn, rk, rbl, rbb, rN, rCorr⟩ :=
    hK₀ m P M T L δ Q B ℓ hT hL_ge1 hδ hδ2 hQ1 hMQ hB hℓ Ω _ _ _ _ h₀ l hMD H
  set Z : ℝ := ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) with hZdef
  have hZ1 : 1 ≤ Z :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by linarith [Nat.cast_nonneg (α := ℝ) l.length]) (by linarith)) (by linarith)
  have hX_le : ((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ ≤
      Y ^ kX * Z := by
    have h1 : ((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ =
        (((P : ℝ) + 1) * (m + 1) * (L * Q * (1 / δ))) * Z := by rw [hZdef]; ring
    rw [h1]
    have h2 : L * Q * (1 / δ) ≤ Y ^ (kL + kQ + 1) := by
      calc L * Q * (1 / δ) ≤ Y ^ kL * Y ^ kQ * Y := by rw [hQdef]; gcongr
        _ = Y ^ (kL + kQ + 1) := by rw [← pow_add, ← pow_succ]
    have h3 : ((P : ℝ) + 1) * (m + 1) * (L * Q * (1 / δ)) ≤ Y ^ kX :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (const_mul_pow_le _ hY2)
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hXK0 : (((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K₀ ≤
      Y ^ (kX * K₀) * Z ^ K₀ := by
    calc _ ≤ (Y ^ kX * Z) ^ K₀ := pow_le_pow_left₀ (by positivity) hX_le K₀
      _ = Y ^ (kX * K₀) * Z ^ K₀ := by rw [mul_pow, ← pow_mul]
  have hK0_le : K₀ ≤ K := le_trans (by omega) (le_max_right _ _)
  have h2K0_le : 2 * K₀ ≤ K := le_max_right _ _
  have hk_bd : (k : ℝ) ≤ Y ^ (kN + kX * K₀) * Z ^ K₀ := by
    calc (k : ℝ) ≤ (2 ^ m * 4 ^ ((P + 1) * (m * (M + 1)))) * (Y ^ (kX * K₀) * Z ^ K₀) :=
          rk.trans (mul_le_mul_of_nonneg_left hXK0 (by positivity))
      _ ≤ Y ^ kN * (Y ^ (kX * K₀) * Z ^ K₀) :=
          mul_le_mul_of_nonneg_right hdim_le (by positivity)
      _ = Y ^ (kN + kX * K₀) * Z ^ K₀ := by rw [pow_add]; ring
  have hk_K : (k : ℝ) ≤ Y ^ K * Z ^ K := by
    have hexp : kN + kX * K₀ ≤ K :=
      le_trans (by omega) ((le_max_right _ _).trans (le_max_left _ _))
    exact hk_bd.trans (mul_le_mul (pow_le_pow_right₀ hY1 hexp)
      (pow_le_pow_right₀ hZ1 hK0_le) (by positivity) (by positivity))
  have hbl_K : (b_level : ℝ) ≤ Y ^ K * Z ^ K := by
    have hexp : kX * K₀ ≤ K :=
      le_trans (by omega) ((le_max_right _ _).trans (le_max_left _ _))
    exact (rbl.trans hXK0).trans (mul_le_mul (pow_le_pow_right₀ hY1 hexp)
      (pow_le_pow_right₀ hZ1 hK0_le) (by positivity) (by positivity))
  have hN_K : (N : ℝ) ≤ Y ^ K * Z ^ K := by
    have hexp : kX * K₀ ≤ K :=
      le_trans (by omega) ((le_max_right _ _).trans (le_max_left _ _))
    exact (rN.trans hXK0).trans (mul_le_mul (pow_le_pow_right₀ hY1 hexp)
      (pow_le_pow_right₀ hZ1 hK0_le) (by positivity) (by positivity))
  have hbb_K : (b_bit : ℝ) ≤ Y ^ K * Z ^ K := by
    have hprod : (k : ℝ) * (b_level : ℝ) ≤ Y ^ (kN + 2 * (kX * K₀)) * Z ^ (2 * K₀) := by
      calc (k : ℝ) * (b_level : ℝ)
          ≤ (Y ^ (kN + kX * K₀) * Z ^ K₀) * (Y ^ (kX * K₀) * Z ^ K₀) :=
            mul_le_mul hk_bd (rbl.trans hXK0) (Nat.cast_nonneg _) (by positivity)
        _ = Y ^ (kN + 2 * (kX * K₀)) * Z ^ (2 * K₀) := by
            have e1 : Y ^ (kN + kX * K₀) * Y ^ (kX * K₀) = Y ^ (kN + 2 * (kX * K₀)) := by
              rw [← pow_add]; congr 1; omega
            have e2 : Z ^ K₀ * Z ^ K₀ = Z ^ (2 * K₀) := by
              rw [← pow_add]; congr 1; omega
            calc _ = (Y ^ (kN + kX * K₀) * Y ^ (kX * K₀)) * (Z ^ K₀ * Z ^ K₀) := by ring
              _ = _ := by rw [e1, e2]
    have hge1 : 1 ≤ Y ^ (kN + 2 * (kX * K₀)) * Z ^ (2 * K₀) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY1) (one_le_pow₀ hZ1)
    have h2prod : (b_bit : ℝ) ≤ Y ^ (kN + 2 * (kX * K₀) + 1) * Z ^ (2 * K₀) := by
      calc (b_bit : ℝ) ≤ (k : ℝ) * (b_level : ℝ) + 1 := rbb
        _ ≤ 2 * (Y ^ (kN + 2 * (kX * K₀)) * Z ^ (2 * K₀)) := by linarith
        _ ≤ Y * (Y ^ (kN + 2 * (kX * K₀)) * Z ^ (2 * K₀)) :=
            mul_le_mul_of_nonneg_right hY2 (by positivity)
        _ = Y ^ (kN + 2 * (kX * K₀) + 1) * Z ^ (2 * K₀) := by rw [pow_succ']; ring
    have hexp : kN + 2 * (kX * K₀) + 1 ≤ K :=
      (le_max_right _ _).trans (le_max_left _ _)
    exact h2prod.trans (mul_le_mul (pow_le_pow_right₀ hY1 hexp)
      (pow_le_pow_right₀ hZ1 h2K0_le) (by positivity) (by positivity))
  exact ⟨N, out, k, b_level, b_bit, rBit, rLevel, hk_K, hbb_K, hbl_K, hN_K, rIn, rCorr⟩

/-- **Part (b): Exact-arithmetic operation count (`Computes`) for driven `(P + 1)`-fold thermal
    correlators of a Gaussian bath at any fixed `β > 0`.** -/
theorem gaussian_finite_beta_correlator_cost {m : ℕ} (hm : 0 < m) (P : ℕ)
    {Γ₀ W β : ℝ} (hΓ₀ : 0 < Γ₀) (hW : 0 < W) (hβ : 0 < β) :
    ∃ K : ℕ, ∀ (T δ : ℝ), 0 ≤ T → 0 < δ → δ < 1 / 2 →
      let ε := finiteBetaTol m P Γ₀ W β T δ
      let η := finiteBetaEta m P Γ₀ W β T δ
      0 < ε ∧ ε ≤ 1 / 4 ∧ 1 / ε ≤ ((2 + T) / δ) ^ K ∧
      ((finiteBetaModeCount β W ε : ℝ) ≤
        4 * Real.log (1 / ε) + 2 * β * W * Real.sqrt (Real.log (1 / ε)) + 4) ∧
      (∀ i : Fin (finiteBetaModeCount β W ε), (finiteBetaNode W β ε η i).im < 0) ∧
      ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)),
        0 ≤ B → 0 ≤ ℓ → DriveAdmissible T B ℓ h₀ l →
          ∃ (N : ℕ) (out : Ω → ℂ) (k : ℕ),
            Computes (finiteBetaInputs Γ₀ W β T δ h₀ l N) {out} k ∧
            (k : ℝ) ≤ ((2 + T) / δ) ^ K * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            (N : ℝ) ≤ ((2 + T) / δ) ^ K * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF (gaussΓ m Γ₀ W) β T (h₀ ω) (l.map fun g => g ω) c ∧
              ‖out ω - c‖ ≤ δ := by
  obtain ⟨K, h⟩ := gaussian_finite_beta_correlator_bits.{u} hm P hΓ₀ hW hβ
  refine ⟨K, fun T δ hT hδ hδ2 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h T δ hT hδ hδ2
  refine ⟨h1, h2, h3, h4, h5, fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  obtain ⟨N, out, k, _, _, hBit, _, hk, _, _, hN, _, hCorr⟩ := h6 Ω B ℓ h₀ l hB hℓ H
  refine ⟨N, out, k, computes_of_bits hBit, hk, hN, fun ω => ?_⟩
  obtain ⟨c, hc, herr⟩ := hCorr ω
  exact ⟨c, hc, herr.trans (by linarith)⟩

end CorrelatorBits

/-! ### Section 5: Non-vacuous concrete witness -/

section Witness

/-- Concrete witness instantiating both the finite-`β` pole-corrected quadrature-sum program
    (`BitComputes` & `Computes`) and the full driven thermal correlator program at
    `m = 1, P = 0, Γ₀ = 1, W = 1, β = 1, T = 1, δ = 1/4`. -/
theorem gaussian_finite_beta_bits_witness :
    (∃ (n b : ℕ),
      BitComputes (finiteBetaQuadIn 1 1 1 (1 / 4) (fun _ : Unit => (1 : ℝ)) (fun _ => 1 / 2))
        {fun _ => gaussianBathJApprox 1 1 1 (1 / 4) 1 (1 / 2)} n b (1 / 4) ∧
      Computes (finiteBetaQuadIn 1 1 1 (1 / 4) (fun _ : Unit => (1 : ℝ)) (fun _ => 1 / 2))
        {fun _ => gaussianBathJApprox 1 1 1 (1 / 4) 1 (1 / 2)} n ∧
      ‖gaussianBathJ 1 1 1 1 (1 / 2) - gaussianBathJApprox 1 1 1 (1 / 4) 1 (1 / 2)‖ ≤ 1 / 2) ∧
    (∃ (K N k b : ℕ) (out : Unit → ℂ),
      BitComputes (finiteBetaInputs (m := 1) (P := 0) 1 1 1 1 (1 / 4)
        (fun _ => 0) ([] : List (Unit → FLeg 1 0)) N) {out} k b (1 / 8) ∧
      Computes (finiteBetaInputs (m := 1) (P := 0) 1 1 1 1 (1 / 4)
        (fun _ => 0) ([] : List (Unit → FLeg 1 0)) N) {out} k ∧
      (k : ℝ) ≤ (12 : ℝ) ^ K ∧
      (b : ℝ) ≤ (12 : ℝ) ^ K ∧
      ∃ c, IsDrivenCorrF (gaussΓ 1 1 1) 1 1 0 ([] : List (FLeg 1 0)) c ∧ ‖out () - c‖ ≤ 1 / 8) := by
  constructor
  · obtain ⟨n, b, hbit, _, _, _, herr⟩ :=
      gaussian_finite_beta_quad_bits (Ω := Unit) (Γ₀ := 1) (W := 1) (β := 1) (ε := 1 / 4)
        one_pos one_pos one_pos (by norm_num) le_rfl
        (fun _ => (1 : ℝ)) (fun _ => (1 / 2 : ℝ))
        (fun _ => zero_le_one) (fun _ => ⟨by norm_num, by norm_num⟩)
    refine ⟨n, b, hbit, computes_of_bits hbit, ?_⟩
    exact (herr ()).trans_eq (by norm_num)
  · obtain ⟨K, hK⟩ := gaussian_finite_beta_correlator_bits.{0} (m := 1) one_pos 0
      (Γ₀ := 1) (W := 1) (β := 1) one_pos one_pos one_pos
    obtain ⟨_, _, _, _, _, hprog⟩ := hK 1 (1 / 4) zero_le_one (by norm_num) (by norm_num)
    have hAdm : DriveAdmissible (1 : ℝ) 0 0 (fun _ : Unit => (0 : IOp 1))
        ([] : List (Unit → FLeg 1 0)) :=
      { kind := fun _ hg => nomatch hg
        prep := fun _ => ⟨by simp, isHermitian_zero, by simp⟩
        leg := fun _ _ hg => nomatch hg
        time := fun _ => by simp }
    obtain ⟨N, out, k, _, b, hbit, _, hk, hb, _, _, _, hcorr⟩ :=
      hprog Unit 0 0 (fun _ => 0) [] le_rfl le_rfl hAdm
    have h12 : ((2 + (1 : ℝ)) / (1 / 4)) ^ K *
        ((([] : List (Unit → FLeg 1 0)).length + 1) * (1 + (0 : ℝ)) * (1 + 0)) ^ K =
        (12 : ℝ) ^ K := by norm_num
    rw [h12] at hk hb
    have h18 : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
    rw [h18] at hbit hcorr
    obtain ⟨c, hc, herr⟩ := hcorr ()
    exact ⟨K, N, k, b, out, hbit, computes_of_bits hbit, hk, hb, c, hc, herr⟩

end Witness

end ImpurityComplexity.GaussianFiniteBetaBits
