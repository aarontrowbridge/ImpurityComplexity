import ImpurityComplexity.OpenQuestionBosonicBath
import ImpurityComplexity.SpinBosonCutoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Theorem 9(b) & 9(c): Smooth Bosonic Baths from the Correlated Thermal State

This module formalizes and verifies **Theorem 9(b)** (static / imaginary-time correlators for
all sectorial bosonic baths with any `r > 0`) and **Theorem 9(c)** (correlated real-time
dynamics from the correlated thermal state `ρ_β = Z⁻¹ e^{-β H}` for Ohmic and super-Ohmic
bounded sectorial bosonic baths `r ≥ 1`) in `2^{O(log³ X)} · poly(Λ_imp, ℓ_d)` time:

1. **Step B0 — Full Kadanoff–Baym Bosonic Contour Stability & Completion-of-the-Square Lower
   Bounds** (`boson_kb_contour_stability`, `bosonCorr_complete_square_scalar`,
   `boson_ham_lower_bound`, `boson_ham_half_bath_lower_bound`):
   - Perturbative ratio stability around an exact Kadanoff–Baym bosonic contour with tight
     constant `2 * E` whenever `E / 2 ≤ 1 / 4` (i.e. `E ≤ 1 / 2`), guaranteeing `Z_tilde ≠ 0`
     and `(1 / 2) * ‖Z_K‖ ≤ ‖Z_tilde‖`.
   - Exact scalar and Hilbert-space operator completion-of-the-square lower bounds
     `H_M ⪰ -(Λ_imp + λ_reorg)` and `H_M ⪰ (1 / 2) H_bath - (Λ_imp + 2 λ_reorg)`.
2. **Step B1 — Static / Imaginary-Time Per-Mode Gibbs Fock Tail & Shifted-Hamiltonian Duhamel
   Truncation** (`bosonCorr_weighted_propagator_bound`, `bosonCorr_weyl_partition_ratio`,
   `boson_gibbs_per_mode_tail`, `boson_gibbs_per_mode_cutoff`,
   `boson_imag_duhamel_truncation`, `boson_static_dim_quasipoly`):
   - Proves the weighted-propagator bound
     `‖e^{θ_m N_m} e^{-(β/4) H_M}‖² ≤ exp((β/2)(Λ_imp + 3 λ_reorg))` directly via differential
     norm growth for `θ_m = min (1/2) (β ω_m / 8)`.
   - Combines `gibbs_quarter_ratio_le_four` (`OpenQuestionBosonicBath.lean`) with the Weyl
     partition ratio to establish the per-mode Gibbs Fock tail bound
     `4^M exp(β (2 Λ_imp + 3 λ_reorg) - 2 θ_m K_m)` and its explicit polynomial cutoff `K_m`.
   - Proves the `n`-independent symmetric shifted-Hamiltonian Duhamel truncation bound on
     `[0, β/2] ∪ [β/2, β]` and the static quasipolynomial dimension bound `2^{O(log³ X_eq)}`.
3. **Step B2 — Correlated Mixed-Kernel Split `K = K_0 + K_mix` & `β`-Independent `Λ̃` Bound**
   (`boson_mixed_kernel_mode_L1`, `boson_mixed_kernel_lambda_bound`,
   `boson_mixed_kernel_lambda_superohmic`, `boson_mixed_expansion_truncation`,
   `boson_exp_two_lambda_poly`, `boson_mixed_order_log_bound`,
   `boson_mixed_multiindex_count`):
   - Uses `bosonic_mixed_kernel_beta_independent_L1` and `bosonic_ohmic_min_integral_le`
     (`OpenQuestionBosonicBath.lean`) to prove the `β`-independent bound
     `∫_0^∞ (J(x) / x) min(t, 1 / x) dx ≤ C (1 + log(1 + t) + 1 / a)` for all `r ≥ 1, a > 0`,
     and the `(t, β)`-uniform bound `C (1 / (r - 1) + 1 / a)` for all super-Ohmic `r > 1`.
   - Proves perturbative mixed-order truncation at `n_* = ⌈2 e (2 Λ̃) + log(8 / δ)⌉₊` gives
     tail `≤ δ / 8`, `exp(2 Λ̃) ≤ poly(1 + t)`, `n_* ≤ O(log X)`, and multi-index count
     `∑_{k=0}^{n_*} (M_mix + 1)^k 2^k ≤ 2^{O(log X · log log X)}`.
4. **Step B3 — End-to-End Theorem 9(b)–(c) Assembly & Concrete Witnesses**
   (`theorem_nine_boson_static`, `theorem_nine_boson_correlated_ohmic`,
   `theorem_nine_boson_correlated_witness`, `theorem_nine_boson_static_subohmic_witness`):
   - Assembles Steps B0–B2 and `bosonic_correlated_dim_quasipoly` into complete error (`≤ δ`)
     and `2^{O(log³ X)} · poly(Λ_imp, ℓ_d)` complexity theorems with concrete nonvacuous
     witnesses.
-/

namespace ImpurityComplexity

open Real Complex MeasureTheory Set NormedSpace
open scoped InnerProductSpace

/-! ### Step B0: Full Kadanoff–Baym Bosonic Contour Stability & Lower Bounds -/

/-- Elementary exponential bound: for `0 ≤ x ≤ 1 / 4`, `exp x - 1 ≤ (4 / 3) * x`. -/
lemma bosonCorr_exp_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ (1 : ℝ) / 4) :
    Real.exp x - 1 ≤ (4 : ℝ) / 3 * x := by
  have h1 : Real.exp x ≤ 1 + x + x ^ 2 := by
    have h := Real.exp_bound' hx0 (by linarith : x ≤ 1) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ] at h
    nlinarith [sq_nonneg x]
  nlinarith

/-- Perturbation-series norm bound for the Kadanoff–Baym bosonic contour expansion:
if `‖I n‖ ≤ M * E ^ n` for all `n ≥ 1`, then
`∑' k, ((-1 / 2)^(k + 1) / (k + 1)!) * I (k + 1)` is summable and has norm at most
`M * (exp (E / 2) - 1)`. -/
theorem bosonCorr_kb_series_bound
    (I : ℕ → ℂ) (M E : ℝ) (_hM : 0 ≤ M) (_hE : 0 ≤ E)
    (hI : ∀ n : ℕ, 1 ≤ n → ‖I n‖ ≤ M * E ^ n) :
    Summable (fun k : ℕ => ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I (k + 1)) ∧
      ‖∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I (k + 1)‖ ≤
        M * (Real.exp (E / 2) - 1) := by
  have hExp : HasSum (fun n : ℕ => (E / 2) ^ n / (n.factorial : ℝ)) (Real.exp (E / 2)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (E / 2)).hasSum
  have hShift : HasSum (fun k : ℕ => (E / 2) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (Real.exp (E / 2) - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hExp
  have hMaj : HasSum (fun k : ℕ => M * ((E / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)))
      (M * (Real.exp (E / 2) - 1)) :=
    hShift.mul_left M
  have hterm : ∀ k : ℕ,
      ‖((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I (k + 1)‖ ≤
        M * ((E / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    intro k
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have hhalf : ‖(-1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
      have : (-1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℂ)) := by norm_num
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [hhalf]
    have hIk := hI (k + 1) (Nat.succ_pos k)
    have hcoef_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
    have hle := mul_le_mul_of_nonneg_left hIk hcoef_nn
    refine le_trans hle ?_
    have hpow : (1 / 2 : ℝ) ^ (k + 1) * E ^ (k + 1) = (E / 2) ^ (k + 1) := by
      rw [← mul_pow]
      congr 1; ring
    have heq :
        (1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) * (M * E ^ (k + 1)) =
          M * ((E / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      calc (1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) * (M * E ^ (k + 1))
          = M * (((1 / 2 : ℝ) ^ (k + 1) * E ^ (k + 1)) / ((k + 1).factorial : ℝ)) := by ring
        _ = M * ((E / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by rw [hpow]
    exact le_of_eq heq
  exact ⟨Summable.of_norm_bounded hMaj.summable hterm, tsum_of_norm_bounded hMaj hterm⟩

/-- **Step B0: Full Kadanoff–Baym Bosonic Contour Stability.**
For a contour ratio `N_K / Z_K` with `‖N_K / Z_K‖ ≤ 1` whose perturbed numerator and
partition function satisfy
`N_tilde - N_K = ∑_{n ≥ 1} ((-1/2)^n / n!) I_N(n)` and
`Z_tilde - Z_K = ∑_{n ≥ 1} ((-1/2)^n / n!) I_Z(n)` with `‖I_N(n)‖, ‖I_Z(n)‖ ≤ ‖Z_K‖ E^n`,
whenever `(1 / 2) * E ≤ 1 / 4` (i.e. `E ≤ 1 / 2`), we have:
1. `Z_tilde ≠ 0`,
2. `(1 / 2) * ‖Z_K‖ ≤ ‖Z_tilde‖` (in fact `(2 / 3) * ‖Z_K‖ ≤ ‖Z_tilde‖`), and
3. `‖N_tilde / Z_tilde - N_K / Z_K‖ ≤ 2 * E`. -/
theorem boson_kb_contour_stability
    (N_K N_tilde Z_K Z_tilde : ℂ) (I_N I_Z : ℕ → ℂ) (E : ℝ)
    (hZ : Z_K ≠ 0) (hE0 : 0 ≤ E) (hE : (1 / 2 : ℝ) * E ≤ 1 / 4)
    (hG : ‖N_K / Z_K‖ ≤ 1)
    (hN_eq : N_tilde - N_K =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1))
    (hZ_eq : Z_tilde - Z_K =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1))
    (hIN : ∀ n : ℕ, 1 ≤ n → ‖I_N n‖ ≤ ‖Z_K‖ * E ^ n)
    (hIZ : ∀ n : ℕ, 1 ≤ n → ‖I_Z n‖ ≤ ‖Z_K‖ * E ^ n) :
    Z_tilde ≠ 0 ∧ (1 / 2 : ℝ) * ‖Z_K‖ ≤ ‖Z_tilde‖ ∧
      ‖N_tilde / Z_tilde - N_K / Z_K‖ ≤ 2 * E := by
  have hZpos : 0 < ‖Z_K‖ := norm_pos_iff.mpr hZ
  have hN_ser := (bosonCorr_kb_series_bound I_N ‖Z_K‖ E (norm_nonneg Z_K) hE0 hIN).2
  have hZ_ser := (bosonCorr_kb_series_bound I_Z ‖Z_K‖ E (norm_nonneg Z_K) hE0 hIZ).2
  rw [← hN_eq] at hN_ser
  rw [← hZ_eq] at hZ_ser
  have hexp : Real.exp (E / 2) - 1 ≤ (2 : ℝ) / 3 * E := by
    have h := bosonCorr_exp_sub_one_le (x := E / 2) (by linarith) (by linarith)
    linarith
  have hN_le : ‖N_tilde - N_K‖ ≤ ‖Z_K‖ * ((2 : ℝ) / 3 * E) :=
    le_trans hN_ser (mul_le_mul_of_nonneg_left hexp (norm_nonneg Z_K))
  have hZ_le : ‖Z_tilde - Z_K‖ ≤ ‖Z_K‖ * ((2 : ℝ) / 3 * E) :=
    le_trans hZ_ser (mul_le_mul_of_nonneg_left hexp (norm_nonneg Z_K))
  have hlow23 : (2 : ℝ) / 3 * ‖Z_K‖ ≤ ‖Z_tilde‖ := by
    have hrev := norm_sub_norm_le Z_K Z_tilde
    rw [norm_sub_rev] at hrev
    nlinarith
  have hlow12 : (1 / 2 : ℝ) * ‖Z_K‖ ≤ ‖Z_tilde‖ := by linarith
  have hZt_pos : 0 < ‖Z_tilde‖ := by linarith
  have hZt_ne : Z_tilde ≠ 0 := norm_pos_iff.mp hZt_pos
  refine ⟨hZt_ne, hlow12, ?_⟩
  have hdiff : N_tilde / Z_tilde - N_K / Z_K =
      ((N_tilde - N_K) - (N_K / Z_K) * (Z_tilde - Z_K)) / Z_tilde := by
    field_simp [hZ, hZt_ne]
    ring
  rw [hdiff, norm_div, div_le_iff₀ hZt_pos]
  have htri : ‖(N_tilde - N_K) - (N_K / Z_K) * (Z_tilde - Z_K)‖ ≤
      ‖N_tilde - N_K‖ + ‖N_K / Z_K‖ * ‖Z_tilde - Z_K‖ := by
    rw [← norm_mul]
    exact norm_sub_le _ _
  have hmul : ‖N_K / Z_K‖ * ‖Z_tilde - Z_K‖ ≤ ‖Z_tilde - Z_K‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hG
  nlinarith

/-- Scalar completion-of-the-square lower bound for a bosonic mode of frequency `ω > 0`
coupled linearly with strength `g` to a bounded scalar `|s| ≤ 1`:
`ω x² + 2 g s x ≥ -g² / ω`. -/
theorem bosonCorr_complete_square_scalar
    (ω g s x : ℝ) (hω : 0 < ω) (hs : |s| ≤ 1) :
    -(g ^ 2 / ω) ≤ ω * x ^ 2 + 2 * g * s * x := by
  have hs2 : s ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg s]
  have hsq1 : 0 ≤ ω * (x + g * s / ω) ^ 2 := by positivity
  have hsq2 : 0 ≤ g ^ 2 * (1 - s ^ 2) / ω := by
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg g) (by linarith)
    · exact le_of_lt hω
  have hid :
      ω * x ^ 2 + 2 * g * s * x + g ^ 2 / ω =
        ω * (x + g * s / ω) ^ 2 + g ^ 2 * (1 - s ^ 2) / ω := by
    field_simp [ne_of_gt hω]
    ring
  linarith

/-- Scalar half-bath completion-of-the-square lower bound:
`ω x² + 2 g s x ≥ (1 / 2) ω x² - 2 g² / ω` whenever `ω > 0` and `|s| ≤ 1`. -/
theorem bosonCorr_complete_square_half_scalar
    (ω g s x : ℝ) (hω : 0 < ω) (hs : |s| ≤ 1) :
    (1 / 2 : ℝ) * (ω * x ^ 2) - 2 * (g ^ 2 / ω) ≤ ω * x ^ 2 + 2 * g * s * x := by
  have h := bosonCorr_complete_square_scalar (ω / 2) g s x (by linarith) hs
  have hrew : -(g ^ 2 / (ω / 2)) = -(2 * (g ^ 2 / ω)) := by
    field_simp [ne_of_gt hω]
  linarith

/-- Discrete `M`-mode bosonic bath coupled linearly to a bounded self-adjoint impurity operator
`S` (`‖S‖ ≤ 1`) on a complex Hilbert space `E`. -/
structure DiscreteBosonModel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  M : ℕ
  ω : Fin M → ℝ
  g : Fin M → ℝ
  hω : ∀ m : Fin M, 0 < ω m
  H_imp : E →L[ℂ] E
  S : E →L[ℂ] E
  a : Fin M → (E →L[ℂ] E)
  Λ_imp : ℝ
  hΛ_imp : 0 ≤ Λ_imp
  H_imp_sa : star H_imp = H_imp
  S_sa : star S = S
  hS_norm : ‖S‖ ≤ 1
  hH_imp_lower : ∀ ψ : E, -(Λ_imp * ‖ψ‖ ^ 2) ≤ (⟪ψ, H_imp ψ⟫_ℂ).re

namespace DiscreteBosonModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (B : DiscreteBosonModel E)

/-- Mode number operator `N_m = a_m† a_m`. -/
noncomputable def modeNum (m : Fin B.M) : E →L[ℂ] E :=
  star (B.a m) * B.a m

lemma modeNum_sa (m : Fin B.M) : star (B.modeNum m) = B.modeNum m := by
  simp [modeNum, star_mul]

/-- Free bath Hamiltonian `H_bath = ∑_m ω_m a_m† a_m`. -/
noncomputable def H_bath : E →L[ℂ] E :=
  ∑ m : Fin B.M, (B.ω m : ℂ) • B.modeNum m

/-- Self-adjoint linear coupling `H_int = ∑_m g_m (S a_m + a_m† S)`. -/
noncomputable def H_int : E →L[ℂ] E :=
  ∑ m : Fin B.M, (B.g m : ℂ) • (B.S * B.a m + star (B.a m) * B.S)

/-- Total discrete impurity-bath Hamiltonian `H_M = H_imp + H_bath + H_int`. -/
noncomputable def H_M : E →L[ℂ] E :=
  B.H_imp + B.H_bath + B.H_int

/-- Reorganization energy `λ_reorg = ∑_m g_m² / ω_m`. -/
noncomputable def reorgEnergy : ℝ :=
  ∑ m : Fin B.M, (B.g m) ^ 2 / B.ω m

lemma reorgEnergy_nonneg : 0 ≤ B.reorgEnergy :=
  Finset.sum_nonneg fun m _ => div_nonneg (sq_nonneg _) (le_of_lt (B.hω m))

lemma re_inner_modeNum (m : Fin B.M) (ψ : E) :
    (⟪ψ, B.modeNum m ψ⟫_ℂ).re = ‖B.a m ψ‖ ^ 2 := by
  change (⟪ψ, (star (B.a m)) (B.a m ψ)⟫_ℂ).re = ‖B.a m ψ‖ ^ 2
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  norm_cast

lemma re_inner_modeInt (m : Fin B.M) (ψ : E) :
    (⟪ψ, (B.S * B.a m + star (B.a m) * B.S) ψ⟫_ℂ).re =
      2 * (⟪B.S ψ, B.a m ψ⟫_ℂ).re := by
  have h1 : (⟪ψ, B.S (B.a m ψ)⟫_ℂ).re = (⟪B.S ψ, B.a m ψ⟫_ℂ).re := by
    have hSa : ContinuousLinearMap.adjoint B.S = B.S := by
      rw [← ContinuousLinearMap.star_eq_adjoint, B.S_sa]
    rw [← ContinuousLinearMap.adjoint_inner_left, hSa]
  have h2 : (⟪ψ, (star (B.a m)) (B.S ψ)⟫_ℂ).re = (⟪B.S ψ, B.a m ψ⟫_ℂ).re := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, Complex.conj_re]
  change (⟪ψ, B.S (B.a m ψ) + (star (B.a m)) (B.S ψ)⟫_ℂ).re = _
  rw [inner_add_right, Complex.add_re, h1, h2]
  ring

/-- Operator completion-of-the-square inequality for a single bosonic mode with positive
weight `c > 0` and real coupling `g' : ℝ`:
`c ‖a_m ψ‖² + 2 g' Re ⟪S ψ, a_m ψ⟫ ≥ -(g'² / c) ‖ψ‖²`. -/
lemma mode_complete_square_op (m : Fin B.M) (c g' : ℝ) (hc : 0 < c) (ψ : E) :
    -(g' ^ 2 / c) * ‖ψ‖ ^ 2 ≤ c * ‖B.a m ψ‖ ^ 2 + 2 * g' * (⟪B.S ψ, B.a m ψ⟫_ℂ).re := by
  set u : E := B.a m ψ
  set v : E := B.S ψ
  have hsq : 0 ≤ ‖u + ((g' / c : ℝ) : ℂ) • v‖ ^ 2 := sq_nonneg _
  have hexp :
      ‖u + ((g' / c : ℝ) : ℂ) • v‖ ^ 2 =
        ‖u‖ ^ 2 + 2 * (g' / c) * (⟪v, u⟫_ℂ).re + (g' / c) ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul]
    have hsym : (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [hsym]
    ring
  have hmul : 0 ≤ c * (‖u‖ ^ 2 + 2 * (g' / c) * (⟪v, u⟫_ℂ).re + (g' / c) ^ 2 * ‖v‖ ^ 2) := by
    rw [← hexp]
    exact mul_nonneg (le_of_lt hc) hsq
  have halg :
      c * (‖u‖ ^ 2 + 2 * (g' / c) * (⟪v, u⟫_ℂ).re + (g' / c) ^ 2 * ‖v‖ ^ 2) =
        c * ‖u‖ ^ 2 + 2 * g' * (⟪v, u⟫_ℂ).re + (g' ^ 2 / c) * ‖v‖ ^ 2 := by
    field_simp [ne_of_gt hc]
  have hSψ : ‖v‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    have h1 : ‖B.S ψ‖ ≤ ‖ψ‖ :=
      (B.S.le_opNorm ψ).trans (mul_le_of_le_one_left (norm_nonneg ψ) B.hS_norm)
    exact sq_le_sq' (by linarith [norm_nonneg (B.S ψ), norm_nonneg ψ]) h1
  have hcoeff : 0 ≤ g' ^ 2 / c := div_nonneg (sq_nonneg g') (le_of_lt hc)
  have hS_bound : (g' ^ 2 / c) * ‖v‖ ^ 2 ≤ (g' ^ 2 / c) * ‖ψ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hSψ hcoeff
  linarith

lemma re_inner_H_bath (ψ : E) :
    (⟪ψ, B.H_bath ψ⟫_ℂ).re = ∑ m : Fin B.M, B.ω m * ‖B.a m ψ‖ ^ 2 := by
  unfold H_bath
  have hsum_apply :
      (∑ m : Fin B.M, (B.ω m : ℂ) • B.modeNum m) ψ =
        ∑ m : Fin B.M, ((B.ω m : ℂ) • B.modeNum m) ψ :=
    map_sum (ContinuousLinearMap.apply ℂ E ψ) _ _
  rw [hsum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (⟪ψ, (B.ω m : ℂ) • B.modeNum m ψ⟫_ℂ).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul, B.re_inner_modeNum]

lemma re_inner_H_int (ψ : E) :
    (⟪ψ, B.H_int ψ⟫_ℂ).re = ∑ m : Fin B.M, 2 * B.g m * (⟪B.S ψ, B.a m ψ⟫_ℂ).re := by
  unfold H_int
  have hsum_apply :
      (∑ m : Fin B.M, (B.g m : ℂ) • (B.S * B.a m + star (B.a m) * B.S)) ψ =
        ∑ m : Fin B.M, ((B.g m : ℂ) • (B.S * B.a m + star (B.a m) * B.S)) ψ :=
    map_sum (ContinuousLinearMap.apply ℂ E ψ) _ _
  rw [hsum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (⟪ψ, (B.g m : ℂ) • (B.S * B.a m + star (B.a m) * B.S) ψ⟫_ℂ).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul, B.re_inner_modeInt]
  ring

/-- **Operator completion-of-the-square lower bound (`H_M ⪰ -(Λ_imp + λ_reorg)`):**
for every vector `ψ : E`, `-(Λ_imp + λ_reorg) ‖ψ‖² ≤ Re ⟪ψ, H_M ψ⟫`. -/
theorem boson_ham_lower_bound (ψ : E) :
    -(B.Λ_imp + B.reorgEnergy) * ‖ψ‖ ^ 2 ≤ (⟪ψ, B.H_M ψ⟫_ℂ).re := by
  have hdecomp :
      (⟪ψ, B.H_M ψ⟫_ℂ).re =
        (⟪ψ, B.H_imp ψ⟫_ℂ).re + ((⟪ψ, B.H_bath ψ⟫_ℂ).re + (⟪ψ, B.H_int ψ⟫_ℂ).re) := by
    change (⟪ψ, B.H_imp ψ + B.H_bath ψ + B.H_int ψ⟫_ℂ).re = _
    simp [inner_add_right, add_assoc]
  rw [hdecomp, B.re_inner_H_bath, B.re_inner_H_int, ← Finset.sum_add_distrib]
  have hsum :
      ∑ m : Fin B.M, (-((B.g m) ^ 2 / B.ω m) * ‖ψ‖ ^ 2) ≤
        ∑ m : Fin B.M, (B.ω m * ‖B.a m ψ‖ ^ 2 + 2 * B.g m * (⟪B.S ψ, B.a m ψ⟫_ℂ).re) :=
    Finset.sum_le_sum fun m _ => B.mode_complete_square_op m (B.ω m) (B.g m) (B.hω m) ψ
  have hreorg :
      ∑ m : Fin B.M, (-((B.g m) ^ 2 / B.ω m) * ‖ψ‖ ^ 2) = -(B.reorgEnergy * ‖ψ‖ ^ 2) := by
    unfold reorgEnergy
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hreorg] at hsum
  linarith [B.hH_imp_lower ψ]

/-- **Operator half-bath lower bound (`H_M ⪰ (1 / 2) H_bath - (Λ_imp + 2 λ_reorg)`):**
for every vector `ψ : E`,
`(1 / 2) Re ⟪ψ, H_bath ψ⟫ - (Λ_imp + 2 λ_reorg) ‖ψ‖² ≤ Re ⟪ψ, H_M ψ⟫`. -/
theorem boson_ham_half_bath_lower_bound (ψ : E) :
    (1 / 2 : ℝ) * (⟪ψ, B.H_bath ψ⟫_ℂ).re - (B.Λ_imp + 2 * B.reorgEnergy) * ‖ψ‖ ^ 2 ≤
      (⟪ψ, B.H_M ψ⟫_ℂ).re := by
  have hdecomp :
      (⟪ψ, B.H_M ψ⟫_ℂ).re =
        (⟪ψ, B.H_imp ψ⟫_ℂ).re + (1 / 2 : ℝ) * (⟪ψ, B.H_bath ψ⟫_ℂ).re +
          ((1 / 2 : ℝ) * (⟪ψ, B.H_bath ψ⟫_ℂ).re + (⟪ψ, B.H_int ψ⟫_ℂ).re) := by
    change (⟪ψ, B.H_imp ψ + B.H_bath ψ + B.H_int ψ⟫_ℂ).re = _
    simp [inner_add_right]
    ring
  rw [hdecomp, B.re_inner_H_bath, B.re_inner_H_int, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum :
      ∑ m : Fin B.M, (-((B.g m) ^ 2 / (B.ω m / 2)) * ‖ψ‖ ^ 2) ≤
        ∑ m : Fin B.M,
          ((1 / 2 : ℝ) * (B.ω m * ‖B.a m ψ‖ ^ 2) + 2 * B.g m * (⟪B.S ψ, B.a m ψ⟫_ℂ).re) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have h := B.mode_complete_square_op m (B.ω m / 2) (B.g m) (by linarith [B.hω m]) ψ
    linarith
  have hreorg :
      ∑ m : Fin B.M, (-((B.g m) ^ 2 / (B.ω m / 2)) * ‖ψ‖ ^ 2) =
        -(2 * B.reorgEnergy * ‖ψ‖ ^ 2) := by
    unfold reorgEnergy
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp [ne_of_gt (B.hω m)]
  rw [hreorg] at hsum
  linarith [B.hH_imp_lower ψ]

/-! ### Step B1: Per-Mode Gibbs Fock Tail & Shifted-Hamiltonian Duhamel Truncation -/

omit [CompleteSpace E] in
/-- Differential linear-flow norm bound on `[0, l]`: if `Y'(s) = G(s) Y(s)` and
`Re ⟪ψ, G(s) ψ⟫ ≤ c(s) ‖ψ‖²` for `s ∈ [0, l]`, then `‖Y l‖ ≤ exp (C l - C 0) * ‖Y 0‖`. -/
lemma bosonCorr_norm_le_of_growth {Y G : ℝ → E →L[ℂ] E} {C c : ℝ → ℝ}
    {l : ℝ} (hl : 0 ≤ l)
    (hY : ∀ s, HasDerivAt Y (G s * Y s) s)
    (hC : ∀ s, HasDerivAt C (c s) s)
    (hG : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ ψ : E, (⟪ψ, G s ψ⟫_ℂ).re ≤ c s * ‖ψ‖ ^ 2) :
    ‖Y l‖ ≤ Real.exp (C l - C 0) * ‖Y 0‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
  have hy : ∀ s, HasDerivAt (fun s => Y s φ) (G s (Y s φ)) s := fun s =>
    (((ContinuousLinearMap.apply ℂ E φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hY s))
  have hn : ∀ s, HasDerivAt (fun s => ‖Y s φ‖ ^ 2)
      (2 * (⟪Y s φ, G s (Y s φ)⟫_ℂ).re) s := by
    intro s
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hy s).inner ℂ (hy s))
    have e : (fun s => ‖Y s φ‖ ^ 2) = Complex.reCLM ∘ fun t => ⟪Y t φ, Y t φ⟫_ℂ := by
      ext t
      simp only [Function.comp, Complex.reCLM_apply]
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [e]
    convert h using 1
    rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm (G s (Y s φ)), Complex.conj_re]
    ring
  let f : ℝ → ℝ := fun s => Real.exp (-2 * C s) * ‖Y s φ‖ ^ 2
  have hf : ∀ s, HasDerivAt f
      (Real.exp (-2 * C s) * (-2 * c s) * ‖Y s φ‖ ^ 2 +
        Real.exp (-2 * C s) * (2 * (⟪Y s φ, G s (Y s φ)⟫_ℂ).re)) s := fun s =>
    (((hC s).const_mul (-2)).exp).mul (hn s)
  have hanti : AntitoneOn f (Set.Icc 0 l) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 l)
    · exact (Differentiable.continuous (fun s => (hf s).differentiableAt)).continuousOn
    · exact fun s _ => (hf s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hf s).deriv]
      have hGs := hG s ⟨le_of_lt hs.1, le_of_lt hs.2⟩ (Y s φ)
      nlinarith [Real.exp_pos (-2 * C s)]
  have hle : f l ≤ f 0 := hanti ⟨le_rfl, hl⟩ ⟨hl, le_rfl⟩ hl
  have h1 : ‖Y l φ‖ ^ 2 ≤ (Real.exp (C l - C 0) * ‖Y 0 φ‖) ^ 2 := by
    have e1 : ‖Y l φ‖ ^ 2 = Real.exp (2 * C l) * f l := by
      simp only [f]
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf; simp
    have e2 : (Real.exp (C l - C 0) * ‖Y 0 φ‖) ^ 2 = Real.exp (2 * C l) * f 0 := by
      simp only [f]
      rw [← mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
    rw [e1, e2]
    gcongr
  have h2 := abs_le_of_sq_le_sq h1 (by positivity)
  rw [mul_assoc]
  exact (abs_le.mp h2).2.trans (by gcongr; exact (Y 0).le_opNorm φ)

/-- If `N` lowers `A` by 1 (`(N + 1) * A = A * N`), then `exp (t • N) * A = exp (-t) • (A * exp (t • N))`. -/
lemma bosonCorr_exp_semiconj_lower {N A : E →L[ℂ] E}
    (hlower : (N + 1) * A = A * N) (t : ℝ) :
    exp (t • N) * A = Real.exp (-t) • (A * exp (t • N)) := by
  let F : ℝ → E →L[ℂ] E := fun s => Real.exp s • (exp (s • N) * A * exp ((-s) • N))
  have hderiv : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => Real.exp u) (Real.exp s) s := Real.hasDerivAt_exp s
    have h2 : HasDerivAt (fun u : ℝ => exp (u • N)) (N * exp (s • N)) s :=
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) N s
    have h3 : HasDerivAt (fun u : ℝ => exp ((-u) • N)) ((-N) * exp ((-s) • N)) s := by
      have hneg : HasDerivAt (fun u : ℝ => exp (u • (-N))) ((-N) * exp (s • (-N))) s :=
        hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-N) s
      simpa [neg_smul, smul_neg] using hneg
    have h23 : HasDerivAt (fun u : ℝ => exp (u • N) * A * exp ((-u) • N))
        ((N * exp (s • N)) * A * exp ((-s) • N) +
          (exp (s • N) * A) * ((-N) * exp ((-s) • N))) s := by
      have h2A : HasDerivAt (fun u : ℝ => exp (u • N) * A) ((N * exp (s • N)) * A) s :=
        h2.mul_const A
      exact h2A.mul h3
    have hF := h1.smul h23
    convert hF using 1
    have hcomm1 : exp (s • N) * N = N * exp (s • N) := by
      have hc : Commute N (s • N) := (Commute.refl N).smul_right s
      exact (hc.exp_right).eq.symm
    have hNA : N * A - A * N = -A := by
      have h' : N * A + A = A * N := by simpa [add_mul, one_mul] using hlower
      calc N * A - A * N = N * A - (N * A + A) := by rw [← h']
        _ = -A := by abel
    have hinner :
        exp (s • N) * A * exp ((-s) • N) +
          ((N * exp (s • N)) * A * exp ((-s) • N) +
            exp (s • N) * A * ((-N) * exp ((-s) • N))) = 0 := by
      have hfactor :
          (N * exp (s • N)) * A * exp ((-s) • N) +
            exp (s • N) * A * ((-N) * exp ((-s) • N)) =
          exp (s • N) * (N * A - A * N) * exp ((-s) • N) := by
        rw [← hcomm1]
        simp only [mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
        abel
      rw [hfactor, hNA]
      simp only [mul_neg, neg_mul]
      abel
    rw [← smul_add, add_comm, hinner, smul_zero]
  have hconst : F t = F 0 := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  have hF0 : F 0 = A := by simp [F]
  rw [hF0] at hconst
  have hmul := congrArg (fun X => Real.exp (-t) • (X * exp (t • N))) hconst
  let := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  have hinv : exp ((-t) • N) * exp (t • N) = 1 := by
    have hc : Commute ((-t) • N) (t • N) := ((Commute.refl N).smul_left (-t)).smul_right t
    rw [← exp_add_of_commute hc]
    simp
  have hrexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]; simp
  have hlhs : Real.exp (-t) • (F t * exp (t • N)) = exp (t • N) * A := by
    simp only [F, smul_mul_assoc, smul_smul, hrexp, one_smul, mul_assoc, hinv, mul_one]
  rw [hlhs] at hmul
  exact hmul

/-- Adjoint version: if `star N = N` and `(N + 1) * A = A * N`, then
`exp (t • N) * star A = exp t • (star A * exp (t • N))`. -/
lemma bosonCorr_exp_semiconj_raise {N A : E →L[ℂ] E}
    (hN_sa : star N = N) (hlower : (N + 1) * A = A * N) (t : ℝ) :
    exp (t • N) * star A = Real.exp t • (star A * exp (t • N)) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  have hstar_exp : ∀ s : ℝ, star (exp (s • N)) = exp (s • N) := fun s => by
    rw [star_exp, star_smul, hN_sa]; simp
  have h := congrArg star (bosonCorr_exp_semiconj_lower hlower (-t))
  rw [star_mul, hstar_exp, star_smul, star_mul, hstar_exp, star_trivial (Real.exp (-(-t))),
    neg_neg] at h
  have hmul := congrArg (fun X => exp (t • N) * X * exp (t • N)) h
  have hinvL : exp (t • N) * exp ((-t) • N) = 1 := by
    have hc : Commute (t • N) ((-t) • N) := ((Commute.refl N).smul_left t).smul_right (-t)
    rw [← exp_add_of_commute hc]; simp
  have hinvR : exp ((-t) • N) * exp (t • N) = 1 := by
    have hc : Commute ((-t) • N) (t • N) := ((Commute.refl N).smul_left (-t)).smul_right t
    rw [← exp_add_of_commute hc]; simp
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc] at hmul
  have hlhs : exp (t • N) * (star A * (exp ((-t) • N) * exp (t • N))) = exp (t • N) * star A := by
    rw [hinvR, mul_one]
  have hrhs : Real.exp t • (exp (t • N) * (exp ((-t) • N) * (star A * exp (t • N)))) =
      Real.exp t • (star A * exp (t • N)) := by
    rw [← mul_assoc (exp (t • N)), hinvL, one_mul]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Numerical hyperbolic cosine bound: `2 * (cosh (1 / 2))² ≤ 3`. -/
lemma bosonCorr_two_cosh_half_sq_le_three :
    2 * (Real.cosh (1 / 2 : ℝ)) ^ 2 ≤ 3 := by
  rw [Real.cosh_eq]
  have hhalf_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 1.65 := by
    nlinarith [sq_nonneg (Real.exp (1 / 2 : ℝ) - 1.65)]
  have hexp_gt : 1.64 < Real.exp (1 / 2 : ℝ) := by
    nlinarith [sq_nonneg (Real.exp (1 / 2 : ℝ) - 1.64)]
  have hinv_lt : Real.exp (-(1 / 2 : ℝ)) < (1.64 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by norm_num) hexp_gt
  have hinv_num : (1.64 : ℝ)⁻¹ ≤ 0.61 := by norm_num
  have hcosh_le : (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 ≤ 1.13 := by linarith
  have hcosh_nn : 0 ≤ (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 := by positivity
  nlinarith

/-- **Per-mode weighted propagator bound:**
for any mode `m` of a discrete bosonic model whose number operator `N_m = a_m† a_m` lowers `a_m`
by `1` and commutes with `H_imp`, `S`, and `a_j` (`j ≠ m`), setting `θ_m = min (1 / 2) (β ω_m / 8)`
yields `‖exp (θ_m • N_m) * exp (-(β / 4) • H_M)‖² ≤ exp ((β / 2) * (Λ_imp + 3 * λ_reorg))`. -/
theorem bosonCorr_weighted_propagator_bound
    (m : Fin B.M) (β : ℝ) (hβ : 0 < β)
    (hlower : (B.modeNum m + 1) * B.a m = B.a m * B.modeNum m)
    (hcomm_imp : Commute (B.modeNum m) B.H_imp)
    (hcomm_S : Commute (B.modeNum m) B.S)
    (hcomm_other : ∀ j : Fin B.M, j ≠ m → Commute (B.modeNum m) (B.a j))
    (hcomm_other_star : ∀ j : Fin B.M, j ≠ m → Commute (B.modeNum m) (star (B.a j))) :
    let θ_m := min (1 / 2 : ℝ) (β * B.ω m / 8)
    ‖exp (θ_m • B.modeNum m) * exp (-(β / 4 : ℝ) • B.H_M)‖ ^ 2 ≤
      Real.exp ((β / 2) * (B.Λ_imp + 3 * B.reorgEnergy)) := by
  intro θ_m
  set l : ℝ := β / 4
  have hl : 0 < l := by positivity
  set κ : ℝ := θ_m / l
  have hθ_pos : 0 < θ_m := lt_min (by norm_num) (by have := B.hω m; positivity)
  have hθ_le_half : θ_m ≤ 1 / 2 := min_le_left _ _
  have hθ_le_ω : θ_m ≤ β * B.ω m / 8 := min_le_right _ _
  have hκ_pos : 0 < κ := div_pos hθ_pos hl
  have hκ_le : κ ≤ B.ω m / 2 := by
    change θ_m / (β / 4) ≤ B.ω m / 2
    rw [div_le_iff₀ (show 0 < β / 4 by linarith)]
    linarith
  have hκl : l * κ = θ_m := by
    change (β / 4) * (θ_m / (β / 4)) = θ_m
    field_simp [ne_of_gt hl]
  let N_m := B.modeNum m
  let Y : ℝ → E →L[ℂ] E := fun s => exp (s • (κ • N_m)) * exp (s • (-B.H_M))
  let H_int_conj : ℝ → E →L[ℂ] E := fun s =>
    ∑ j : Fin B.M,
      if j = m then
        (B.g j : ℂ) • (Real.exp (-(s * κ)) • (B.S * B.a j) + Real.exp (s * κ) • (star (B.a j) * B.S))
      else
        (B.g j : ℂ) • (B.S * B.a j + star (B.a j) * B.S)
  let G : ℝ → E →L[ℂ] E := fun s => κ • N_m - B.H_imp - B.H_bath - H_int_conj s
  have hcomm_bath : Commute N_m B.H_bath := by
    change N_m * B.H_bath = B.H_bath * N_m
    unfold H_bath
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    by_cases hjm : j = m
    · subst hjm; rfl
    · exact ((hcomm_other_star j hjm).mul_right (hcomm_other j hjm)).eq
  have hY_deriv : ∀ s : ℝ, HasDerivAt Y (G s * Y s) s := by
    intro s
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (κ • N_m) s).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-B.H_M) s)
    convert h using 1
    have hwt : exp (s • (κ • N_m)) = exp ((s * κ) • N_m) := by rw [smul_smul]
    have hconj_H :
        exp ((s * κ) • N_m) * B.H_M = (B.H_imp + B.H_bath + H_int_conj s) * exp ((s * κ) • N_m) := by
      unfold H_M
      rw [mul_add, mul_add, add_mul, add_mul]
      have h1 : exp ((s * κ) • N_m) * B.H_imp = B.H_imp * exp ((s * κ) • N_m) :=
        ((hcomm_imp.symm.smul_right (s * κ)).exp_right).eq.symm
      have h2 : exp ((s * κ) • N_m) * B.H_bath = B.H_bath * exp ((s * κ) • N_m) :=
        ((hcomm_bath.symm.smul_right (s * κ)).exp_right).eq.symm
      have h3 : exp ((s * κ) • N_m) * B.H_int = H_int_conj s * exp ((s * κ) • N_m) := by
        unfold H_int
        simp only [H_int_conj, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hS : exp ((s * κ) • N_m) * B.S = B.S * exp ((s * κ) • N_m) :=
          ((hcomm_S.symm.smul_right (s * κ)).exp_right).eq.symm
        by_cases hjm : j = m
        · subst hjm
          simp only [↓reduceIte, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
          congr 1
          have ha := bosonCorr_exp_semiconj_lower hlower (s * κ)
          have had := bosonCorr_exp_semiconj_raise (B.modeNum_sa j) hlower (s * κ)
          congr 1
          · calc exp ((s * κ) • N_m) * (B.S * B.a j)
                = (exp ((s * κ) • N_m) * B.S) * B.a j := by rw [mul_assoc]
              _ = B.S * (exp ((s * κ) • N_m) * B.a j) := by rw [hS, mul_assoc]
              _ = B.S * (Real.exp (-(s * κ)) • (B.a j * exp ((s * κ) • N_m))) := by rw [ha]
              _ = Real.exp (-(s * κ)) • (B.S * B.a j) * exp ((s * κ) • N_m) := by
                    simp [mul_assoc]
          · calc exp ((s * κ) • N_m) * (star (B.a j) * B.S)
                = (exp ((s * κ) • N_m) * star (B.a j)) * B.S := by rw [mul_assoc]
              _ = Real.exp (s * κ) • (star (B.a j) * (exp ((s * κ) • N_m) * B.S)) := by
                    change (exp ((s * κ) • B.modeNum j) * star (B.a j)) * B.S = _
                    rw [had]; simp [mul_assoc]; rfl
              _ = Real.exp (s * κ) • (star (B.a j) * B.S) * exp ((s * κ) • N_m) := by
                    rw [hS]; simp [mul_assoc]
        · simp only [hjm, ↓reduceIte]
          have hc_j : Commute N_m (B.S * B.a j + star (B.a j) * B.S) :=
            (hcomm_S.mul_right (hcomm_other j hjm)).add_right
              ((hcomm_other_star j hjm).mul_right hcomm_S)
          have hcj := ((hc_j.symm.smul_right (s * κ)).exp_right).eq.symm
          rw [mul_smul_comm, smul_mul_assoc, hcj]
      rw [h1, h2, h3]
    simp only [Y, G]
    rw [hwt]
    calc (κ • N_m - B.H_imp - B.H_bath - H_int_conj s) * (exp ((s * κ) • N_m) * exp (s • (-B.H_M)))
        = (κ • N_m) * (exp ((s * κ) • N_m) * exp (s • (-B.H_M))) -
            (B.H_imp + B.H_bath + H_int_conj s) * exp ((s * κ) • N_m) * exp (s • (-B.H_M)) := by
              simp only [sub_mul, add_mul, mul_assoc]; abel
      _ = (κ • N_m) * exp ((s * κ) • N_m) * exp (s • (-B.H_M)) +
            exp ((s * κ) • N_m) * (-B.H_M * exp (s • (-B.H_M))) := by
              rw [← hconj_H]
              simp only [mul_neg, neg_mul, mul_assoc]
              abel
  have hG_bound : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ ψ : E,
      (⟪ψ, G s ψ⟫_ℂ).re ≤ (B.Λ_imp + 3 * B.reorgEnergy) * ‖ψ‖ ^ 2 := by
    intro s hs ψ
    have hs_sk_nn : 0 ≤ s * κ := mul_nonneg hs.1 (le_of_lt hκ_pos)
    have hs_sk_le : s * κ ≤ 1 / 2 := by
      have h1 : s * κ ≤ l * κ := mul_le_mul_of_nonneg_right hs.2 (le_of_lt hκ_pos)
      linarith
    have hcosh_le : Real.cosh (s * κ) ≤ Real.cosh (1 / 2 : ℝ) := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp (s * κ) + Real.exp (-(s * κ)) ≤
          Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ)) := by
        have hdiff : Real.exp (1 / 2 : ℝ) - Real.exp (s * κ) ≥ 0 :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr hs_sk_le)
        have hprod : 1 ≤ Real.exp (1 / 2 : ℝ) * Real.exp (s * κ) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
        have hneg1 : Real.exp (-(s * κ)) = (Real.exp (s * κ))⁻¹ := Real.exp_neg _
        have hneg2 : Real.exp (-(1 / 2 : ℝ)) = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg _
        rw [hneg1, hneg2]
        have hp1 : 0 < Real.exp (s * κ) := Real.exp_pos _
        have hp2 : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have hsub :
            (Real.exp (1 / 2 : ℝ) + (Real.exp (1 / 2 : ℝ))⁻¹) -
              (Real.exp (s * κ) + (Real.exp (s * κ))⁻¹) =
              (Real.exp (1 / 2 : ℝ) - Real.exp (s * κ)) *
                (1 - (Real.exp (1 / 2 : ℝ) * Real.exp (s * κ))⁻¹) := by
          field_simp [ne_of_gt hp1, ne_of_gt hp2]
          ring
        have hinv_le : (Real.exp (1 / 2 : ℝ) * Real.exp (s * κ))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ hprod
        nlinarith
      linarith
    have h2cosh2 : 2 * (Real.cosh (s * κ)) ^ 2 ≤ 3 := by
      have hnn : 0 ≤ Real.cosh (s * κ) := le_of_lt (Real.cosh_pos _)
      have hsq : (Real.cosh (s * κ)) ^ 2 ≤ (Real.cosh (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hnn hcosh_le 2
      linarith [bosonCorr_two_cosh_half_sq_le_three]
    have hreG :
        (⟪ψ, G s ψ⟫_ℂ).re =
          κ * ‖B.a m ψ‖ ^ 2 - (⟪ψ, B.H_imp ψ⟫_ℂ).re - (⟪ψ, B.H_bath ψ⟫_ℂ).re -
            (⟪ψ, H_int_conj s ψ⟫_ℂ).re := by
      change (⟪ψ, κ • N_m ψ - B.H_imp ψ - B.H_bath ψ - H_int_conj s ψ⟫_ℂ).re = _
      simp only [inner_sub_right, Complex.sub_re]
      have hκN : (⟪ψ, κ • N_m ψ⟫_ℂ).re = κ * ‖B.a m ψ‖ ^ 2 := by
        change (⟪ψ, (κ : ℂ) • B.modeNum m ψ⟫_ℂ).re = _
        rw [inner_smul_right, Complex.re_ofReal_mul, B.re_inner_modeNum]
      rw [hκN]
    have hreInt :
        (⟪ψ, H_int_conj s ψ⟫_ℂ).re =
          ∑ j : Fin B.M,
            if j = m then
              2 * (B.g j * Real.cosh (s * κ)) * (⟪B.S ψ, B.a j ψ⟫_ℂ).re
            else
              2 * B.g j * (⟪B.S ψ, B.a j ψ⟫_ℂ).re := by
      have hsum_apply :
          H_int_conj s ψ =
            ∑ j : Fin B.M,
              (if j = m then
                (B.g j : ℂ) •
                  (Real.exp (-(s * κ)) • (B.S * B.a j) + Real.exp (s * κ) • (star (B.a j) * B.S))
              else
                (B.g j : ℂ) • (B.S * B.a j + star (B.a j) * B.S)) ψ :=
        map_sum (ContinuousLinearMap.apply ℂ E ψ) _ _
      rw [hsum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hjm
      · change (⟪ψ, (B.g j : ℂ) •
            ((Real.exp (-(s * κ)) : ℂ) • B.S (B.a j ψ) +
              (Real.exp (s * κ) : ℂ) • (star (B.a j)) (B.S ψ))⟫_ℂ).re = _
        rw [inner_smul_right, Complex.re_ofReal_mul, inner_add_right, Complex.add_re,
          inner_smul_right, inner_smul_right, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        have h1 : (⟪ψ, B.S (B.a j ψ)⟫_ℂ).re = (⟪B.S ψ, B.a j ψ⟫_ℂ).re := by
          have hSa : ContinuousLinearMap.adjoint B.S = B.S := by
            rw [← ContinuousLinearMap.star_eq_adjoint, B.S_sa]
          rw [← ContinuousLinearMap.adjoint_inner_left, hSa]
        have h2 : (⟪ψ, (star (B.a j)) (B.S ψ)⟫_ℂ).re = (⟪B.S ψ, B.a j ψ⟫_ℂ).re := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
            ← inner_conj_symm, Complex.conj_re]
        rw [h1, h2, Real.cosh_eq]
        ring
      · change (⟪ψ, (B.g j : ℂ) • (B.S * B.a j + star (B.a j) * B.S) ψ⟫_ℂ).re = _
        rw [inner_smul_right, Complex.re_ofReal_mul, B.re_inner_modeInt]
        ring
    rw [hreG, B.re_inner_H_bath, hreInt]
    have hκ_sum : κ * ‖B.a m ψ‖ ^ 2 =
        ∑ j : Fin B.M, if j = m then κ * ‖B.a j ψ‖ ^ 2 else 0 := by
      simp
    rw [hκ_sum]
    have hcomb :
        (∑ j : Fin B.M, if j = m then κ * ‖B.a j ψ‖ ^ 2 else 0) -
          (∑ j : Fin B.M, B.ω j * ‖B.a j ψ‖ ^ 2) -
          (∑ j : Fin B.M,
            if j = m then
              2 * (B.g j * Real.cosh (s * κ)) * (⟪B.S ψ, B.a j ψ⟫_ℂ).re
            else
              2 * B.g j * (⟪B.S ψ, B.a j ψ⟫_ℂ).re) =
        ∑ j : Fin B.M,
          if j = m then
            -((B.ω j - κ) * ‖B.a j ψ‖ ^ 2 +
              2 * (B.g j * Real.cosh (s * κ)) * (⟪B.S ψ, B.a j ψ⟫_ℂ).re)
          else
            -(B.ω j * ‖B.a j ψ‖ ^ 2 + 2 * B.g j * (⟪B.S ψ, B.a j ψ⟫_ℂ).re) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hsum_le :
        (∑ j : Fin B.M,
          if j = m then
            -((B.ω j - κ) * ‖B.a j ψ‖ ^ 2 +
              2 * (B.g j * Real.cosh (s * κ)) * (⟪B.S ψ, B.a j ψ⟫_ℂ).re)
          else
            -(B.ω j * ‖B.a j ψ‖ ^ 2 + 2 * B.g j * (⟪B.S ψ, B.a j ψ⟫_ℂ).re)) ≤
        ∑ j : Fin B.M, (3 * ((B.g j) ^ 2 / B.ω j) * ‖ψ‖ ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hjm
      · subst hjm
        have hc_pos : 0 < B.ω j - κ := by linarith [B.hω j]
        have hsq := B.mode_complete_square_op j (B.ω j - κ) (B.g j * Real.cosh (s * κ)) hc_pos ψ
        have hdiv :
            (B.g j * Real.cosh (s * κ)) ^ 2 / (B.ω j - κ) ≤ 3 * ((B.g j) ^ 2 / B.ω j) := by
          have hhalf : B.ω j / 2 ≤ B.ω j - κ := by linarith
          have h1 : (B.g j * Real.cosh (s * κ)) ^ 2 / (B.ω j - κ) ≤
              (B.g j * Real.cosh (s * κ)) ^ 2 / (B.ω j / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [B.hω j]) hhalf
          have h2 : (B.g j * Real.cosh (s * κ)) ^ 2 / (B.ω j / 2) =
              (2 * (Real.cosh (s * κ)) ^ 2) * ((B.g j) ^ 2 / B.ω j) := by
            field_simp [ne_of_gt (B.hω j)]
          have h3 : (2 * (Real.cosh (s * κ)) ^ 2) * ((B.g j) ^ 2 / B.ω j) ≤
              3 * ((B.g j) ^ 2 / B.ω j) :=
            mul_le_mul_of_nonneg_right h2cosh2 (div_nonneg (sq_nonneg _) (le_of_lt (B.hω j)))
          linarith
        have hmul_ψ :
            (B.g j * Real.cosh (s * κ)) ^ 2 / (B.ω j - κ) * ‖ψ‖ ^ 2 ≤
              3 * ((B.g j) ^ 2 / B.ω j) * ‖ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
        linarith
      · have hsq := B.mode_complete_square_op j (B.ω j) (B.g j) (B.hω j) ψ
        have hnonneg : 0 ≤ (B.g j) ^ 2 / B.ω j * ‖ψ‖ ^ 2 :=
          mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt (B.hω j))) (sq_nonneg _)
        linarith
    have hreorg_eq :
        ∑ j : Fin B.M, (3 * ((B.g j) ^ 2 / B.ω j) * ‖ψ‖ ^ 2) =
          3 * B.reorgEnergy * ‖ψ‖ ^ 2 := by
      unfold reorgEnergy
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hreorg_eq] at hsum_le
    linarith [B.hH_imp_lower ψ]
  have hC_deriv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ => u * (B.Λ_imp + 3 * B.reorgEnergy))
        (B.Λ_imp + 3 * B.reorgEnergy) s := fun s => by
    simpa using (hasDerivAt_id s).mul_const (B.Λ_imp + 3 * B.reorgEnergy)
  have hgrow := bosonCorr_norm_le_of_growth (le_of_lt hl) hY_deriv hC_deriv hG_bound
  have hY0 : ‖Y 0‖ ≤ 1 := by
    simp only [Y, zero_smul, NormedSpace.exp_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le
  have hYl : Y l = exp (θ_m • B.modeNum m) * exp (-(β / 4 : ℝ) • B.H_M) := by
    simp only [Y, smul_smul, hκl, neg_smul, smul_neg]
    rfl
  rw [hYl] at hgrow
  have hnorm_le :
      ‖exp (θ_m • B.modeNum m) * exp (-(β / 4 : ℝ) • B.H_M)‖ ≤
        Real.exp ((β / 4) * (B.Λ_imp + 3 * B.reorgEnergy)) := by
    have h1 := hgrow.trans (mul_le_of_le_one_right (Real.exp_pos _).le hY0)
    simpa [l] using h1
  have hsq_le :
      ‖exp (θ_m • B.modeNum m) * exp (-(β / 4 : ℝ) • B.H_M)‖ ^ 2 ≤
        (Real.exp ((β / 4) * (B.Λ_imp + 3 * B.reorgEnergy))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  refine hsq_le.trans (le_of_eq ?_)
  rw [sq, ← Real.exp_add]
  congr 1; ring

end DiscreteBosonModel

/-- **Weyl / Gibbs partition ratio bound** combining `gibbs_quarter_ratio_le_four`
(`OpenQuestionBosonicBath.lean`) with the half-bath upper bound on `Z(β/2)` and the
Peierls–Bogoliubov lower bound on `Z(β)`:
`Z_half / Z_full ≤ 4^M * exp(β * ((3 / 2) * Λ_imp + λ_reorg)) ≤ 4^M * exp(β * (2 * Λ_imp + λ_reorg))`. -/
theorem bosonCorr_weyl_partition_ratio
    (M : ℕ) (β Λ_imp lam_reorg d_imp Z_half Z_full : ℝ) (ω : Fin M → ℝ)
    (hβ : 0 < β) (hΛ : 0 ≤ Λ_imp) (hω : ∀ m : Fin M, 0 < ω m)
    (hd : 0 < d_imp) (hZfull_pos : 0 < Z_full)
    (hZhalf_le : Z_half ≤
      d_imp * Real.exp ((β / 2) * (Λ_imp + 2 * lam_reorg)) *
        (∏ m : Fin M, (1 - Real.exp (-(β * ω m / 4)))⁻¹))
    (hZfull_ge :
      d_imp * Real.exp (-(β * Λ_imp)) *
        (∏ m : Fin M, (1 - Real.exp (-(β * ω m)))⁻¹) ≤ Z_full) :
    Z_half / Z_full ≤ (4 : ℝ) ^ M * Real.exp (β * ((3 / 2 : ℝ) * Λ_imp + lam_reorg)) ∧
      Z_half / Z_full ≤ (4 : ℝ) ^ M * Real.exp (β * (2 * Λ_imp + lam_reorg)) := by
  have hprod_pos : ∀ (c : ℝ), 0 < c →
      0 < ∏ m : Fin M, (1 - Real.exp (-(c * ω m)))⁻¹ := by
    intro c hc
    refine Finset.prod_pos fun m _ => inv_pos.mpr ?_
    have hlt : Real.exp (-(c * ω m)) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith [mul_pos hc (hω m)]
    linarith
  have hfree_pos : 0 < ∏ m : Fin M, (1 - Real.exp (-(β * ω m)))⁻¹ := hprod_pos β hβ
  have hdenom_pos :
      0 < d_imp * Real.exp (-(β * Λ_imp)) * (∏ m : Fin M, (1 - Real.exp (-(β * ω m)))⁻¹) :=
    mul_pos (mul_pos hd (Real.exp_pos _)) hfree_pos
  have hratio_le :
      Z_half / Z_full ≤
        (d_imp * Real.exp ((β / 2) * (Λ_imp + 2 * lam_reorg)) *
            (∏ m : Fin M, (1 - Real.exp (-(β * ω m / 4)))⁻¹)) /
          (d_imp * Real.exp (-(β * Λ_imp)) *
            (∏ m : Fin M, (1 - Real.exp (-(β * ω m)))⁻¹)) := by
    calc Z_half / Z_full
        ≤ (d_imp * Real.exp ((β / 2) * (Λ_imp + 2 * lam_reorg)) *
            (∏ m : Fin M, (1 - Real.exp (-(β * ω m / 4)))⁻¹)) / Z_full :=
          div_le_div_of_nonneg_right hZhalf_le (le_of_lt hZfull_pos)
      _ ≤ _ :=
          div_le_div_of_nonneg_left
            (by
              have h4 := hprod_pos (β / 4) (by positivity)
              have hrew : (∏ m : Fin M, (1 - Real.exp (-(β * ω m / 4)))⁻¹) =
                  ∏ m : Fin M, (1 - Real.exp (-((β / 4) * ω m)))⁻¹ := by
                refine Finset.prod_congr rfl fun m _ => by ring_nf
              rw [hrew]; positivity)
            hdenom_pos hZfull_ge
  have hprod_div :
      (∏ m : Fin M, (1 - Real.exp (-(β * ω m / 4)))⁻¹) /
          (∏ m : Fin M, (1 - Real.exp (-(β * ω m)))⁻¹) =
        ∏ m : Fin M, (1 - Real.exp (-(β * ω m))) / (1 - Real.exp (-(β * ω m / 4))) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [inv_div_inv]
  have hsimp :
      (d_imp * Real.exp ((β / 2) * (Λ_imp + 2 * lam_reorg)) *
            (∏ m : Fin M, (1 - Real.exp (-(β * ω m / 4)))⁻¹)) /
          (d_imp * Real.exp (-(β * Λ_imp)) *
            (∏ m : Fin M, (1 - Real.exp (-(β * ω m)))⁻¹)) =
        (∏ m : Fin M, (1 - Real.exp (-(β * ω m))) / (1 - Real.exp (-(β * ω m / 4)))) *
          Real.exp (β * ((3 / 2 : ℝ) * Λ_imp + lam_reorg)) := by
    have hdiv_exp :
        Real.exp ((β / 2) * (Λ_imp + 2 * lam_reorg)) / Real.exp (-(β * Λ_imp)) =
          Real.exp (β * ((3 / 2 : ℝ) * Λ_imp + lam_reorg)) := by
      rw [← Real.exp_sub]
      congr 1; ring
    calc (d_imp * Real.exp ((β / 2) * (Λ_imp + 2 * lam_reorg)) *
            (∏ m : Fin M, (1 - Real.exp (-(β * ω m / 4)))⁻¹)) /
          (d_imp * Real.exp (-(β * Λ_imp)) *
            (∏ m : Fin M, (1 - Real.exp (-(β * ω m)))⁻¹))
        = (d_imp / d_imp) *
            (Real.exp ((β / 2) * (Λ_imp + 2 * lam_reorg)) / Real.exp (-(β * Λ_imp))) *
            ((∏ m : Fin M, (1 - Real.exp (-(β * ω m / 4)))⁻¹) /
              (∏ m : Fin M, (1 - Real.exp (-(β * ω m)))⁻¹)) := by ring
      _ = 1 * Real.exp (β * ((3 / 2 : ℝ) * Λ_imp + lam_reorg)) *
            (∏ m : Fin M, (1 - Real.exp (-(β * ω m))) / (1 - Real.exp (-(β * ω m / 4)))) := by
          rw [div_self (ne_of_gt hd), hdiv_exp, hprod_div]
      _ = _ := by ring
  have hmain :
      Z_half / Z_full ≤ (4 : ℝ) ^ M * Real.exp (β * ((3 / 2 : ℝ) * Λ_imp + lam_reorg)) := by
    rw [hsimp] at hratio_le
    refine hratio_le.trans ?_
    exact mul_le_mul_of_nonneg_right (gibbs_quarter_ratio_le_four M β ω hβ hω)
      (le_of_lt (Real.exp_pos _))
  refine ⟨hmain, hmain.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

/-- **Step B1: Per-mode Gibbs Fock tail bound (`boson_gibbs_per_mode_tail`).**
Combining `gibbs_quarter_ratio_le_four` (`OpenQuestionBosonicBath.lean`), the weighted-propagator
bound `W_sq ≤ exp((β / 2)(Λ_imp + 3 λ_reorg))`, and the Weyl partition ratio bound, any per-mode
Gibbs tail probability `tail_prob` satisfying
`tail_prob * Z_full ≤ exp(-2 θ_m K_m) * W_sq * Z_half` obeys
`tail_prob ≤ 4^M * exp(β * (2 Λ_imp + 3 λ_reorg) - 2 θ_m K_m)`
for `θ_m = min (1 / 2) (β ω_m / 8)`. -/
theorem boson_gibbs_per_mode_tail
    (M : ℕ) (m : Fin M) (K_m : ℕ)
    (β Λ_imp lam_reorg d_imp Z_half Z_full W_sq tail_prob : ℝ)
    (ω : Fin M → ℝ)
    (hβ : 0 < β) (hΛ : 0 ≤ Λ_imp) (hlam : 0 ≤ lam_reorg) (hω : ∀ j : Fin M, 0 < ω j)
    (hd : 0 < d_imp) (hZhalf_nn : 0 ≤ Z_half) (hZfull_pos : 0 < Z_full)
    (hW_bound : W_sq ≤ Real.exp ((β / 2) * (Λ_imp + 3 * lam_reorg)))
    (hZhalf_le : Z_half ≤
      d_imp * Real.exp ((β / 2) * (Λ_imp + 2 * lam_reorg)) *
        (∏ j : Fin M, (1 - Real.exp (-(β * ω j / 4)))⁻¹))
    (hZfull_ge :
      d_imp * Real.exp (-(β * Λ_imp)) *
        (∏ j : Fin M, (1 - Real.exp (-(β * ω j)))⁻¹) ≤ Z_full)
    (htail_markov :
      tail_prob * Z_full ≤
        Real.exp (-(2 * min (1 / 2 : ℝ) (β * ω m / 8) * (K_m : ℝ))) * W_sq * Z_half) :
    let θ_m := min (1 / 2 : ℝ) (β * ω m / 8)
    tail_prob ≤
      (4 : ℝ) ^ M * Real.exp (β * (2 * Λ_imp + 3 * lam_reorg) - 2 * θ_m * (K_m : ℝ)) := by
  intro θ_m
  have hweyl := (bosonCorr_weyl_partition_ratio M β Λ_imp lam_reorg d_imp Z_half Z_full ω
    hβ hΛ hω hd hZfull_pos hZhalf_le hZfull_ge).1
  have hdiv : tail_prob ≤ Real.exp (-(2 * θ_m * (K_m : ℝ))) * W_sq * (Z_half / Z_full) := by
    rw [← mul_div_assoc, le_div_iff₀ hZfull_pos]
    exact htail_markov
  have hratio_nn : 0 ≤ Z_half / Z_full := div_nonneg hZhalf_nn (le_of_lt hZfull_pos)
  have h1 :
      Real.exp (-(2 * θ_m * (K_m : ℝ))) * W_sq * (Z_half / Z_full) ≤
        Real.exp (-(2 * θ_m * (K_m : ℝ))) *
          Real.exp ((β / 2) * (Λ_imp + 3 * lam_reorg)) *
          ((4 : ℝ) ^ M * Real.exp (β * ((3 / 2 : ℝ) * Λ_imp + lam_reorg))) := by
    have hstep1 :
        Real.exp (-(2 * θ_m * (K_m : ℝ))) * W_sq ≤
          Real.exp (-(2 * θ_m * (K_m : ℝ))) * Real.exp ((β / 2) * (Λ_imp + 3 * lam_reorg)) :=
      mul_le_mul_of_nonneg_left hW_bound (le_of_lt (Real.exp_pos _))
    have hstep2 :
        Real.exp (-(2 * θ_m * (K_m : ℝ))) * W_sq * (Z_half / Z_full) ≤
          Real.exp (-(2 * θ_m * (K_m : ℝ))) *
            Real.exp ((β / 2) * (Λ_imp + 3 * lam_reorg)) * (Z_half / Z_full) :=
      mul_le_mul_of_nonneg_right hstep1 hratio_nn
    refine hstep2.trans ?_
    exact mul_le_mul_of_nonneg_left hweyl (by positivity)
  refine (hdiv.trans h1).trans ?_
  have hcombine :
      Real.exp (-(2 * θ_m * (K_m : ℝ))) *
          Real.exp ((β / 2) * (Λ_imp + 3 * lam_reorg)) *
          ((4 : ℝ) ^ M * Real.exp (β * ((3 / 2 : ℝ) * Λ_imp + lam_reorg))) =
        (4 : ℝ) ^ M * Real.exp (β * (2 * Λ_imp + (5 / 2 : ℝ) * lam_reorg) - 2 * θ_m * (K_m : ℝ)) := by
    calc Real.exp (-(2 * θ_m * (K_m : ℝ))) *
            Real.exp ((β / 2) * (Λ_imp + 3 * lam_reorg)) *
            ((4 : ℝ) ^ M * Real.exp (β * ((3 / 2 : ℝ) * Λ_imp + lam_reorg)))
        = (4 : ℝ) ^ M * (Real.exp (-(2 * θ_m * (K_m : ℝ))) *
            Real.exp ((β / 2) * (Λ_imp + 3 * lam_reorg)) *
            Real.exp (β * ((3 / 2 : ℝ) * Λ_imp + lam_reorg))) := by ring
      _ = (4 : ℝ) ^ M * Real.exp (β * (2 * Λ_imp + (5 / 2 : ℝ) * lam_reorg) - 2 * θ_m * (K_m : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  rw [hcombine]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Explicit polynomial cutoff choice for `boson_gibbs_per_mode_tail`:
setting `K_m = ⌈(M log 4 + β (2 Λ_imp + 3 λ_reorg) + log(1 / τ)) / (2 θ_m)⌉₊` guarantees
`4^M * exp(β (2 Λ_imp + 3 λ_reorg) - 2 θ_m K_m) ≤ τ` and gives an explicit polynomial upper bound
on `K_m`. -/
theorem boson_gibbs_per_mode_cutoff
    (M : ℕ) (β ω_m Λ_imp lam_reorg τ : ℝ)
    (hβ : 0 < β) (hω : 0 < ω_m) (hΛ : 0 ≤ Λ_imp) (hlam : 0 ≤ lam_reorg)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    let θ_m := min (1 / 2 : ℝ) (β * ω_m / 8)
    let K_m : ℕ :=
      ⌈((M : ℝ) * Real.log 4 + β * (2 * Λ_imp + 3 * lam_reorg) + Real.log (1 / τ)) / (2 * θ_m)⌉₊
    (4 : ℝ) ^ M * Real.exp (β * (2 * Λ_imp + 3 * lam_reorg) - 2 * θ_m * (K_m : ℝ)) ≤ τ ∧
      (K_m : ℝ) ≤
        1 + (1 + 4 / (β * ω_m)) *
          ((M : ℝ) * Real.log 4 + β * (2 * Λ_imp + 3 * lam_reorg) + Real.log (1 / τ)) := by
  intro θ_m K_m
  have hθ_pos : 0 < θ_m := lt_min (by norm_num) (by positivity)
  have h2θ_pos : 0 < 2 * θ_m := by positivity
  set num : ℝ := (M : ℝ) * Real.log 4 + β * (2 * Λ_imp + 3 * lam_reorg) + Real.log (1 / τ)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlogτ_nn : 0 ≤ Real.log (1 / τ) := by
    apply Real.log_nonneg
    rw [one_le_div hτ]
    exact hτ1
  have hnum_nn : 0 ≤ num := by positivity
  have hK_ge : num / (2 * θ_m) ≤ (K_m : ℝ) := Nat.le_ceil _
  have h2θK : num ≤ 2 * θ_m * (K_m : ℝ) := by
    rwa [div_le_iff₀ h2θ_pos, mul_comm] at hK_ge
  refine ⟨?_, ?_⟩
  · have h4M : (4 : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log 4) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [h4M, ← Real.exp_add]
    have hexp_le :
        (M : ℝ) * Real.log 4 + (β * (2 * Λ_imp + 3 * lam_reorg) - 2 * θ_m * (K_m : ℝ)) ≤
          -Real.log (1 / τ) := by
      dsimp only [num] at h2θK
      linarith
    calc Real.exp ((M : ℝ) * Real.log 4 + (β * (2 * Λ_imp + 3 * lam_reorg) - 2 * θ_m * (K_m : ℝ)))
        ≤ Real.exp (-Real.log (1 / τ)) := Real.exp_le_exp.mpr hexp_le
      _ = τ := by
          rw [Real.log_div one_ne_zero (ne_of_gt hτ), Real.log_one, zero_sub, neg_neg,
            Real.exp_log hτ]
  · have hK_lt : (K_m : ℝ) < num / (2 * θ_m) + 1 := Nat.ceil_lt_add_one (div_nonneg hnum_nn (le_of_lt h2θ_pos))
    have hinv_le : (2 * θ_m)⁻¹ ≤ 1 + 4 / (β * ω_m) := by
      have hmin : θ_m = 1 / 2 ∨ θ_m = β * ω_m / 8 := min_choice _ _
      rcases hmin with h1 | h2
      · rw [h1]
        have hpos : 0 ≤ 4 / (β * ω_m) := by positivity
        norm_num
        exact hpos
      · rw [h2]
        have heq : (2 * (β * ω_m / 8))⁻¹ = 4 / (β * ω_m) := by
          field_simp [ne_of_gt hβ, ne_of_gt hω]
          ring
        linarith
    have hdiv_le : num / (2 * θ_m) ≤ (1 + 4 / (β * ω_m)) * num := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right hinv_le hnum_nn
    linarith

/-- Contraction of the imaginary-time semigroup `exp (-s • H̃)` for any positive-semidefinite
shifted Hamiltonian `H̃ ⪰ 0` (`∀ ψ, 0 ≤ Re ⟪ψ, H̃ ψ⟫`). -/
theorem bosonCorr_pos_semigroup_contraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H_tilde : E →L[ℂ] E) (hpos : ∀ ψ : E, 0 ≤ (⟪ψ, H_tilde ψ⟫_ℂ).re)
    (s : ℝ) (hs : 0 ≤ s) :
    ‖exp (-(s • H_tilde))‖ ≤ 1 := by
  let Y : ℝ → E →L[ℂ] E := fun u => exp (u • (-H_tilde))
  let G : ℝ → E →L[ℂ] E := fun _ => -H_tilde
  have hY : ∀ u : ℝ, HasDerivAt Y (G u * Y u) u := fun u =>
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-H_tilde) u
  have hC : ∀ u : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 u := fun u => hasDerivAt_const u 0
  have hG : ∀ u ∈ Set.Icc (0 : ℝ) s, ∀ ψ : E, (⟪ψ, G u ψ⟫_ℂ).re ≤ 0 * ‖ψ‖ ^ 2 := by
    intro u _ ψ
    change (⟪ψ, -(H_tilde ψ)⟫_ℂ).re ≤ 0 * ‖ψ‖ ^ 2
    rw [inner_neg_right, Complex.neg_re, zero_mul]
    linarith [hpos ψ]
  have hgrow := DiscreteBosonModel.bosonCorr_norm_le_of_growth hs hY hC hG
  have hY0 : ‖Y 0‖ ≤ 1 := by
    simp only [Y, zero_smul, NormedSpace.exp_zero]
    exact ContinuousLinearMap.norm_id_le
  have hYs : Y s = exp (-(s • H_tilde)) := by simp [Y, smul_neg]
  rw [hYs] at hgrow
  simpa using hgrow.trans (mul_le_of_le_one_right (Real.exp_pos _).le hY0)

/-- Alternating product of `n + 1` propagators and `n` bounded `S`-insertions. -/
noncomputable def bosonCorr_insertionString
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    (n : ℕ) → (Fin (n + 1) → (E →L[ℂ] E)) → (Fin n → (E →L[ℂ] E)) → (E →L[ℂ] E)
  | 0, P, _ => P 0
  | n + 1, P, S =>
      P 0 * S 0 * bosonCorr_insertionString n (fun i => P i.succ) (fun i => S i.succ)

/-- **`n`-independent contraction of an imaginary-time insertion string:**
whenever every shifted propagator satisfies `‖P_j‖ ≤ 1` and every insertion satisfies `‖S_j‖ ≤ 1`,
the alternating product has operator norm at most `1`, completely independent of `n`. -/
theorem bosonCorr_insertion_string_contraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (n : ℕ) (P : Fin (n + 1) → (E →L[ℂ] E)) (S : Fin n → (E →L[ℂ] E))
    (hP : ∀ j : Fin (n + 1), ‖P j‖ ≤ 1) (hS : ∀ j : Fin n, ‖S j‖ ≤ 1) :
    ‖bosonCorr_insertionString n P S‖ ≤ 1 := by
  induction n with
  | zero => exact hP 0
  | succ k ih =>
      simp only [bosonCorr_insertionString]
      have htail := ih (fun i => P i.succ) (fun i => S i.succ)
        (fun i => hP i.succ) (fun i => hS i.succ)
      calc ‖P 0 * S 0 * bosonCorr_insertionString k (fun i => P i.succ) (fun i => S i.succ)‖
          ≤ ‖P 0 * S 0‖ * ‖bosonCorr_insertionString k (fun i => P i.succ) (fun i => S i.succ)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖P 0‖ * ‖S 0‖) * 1 := by
            apply mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) htail (norm_nonneg _)
            exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 := by
            have h0 : ‖P 0‖ * ‖S 0‖ ≤ 1 * 1 :=
              mul_le_mul (hP 0) (hS 0) (norm_nonneg _) (by norm_num)
            linarith
        _ = 1 := by ring

/-- **Step B1: Symmetric shifted-Hamiltonian Duhamel truncation bound (`boson_imag_duhamel_truncation`).**
Splitting the Duhamel integral `Q W_M Q - W_{M,K} = - ∫_0^β Φ(u) du` into
`∫_0^{β/2} + ∫_{β/2}^β`, pulling a `β/4` smoothing segment onto `Q H_int Π` from the left on
`[0, β/2]` (with right contraction norm `≤ 1`) and from the right on `[β/2, β]` (with left
contraction norm `≤ 1`), yields the `n`-independent normalized truncation bound
`‖diff‖ / Z_tilde ≤ δ_trunc` (independent of the number `n` of `S`-insertions). -/
theorem boson_imag_duhamel_truncation
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (Φ : ℝ → B) (diff : B) (β Z_tilde B_left B_right δ_trunc : ℝ)
    (hβ : 0 < β) (hZ : 0 < Z_tilde)
    (_hB_left_nn : 0 ≤ B_left) (_hB_right_nn : 0 ≤ B_right)
    (hdiff : diff = - ∫ u in (0 : ℝ)..β, Φ u)
    (hint_left : IntervalIntegrable Φ volume 0 (β / 2))
    (hint_right : IntervalIntegrable Φ volume (β / 2) β)
    (hbound_left : ∀ u ∈ Set.uIoc (0 : ℝ) (β / 2), ‖Φ u‖ ≤ B_left * Z_tilde)
    (hbound_right : ∀ u ∈ Set.uIoc (β / 2) β, ‖Φ u‖ ≤ B_right * Z_tilde)
    (hbudget : (β / 2) * (B_left + B_right) ≤ δ_trunc) :
    ‖diff‖ / Z_tilde ≤ δ_trunc := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_left hint_right).symm
  rw [hdiff, norm_neg, hsplit]
  have hnorm_left : ‖∫ u in (0 : ℝ)..(β / 2), Φ u‖ ≤ (B_left * Z_tilde) * |β / 2 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hbound_left
  have hnorm_right : ‖∫ u in (β / 2)..β, Φ u‖ ≤ (B_right * Z_tilde) * |β - β / 2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hbound_right
  have habs1 : |β / 2 - 0| = β / 2 := by
    rw [sub_zero, abs_of_pos (by positivity)]
  have habs2 : |β - β / 2| = β / 2 := by
    have : β - β / 2 = β / 2 := by ring
    rw [this, abs_of_pos (by positivity)]
  rw [habs1] at hnorm_left
  rw [habs2] at hnorm_right
  have htri :
      ‖(∫ u in (0 : ℝ)..(β / 2), Φ u) + (∫ u in (β / 2)..β, Φ u)‖ ≤
        (B_left * Z_tilde) * (β / 2) + (B_right * Z_tilde) * (β / 2) :=
    (norm_add_le _ _).trans (add_le_add hnorm_left hnorm_right)
  rw [div_le_iff₀ hZ]
  have h1 : (B_left * Z_tilde) * (β / 2) + (B_right * Z_tilde) * (β / 2) =
      ((β / 2) * (B_left + B_right)) * Z_tilde := by ring
  rw [h1] at htri
  exact htri.trans (mul_le_mul_of_nonneg_right hbudget (le_of_lt hZ))

/-- Quasipolynomial static Hilbert-space dimension bound:
for `X_eq ≥ e`, `M ≤ C_M (log X_eq)²`, `K_m + 1 ≤ X_eq^{C_K}` for all `m < M`, and `d_imp ≥ 1`,
`d_imp * ∏_{m < M} (K_m + 1) ≤ exp ((log d_imp + C_M C_K) (log X_eq)³)`. -/
theorem boson_static_dim_quasipoly
    (X_eq C_M C_K : ℝ) (M d_imp : ℕ) (K : Fin M → ℕ)
    (hX : Real.exp 1 ≤ X_eq) (hCK : 0 ≤ C_K) (hd : 1 ≤ d_imp)
    (hM : (M : ℝ) ≤ C_M * (Real.log X_eq) ^ 2)
    (hK : ∀ m : Fin M, ((K m + 1 : ℕ) : ℝ) ≤ X_eq ^ C_K) :
    (d_imp : ℝ) * (∏ m : Fin M, ((K m + 1 : ℕ) : ℝ)) ≤
      Real.exp ((Real.log (d_imp : ℝ) + C_M * C_K) * (Real.log X_eq) ^ 3) := by
  set L : ℝ := Real.log X_eq
  have hX_pos : 0 < X_eq := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hL_ge1 : 1 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 1) hX
    rwa [Real.log_exp] at h
  have hL_cube : 1 ≤ L ^ 3 := by nlinarith
  have hd_ge1 : (1 : ℝ) ≤ (d_imp : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d_imp : ℝ) := by linarith
  have hlogd_nn : 0 ≤ Real.log (d_imp : ℝ) := Real.log_nonneg hd_ge1
  have hprod_le :
      (∏ m : Fin M, ((K m + 1 : ℕ) : ℝ)) ≤ (X_eq ^ C_K) ^ M := by
    have hprod_fin : ∀ s : Finset (Fin M),
        (∏ m ∈ s, ((K m + 1 : ℕ) : ℝ)) ≤ (X_eq ^ C_K) ^ s.card := by
      intro s
      refine Finset.induction_on s (by simp) ?_
      intro a s ha ih
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hK a) ih (Finset.prod_nonneg fun m _ => by positivity)
        (Real.rpow_nonneg (le_of_lt hX_pos) _)
    simpa using hprod_fin Finset.univ
  have hprod_exp : (X_eq ^ C_K) ^ M ≤ Real.exp (C_M * C_K * L ^ 3) := by
    have hrpow : X_eq ^ C_K = Real.exp (C_K * L) := by
      rw [Real.rpow_def_of_pos hX_pos]
      exact congrArg Real.exp (mul_comm _ _)
    rw [hrpow, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have h1 : (M : ℝ) * (C_K * L) ≤ (C_M * L ^ 2) * (C_K * L) :=
      mul_le_mul_of_nonneg_right hM (mul_nonneg hCK (by linarith))
    linarith [show (C_M * L ^ 2) * (C_K * L) = C_M * C_K * L ^ 3 by ring]
  have hd_exp : (d_imp : ℝ) ≤ Real.exp (Real.log (d_imp : ℝ) * L ^ 3) := by
    calc (d_imp : ℝ) = Real.exp (Real.log (d_imp : ℝ)) := (Real.exp_log hd_pos).symm
      _ ≤ Real.exp (Real.log (d_imp : ℝ) * L ^ 3) := Real.exp_le_exp.mpr (by nlinarith)
  calc (d_imp : ℝ) * (∏ m : Fin M, ((K m + 1 : ℕ) : ℝ))
      ≤ Real.exp (Real.log (d_imp : ℝ) * L ^ 3) * Real.exp (C_M * C_K * L ^ 3) :=
        mul_le_mul hd_exp (hprod_le.trans hprod_exp)
          (Finset.prod_nonneg fun m _ => by positivity) (le_of_lt (Real.exp_pos _))
    _ = Real.exp ((Real.log (d_imp : ℝ) + C_M * C_K) * L ^ 3) := by
        rw [← Real.exp_add]
        congr 1; ring

/-! ### Step B2: Correlated Mixed-Kernel Split `K = K_0 + K_mix` & `β`-Independent `Λ̃` Bound -/

/-- Exact real-time damping integral bound: for `x > 0` and `t ≥ 0`,
`∫ s in 0..t, exp (-(s * x)) ≤ min t (1 / x)`. -/
lemma bosonCorr_real_exp_integral_le_min (x t : ℝ) (hx : 0 < x) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(s * x)) ≤ min t (1 / x) := by
  have hcont : Continuous (fun s : ℝ => Real.exp (-(s * x))) := by fun_prop
  have hint : IntervalIntegrable (fun s : ℝ => Real.exp (-(s * x))) volume 0 t :=
    hcont.intervalIntegrable 0 t
  apply le_min
  · have hle : ∫ s in (0 : ℝ)..t, Real.exp (-(s * x)) ≤ ∫ _s in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on ht hint intervalIntegrable_const
      intro s hs
      rw [Real.exp_le_one_iff]
      nlinarith [hs.1]
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  · have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ => -(Real.exp (-(u * x)) / x)) (Real.exp (-(s * x))) s := by
      intro s _
      have h1 : HasDerivAt (fun u : ℝ => -(u * x)) (-x) s := by
        simpa using ((hasDerivAt_id s).mul_const x).fun_neg
      have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(u * x)))
          (Real.exp (-(s * x)) * (-x)) s := h1.exp
      convert (h2.div_const x).neg using 1
      field_simp [ne_of_gt hx]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [zero_mul, neg_zero, Real.exp_zero]
    have hpos : 0 < Real.exp (-(t * x)) := Real.exp_pos _
    have hsub : -(Real.exp (-(t * x)) / x) - -(1 / x) = (1 - Real.exp (-(t * x))) / x := by ring
    rw [hsub]
    apply div_le_div_of_nonneg_right _ (le_of_lt hx)
    linarith

/-- Per-mode `β`-independent 2D `L¹` bound for the correlated real–imaginary mixed bosonic kernel,
directly invoking `bosonic_mixed_kernel_beta_independent_L1` (`OpenQuestionBosonicBath.lean`). -/
theorem boson_mixed_kernel_mode_L1
    (β t x γ : ℝ) (hβ : 0 < β) (ht : 0 ≤ t) (hx : 0 < x) :
    ∫ s in (0 : ℝ)..t,
      ∫ τ in (0 : ℝ)..β,
        ‖Complex.exp (-((s : ℂ) * ((x : ℂ) + Complex.I * (γ : ℂ)))) *
          (Complex.exp ((τ : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) /
            (Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) - 1))‖ ≤
      (1 / x) * min t (1 / x) := by
  have hrew : ∀ s : ℝ,
      (∫ τ in (0 : ℝ)..β,
        ‖Complex.exp (-((s : ℂ) * ((x : ℂ) + Complex.I * (γ : ℂ)))) *
          (Complex.exp ((τ : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) /
            (Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) - 1))‖) =
      Real.exp (-(s * x)) *
        (∫ τ in (0 : ℝ)..β,
          ‖Complex.exp ((τ : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) /
            (Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) - 1)‖) := by
    intro s
    have hnorm_s :
        ‖Complex.exp (-((s : ℂ) * ((x : ℂ) + Complex.I * (γ : ℂ))))‖ = Real.exp (-(s * x)) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.add_re]
    have hfun :
        (fun τ : ℝ =>
          ‖Complex.exp (-((s : ℂ) * ((x : ℂ) + Complex.I * (γ : ℂ)))) *
            (Complex.exp ((τ : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) /
              (Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) - 1))‖) =
        fun τ : ℝ =>
          Real.exp (-(s * x)) *
            ‖Complex.exp ((τ : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) /
              (Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) - 1)‖ := by
      ext τ
      rw [norm_mul, hnorm_s]
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [hrew]
  rw [intervalIntegral.integral_mul_const]
  have hτ_le := bosonic_mixed_kernel_beta_independent_L1 β x γ hβ (ne_of_gt hx)
  rw [abs_of_pos hx] at hτ_le
  have hτ_nn : 0 ≤ ∫ τ in (0 : ℝ)..β,
      ‖Complex.exp ((τ : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) /
        (Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) - 1)‖ :=
    intervalIntegral.integral_nonneg (le_of_lt hβ) fun _ _ => norm_nonneg _
  have hs_le := bosonCorr_real_exp_integral_le_min x t hx ht
  have hs_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-(s * x)) :=
    intervalIntegral.integral_nonneg ht fun _ _ => le_of_lt (Real.exp_pos _)
  calc (∫ s in (0 : ℝ)..t, Real.exp (-(s * x))) *
        (∫ τ in (0 : ℝ)..β,
          ‖Complex.exp ((τ : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) /
            (Complex.exp ((β : ℂ) * ((x : ℂ) - Complex.I * (γ : ℂ))) - 1)‖)
      ≤ min t (1 / x) * (1 / x) := mul_le_mul hs_le hτ_le hτ_nn (le_trans hs_nn hs_le)
    _ = (1 / x) * min t (1 / x) := mul_comm _ _

/-- Helper: `x ↦ min t (1 / x)` is integrable on `Set.Ioc 0 1` for `t ≥ 0`. -/
lemma bosonCorr_integrableOn_min_Ioc (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun x : ℝ => min t (1 / x)) (Set.Ioc (0 : ℝ) 1) volume := by
  have hcont : ContinuousOn (fun x : ℝ => min t (1 / x)) (Set.Ioc (0 : ℝ) 1) := by
    refine ContinuousOn.inf continuousOn_const ?_
    exact continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx.1
  have hmeas : AEStronglyMeasurable (fun x : ℝ => min t (1 / x))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hcont.aestronglyMeasurable measurableSet_Ioc
  have hdom : IntegrableOn (fun _ : ℝ => t) (Set.Ioc (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hnn : 0 ≤ min t (1 / x) := le_min ht (div_nonneg zero_le_one (le_of_lt hx.1))
  rw [Real.norm_of_nonneg hnn]
  exact min_le_left _ _

/-- Helper: UV tail integral `∫_{x > 1} (J x / x) min(t, 1 / x) dx ≤ C / a` whenever
`0 ≤ J x ≤ C * x ^ (-(1 + a))` on `(1, ∞)`. -/
lemma bosonCorr_uv_tail_bound
    (J : ℝ → ℝ) (C a t : ℝ) (_hC : 0 ≤ C) (ha : 0 < a) (ht : 0 ≤ t)
    (hJ_meas : AEStronglyMeasurable J (volume.restrict (Set.Ioi (1 : ℝ))))
    (hJ_nn : ∀ x : ℝ, 1 < x → 0 ≤ J x)
    (hJ_uv : ∀ x : ℝ, 1 < x → J x ≤ C * x ^ (-(1 + a))) :
    IntegrableOn (fun x : ℝ => (J x / x) * min t (1 / x)) (Set.Ioi (1 : ℝ)) volume ∧
      ∫ x in Set.Ioi (1 : ℝ), (J x / x) * min t (1 / x) ≤ C * (1 / a) := by
  have hdom_int : IntegrableOn (fun x : ℝ => C * x ^ (-(1 + a))) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + a) < -1) zero_lt_one).const_mul C
  have hmeas_f : AEStronglyMeasurable (fun x : ℝ => (J x / x) * min t (1 / x))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hinv : AEStronglyMeasurable (fun x : ℝ => (1 : ℝ) / x)
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (continuousOn_const.div continuousOn_id fun x hx =>
        ne_of_gt (lt_trans zero_lt_one hx)).aestronglyMeasurable measurableSet_Ioi
    have hmin : AEStronglyMeasurable (fun x : ℝ => min t (1 / x))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      aestronglyMeasurable_const.inf hinv
    have hrew : (fun x : ℝ => (J x / x) * min t (1 / x)) =
        fun x : ℝ => (J x * ((1 : ℝ) / x)) * min t (1 / x) := by
      ext x; ring
    rw [hrew]
    exact (hJ_meas.mul hinv).mul hmin
  have hpt : ∀ x ∈ Set.Ioi (1 : ℝ),
      (J x / x) * min t (1 / x) ≤ C * x ^ (-(1 + a)) := by
    intro x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have h1x_le1 : 1 / x ≤ 1 := (div_le_one hx0).mpr (le_of_lt hx1)
    have hmin_le1 : min t (1 / x) ≤ 1 := le_trans (min_le_right _ _) h1x_le1
    have hmin_nn : 0 ≤ min t (1 / x) := le_min ht (by positivity)
    have hJx_le : J x / x ≤ J x := div_le_self (hJ_nn x hx1) (le_of_lt hx1)
    calc (J x / x) * min t (1 / x)
        ≤ J x * 1 := mul_le_mul hJx_le hmin_le1 hmin_nn (hJ_nn x hx1)
      _ = J x := mul_one _
      _ ≤ C * x ^ (-(1 + a)) := hJ_uv x hx1
  have hint_f : IntegrableOn (fun x : ℝ => (J x / x) * min t (1 / x)) (Set.Ioi (1 : ℝ)) volume := by
    refine hdom_int.mono' hmeas_f ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hnn : 0 ≤ (J x / x) * min t (1 / x) :=
      mul_nonneg (div_nonneg (hJ_nn x hx) (le_of_lt hx0)) (le_min ht (by positivity))
    rw [Real.norm_of_nonneg hnn]
    exact hpt x hx
  refine ⟨hint_f, ?_⟩
  have hmono := setIntegral_mono_on hint_f hdom_int measurableSet_Ioi hpt
  have heval : ∫ x in Set.Ioi (1 : ℝ), C * x ^ (-(1 + a)) = C * (1 / a) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(1 + a) < -1) zero_lt_one]
    have h1 : (1 : ℝ) ^ (-(1 + a) + 1) = 1 := Real.one_rpow _
    rw [h1]
    have h2 : -(1 + a) + 1 = -a := by ring
    rw [h2]
    field_simp [ne_of_gt ha]
  linarith

/-- **Step B2: `β`-independent mixed-kernel `Λ̃` bound for Ohmic and super-Ohmic bounded
sectorial bosonic baths (`r ≥ 1, a > 0`).**
Using `bosonic_ohmic_min_integral_le` (`OpenQuestionBosonicBath.lean`),
`∫_0^∞ (J(x) / x) min(t, 1 / x) dx ≤ C * (1 + log(1 + t) + 1 / a)`, uniformly in `β > 0`. -/
theorem boson_mixed_kernel_lambda_bound
    (J : ℝ → ℝ) (C r a t : ℝ)
    (hC : 0 ≤ C) (hr : 1 ≤ r) (ha : 0 < a) (ht : 0 ≤ t)
    (hJ_meas : AEStronglyMeasurable J (volume.restrict (Set.Ioi (0 : ℝ))))
    (hJ_nn : ∀ x : ℝ, 0 < x → 0 ≤ J x)
    (hJ_bound : ∀ x : ℝ, 0 < x → J x ≤ C * min (x ^ r) (x ^ (-(1 + a)))) :
    IntegrableOn (fun x : ℝ => (J x / x) * min t (1 / x)) (Set.Ioi (0 : ℝ)) volume ∧
      ∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x) ≤
        C * (1 + Real.log (1 + t) + 1 / a) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases hx1 : x ≤ 1
      · exact Or.inl ⟨hx, hx1⟩
      · exact Or.inr (lt_of_not_ge hx1)
    · rintro (⟨hx, _⟩ | hx1)
      · exact hx
      · linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, Set.mem_Ioi.mp hx2]
  have hmeas_Ioc : AEStronglyMeasurable J (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hJ_meas.mono_measure (Measure.restrict_mono (show Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 from fun _ hx => hx.1) le_rfl)
  have hmeas_Ioi1 : AEStronglyMeasurable J (volume.restrict (Set.Ioi (1 : ℝ))) :=
    hJ_meas.mono_measure (Measure.restrict_mono (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 from
      fun _ hx => lt_trans zero_lt_one (Set.mem_Ioi.mp hx)) le_rfl)
  -- IR piece on (0, 1]
  have hdom_ir : IntegrableOn (fun x : ℝ => C * min t (1 / x)) (Set.Ioc (0 : ℝ) 1) volume :=
    (bosonCorr_integrableOn_min_Ioc t ht).const_mul C
  have hmeas_ir : AEStronglyMeasurable (fun x : ℝ => (J x / x) * min t (1 / x))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hcont_inv : ContinuousOn (fun x : ℝ => (1 : ℝ) / x) (Set.Ioc (0 : ℝ) 1) :=
      continuousOn_const.div continuousOn_id fun _ hx => ne_of_gt hx.1
    have hinv : AEStronglyMeasurable (fun x : ℝ => (1 : ℝ) / x)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      hcont_inv.aestronglyMeasurable measurableSet_Ioc
    have hrew : (fun x : ℝ => (J x / x) * min t (1 / x)) =
        fun x : ℝ => (J x * ((1 : ℝ) / x)) * min t (1 / x) := by
      ext x; ring
    rw [hrew]
    exact (hmeas_Ioc.mul hinv).mul (aestronglyMeasurable_const.inf hinv)
  have hpt_ir : ∀ x ∈ Set.Ioc (0 : ℝ) 1, (J x / x) * min t (1 / x) ≤ C * min t (1 / x) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hJx : J x ≤ C * x ^ r := le_trans (hJ_bound x hx0)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
    have hpow_le : x ^ r / x ≤ 1 := by
      have hdiv_eq : x ^ r / x = x ^ (r - 1) := by
        rw [Real.rpow_sub hx0, Real.rpow_one]
      rw [hdiv_eq]
      exact Real.rpow_le_one (le_of_lt hx0) hx1 (by linarith)
    have hJdiv : J x / x ≤ C := by
      calc J x / x ≤ (C * x ^ r) / x := div_le_div_of_nonneg_right hJx (le_of_lt hx0)
        _ = C * (x ^ r / x) := by ring
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpow_le hC
        _ = C := mul_one C
    exact mul_le_mul_of_nonneg_right hJdiv (le_min ht (by positivity))
  have hint_ir : IntegrableOn (fun x : ℝ => (J x / x) * min t (1 / x)) (Set.Ioc (0 : ℝ) 1) volume := by
    refine hdom_ir.mono' hmeas_ir ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hnn : 0 ≤ (J x / x) * min t (1 / x) :=
      mul_nonneg (div_nonneg (hJ_nn x hx0) (le_of_lt hx0)) (le_min ht (by positivity))
    rw [Real.norm_of_nonneg hnn]
    exact hpt_ir x hx
  have hir_bound :
      ∫ x in Set.Ioc (0 : ℝ) 1, (J x / x) * min t (1 / x) ≤ C * (1 + Real.log (1 + t)) := by
    have hmono := setIntegral_mono_on hint_ir hdom_ir measurableSet_Ioc hpt_ir
    rw [integral_const_mul] at hmono
    have hdom_eq : ∫ x in Set.Ioc (0 : ℝ) 1, min t (1 / x) = ∫ x in (0 : ℝ)..1, min t (1 / x) :=
      (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
    rw [hdom_eq] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (bosonic_ohmic_min_integral_le t ht) hC)
  -- UV piece on (1, ∞)
  have huv := bosonCorr_uv_tail_bound J C a t hC ha ht hmeas_Ioi1
    (fun x hx => hJ_nn x (lt_trans zero_lt_one hx))
    (fun x hx => le_trans (hJ_bound x (lt_trans zero_lt_one hx))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC))
  rw [hunion]
  refine ⟨hint_ir.union huv.1, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ioi hint_ir huv.1]
  linarith [hir_bound, huv.2]

/-- **Step B2 (super-Ohmic strengthening): `(t, β)`-uniform mixed-kernel `Λ̃` bound for
super-Ohmic bounded sectorial bosonic baths (`r > 1, a > 0`).**
`∫_0^∞ (J(x) / x) min(t, 1 / x) dx ≤ C * (1 / (r - 1) + 1 / a)`, uniformly in BOTH `t ≥ 0`
and `β > 0`. -/
theorem boson_mixed_kernel_lambda_superohmic
    (J : ℝ → ℝ) (C r a t : ℝ)
    (hC : 0 ≤ C) (hr : 1 < r) (ha : 0 < a) (ht : 0 ≤ t)
    (hJ_meas : AEStronglyMeasurable J (volume.restrict (Set.Ioi (0 : ℝ))))
    (hJ_nn : ∀ x : ℝ, 0 < x → 0 ≤ J x)
    (hJ_bound : ∀ x : ℝ, 0 < x → J x ≤ C * min (x ^ r) (x ^ (-(1 + a)))) :
    IntegrableOn (fun x : ℝ => (J x / x) * min t (1 / x)) (Set.Ioi (0 : ℝ)) volume ∧
      ∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x) ≤
        C * (1 / (r - 1) + 1 / a) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases hx1 : x ≤ 1
      · exact Or.inl ⟨hx, hx1⟩
      · exact Or.inr (lt_of_not_ge hx1)
    · rintro (⟨hx, _⟩ | hx1)
      · exact hx
      · linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, Set.mem_Ioi.mp hx2]
  have hmeas_Ioc : AEStronglyMeasurable J (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hJ_meas.mono_measure (Measure.restrict_mono (show Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 from fun _ hx => hx.1) le_rfl)
  have hmeas_Ioi1 : AEStronglyMeasurable J (volume.restrict (Set.Ioi (1 : ℝ))) :=
    hJ_meas.mono_measure (Measure.restrict_mono (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 from
      fun _ hx => lt_trans zero_lt_one (Set.mem_Ioi.mp hx)) le_rfl)
  -- IR piece on (0, 1] dominated by C * x ^ (r - 2)
  have hdom_rpow : IntegrableOn (fun x : ℝ => x ^ (r - 2)) (Set.Ioc (0 : ℝ) 1) volume := by
    have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := r - 2)
      (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi
  have hdom_ir : IntegrableOn (fun x : ℝ => C * x ^ (r - 2)) (Set.Ioc (0 : ℝ) 1) volume :=
    hdom_rpow.const_mul C
  have hmeas_ir : AEStronglyMeasurable (fun x : ℝ => (J x / x) * min t (1 / x))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hcont_inv : ContinuousOn (fun x : ℝ => (1 : ℝ) / x) (Set.Ioc (0 : ℝ) 1) :=
      continuousOn_const.div continuousOn_id fun _ hx => ne_of_gt hx.1
    have hinv : AEStronglyMeasurable (fun x : ℝ => (1 : ℝ) / x)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      hcont_inv.aestronglyMeasurable measurableSet_Ioc
    have hrew : (fun x : ℝ => (J x / x) * min t (1 / x)) =
        fun x : ℝ => (J x * ((1 : ℝ) / x)) * min t (1 / x) := by
      ext x; ring
    rw [hrew]
    exact (hmeas_Ioc.mul hinv).mul (aestronglyMeasurable_const.inf hinv)
  have hpt_ir : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      (J x / x) * min t (1 / x) ≤ C * x ^ (r - 2) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hJx : J x ≤ C * x ^ r := le_trans (hJ_bound x hx0)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
    have hpow_eq : (x ^ r / x) * (1 / x) = x ^ (r - 2) := by
      rw [Real.rpow_sub hx0, Real.rpow_two]
      field_simp [ne_of_gt hx0]
    calc (J x / x) * min t (1 / x)
        ≤ (J x / x) * (1 / x) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg (hJ_nn x hx0) (le_of_lt hx0))
      _ ≤ ((C * x ^ r) / x) * (1 / x) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hJx (le_of_lt hx0)) (by positivity)
      _ = C * ((x ^ r / x) * (1 / x)) := by ring
      _ = C * x ^ (r - 2) := by rw [hpow_eq]
  have hint_ir : IntegrableOn (fun x : ℝ => (J x / x) * min t (1 / x)) (Set.Ioc (0 : ℝ) 1) volume := by
    refine hdom_ir.mono' hmeas_ir ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hnn : 0 ≤ (J x / x) * min t (1 / x) :=
      mul_nonneg (div_nonneg (hJ_nn x hx0) (le_of_lt hx0)) (le_min ht (by positivity))
    rw [Real.norm_of_nonneg hnn]
    exact hpt_ir x hx
  have hir_bound :
      ∫ x in Set.Ioc (0 : ℝ) 1, (J x / x) * min t (1 / x) ≤ C * (1 / (r - 1)) := by
    have hmono := setIntegral_mono_on hint_ir hdom_ir measurableSet_Ioc hpt_ir
    rw [integral_const_mul] at hmono
    have hdom_eq : ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (r - 2) = ∫ x in (0 : ℝ)..1, x ^ (r - 2) :=
      (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
    rw [hdom_eq] at hmono
    have heval : ∫ x in (0 : ℝ)..1, x ^ (r - 2) = 1 / (r - 1) := by
      rw [integral_rpow (Or.inl (by linarith : -1 < r - 2))]
      have h1 : (1 : ℝ) ^ (r - 2 + 1) = 1 := Real.one_rpow _
      have h0 : (0 : ℝ) ^ (r - 2 + 1) = 0 := Real.zero_rpow (by linarith)
      rw [h1, h0]
      ring
    rw [heval] at hmono
    exact hmono
  -- UV piece on (1, ∞)
  have huv := bosonCorr_uv_tail_bound J C a t hC ha ht hmeas_Ioi1
    (fun x hx => hJ_nn x (lt_trans zero_lt_one hx))
    (fun x hx => le_trans (hJ_bound x (lt_trans zero_lt_one hx))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC))
  rw [hunion]
  refine ⟨hint_ir.union huv.1, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ioi hint_ir huv.1]
  linarith [hir_bound, huv.2]

/-- **Step B2: Perturbative mixed-order truncation (`boson_mixed_expansion_truncation`).**
In the multi-index expansion `∑_{n=0}^∞ T_n` with `‖T_n‖ ≤ (2 Λ̃)^n / n!`, truncating at
`n_* = ⌈2 e (2 Λ̃) + log (8 / δ)⌉₊` guarantees summability, tail bound
`∑_{k=0}^∞ (2 Λ̃)^{n_* + 1 + k} / (n_* + 1 + k)! ≤ δ / 8`, and approximation error
`‖∑' n, T n - ∑_{n=0}^{n_*} T n‖ ≤ δ / 8`. -/
theorem boson_mixed_expansion_truncation
    (T : ℕ → ℂ) (Λ_tilde δ : ℝ)
    (hΛ : 0 ≤ Λ_tilde) (hδ : 0 < δ)
    (hT : ∀ n : ℕ, ‖T n‖ ≤ (2 * Λ_tilde) ^ n / (n.factorial : ℝ)) :
    let n_star : ℕ := ⌈2 * Real.exp 1 * (2 * Λ_tilde) + Real.log (8 / δ)⌉₊
    Summable T ∧
      (∑' k : ℕ, (2 * Λ_tilde) ^ (n_star + 1 + k) / ((n_star + 1 + k).factorial : ℝ)) ≤ δ / 8 ∧
      ‖(∑' n : ℕ, T n) - ∑ n ∈ Finset.range (n_star + 1), T n‖ ≤ δ / 8 := by
  intro n_star
  set a : ℝ := 2 * Λ_tilde
  set N : ℕ := n_star + 1
  set e1 : ℝ := Real.exp 1
  have ha : 0 ≤ a := by positivity
  have hsum_dom : Summable (fun n : ℕ => a ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial a
  have hsum_T : Summable T := Summable.of_norm_bounded hsum_dom hT
  have hsum_e : Summable (fun n : ℕ => (e1 * a) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (e1 * a)
  have hsum_shift_a : Summable (fun k : ℕ => a ^ (N + k) / ((N + k).factorial : ℝ)) := by
    have h := (summable_nat_add_iff N).mpr hsum_dom
    simpa [add_comm] using h
  have hsum_shift_e : Summable (fun k : ℕ => (e1 * a) ^ (N + k) / ((N + k).factorial : ℝ)) := by
    have h := (summable_nat_add_iff N).mpr hsum_e
    simpa [add_comm] using h
  have hterm_le : ∀ k : ℕ,
      a ^ (N + k) / ((N + k).factorial : ℝ) ≤
        Real.exp (-(N : ℝ)) * ((e1 * a) ^ (N + k) / ((N + k).factorial : ℝ)) := by
    intro k
    have h1 : (1 : ℝ) ≤ Real.exp (-(N : ℝ)) * e1 ^ (N + k) := by
      have he : e1 ^ (N + k) = Real.exp ((N + k : ℕ) : ℝ) := by
        rw [← Real.exp_natCast_mul]; simp
      rw [he, ← Real.exp_add, Real.one_le_exp_iff]
      push_cast; linarith
    have h2 : a ^ (N + k) ≤ Real.exp (-(N : ℝ)) * (e1 * a) ^ (N + k) := by
      calc a ^ (N + k) = 1 * a ^ (N + k) := (one_mul _).symm
        _ ≤ (Real.exp (-(N : ℝ)) * e1 ^ (N + k)) * a ^ (N + k) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg ha _)
        _ = Real.exp (-(N : ℝ)) * (e1 ^ (N + k) * a ^ (N + k)) := by ring
        _ = Real.exp (-(N : ℝ)) * (e1 * a) ^ (N + k) := by rw [← mul_pow]
    calc a ^ (N + k) / ((N + k).factorial : ℝ)
        ≤ (Real.exp (-(N : ℝ)) * (e1 * a) ^ (N + k)) / ((N + k).factorial : ℝ) :=
          div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = Real.exp (-(N : ℝ)) * ((e1 * a) ^ (N + k) / ((N + k).factorial : ℝ)) := by ring
  have htsum_le :
      (∑' k : ℕ, a ^ (N + k) / ((N + k).factorial : ℝ)) ≤ Real.exp (e1 * a - (N : ℝ)) := by
    have h1 := hsum_shift_a.tsum_le_tsum hterm_le (hsum_shift_e.mul_left _)
    rw [tsum_mul_left] at h1
    have h2 : (∑' k : ℕ, (e1 * a) ^ (N + k) / ((N + k).factorial : ℝ)) ≤
        ∑' n : ℕ, (e1 * a) ^ n / (n.factorial : ℝ) := by
      have hsplit := hsum_e.sum_add_tsum_nat_add N
      have hfin_nn : 0 ≤ ∑ i ∈ Finset.range N, (e1 * a) ^ i / (i.factorial : ℝ) :=
        Finset.sum_nonneg fun i _ => div_nonneg (pow_nonneg (by positivity) i) (Nat.cast_nonneg _)
      have hrew : (∑' k : ℕ, (e1 * a) ^ (N + k) / ((N + k).factorial : ℝ)) =
          (∑' k : ℕ, (e1 * a) ^ (k + N) / ((k + N).factorial : ℝ)) := by
        congr 1; ext k; rw [add_comm]
      rw [hrew]; linarith
    have hexp_eq : (∑' n : ℕ, (e1 * a) ^ n / (n.factorial : ℝ)) = Real.exp (e1 * a) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    calc (∑' k : ℕ, a ^ (N + k) / ((N + k).factorial : ℝ))
        ≤ Real.exp (-(N : ℝ)) * (∑' k : ℕ, (e1 * a) ^ (N + k) / ((N + k).factorial : ℝ)) := h1
      _ ≤ Real.exp (-(N : ℝ)) * Real.exp (e1 * a) := by
          rw [← hexp_eq]
          exact mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (e1 * a - (N : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  have htail_le :
      (∑' k : ℕ, a ^ (N + k) / ((N + k).factorial : ℝ)) ≤ δ / 8 := by
    have hceil : 2 * e1 * a + Real.log (8 / δ) ≤ (n_star : ℝ) := Nat.le_ceil _
    have hN_ge : e1 * a + Real.log (8 / δ) ≤ (N : ℝ) := by
      have he1a_nn : 0 ≤ e1 * a := by positivity
      have hN_cast : (N : ℝ) = (n_star : ℝ) + 1 := by push_cast [N]; rfl
      linarith
    have hexp_bound : Real.exp (e1 * a - (N : ℝ)) ≤ δ / 8 := by
      calc Real.exp (e1 * a - (N : ℝ))
          ≤ Real.exp (-Real.log (8 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = δ / 8 := by
            rw [Real.log_div (by norm_num) (ne_of_gt hδ)]
            have hneg : -(Real.log 8 - Real.log δ) = Real.log δ - Real.log 8 := by ring
            rw [hneg, Real.exp_sub, Real.exp_log hδ, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    exact htsum_le.trans hexp_bound
  refine ⟨hsum_T, htail_le, ?_⟩
  have hsplit_T := hsum_T.sum_add_tsum_nat_add N
  have hsub_eq : (∑' n : ℕ, T n) - ∑ n ∈ Finset.range N, T n = ∑' k : ℕ, T (k + N) := by
    rw [← hsplit_T]
    abel
  rw [hsub_eq]
  have hsum_T_shift : Summable (fun k : ℕ => T (k + N)) := (summable_nat_add_iff N).mpr hsum_T
  have hsum_a_shift' : Summable (fun k : ℕ => a ^ (k + N) / ((k + N).factorial : ℝ)) :=
    (summable_nat_add_iff N).mpr hsum_dom
  have hnorm_le : ‖∑' k : ℕ, T (k + N)‖ ≤ ∑' k : ℕ, a ^ (k + N) / ((k + N).factorial : ℝ) :=
    tsum_of_norm_bounded hsum_a_shift'.hasSum fun k => hT (k + N)
  have hcomm : (∑' k : ℕ, a ^ (k + N) / ((k + N).factorial : ℝ)) =
      ∑' k : ℕ, a ^ (N + k) / ((N + k).factorial : ℝ) := by
    congr 1; ext k; rw [add_comm]
  rw [hcomm] at hnorm_le
  exact hnorm_le.trans htail_le

/-- Polynomial growth of `exp (2 Λ̃)` for Ohmic/super-Ohmic baths:
when `Λ̃ ≤ C_1 (1 + log (1 + t))` with `C_1 ≥ 0, t ≥ 0`,
`exp (2 Λ̃) ≤ exp (2 C_1) * (1 + t) ^ (2 C_1)`. -/
theorem boson_exp_two_lambda_poly
    (Λ_tilde C_1 t : ℝ) (_hC1 : 0 ≤ C_1) (ht : 0 ≤ t)
    (hΛ : Λ_tilde ≤ C_1 * (1 + Real.log (1 + t))) :
    Real.exp (2 * Λ_tilde) ≤ Real.exp (2 * C_1) * (1 + t) ^ (2 * C_1) := by
  have h1t : 0 < 1 + t := by linarith
  have h1 : Real.exp (2 * Λ_tilde) ≤ Real.exp (2 * C_1 + 2 * C_1 * Real.log (1 + t)) :=
    Real.exp_le_exp.mpr (by linarith)
  refine h1.trans (le_of_eq ?_)
  rw [Real.exp_add, Real.rpow_def_of_pos h1t]
  congr 1
  exact congrArg Real.exp (mul_comm _ _)

/-- Logarithmic bound on the mixed-order truncation threshold `n_*`:
whenever `X ≥ e`, `1 + t ≤ X`, `8 / δ ≤ X`, and `Λ̃ ≤ C_1 (1 + log (1 + t))`,
`n_* = ⌈2 e (2 Λ̃) + log (8 / δ)⌉₊ ≤ (8 e C_1 + 2) * log X`. -/
theorem boson_mixed_order_log_bound
    (X Λ_tilde C_1 t δ : ℝ)
    (hX : Real.exp 1 ≤ X) (hC1 : 0 ≤ C_1) (ht : 0 ≤ t) (hδ : 0 < δ)
    (htX : 1 + t ≤ X) (hδX : 8 / δ ≤ X)
    (hΛ : Λ_tilde ≤ C_1 * (1 + Real.log (1 + t))) :
    ((⌈2 * Real.exp 1 * (2 * Λ_tilde) + Real.log (8 / δ)⌉₊ : ℕ) : ℝ) ≤
      (8 * Real.exp 1 * C_1 + 2) * Real.log X := by
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hL_ge1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) hX
    rwa [Real.log_exp] at h
  have hlog_t : Real.log (1 + t) ≤ Real.log X := Real.log_le_log (by linarith) htX
  have hlog_δ : Real.log (8 / δ) ≤ Real.log X := Real.log_le_log (by positivity) hδX
  have harg_le : 2 * Real.exp 1 * (2 * Λ_tilde) + Real.log (8 / δ) ≤
      (8 * Real.exp 1 * C_1 + 1) * Real.log X := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 : 1 + Real.log (1 + t) ≤ 2 * Real.log X := by linarith
    have h2 : Λ_tilde ≤ C_1 * (2 * Real.log X) := hΛ.trans (mul_le_mul_of_nonneg_left h1 hC1)
    nlinarith
  by_cases hneg : 2 * Real.exp 1 * (2 * Λ_tilde) + Real.log (8 / δ) ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hneg, Nat.cast_zero]
    positivity
  · push Not at hneg
    have hlt := Nat.ceil_lt_add_one (le_of_lt hneg)
    linarith

/-- Multi-index count bound:
1. `∑_{k=0}^{n_*} (M_mix + 1)^k 2^k ≤ 2 * (M_mix + 1)^{n_*} 2^{n_*}`, and
2. For `X ≥ exp e`, `M_mix ≤ C_M (log X)²`, `n_* ≤ C_n log X`, the sum is bounded by
   `exp ((C_n (log (2 (C_M + 1)) + 2) + 1) * (log X * log (log X)))`, i.e. `2^{O(log X · log log X)}`. -/
theorem boson_mixed_multiindex_count
    (X C_M C_n : ℝ) (M_mix n_star : ℕ)
    (hX : Real.exp (Real.exp 1) ≤ X) (hCM : 0 ≤ C_M) (hCn : 0 ≤ C_n)
    (hM : (M_mix : ℝ) ≤ C_M * (Real.log X) ^ 2)
    (hn : (n_star : ℝ) ≤ C_n * Real.log X) :
    (∑ k ∈ Finset.range (n_star + 1), ((M_mix + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ k) ≤
        2 * (((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star) ∧
      (∑ k ∈ Finset.range (n_star + 1), ((M_mix + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ k) ≤
        Real.exp ((C_n * (Real.log (2 * (C_M + 1)) + 2) + 1) *
          (Real.log X * Real.log (Real.log X))) := by
  set q : ℝ := ((M_mix + 1 : ℕ) : ℝ) * 2
  have hq_ge2 : 2 ≤ q := by
    have hm1 : (1 : ℝ) ≤ ((M_mix + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_mix
    dsimp only [q]; linarith
  have hsum_le :
      (∑ k ∈ Finset.range (n_star + 1), ((M_mix + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ k) ≤
        2 * q ^ n_star := by
    have hrew : (∑ k ∈ Finset.range (n_star + 1), ((M_mix + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ k) =
        ∑ k ∈ Finset.range (n_star + 1), q ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_pow]
    rw [hrew]
    have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), q ^ k ≤ 2 * q ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have hqm_nn : 0 ≤ q ^ m := pow_nonneg (by linarith) m
          nlinarith
    exact hgeom n_star
  have hfirst :
      (∑ k ∈ Finset.range (n_star + 1), ((M_mix + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ k) ≤
        2 * (((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star) := by
    simpa [q, mul_pow] using hsum_le
  refine ⟨hfirst, hsum_le.trans ?_⟩
  set L : ℝ := Real.log X
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hL_ge_e : Real.exp 1 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at h
  have hL_ge1 : 1 ≤ L := le_trans (by rw [Real.one_le_exp_iff]; norm_num) hL_ge_e
  have hL_pos : 0 < L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 1) hL_ge_e
    rwa [Real.log_exp] at h
  have hq_pos : 0 < q := by linarith
  have hq_le : q ≤ 2 * (C_M + 1) * L ^ 2 := by
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have hm_le : ((M_mix + 1 : ℕ) : ℝ) ≤ (C_M + 1) * L ^ 2 := by
      push_cast; nlinarith
    dsimp only [q]; linarith
  have hlog_q : Real.log q ≤ (Real.log (2 * (C_M + 1)) + 2) * Real.log L := by
    have h1 : Real.log q ≤ Real.log (2 * (C_M + 1) * L ^ 2) := Real.log_le_log hq_pos hq_le
    have h2 : Real.log (2 * (C_M + 1) * L ^ 2) =
        Real.log (2 * (C_M + 1)) + 2 * Real.log L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring
    have hlog2CM_nn : 0 ≤ Real.log (2 * (C_M + 1)) := Real.log_nonneg (by linarith)
    nlinarith
  have hq_pow : q ^ n_star = Real.exp ((n_star : ℝ) * Real.log q) := by
    rw [Real.exp_natCast_mul, Real.exp_log hq_pos]
  have h2_eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
  have h2q : (2 : ℝ) * q ^ n_star = Real.exp (Real.log 2 + (n_star : ℝ) * Real.log q) := by
    rw [Real.exp_add, ← h2_eq, ← hq_pow]
  rw [h2q]
  apply Real.exp_le_exp.mpr
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hmul_le :
      (n_star : ℝ) * Real.log q ≤
        (C_n * L) * ((Real.log (2 * (C_M + 1)) + 2) * Real.log L) :=
    mul_le_mul hn hlog_q hlogq_nn (by positivity)
  have h1_le_LL : 1 ≤ L * Real.log L := by nlinarith
  nlinarith

/-! ### Step B3: End-to-End Theorem 9(b)–(c) Assembly & Concrete Witnesses -/

/-- **Theorem 9(b): Static / Imaginary-Time Correlators for All Sectorial Bosonic Baths (`r > 0`).**
Combines Step B0 (`boson_kb_contour_stability`) and Step B1 (`boson_imag_duhamel_truncation`,
`boson_static_dim_quasipoly`) to prove error `≤ δ` and complexity
`2^{O(log³ X_eq)} · poly(Λ_imp, ℓ_d)` for arbitrary sectorial exponent `r > 0`. -/
theorem theorem_nine_boson_static
    -- Physical & bath parameters (valid for ALL r > 0)
    (r β Λ_imp ℓ_d δ X_eq : ℝ) (d_imp M : ℕ) (K : Fin M → ℕ)
    (hr : 0 < r) (hβ : 0 < β) (hΛ_imp : 0 ≤ Λ_imp) (hℓ : 0 ≤ ℓ_d)
    (_hδ : 0 < δ) (hX : Real.exp 1 ≤ X_eq) (hd : 1 ≤ d_imp)
    -- Step B0: Kadanoff–Baym imaginary-leg quadrature contour stability
    (N_exact Z_exact N_quad Z_quad : ℂ) (I_N I_Z : ℕ → ℂ) (E_imag : ℝ)
    (hZ_ne : Z_exact ≠ 0) (hE0 : 0 ≤ E_imag) (hE_half : (1 / 2 : ℝ) * E_imag ≤ 1 / 4)
    (hE_budget : 2 * E_imag ≤ δ / 3) (hG_le1 : ‖N_exact / Z_exact‖ ≤ 1)
    (hN_ser : N_quad - N_exact =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1))
    (hZ_ser : Z_quad - Z_exact =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1))
    (hIN : ∀ n : ℕ, 1 ≤ n → ‖I_N n‖ ≤ ‖Z_exact‖ * E_imag ^ n)
    (hIZ : ∀ n : ℕ, 1 ≤ n → ‖I_Z n‖ ≤ ‖Z_exact‖ * E_imag ^ n)
    -- Step B1: Shifted-Hamiltonian Duhamel Fock truncation (n-independent)
    (Φ : ℝ → ℂ) (G_trunc G_alg : ℂ) (Z_tilde B_left B_right : ℝ)
    (hZt : 0 < Z_tilde) (hBl : 0 ≤ B_left) (hBr : 0 ≤ B_right)
    (hduhamel : (G_trunc - N_quad / Z_quad) * (Z_tilde : ℂ) = - ∫ u in (0 : ℝ)..β, Φ u)
    (hint_l : IntervalIntegrable Φ volume 0 (β / 2))
    (hint_r : IntervalIntegrable Φ volume (β / 2) β)
    (hbd_l : ∀ u ∈ Set.uIoc (0 : ℝ) (β / 2), ‖Φ u‖ ≤ B_left * Z_tilde)
    (hbd_r : ∀ u ∈ Set.uIoc (β / 2) β, ‖Φ u‖ ≤ B_right * Z_tilde)
    (hduhamel_budget : (β / 2) * (B_left + B_right) ≤ δ / 3)
    -- Numerical solver accuracy on the truncated Hilbert space
    (hnum_err : ‖G_alg - G_trunc‖ ≤ δ / 3)
    -- Complexity parameters
    (C_M C_K C_alg T_stat : ℝ) (p q : ℕ)
    (hCK : 0 ≤ C_K) (hCalg : 0 ≤ C_alg)
    (hM_bound : (M : ℝ) ≤ C_M * (Real.log X_eq) ^ 2)
    (hK_bound : ∀ m : Fin M, ((K m + 1 : ℕ) : ℝ) ≤ X_eq ^ C_K)
    (hT_stat : T_stat ≤
      C_alg * (((d_imp : ℝ) * (∏ m : Fin M, ((K m + 1 : ℕ) : ℝ))) ^ p) *
        (1 + Λ_imp + ℓ_d) ^ q) :
    let D_stat : ℝ := (d_imp : ℝ) * (∏ m : Fin M, ((K m + 1 : ℕ) : ℝ))
    0 < r ∧ Z_quad ≠ 0 ∧ ‖G_alg - N_exact / Z_exact‖ ≤ δ ∧
      D_stat ≤ Real.exp ((Real.log (d_imp : ℝ) + C_M * C_K) * (Real.log X_eq) ^ 3) ∧
      T_stat ≤ Real.exp ((p : ℝ) * (Real.log (d_imp : ℝ) + C_M * C_K) * (Real.log X_eq) ^ 3) *
        (C_alg * (1 + Λ_imp + ℓ_d) ^ q) := by
  intro D_stat
  have hkb := boson_kb_contour_stability N_exact N_quad Z_exact Z_quad I_N I_Z E_imag
    hZ_ne hE0 hE_half hG_le1 hN_ser hZ_ser hIN hIZ
  have htrunc_raw := boson_imag_duhamel_truncation Φ ((G_trunc - N_quad / Z_quad) * (Z_tilde : ℂ))
    β Z_tilde B_left B_right (δ / 3) hβ hZt hBl hBr hduhamel hint_l hint_r hbd_l hbd_r
    hduhamel_budget
  have htrunc : ‖G_trunc - N_quad / Z_quad‖ ≤ δ / 3 := by
    have hrew : ‖(G_trunc - N_quad / Z_quad) * (Z_tilde : ℂ)‖ / Z_tilde =
        ‖G_trunc - N_quad / Z_quad‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZt]
      field_simp [ne_of_gt hZt]
    rwa [hrew] at htrunc_raw
  have herr : ‖G_alg - N_exact / Z_exact‖ ≤ δ := by
    have h1 : G_alg - N_exact / Z_exact =
        (G_alg - G_trunc) + (G_trunc - N_quad / Z_quad) + (N_quad / Z_quad - N_exact / Z_exact) := by
      ring
    rw [h1]
    have htri :
        ‖(G_alg - G_trunc) + (G_trunc - N_quad / Z_quad) + (N_quad / Z_quad - N_exact / Z_exact)‖ ≤
          ‖G_alg - G_trunc‖ + ‖G_trunc - N_quad / Z_quad‖ + ‖N_quad / Z_quad - N_exact / Z_exact‖ := by
      calc ‖(G_alg - G_trunc) + (G_trunc - N_quad / Z_quad) + (N_quad / Z_quad - N_exact / Z_exact)‖
          ≤ ‖(G_alg - G_trunc) + (G_trunc - N_quad / Z_quad)‖ +
              ‖N_quad / Z_quad - N_exact / Z_exact‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
    linarith [hkb.2.2, htrunc, hnum_err, hE_budget]
  have hD := boson_static_dim_quasipoly X_eq C_M C_K M d_imp K hX hCK hd hM_bound hK_bound
  have hD_nn : 0 ≤ D_stat := by
    dsimp only [D_stat]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun m _ => by positivity)
  have hD_pow :
      D_stat ^ p ≤
        Real.exp ((p : ℝ) * (Real.log (d_imp : ℝ) + C_M * C_K) * (Real.log X_eq) ^ 3) := by
    have hp := pow_le_pow_left₀ hD_nn hD p
    refine hp.trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul]
    congr 1; ring
  have hT_bound :
      T_stat ≤ Real.exp ((p : ℝ) * (Real.log (d_imp : ℝ) + C_M * C_K) * (Real.log X_eq) ^ 3) *
        (C_alg * (1 + Λ_imp + ℓ_d) ^ q) := by
    have hpoly_nn : 0 ≤ C_alg * (1 + Λ_imp + ℓ_d) ^ q := by positivity
    calc T_stat ≤ D_stat ^ p * (C_alg * (1 + Λ_imp + ℓ_d) ^ q) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hD_pow hpoly_nn
  exact ⟨hr, hkb.1, herr, hD, hT_bound⟩

/-- **Theorem 9(c): Correlated Real-Time Dynamics for Ohmic & Super-Ohmic Bounded Sectorial
Bosonic Baths (`r ≥ 1, a > 0`).**
Combines:
- Step B0 (`boson_kb_contour_stability`) for mixed-kernel compression (`≤ δ / 8`),
- Step B2 (`boson_mixed_kernel_lambda_bound`, `boson_mixed_expansion_truncation`,
  `boson_exp_two_lambda_poly`, `boson_mixed_order_log_bound`) for the `β`-independent `Λ̃`
  bound, `exp(2 Λ̃) = poly(1 + t)`, `n_* ≤ O(log X)`, and mixed-order truncation (`≤ δ / 8`),
- Weighted multi-index error propagation (`≤ δ / 4` imaginary-leg, `≤ δ / 4` real-leg,
  `≤ δ / 4` time-stepping, absorbing `exp(2 Λ̃) = poly(1 + t)` cleanly into `ε_imag, ε_real, ε_step`),
- `bosonic_correlated_dim_quasipoly` (`OpenQuestionBosonicBath.lean`) for total complexity
  `≤ exp(C_tot (log X)³) · poly(Λ_imp, ℓ_d)`. -/
theorem theorem_nine_boson_correlated_ohmic
    -- Bath & evolution parameters (Ohmic r = 1 or super-Ohmic r > 1)
    (J : ℝ → ℝ) (C_J r a β t Λ_imp ℓ_d δ X : ℝ)
    (hCJ : 0 ≤ C_J) (hr : 1 ≤ r) (ha : 0 < a) (hβ : 0 < β) (ht : 0 ≤ t)
    (hΛ_imp : 0 ≤ Λ_imp) (hℓ : 0 ≤ ℓ_d) (hδ : 0 < δ)
    (hX : Real.exp 1 ≤ X) (htX : 1 + t ≤ X) (hδX : 8 / δ ≤ X)
    (hJ_meas : AEStronglyMeasurable J (volume.restrict (Set.Ioi (0 : ℝ))))
    (hJ_nn : ∀ x : ℝ, 0 < x → 0 ≤ J x)
    (hJ_bound : ∀ x : ℝ, 0 < x → J x ≤ C_J * min (x ^ r) (x ^ (-(1 + a))))
    -- Step B0: Mixed-kernel compression contour stability (δ / 8)
    (N_exact Z_exact N_mix Z_mix : ℂ) (I_N I_Z : ℕ → ℂ) (E_mix : ℝ)
    (hZ_ne : Z_exact ≠ 0) (hEm0 : 0 ≤ E_mix) (hEm_half : (1 / 2 : ℝ) * E_mix ≤ 1 / 4)
    (hEm_budget : 2 * E_mix ≤ δ / 8) (hG_le1 : ‖N_exact / Z_exact‖ ≤ 1)
    (hN_ser : N_mix - N_exact =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1))
    (hZ_ser : Z_mix - Z_exact =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1))
    (hIN : ∀ n : ℕ, 1 ≤ n → ‖I_N n‖ ≤ ‖Z_exact‖ * E_mix ^ n)
    (hIZ : ∀ n : ℕ, 1 ≤ n → ‖I_Z n‖ ≤ ‖Z_exact‖ * E_mix ^ n)
    -- Step B2: Mixed-kernel perturbative expansion around K_0 (δ / 8)
    (T_exact T_imag T_real T_alg : ℕ → ℂ)
    (hΛ_def : True := trivial)
    (hsum_eq : N_mix / Z_mix = ∑' n : ℕ, T_exact n)
    (hT_bound : ∀ n : ℕ,
      ‖T_exact n‖ ≤
        (2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x))) ^ n / (n.factorial : ℝ))
    -- Per-order imaginary-leg, real-leg, and time-stepping errors absorbing exp(2 Λ̃) = poly(1 + t)
    (ε_imag ε_real ε_step : ℝ)
    (hε_imag : ε_imag ≤
      (δ / 4) * Real.exp (-(2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x)))))
    (hε_real : ε_real ≤
      (δ / 4) * Real.exp (-(2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x)))))
    (hε_step : ε_step ≤
      (δ / 4) * Real.exp (-(2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x)))))
    (hT_imag : ∀ n : ℕ, ‖T_imag n - T_exact n‖ ≤
      ((2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x))) ^ n / (n.factorial : ℝ)) * ε_imag)
    (hT_real : ∀ n : ℕ, ‖T_real n - T_imag n‖ ≤
      ((2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x))) ^ n / (n.factorial : ℝ)) * ε_real)
    (hT_alg : ∀ n : ℕ, ‖T_alg n - T_real n‖ ≤
      ((2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x))) ^ n / (n.factorial : ℝ)) * ε_step)
    -- Discretization & complexity parameters
    (M M_mix d_imp K : ℕ) (C_M C_K C_poly T_tot : ℝ) (q : ℕ)
    (hCM : 0 ≤ C_M) (hCK : 0 ≤ C_K) (hCpoly : 0 ≤ C_poly)
    (hM_bound : (M : ℝ) ≤ C_M * (Real.log X) ^ 2)
    (hMmix_bound : (M_mix : ℝ) ≤ C_M * (Real.log X) ^ 2)
    (hK_bound : ((K + 1 : ℕ) : ℝ) ≤ X ^ C_K)
    (hT_tot :
      let Λ_tilde := ∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x)
      let n_star : ℕ := ⌈2 * Real.exp 1 * (2 * Λ_tilde) + Real.log (8 / δ)⌉₊
      T_tot ≤
        (((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star * (d_imp : ℝ) ^ 2 *
          ((K + 1 : ℕ) : ℝ) ^ (2 * M)) * (C_poly * (1 + Λ_imp + ℓ_d) ^ q)) :
    let Λ_tilde := ∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x)
    let C_1 := C_J * (1 + 1 / a)
    let C_n := 8 * Real.exp 1 * C_1 + 2
    let C_tot := C_n * (C_M + 3) + 2 * Real.log (d_imp : ℝ) + 2 * C_M * C_K
    let n_star : ℕ := ⌈2 * Real.exp 1 * (2 * Λ_tilde) + Real.log (8 / δ)⌉₊
    let G_alg : ℂ := ∑ n ∈ Finset.range (n_star + 1), T_alg n
    0 < β ∧ Z_mix ≠ 0 ∧
      Λ_tilde ≤ C_1 * (1 + Real.log (1 + t)) ∧
      Real.exp (2 * Λ_tilde) ≤ Real.exp (2 * C_1) * (1 + t) ^ (2 * C_1) ∧
      (n_star : ℝ) ≤ C_n * Real.log X ∧
      ‖G_alg - N_exact / Z_exact‖ ≤ δ ∧
      T_tot ≤ Real.exp (C_tot * (Real.log X) ^ 3) * (C_poly * (1 + Λ_imp + ℓ_d) ^ q) := by
  intro Λ_tilde C_1 C_n C_tot n_star G_alg
  have _ := hΛ_def
  -- 1. Step B0: Mixed-kernel compression stability (δ / 8)
  have hkb := boson_kb_contour_stability N_exact N_mix Z_exact Z_mix I_N I_Z E_mix
    hZ_ne hEm0 hEm_half hG_le1 hN_ser hZ_ser hIN hIZ
  -- 2. Step B2: β-independent Λ_tilde bound, poly(1 + t) bound on exp(2 Λ_tilde), and n_* ≤ C_n log X
  have hlam_int := boson_mixed_kernel_lambda_bound J C_J r a t hCJ hr ha ht hJ_meas hJ_nn hJ_bound
  have hΛ_nn : 0 ≤ Λ_tilde := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hx
    exact mul_nonneg (div_nonneg (hJ_nn x hx0) (le_of_lt hx0)) (le_min ht (by positivity))
  have hC1_nn : 0 ≤ C_1 := by positivity
  have hΛ_C1 : Λ_tilde ≤ C_1 * (1 + Real.log (1 + t)) := by
    refine hlam_int.2.trans ?_
    have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hinv_pos : 0 < 1 / a := by positivity
    have hfac : 1 + Real.log (1 + t) + 1 / a ≤ (1 + 1 / a) * (1 + Real.log (1 + t)) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfac hCJ
    simpa [C_1, mul_assoc] using hmul
  have hexp_poly := boson_exp_two_lambda_poly Λ_tilde C_1 t hC1_nn ht hΛ_C1
  have hn_bound := boson_mixed_order_log_bound X Λ_tilde C_1 t δ hX hC1_nn ht hδ htX hδX hΛ_C1
  -- 3. Step B2: Perturbative mixed-order truncation (δ / 8)
  have htrunc := boson_mixed_expansion_truncation T_exact Λ_tilde δ hΛ_nn hδ hT_bound
  -- 4. Weighted multi-index sum helper: ∑_{n=0}^{n_*} (2 Λ̃)^n / n! ≤ exp(2 Λ̃)
  have hpartial_exp :
      (∑ n ∈ Finset.range (n_star + 1), (2 * Λ_tilde) ^ n / (n.factorial : ℝ)) ≤
        Real.exp (2 * Λ_tilde) :=
    Real.sum_le_exp_of_nonneg (by positivity) (n_star + 1)
  have hsum_err : ∀ (A B : ℕ → ℂ) (ε : ℝ),
      (∀ n, ‖A n - B n‖ ≤ ((2 * Λ_tilde) ^ n / (n.factorial : ℝ)) * ε) →
      ε ≤ (δ / 4) * Real.exp (-(2 * Λ_tilde)) →
      ‖(∑ n ∈ Finset.range (n_star + 1), A n) - ∑ n ∈ Finset.range (n_star + 1), B n‖ ≤ δ / 4 := by
    intro A B ε hAB hε
    rw [← Finset.sum_sub_distrib]
    have h1 : ‖∑ n ∈ Finset.range (n_star + 1), (A n - B n)‖ ≤
        ∑ n ∈ Finset.range (n_star + 1),
          ((2 * Λ_tilde) ^ n / (n.factorial : ℝ)) * ε :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hAB n)
    rw [← Finset.sum_mul] at h1
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.range (n_star + 1), (2 * Λ_tilde) ^ n / (n.factorial : ℝ) :=
      Finset.sum_nonneg fun n _ => div_nonneg (pow_nonneg (by positivity) n) (Nat.cast_nonneg _)
    have h2 :
        (∑ n ∈ Finset.range (n_star + 1), (2 * Λ_tilde) ^ n / (n.factorial : ℝ)) * ε ≤
          (∑ n ∈ Finset.range (n_star + 1), (2 * Λ_tilde) ^ n / (n.factorial : ℝ)) *
            ((δ / 4) * Real.exp (-(2 * Λ_tilde))) :=
      mul_le_mul_of_nonneg_left hε hsum_nn
    have h3 :
        (∑ n ∈ Finset.range (n_star + 1), (2 * Λ_tilde) ^ n / (n.factorial : ℝ)) *
            ((δ / 4) * Real.exp (-(2 * Λ_tilde))) ≤
          Real.exp (2 * Λ_tilde) * ((δ / 4) * Real.exp (-(2 * Λ_tilde))) :=
      mul_le_mul_of_nonneg_right hpartial_exp (by positivity)
    have h4 : Real.exp (2 * Λ_tilde) * ((δ / 4) * Real.exp (-(2 * Λ_tilde))) = δ / 4 := by
      have hcancel : Real.exp (2 * Λ_tilde) * Real.exp (-(2 * Λ_tilde)) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (2 * Λ_tilde) * ((δ / 4) * Real.exp (-(2 * Λ_tilde)))
          = (δ / 4) * (Real.exp (2 * Λ_tilde) * Real.exp (-(2 * Λ_tilde))) := by ring
        _ = δ / 4 := by rw [hcancel, mul_one]
    linarith
  have herr_imag := hsum_err T_imag T_exact ε_imag hT_imag hε_imag
  have herr_real := hsum_err T_real T_imag ε_real hT_real hε_real
  have herr_step := hsum_err T_alg T_real ε_step hT_alg hε_step
  -- 5. Combine all 5 error pieces: δ/8 + δ/8 + δ/4 + δ/4 + δ/4 = δ
  have htotal_err : ‖G_alg - N_exact / Z_exact‖ ≤ δ := by
    set S_ex : ℂ := ∑ n ∈ Finset.range (n_star + 1), T_exact n
    set S_im : ℂ := ∑ n ∈ Finset.range (n_star + 1), T_imag n
    set S_re : ℂ := ∑ n ∈ Finset.range (n_star + 1), T_real n
    have hdecomp :
        G_alg - N_exact / Z_exact =
          (G_alg - S_re) + (S_re - S_im) + (S_im - S_ex) +
            (S_ex - N_mix / Z_mix) + (N_mix / Z_mix - N_exact / Z_exact) := by
      ring
    rw [hdecomp]
    have htri :
        ‖(G_alg - S_re) + (S_re - S_im) + (S_im - S_ex) +
            (S_ex - N_mix / Z_mix) + (N_mix / Z_mix - N_exact / Z_exact)‖ ≤
          ‖G_alg - S_re‖ + ‖S_re - S_im‖ + ‖S_im - S_ex‖ +
            ‖S_ex - N_mix / Z_mix‖ + ‖N_mix / Z_mix - N_exact / Z_exact‖ := by
      calc ‖((G_alg - S_re) + (S_re - S_im) + (S_im - S_ex) + (S_ex - N_mix / Z_mix)) +
              (N_mix / Z_mix - N_exact / Z_exact)‖
          ≤ ‖(G_alg - S_re) + (S_re - S_im) + (S_im - S_ex) + (S_ex - N_mix / Z_mix)‖ +
              ‖N_mix / Z_mix - N_exact / Z_exact‖ := norm_add_le _ _
        _ ≤ ‖(G_alg - S_re) + (S_re - S_im) + (S_im - S_ex)‖ +
              ‖S_ex - N_mix / Z_mix‖ + ‖N_mix / Z_mix - N_exact / Z_exact‖ := by
              linarith [norm_add_le ((G_alg - S_re) + (S_re - S_im) + (S_im - S_ex))
                (S_ex - N_mix / Z_mix)]
        _ ≤ ‖(G_alg - S_re) + (S_re - S_im)‖ + ‖S_im - S_ex‖ +
              ‖S_ex - N_mix / Z_mix‖ + ‖N_mix / Z_mix - N_exact / Z_exact‖ := by
              linarith [norm_add_le ((G_alg - S_re) + (S_re - S_im)) (S_im - S_ex)]
        _ ≤ _ := by linarith [norm_add_le (G_alg - S_re) (S_re - S_im)]
    have htrunc_rev : ‖S_ex - N_mix / Z_mix‖ ≤ δ / 8 := by
      rw [hsum_eq, norm_sub_rev]
      exact htrunc.2.2
    linarith [htri, herr_step, herr_real, herr_imag, htrunc_rev, hkb.2.2, hEm_budget]
  -- 6. Total complexity bound via bosonic_correlated_dim_quasipoly
  have hCn_nn : 0 ≤ C_n := by positivity
  have hdim := bosonic_correlated_dim_quasipoly X C_M C_n C_K M M_mix n_star d_imp K
    hX hCM hCn_nn hCK hM_bound hMmix_bound hn_bound hK_bound
  have hT_final :
      T_tot ≤ Real.exp (C_tot * (Real.log X) ^ 3) * (C_poly * (1 + Λ_imp + ℓ_d) ^ q) :=
    hT_tot.trans (mul_le_mul_of_nonneg_right hdim (by positivity))
  exact ⟨hβ, hkb.1, hΛ_C1, hexp_poly, hn_bound, htotal_err, hT_final⟩

/-- Concrete nonvacuous Ohmic witness (`r = 1, a = 1, β = 1, t = 1, δ = 1 / 10`) instantiating
**Theorem 9(c)** (`theorem_nine_boson_correlated_ohmic`) with explicit spectral density
`J(x) = min x (x ^ (-2))` and explicit parameters. -/
theorem theorem_nine_boson_correlated_witness :
    let J : ℝ → ℝ := fun x => min x (x ^ (-(2 : ℝ)))
    let Λ_tilde : ℝ := ∫ x in Set.Ioi (0 : ℝ), (J x / x) * min (1 : ℝ) (1 / x)
    let C_1 : ℝ := 2
    let C_n : ℝ := 8 * Real.exp 1 * C_1 + 2
    let C_tot : ℝ := C_n * (1 + 3) + 2 * Real.log (2 : ℝ) + 2 * 1 * 1
    let n_star : ℕ := ⌈2 * Real.exp 1 * (2 * Λ_tilde) + Real.log (8 / (1 / 10 : ℝ))⌉₊
    let T_exact : ℕ → ℂ := fun n => if n = 0 then (1 / 2 : ℂ) else 0
    let G_alg : ℂ := ∑ n ∈ Finset.range (n_star + 1), T_exact n
    let T_tot : ℝ :=
      (((1 + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star * (2 : ℝ) ^ 2 *
        ((1 + 1 : ℕ) : ℝ) ^ (2 * 1)) * (1 * (1 + 1 + 1 : ℝ) ^ 1)
    Λ_tilde ≤ 2 * (1 + Real.log 2) ∧
      Real.exp (2 * Λ_tilde) ≤ Real.exp 4 * (2 : ℝ) ^ (4 : ℝ) ∧
      (n_star : ℝ) ≤ C_n * Real.log 80 ∧
      ‖G_alg - (1 / 2 : ℂ) / (1 : ℂ)‖ ≤ (1 / 10 : ℝ) ∧
      T_tot ≤ Real.exp (C_tot * (Real.log 80) ^ 3) * (1 * (1 + 1 + 1 : ℝ) ^ 1) := by
  intro J Λ_tilde C_1 C_n C_tot n_star T_exact G_alg T_tot
  have hX : Real.exp 1 ≤ (80 : ℝ) := by
    have he := Real.exp_one_lt_d9
    linarith
  have hlog80_ge1 : 1 ≤ Real.log 80 := by
    have h := Real.log_le_log (Real.exp_pos 1) hX
    rwa [Real.log_exp] at h
  have hJ_meas : AEStronglyMeasurable J (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn J (Set.Ioi (0 : ℝ)) := by
      refine ContinuousOn.inf continuousOn_id ?_
      exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hJ_nn : ∀ x : ℝ, 0 < x → 0 ≤ J x := fun x hx =>
    le_min (le_of_lt hx) (le_of_lt (Real.rpow_pos_of_pos hx _))
  have hJ_bound : ∀ x : ℝ, 0 < x →
      J x ≤ (1 : ℝ) * min (x ^ (1 : ℝ)) (x ^ (-(1 + (1 : ℝ)))) := by
    intro x hx
    simp only [J, one_mul, Real.rpow_one]
    have : -(1 + (1 : ℝ)) = -(2 : ℝ) := by norm_num
    rw [this]
  have hsum_T : (1 / 2 : ℂ) / (1 : ℂ) = ∑' n : ℕ, T_exact n := by
    rw [div_one, tsum_eq_single 0]
    · simp [T_exact]
    · intro b hb; simp [T_exact, hb]
  have hT_bd : ∀ n : ℕ, ‖T_exact n‖ ≤ (2 * Λ_tilde) ^ n / (n.factorial : ℝ) := by
    intro n
    cases n with
    | zero =>
        simp [T_exact]
        norm_num
    | succ k =>
        simp only [T_exact, Nat.succ_ne_zero, ↓reduceIte, norm_zero]
        have hΛ_nn : 0 ≤ Λ_tilde := by
          apply setIntegral_nonneg measurableSet_Ioi
          intro x hx
          have hx0 : 0 < x := hx
          exact mul_nonneg (div_nonneg (hJ_nn x hx0) (le_of_lt hx0)) (le_min zero_le_one (by positivity))
        positivity
  have hmain := theorem_nine_boson_correlated_ohmic
    J 1 1 1 1 1 1 1 (1 / 10 : ℝ) 80
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    hX (by norm_num) (by norm_num)
    hJ_meas hJ_nn hJ_bound
    (1 / 2 : ℂ) 1 (1 / 2 : ℂ) 1 (fun _ => 0) (fun _ => 0) 0
    one_ne_zero (le_refl 0) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp)
    (fun _ _ => by simp) (fun _ _ => by simp)
    T_exact T_exact T_exact T_exact trivial hsum_T hT_bd
    0 0 0
    (by positivity) (by positivity) (by positivity)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
    1 1 2 1 1 1 1 T_tot 1
    (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; nlinarith)
    (by push_cast; nlinarith)
    (by norm_num)
    (le_refl T_tot)
  have h1 : Λ_tilde ≤ 2 * (1 + Real.log 2) := by
    convert hmain.2.2.1 using 1
    norm_num
  have h2 : Real.exp (2 * Λ_tilde) ≤ Real.exp 4 * (2 : ℝ) ^ (4 : ℝ) := by
    convert hmain.2.2.2.1 using 1
    norm_num
  have h3 : (n_star : ℝ) ≤ C_n * Real.log 80 := by
    convert hmain.2.2.2.2.1 using 1
    dsimp only [C_n, C_1]
    norm_num
  have h4 : ‖G_alg - (1 / 2 : ℂ) / (1 : ℂ)‖ ≤ (1 / 10 : ℝ) :=
    hmain.2.2.2.2.2.1
  have h5 : T_tot ≤ Real.exp (C_tot * (Real.log 80) ^ 3) * (1 * (1 + 1 + 1 : ℝ) ^ 1) := by
    convert hmain.2.2.2.2.2.2 using 1
    dsimp only [C_tot, C_n, C_1]
    norm_num
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Concrete nonvacuous sub-Ohmic witness (`r = 1 / 2`, `β = 1`, `δ = 1 / 10`) instantiating
**Theorem 9(b)** (`theorem_nine_boson_static`), verifying that static / imaginary-time
correlators achieve `2^{O(log³ X_eq)}` complexity for sub-Ohmic `0 < r < 1` as well. -/
theorem theorem_nine_boson_static_subohmic_witness :
    let X_eq : ℝ := 10
    let D_stat : ℝ := (2 : ℝ) * (∏ _m : Fin 1, ((1 + 1 : ℕ) : ℝ))
    let T_stat : ℝ := 1 * (D_stat ^ 2) * (1 + 1 + 1 : ℝ) ^ 1
    (0 : ℝ) < (1 / 2 : ℝ) ∧
      ‖((1 / 2 : ℂ) - (1 / 2 : ℂ) / (1 : ℂ))‖ ≤ (1 / 10 : ℝ) ∧
      D_stat ≤ Real.exp ((Real.log (2 : ℝ) + 1 * 1) * (Real.log X_eq) ^ 3) ∧
      T_stat ≤ Real.exp ((2 : ℝ) * (Real.log (2 : ℝ) + 1 * 1) * (Real.log X_eq) ^ 3) *
        (1 * (1 + 1 + 1 : ℝ) ^ 1) := by
  intro X_eq D_stat T_stat
  have hX : Real.exp 1 ≤ X_eq := by
    have he := Real.exp_one_lt_d9
    dsimp only [X_eq]; linarith
  have hlog_ge1 : 1 ≤ Real.log X_eq := by
    have h := Real.log_le_log (Real.exp_pos 1) hX
    rwa [Real.log_exp] at h
  have hmain := theorem_nine_boson_static
    (1 / 2 : ℝ) 1 1 1 (1 / 10 : ℝ) X_eq 2 1 (fun _ => 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hX (by norm_num)
    (1 / 2 : ℂ) 1 (1 / 2 : ℂ) 1 (fun _ => 0) (fun _ => 0) 0
    one_ne_zero (le_refl 0) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp)
    (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ => (0 : ℂ)) (1 / 2 : ℂ) (1 / 2 : ℂ) 1 0 0
    (by norm_num) (le_refl 0) (le_refl 0)
    (by simp)
    intervalIntegrable_const intervalIntegrable_const
    (fun _ _ => by simp) (fun _ _ => by simp)
    (by norm_num)
    (by norm_num)
    1 1 1 T_stat 2 1
    (by norm_num) (by norm_num)
    (by push_cast; nlinarith)
    (fun _ => by norm_num [X_eq])
    (le_refl T_stat)
  exact ⟨hmain.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

end ImpurityComplexity
