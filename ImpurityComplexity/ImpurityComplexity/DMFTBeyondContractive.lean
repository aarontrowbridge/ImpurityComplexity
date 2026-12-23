import ImpurityComplexity.OpenQuestionsDMFT
import ImpurityComplexity.DMFTUnconditionalRuntime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Beyond-Contractive DMFT Extensions

This file formalizes two genuine beyond-contractive extensions of self-consistent Bethe-lattice
dynamical mean-field theory (DMFT), breaking BOTH the short-time `t` barrier and the
high-temperature `β` barrier of the contractive condition `q = 4 n_s t_*^2 (2t + β)^2 ≤ 1/4`:

## Part 1: Unconditional Global Quench Real-Time DMFT (`β = 0`, NO `q ≤ 1/4` barrier)
1. **Arbitrary-`‖Δ‖₁` hybridization expansion truncation (`hyb_expansion_tail_arbitrary_L1`,
   `keldysh_hyb_trunc_error_arbitrary_L1`, `keldysh_hyb_grid_total_error_arbitrary_L1`):**
   For ANY contour hybridization norm `Λ₁ ≥ 0`, the tail `∑_{j=0}^∞ Λ₁^{K+1+j} / (K+1+j)!` is
   at most `2^{-K}` whenever `K ≥ ⌈2 e Λ₁⌉₊`, and at most `η / 2` (with `∑_{k ≥ K} Λ₁^k / k! ≤ η`)
   whenever `K ≥ ⌈2 e Λ₁ + 2 log(2 / η)⌉₊ + 1`. On the pure real-time Keldysh contour `β = 0`,
   the normalized partition function is identically `1` (no denominator division needed).
2. **Global Bielecki-DMFT convergence (`dmft_global_quench_converges`):**
   Combining `gaussBielecki_contraction` (contraction factor `1/2` at `α = 16 n_s t_*^2` for ALL
   `t > 0, t_* > 0, n_s ≥ 1`) with an approximate per-step solver of unweighted error
   `η ≤ (δ / 4) * exp(-α * t^2)` for `R ≥ ⌈(α * t^2 + log(4 B₀ / δ)) / log 2⌉₊` iterations
   starting from `Δ^{(0)} = 0` proves unconditional existence, uniqueness on `[0, t]`, and
   convergence to unweighted error `≤ δ` for ALL `t > 0, t_* > 0, n_s ≥ 1`.
3. **Global quench runtime & parametric breakthrough beyond `q ≤ 1/4` (`dmft_global_quench_runtime`,
   `dmft_global_quench_quasipoly_beyond_q`):**
   Total arithmetic operation count bound for ALL `t > 0, t_* > 0, n_s ≥ 1`, and an explicit
   proof that at `t = √(log(1/δ)) / (4 t_* √n_s)`—where `q = 4 n_s t_*^2 (2t)^2 = log(1/δ) ≫ 1/4`
   parametrically violates the contractive barrier as `δ → 0⁺`—the global quench DMFT runtime
   remains quasipolynomial `d_imp^3 * exp(C * (log((1 + L_lip * t) / δ))^2)`.

## Part 2: All-Temperature Paramagnetic Hubbard Mott-Insulator Contraction (`t_* ≪ U`, ALL `β > 0`)
Exact formalization of the 4-state half-filled single-orbital Hubbard atomic impurity
`H_imp = U (n_↑ - 1/2)(n_↓ - 1/2)` (`U > 0`) on the 4-state Fock basis `{|0⟩, |↑⟩, |↓⟩, |↑↓⟩}`:
1. **`hubbard_atomic_partition_eq` & `hubbard_atomic_G0_tau_eq`:**
   Exact partition function `Z₀(β) = 2 e^{β U/4} + 2 e^{-β U/4} = 4 cosh(β U/4) > 0` and exact
   imaginary-time Green's function `G₀(τ) = -cosh((β/2 - τ) U/2) / (2 cosh(β U/4))` with exact
   CAR boundary jump `-G₀(0) - G₀(β) = 1`.
2. **`hubbard_atomic_G0_L1_uniform`:**
   Exact integral `∫_0^β ‖G₀(τ)‖ dτ = (2 / U) tanh(β U/4) ≤ 2 / U` uniformly for ALL `β > 0`.
3. **`hubbard_atomic_matsubara_G0`:**
   Exact Matsubara Fourier transform `G₀(i ω_n) = i ω_n / ((i ω_n)^2 - (U/2)^2) = -i ω_n / (ω_n^2 + (U/2)^2)`
   with uniform bound `‖G₀(i ω_n)‖ ≤ 1 / U` for ALL `n ∈ ℤ` and ALL `β > 0`.
4. **`hubbard_mott_curie_cancellation` & `hubbard_mott_matsubara_contraction_uniform_beta`:**
   Exact first-principles evaluation of the 4-state connected 4-point Matsubara correlators
   `K_↑(n, m)` and `K_↓(n, m)` from the 6-permutation 3D simplex integrals of the 4×4 matrix traces:
   - In the spin-antisymmetric (Zeeman) channel `K_↑ - K_↓`, the spin-1/2 doublet produces a
     Curie term whose `ℓ¹_m` norm diverges linearly in `β` (`≥ β / (10 U)` for `β U ≥ 200`).
   - In the spin-symmetric (paramagnetic) channel `K_↑ + K_↓`, the Curie terms cancel identically,
     yielding the exact `β`-uniform Fréchet contraction bound
     `‖D Φ_Mats(0)‖_{ℓ^∞ → ℓ^∞} ≤ 40 t_*^2 / U^2 < 1` whenever `t_* < U / √40`, uniformly for
     ALL `β ∈ (0, ∞)`.

## Part 3: Concrete Non-Vacuous Witnesses (`dmft_beyond_contractive_witness`)
Explicit non-vacuous numerical witnesses for both Part 1 and Part 2.
-/

namespace ImpurityComplexity.DMFTBeyondContractive

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator BigOperators
open ImpurityComplexity.DMFTUnconditionalRuntime

/-! ============================================================================
## Part 1: Unconditional Global Quench Real-Time DMFT (`β = 0`, NO `q ≤ 1/4` barrier)
============================================================================ -/

section ArbitraryL1Truncation

/-- Truncation order for arbitrary contour hybridization norm `Λ₁ ≥ 0` and target error `η > 0`:
    `K = ⌈2 e Λ₁ + 2 log(2 / η)⌉₊ + 1`. -/
def quenchTruncOrder (Λ₁ η : ℝ) : ℕ :=
  ⌈2 * Real.exp 1 * Λ₁ + 2 * Real.log (2 / η)⌉₊ + 1

/-- Pure real-time Keldysh contour `C_t` (`β = 0`, forward branch `[0, t]` and backward branch
    `[t, 2t]` via `s ↦ t - |s - t|`). -/
def keldyshContour (t : ℝ) : Hyb.Contour where
  β := 0
  z := fun s => ((t - |s - t| : ℝ) : ℂ)
  anti := fun _ _ _ => le_rfl
  width := fun _ _ => by simp
  cont := Complex.continuous_ofReal.comp
    (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const)))

lemma term_le_half_pow_of_ge {Λ₁ : ℝ} (hΛ : 0 ≤ Λ₁) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : 2 * Real.exp 1 * Λ₁ ≤ (m : ℝ)) :
    Λ₁ ^ m / (m.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfact : (m : ℝ) ^ m / Real.exp (m : ℝ) ≤ (m.factorial : ℝ) := by
    have h1 := pow_div_factorial_le_exp_self m
    have hfpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfpos] at h1
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hratio : Real.exp 1 * Λ₁ / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hm_pos]
    linarith
  have hpow : (Real.exp 1 * Λ₁ / (m : ℝ)) ^ m ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) hratio m
  have hexp_m : (Real.exp 1) ^ m = Real.exp (m : ℝ) := by
    rw [← Real.exp_natCast_mul, mul_one]
  have hrewrite : (Real.exp 1 * Λ₁ / (m : ℝ)) ^ m =
      Λ₁ ^ m / ((m : ℝ) ^ m / Real.exp (m : ℝ)) := by
    rw [div_pow, mul_pow, hexp_m]
    field_simp [hm_pos.ne', (Real.exp_pos (m : ℝ)).ne']
  rw [hrewrite] at hpow
  have hden_pos : 0 < (m : ℝ) ^ m / Real.exp (m : ℝ) := by positivity
  exact (div_le_div_of_nonneg_left (pow_nonneg hΛ m) hden_pos hfact).trans hpow

lemma term_le_quarter_pow_of_ge {Λ₁ : ℝ} (hΛ : 0 ≤ Λ₁) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : 4 * Real.exp 1 * Λ₁ ≤ (m : ℝ)) :
    Λ₁ ^ m / (m.factorial : ℝ) ≤ (1 / 4 : ℝ) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfact : (m : ℝ) ^ m / Real.exp (m : ℝ) ≤ (m.factorial : ℝ) := by
    have h1 := pow_div_factorial_le_exp_self m
    have hfpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfpos] at h1
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hratio : Real.exp 1 * Λ₁ / (m : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hm_pos]
    linarith
  have hpow : (Real.exp 1 * Λ₁ / (m : ℝ)) ^ m ≤ (1 / 4 : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) hratio m
  have hexp_m : (Real.exp 1) ^ m = Real.exp (m : ℝ) := by
    rw [← Real.exp_natCast_mul, mul_one]
  have hrewrite : (Real.exp 1 * Λ₁ / (m : ℝ)) ^ m =
      Λ₁ ^ m / ((m : ℝ) ^ m / Real.exp (m : ℝ)) := by
    rw [div_pow, mul_pow, hexp_m]
    field_simp [hm_pos.ne', (Real.exp_pos (m : ℝ)).ne']
  rw [hrewrite] at hpow
  have hden_pos : 0 < (m : ℝ) ^ m / Real.exp (m : ℝ) := by positivity
  exact (div_le_div_of_nonneg_left (pow_nonneg hΛ m) hden_pos hfact).trans hpow

lemma summable_exp_tail_shift (Λ₁ : ℝ) (K : ℕ) :
    Summable (fun j : ℕ => Λ₁ ^ (K + j) / ((K + j).factorial : ℝ)) := by
  have h := (Hyb.hasSum_exp Λ₁).summable
  have hshift := (summable_nat_add_iff K).mpr h
  simpa [Nat.add_comm] using hshift

/-- **Arbitrary-`‖Δ‖₁` hybridization expansion tail bound.**
    For ANY `Λ₁ ≥ 0` (with NO `Λ₁ ≤ 1/4` barrier):
    1. Whenever `K ≥ ⌈2 e Λ₁⌉₊`, the post-`K` tail satisfies `∑_{j=0}^∞ Λ₁^{K+1+j} / (K+1+j)! ≤ 2^{-K}`
       and `∑_{j=0}^∞ Λ₁^{K+j} / (K+j)! ≤ 2 * 2^{-K}` (for `K ≥ 1`).
    2. Whenever `0 < η < 1` and `K ≥ ⌈2 e Λ₁ + 2 log(2 / η)⌉₊ + 1`, the post-`K` tail is `≤ η / 2`
       and the `k ≥ K` tail is `≤ η`. -/
theorem hyb_expansion_tail_arbitrary_L1 {Λ₁ : ℝ} (hΛ : 0 ≤ Λ₁) :
    (∀ K : ℕ, ⌈2 * Real.exp 1 * Λ₁⌉₊ ≤ K →
      (∑' j : ℕ, Λ₁ ^ (K + 1 + j) / ((K + 1 + j).factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ K) ∧
    (∀ K : ℕ, ⌈4 * Real.exp 1 * Λ₁⌉₊ + 1 ≤ K →
      (∑' j : ℕ, Λ₁ ^ (K + j) / ((K + j).factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ K) ∧
    (∀ {η : ℝ}, 0 < η → η < 1 → ∀ K : ℕ, quenchTruncOrder Λ₁ η ≤ K →
      (∑' j : ℕ, Λ₁ ^ (K + 1 + j) / ((K + 1 + j).factorial : ℝ)) ≤ η / 2 ∧
      (∑' j : ℕ, Λ₁ ^ (K + j) / ((K + j).factorial : ℝ)) ≤ η) := by
  have hgeom_half : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    norm_num at h
    exact h
  have hgeom_quarter : HasSum (fun j : ℕ => (1 / 4 : ℝ) ^ j) (4 / 3) := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    norm_num at h
    exact h
  have htail1 : ∀ K : ℕ, ⌈2 * Real.exp 1 * Λ₁⌉₊ ≤ K →
      (∑' j : ℕ, Λ₁ ^ (K + 1 + j) / ((K + 1 + j).factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ K := by
    intro K hK
    have hK_real : 2 * Real.exp 1 * Λ₁ ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hK)
    have hmaj : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (K + 1 + j)) ((1 / 2 : ℝ) ^ K) := by
      have h := hgeom_half.mul_left ((1 / 2 : ℝ) ^ (K + 1))
      have heq : (1 / 2 : ℝ) ^ (K + 1) * 2 = (1 / 2 : ℝ) ^ K := by
        rw [pow_succ]; ring
      rw [heq] at h
      exact h.congr_fun fun j => by rw [pow_add]
    have hle : ∀ j : ℕ, Λ₁ ^ (K + 1 + j) / ((K + 1 + j).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1 + j) := by
      intro j
      refine term_le_half_pow_of_ge hΛ (by omega) ?_
      have hcast : (K : ℝ) ≤ ((K + 1 + j : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    exact (summable_exp_tail_shift Λ₁ (K + 1)).tsum_le_tsum hle hmaj.summable |>.trans_eq hmaj.tsum_eq
  have htail2 : ∀ K : ℕ, ⌈4 * Real.exp 1 * Λ₁⌉₊ + 1 ≤ K →
      (∑' j : ℕ, Λ₁ ^ (K + j) / ((K + j).factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ K := by
    intro K hK
    have hK_real : 4 * Real.exp 1 * Λ₁ ≤ (K : ℝ) := by
      have h1 : 4 * Real.exp 1 * Λ₁ ≤ (⌈4 * Real.exp 1 * Λ₁⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 * Real.exp 1 * Λ₁⌉₊ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hmaj : HasSum (fun j : ℕ => (1 / 4 : ℝ) ^ (K + j)) ((1 / 4 : ℝ) ^ K * (4 / 3)) := by
      have h := hgeom_quarter.mul_left ((1 / 4 : ℝ) ^ K)
      exact h.congr_fun fun j => by rw [pow_add]
    have hle : ∀ j : ℕ, Λ₁ ^ (K + j) / ((K + j).factorial : ℝ) ≤ (1 / 4 : ℝ) ^ (K + j) := by
      intro j
      refine term_le_quarter_pow_of_ge hΛ (by omega) ?_
      have hcast : (K : ℝ) ≤ ((K + j : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hsum_le : (∑' j : ℕ, Λ₁ ^ (K + j) / ((K + j).factorial : ℝ)) ≤ (1 / 4 : ℝ) ^ K * (4 / 3) :=
      (summable_exp_tail_shift Λ₁ K).tsum_le_tsum hle hmaj.summable |>.trans_eq hmaj.tsum_eq
    have hK1 : 1 ≤ K := by omega
    have hq_le : (1 / 4 : ℝ) ^ K * (4 / 3) ≤ (1 / 2 : ℝ) ^ K := by
      have hsplit : (1 / 4 : ℝ) ^ K = (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K := by
        rw [← mul_pow]; norm_num
      have hhalfK : (1 / 2 : ℝ) ^ K ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hK1
          _ = 1 / 2 := pow_one _
      rw [hsplit, mul_assoc]
      have hprod : (1 / 2 : ℝ) ^ K * (4 / 3) ≤ 1 := by linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
    exact hsum_le.trans hq_le
  refine ⟨htail1, htail2, ?_⟩
  intro η hη0 hη1 K hK
  have hlog_pos : 0 < Real.log (2 / η) := Real.log_pos (by rw [one_lt_div hη0]; linarith)
  have hK_ge_sum : 2 * Real.exp 1 * Λ₁ + 2 * Real.log (2 / η) + 1 ≤ (K : ℝ) := by
    have h1 : 2 * Real.exp 1 * Λ₁ + 2 * Real.log (2 / η) ≤
        (⌈2 * Real.exp 1 * Λ₁ + 2 * Real.log (2 / η)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (quenchTruncOrder Λ₁ η : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
    simp only [quenchTruncOrder, Nat.cast_add, Nat.cast_one] at h2
    linarith
  have hK_ge_2e : ⌈2 * Real.exp 1 * Λ₁⌉₊ ≤ K := by
    apply Nat.ceil_le.mpr
    linarith
  have hhalfK_le : (1 / 2 : ℝ) ^ K ≤ η / 2 := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
    have hK_log : Real.log (2 / η) ≤ (K : ℝ) * Real.log 2 := by
      have hK_ge_2log : 2 * Real.log (2 / η) ≤ (K : ℝ) := by
        have : 0 ≤ 2 * Real.exp 1 * Λ₁ := by positivity
        linarith
      nlinarith
    have hexp : 2 / η ≤ (2 : ℝ) ^ K := by
      have h1 : Real.exp (Real.log (2 / η)) ≤ Real.exp ((K : ℝ) * Real.log 2) :=
        Real.exp_le_exp.mpr hK_log
      rw [Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (by positivity)] at h1
      exact h1
    rw [_root_.one_div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ K)]
    have h2 : 2 ≤ (2 : ℝ) ^ K * η := by
      rw [div_le_iff₀ hη0] at hexp
      linarith
    linarith
  have hb1 : (∑' j : ℕ, Λ₁ ^ (K + 1 + j) / ((K + 1 + j).factorial : ℝ)) ≤ η / 2 :=
    (htail1 K hK_ge_2e).trans hhalfK_le
  have hb2 : (∑' j : ℕ, Λ₁ ^ (K + j) / ((K + j).factorial : ℝ)) ≤ η := by
    have hK1 : 1 ≤ K := by
      have : 1 ≤ quenchTruncOrder Λ₁ η := by unfold quenchTruncOrder; omega
      omega
    have hsplit : (∑' j : ℕ, Λ₁ ^ (K + j) / ((K + j).factorial : ℝ)) =
        Λ₁ ^ K / (K.factorial : ℝ) +
          (∑' j : ℕ, Λ₁ ^ (K + 1 + j) / ((K + 1 + j).factorial : ℝ)) := by
      have hs := (summable_exp_tail_shift Λ₁ K).tsum_eq_zero_add
      simpa [Nat.add_assoc, Nat.add_comm 1] using hs
    rw [hsplit]
    have htermK : Λ₁ ^ K / (K.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ K :=
      term_le_half_pow_of_ge hΛ hK1 (by linarith)
    linarith
  exact ⟨hb1, hb2⟩

/-- **Pure real-time Keldysh (`β = 0`) hybridization truncation error for ARBITRARY `Λ₁ ≥ 0`.**
    On the Keldysh contour `keldyshContour t`, `Z₀ = Tr(e^{-0·H}) = d_imp` and the physical
    Keldysh partition function is identically `1` (zero denominator division). Hence for ANY
    integrable hybridization kernel `Δ` with `‖Δ‖₁ ≤ Λ₁` (no `Λ₁ ≤ 1/4` barrier!) and ANY
    `K ≥ quenchTruncOrder Λ₁ η`, truncating `Hyb.hyb` at order `K` incurs error at most
    `2^{-K} ≤ η / 2`. -/
theorem keldysh_hyb_trunc_error_arbitrary_L1 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (t : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {Δ : ℝ × ℝ → ℂ} (hΔ : Integrable Δ (μ.prod μ))
    {X : List (Hyb.Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)
    {Λ₁ η : ℝ} (hKA : Hyb.knorm μ Δ ≤ Λ₁) (hη0 : 0 < η) (hη1 : η < 1)
    {K : ℕ} (hK : quenchTruncOrder Λ₁ η ≤ K) :
    (heat H ((keldyshContour t).β : ℂ)).trace = (Fintype.card n : ℂ) ∧
    ‖Hyb.hyb (keldyshContour t) μ H d Δ X / (Fintype.card n : ℂ) -
      hybTrunc (keldyshContour t) μ H d Δ X K / (Fintype.card n : ℂ)‖ ≤ (1 / 2 : ℝ) ^ K ∧
    ‖Hyb.hyb (keldyshContour t) μ H d Δ X / (Fintype.card n : ℂ) -
      hybTrunc (keldyshContour t) μ H d Δ X K / (Fintype.card n : ℂ)‖ ≤ η / 2 := by
  have hΛ : 0 ≤ Λ₁ := (Hyb.knorm_nonneg μ Δ).trans hKA
  have hZ0 : (heat H ((keldyshContour t).β : ℂ)).trace = (Fintype.card n : ℂ) := by
    simp [keldyshContour, heat_zero, Matrix.trace_one]
  have hZ0_re : (heat H ((keldyshContour t).β : ℂ)).trace.re = (Fintype.card n : ℝ) := by
    rw [hZ0]; simp
  have hd_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hsum : Summable (Hyb.term (keldyshContour t) μ H d Δ X) :=
    Hyb.summable_term (keldyshContour t) μ hH hd hΔ hX
  have hdiff : Hyb.hyb (keldyshContour t) μ H d Δ X - hybTrunc (keldyshContour t) μ H d Δ X K =
      ∑' j : ℕ, Hyb.term (keldyshContour t) μ H d Δ X (j + (K + 1)) := by
    have hsplit := hsum.sum_add_tsum_nat_add (K + 1)
    unfold Hyb.hyb hybTrunc
    exact sub_eq_of_eq_add' hsplit.symm
  have hmaj_sum : Summable (fun j : ℕ =>
      (Fintype.card n : ℝ) * (Λ₁ ^ (K + 1 + j) / ((K + 1 + j).factorial : ℝ))) :=
    (summable_exp_tail_shift Λ₁ (K + 1)).mul_left _
  have hnorm_diff : ‖Hyb.hyb (keldyshContour t) μ H d Δ X -
      hybTrunc (keldyshContour t) μ H d Δ X K‖ ≤
      (Fintype.card n : ℝ) * ∑' j : ℕ, Λ₁ ^ (K + 1 + j) / ((K + 1 + j).factorial : ℝ) := by
    rw [hdiff, ← tsum_mul_left]
    refine tsum_of_norm_bounded hmaj_sum.hasSum fun j => ?_
    have h1 := Hyb.norm_term_le (keldyshContour t) μ hH hd hΔ hX (j + (K + 1))
    rw [hZ0_re] at h1
    have hcomm : j + (K + 1) = K + 1 + j := Nat.add_comm j (K + 1)
    have hpow : Hyb.knorm μ Δ ^ (j + (K + 1)) ≤ Λ₁ ^ (K + 1 + j) := by
      rw [hcomm]
      exact pow_le_pow_left₀ (Hyb.knorm_nonneg μ Δ) hKA _
    have hfact_eq : ((j + (K + 1)).factorial : ℝ) = ((K + 1 + j).factorial : ℝ) := by
      rw [hcomm]
    rw [hfact_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by positivity)) hd_pos.le)
  have hdiv_bound :
      ‖Hyb.hyb (keldyshContour t) μ H d Δ X / (Fintype.card n : ℂ) -
        hybTrunc (keldyshContour t) μ H d Δ X K / (Fintype.card n : ℂ)‖ ≤
        ∑' j : ℕ, Λ₁ ^ (K + 1 + j) / ((K + 1 + j).factorial : ℝ) := by
    rw [← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ hd_pos]
    linarith
  have hlog_pos : 0 < Real.log (2 / η) := Real.log_pos (by rw [one_lt_div hη0]; linarith)
  have hK_ge_2e : ⌈2 * Real.exp 1 * Λ₁⌉₊ ≤ K := by
    apply Nat.ceil_le.mpr
    have h1 : 2 * Real.exp 1 * Λ₁ + 2 * Real.log (2 / η) ≤
        (⌈2 * Real.exp 1 * Λ₁ + 2 * Real.log (2 / η)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (quenchTruncOrder Λ₁ η : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
    simp only [quenchTruncOrder, Nat.cast_add, Nat.cast_one] at h2
    linarith
  obtain ⟨ht1, _, ht3⟩ := hyb_expansion_tail_arbitrary_L1 hΛ
  exact ⟨hZ0, hdiv_bound.trans (ht1 K hK_ge_2e), hdiv_bound.trans (ht3 hη0 hη1 K hK).1⟩

/-- Grid resolution for arbitrary `A = B_Δ * L_C^2 ≥ 0`:
    `N_g = ⌈40 * (1 + A^2) * (1 + L_lip * L_C) * exp A / η⌉₊`. -/
def quenchGridSize (A L_lip L_C η : ℝ) : ℕ :=
  ⌈40 * (1 + A ^ 2) * (1 + L_lip * L_C) * Real.exp A / η⌉₊

/-- **Arbitrary-`A` grid Riemann-sum error bound (`≤ η / 2`).**
    Generalizes `dmft_grid_riemann_error_le` from `A ≤ 1/4` to ANY `A = B_Δ * L_C^2 ≥ 0`. -/
theorem quench_grid_riemann_error_arbitrary_L1 (K N_g : ℕ) {L_C L_lip B_Δ η : ℝ}
    (hL : 0 < L_C) (hLip : 0 ≤ L_lip) (hB : 0 ≤ B_Δ) (hη0 : 0 < η)
    (hN_ge : quenchGridSize (B_Δ * L_C ^ 2) L_lip L_C η ≤ N_g) (a₁ a₂ : Fin N_g)
    (f : (k : ℕ) → (Fin (2 * k) → ℝ) → ℂ)
    (hf_int : ∀ k ≤ K, IntegrableOn (f k) (gridCube k L_C) volume)
    (hf_bnd : ∀ k ≤ K, ∀ x ∈ gridCube k L_C, ‖f k x‖ ≤ B_Δ ^ k)
    (hf_lip : ∀ k ≤ K, ∀ α : Fin (2 * k) → Fin N_g, ¬ IsCoincident a₁ a₂ α →
      ∀ x ∈ gridBox k L_C N_g α,
        ‖f k x - f k (gridBoxCenter k L_C N_g α)‖ ≤
          (2 * L_lip * B_Δ ^ k) * ∑ i : Fin (2 * k), |x i - gridBoxCenter k L_C N_g α i|) :
    ‖(∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * ∫ x in gridCube k L_C, f k x)) -
      (∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (f k)))‖ ≤
      η / 2 := by
  set A : ℝ := B_Δ * L_C ^ 2
  have hA0 : 0 ≤ A := by positivity
  have hNreal : 40 * (1 + A ^ 2) * (1 + L_lip * L_C) * Real.exp A / η ≤ (N_g : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN_ge)
  have hNpos : (0 : ℝ) < (N_g : ℝ) := lt_of_lt_of_le (by positivity) hNreal
  have hN : 0 < N_g := by exact_mod_cast hNpos
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (K + 1),
      ‖(k.factorial : ℂ)⁻¹ * (∫ x in gridCube k L_C, f k x) -
        (k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (f k)‖ ≤
      (2 * ((2 * (k : ℝ) + 2) ^ 2 * A ^ k / (k.factorial : ℝ)) +
        4 * L_lip * L_C * ((k : ℝ) * A ^ k / (k.factorial : ℝ))) / (N_g : ℝ) := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    have herr := grid_order_k_riemann_error_le k N_g hN hL (pow_nonneg hB k)
      (by positivity : 0 ≤ 2 * L_lip * B_Δ ^ k) a₁ a₂ (f k)
      (hf_int k hkK) (hf_bnd k hkK) (hf_lip k hkK)
    have hpow : B_Δ ^ k * L_C ^ (2 * k) = A ^ k := by
      rw [pow_mul, ← mul_pow]
    calc (k.factorial : ℝ)⁻¹ * ‖(∫ x in gridCube k L_C, f k x) - gridRiemannSum k L_C N_g (f k)‖
        ≤ (k.factorial : ℝ)⁻¹ *
            ((2 * (2 * (k : ℝ) + 2) ^ 2 * B_Δ ^ k + 2 * (k : ℝ) * (2 * L_lip * B_Δ ^ k) * L_C) *
              L_C ^ (2 * k) / (N_g : ℝ)) := by gcongr
      _ = (2 * ((2 * (k : ℝ) + 2) ^ 2 * (B_Δ ^ k * L_C ^ (2 * k)) / (k.factorial : ℝ)) +
            4 * L_lip * L_C * ((k : ℝ) * (B_Δ ^ k * L_C ^ (2 * k)) / (k.factorial : ℝ))) /
            (N_g : ℝ) := by ring
      _ = _ := by rw [hpow]
  have hcoinc_sum :
      ∑ k ∈ Finset.range (K + 1), (2 * (k : ℝ) + 2) ^ 2 * A ^ k / (k.factorial : ℝ) ≤
        10 * (1 + A ^ 2) * Real.exp A := by
    have hsplit : ∀ k : ℕ, (2 * (k : ℝ) + 2) ^ 2 * A ^ k / (k.factorial : ℝ) =
        4 * (((k : ℝ) ^ 2) * A ^ k / (k.factorial : ℝ)) +
        8 * ((k : ℝ) * A ^ k / (k.factorial : ℝ)) +
        4 * (A ^ k / (k.factorial : ℝ)) := fun k => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : ∑ k ∈ Finset.range (K + 1), A ^ k / (k.factorial : ℝ) ≤ Real.exp A :=
      sum_le_hasSum _ (fun k _ => by positivity) (Hyb.hasSum_exp A)
    have h1 := sum_k_mul_pow_div_factorial_le hA0 K
    have h2 := sum_k_sq_mul_pow_div_factorial_le hA0 K
    have hA_sq : 12 * A ≤ 6 + 6 * A ^ 2 := by nlinarith [sq_nonneg (A - 1)]
    nlinarith [Real.exp_pos A]
  have hlin_sum :
      ∑ k ∈ Finset.range (K + 1), (k : ℝ) * A ^ k / (k.factorial : ℝ) ≤
        (1 + A ^ 2) * Real.exp A := by
    have h1 := sum_k_mul_pow_div_factorial_le hA0 K
    have hA_le : A ≤ 1 + A ^ 2 := by nlinarith [sq_nonneg (A - 1)]
    nlinarith [Real.exp_pos A]
  calc ‖∑ k ∈ Finset.range (K + 1),
          ((k.factorial : ℂ)⁻¹ * (∫ x in gridCube k L_C, f k x) -
            (k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (f k))‖
      ≤ ∑ k ∈ Finset.range (K + 1),
          ‖(k.factorial : ℂ)⁻¹ * (∫ x in gridCube k L_C, f k x) -
            (k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (f k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (K + 1),
          (2 * ((2 * (k : ℝ) + 2) ^ 2 * A ^ k / (k.factorial : ℝ)) +
            4 * L_lip * L_C * ((k : ℝ) * A ^ k / (k.factorial : ℝ))) / (N_g : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (2 * (∑ k ∈ Finset.range (K + 1), (2 * (k : ℝ) + 2) ^ 2 * A ^ k / (k.factorial : ℝ)) +
          4 * L_lip * L_C * (∑ k ∈ Finset.range (K + 1), (k : ℝ) * A ^ k / (k.factorial : ℝ))) /
          (N_g : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * (10 * (1 + A ^ 2) * Real.exp A) +
          4 * L_lip * L_C * ((1 + A ^ 2) * Real.exp A)) / (N_g : ℝ) := by
        gcongr
    _ ≤ (20 * (1 + A ^ 2) * (1 + L_lip * L_C) * Real.exp A) / (N_g : ℝ) := by
        gcongr
        have : 0 ≤ (1 + A ^ 2) * Real.exp A := by positivity
        nlinarith [mul_nonneg hLip hL.le]
    _ ≤ η / 2 := by
        rw [div_le_iff₀ hNpos]
        rw [div_le_iff₀ hη0] at hNreal
        linarith

/-- **End-to-end Keldysh (`β = 0`) truncated + grid solver error bound (`≤ η`) for ARBITRARY `t > 0`,
    `B_Δ ≥ 0` (NO `q ≤ 1/4` barrier!).** -/
theorem keldysh_hyb_grid_total_error_arbitrary_L1
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {t L_lip B_Δ η : ℝ} (ht : 0 < t) (hLip : 0 ≤ L_lip) (hB : 0 ≤ B_Δ)
    (hη0 : 0 < η) (hη1 : η < 1)
    {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {Δ : ℝ × ℝ → ℂ}
    (hΔ_int : Integrable Δ (((volume : Measure ℝ).restrict (Set.Ico 0 (2 * t))).prod
        ((volume : Measure ℝ).restrict (Set.Ico 0 (2 * t)))))
    (hΔ_bnd : ∀ u, u.1 ∈ Set.Ico 0 (2 * t) → u.2 ∈ Set.Ico 0 (2 * t) → ‖Δ u‖ ≤ B_Δ)
    {X : List (Hyb.Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)
    {K N_g : ℕ}
    (hK : quenchTruncOrder (B_Δ * (2 * t) ^ 2) η ≤ K)
    (hN_ge : quenchGridSize (B_Δ * (2 * t) ^ 2) L_lip (2 * t) η ≤ N_g)
    (a₁ a₂ : Fin N_g)
    (hN_lip : ∀ k ≤ K, ∀ α : Fin (2 * k) → Fin N_g, ¬ IsCoincident a₁ a₂ α →
      ∀ x ∈ gridBox k (2 * t) N_g α,
        ‖((∏ j : Fin k, Δ (unpairCoords k x j)) *
              Hyb.ctr (keldyshContour t) H (X ++ Hyb.pairs d (unpairCoords k x)) /
              (Fintype.card n : ℂ)) -
            ((∏ j : Fin k, Δ (unpairCoords k (gridBoxCenter k (2 * t) N_g α) j)) *
              Hyb.ctr (keldyshContour t) H (X ++ Hyb.pairs d (unpairCoords k (gridBoxCenter k (2 * t) N_g α))) /
              (Fintype.card n : ℂ))‖ ≤
          (2 * L_lip * B_Δ ^ k) * ∑ i : Fin (2 * k), |x i - gridBoxCenter k (2 * t) N_g α i|) :
    let μ := (volume : Measure ℝ).restrict (Set.Ico 0 (2 * t))
    let fN : (k : ℕ) → (Fin (2 * k) → ℝ) → ℂ := fun k x =>
      (∏ j : Fin k, Δ (unpairCoords k x j)) *
        Hyb.ctr (keldyshContour t) H (X ++ Hyb.pairs d (unpairCoords k x)) / (Fintype.card n : ℂ)
    let NKd := ∑ k ∈ Finset.range (K + 1),
      ((k.factorial : ℂ)⁻¹ * gridRiemannSum k (2 * t) N_g (fN k))
    ‖Hyb.hyb (keldyshContour t) μ H d Δ X / (Fintype.card n : ℂ) - NKd‖ ≤ η := by
  intro μ fN NKd
  have h2t : 0 < 2 * t := by positivity
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have hZ0_re : (heat H ((keldyshContour t).β : ℂ)).trace.re = (Fintype.card n : ℝ) := by
    simp [keldyshContour, heat_zero, Matrix.trace_one]
  have hd_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hKnorm : Hyb.knorm μ Δ ≤ B_Δ * (2 * t) ^ 2 := by
    unfold Hyb.knorm
    have hae : ∀ᵐ u ∂(μ.prod μ), ‖Δ u‖ ≤ B_Δ := by
      rw [show μ.prod μ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
            (Set.Ico 0 (2 * t) ×ˢ Set.Ico 0 (2 * t)) from Measure.prod_restrict _ _,
          ae_restrict_iff' (measurableSet_Ico.prod measurableSet_Ico)]
      exact Filter.Eventually.of_forall fun u hu => hΔ_bnd u hu.1 hu.2
    have h1 : ∫ u, ‖Δ u‖ ∂(μ.prod μ) ≤ ∫ _u, B_Δ ∂(μ.prod μ) :=
      integral_mono_ae hΔ_int.norm (integrable_const B_Δ) hae
    rw [integral_const] at h1
    have hvol : Measure.real (μ.prod μ) Set.univ = (2 * t) ^ 2 := by
      rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
        ← ENNReal.ofReal_mul h2t.le, ENNReal.toReal_ofReal (mul_nonneg h2t.le h2t.le), sq]
    rw [hvol, smul_eq_mul] at h1
    linarith
  have htrunc := (keldysh_hyb_trunc_error_arbitrary_L1 t μ hH hd hΔ_int hX hKnorm hη0 hη1 hK).2.2
  have hterm_bridge : ∀ k : ℕ,
      IntegrableOn (fN k) (gridCube k (2 * t)) volume ∧
      Hyb.term (keldyshContour t) μ H d Δ X k / (Fintype.card n : ℂ) =
        (k.factorial : ℂ)⁻¹ * ∫ x in gridCube k (2 * t), fN k x := by
    intro k
    have hmp := measurePreserving_pairMeasEquiv k (2 * t)
    have hint_pm : Integrable (fun p => (∏ j : Fin k, Δ (p j)) *
        Hyb.ctr (keldyshContour t) H (X ++ Hyb.pairs d p) / (Fintype.card n : ℂ)) (Hyb.pm μ k) :=
      (Hyb.integrable_term (keldyshContour t) μ hH hd hΔ_int hX k).div_const _
    have hcomp : fN k ∘ pairMeasEquiv k =
        fun p => (∏ j : Fin k, Δ (p j)) *
          Hyb.ctr (keldyshContour t) H (X ++ Hyb.pairs d p) / (Fintype.card n : ℂ) := by
      ext p
      simp only [Function.comp_apply, fN]
      rw [show unpairCoords k (pairMeasEquiv k p) = p from (pairMeasEquiv k).left_inv p]
    have hint_cube : IntegrableOn (fN k) (gridCube k (2 * t)) volume := by
      unfold IntegrableOn
      rw [← hmp.integrable_comp_emb (pairMeasEquiv k).measurableEmbedding, hcomp]
      exact hint_pm
    refine ⟨hint_cube, ?_⟩
    have hint_eq := hmp.integral_comp (pairMeasEquiv k).measurableEmbedding (fN k)
    have hint_eq' : ∫ p, ((∏ j : Fin k, Δ (p j)) *
        Hyb.ctr (keldyshContour t) H (X ++ Hyb.pairs d p) / (Fintype.card n : ℂ)) ∂Hyb.pm μ k =
        ∫ x in gridCube k (2 * t), fN k x := by
      have hfun : (fun p : Fin k → ℝ × ℝ => (∏ j : Fin k, Δ (p j)) *
          Hyb.ctr (keldyshContour t) H (X ++ Hyb.pairs d p) / (Fintype.card n : ℂ)) =
          fun p => fN k (pairMeasEquiv k p) := by
        funext p
        simp only [fN]
        rw [show unpairCoords k (pairMeasEquiv k p) = p from (pairMeasEquiv k).left_inv p]
      rw [hfun]
      exact hint_eq
    unfold Hyb.term
    rw [mul_div_assoc, ← integral_div, hint_eq']
  have hfN_bnd : ∀ k ≤ K, ∀ x ∈ gridCube k (2 * t), ‖fN k x‖ ≤ B_Δ ^ k := by
    intro k _ x hx
    simp only [fN]
    rw [norm_div, norm_mul, norm_prod, Complex.norm_natCast]
    have hprod : (∏ j : Fin k, ‖Δ (unpairCoords k x j)‖) ≤ B_Δ ^ k := by
      calc ∏ j : Fin k, ‖Δ (unpairCoords k x j)‖
          ≤ ∏ _j : Fin k, B_Δ := by
            gcongr with j _
            exact hΔ_bnd _ (hx ⟨2 * j.1, by omega⟩ (Set.mem_univ _))
              (hx ⟨2 * j.1 + 1, by omega⟩ (Set.mem_univ _))
        _ = B_Δ ^ k := by simp
    have hctr := Hyb.norm_ctr_pairs_le (keldyshContour t) hH hd hX (unpairCoords k x)
    rw [hZ0_re] at hctr
    rw [div_le_iff₀ hd_pos]
    exact mul_le_mul hprod hctr (norm_nonneg _) (pow_nonneg hB k)
  have hgrid := quench_grid_riemann_error_arbitrary_L1 K N_g h2t hLip hB hη0 hN_ge a₁ a₂ fN
    (fun k _ => (hterm_bridge k).1) hfN_bnd hN_lip
  have hNK_eq : (∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * ∫ x in gridCube k (2 * t), fN k x)) =
      hybTrunc (keldyshContour t) μ H d Δ X K / (Fintype.card n : ℂ) := by
    unfold hybTrunc
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ((hterm_bridge k).2).symm
  rw [hNK_eq] at hgrid
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Hyb.hyb (keldyshContour t) μ H d Δ X / (Fintype.card n : ℂ))
    (hybTrunc (keldyshContour t) μ H d Δ X K / (Fintype.card n : ℂ))
    NKd
  linarith

end ArbitraryL1Truncation

/-! ### Global Bielecki-DMFT Convergence (`β = 0`, ALL `t > 0, t_* > 0, n_s ≥ 1`) -/

section GlobalBieleckiConvergence

/-- Number of global Bielecki-DMFT iterations `R = ⌈(α t^2 + log(4 B₀ / δ)) / log 2⌉₊`. -/
def quenchIterCount (α t B₀ δ : ℝ) : ℕ :=
  ⌈(α * t ^ 2 + Real.log (4 * B₀ / δ)) / Real.log 2⌉₊

lemma boundedOnInterval_zero {E : Type*} [NormedAddCommGroup E] (t : ℝ) :
    BoundedOnInterval t (fun _ : ℝ => (0 : E)) :=
  ⟨0, fun _ _ => by simp⟩

lemma boundedOnInterval_add {E : Type*} [NormedAddCommGroup E] {t : ℝ} {f g : ℝ → E}
    (hf : BoundedOnInterval t f) (hg : BoundedOnInterval t g) :
    BoundedOnInterval t (fun s => f s + g s) := by
  obtain ⟨Bf, hBf⟩ := hf
  obtain ⟨Bg, hBg⟩ := hg
  exact ⟨Bf + Bg, fun s hs => (norm_add_le _ _).trans (add_le_add (hBf s hs) (hBg s hs))⟩

lemma boundedOnInterval_neg {E : Type*} [NormedAddCommGroup E] {t : ℝ} {f : ℝ → E}
    (hf : BoundedOnInterval t f) : BoundedOnInterval t (fun s => -f s) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun s hs => by simpa using hB s hs⟩

lemma supNormOn_nonneg {E : Type*} [NormedAddCommGroup E] {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → E} (hb : BoundedOnInterval t f) : 0 ≤ supNormOn t f := by
  obtain ⟨B, hB⟩ := hb
  have hbdd : BddAbove ((fun T => ‖f T‖) '' Set.Icc 0 t) :=
    ⟨B, by rintro _ ⟨T, hT, rfl⟩; exact hB T hT⟩
  exact le_trans (norm_nonneg (f 0)) (le_csSup hbdd ⟨0, ⟨le_rfl, ht⟩, rfl⟩)

lemma le_supNormOn {E : Type*} [NormedAddCommGroup E] {t T : ℝ} (hT : T ∈ Set.Icc 0 t)
    {f : ℝ → E} (hb : BoundedOnInterval t f) : ‖f T‖ ≤ supNormOn t f := by
  obtain ⟨B, hB⟩ := hb
  have hbdd : BddAbove ((fun s => ‖f s‖) '' Set.Icc 0 t) :=
    ⟨B, by rintro _ ⟨s, hs, rfl⟩; exact hB s hs⟩
  exact le_csSup hbdd ⟨T, hT, rfl⟩

lemma supNormOn_le_of_forall {E : Type*} [NormedAddCommGroup E] {t M : ℝ} (ht : 0 ≤ t)
    {f : ℝ → E} (hM : ∀ T ∈ Set.Icc 0 t, ‖f T‖ ≤ M) : supNormOn t f ≤ M := by
  have hne : ((fun T => ‖f T‖) '' Set.Icc 0 t).Nonempty := ⟨‖f 0‖, 0, ⟨le_rfl, ht⟩, rfl⟩
  apply csSup_le hne
  rintro _ ⟨T, hT, rfl⟩
  exact hM T hT

lemma supNormOn_neg {E : Type*} [NormedAddCommGroup E] (t : ℝ) (f : ℝ → E) :
    supNormOn t (fun s => -f s) = supNormOn t f := by
  simp only [supNormOn, norm_neg]

lemma gaussBieleckiNorm_add_le {E : Type*} [NormedAddCommGroup E]
    {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) {f g : ℝ → E}
    (hf : BoundedOnInterval t f) (hg : BoundedOnInterval t g) :
    gaussBieleckiNorm α t (fun s => f s + g s) ≤
      gaussBieleckiNorm α t f + gaussBieleckiNorm α t g := by
  have hne : ((fun T => Real.exp (-α * T ^ 2) * ‖f T + g T‖) '' Set.Icc 0 t).Nonempty :=
    ⟨_, 0, ⟨le_rfl, ht⟩, rfl⟩
  apply csSup_le hne
  rintro _ ⟨T, hT, rfl⟩
  have h1 := le_gaussBieleckiNorm hα hT hf
  have h2 := le_gaussBieleckiNorm hα hT hg
  have htri := norm_add_le (f T) (g T)
  have hexp_pos := (Real.exp_pos (-α * T ^ 2)).le
  calc Real.exp (-α * T ^ 2) * ‖f T + g T‖
      ≤ Real.exp (-α * T ^ 2) * (‖f T‖ + ‖g T‖) := mul_le_mul_of_nonneg_left htri hexp_pos
    _ = Real.exp (-α * T ^ 2) * ‖f T‖ + Real.exp (-α * T ^ 2) * ‖g T‖ := by ring
    _ ≤ gaussBieleckiNorm α t f + gaussBieleckiNorm α t g := add_le_add h1 h2

lemma gaussBieleckiNorm_zero_sub {E : Type*} [NormedAddCommGroup E] (α t : ℝ) (f : ℝ → E) :
    gaussBieleckiNorm α t (fun s => 0 - f s) = gaussBieleckiNorm α t f := by
  simp only [gaussBieleckiNorm, zero_sub, norm_neg]

/-- **Unconditional Global Bielecki-DMFT Convergence (`β = 0`, NO `q ≤ 1/4` barrier).**
    For ANY `t > 0`, ANY hopping scale `t_* > 0`, ANY `n_s ≥ 1`, and ANY complete normed space `E`,
    with `C = 8 n_s t_*^2` and Bielecki weight `α = 2 C = 16 n_s t_*^2`:
    1. Every causal Volterra-Lipschitz DMFT map `Φ` with `supNormOn t (Φ 0) ≤ B₀` (`B₀ > 0`)
       admits a global fixed point `Δ⋆` on `[0, t]`, unique among bounded functions on `[0, t]`.
    2. Starting from `Δ̃^{(0)} = 0` with per-step unweighted solver error `η ≤ (δ / 4) exp(-α t^2)`
       for `R ≥ quenchIterCount α t B₀ δ` iterations, the unweighted sup-norm error on `[0, t]`
       satisfies `supNormOn t (Δ̃^{(R)} - Δ⋆) ≤ δ`. -/
theorem dmft_global_quench_converges {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (Φ : (ℝ → E) → (ℝ → E)) {n_s tStar t B₀ δ η : ℝ}
    (hns : 1 ≤ n_s) (htStar : 0 < tStar) (ht : 0 < t)
    (hB₀ : 0 < B₀) (hδ0 : 0 < δ)
    (hη0 : 0 ≤ η) (hη : η ≤ (δ / 4) * Real.exp (-(16 * n_s * tStar ^ 2) * t ^ 2))
    (hpres : ∀ Δ, BoundedOnInterval t Δ → BoundedOnInterval t (Φ Δ))
    (hΦ0 : supNormOn t (Φ (fun _ => 0)) ≤ B₀)
    (hlip : ∀ Δ₁ Δ₂, BoundedOnInterval t Δ₁ → BoundedOnInterval t Δ₂ →
      ∀ T ∈ Set.Icc 0 t,
        ‖Φ Δ₁ T - Φ Δ₂ T‖ ≤
          (8 * n_s * tStar ^ 2) * ∫ u in (0 : ℝ)..T, u * supNormOn u (fun s => Δ₁ s - Δ₂ s))
    {Δt : ℕ → ℝ → E} {R : ℕ}
    (hR : quenchIterCount (16 * n_s * tStar ^ 2) t B₀ δ ≤ R)
    (h0 : Δt 0 = fun _ => 0)
    (hb_approx : ∀ r ≤ R, BoundedOnInterval t (Δt r))
    (hstep_err : ∀ r < R, supNormOn t (fun s => Δt (r + 1) s - Φ (Δt r) s) ≤ η) :
    ∃ Δs : ℝ → E,
      BoundedOnInterval t Δs ∧
      (∀ T ∈ Set.Icc 0 t, Φ Δs T = Δs T) ∧
      (∀ Δ' : ℝ → E, BoundedOnInterval t Δ' → (∀ T ∈ Set.Icc 0 t, Φ Δ' T = Δ' T) →
        ∀ T ∈ Set.Icc 0 t, Δ' T = Δs T) ∧
      supNormOn t (fun T => Δt R T - Δs T) ≤ δ := by
  set C : ℝ := 8 * n_s * tStar ^ 2
  set α : ℝ := 2 * C
  have hC : 0 < C := by positivity
  have hα_eq : α = 16 * n_s * tStar ^ 2 := by simp only [α, C]; ring
  have hα : 0 < α := by positivity
  -- Exact iterates `u k = Φ^[k] 0`
  let u : ℕ → ℝ → E := fun k => Φ^[k] (fun _ => 0)
  have hu_bdd : ∀ k : ℕ, BoundedOnInterval t (u k) := by
    intro k
    induction k with
    | zero => exact boundedOnInterval_zero t
    | succ k ih =>
      show BoundedOnInterval t (Φ^[k + 1] (fun _ => 0))
      rw [Function.iterate_succ_apply']
      exact hpres _ ih
  -- Step difference `supNormOn t (u (k+1) - u k) ≤ exp(α t^2) * (1/2)^k * B₀`
  have hstep_exact : ∀ k : ℕ,
      supNormOn t (fun T => u (k + 1) T - u k T) ≤
        Real.exp (α * t ^ 2) * (1 / 2 : ℝ) ^ k * B₀ := by
    intro k
    have h1 := gaussBielecki_iterated_unweighted_bound Φ hC ht hpres hlip
      (hpres _ (boundedOnInterval_zero t)) (boundedOnInterval_zero t) k
    have hrewrite : ∀ T, u (k + 1) T - u k T =
        Φ^[k] (Φ (fun _ => 0)) T - Φ^[k] (fun _ => 0) T := fun T => by
      simp only [u, Function.iterate_succ_apply]
    simp_rw [hrewrite]
    have h0sub : supNormOn t (fun T => Φ (fun _ => 0) T - 0) ≤ B₀ := by
      simpa only [sub_zero] using hΦ0
    have h2 : Real.exp (2 * C * t ^ 2) * (1 / 2 : ℝ) ^ k *
        supNormOn t (fun T => Φ (fun _ => 0) T - 0) ≤
        Real.exp (α * t ^ 2) * (1 / 2 : ℝ) ^ k * B₀ := by
      rw [show 2 * C = α from rfl]
      gcongr
    exact h1.trans h2
  -- Pointwise Cauchy sequence on `[0, t]` via geometric step bound
  set M_step : ℝ := Real.exp (α * t ^ 2) * B₀
  have hM_step_pos : 0 < M_step := by positivity
  have hcauchy_pt : ∀ T ∈ Set.Icc 0 t, CauchySeq (fun k => u k T) := by
    intro T hT
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) M_step (by norm_num) fun k => ?_
    rw [dist_eq_norm, norm_sub_rev]
    have hle := le_supNormOn hT (boundedOnInterval_sub (hu_bdd (k + 1)) (hu_bdd k))
    have hs := hstep_exact k
    have hmul : Real.exp (α * t ^ 2) * (1 / 2 : ℝ) ^ k * B₀ = M_step * (1 / 2 : ℝ) ^ k := by
      simp only [M_step]; ring
    linarith
  -- Define pointwise limit `Δ⋆` on `[0, t]` (and `0` outside)
  have hex_lim : ∀ T : ℝ, ∃ y : E, T ∈ Set.Icc 0 t → Tendsto (fun k => u k T) atTop (nhds y) := by
    intro T
    by_cases hT : T ∈ Set.Icc 0 t
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcauchy_pt T hT)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose Δs hΔs_lim using hex_lim
  -- Uniform error `‖u k T - Δs T‖ ≤ 2 * M_step * (1/2)^k` on `[0, t]`
  have htail_bound : ∀ k : ℕ, ∀ T ∈ Set.Icc 0 t,
      ‖u k T - Δs T‖ ≤ 2 * M_step * (1 / 2 : ℝ) ^ k := by
    intro k T hT
    have hlim := hΔs_lim T hT
    have hdiff_lim : Tendsto (fun m => ‖u k T - u m T‖) atTop (nhds ‖u k T - Δs T‖) :=
      (tendsto_const_nhds.sub hlim).norm
    refine le_of_tendsto hdiff_lim ?_
    filter_upwards [Filter.eventually_ge_atTop k] with m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    have htele : ‖u k T - u (k + j) T‖ ≤ ∑ i ∈ Finset.range j, M_step * (1 / 2 : ℝ) ^ (k + i) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep : ‖u (k + j) T - u (k + j + 1) T‖ ≤ M_step * (1 / 2 : ℝ) ^ (k + j) := by
          rw [norm_sub_rev]
          have hle := le_supNormOn hT (boundedOnInterval_sub (hu_bdd (k + j + 1)) (hu_bdd (k + j)))
          have hs := hstep_exact (k + j)
          have hmul : Real.exp (α * t ^ 2) * (1 / 2 : ℝ) ^ (k + j) * B₀ =
              M_step * (1 / 2 : ℝ) ^ (k + j) := by simp only [M_step]; ring
          linarith
        have htri := norm_sub_le_norm_sub_add_norm_sub (u k T) (u (k + j) T) (u (k + j + 1) T)
        rw [← Nat.add_assoc, Finset.sum_range_succ]
        linarith
    have hsum_le : ∑ i ∈ Finset.range j, M_step * (1 / 2 : ℝ) ^ (k + i) ≤
        2 * M_step * (1 / 2 : ℝ) ^ k := by
      have hpull : ∑ i ∈ Finset.range j, M_step * (1 / 2 : ℝ) ^ (k + i) =
          M_step * (1 / 2 : ℝ) ^ k * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add]; ring
      rw [hpull]
      have hgeom : ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i ≤ 2 := by
        have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        norm_num at h
        exact sum_le_hasSum _ (fun i _ => by positivity) h
      calc M_step * (1 / 2 : ℝ) ^ k * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i
          ≤ M_step * (1 / 2 : ℝ) ^ k * 2 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 2 * M_step * (1 / 2 : ℝ) ^ k := by ring
    exact htele.trans hsum_le
  -- `Δs` is bounded on `[0, t]`
  have hΔs_bdd : BoundedOnInterval t Δs := by
    refine ⟨2 * M_step, fun T hT => ?_⟩
    have h0' := htail_bound 0 T hT
    simp only [u, Function.iterate_zero, id_eq, zero_sub, norm_neg, pow_zero, mul_one] at h0'
    exact h0'
  -- `Δs` is a fixed point of `Φ` on `[0, t]`
  have hΔs_fix : ∀ T ∈ Set.Icc 0 t, Φ Δs T = Δs T := by
    intro T hT
    apply eq_of_sub_eq_zero
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    -- For every `k`, `‖Φ Δs T - Δs T‖ ≤ (C * t^2 + 1) * 2 * M_step * (1/2)^k`
    have hvanish : ∀ k : ℕ, ‖Φ Δs T - Δs T‖ ≤
        (C * t ^ 2 + 1) * (2 * M_step * (1 / 2 : ℝ) ^ k) := by
      intro k
      have htri := norm_sub_le_norm_sub_add_norm_sub (Φ Δs T) (u (k + 1) T) (Δs T)
      have h2 : ‖u (k + 1) T - Δs T‖ ≤ 2 * M_step * (1 / 2 : ℝ) ^ k := by
        have h := htail_bound (k + 1) T hT
        have hp : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
        nlinarith
      have h1 : ‖Φ Δs T - u (k + 1) T‖ ≤ C * t ^ 2 * (2 * M_step * (1 / 2 : ℝ) ^ k) := by
        have hu1 : u (k + 1) T = Φ (u k) T := by
          show (Φ^[k + 1] (fun _ => 0)) T = Φ (Φ^[k] (fun _ => 0)) T
          rw [Function.iterate_succ_apply']
        rw [hu1]
        have hL := hlip Δs (u k) hΔs_bdd (hu_bdd k) T hT
        have hsup_sub : ∀ s ∈ Set.Icc 0 T,
            s * supNormOn s (fun w => Δs w - u k w) ≤ t * (2 * M_step * (1 / 2 : ℝ) ^ k) := by
          intro s hs
          have hsub : supNormOn s (fun w => Δs w - u k w) ≤ 2 * M_step * (1 / 2 : ℝ) ^ k := by
            apply supNormOn_le_of_forall hs.1
            intro w hw
            rw [norm_sub_rev]
            exact htail_bound k w ⟨hw.1, hw.2.trans (hs.2.trans hT.2)⟩
          have hs_le_t : s ≤ t := hs.2.trans hT.2
          have hsup_nn : 0 ≤ supNormOn s (fun w => Δs w - u k w) :=
            supNormOn_nonneg hs.1 (⟨2 * M_step, fun w hw => by
              rw [norm_sub_rev]
              have := htail_bound k w ⟨hw.1, hw.2.trans (hs.2.trans hT.2)⟩
              have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              nlinarith⟩)
          calc s * supNormOn s (fun w => Δs w - u k w)
              ≤ t * supNormOn s (fun w => Δs w - u k w) :=
                mul_le_mul_of_nonneg_right hs_le_t hsup_nn
            _ ≤ t * (2 * M_step * (1 / 2 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left hsub ht.le
        have hmono_int : MonotoneOn (fun s => s * supNormOn s (fun w => Δs w - u k w)) (Set.Icc 0 T) := by
          intro s₁ hs₁ s₂ hs₂ hle
          have hbdd_sub : BoundedOnInterval t (fun w => Δs w - u k w) :=
            boundedOnInterval_sub hΔs_bdd (hu_bdd k)
          obtain ⟨Bs, hBs⟩ := hbdd_sub
          have hbdd2 : BddAbove ((fun w => ‖Δs w - u k w‖) '' Set.Icc 0 s₂) :=
            ⟨Bs, by rintro _ ⟨w, hw, rfl⟩; exact hBs w ⟨hw.1, hw.2.trans (hs₂.2.trans hT.2)⟩⟩
          have hne1 : ((fun w => ‖Δs w - u k w‖) '' Set.Icc 0 s₁).Nonempty :=
            ⟨_, 0, ⟨le_rfl, hs₁.1⟩, rfl⟩
          have hsup_m : supNormOn s₁ (fun w => Δs w - u k w) ≤
              supNormOn s₂ (fun w => Δs w - u k w) :=
            csSup_le_csSup hbdd2 hne1 (Set.image_mono (Set.Icc_subset_Icc_right hle))
          have hsup_nn1 : 0 ≤ supNormOn s₁ (fun w => Δs w - u k w) :=
            supNormOn_nonneg hs₁.1 ⟨Bs, fun w hw => hBs w ⟨hw.1, hw.2.trans (hs₁.2.trans hT.2)⟩⟩
          exact mul_le_mul hle hsup_m hsup_nn1 hs₂.1
        have hint_lhs : IntervalIntegrable
            (fun s => s * supNormOn s (fun w => Δs w - u k w)) volume 0 T :=
          (hmono_int.mono (by rw [Set.uIcc_of_le hT.1])).intervalIntegrable
        have hint_le :
            ∫ s in (0 : ℝ)..T, s * supNormOn s (fun w => Δs w - u k w) ≤
              ∫ _s in (0 : ℝ)..T, (t * (2 * M_step * (1 / 2 : ℝ) ^ k)) :=
          intervalIntegral.integral_mono_on hT.1 hint_lhs intervalIntegrable_const hsup_sub
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
        have hTt : T * (t * (2 * M_step * (1 / 2 : ℝ) ^ k)) ≤
            t ^ 2 * (2 * M_step * (1 / 2 : ℝ) ^ k) := by
          have : T * t ≤ t ^ 2 := by nlinarith [hT.1, hT.2]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right this (by positivity)
        calc ‖Φ Δs T - Φ (u k) T‖
            ≤ C * ∫ s in (0 : ℝ)..T, s * supNormOn s (fun w => Δs w - u k w) := hL
          _ ≤ C * (T * (t * (2 * M_step * (1 / 2 : ℝ) ^ k))) :=
              mul_le_mul_of_nonneg_left hint_le hC.le
          _ ≤ C * (t ^ 2 * (2 * M_step * (1 / 2 : ℝ) ^ k)) :=
              mul_le_mul_of_nonneg_left hTt hC.le
          _ = C * t ^ 2 * (2 * M_step * (1 / 2 : ℝ) ^ k) := by ring
      nlinarith
    have htend : Tendsto (fun k : ℕ => (C * t ^ 2 + 1) * (2 * M_step * (1 / 2 : ℝ) ^ k))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h0.const_mul (2 * M_step)).const_mul (C * t ^ 2 + 1)
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hvanish)
  -- Uniqueness on `[0, t]` via `gaussBielecki_half_contraction_and_unweighted`
  have huniq : ∀ Δ' : ℝ → E, BoundedOnInterval t Δ' → (∀ T ∈ Set.Icc 0 t, Φ Δ' T = Δ' T) →
      ∀ T ∈ Set.Icc 0 t, Δ' T = Δs T := by
    intro Δ' hΔ'_bdd hΔ'_fix T hT
    have hcon := (gaussBielecki_half_contraction_and_unweighted Φ hC ht
      (boundedOnInterval_sub hΔ'_bdd hΔs_bdd)
      (boundedOnInterval_sub (hpres _ hΔ'_bdd) (hpres _ hΔs_bdd))
      (hlip Δ' Δs hΔ'_bdd hΔs_bdd)).1
    have heq_gb : gaussBieleckiNorm α t (fun s => Φ Δ' s - Φ Δs s) =
        gaussBieleckiNorm α t (fun s => Δ' s - Δs s) := by
      unfold gaussBieleckiNorm
      congr 1
      ext y
      simp only [Set.mem_image]
      constructor <;> rintro ⟨s, hs, rfl⟩
      · exact ⟨s, hs, by rw [hΔ'_fix s hs, hΔs_fix s hs]⟩
      · exact ⟨s, hs, by rw [hΔ'_fix s hs, hΔs_fix s hs]⟩
    rw [heq_gb] at hcon
    have hnn := gaussBieleckiNorm_nonneg ht.le (boundedOnInterval_sub hΔ'_bdd hΔs_bdd) hα.le
    have hgb0 : gaussBieleckiNorm α t (fun s => Δ' s - Δs s) = 0 := by linarith
    have hpt := le_gaussBieleckiNorm hα.le hT (boundedOnInterval_sub hΔ'_bdd hΔs_bdd)
    rw [hgb0] at hpt
    have hnorm0 : ‖Δ' T - Δs T‖ = 0 := by
      have hpos := Real.exp_pos (-α * T ^ 2)
      nlinarith [norm_nonneg (Δ' T - Δs T)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  -- Bound `gaussBieleckiNorm α t Δs ≤ 2 * B₀`
  have hΔs_gb : gaussBieleckiNorm α t Δs ≤ 2 * B₀ := by
    have heq : gaussBieleckiNorm α t Δs = gaussBieleckiNorm α t (fun s => Φ Δs s) := by
      unfold gaussBieleckiNorm
      congr 1
      ext y
      simp only [Set.mem_image]
      constructor <;> rintro ⟨s, hs, rfl⟩
      · exact ⟨s, hs, by rw [hΔs_fix s hs]⟩
      · exact ⟨s, hs, by rw [hΔs_fix s hs]⟩
    have hsplit : (fun s => Φ Δs s) =
        fun s => (Φ Δs s - Φ (fun _ => 0) s) + Φ (fun _ => 0) s := by
      ext s; abel
    have hadd := gaussBieleckiNorm_add_le hα.le ht.le
      (boundedOnInterval_sub (hpres _ hΔs_bdd) (hpres _ (boundedOnInterval_zero t)))
      (hpres _ (boundedOnInterval_zero t))
    have hcon := (gaussBielecki_half_contraction_and_unweighted Φ hC ht
      (boundedOnInterval_sub hΔs_bdd (boundedOnInterval_zero t))
      (boundedOnInterval_sub (hpres _ hΔs_bdd) (hpres _ (boundedOnInterval_zero t)))
      (hlip Δs (fun _ => 0) hΔs_bdd (boundedOnInterval_zero t))).1
    change gaussBieleckiNorm α t (fun T => Φ Δs T - Φ (fun _ => 0) T) ≤
      (1 / 2 : ℝ) * gaussBieleckiNorm α t (fun T => Δs T - 0) at hcon
    have hgb_sub0 : gaussBieleckiNorm α t (fun s => Δs s - 0) = gaussBieleckiNorm α t Δs := by
      simp only [sub_zero]
    rw [hgb_sub0] at hcon
    have hΦ0_gb : gaussBieleckiNorm α t (Φ (fun _ => 0)) ≤ B₀ :=
      (gaussBieleckiNorm_unweighted_equiv hα.le ht.le (hpres _ (boundedOnInterval_zero t))).1.trans hΦ0
    rw [hsplit] at heq
    linarith only [heq, hadd, hcon, hΦ0_gb]
  -- Inexact iteration induction in Bielecki norm
  have hiter_gb : ∀ r ≤ R,
      gaussBieleckiNorm α t (fun T => Δt r T - Δs T) ≤
        (1 / 2 : ℝ) ^ r * (2 * B₀) + 2 * η := by
    intro r hr
    induction r with
    | zero =>
      rw [pow_zero, one_mul, h0, gaussBieleckiNorm_zero_sub]
      linarith
    | succ r ih =>
      have hr_lt : r < R := Nat.lt_of_succ_le hr
      have ihr := ih (Nat.le_of_lt hr_lt)
      have hdecomp : gaussBieleckiNorm α t (fun T => Δt (r + 1) T - Δs T) =
          gaussBieleckiNorm α t (fun T => (Δt (r + 1) T - Φ (Δt r) T) + (Φ (Δt r) T - Φ Δs T)) := by
        unfold gaussBieleckiNorm
        congr 1
        ext y
        simp only [Set.mem_image]
        constructor <;> rintro ⟨s, hs, rfl⟩
        · exact ⟨s, hs, by rw [hΔs_fix s hs]; simp only [sub_add_sub_cancel]⟩
        · exact ⟨s, hs, by rw [hΔs_fix s hs]; simp only [sub_add_sub_cancel]⟩
      have hb_r := hb_approx r (Nat.le_of_lt hr_lt)
      have hb_r1 := hb_approx (r + 1) hr
      have hadd := gaussBieleckiNorm_add_le hα.le ht.le
        (boundedOnInterval_sub hb_r1 (hpres _ hb_r))
        (boundedOnInterval_sub (hpres _ hb_r) (hpres _ hΔs_bdd))
      have h1 : gaussBieleckiNorm α t (fun T => Δt (r + 1) T - Φ (Δt r) T) ≤ η :=
        (gaussBieleckiNorm_unweighted_equiv hα.le ht.le
          (boundedOnInterval_sub hb_r1 (hpres _ hb_r))).1.trans (hstep_err r hr_lt)
      have h2 := (gaussBielecki_half_contraction_and_unweighted Φ hC ht
        (boundedOnInterval_sub hb_r hΔs_bdd)
        (boundedOnInterval_sub (hpres _ hb_r) (hpres _ hΔs_bdd))
        (hlip (Δt r) Δs hb_r hΔs_bdd)).1
      rw [hdecomp]
      have hpow : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ r * (2 * B₀)) = (1 / 2 : ℝ) ^ (r + 1) * (2 * B₀) := by
        rw [pow_succ']; ring
      linarith
  -- Convert back to unweighted sup norm at step `R`
  have hfinal_unw : supNormOn t (fun T => Δt R T - Δs T) ≤ δ := by
    have hconv := (gaussBieleckiNorm_unweighted_equiv hα.le ht.le
      (boundedOnInterval_sub (hb_approx R le_rfl) hΔs_bdd)).2
    have hgbR := hiter_gb R le_rfl
    have hterm_η : Real.exp (α * t ^ 2) * (2 * η) ≤ δ / 2 := by
      rw [hα_eq]
      have hcancel : Real.exp (16 * n_s * tStar ^ 2 * t ^ 2) *
          Real.exp (-(16 * n_s * tStar ^ 2) * t ^ 2) = 1 := by
        rw [← Real.exp_add]
        have : 16 * n_s * tStar ^ 2 * t ^ 2 + -(16 * n_s * tStar ^ 2) * t ^ 2 = 0 := by ring
        rw [this, Real.exp_zero]
      have hmul := mul_le_mul_of_nonneg_left hη (Real.exp_pos (16 * n_s * tStar ^ 2 * t ^ 2)).le
      have hlin : Real.exp (16 * n_s * tStar ^ 2 * t ^ 2) *
          ((δ / 4) * Real.exp (-(16 * n_s * tStar ^ 2) * t ^ 2)) = δ / 4 := by
        calc _ = (δ / 4) * (Real.exp (16 * n_s * tStar ^ 2 * t ^ 2) *
              Real.exp (-(16 * n_s * tStar ^ 2) * t ^ 2)) := by ring
          _ = δ / 4 := by rw [hcancel, mul_one]
      linarith
    have hterm_R : Real.exp (α * t ^ 2) * ((1 / 2 : ℝ) ^ R * (2 * B₀)) ≤ δ / 2 := by
      have hR_real : (α * t ^ 2 + Real.log (4 * B₀ / δ)) / Real.log 2 ≤ (R : ℝ) := by
        rw [hα_eq]
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hR)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hR_log : α * t ^ 2 + Real.log (4 * B₀ / δ) ≤ (R : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2_pos).mp hR_real
      have hexp_le : Real.exp (α * t ^ 2) * (4 * B₀ / δ) ≤ (2 : ℝ) ^ R := by
        have h1 := Real.exp_le_exp.mpr hR_log
        rw [Real.exp_add, Real.exp_log (by positivity), ← Real.log_pow,
          Real.exp_log (by positivity)] at h1
        exact h1
      rw [_root_.one_div_pow]
      have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
      have hmul : Real.exp (α * t ^ 2) * (4 * B₀) ≤ (2 : ℝ) ^ R * δ := by
        have h := mul_le_mul_of_nonneg_right hexp_le hδ0.le
        have hsimp : Real.exp (α * t ^ 2) * (4 * B₀ / δ) * δ = Real.exp (α * t ^ 2) * (4 * B₀) := by
          field_simp [hδ0.ne']
        linarith
      have hgoal : Real.exp (α * t ^ 2) * (2 * B₀) / (2 : ℝ) ^ R ≤ δ / 2 := by
        rw [div_le_iff₀ h2R_pos]
        linarith
      calc Real.exp (α * t ^ 2) * (1 / (2 : ℝ) ^ R * (2 * B₀))
          = Real.exp (α * t ^ 2) * (2 * B₀) / (2 : ℝ) ^ R := by ring
        _ ≤ δ / 2 := hgoal
    calc supNormOn t (fun T => Δt R T - Δs T)
        ≤ Real.exp (α * t ^ 2) * gaussBieleckiNorm α t (fun T => Δt R T - Δs T) := hconv
      _ ≤ Real.exp (α * t ^ 2) * ((1 / 2 : ℝ) ^ R * (2 * B₀) + 2 * η) :=
          mul_le_mul_of_nonneg_left hgbR (Real.exp_pos _).le
      _ = Real.exp (α * t ^ 2) * ((1 / 2 : ℝ) ^ R * (2 * B₀)) +
            Real.exp (α * t ^ 2) * (2 * η) := by ring
      _ ≤ δ / 2 + δ / 2 := add_le_add hterm_R hterm_η
      _ = δ := by ring
  exact ⟨Δs, hΔs_bdd, hΔs_fix, huniq, hfinal_unw⟩

end GlobalBieleckiConvergence

/-! ### Global Quench Runtime & Parametric Breakthrough Beyond `q ≤ 1/4` -/

section GlobalQuenchRuntime

private lemma dmftOpCount_le_rpow_of_bounds {R N_g K d_imp : ℕ} {Y S : ℝ}
    (hY : 1 ≤ Y) (hNg1 : (1 : ℝ) ≤ (N_g : ℝ))
    (hR : (R : ℝ) ≤ Y ^ 7) (hK1 : ((K : ℝ) + 1) ^ 2 ≤ Y ^ 18)
    (hNg : (N_g : ℝ) ≤ Y ^ 15) (hexp : ((30 * K + 55 : ℕ) : ℝ) ≤ 3200 * S) :
    (dmftOpCount R N_g K d_imp : ℝ) ≤ (d_imp : ℝ) ^ 3 * Y ^ (3200 * S) := by
  have hY0 : 0 ≤ Y := by linarith
  have hsum_le : (∑ k ∈ Finset.range (K + 1),
      ((N_g : ℝ) ^ (2 * k) * ((k : ℝ) + 1) * (d_imp : ℝ) ^ 3)) ≤
      (d_imp : ℝ) ^ 3 * (((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K)) := by
    calc ∑ k ∈ Finset.range (K + 1), ((N_g : ℝ) ^ (2 * k) * ((k : ℝ) + 1) * (d_imp : ℝ) ^ 3)
        ≤ ∑ _k ∈ Finset.range (K + 1),
            ((N_g : ℝ) ^ (2 * K) * ((K : ℝ) + 1) * (d_imp : ℝ) ^ 3) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpow : (N_g : ℝ) ^ (2 * k) ≤ (N_g : ℝ) ^ (2 * K) :=
            pow_le_pow_right₀ hNg1 (by omega)
          have hkcast : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
          gcongr
      _ = ((K : ℝ) + 1) * ((N_g : ℝ) ^ (2 * K) * ((K : ℝ) + 1) * (d_imp : ℝ) ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
      _ = (d_imp : ℝ) ^ 3 * (((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K)) := by ring
  have hop_cast : (dmftOpCount R N_g K d_imp : ℝ) =
      (R : ℝ) * (N_g : ℝ) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          ((N_g : ℝ) ^ (2 * k) * ((k : ℝ) + 1) * (d_imp : ℝ) ^ 3)) := by
    unfold dmftOpCount
    push_cast
    rfl
  have hNg_pow : (N_g : ℝ) ^ (2 * K + 2) ≤ Y ^ (30 * K + 30) := by
    calc (N_g : ℝ) ^ (2 * K + 2) ≤ (Y ^ 15) ^ (2 * K + 2) :=
          pow_le_pow_left₀ (by positivity) hNg _
      _ = Y ^ (30 * K + 30) := by rw [← pow_mul]; congr 1; ring
  have hpow_le : Y ^ (30 * K + 55) ≤ Y ^ (3200 * S) := by
    rw [← Real.rpow_natCast Y (30 * K + 55)]
    exact Real.rpow_le_rpow_of_exponent_le hY hexp
  have hmain : (R : ℝ) * ((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K + 2) ≤ Y ^ (3200 * S) := by
    have h1 : (R : ℝ) * ((K : ℝ) + 1) ^ 2 ≤ Y ^ 7 * Y ^ 18 :=
      mul_le_mul hR hK1 (by positivity) (by positivity)
    have h2 : (R : ℝ) * ((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K + 2) ≤
        (Y ^ 7 * Y ^ 18) * Y ^ (30 * K + 30) :=
      mul_le_mul h1 hNg_pow (by positivity) (by positivity)
    have h3 : (Y ^ 7 * Y ^ 18) * Y ^ (30 * K + 30) = Y ^ (30 * K + 55) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    exact (h2.trans_eq h3).trans hpow_le
  rw [hop_cast]
  have hstep1 : (R : ℝ) * (N_g : ℝ) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          ((N_g : ℝ) ^ (2 * k) * ((k : ℝ) + 1) * (d_imp : ℝ) ^ 3)) ≤
      (R : ℝ) * (N_g : ℝ) ^ 2 *
          ((d_imp : ℝ) ^ 3 * (((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K))) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hstep2 : (R : ℝ) * (N_g : ℝ) ^ 2 *
          ((d_imp : ℝ) ^ 3 * (((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K))) =
      (d_imp : ℝ) ^ 3 * ((R : ℝ) * ((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K + 2)) := by
    rw [pow_add]; ring
  have hstep3 : (d_imp : ℝ) ^ 3 * ((R : ℝ) * ((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K + 2)) ≤
      (d_imp : ℝ) ^ 3 * Y ^ (3200 * S) :=
    mul_le_mul_of_nonneg_left hmain (by positivity)
  exact (hstep1.trans_eq hstep2).trans hstep3

/-- **Global quench DMFT runtime bound for ALL `t > 0, t_* > 0, n_s ≥ 1` (NO `q ≤ 1/4` barrier).**
    With dimensionless quench action `M := n_s * t_*^2 * t^2`, Bielecki weight `α := 16 n_s t_*^2`,
    Keldysh norm `Λ₁ := 8 M`, solver accuracy `η := (δ / 4) exp(-16 M)`, iteration count
    `R := quenchIterCount α t 1 δ`, truncation order `K := quenchTruncOrder Λ₁ η`, and grid size
    `N_g := quenchGridSize Λ₁ L_lip (2 t) η`, the total arithmetic operation count satisfies
    `dmftOpCount R N_g K d_imp ≤ d_imp^3 * (((1 + L_lip * t) / δ) * exp(26 M))^(3200 * (M + log(1/δ)))`. -/
theorem dmft_global_quench_runtime {n_s tStar t L_lip δ : ℝ} {d_imp : ℕ}
    (hns : 1 ≤ n_s) (htStar : 0 < tStar) (ht : 0 < t) (hLip : 0 ≤ L_lip)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let M : ℝ := n_s * tStar ^ 2 * t ^ 2
    let α : ℝ := 16 * n_s * tStar ^ 2
    let Λ₁ : ℝ := 8 * M
    let η : ℝ := (δ / 4) * Real.exp (-α * t ^ 2)
    let R : ℕ := quenchIterCount α t 1 δ
    let K : ℕ := quenchTruncOrder Λ₁ η
    let N_g : ℕ := quenchGridSize Λ₁ L_lip (2 * t) η
    (dmftOpCount R N_g K d_imp : ℝ) ≤
      (d_imp : ℝ) ^ 3 *
        (((1 + L_lip * t) / δ) * Real.exp (26 * M)) ^ (3200 * (M + Real.log (1 / δ))) := by
  intro M α Λ₁ η R K N_g
  have hM : 0 < M := by positivity
  have hαt2 : α * t ^ 2 = 16 * M := by simp only [α, M]; ring
  have hΛ₁ : 0 < Λ₁ := by positivity
  have hη_pos : 0 < η := by positivity
  set L : ℝ := Real.log (1 / δ)
  have hinvδ : 2 < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hL_gt_half : (1 / 2 : ℝ) < L :=
    lt_trans log_two_gt_half (Real.log_lt_log (by norm_num) hinvδ)
  have hL_pos : 0 < L := by linarith
  set X : ℝ := (1 + L_lip * t) / δ
  have h1Lt : 1 ≤ 1 + L_lip * t := by nlinarith
  have hX_gt2 : 2 < X := by
    have h1 : 1 / δ ≤ X := div_le_div_of_nonneg_right h1Lt hδ0.le
    linarith
  have hX_pos : 0 < X := by linarith
  set Y : ℝ := X * Real.exp (26 * M)
  have hY_gt2 : 2 < Y := by
    have he : 1 ≤ Real.exp (26 * M) := Real.one_le_exp (by positivity)
    nlinarith
  have hY_ge1 : 1 ≤ Y := by linarith
  set S : ℝ := M + L
  have hS_gt_half : (1 / 2 : ℝ) < S := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have he1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hR_le : (R : ℝ) ≤ 40 * S := by
    have h4 : Real.log (4 * 1 / δ) = 2 * Real.log 2 + L := by
      have : 4 * 1 / δ = (2 : ℝ) ^ 2 * (1 / δ) := by ring
      rw [this, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hnum_le : α * t ^ 2 + Real.log (4 * 1 / δ) ≤ 16 * M + 5 * L := by
      rw [hαt2, h4]; linarith
    have hdiv_le : (α * t ^ 2 + Real.log (4 * 1 / δ)) / Real.log 2 ≤ 32 * M + 10 * L := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hceil : (R : ℝ) < (α * t ^ 2 + Real.log (4 * 1 / δ)) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by rw [hαt2, h4]; positivity) (by linarith))
    linarith
  have hK_le : (K : ℝ) ≤ 100 * S := by
    have h2η : 2 / η = 8 * (1 / δ) * Real.exp (16 * M) := by
      have harg : -α * t ^ 2 = -(16 * M) := by linarith [hαt2]
      simp only [η, harg, Real.exp_neg]
      field_simp [hδ0.ne', (Real.exp_pos (16 * M)).ne']
      ring
    have hlog2η : Real.log (2 / η) = 3 * Real.log 2 + L + 16 * M := by
      rw [h2η, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) (by positivity), Real.log_exp,
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have harg_le : 2 * Real.exp 1 * Λ₁ + 2 * Real.log (2 / η) ≤ 80 * M + 14 * L := by
      rw [hlog2η]
      have h1 : 2 * Real.exp 1 * Λ₁ ≤ 48 * M := by
        simp only [Λ₁]; nlinarith
      linarith
    have hceil : (⌈2 * Real.exp 1 * Λ₁ + 2 * Real.log (2 / η)⌉₊ : ℝ) <
        2 * Real.exp 1 * Λ₁ + 2 * Real.log (2 / η) + 1 :=
      Nat.ceil_lt_add_one (by rw [hlog2η]; positivity)
    have hK_cast : (K : ℝ) = (⌈2 * Real.exp 1 * Λ₁ + 2 * Real.log (2 / η)⌉₊ : ℝ) + 1 := by
      simp only [K, quenchTruncOrder, Nat.cast_add, Nat.cast_one]
    linarith
  have hS_le_Y : S ≤ Y := by
    have hL_le_X : L ≤ X := by
      have h1 : L ≤ 1 / δ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : 1 / δ ≤ X := div_le_div_of_nonneg_right h1Lt hδ0.le
      linarith
    have hM_le_exp : 1 + 26 * M ≤ Real.exp (26 * M) := by
      linarith [Real.add_one_le_exp (26 * M)]
    show M + L ≤ X * Real.exp (26 * M)
    nlinarith
  have hR_le_Y7 : (R : ℝ) ≤ Y ^ 7 := by
    have h40 : (40 : ℝ) ≤ Y ^ 6 := by
      have h26 : (2 : ℝ) ^ 6 ≤ Y ^ 6 := pow_le_pow_left₀ (by norm_num) hY_gt2.le 6
      norm_num at h26; linarith
    calc (R : ℝ) ≤ 40 * S := hR_le
      _ ≤ Y ^ 6 * Y := mul_le_mul h40 hS_le_Y (by linarith) (by positivity)
      _ = Y ^ 7 := by ring
  have hK1_sq_le_Y18 : ((K : ℝ) + 1) ^ 2 ≤ Y ^ 18 := by
    have hK1_le : (K : ℝ) + 1 ≤ 102 * S := by linarith
    have h102 : (102 : ℝ) ≤ Y ^ 8 := by
      have h28 : (2 : ℝ) ^ 8 ≤ Y ^ 8 := pow_le_pow_left₀ (by norm_num) hY_gt2.le 8
      norm_num at h28; linarith
    have hK1_le_Y9 : (K : ℝ) + 1 ≤ Y ^ 9 := by
      calc (K : ℝ) + 1 ≤ 102 * S := hK1_le
        _ ≤ Y ^ 8 * Y := mul_le_mul h102 hS_le_Y (by linarith) (by positivity)
        _ = Y ^ 9 := by ring
    calc ((K : ℝ) + 1) ^ 2 ≤ (Y ^ 9) ^ 2 := pow_le_pow_left₀ (by positivity) hK1_le_Y9 2
      _ = Y ^ 18 := by ring
  have hNg_ge1 : (1 : ℝ) ≤ (N_g : ℝ) := by
    have h1 : 40 * (1 + Λ₁ ^ 2) * (1 + L_lip * (2 * t)) * Real.exp Λ₁ / η ≤ (N_g : ℝ) :=
      Nat.le_ceil _
    have h2 : 1 ≤ 40 * (1 + Λ₁ ^ 2) * (1 + L_lip * (2 * t)) * Real.exp Λ₁ / η := by
      rw [one_le_div hη_pos]
      have hη_le1 : η ≤ 1 := by
        have he : Real.exp (-α * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
          rw [show -α * t ^ 2 = -(16 * M) by linarith [hαt2]]; linarith)
        simp only [η]; nlinarith
      have h3 : 1 ≤ (1 + Λ₁ ^ 2) * (1 + L_lip * (2 * t)) * Real.exp Λ₁ := by
        have ha : 1 ≤ 1 + Λ₁ ^ 2 := by nlinarith [sq_nonneg Λ₁]
        have hb : 1 ≤ 1 + L_lip * (2 * t) := by nlinarith
        have hc : 1 ≤ Real.exp Λ₁ := Real.one_le_exp hΛ₁.le
        have hab : 1 ≤ (1 + Λ₁ ^ 2) * (1 + L_lip * (2 * t)) := by nlinarith
        nlinarith
      nlinarith
    linarith
  have hNg_le_Y15 : (N_g : ℝ) ≤ Y ^ 15 := by
    have hceil : (N_g : ℝ) <
        40 * (1 + Λ₁ ^ 2) * (1 + L_lip * (2 * t)) * Real.exp Λ₁ / η + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hpoly_exp : 1 + Λ₁ ^ 2 ≤ 32 * Real.exp (2 * M) := by
      have hexp2 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * M) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hexp2
      have hΛeq : Λ₁ = 8 * M := rfl
      rw [hΛeq]
      nlinarith only [hexp2, hM]
    have hLt2 : 1 + L_lip * (2 * t) ≤ 2 * (1 + L_lip * t) := by linarith only []
    have hterm_le : 40 * (1 + Λ₁ ^ 2) * (1 + L_lip * (2 * t)) * Real.exp Λ₁ / η ≤
        10240 * Y := by
      have harg : -α * t ^ 2 = -(16 * M) := by linarith only [hαt2]
      have hdiv_η : Real.exp Λ₁ / η = (4 / δ) * Real.exp (24 * M) := by
        simp only [η, harg, Λ₁, Real.exp_neg]
        field_simp [hδ0.ne', (Real.exp_pos (16 * M)).ne']
        rw [← Real.exp_add]
        congr 1; ring
      have hcomb : 40 * (1 + Λ₁ ^ 2) * (1 + L_lip * (2 * t)) * Real.exp Λ₁ / η =
          40 * (1 + Λ₁ ^ 2) * (1 + L_lip * (2 * t)) * ((4 / δ) * Real.exp (24 * M)) := by
        rw [← hdiv_η]; ring
      rw [hcomb]
      have hmul1 : 40 * (1 + Λ₁ ^ 2) * (1 + L_lip * (2 * t)) ≤
          40 * (32 * Real.exp (2 * M)) * (2 * (1 + L_lip * t)) := by
        have h1 : 40 * (1 + Λ₁ ^ 2) ≤ 40 * (32 * Real.exp (2 * M)) := by linarith only [hpoly_exp]
        exact mul_le_mul h1 hLt2 (by nlinarith only [hLip, ht]) (by positivity)
      have hmul2 : 40 * (1 + Λ₁ ^ 2) * (1 + L_lip * (2 * t)) * ((4 / δ) * Real.exp (24 * M)) ≤
          40 * (32 * Real.exp (2 * M)) * (2 * (1 + L_lip * t)) * ((4 / δ) * Real.exp (24 * M)) :=
        mul_le_mul_of_nonneg_right hmul1 (by positivity)
      have hmul3 : 40 * (32 * Real.exp (2 * M)) * (2 * (1 + L_lip * t)) * ((4 / δ) * Real.exp (24 * M)) =
          10240 * Y := by
        have : Real.exp (2 * M) * Real.exp (24 * M) = Real.exp (26 * M) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = 10240 * (((1 + L_lip * t) / δ) * (Real.exp (2 * M) * Real.exp (24 * M))) := by ring
          _ = 10240 * Y := by rw [this]
      exact hmul2.trans_eq hmul3
    have hNg_lin : (N_g : ℝ) ≤ 10241 * Y := by linarith only [hceil, hterm_le, hY_ge1]
    have h10241 : (10241 : ℝ) ≤ Y ^ 14 := by
      have h214 : (2 : ℝ) ^ 14 ≤ Y ^ 14 := pow_le_pow_left₀ (by norm_num) hY_gt2.le 14
      norm_num at h214
      linarith only [h214]
    calc (N_g : ℝ) ≤ 10241 * Y := hNg_lin
      _ ≤ Y ^ 14 * Y := mul_le_mul_of_nonneg_right h10241 (by linarith only [hY_ge1])
      _ = Y ^ 15 := by ring
  have hexp_nat : ((30 * K + 55 : ℕ) : ℝ) ≤ 3200 * S := by
    push_cast
    linarith only [hK_le, hS_gt_half]
  exact dmftOpCount_le_rpow_of_bounds hY_ge1 hNg_ge1 hR_le_Y7 hK1_sq_le_Y18 hNg_le_Y15 hexp_nat

/-- **Parametric quasipolynomial breakthrough strictly beyond `q ≤ 1/4`.**
    At the parametrically large quench time `t = √(log(1/δ)) / (4 t_* √n_s)`:
    1. The contractive rate `q = 4 n_s t_*^2 (2 t)^2 = log(1/δ) > 1/2 > 1/4` parametrically
       violates the contractive barrier `q ≤ 1/4` as `δ → 0⁺`.
    2. Nevertheless, the global quench DMFT runtime remains **quasipolynomial**:
       `dmftOpCount R N_g K d_imp ≤ d_imp^3 * exp(10000 * (log((1 + L_lip * t) / δ))^2)`. -/
theorem dmft_global_quench_quasipoly_beyond_q {n_s tStar L_lip δ : ℝ} {d_imp : ℕ}
    (hns : 1 ≤ n_s) (htStar : 0 < tStar) (hLip : 0 ≤ L_lip)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let t : ℝ := Real.sqrt (Real.log (1 / δ)) / (4 * tStar * Real.sqrt n_s)
    let M : ℝ := n_s * tStar ^ 2 * t ^ 2
    let α : ℝ := 16 * n_s * tStar ^ 2
    let Λ₁ : ℝ := 8 * M
    let η : ℝ := (δ / 4) * Real.exp (-α * t ^ 2)
    let R : ℕ := quenchIterCount α t 1 δ
    let K : ℕ := quenchTruncOrder Λ₁ η
    let N_g : ℕ := quenchGridSize Λ₁ L_lip (2 * t) η
    0 < t ∧
    dmftRate n_s tStar (2 * t) = Real.log (1 / δ) ∧
    1 / 4 < dmftRate n_s tStar (2 * t) ∧
    (dmftOpCount R N_g K d_imp : ℝ) ≤
      (d_imp : ℝ) ^ 3 *
        Real.exp (10000 * (Real.log ((1 + L_lip * t) / δ)) ^ 2) := by
  intro t M α Λ₁ η R K N_g
  have hinvδ : 2 < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hL_gt_half : (1 / 2 : ℝ) < Real.log (1 / δ) :=
    lt_trans log_two_gt_half (Real.log_lt_log (by norm_num) hinvδ)
  have hL_pos : 0 < Real.log (1 / δ) := by linarith
  have hns_pos : 0 < n_s := by linarith
  have hsqL : 0 < Real.sqrt (Real.log (1 / δ)) := Real.sqrt_pos.mpr hL_pos
  have hsqn : 0 < Real.sqrt n_s := Real.sqrt_pos.mpr hns_pos
  have ht_pos : 0 < t := by positivity
  have hM_eq : M = Real.log (1 / δ) / 16 := by
    simp only [M, t, div_pow, mul_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt hns_pos.le]
    field_simp [htStar.ne', hns_pos.ne']
    ring
  have hq_eq : dmftRate n_s tStar (2 * t) = Real.log (1 / δ) := by
    unfold dmftRate
    have h1 : 4 * n_s * tStar ^ 2 * (2 * t) ^ 2 = 16 * M := by simp only [M]; ring
    rw [h1, hM_eq]; ring
  have hq_gt : 1 / 4 < dmftRate n_s tStar (2 * t) := by rw [hq_eq]; linarith
  have hrt := dmft_global_quench_runtime (d_imp := d_imp) hns htStar ht_pos hLip hδ0 hδ1
  set X : ℝ := (1 + L_lip * t) / δ
  have h1Lt : 1 ≤ 1 + L_lip * t := by nlinarith
  have hX_pos : 0 < X := by positivity
  have hlogX_ge : Real.log (1 / δ) ≤ Real.log X :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right h1Lt hδ0.le)
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hL_pos hlogX_ge
  have hY_pos : 0 < X * Real.exp (26 * M) := by positivity
  have hlogY : Real.log (X * Real.exp (26 * M)) ≤ 3 * Real.log X := by
    rw [Real.log_mul hX_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hM_eq]
    linarith
  have hexp_bound :
      (X * Real.exp (26 * M)) ^ (3200 * (M + Real.log (1 / δ))) ≤
        Real.exp (10000 * (Real.log X) ^ 2) := by
    rw [Real.rpow_def_of_pos hY_pos]
    apply Real.exp_le_exp.mpr
    have hfac1 : 3200 * (M + Real.log (1 / δ)) ≤ 3400 * Real.log X := by
      rw [hM_eq]; linarith
    have hlogY_nn : 0 ≤ Real.log (X * Real.exp (26 * M)) := by
      rw [Real.log_mul hX_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hM_eq]
      linarith
    have hlogY' : Real.log (X * Real.exp (26 * M)) ≤ (21 / 8 : ℝ) * Real.log X := by
      rw [Real.log_mul hX_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hM_eq]
      linarith
    have hmul := mul_le_mul hlogY' hfac1 (by rw [hM_eq]; positivity) (by positivity)
    nlinarith [sq_pos_of_pos hlogX_pos]
  refine ⟨ht_pos, hq_eq, hq_gt, ?_⟩
  exact hrt.trans (mul_le_mul_of_nonneg_left hexp_bound (by positivity))

end GlobalQuenchRuntime

/-! ============================================================================
## Part 2: All-Temperature Paramagnetic Hubbard Mott-Insulator Contraction (`t_* ≪ U`, ALL `β > 0`)
============================================================================ -/

section HubbardMottAtom

/-- Fermionic spin-up annihilation operator `d_↑` on the 4-state Fock basis
    `{|0⟩, |↑⟩, |↓⟩, |↑↓⟩}` with `|↑↓⟩ = d_↑† d_↓† |0⟩`. -/
def hubbardDUp : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

/-- Fermionic spin-down annihilation operator `d_↓` on the 4-state Fock basis
    `{|0⟩, |↑⟩, |↓⟩, |↑↓⟩}` with `|↑↓⟩ = d_↑† d_↓† |0⟩`. -/
def hubbardDDn : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, -1;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Spin-up number operator `n_↑ = d_↑† d_↑`. -/
def hubbardNUp : Matrix (Fin 4) (Fin 4) ℂ := hubbardDUpᴴ * hubbardDUp

/-- Spin-down number operator `n_↓ = d_↓† d_↓`. -/
def hubbardNDn : Matrix (Fin 4) (Fin 4) ℂ := hubbardDDnᴴ * hubbardDDn

/-- Half-filled single-orbital Hubbard atomic Hamiltonian `H_imp = U (n_↑ - 1/2)(n_↓ - 1/2)`. -/
def hubbardH (U : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (U : ℂ) • ((hubbardNUp - (1 / 2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
    (hubbardNDn - (1 / 2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)))

/-- Exact energy eigenvalues `{+U/4, -U/4, -U/4, +U/4}` of `hubbardH U`. -/
def hubbardEig (U : ℝ) : Fin 4 → ℝ := ![U / 4, -(U / 4), -(U / 4), U / 4]

/-- Exact canonical anticommutation relations (CAR) for `d_↑, d_↓`. -/
theorem hubbard_car :
    hubbardDUp * hubbardDUpᴴ + hubbardDUpᴴ * hubbardDUp = 1 ∧
    hubbardDDn * hubbardDDnᴴ + hubbardDDnᴴ * hubbardDDn = 1 ∧
    hubbardDUp * hubbardDDn + hubbardDDn * hubbardDUp = 0 ∧
    hubbardDUp * hubbardDDnᴴ + hubbardDDnᴴ * hubbardDUp = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hubbardDUp, hubbardDDn, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.conjTranspose_apply, Fin.sum_univ_four]

/-- Exact diagonal form of the Hubbard atomic Hamiltonian `H_imp = diag(+U/4, -U/4, -U/4, +U/4)`. -/
theorem hubbardH_eq_diagonal (U : ℝ) :
    hubbardH U = Matrix.diagonal (fun i : Fin 4 => (hubbardEig U i : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hubbardH, hubbardNUp, hubbardNDn, hubbardDUp, hubbardDDn, hubbardEig,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem hubbardH_isHermitian (U : ℝ) : (hubbardH U).IsHermitian := by
  rw [hubbardH_eq_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

/-- Exact matrix exponential `heat (hubbardH U) z = diag(e^{-z E_a})`. -/
theorem heat_hubbardH (U : ℝ) (z : ℂ) :
    heat (hubbardH U) z = Matrix.diagonal (fun i : Fin 4 => Complex.exp (-z * (hubbardEig U i : ℂ))) := by
  unfold heat
  rw [hubbardH_eq_diagonal]
  have hmat : z • (-Matrix.diagonal (fun i : Fin 4 => (hubbardEig U i : ℂ))) =
      Matrix.diagonal (fun i : Fin 4 => -z * (hubbardEig U i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hmat, Matrix.exp_diagonal]
  congr 1
  ext i
  have hmap := NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin 4 => ℂ) i) (continuous_apply i)
    (fun j : Fin 4 => -z * (hubbardEig U j : ℂ))
  simp [Complex.exp_eq_exp_ℂ] at hmap ⊢

/-- Exact atomic partition function `Z₀(U, β) = Tr(e^{-β H_imp})`. -/
def hubbardZ0 (U β : ℝ) : ℂ :=
  (heat (hubbardH U) (β : ℂ)).trace

/-- **Exact Hubbard atomic partition function:**
    `Z₀(U, β) = 2 e^{β U/4} + 2 e^{-β U/4} = 4 cosh(β U/4) > 0`. -/
theorem hubbard_atomic_partition_eq (U β : ℝ) :
    hubbardZ0 U β = ((2 * Real.exp (β * U / 4) + 2 * Real.exp (-(β * U / 4)) : ℝ) : ℂ) ∧
    hubbardZ0 U β = ((4 * Real.cosh (β * U / 4) : ℝ) : ℂ) ∧
    0 < 4 * Real.cosh (β * U / 4) := by
  have h1 : hubbardZ0 U β = ((2 * Real.exp (β * U / 4) + 2 * Real.exp (-(β * U / 4)) : ℝ) : ℂ) := by
    unfold hubbardZ0
    rw [heat_hubbardH, Matrix.trace_diagonal, Fin.sum_univ_four]
    simp only [hubbardEig, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have e1 : -(β : ℂ) * ((U / 4 : ℝ) : ℂ) = ((-(β * U / 4) : ℝ) : ℂ) := by push_cast; ring
    have e2 : -(β : ℂ) * ((-(U / 4) : ℝ) : ℂ) = ((β * U / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    push_cast
    ring
  have h2 : 2 * Real.exp (β * U / 4) + 2 * Real.exp (-(β * U / 4)) = 4 * Real.cosh (β * U / 4) := by
    rw [Real.cosh_eq]
    ring
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, h2]
  · have := Real.cosh_pos (β * U / 4)
    positivity

/-- Exact atomic imaginary-time Green's function for `τ ∈ [0, β]`:
    `G₀(τ) = -Tr(e^{-(β-τ)H} d_↑ e^{-τ H} d_↑†) / Z₀(β)`. -/
def hubbardG0Tau (U β τ : ℝ) : ℂ :=
  -(heat (hubbardH U) ((β - τ : ℝ) : ℂ) * hubbardDUp *
    heat (hubbardH U) (τ : ℂ) * hubbardDUpᴴ).trace / hubbardZ0 U β

private lemma trace_diag_dUp_diag_dUp_dag (a b : Fin 4 → ℂ) :
    (Matrix.diagonal a * hubbardDUp * Matrix.diagonal b * hubbardDUpᴴ).trace =
      a 0 * b 1 + a 2 * b 3 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.diagonal_apply, hubbardDUp, Matrix.conjTranspose_apply]
  norm_num

/-- **Exact atomic imaginary-time Green's function and CAR jump identity:**
    For all `U, β, τ : ℝ`:
    - `G₀(τ) = -(e^{β U/4 - τ U/2} + e^{-β U/4 + τ U/2}) / (2 (e^{β U/4} + e^{-β U/4}))`
    - `G₀(τ) = -cosh((β/2 - τ)(U/2)) / (2 cosh(β U/4))`
    - Boundary values `G₀(0) = -1/2`, `G₀(β) = -1/2`, and exact CAR jump `-G₀(0) - G₀(β) = 1`. -/
theorem hubbard_atomic_G0_tau_eq (U β τ : ℝ) :
    hubbardG0Tau U β τ =
      ((-(Real.exp (β * U / 4 - τ * (U / 2)) + Real.exp (-(β * U / 4) + τ * (U / 2))) /
        (2 * (Real.exp (β * U / 4) + Real.exp (-(β * U / 4)))) : ℝ) : ℂ) ∧
    hubbardG0Tau U β τ =
      ((-(Real.cosh ((β / 2 - τ) * (U / 2)) / (2 * Real.cosh (β * U / 4))) : ℝ) : ℂ) ∧
    hubbardG0Tau U β 0 = -(1 / 2 : ℂ) ∧
    hubbardG0Tau U β β = -(1 / 2 : ℂ) ∧
    -hubbardG0Tau U β 0 - hubbardG0Tau U β β = 1 := by
  have hG_exp : ∀ s : ℝ,
      hubbardG0Tau U β s =
        ((-(Real.exp (β * U / 4 - s * (U / 2)) + Real.exp (-(β * U / 4) + s * (U / 2))) /
          (2 * (Real.exp (β * U / 4) + Real.exp (-(β * U / 4)))) : ℝ) : ℂ) := by
    intro s
    unfold hubbardG0Tau
    rw [heat_hubbardH, heat_hubbardH, trace_diag_dUp_diag_dUp_dag, (hubbard_atomic_partition_eq U β).1]
    simp only [hubbardEig, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have e1 : -((β - s : ℝ) : ℂ) * ((U / 4 : ℝ) : ℂ) + -(s : ℂ) * ((-(U / 4) : ℝ) : ℂ) =
        ((-(β * U / 4) + s * (U / 2) : ℝ) : ℂ) := by push_cast; ring
    have e2 : -((β - s : ℝ) : ℂ) * ((-(U / 4) : ℝ) : ℂ) + -(s : ℂ) * ((U / 4 : ℝ) : ℂ) =
        ((β * U / 4 - s * (U / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    have hden_ne : (2 * Real.exp (β * U / 4) + 2 * Real.exp (-(β * U / 4))) ≠ 0 := by positivity
    have hden_c : ((2 * Real.exp (β * U / 4) + 2 * Real.exp (-(β * U / 4)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hden_ne
    push_cast
    field_simp [hden_c]
    ring
  have hcosh_eq :
      -(Real.exp (β * U / 4 - τ * (U / 2)) + Real.exp (-(β * U / 4) + τ * (U / 2))) /
        (2 * (Real.exp (β * U / 4) + Real.exp (-(β * U / 4)))) =
      -(Real.cosh ((β / 2 - τ) * (U / 2)) / (2 * Real.cosh (β * U / 4))) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have a1 : (β / 2 - τ) * (U / 2) = β * U / 4 - τ * (U / 2) := by ring
    have a2 : -(β * U / 4 - τ * (U / 2)) = -(β * U / 4) + τ * (U / 2) := by ring
    rw [a1, a2]
    have hpos : 0 < Real.exp (β * U / 4) + Real.exp (-(β * U / 4)) := by positivity
    field_simp [hpos.ne']
  have h0 : hubbardG0Tau U β 0 = -(1 / 2 : ℂ) := by
    rw [hG_exp 0]
    have hpos : 0 < Real.exp (β * U / 4) + Real.exp (-(β * U / 4)) := by positivity
    have hreal : -(Real.exp (β * U / 4 - 0 * (U / 2)) + Real.exp (-(β * U / 4) + 0 * (U / 2))) /
        (2 * (Real.exp (β * U / 4) + Real.exp (-(β * U / 4)))) = -(1 / 2 : ℝ) := by
      simp only [zero_mul, sub_zero, add_zero]
      field_simp [hpos.ne']
    rw [hreal]; push_cast; ring
  have hβ : hubbardG0Tau U β β = -(1 / 2 : ℂ) := by
    rw [hG_exp β]
    have hpos : 0 < Real.exp (β * U / 4) + Real.exp (-(β * U / 4)) := by positivity
    have e1 : β * U / 4 - β * (U / 2) = -(β * U / 4) := by ring
    have e2 : -(β * U / 4) + β * (U / 2) = β * U / 4 := by ring
    rw [e1, e2]
    have hreal : -(Real.exp (-(β * U / 4)) + Real.exp (β * U / 4)) /
        (2 * (Real.exp (β * U / 4) + Real.exp (-(β * U / 4)))) = -(1 / 2 : ℝ) := by
      field_simp [hpos.ne']; ring
    rw [hreal]; push_cast; ring
  refine ⟨hG_exp τ, ?_, h0, hβ, ?_⟩
  · rw [hG_exp τ, hcosh_eq]
  · rw [h0, hβ]; ring

/-- **All-temperature uniform `L¹` bound for the atomic Hubbard Green's function:**
    For ALL `U > 0` and ALL `β > 0`,
    `∫ τ in 0..β, ‖G₀(τ)‖ = (2 / U) * tanh(β U / 4) ≤ 2 / U`. -/
theorem hubbard_atomic_G0_L1_uniform {U β : ℝ} (hU : 0 < U) (hβ : 0 < β) :
    (∫ τ in (0 : ℝ)..β, ‖hubbardG0Tau U β τ‖) = (2 / U) * Real.tanh (β * U / 4) ∧
    (∫ τ in (0 : ℝ)..β, ‖hubbardG0Tau U β τ‖) ≤ 2 / U := by
  have hnorm : ∀ τ : ℝ, ‖hubbardG0Tau U β τ‖ =
      Real.cosh ((β / 2 - τ) * (U / 2)) / (2 * Real.cosh (β * U / 4)) := by
    intro τ
    rw [(hubbard_atomic_G0_tau_eq U β τ).2.1, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact abs_of_pos (div_pos (Real.cosh_pos _) (by linarith [Real.cosh_pos (β * U / 4)]))
  simp_rw [hnorm]
  let F : ℝ → ℝ := fun τ =>
    -(2 / U) * Real.sinh ((β / 2 - τ) * (U / 2)) / (2 * Real.cosh (β * U / 4))
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) β,
      HasDerivAt F (Real.cosh ((β / 2 - τ) * (U / 2)) / (2 * Real.cosh (β * U / 4))) τ := by
    intro τ _
    have hlin : HasDerivAt (fun x : ℝ => (β / 2 - x) * (U / 2)) (-(U / 2)) τ := by
      have h1 : HasDerivAt (fun x : ℝ => β / 2 - x) (-1) τ := (hasDerivAt_id τ).const_sub (β / 2)
      simpa using h1.mul_const (U / 2)
    have hsinh : HasDerivAt (fun x : ℝ => Real.sinh ((β / 2 - x) * (U / 2)))
        (Real.cosh ((β / 2 - τ) * (U / 2)) * (-(U / 2))) τ :=
      (Real.hasDerivAt_sinh _).comp τ hlin
    have hmul : HasDerivAt F
        ((-(2 / U) * (Real.cosh ((β / 2 - τ) * (U / 2)) * (-(U / 2)))) /
          (2 * Real.cosh (β * U / 4))) τ :=
      (hsinh.const_mul (-(2 / U))).div_const (2 * Real.cosh (β * U / 4))
    have hsimp : (-(2 / U) * (Real.cosh ((β / 2 - τ) * (U / 2)) * (-(U / 2)))) /
        (2 * Real.cosh (β * U / 4)) =
        Real.cosh ((β / 2 - τ) * (U / 2)) / (2 * Real.cosh (β * U / 4)) := by
      field_simp [hU.ne', (Real.cosh_pos (β * U / 4)).ne']
    rwa [hsimp] at hmul
  have hint : IntervalIntegrable
      (fun τ : ℝ => Real.cosh ((β / 2 - τ) * (U / 2)) / (2 * Real.cosh (β * U / 4))) volume 0 β :=
    ((Real.continuous_cosh.comp ((continuous_const.sub continuous_id).mul continuous_const)).div_const
      _).intervalIntegrable 0 β
  have heval : (∫ τ in (0 : ℝ)..β,
      Real.cosh ((β / 2 - τ) * (U / 2)) / (2 * Real.cosh (β * U / 4))) =
      (2 / U) * Real.tanh (β * U / 4) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    have a1 : (β / 2 - β) * (U / 2) = -(β * U / 4) := by ring
    have a2 : (β / 2 - 0) * (U / 2) = β * U / 4 := by ring
    rw [a1, a2, Real.sinh_neg, Real.tanh_eq_sinh_div_cosh]
    field_simp [hU.ne', (Real.cosh_pos (β * U / 4)).ne']
    ring
  refine ⟨heval, ?_⟩
  rw [heval]
  have htanh_le1 : Real.tanh (β * U / 4) ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-(β * U / 4))]
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hU]

/-! ### Exact 1D and 3D Complex Exponential Integrals -/

/-- Exact 1D complex exponential integral `∫_0^u e^{a x} dx`. -/
def cIntExp (a : ℂ) (u : ℝ) : ℂ :=
  if a = 0 then (u : ℂ) else (Complex.exp (a * (u : ℂ)) - 1) / a

/-- Exact 1D integral `∫_0^u x e^{a x} dx` for `a ≠ 0`. -/
def cIntMulExp (a : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) * Complex.exp (a * (u : ℂ)) / a - (Complex.exp (a * (u : ℂ)) - 1) / a ^ 2

/-- Exact 3D simplex integral `∫_0^β dz ∫_0^z dy ∫_0^y dx e^{a z + b y + c x}`
    for `a ≠ 0, b ≠ 0, c ≠ 0`. -/
def cSimplex3 (a b c : ℂ) (β : ℝ) : ℂ :=
  if b + c = 0 then
    (cIntMulExp a β - (cIntExp (a + b) β - cIntExp a β) / b) / c
  else
    ((cIntExp (a + b + c) β - cIntExp a β) / (b + c) -
      (cIntExp (a + b) β - cIntExp a β) / b) / c

lemma intervalIntegral_exp_complex (a : ℂ) (u : ℝ) :
    (∫ x in (0 : ℝ)..u, Complex.exp (a * (x : ℂ))) = cIntExp a u := by
  unfold cIntExp
  split_ifs with ha
  · subst ha
    simp
  · let F : ℝ → ℂ := fun x => Complex.exp (a * (x : ℂ)) / a
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) u, HasDerivAt F (Complex.exp (a * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => a * (t : ℂ)) a x := by
        simpa using h1.const_mul a
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (a * (t : ℂ)))
          (Complex.exp (a * (x : ℂ)) * a) x := h2.cexp
      have h4 : HasDerivAt F (Complex.exp (a * (x : ℂ)) * a / a) x := h3.div_const a
      rwa [mul_div_cancel_right₀ _ ha] at h4
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (a * (x : ℂ))) volume 0 u :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 u
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring

lemma intervalIntegral_mul_exp_complex {a : ℂ} (ha : a ≠ 0) (u : ℝ) :
    (∫ x in (0 : ℝ)..u, (x : ℂ) * Complex.exp (a * (x : ℂ))) = cIntMulExp a u := by
  unfold cIntMulExp
  let F : ℝ → ℂ := fun x =>
    (x : ℂ) * Complex.exp (a * (x : ℂ)) / a - Complex.exp (a * (x : ℂ)) / a ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt F ((x : ℂ) * Complex.exp (a * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => a * (t : ℂ)) a x := by simpa using h1.const_mul a
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (a * (t : ℂ)))
        (Complex.exp (a * (x : ℂ)) * a) x := h2.cexp
    have hprod : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.exp (a * (t : ℂ)))
        (1 * Complex.exp (a * (x : ℂ)) + (x : ℂ) * (Complex.exp (a * (x : ℂ)) * a)) x :=
      h1.mul hexp
    have hF := (hprod.div_const a).sub (hexp.div_const (a ^ 2))
    have hsimp :
        (1 * Complex.exp (a * (x : ℂ)) + (x : ℂ) * (Complex.exp (a * (x : ℂ)) * a)) / a -
          Complex.exp (a * (x : ℂ)) * a / a ^ 2 = (x : ℂ) * Complex.exp (a * (x : ℂ)) := by
      field_simp [ha]
      ring
    rwa [hsimp] at hF
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) * Complex.exp (a * (x : ℂ))) volume 0 u :=
    (Complex.continuous_ofReal.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Complex.ofReal_zero, zero_mul, zero_div, mul_zero, Complex.exp_zero]
  ring

lemma simplexInt3_eq {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (β : ℝ) :
    (∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
      Complex.exp (a * (z : ℂ) + b * (y : ℂ) + c * (x : ℂ))) = cSimplex3 a b c β := by
  have hinner1 : ∀ z y : ℝ,
      (∫ x in (0 : ℝ)..y, Complex.exp (a * (z : ℂ) + b * (y : ℂ) + c * (x : ℂ))) =
        Complex.exp (a * (z : ℂ)) * (Complex.exp (b * (y : ℂ)) * ((Complex.exp (c * (y : ℂ)) - 1) / c)) := by
    intro z y
    have hsplit : (fun x : ℝ => Complex.exp (a * (z : ℂ) + b * (y : ℂ) + c * (x : ℂ))) =
        fun x : ℝ => Complex.exp (a * (z : ℂ)) * Complex.exp (b * (y : ℂ)) * Complex.exp (c * (x : ℂ)) := by
      ext x; rw [Complex.exp_add, Complex.exp_add]
    rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral_exp_complex]
    simp only [cIntExp, hc, ↓reduceIte]
    ring
  simp_rw [hinner1]
  have hinner2 : ∀ z : ℝ,
      (∫ y in (0 : ℝ)..z,
          Complex.exp (a * (z : ℂ)) *
            (Complex.exp (b * (y : ℂ)) * ((Complex.exp (c * (y : ℂ)) - 1) / c))) =
        Complex.exp (a * (z : ℂ)) * (cIntExp (b + c) z - (Complex.exp (b * (z : ℂ)) - 1) / b) / c := by
    intro z
    have hsplit : (fun y : ℝ => Complex.exp (a * (z : ℂ)) *
          (Complex.exp (b * (y : ℂ)) * ((Complex.exp (c * (y : ℂ)) - 1) / c))) =
        fun y : ℝ => (Complex.exp (a * (z : ℂ)) / c) *
          (Complex.exp ((b + c) * (y : ℂ)) - Complex.exp (b * (y : ℂ))) := by
      ext y
      have he : Complex.exp (b * (y : ℂ)) * Complex.exp (c * (y : ℂ)) =
          Complex.exp ((b + c) * (y : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc Complex.exp (a * (z : ℂ)) *
              (Complex.exp (b * (y : ℂ)) * ((Complex.exp (c * (y : ℂ)) - 1) / c))
          = (Complex.exp (a * (z : ℂ)) / c) *
              (Complex.exp (b * (y : ℂ)) * Complex.exp (c * (y : ℂ)) - Complex.exp (b * (y : ℂ))) := by ring
        _ = (Complex.exp (a * (z : ℂ)) / c) *
              (Complex.exp ((b + c) * (y : ℂ)) - Complex.exp (b * (y : ℂ))) := by rw [he]
    rw [hsplit, intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun y : ℝ => Complex.exp ((b + c) * (y : ℂ))) volume 0 z :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 z
    have hi2 : IntervalIntegrable (fun y : ℝ => Complex.exp (b * (y : ℂ))) volume 0 z :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 z
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral_exp_complex, intervalIntegral_exp_complex]
    simp only [cIntExp, hb, ↓reduceIte]
    ring
  simp_rw [hinner2]
  have hcont_exp : ∀ w : ℂ, IntervalIntegrable (fun z : ℝ => Complex.exp (w * (z : ℂ))) volume 0 β :=
    fun w => (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 β
  have hpart2 :
      (∫ z in (0 : ℝ)..β, Complex.exp (a * (z : ℂ)) * ((Complex.exp (b * (z : ℂ)) - 1) / b)) =
        (cIntExp (a + b) β - cIntExp a β) / b := by
    have hsplit : (fun z : ℝ => Complex.exp (a * (z : ℂ)) * ((Complex.exp (b * (z : ℂ)) - 1) / b)) =
        fun z : ℝ => b⁻¹ * (Complex.exp ((a + b) * (z : ℂ)) - Complex.exp (a * (z : ℂ))) := by
      ext z
      have he : Complex.exp (a * (z : ℂ)) * Complex.exp (b * (z : ℂ)) =
          Complex.exp ((a + b) * (z : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc Complex.exp (a * (z : ℂ)) * ((Complex.exp (b * (z : ℂ)) - 1) / b)
          = b⁻¹ * (Complex.exp (a * (z : ℂ)) * Complex.exp (b * (z : ℂ)) - Complex.exp (a * (z : ℂ))) := by ring
        _ = b⁻¹ * (Complex.exp ((a + b) * (z : ℂ)) - Complex.exp (a * (z : ℂ))) := by rw [he]
    rw [hsplit, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hcont_exp (a + b)) (hcont_exp a),
      intervalIntegral_exp_complex, intervalIntegral_exp_complex]
    ring
  unfold cSimplex3
  split_ifs with hbc
  · have hsplit :
        (fun z : ℝ => Complex.exp (a * (z : ℂ)) *
            (cIntExp (b + c) z - (Complex.exp (b * (z : ℂ)) - 1) / b) / c) =
        fun z : ℝ => c⁻¹ * ((z : ℂ) * Complex.exp (a * (z : ℂ)) -
            Complex.exp (a * (z : ℂ)) * ((Complex.exp (b * (z : ℂ)) - 1) / b)) := by
      ext z
      simp only [cIntExp, hbc, ↓reduceIte]
      ring
    rw [hsplit, intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun z : ℝ => (z : ℂ) * Complex.exp (a * (z : ℂ))) volume 0 β :=
      (Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 β
    have hi2 : IntervalIntegrable
        (fun z : ℝ => Complex.exp (a * (z : ℂ)) * ((Complex.exp (b * (z : ℂ)) - 1) / b)) volume 0 β :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
          continuous_const).div_const b)).intervalIntegrable 0 β
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral_mul_exp_complex ha, hpart2]
    ring
  · have hpart1 :
        (∫ z in (0 : ℝ)..β, Complex.exp (a * (z : ℂ)) * cIntExp (b + c) z) =
          (cIntExp (a + b + c) β - cIntExp a β) / (b + c) := by
      have hsplit : (fun z : ℝ => Complex.exp (a * (z : ℂ)) * cIntExp (b + c) z) =
          fun z : ℝ => (b + c)⁻¹ * (Complex.exp ((a + b + c) * (z : ℂ)) - Complex.exp (a * (z : ℂ))) := by
        ext z
        simp only [cIntExp, hbc, ↓reduceIte]
        have he : Complex.exp (a * (z : ℂ)) * Complex.exp ((b + c) * (z : ℂ)) =
            Complex.exp ((a + b + c) * (z : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc Complex.exp (a * (z : ℂ)) * ((Complex.exp ((b + c) * (z : ℂ)) - 1) / (b + c))
            = (b + c)⁻¹ * (Complex.exp (a * (z : ℂ)) * Complex.exp ((b + c) * (z : ℂ)) -
                Complex.exp (a * (z : ℂ))) := by ring
          _ = (b + c)⁻¹ * (Complex.exp ((a + b + c) * (z : ℂ)) - Complex.exp (a * (z : ℂ))) := by
              rw [he]
      rw [hsplit, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hcont_exp (a + b + c)) (hcont_exp a),
        intervalIntegral_exp_complex, intervalIntegral_exp_complex]
      ring
    have hsplit :
        (fun z : ℝ => Complex.exp (a * (z : ℂ)) *
            (cIntExp (b + c) z - (Complex.exp (b * (z : ℂ)) - 1) / b) / c) =
        fun z : ℝ => c⁻¹ * (Complex.exp (a * (z : ℂ)) * cIntExp (b + c) z -
            Complex.exp (a * (z : ℂ)) * ((Complex.exp (b * (z : ℂ)) - 1) / b)) := by
      ext z; ring
    rw [hsplit, intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable
        (fun z : ℝ => Complex.exp (a * (z : ℂ)) * cIntExp (b + c) z) volume 0 β := by
      simp only [cIntExp, hbc, ↓reduceIte]
      exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
          continuous_const).div_const (b + c))).intervalIntegrable 0 β
    have hi2 : IntervalIntegrable
        (fun z : ℝ => Complex.exp (a * (z : ℂ)) * ((Complex.exp (b * (z : ℂ)) - 1) / b)) volume 0 β :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
          continuous_const).div_const b)).intervalIntegrable 0 β
    rw [intervalIntegral.integral_sub hi1 hi2, hpart1, hpart2]
    ring

/-! ### Exact Atomic Matsubara Green's Function -/

lemma exp_I_dmftMatsubaraFreq_mul_beta {β : ℝ} (hβ : β ≠ 0) (n : ℤ) :
    Complex.exp (Complex.I * (dmftMatsubaraFreq β n : ℂ) * (β : ℂ)) = -1 := by
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have harg : Complex.I * (dmftMatsubaraFreq β n : ℂ) * (β : ℂ) =
      ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) + (Real.pi : ℂ) * Complex.I := by
    unfold dmftMatsubaraFreq
    push_cast
    field_simp [hβc]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

lemma exp_neg_I_dmftMatsubaraFreq_mul_beta {β : ℝ} (hβ : β ≠ 0) (n : ℤ) :
    Complex.exp (-(Complex.I * (dmftMatsubaraFreq β n : ℂ)) * (β : ℂ)) = -1 := by
  have h := exp_I_dmftMatsubaraFreq_mul_beta hβ n
  have harg : -(Complex.I * (dmftMatsubaraFreq β n : ℂ)) * (β : ℂ) =
      -(Complex.I * (dmftMatsubaraFreq β n : ℂ) * (β : ℂ)) := by ring
  rw [harg, Complex.exp_neg, h]
  norm_num

/-- **Exact Matsubara Fourier transform of the Hubbard atomic Green's function:**
    For ALL `U > 0`, ALL `β > 0`, and ALL `n ∈ ℤ` with `ω_n = (2n+1) π / β`:
    - `∫_0^β e^{i ω_n τ} G₀(τ) dτ = i ω_n / ((i ω_n)^2 - (U/2)^2) = -i ω_n / (ω_n^2 + (U/2)^2)`
    - Uniform bound `‖G₀(i ω_n)‖ ≤ 1 / U` for ALL `n ∈ ℤ` and ALL `β > 0`. -/
theorem hubbard_atomic_matsubara_G0 {U β : ℝ} (hU : 0 < U) (hβ : 0 < β) (n : ℤ) :
    let ωn : ℝ := dmftMatsubaraFreq β n
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ωn : ℂ) * (τ : ℂ)) * hubbardG0Tau U β τ) =
      Complex.I * (ωn : ℂ) / ((Complex.I * (ωn : ℂ)) ^ 2 - ((U / 2 : ℝ) : ℂ) ^ 2) ∧
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ωn : ℂ) * (τ : ℂ)) * hubbardG0Tau U β τ) =
      -(Complex.I * (ωn : ℂ)) / (((ωn ^ 2 + (U / 2) ^ 2 : ℝ) : ℂ)) ∧
    ‖∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ωn : ℂ) * (τ : ℂ)) * hubbardG0Tau U β τ‖ ≤
      1 / U := by
  intro ωn
  set v : ℝ := U / 2
  have hv : 0 < v := by positivity
  set Z : ℂ := ((2 * (Real.exp (β * U / 4) + Real.exp (-(β * U / 4))) : ℝ) : ℂ)
  have hZ_ne : Z ≠ 0 := by
    simp only [Z]
    have : 0 < 2 * (Real.exp (β * U / 4) + Real.exp (-(β * U / 4))) := by positivity
    exact_mod_cast this.ne'
  set ep : ℂ := ((Real.exp (β * U / 4) : ℝ) : ℂ)
  set em : ℂ := ((Real.exp (-(β * U / 4)) : ℝ) : ℂ)
  have hsplit : (fun τ : ℝ => Complex.exp (Complex.I * (ωn : ℂ) * (τ : ℂ)) * hubbardG0Tau U β τ) =
      fun τ : ℝ => (-Z⁻¹) *
        (ep * Complex.exp ((Complex.I * (ωn : ℂ) - (v : ℂ)) * (τ : ℂ)) +
         em * Complex.exp ((Complex.I * (ωn : ℂ) + (v : ℂ)) * (τ : ℂ))) := by
    ext τ
    rw [(hubbard_atomic_G0_tau_eq U β τ).1]
    have h1 : Complex.exp (Complex.I * (ωn : ℂ) * (τ : ℂ)) *
        ((Real.exp (β * U / 4 - τ * (U / 2)) : ℝ) : ℂ) =
        ep * Complex.exp ((Complex.I * (ωn : ℂ) - (v : ℂ)) * (τ : ℂ)) := by
      rw [Complex.ofReal_exp]
      simp only [ep, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast [v]; ring
    have h2 : Complex.exp (Complex.I * (ωn : ℂ) * (τ : ℂ)) *
        ((Real.exp (-(β * U / 4) + τ * (U / 2)) : ℝ) : ℂ) =
        em * Complex.exp ((Complex.I * (ωn : ℂ) + (v : ℂ)) * (τ : ℂ)) := by
      rw [Complex.ofReal_exp]
      simp only [em, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast [v]; ring
    have h3 : Complex.exp (Complex.I * (ωn : ℂ) * (τ : ℂ)) *
        ((-(Real.exp (β * U / 4 - τ * (U / 2)) + Real.exp (-(β * U / 4) + τ * (U / 2))) /
          (2 * (Real.exp (β * U / 4) + Real.exp (-(β * U / 4)))) : ℝ) : ℂ) =
        (-Z⁻¹) * (Complex.exp (Complex.I * (ωn : ℂ) * (τ : ℂ)) *
            ((Real.exp (β * U / 4 - τ * (U / 2)) : ℝ) : ℂ) +
          Complex.exp (Complex.I * (ωn : ℂ) * (τ : ℂ)) *
            ((Real.exp (-(β * U / 4) + τ * (U / 2)) : ℝ) : ℂ)) := by
      simp only [Z]; push_cast; ring
    rw [h3, h1, h2]
  have ha1 : Complex.I * (ωn : ℂ) - (v : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have ha2 : Complex.I * (ωn : ℂ) + (v : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hi1 : IntervalIntegrable
      (fun τ : ℝ => ep * Complex.exp ((Complex.I * (ωn : ℂ) - (v : ℂ)) * (τ : ℂ))) volume 0 β :=
    (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 β
  have hi2 : IntervalIntegrable
      (fun τ : ℝ => em * Complex.exp ((Complex.I * (ωn : ℂ) + (v : ℂ)) * (τ : ℂ))) volume 0 β :=
    (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 β
  have hω_exp : Complex.exp (Complex.I * (ωn : ℂ) * (β : ℂ)) = -1 :=
    exp_I_dmftMatsubaraFreq_mul_beta hβ.ne' n
  have hexp1 : ep * Complex.exp ((Complex.I * (ωn : ℂ) - (v : ℂ)) * (β : ℂ)) = -em := by
    have hsub : (Complex.I * (ωn : ℂ) - (v : ℂ)) * (β : ℂ) =
        Complex.I * (ωn : ℂ) * (β : ℂ) + -((β * v : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.exp_add, hω_exp]
    have hadd : ep * Complex.exp (-((β * v : ℝ) : ℂ)) = em := by
      simp only [ep, em, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast [v]; ring
    linear_combination -hadd
  have hexp2 : em * Complex.exp ((Complex.I * (ωn : ℂ) + (v : ℂ)) * (β : ℂ)) = -ep := by
    have hadd_arg : (Complex.I * (ωn : ℂ) + (v : ℂ)) * (β : ℂ) =
        Complex.I * (ωn : ℂ) * (β : ℂ) + ((β * v : ℝ) : ℂ) := by push_cast; ring
    rw [hadd_arg, Complex.exp_add, hω_exp]
    simp only [ep, em, Complex.ofReal_exp]
    have hadd : Complex.exp ((-(β * U / 4) : ℝ) : ℂ) * Complex.exp ((β * v : ℝ) : ℂ) =
        Complex.exp ((β * U / 4 : ℝ) : ℂ) := by
      rw [← Complex.exp_add]; congr 1; push_cast [v]; ring
    linear_combination -hadd
  have hval : (∫ τ in (0 : ℝ)..β,
      Complex.exp (Complex.I * (ωn : ℂ) * (τ : ℂ)) * hubbardG0Tau U β τ) =
      Complex.I * (ωn : ℂ) / ((Complex.I * (ωn : ℂ)) ^ 2 - (v : ℂ) ^ 2) := by
    rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_exp_complex, intervalIntegral_exp_complex]
    simp only [cIntExp, ha1, ha2, ↓reduceIte]
    have hnum : ep * ((Complex.exp ((Complex.I * (ωn : ℂ) - (v : ℂ)) * (β : ℂ)) - 1) /
            (Complex.I * (ωn : ℂ) - (v : ℂ))) +
        em * ((Complex.exp ((Complex.I * (ωn : ℂ) + (v : ℂ)) * (β : ℂ)) - 1) /
            (Complex.I * (ωn : ℂ) + (v : ℂ))) =
        -(ep + em) * (1 / (Complex.I * (ωn : ℂ) - (v : ℂ)) + 1 / (Complex.I * (ωn : ℂ) + (v : ℂ))) := by
      have h1' : ep * (Complex.exp ((Complex.I * (ωn : ℂ) - (v : ℂ)) * (β : ℂ)) - 1) = -(ep + em) := by
        linear_combination hexp1
      have h2' : em * (Complex.exp ((Complex.I * (ωn : ℂ) + (v : ℂ)) * (β : ℂ)) - 1) = -(ep + em) := by
        linear_combination hexp2
      rw [← mul_div_assoc, h1', ← mul_div_assoc, h2']
      ring
    rw [hnum]
    have hZ_eq : Z = 2 * (ep + em) := by simp only [Z, ep, em]; push_cast; ring
    have hden_eq : (Complex.I * (ωn : ℂ)) ^ 2 - (v : ℂ) ^ 2 =
        (Complex.I * (ωn : ℂ) - (v : ℂ)) * (Complex.I * (ωn : ℂ) + (v : ℂ)) := by ring
    have hsum_ne : ep + em ≠ 0 := by
      intro h0
      apply hZ_ne
      rw [hZ_eq, h0, mul_zero]
    rw [hZ_eq, hden_eq]
    field_simp [hsum_ne, ha1, ha2]
    ring
  have hval2 : Complex.I * (ωn : ℂ) / ((Complex.I * (ωn : ℂ)) ^ 2 - (v : ℂ) ^ 2) =
      -(Complex.I * (ωn : ℂ)) / (((ωn ^ 2 + v ^ 2 : ℝ) : ℂ)) := by
    have hd : (Complex.I * (ωn : ℂ)) ^ 2 - (v : ℂ) ^ 2 = -(((ωn ^ 2 + v ^ 2 : ℝ) : ℂ)) := by
      push_cast; rw [mul_pow, Complex.I_sq]; ring
    rw [hd, div_neg, neg_div]
  refine ⟨hval, hval.trans hval2, ?_⟩
  rw [hval.trans hval2, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity : 0 ≤ ωn ^ 2 + v ^ 2)]
  rw [div_le_div_iff₀ (by positivity : 0 < ωn ^ 2 + v ^ 2) hU, one_mul]
  have hsq : 0 ≤ (|ωn| - U / 2) ^ 2 := sq_nonneg _
  have habs : |ωn| ^ 2 = ωn ^ 2 := sq_abs ωn
  nlinarith [show v = U / 2 from rfl]

/-! ### Exact 4-State Connected 4-Point Matsubara Correlators (`K_↑`, `K_↓`) -/

/-- The 4-state time-ordered trace integrand `Tr(e^{-(β-z)H} A e^{-(z-y)H} B e^{-(y-x)H} C e^{-x H} d_↑†)`. -/
def hubbard4ptTrace (U β : ℝ) (A B C : Matrix (Fin 4) (Fin 4) ℂ) (z y x : ℝ) : ℂ :=
  (heat (hubbardH U) ((β - z : ℝ) : ℂ) * A *
    heat (hubbardH U) ((z - y : ℝ) : ℂ) * B *
    heat (hubbardH U) ((y - x : ℝ) : ℂ) * C *
    heat (hubbardH U) (x : ℂ) * hubbardDUpᴴ).trace

/-- Exact 3D simplex integral over `0 < x < y < z < β` for a fixed operator triple `(A, B, C)`
    and Matsubara frequencies `(f0, f1, f2)`. -/
def hubbard4ptSimplexInt (U β : ℝ) (A B C : Matrix (Fin 4) (Fin 4) ℂ) (f0 f1 f2 : ℂ) : ℂ :=
  ∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
    Complex.exp (f0 * (z : ℂ) + f1 * (y : ℂ) + f2 * (x : ℂ)) * hubbard4ptTrace U β A B C z y x

/-- Exact 6-permutation time-ordered 4-point Matsubara integral for spin channel `σ`
    (`O_s = d_σ`, `O_sd = d_σ†`):
    `∑_{π ∈ S_3} sgn(π) ∫_{0<x<y<z<β} e^{f_{π(0)} z + f_{π(1)} y + f_{π(2)} x} Tr(...)`. -/
def hubbard4ptTotal (U β : ℝ) (O_s O_sd : Matrix (Fin 4) (Fin 4) ℂ) (n m : ℤ) : ℂ :=
  let zn : ℂ := Complex.I * (dmftMatsubaraFreq β n : ℂ)
  let zm : ℂ := Complex.I * (dmftMatsubaraFreq β m : ℂ)
  hubbard4ptSimplexInt U β hubbardDUp O_sd O_s zn (-zm) zm
  - hubbard4ptSimplexInt U β hubbardDUp O_s O_sd zn zm (-zm)
  - hubbard4ptSimplexInt U β O_sd hubbardDUp O_s (-zm) zn zm
  + hubbard4ptSimplexInt U β O_sd O_s hubbardDUp (-zm) zm zn
  + hubbard4ptSimplexInt U β O_s hubbardDUp O_sd zm zn (-zm)
  - hubbard4ptSimplexInt U β O_s O_sd hubbardDUp zm (-zm) zn

/-- Exact connected 4-point Matsubara kernel `K_↑(n, m) = ∂G_↑(i ω_n) / ∂Δ_↑(i ω_m)` at `Δ = 0`. -/
def hubbardKernUp (U β : ℝ) (n m : ℤ) : ℂ :=
  let wn : ℝ := dmftMatsubaraFreq β n
  let wm : ℝ := dmftMatsubaraFreq β m
  let G0n : ℂ := -(Complex.I * (wn : ℂ)) / (((wn ^ 2 + (U / 2) ^ 2 : ℝ) : ℂ))
  let G0m : ℂ := -(Complex.I * (wm : ℂ)) / (((wm ^ 2 + (U / 2) ^ 2 : ℝ) : ℂ))
  (hubbard4ptTotal U β hubbardDUp hubbardDUpᴴ n m / hubbardZ0 U β + (β : ℂ) * G0n * G0m) / (β : ℂ)

/-- Exact connected 4-point Matsubara kernel `K_↓(n, m) = ∂G_↑(i ω_n) / ∂Δ_↓(i ω_m)` at `Δ = 0`. -/
def hubbardKernDn (U β : ℝ) (n m : ℤ) : ℂ :=
  let wn : ℝ := dmftMatsubaraFreq β n
  let wm : ℝ := dmftMatsubaraFreq β m
  let G0n : ℂ := -(Complex.I * (wn : ℂ)) / (((wn ^ 2 + (U / 2) ^ 2 : ℝ) : ℂ))
  let G0m : ℂ := -(Complex.I * (wm : ℂ)) / (((wm ^ 2 + (U / 2) ^ 2 : ℝ) : ℂ))
  (hubbard4ptTotal U β hubbardDDn hubbardDDnᴴ n m / hubbardZ0 U β + (β : ℂ) * G0n * G0m) / (β : ℂ)

/-- Spin-symmetric (paramagnetic) DMFT Fréchet kernel `K_para = K_↑ + K_↓`. -/
def hubbardKernPara (U β : ℝ) (n m : ℤ) : ℂ :=
  hubbardKernUp U β n m + hubbardKernDn U β n m

/-- Spin-antisymmetric (Zeeman/magnetic) DMFT Fréchet kernel `K_anti = K_↑ - K_↓`. -/
def hubbardKernAnti (U β : ℝ) (n m : ℤ) : ℂ :=
  hubbardKernUp U β n m - hubbardKernDn U β n m

-- Helper lemmas evaluating the 12 exact 4×4 diagonal-weighted traces
private lemma diag4_trace_eval (a b c d : Fin 4 → ℂ) (A B C : Matrix (Fin 4) (Fin 4) ℂ) :
    (Matrix.diagonal a * A * Matrix.diagonal b * B * Matrix.diagonal c * C *
      Matrix.diagonal d * hubbardDUpᴴ).trace =
      ∑ i : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4,
        a i * A i j * b j * B j k * c k * C k l * d l * hubbardDUpᴴ l i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma trace_up_012 (a b c d : Fin 4 → ℂ) :
    (Matrix.diagonal a * hubbardDUp * Matrix.diagonal b * hubbardDUpᴴ *
      Matrix.diagonal c * hubbardDUp * Matrix.diagonal d * hubbardDUpᴴ).trace =
      a 0 * b 1 * c 0 * d 1 + a 2 * b 3 * c 2 * d 3 := by
  rw [diag4_trace_eval]
  simp [Fin.sum_univ_four, hubbardDUp, Matrix.conjTranspose_apply]

private lemma trace_up_021 (a b c d : Fin 4 → ℂ) :
    (Matrix.diagonal a * hubbardDUp * Matrix.diagonal b * hubbardDUp *
      Matrix.diagonal c * hubbardDUpᴴ * Matrix.diagonal d * hubbardDUpᴴ).trace = 0 := by
  rw [diag4_trace_eval]
  simp [Fin.sum_univ_four, hubbardDUp, Matrix.conjTranspose_apply]

private lemma trace_up_102 (a b c d : Fin 4 → ℂ) :
    (Matrix.diagonal a * hubbardDUpᴴ * Matrix.diagonal b * hubbardDUp *
      Matrix.diagonal c * hubbardDUp * Matrix.diagonal d * hubbardDUpᴴ).trace = 0 := by
  rw [diag4_trace_eval]
  simp [Fin.sum_univ_four, hubbardDUp, Matrix.conjTranspose_apply]

private lemma trace_dn_012 (a b c d : Fin 4 → ℂ) :
    (Matrix.diagonal a * hubbardDUp * Matrix.diagonal b * hubbardDDnᴴ *
      Matrix.diagonal c * hubbardDDn * Matrix.diagonal d * hubbardDUpᴴ).trace =
      a 2 * b 3 * c 1 * d 3 := by
  rw [diag4_trace_eval]
  simp [Fin.sum_univ_four, hubbardDUp, hubbardDDn, Matrix.conjTranspose_apply]

private lemma trace_dn_021 (a b c d : Fin 4 → ℂ) :
    (Matrix.diagonal a * hubbardDUp * Matrix.diagonal b * hubbardDDn *
      Matrix.diagonal c * hubbardDDnᴴ * Matrix.diagonal d * hubbardDUpᴴ).trace =
      a 0 * b 1 * c 3 * d 1 := by
  rw [diag4_trace_eval]
  simp [Fin.sum_univ_four, hubbardDUp, hubbardDDn, Matrix.conjTranspose_apply]

private lemma trace_dn_102 (a b c d : Fin 4 → ℂ) :
    (Matrix.diagonal a * hubbardDDnᴴ * Matrix.diagonal b * hubbardDUp *
      Matrix.diagonal c * hubbardDDn * Matrix.diagonal d * hubbardDUpᴴ).trace =
      -(a 2 * b 0 * c 1 * d 3) := by
  rw [diag4_trace_eval]
  simp [Fin.sum_univ_four, hubbardDUp, hubbardDDn, Matrix.conjTranspose_apply]

private lemma trace_dn_120 (a b c d : Fin 4 → ℂ) :
    (Matrix.diagonal a * hubbardDDnᴴ * Matrix.diagonal b * hubbardDDn *
      Matrix.diagonal c * hubbardDUp * Matrix.diagonal d * hubbardDUpᴴ).trace =
      a 2 * b 0 * c 2 * d 3 := by
  rw [diag4_trace_eval]
  simp [Fin.sum_univ_four, hubbardDUp, hubbardDDn, Matrix.conjTranspose_apply]

private lemma trace_dn_201 (a b c d : Fin 4 → ℂ) :
    (Matrix.diagonal a * hubbardDDn * Matrix.diagonal b * hubbardDUp *
      Matrix.diagonal c * hubbardDDnᴴ * Matrix.diagonal d * hubbardDUpᴴ).trace =
      -(a 0 * b 2 * c 3 * d 1) := by
  rw [diag4_trace_eval]
  simp [Fin.sum_univ_four, hubbardDUp, hubbardDDn, Matrix.conjTranspose_apply]

private lemma trace_dn_210 (a b c d : Fin 4 → ℂ) :
    (Matrix.diagonal a * hubbardDDn * Matrix.diagonal b * hubbardDDnᴴ *
      Matrix.diagonal c * hubbardDUp * Matrix.diagonal d * hubbardDUpᴴ).trace =
      a 0 * b 2 * c 0 * d 1 := by
  rw [diag4_trace_eval]
  simp [Fin.sum_univ_four, hubbardDUp, hubbardDDn, Matrix.conjTranspose_apply]

-- Combine 4 exponential factors from `heat_hubbardH` into one exponential
private lemma hubbard_exp4_combine (U β z y x : ℝ) (i j k l : Fin 4) :
    Complex.exp (-((β - z : ℝ) : ℂ) * (hubbardEig U i : ℂ)) *
      Complex.exp (-((z - y : ℝ) : ℂ) * (hubbardEig U j : ℂ)) *
      Complex.exp (-((y - x : ℝ) : ℂ) * (hubbardEig U k : ℂ)) *
      Complex.exp (-(x : ℂ) * (hubbardEig U l : ℂ)) =
    Complex.exp (-(β : ℂ) * (hubbardEig U i : ℂ)) *
      Complex.exp (((hubbardEig U i - hubbardEig U j : ℝ) : ℂ) * (z : ℂ) +
        ((hubbardEig U j - hubbardEig U k : ℝ) : ℂ) * (y : ℂ) +
        ((hubbardEig U k - hubbardEig U l : ℝ) : ℂ) * (x : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma complex_ne_zero_of_re_ne {w : ℂ} (h : w.re ≠ 0) : w ≠ 0 := by
  intro h0
  rw [h0, Complex.zero_re] at h
  exact h rfl

private lemma simplexInt3_const_mul {c0 a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (β : ℝ) :
    (∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
      c0 * Complex.exp (a * (z : ℂ) + b * (y : ℂ) + c * (x : ℂ))) =
      c0 * cSimplex3 a b c β := by
  simp_rw [intervalIntegral.integral_const_mul]
  rw [simplexInt3_eq ha hb hc β]

private lemma simplexInt3_add {c1 a1 b1 c1' c2 a2 b2 c2' : ℂ}
    (ha1 : a1 ≠ 0) (hb1 : b1 ≠ 0) (hc1 : c1' ≠ 0)
    (ha2 : a2 ≠ 0) (hb2 : b2 ≠ 0) (hc2 : c2' ≠ 0) (β : ℝ) :
    (∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
      (c1 * Complex.exp (a1 * (z : ℂ) + b1 * (y : ℂ) + c1' * (x : ℂ)) +
       c2 * Complex.exp (a2 * (z : ℂ) + b2 * (y : ℂ) + c2' * (x : ℂ)))) =
      c1 * cSimplex3 a1 b1 c1' β + c2 * cSimplex3 a2 b2 c2' β := by
  have hcont_exp : ∀ (w : ℂ) (u : ℝ),
      IntervalIntegrable (fun t : ℝ => Complex.exp (w * (t : ℂ))) volume 0 u :=
    fun w u => (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 u
  have hcont3 : ∀ (k0 p q r : ℂ) (z y : ℝ),
      IntervalIntegrable (fun x : ℝ => k0 * Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ))) volume 0 y :=
    fun k0 p q r z y =>
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable 0 y
  have hstep_x : ∀ z y : ℝ,
      (∫ x in (0 : ℝ)..y,
        (c1 * Complex.exp (a1 * (z : ℂ) + b1 * (y : ℂ) + c1' * (x : ℂ)) +
         c2 * Complex.exp (a2 * (z : ℂ) + b2 * (y : ℂ) + c2' * (x : ℂ)))) =
      (∫ x in (0 : ℝ)..y, c1 * Complex.exp (a1 * (z : ℂ) + b1 * (y : ℂ) + c1' * (x : ℂ))) +
      (∫ x in (0 : ℝ)..y, c2 * Complex.exp (a2 * (z : ℂ) + b2 * (y : ℂ) + c2' * (x : ℂ))) :=
    fun z y => intervalIntegral.integral_add (hcont3 c1 a1 b1 c1' z y) (hcont3 c2 a2 b2 c2' z y)
  simp_rw [hstep_x]
  have hinner_eval : ∀ (k0 p q r : ℂ) (z y : ℝ),
      (∫ x in (0 : ℝ)..y, k0 * Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ))) =
        k0 * Complex.exp (p * (z : ℂ)) * Complex.exp (q * (y : ℂ)) * cIntExp r y := by
    intro k0 p q r z y
    have hs : (fun x : ℝ => k0 * Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ))) =
        fun x : ℝ => (k0 * Complex.exp (p * (z : ℂ)) * Complex.exp (q * (y : ℂ))) * Complex.exp (r * (x : ℂ)) := by
      ext x; rw [Complex.exp_add, Complex.exp_add]; ring
    rw [hs, intervalIntegral.integral_const_mul, intervalIntegral_exp_complex]
  have hinner_cont : ∀ (k0 p q r : ℂ) (z : ℝ),
      Continuous (fun y : ℝ => ∫ x in (0 : ℝ)..y, k0 * Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ))) := by
    intro k0 p q r z
    have heq : (fun y : ℝ => ∫ x in (0 : ℝ)..y, k0 * Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ))) =
        fun y : ℝ => k0 * Complex.exp (p * (z : ℂ)) * Complex.exp (q * (y : ℂ)) * cIntExp r y :=
      funext (hinner_eval k0 p q r z)
    rw [heq]
    unfold cIntExp
    split_ifs
    · exact ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).mul Complex.continuous_ofReal)
    · exact ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).mul
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
          continuous_const).div_const r))
  have hstep_y : ∀ z : ℝ,
      (∫ y in (0 : ℝ)..z,
        ((∫ x in (0 : ℝ)..y, c1 * Complex.exp (a1 * (z : ℂ) + b1 * (y : ℂ) + c1' * (x : ℂ))) +
         (∫ x in (0 : ℝ)..y, c2 * Complex.exp (a2 * (z : ℂ) + b2 * (y : ℂ) + c2' * (x : ℂ))))) =
      (∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y, c1 * Complex.exp (a1 * (z : ℂ) + b1 * (y : ℂ) + c1' * (x : ℂ))) +
      (∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y, c2 * Complex.exp (a2 * (z : ℂ) + b2 * (y : ℂ) + c2' * (x : ℂ))) :=
    fun z => intervalIntegral.integral_add
      ((hinner_cont c1 a1 b1 c1' z).intervalIntegrable 0 z)
      ((hinner_cont c2 a2 b2 c2' z).intervalIntegrable 0 z)
  simp_rw [hstep_y]
  have houter_cont : ∀ (k0 p q r : ℂ), q ≠ 0 → r ≠ 0 →
      Continuous (fun z : ℝ => ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
        k0 * Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ))) := by
    intro k0 p q r hq hr
    have heq : (fun z : ℝ => ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
          k0 * Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ))) =
        fun z : ℝ => k0 * Complex.exp (p * (z : ℂ)) *
          (cIntExp (q + r) z - (Complex.exp (q * (z : ℂ)) - 1) / q) / r := by
      ext z
      have hs1 : ∀ y : ℝ, (∫ x in (0 : ℝ)..y,
          k0 * Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ))) =
          (k0 * Complex.exp (p * (z : ℂ)) / r) *
            (Complex.exp ((q + r) * (y : ℂ)) - Complex.exp (q * (y : ℂ))) := by
        intro y
        rw [hinner_eval]
        simp only [cIntExp, hr, ↓reduceIte]
        have he : Complex.exp (q * (y : ℂ)) * Complex.exp (r * (y : ℂ)) =
            Complex.exp ((q + r) * (y : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
        calc k0 * Complex.exp (p * (z : ℂ)) * Complex.exp (q * (y : ℂ)) *
              ((Complex.exp (r * (y : ℂ)) - 1) / r)
            = (k0 * Complex.exp (p * (z : ℂ)) / r) *
                (Complex.exp (q * (y : ℂ)) * Complex.exp (r * (y : ℂ)) - Complex.exp (q * (y : ℂ))) := by ring
          _ = _ := by rw [he]
      simp_rw [hs1]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hcont_exp (q + r) z) (hcont_exp q z),
        intervalIntegral_exp_complex, intervalIntegral_exp_complex]
      simp only [cIntExp, hq, ↓reduceIte]
      ring
    rw [heq]
    unfold cIntExp
    split_ifs
    · exact (((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).mul
        (Complex.continuous_ofReal.sub (((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).div_const q))).div_const r)
    · exact (((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).mul
        ((((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
          continuous_const).div_const (q + r)).sub (((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).div_const q))).div_const r)
  rw [intervalIntegral.integral_add
    ((houter_cont c1 a1 b1 c1' hb1 hc1).intervalIntegrable 0 β)
    ((houter_cont c2 a2 b2 c2' hb2 hc2).intervalIntegrable 0 β),
    simplexInt3_const_mul ha1 hb1 hc1 β, simplexInt3_const_mul ha2 hb2 hc2 β]

-- Standalone trace lemmas for `hubbard4ptTrace` (fast, zero `congr` on `Matrix.cons_val`)
private lemma hubbardEig_0 (U : ℝ) : hubbardEig U 0 = U / 4 := rfl
private lemma hubbardEig_1 (U : ℝ) : hubbardEig U 1 = -(U / 4) := rfl
private lemma hubbardEig_2 (U : ℝ) : hubbardEig U 2 = -(U / 4) := rfl
private lemma hubbardEig_3 (U : ℝ) : hubbardEig U 3 = U / 4 := rfl

private lemma hubbard4ptTrace_up_012 (U β z y x : ℝ) :
    hubbard4ptTrace U β hubbardDUp hubbardDUpᴴ hubbardDUp z y x =
      Complex.exp ((-(β * U / 4) : ℝ) : ℂ) *
        Complex.exp (((U / 2 : ℝ) : ℂ) * (z : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (y : ℂ) + ((U / 2 : ℝ) : ℂ) * (x : ℂ)) +
      Complex.exp ((β * U / 4 : ℝ) : ℂ) *
        Complex.exp ((-((U / 2 : ℝ) : ℂ)) * (z : ℂ) + ((U / 2 : ℝ) : ℂ) * (y : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (x : ℂ)) := by
  unfold hubbard4ptTrace
  rw [heat_hubbardH, heat_hubbardH, heat_hubbardH, heat_hubbardH, trace_up_012,
    hubbard_exp4_combine, hubbard_exp4_combine,
    hubbardEig_0, hubbardEig_1, hubbardEig_2, hubbardEig_3]
  have e1 : -(β : ℂ) * ((U / 4 : ℝ) : ℂ) = ((-(β * U / 4) : ℝ) : ℂ) := by push_cast; ring
  have e2 : -(β : ℂ) * ((-(U / 4) : ℝ) : ℂ) = ((β * U / 4 : ℝ) : ℂ) := by push_cast; ring
  have e3 : ((U / 4 - -(U / 4) : ℝ) : ℂ) * (z : ℂ) + ((-(U / 4) - U / 4 : ℝ) : ℂ) * (y : ℂ) +
      ((U / 4 - -(U / 4) : ℝ) : ℂ) * (x : ℂ) =
      ((U / 2 : ℝ) : ℂ) * (z : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (y : ℂ) + ((U / 2 : ℝ) : ℂ) * (x : ℂ) := by
    push_cast; ring
  have e4 : ((-(U / 4) - U / 4 : ℝ) : ℂ) * (z : ℂ) + ((U / 4 - -(U / 4) : ℝ) : ℂ) * (y : ℂ) +
      ((-(U / 4) - U / 4 : ℝ) : ℂ) * (x : ℂ) =
      (-((U / 2 : ℝ) : ℂ)) * (z : ℂ) + ((U / 2 : ℝ) : ℂ) * (y : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (x : ℂ) := by
    push_cast; ring
  rw [e1, e2, e3, e4]

private lemma hubbard4ptTrace_up_021 (U β z y x : ℝ) :
    hubbard4ptTrace U β hubbardDUp hubbardDUp hubbardDUpᴴ z y x = 0 := by
  unfold hubbard4ptTrace
  rw [heat_hubbardH, heat_hubbardH, heat_hubbardH, heat_hubbardH]
  exact trace_up_021 _ _ _ _

private lemma hubbard4ptTrace_up_102 (U β z y x : ℝ) :
    hubbard4ptTrace U β hubbardDUpᴴ hubbardDUp hubbardDUp z y x = 0 := by
  unfold hubbard4ptTrace
  rw [heat_hubbardH, heat_hubbardH, heat_hubbardH, heat_hubbardH]
  exact trace_up_102 _ _ _ _

private lemma hubbard4ptTrace_dn_012 (U β z y x : ℝ) :
    hubbard4ptTrace U β hubbardDUp hubbardDDnᴴ hubbardDDn z y x =
      Complex.exp ((β * U / 4 : ℝ) : ℂ) *
        Complex.exp ((-((U / 2 : ℝ) : ℂ)) * (z : ℂ) + ((U / 2 : ℝ) : ℂ) * (y : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (x : ℂ)) := by
  unfold hubbard4ptTrace
  rw [heat_hubbardH, heat_hubbardH, heat_hubbardH, heat_hubbardH, trace_dn_012, hubbard_exp4_combine,
    hubbardEig_1, hubbardEig_2, hubbardEig_3]
  have e2 : -(β : ℂ) * ((-(U / 4) : ℝ) : ℂ) = ((β * U / 4 : ℝ) : ℂ) := by push_cast; ring
  have e4 : ((-(U / 4) - U / 4 : ℝ) : ℂ) * (z : ℂ) + ((U / 4 - -(U / 4) : ℝ) : ℂ) * (y : ℂ) +
      ((-(U / 4) - U / 4 : ℝ) : ℂ) * (x : ℂ) =
      (-((U / 2 : ℝ) : ℂ)) * (z : ℂ) + ((U / 2 : ℝ) : ℂ) * (y : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (x : ℂ) := by
    push_cast; ring
  rw [e2, e4]

private lemma hubbard4ptTrace_dn_021 (U β z y x : ℝ) :
    hubbard4ptTrace U β hubbardDUp hubbardDDn hubbardDDnᴴ z y x =
      Complex.exp ((-(β * U / 4) : ℝ) : ℂ) *
        Complex.exp (((U / 2 : ℝ) : ℂ) * (z : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (y : ℂ) + ((U / 2 : ℝ) : ℂ) * (x : ℂ)) := by
  unfold hubbard4ptTrace
  rw [heat_hubbardH, heat_hubbardH, heat_hubbardH, heat_hubbardH, trace_dn_021, hubbard_exp4_combine,
    hubbardEig_0, hubbardEig_1, hubbardEig_3]
  have e1 : -(β : ℂ) * ((U / 4 : ℝ) : ℂ) = ((-(β * U / 4) : ℝ) : ℂ) := by push_cast; ring
  have e3 : ((U / 4 - -(U / 4) : ℝ) : ℂ) * (z : ℂ) + ((-(U / 4) - U / 4 : ℝ) : ℂ) * (y : ℂ) +
      ((U / 4 - -(U / 4) : ℝ) : ℂ) * (x : ℂ) =
      ((U / 2 : ℝ) : ℂ) * (z : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (y : ℂ) + ((U / 2 : ℝ) : ℂ) * (x : ℂ) := by
    push_cast; ring
  rw [e1, e3]

private lemma hubbard4ptTrace_dn_102 (U β z y x : ℝ) :
    hubbard4ptTrace U β hubbardDDnᴴ hubbardDUp hubbardDDn z y x =
      -(Complex.exp ((β * U / 4 : ℝ) : ℂ) *
        Complex.exp ((-((U / 2 : ℝ) : ℂ)) * (z : ℂ) + ((U / 2 : ℝ) : ℂ) * (y : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (x : ℂ))) := by
  unfold hubbard4ptTrace
  rw [heat_hubbardH, heat_hubbardH, heat_hubbardH, heat_hubbardH, trace_dn_102, hubbard_exp4_combine,
    hubbardEig_0, hubbardEig_1, hubbardEig_2, hubbardEig_3]
  have e2 : -(β : ℂ) * ((-(U / 4) : ℝ) : ℂ) = ((β * U / 4 : ℝ) : ℂ) := by push_cast; ring
  have e4 : ((-(U / 4) - U / 4 : ℝ) : ℂ) * (z : ℂ) + ((U / 4 - -(U / 4) : ℝ) : ℂ) * (y : ℂ) +
      ((-(U / 4) - U / 4 : ℝ) : ℂ) * (x : ℂ) =
      (-((U / 2 : ℝ) : ℂ)) * (z : ℂ) + ((U / 2 : ℝ) : ℂ) * (y : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (x : ℂ) := by
    push_cast; ring
  rw [e2, e4]

private lemma hubbard4ptTrace_dn_120 (U β z y x : ℝ) :
    hubbard4ptTrace U β hubbardDDnᴴ hubbardDDn hubbardDUp z y x =
      Complex.exp ((β * U / 4 : ℝ) : ℂ) *
        Complex.exp ((-((U / 2 : ℝ) : ℂ)) * (z : ℂ) + ((U / 2 : ℝ) : ℂ) * (y : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (x : ℂ)) := by
  unfold hubbard4ptTrace
  rw [heat_hubbardH, heat_hubbardH, heat_hubbardH, heat_hubbardH, trace_dn_120, hubbard_exp4_combine,
    hubbardEig_0, hubbardEig_2, hubbardEig_3]
  have e2 : -(β : ℂ) * ((-(U / 4) : ℝ) : ℂ) = ((β * U / 4 : ℝ) : ℂ) := by push_cast; ring
  have e4 : ((-(U / 4) - U / 4 : ℝ) : ℂ) * (z : ℂ) + ((U / 4 - -(U / 4) : ℝ) : ℂ) * (y : ℂ) +
      ((-(U / 4) - U / 4 : ℝ) : ℂ) * (x : ℂ) =
      (-((U / 2 : ℝ) : ℂ)) * (z : ℂ) + ((U / 2 : ℝ) : ℂ) * (y : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (x : ℂ) := by
    push_cast; ring
  rw [e2, e4]

private lemma hubbard4ptTrace_dn_201 (U β z y x : ℝ) :
    hubbard4ptTrace U β hubbardDDn hubbardDUp hubbardDDnᴴ z y x =
      -(Complex.exp ((-(β * U / 4) : ℝ) : ℂ) *
        Complex.exp (((U / 2 : ℝ) : ℂ) * (z : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (y : ℂ) + ((U / 2 : ℝ) : ℂ) * (x : ℂ))) := by
  unfold hubbard4ptTrace
  rw [heat_hubbardH, heat_hubbardH, heat_hubbardH, heat_hubbardH, trace_dn_201, hubbard_exp4_combine,
    hubbardEig_0, hubbardEig_1, hubbardEig_2, hubbardEig_3]
  have e1 : -(β : ℂ) * ((U / 4 : ℝ) : ℂ) = ((-(β * U / 4) : ℝ) : ℂ) := by push_cast; ring
  have e3 : ((U / 4 - -(U / 4) : ℝ) : ℂ) * (z : ℂ) + ((-(U / 4) - U / 4 : ℝ) : ℂ) * (y : ℂ) +
      ((U / 4 - -(U / 4) : ℝ) : ℂ) * (x : ℂ) =
      ((U / 2 : ℝ) : ℂ) * (z : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (y : ℂ) + ((U / 2 : ℝ) : ℂ) * (x : ℂ) := by
    push_cast; ring
  rw [e1, e3]

private lemma hubbard4ptTrace_dn_210 (U β z y x : ℝ) :
    hubbard4ptTrace U β hubbardDDn hubbardDDnᴴ hubbardDUp z y x =
      Complex.exp ((-(β * U / 4) : ℝ) : ℂ) *
        Complex.exp (((U / 2 : ℝ) : ℂ) * (z : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (y : ℂ) + ((U / 2 : ℝ) : ℂ) * (x : ℂ)) := by
  unfold hubbard4ptTrace
  rw [heat_hubbardH, heat_hubbardH, heat_hubbardH, heat_hubbardH, trace_dn_210, hubbard_exp4_combine,
    hubbardEig_0, hubbardEig_1, hubbardEig_2]
  have e1 : -(β : ℂ) * ((U / 4 : ℝ) : ℂ) = ((-(β * U / 4) : ℝ) : ℂ) := by push_cast; ring
  have e3 : ((U / 4 - -(U / 4) : ℝ) : ℂ) * (z : ℂ) + ((-(U / 4) - U / 4 : ℝ) : ℂ) * (y : ℂ) +
      ((U / 4 - -(U / 4) : ℝ) : ℂ) * (x : ℂ) =
      ((U / 2 : ℝ) : ℂ) * (z : ℂ) + (-((U / 2 : ℝ) : ℂ)) * (y : ℂ) + ((U / 2 : ℝ) : ℂ) * (x : ℂ) := by
    push_cast; ring
  rw [e1, e3]

private lemma hubbard4ptTotal_up_eq {U β : ℝ} (hU : 0 < U) (n m : ℤ) :
    let v : ℂ := ((U / 2 : ℝ) : ℂ)
    let zn : ℂ := Complex.I * (dmftMatsubaraFreq β n : ℂ)
    let zm : ℂ := Complex.I * (dmftMatsubaraFreq β m : ℂ)
    let ep : ℂ := Complex.exp ((β * U / 4 : ℝ) : ℂ)
    let em : ℂ := Complex.exp ((-(β * U / 4) : ℝ) : ℂ)
    hubbard4ptTotal U β hubbardDUp hubbardDUpᴴ n m =
      em * cSimplex3 (v + zn) (-v - zm) (v + zm) β +
      ep * cSimplex3 (-v + zn) (v - zm) (-v + zm) β -
      em * cSimplex3 (v + zm) (-v - zm) (v + zn) β -
      ep * cSimplex3 (-v + zm) (v - zm) (-v + zn) β := by
  intro v zn zm ep em
  have hv_pos : 0 < U / 2 := by positivity
  have hne : ∀ (s : ℝ) (ω : ℝ), s ≠ 0 → (s : ℂ) + Complex.I * (ω : ℂ) ≠ 0 :=
    fun s ω hs => complex_ne_zero_of_re_ne (by simp [hs])
  have hne' : ∀ (s : ℝ) (ω : ℝ), s ≠ 0 → (s : ℂ) - Complex.I * (ω : ℂ) ≠ 0 :=
    fun s ω hs => complex_ne_zero_of_re_ne (by simp [hs])
  have hmv_zn : -v + zn ≠ 0 := by simpa [v, zn] using hne (-(U / 2)) (dmftMatsubaraFreq β n) (neg_ne_zero.mpr hv_pos.ne')
  have hmv_zm : -v + zm ≠ 0 := by simpa [v, zm] using hne (-(U / 2)) (dmftMatsubaraFreq β m) (neg_ne_zero.mpr hv_pos.ne')
  have hmv_mzm : -v - zm ≠ 0 := by simpa [v, zm] using hne' (-(U / 2)) (dmftMatsubaraFreq β m) (neg_ne_zero.mpr hv_pos.ne')
  have hv_zn : v + zn ≠ 0 := hne (U / 2) _ hv_pos.ne'
  have hv_zm : v + zm ≠ 0 := hne (U / 2) _ hv_pos.ne'
  have hv_mzm : v - zm ≠ 0 := hne' (U / 2) _ hv_pos.ne'
  have hmul_dist : ∀ (f0 f1 f2 : ℂ) (z y x : ℝ),
      Complex.exp (f0 * (z : ℂ) + f1 * (y : ℂ) + f2 * (x : ℂ)) *
        (em * Complex.exp (v * (z : ℂ) + -v * (y : ℂ) + v * (x : ℂ)) +
         ep * Complex.exp (-v * (z : ℂ) + v * (y : ℂ) + -v * (x : ℂ))) =
      em * Complex.exp ((v + f0) * (z : ℂ) + (-v + f1) * (y : ℂ) + (v + f2) * (x : ℂ)) +
      ep * Complex.exp ((-v + f0) * (z : ℂ) + (v + f1) * (y : ℂ) + (-v + f2) * (x : ℂ)) := by
    intro f0 f1 f2 z y x
    rw [mul_add]
    congr 1
    · calc Complex.exp (f0 * (z : ℂ) + f1 * (y : ℂ) + f2 * (x : ℂ)) *
              (em * Complex.exp (v * (z : ℂ) + -v * (y : ℂ) + v * (x : ℂ)))
          = em * (Complex.exp (f0 * (z : ℂ) + f1 * (y : ℂ) + f2 * (x : ℂ)) *
              Complex.exp (v * (z : ℂ) + -v * (y : ℂ) + v * (x : ℂ))) := by ring
        _ = em * Complex.exp ((v + f0) * (z : ℂ) + (-v + f1) * (y : ℂ) + (v + f2) * (x : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; ring
    · calc Complex.exp (f0 * (z : ℂ) + f1 * (y : ℂ) + f2 * (x : ℂ)) *
              (ep * Complex.exp (-v * (z : ℂ) + v * (y : ℂ) + -v * (x : ℂ)))
          = ep * (Complex.exp (f0 * (z : ℂ) + f1 * (y : ℂ) + f2 * (x : ℂ)) *
              Complex.exp (-v * (z : ℂ) + v * (y : ℂ) + -v * (x : ℂ))) := by ring
        _ = ep * Complex.exp ((-v + f0) * (z : ℂ) + (v + f1) * (y : ℂ) + (-v + f2) * (x : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; ring
  unfold hubbard4ptTotal hubbard4ptSimplexInt
  simp_rw [hubbard4ptTrace_up_012, hubbard4ptTrace_up_021, hubbard4ptTrace_up_102,
    mul_zero, intervalIntegral.integral_zero, sub_zero, add_zero]
  change (∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
      Complex.exp (zn * (z : ℂ) + (-zm) * (y : ℂ) + zm * (x : ℂ)) *
        (em * Complex.exp (v * (z : ℂ) + -v * (y : ℂ) + v * (x : ℂ)) +
         ep * Complex.exp (-v * (z : ℂ) + v * (y : ℂ) + -v * (x : ℂ)))) -
    (∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
      Complex.exp (zm * (z : ℂ) + (-zm) * (y : ℂ) + zn * (x : ℂ)) *
        (em * Complex.exp (v * (z : ℂ) + -v * (y : ℂ) + v * (x : ℂ)) +
         ep * Complex.exp (-v * (z : ℂ) + v * (y : ℂ) + -v * (x : ℂ)))) = _
  simp_rw [hmul_dist, ← sub_eq_add_neg]
  rw [simplexInt3_add hv_zn hmv_mzm hv_zm hmv_zn hv_mzm hmv_zm β,
    simplexInt3_add hv_zm hmv_mzm hv_zn hmv_zm hv_mzm hmv_zn β]
  ring

private lemma hubbard4ptTotal_dn_eq {U β : ℝ} (hU : 0 < U) (n m : ℤ) :
    let v : ℂ := ((U / 2 : ℝ) : ℂ)
    let zn : ℂ := Complex.I * (dmftMatsubaraFreq β n : ℂ)
    let zm : ℂ := Complex.I * (dmftMatsubaraFreq β m : ℂ)
    let ep : ℂ := Complex.exp ((β * U / 4 : ℝ) : ℂ)
    let em : ℂ := Complex.exp ((-(β * U / 4) : ℝ) : ℂ)
    hubbard4ptTotal U β hubbardDDn hubbardDDnᴴ n m =
      ep * cSimplex3 (-v + zn) (v - zm) (-v + zm) β -
      em * cSimplex3 (v + zn) (-v + zm) (v - zm) β +
      ep * cSimplex3 (-v - zm) (v + zn) (-v + zm) β +
      ep * cSimplex3 (-v - zm) (v + zm) (-v + zn) β -
      em * cSimplex3 (v + zm) (-v + zn) (v - zm) β -
      em * cSimplex3 (v + zm) (-v - zm) (v + zn) β := by
  intro v zn zm ep em
  have hv_pos : 0 < U / 2 := by positivity
  have hne : ∀ (s : ℝ) (ω : ℝ), s ≠ 0 → (s : ℂ) + Complex.I * (ω : ℂ) ≠ 0 :=
    fun s ω hs => complex_ne_zero_of_re_ne (by simp [hs])
  have hne' : ∀ (s : ℝ) (ω : ℝ), s ≠ 0 → (s : ℂ) - Complex.I * (ω : ℂ) ≠ 0 :=
    fun s ω hs => complex_ne_zero_of_re_ne (by simp [hs])
  have hmv_zn : -v + zn ≠ 0 := by simpa [v, zn] using hne (-(U / 2)) (dmftMatsubaraFreq β n) (neg_ne_zero.mpr hv_pos.ne')
  have hmv_zm : -v + zm ≠ 0 := by simpa [v, zm] using hne (-(U / 2)) (dmftMatsubaraFreq β m) (neg_ne_zero.mpr hv_pos.ne')
  have hmv_mzm : -v - zm ≠ 0 := by simpa [v, zm] using hne' (-(U / 2)) (dmftMatsubaraFreq β m) (neg_ne_zero.mpr hv_pos.ne')
  have hv_zn : v + zn ≠ 0 := hne (U / 2) _ hv_pos.ne'
  have hv_zm : v + zm ≠ 0 := hne (U / 2) _ hv_pos.ne'
  have hv_mzm : v - zm ≠ 0 := hne' (U / 2) _ hv_pos.ne'
  have hm_comb : ∀ (f0 f1 f2 c0 p q r : ℂ) (z y x : ℝ),
      Complex.exp (f0 * (z : ℂ) + f1 * (y : ℂ) + f2 * (x : ℂ)) *
        (c0 * Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ))) =
      c0 * Complex.exp ((p + f0) * (z : ℂ) + (q + f1) * (y : ℂ) + (r + f2) * (x : ℂ)) := by
    intro f0 f1 f2 c0 p q r z y x
    calc Complex.exp (f0 * (z : ℂ) + f1 * (y : ℂ) + f2 * (x : ℂ)) *
            (c0 * Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ)))
        = c0 * (Complex.exp (f0 * (z : ℂ) + f1 * (y : ℂ) + f2 * (x : ℂ)) *
            Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ))) := by ring
      _ = c0 * Complex.exp ((p + f0) * (z : ℂ) + (q + f1) * (y : ℂ) + (r + f2) * (x : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; ring
  have hm_comb_neg : ∀ (f0 f1 f2 c0 p q r : ℂ) (z y x : ℝ),
      Complex.exp (f0 * (z : ℂ) + f1 * (y : ℂ) + f2 * (x : ℂ)) *
        (-(c0 * Complex.exp (p * (z : ℂ) + q * (y : ℂ) + r * (x : ℂ)))) =
      (-c0) * Complex.exp ((p + f0) * (z : ℂ) + (q + f1) * (y : ℂ) + (r + f2) * (x : ℂ)) := by
    intro f0 f1 f2 c0 p q r z y x
    rw [mul_neg, hm_comb]; ring
  unfold hubbard4ptTotal hubbard4ptSimplexInt
  simp_rw [hubbard4ptTrace_dn_012, hubbard4ptTrace_dn_021, hubbard4ptTrace_dn_102,
    hubbard4ptTrace_dn_120, hubbard4ptTrace_dn_201, hubbard4ptTrace_dn_210,
    hm_comb, hm_comb_neg, ← sub_eq_add_neg]
  change (∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
      ep * Complex.exp ((-v + zn) * (z : ℂ) + (v - zm) * (y : ℂ) + (-v + zm) * (x : ℂ))) -
    (∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
      em * Complex.exp ((v + zn) * (z : ℂ) + (-v + zm) * (y : ℂ) + (v - zm) * (x : ℂ))) -
    (∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
      (-ep) * Complex.exp ((-v - zm) * (z : ℂ) + (v + zn) * (y : ℂ) + (-v + zm) * (x : ℂ))) +
    (∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
      ep * Complex.exp ((-v - zm) * (z : ℂ) + (v + zm) * (y : ℂ) + (-v + zn) * (x : ℂ))) +
    (∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
      (-em) * Complex.exp ((v + zm) * (z : ℂ) + (-v + zn) * (y : ℂ) + (v - zm) * (x : ℂ))) -
    (∫ z in (0 : ℝ)..β, ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..y,
      em * Complex.exp ((v + zm) * (z : ℂ) + (-v - zm) * (y : ℂ) + (v + zn) * (x : ℂ))) = _
  rw [simplexInt3_const_mul hmv_zn hv_mzm hmv_zm β,
    simplexInt3_const_mul hv_zn hmv_zm hv_mzm β,
    simplexInt3_const_mul hmv_mzm hv_zn hmv_zm β,
    simplexInt3_const_mul hmv_mzm hv_zm hmv_zn β,
    simplexInt3_const_mul hv_zm hmv_zn hv_mzm β,
    simplexInt3_const_mul hv_zm hmv_mzm hv_zn β]
  ring

private lemma matsubara_freq_eq_iff {β : ℝ} (hβ : 0 < β) (n m : ℤ) :
    dmftMatsubaraFreq β n = dmftMatsubaraFreq β m ↔ n = m := by
  unfold dmftMatsubaraFreq
  constructor
  · intro h
    have h1 : ((2 * n + 1 : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by
      have := congrArg (· * β) h
      field_simp [hβ.ne', Real.pi_ne_zero] at this
      exact this
    have h3 : (2 * n + 1 : ℤ) = 2 * m + 1 := by exact_mod_cast h1
    omega
  · intro h; rw [h]

private lemma matsubara_freq_add_eq_zero_iff {β : ℝ} (hβ : 0 < β) (n m : ℤ) :
    dmftMatsubaraFreq β n + dmftMatsubaraFreq β m = 0 ↔ n + m + 1 = 0 := by
  unfold dmftMatsubaraFreq
  constructor
  · intro h
    have h1 : (((2 * n + 1 : ℤ) : ℝ) + ((2 * m + 1 : ℤ) : ℝ)) * Real.pi = 0 := by
      have := congrArg (· * β) h
      field_simp [hβ.ne'] at this
      linarith
    have h2 : ((2 * n + 1 : ℤ) : ℝ) + ((2 * m + 1 : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp h1).resolve_right Real.pi_ne_zero
    have h3 : (2 * n + 1 : ℤ) + (2 * m + 1) = 0 := by exact_mod_cast h2
    omega
  · intro h
    have h3 : (2 * n + 1 : ℤ) + (2 * m + 1) = 0 := by omega
    have h2 : ((2 * n + 1 : ℤ) : ℝ) + ((2 * m + 1 : ℤ) : ℝ) = 0 := by exact_mod_cast h3
    calc ((2 * n + 1 : ℤ) : ℝ) * Real.pi / β + ((2 * m + 1 : ℤ) : ℝ) * Real.pi / β
        = (((2 * n + 1 : ℤ) : ℝ) + ((2 * m + 1 : ℤ) : ℝ)) * Real.pi / β := by ring
      _ = 0 := by rw [h2]; simp

-- Helper to simplify exponentials of `(±v ± zn) * β`
private lemma hubbard_exp_v_zn_beta {U β : ℝ} (hβ : β ≠ 0) (n : ℤ) :
    let v : ℂ := ((U / 2 : ℝ) : ℂ)
    let zn : ℂ := Complex.I * (dmftMatsubaraFreq β n : ℂ)
    let ep : ℂ := Complex.exp ((β * U / 4 : ℝ) : ℂ)
    Complex.exp ((v + zn) * (β : ℂ)) = -(ep ^ 2) ∧
    Complex.exp ((-v + zn) * (β : ℂ)) = -(ep ^ 2)⁻¹ ∧
    Complex.exp ((v - zn) * (β : ℂ)) = -(ep ^ 2) ∧
    Complex.exp ((-v - zn) * (β : ℂ)) = -(ep ^ 2)⁻¹ ∧
    Complex.exp ((-(β * U / 4) : ℝ) : ℂ) = ep⁻¹ := by
  intro v zn ep
  have hzn := exp_I_dmftMatsubaraFreq_mul_beta hβ n
  have hzn' := exp_neg_I_dmftMatsubaraFreq_mul_beta hβ n
  have hep2 : Complex.exp (v * (β : ℂ)) = ep ^ 2 := by
    simp only [ep, v, sq, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hem2 : Complex.exp ((-v) * (β : ℂ)) = (ep ^ 2)⁻¹ := by
    rw [neg_mul, Complex.exp_neg, hep2]
  have hem : Complex.exp ((-(β * U / 4) : ℝ) : ℂ) = ep⁻¹ := by
    simp only [ep, ← Complex.exp_neg, Complex.ofReal_neg]
  refine ⟨?_, ?_, ?_, ?_, hem⟩
  · rw [add_mul, Complex.exp_add, hep2, hzn]; ring
  · rw [add_mul, Complex.exp_add, hem2, hzn]; ring
  · rw [sub_mul, sub_eq_add_neg, Complex.exp_add, hep2, ← neg_mul, hzn']; ring
  · rw [sub_mul, sub_eq_add_neg, Complex.exp_add, hem2, ← neg_mul, hzn']; ring

/-- **Exact closed form of the spin-up 4-point connected Matsubara kernel `K_↑(n, m)`:**
    For ALL `U > 0`, ALL `β > 0`, and ALL `n, m ∈ ℤ`:
    `K_↑(n, m) = δ_{n, m} * (v^2 - ω_n^2) / (ω_n^2 + v^2)^2 - v^2 / ((ω_n^2 + v^2)(ω_m^2 + v^2))`
    where `v = U / 2`. -/
theorem hubbardKernUp_eq {U β : ℝ} (hU : 0 < U) (hβ : 0 < β) (n m : ℤ) :
    let v : ℝ := U / 2
    let wn : ℝ := dmftMatsubaraFreq β n
    let wm : ℝ := dmftMatsubaraFreq β m
    let Dn : ℝ := wn ^ 2 + v ^ 2
    let Dm : ℝ := wm ^ 2 + v ^ 2
    hubbardKernUp U β n m =
      (if n = m then (((v ^ 2 - wn ^ 2) / Dn ^ 2 : ℝ) : ℂ) else 0) -
        ((v ^ 2 / (Dn * Dm) : ℝ) : ℂ) := by
  intro v wn wm Dn Dm
  set vc : ℂ := (v : ℂ)
  set zn : ℂ := Complex.I * (wn : ℂ)
  set zm : ℂ := Complex.I * (wm : ℂ)
  set ep : ℂ := Complex.exp ((β * U / 4 : ℝ) : ℂ) with hep_def
  have hv_pos : 0 < v := by positivity
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hep_ne : ep ≠ 0 := Complex.exp_ne_zero _
  have hZ0 : hubbardZ0 U β = 2 * (ep + ep⁻¹) := by
    rw [(hubbard_atomic_partition_eq U β).1]
    simp only [ep, ← Complex.exp_neg, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  have hZ0_ne : ep + ep⁻¹ ≠ 0 := by
    intro h0
    have hZ := (hubbard_atomic_partition_eq U β).2.2
    have hZeq := (hubbard_atomic_partition_eq U β).2.1
    rw [hZ0, h0, mul_zero] at hZeq
    have hpos : (4 * Real.cosh (β * U / 4) : ℝ) ≠ 0 := hZ.ne'
    exact hpos (by exact_mod_cast hZeq.symm)
  have hDn_c : (Dn : ℂ) = vc ^ 2 - zn ^ 2 := by
    simp only [Dn, vc, zn]; push_cast; rw [mul_pow, Complex.I_sq]; ring
  have hDm_c : (Dm : ℂ) = vc ^ 2 - zm ^ 2 := by
    simp only [Dm, vc, zm]; push_cast; rw [mul_pow, Complex.I_sq]; ring
  have hDn_ne : (Dn : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < Dn).ne'
  have hDm_ne : (Dm : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < Dm).ne'
  have hne_p : ∀ (s : ℝ) (ω : ℝ), s ≠ 0 → (s : ℂ) + Complex.I * (ω : ℂ) ≠ 0 :=
    fun s ω hs => complex_ne_zero_of_re_ne (by simp [hs])
  have hne_m : ∀ (s : ℝ) (ω : ℝ), s ≠ 0 → (s : ℂ) - Complex.I * (ω : ℂ) ≠ 0 :=
    fun s ω hs => complex_ne_zero_of_re_ne (by simp [hs])
  have hvzn : vc + zn ≠ 0 := hne_p v wn hv_pos.ne'
  have hmvzn : -vc + zn ≠ 0 := by simpa using hne_p (-v) wn (neg_ne_zero.mpr hv_pos.ne')
  have hvzm : vc + zm ≠ 0 := hne_p v wm hv_pos.ne'
  have hmvzm : -vc + zm ≠ 0 := by simpa using hne_p (-v) wm (neg_ne_zero.mpr hv_pos.ne')
  have hvmzm : vc - zm ≠ 0 := hne_m v wm hv_pos.ne'
  have hmvmzm : -vc - zm ≠ 0 := by simpa using hne_m (-v) wm (neg_ne_zero.mpr hv_pos.ne')
  obtain ⟨hexp_pzn, hexp_mzn, _, _, hem_eq⟩ := hubbard_exp_v_zn_beta (U := U) hβ.ne' n
  obtain ⟨hexp_pzm, hexp_mzm, hexp_pzm', hexp_mzm', _⟩ := hubbard_exp_v_zn_beta (U := U) hβ.ne' m
  have htot := hubbard4ptTotal_up_eq (β := β) hU n m
  unfold hubbardKernUp
  dsimp only
  rw [htot, hZ0, hem_eq]
  change ((ep⁻¹ * cSimplex3 (vc + zn) (-vc - zm) (vc + zm) β +
      ep * cSimplex3 (-vc + zn) (vc - zm) (-vc + zm) β -
      ep⁻¹ * cSimplex3 (vc + zm) (-vc - zm) (vc + zn) β -
      ep * cSimplex3 (-vc + zm) (vc - zm) (-vc + zn) β) / (2 * (ep + ep⁻¹)) +
      (β : ℂ) * (-(zn) / (Dn : ℂ)) * (-(zm) / (Dm : ℂ))) / (β : ℂ) = _
  have hbc1 : (-vc - zm) + (vc + zm) = 0 := by ring
  have hbc2 : (vc - zm) + (-vc + zm) = 0 := by ring
  have hab3 : (vc + zm) + (-vc - zm) = 0 := by ring
  have hab4 : (-vc + zm) + (vc - zm) = 0 := by ring
  have hab1 : (vc + zn) + (-vc - zm) = zn - zm := by ring
  have hab2 : (-vc + zn) + (vc - zm) = zn - zm := by ring
  have hbc3 : (-vc - zm) + (vc + zn) = zn - zm := by ring
  have hbc4 : (vc - zm) + (-vc + zn) = zn - zm := by ring
  have habc3 : (vc + zm) + (-vc - zm) + (vc + zn) = vc + zn := by ring
  have habc4 : (-vc + zm) + (vc - zm) + (-vc + zn) = -vc + zn := by ring
  by_cases hnm : n = m
  · subst hnm
    have hzm_eq : zm = zn := rfl
    have hdiff0 : zn - zm = 0 := sub_self zn
    simp only [↓reduceIte, cSimplex3, hbc1, hbc2, hbc3, hbc4, hab1, hab2, hab3, hab4, hdiff0,
      cIntMulExp, cIntExp, hvzn, hmvzn, hvzm, hmvzm]
    rw [hexp_pzn, hexp_mzn]
    rw [hDn_c]
    have hDn_c' : vc ^ 2 - zn ^ 2 ≠ 0 := by rwa [← hDn_c]
    have hnum_cast : (((v ^ 2 - wn ^ 2) / Dn ^ 2 : ℝ) : ℂ) - ((v ^ 2 / (Dn * Dn) : ℝ) : ℂ) =
        ((vc ^ 2 + zn ^ 2) / (vc ^ 2 - zn ^ 2) ^ 2) - vc ^ 2 / (vc ^ 2 - zn ^ 2) ^ 2 := by
      push_cast [Dn, vc, zn]
      rw [mul_pow, Complex.I_sq]
      ring_nf
    rw [hnum_cast]
    field_simp [hβc, hep_ne, hZ0_ne, hvzn, hmvzn, hvmzm, hmvmzm, hDn_c']
    ring
  · have hdiff_ne : zn - zm ≠ 0 := by
      intro h0
      have hw : wn = wm := by
        have him := congrArg Complex.im h0
        simp only [zn, zm, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add, Complex.zero_im] at him
        linarith
      exact hnm ((matsubara_freq_eq_iff hβ n m).mp hw)
    have hexp_diff : Complex.exp ((zn - zm) * (β : ℂ)) = 1 := by
      rw [sub_mul, sub_eq_add_neg, Complex.exp_add,
        exp_I_dmftMatsubaraFreq_mul_beta hβ.ne' n, ← neg_mul,
        exp_neg_I_dmftMatsubaraFreq_mul_beta hβ.ne' m]
      norm_num
    simp only [hnm, ↓reduceIte, zero_sub, cSimplex3]
    simp only [habc3, habc4]
    simp only [hbc1, hbc2, hbc3, hbc4, hab1, hab2, hab3, hab4, hdiff_ne,
      ↓reduceIte, cIntMulExp, cIntExp, hvzn, hmvzn, hvzm, hmvzm]
    rw [hexp_pzn, hexp_mzn, hexp_pzm, hexp_mzm, hexp_diff]
    simp only [← hep_def, sub_self, zero_div]
    rw [hDn_c, hDm_c]
    have hrhs : -((v ^ 2 / (Dn * Dm) : ℝ) : ℂ) = -(vc ^ 2 / ((vc ^ 2 - zn ^ 2) * (vc ^ 2 - zm ^ 2))) := by
      push_cast [Dn, Dm, vc, zn, zm]; rw [mul_pow, mul_pow, Complex.I_sq]; ring
    rw [hrhs]
    have hvn_m : vc - zn ≠ 0 := hne_m v wn hv_pos.ne'
    have h1 : -vc + zn = -(vc - zn) := by ring
    have h2 : -vc - zm = -(vc + zm) := by ring
    have h3 : -vc + zm = -(vc - zm) := by ring
    have h4 : vc ^ 2 - zn ^ 2 = (vc + zn) * (vc - zn) := by ring
    have h5 : vc ^ 2 - zm ^ 2 = (vc + zm) * (vc - zm) := by ring
    have h6 : ep + ep⁻¹ = (ep ^ 2 + 1) / ep := by field_simp [hep_ne]
    have hep2_ne : ep ^ 2 + 1 ≠ 0 := by
      intro h0; apply hZ0_ne; rw [h6, h0, zero_div]
    rw [h1, h2, h3, h4, h5, h6]
    field_simp [hβc, hep_ne, hep2_ne, hvzn, hvn_m, hvzm, hvmzm, hdiff_ne]
    ring

/-- **Exact closed form of the spin-down 4-point connected Matsubara kernel `K_↓(n, m)`:**
    For ALL `U > 0`, ALL `β > 0`, and ALL `n, m ∈ ℤ`, with `v = U / 2`, `D_n = ω_n^2 + v^2`,
    and `t = tanh(β v / 2)`:
    `K_↓(n, m) = δ_{n,m} v^2 (1 + t) / D_n^2 - δ_{n+m+1,0} v^2 (1 - t) / D_n^2`
    `          + v^2 t / (D_n D_m) + (2 v / (β D_n D_m)) * (1 - 2 v^2 / D_n - 2 v^2 / D_m)`. -/
theorem hubbardKernDn_eq {U β : ℝ} (hU : 0 < U) (hβ : 0 < β) (n m : ℤ) :
    let v : ℝ := U / 2
    let wn : ℝ := dmftMatsubaraFreq β n
    let wm : ℝ := dmftMatsubaraFreq β m
    let Dn : ℝ := wn ^ 2 + v ^ 2
    let Dm : ℝ := wm ^ 2 + v ^ 2
    let th : ℝ := Real.tanh (β * v / 2)
    hubbardKernDn U β n m =
      (if n = m then ((v ^ 2 * (1 + th) / Dn ^ 2 : ℝ) : ℂ) else 0) -
      (if n + m + 1 = 0 then ((v ^ 2 * (1 - th) / Dn ^ 2 : ℝ) : ℂ) else 0) +
      ((v ^ 2 * th / (Dn * Dm) : ℝ) : ℂ) +
      ((2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm) : ℝ) : ℂ) := by
  intro v wn wm Dn Dm th
  set vc : ℂ := (v : ℂ)
  set zn : ℂ := Complex.I * (wn : ℂ)
  set zm : ℂ := Complex.I * (wm : ℂ)
  set ep : ℂ := Complex.exp ((β * U / 4 : ℝ) : ℂ) with hep_def
  have hv_pos : 0 < v := by positivity
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hep_ne : ep ≠ 0 := Complex.exp_ne_zero _
  have hZ0 : hubbardZ0 U β = 2 * (ep + ep⁻¹) := by
    rw [(hubbard_atomic_partition_eq U β).1]
    simp only [ep, ← Complex.exp_neg, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  have hZ0_ne : ep + ep⁻¹ ≠ 0 := by
    intro h0
    have hZ := (hubbard_atomic_partition_eq U β).2.2
    have hZeq := (hubbard_atomic_partition_eq U β).2.1
    rw [hZ0, h0, mul_zero] at hZeq
    have hpos : (4 * Real.cosh (β * U / 4) : ℝ) ≠ 0 := hZ.ne'
    exact hpos (by exact_mod_cast hZeq.symm)
  have hth_c : (th : ℂ) = (ep - ep⁻¹) / (ep + ep⁻¹) := by
    simp only [th, v, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, ep]
    have harg : β * (U / 2) / 2 = β * U / 4 := by ring
    rw [harg, ← Complex.exp_neg]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_ofNat,
      Complex.ofReal_exp, Complex.ofReal_neg]
    have hpos : Complex.exp ((β * U / 4 : ℝ) : ℂ) + Complex.exp (-((β * U / 4 : ℝ) : ℂ)) ≠ 0 := by
      have hne : ep + ep⁻¹ ≠ 0 := hZ0_ne
      simpa only [ep, ← Complex.exp_neg] using hne
    field_simp [hpos]
  have hDn_c : (Dn : ℂ) = vc ^ 2 - zn ^ 2 := by
    simp only [Dn, vc, zn]; push_cast; rw [mul_pow, Complex.I_sq]; ring
  have hDm_c : (Dm : ℂ) = vc ^ 2 - zm ^ 2 := by
    simp only [Dm, vc, zm]; push_cast; rw [mul_pow, Complex.I_sq]; ring
  have hDn_ne : (Dn : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < Dn).ne'
  have hDm_ne : (Dm : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < Dm).ne'
  have hDn_c' : vc ^ 2 - zn ^ 2 ≠ 0 := by rwa [← hDn_c]
  have hDm_c' : vc ^ 2 - zm ^ 2 ≠ 0 := by rwa [← hDm_c]
  have hne_p : ∀ (s : ℝ) (ω : ℝ), s ≠ 0 → (s : ℂ) + Complex.I * (ω : ℂ) ≠ 0 :=
    fun s ω hs => complex_ne_zero_of_re_ne (by simp [hs])
  have hne_m : ∀ (s : ℝ) (ω : ℝ), s ≠ 0 → (s : ℂ) - Complex.I * (ω : ℂ) ≠ 0 :=
    fun s ω hs => complex_ne_zero_of_re_ne (by simp [hs])
  have hvzn : vc + zn ≠ 0 := hne_p v wn hv_pos.ne'
  have hmvzn : -vc + zn ≠ 0 := by simpa using hne_p (-v) wn (neg_ne_zero.mpr hv_pos.ne')
  have hvzm : vc + zm ≠ 0 := hne_p v wm hv_pos.ne'
  have hmvzm : -vc + zm ≠ 0 := by simpa using hne_p (-v) wm (neg_ne_zero.mpr hv_pos.ne')
  have hvmzm : vc - zm ≠ 0 := hne_m v wm hv_pos.ne'
  have hmvmzm : -vc - zm ≠ 0 := by simpa using hne_m (-v) wm (neg_ne_zero.mpr hv_pos.ne')
  obtain ⟨hexp_pzn, hexp_mzn, _, _, hem_eq⟩ := hubbard_exp_v_zn_beta (U := U) hβ.ne' n
  obtain ⟨hexp_pzm, hexp_mzm, hexp_pzm', hexp_mzm', _⟩ := hubbard_exp_v_zn_beta (U := U) hβ.ne' m
  have hexp_diff : Complex.exp ((zn - zm) * (β : ℂ)) = 1 := by
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add,
      exp_I_dmftMatsubaraFreq_mul_beta hβ.ne' n, ← neg_mul,
      exp_neg_I_dmftMatsubaraFreq_mul_beta hβ.ne' m]
    norm_num
  have hexp_sum : Complex.exp ((zn + zm) * (β : ℂ)) = 1 := by
    rw [add_mul, Complex.exp_add,
      exp_I_dmftMatsubaraFreq_mul_beta hβ.ne' n,
      exp_I_dmftMatsubaraFreq_mul_beta hβ.ne' m]
    norm_num
  have htot := hubbard4ptTotal_dn_eq (β := β) hU n m
  unfold hubbardKernDn
  dsimp only
  rw [htot, hZ0, hem_eq]
  change ((ep * cSimplex3 (-vc + zn) (vc - zm) (-vc + zm) β -
      ep⁻¹ * cSimplex3 (vc + zn) (-vc + zm) (vc - zm) β +
      ep * cSimplex3 (-vc - zm) (vc + zn) (-vc + zm) β +
      ep * cSimplex3 (-vc - zm) (vc + zm) (-vc + zn) β -
      ep⁻¹ * cSimplex3 (vc + zm) (-vc + zn) (vc - zm) β -
      ep⁻¹ * cSimplex3 (vc + zm) (-vc - zm) (vc + zn) β) / (2 * (ep + ep⁻¹)) +
      (β : ℂ) * (-(zn) / (Dn : ℂ)) * (-(zm) / (Dm : ℂ))) / (β : ℂ) = _
  -- Rewrite sums of exponents for all 6 paths
  have e_bc1 : (vc - zm) + (-vc + zm) = 0 := by ring
  have e_ab1 : (-vc + zn) + (vc - zm) = zn - zm := by ring
  have e_bc2 : (-vc + zm) + (vc - zm) = 0 := by ring
  have e_ab2 : (vc + zn) + (-vc + zm) = zn + zm := by ring
  have e_bc3 : (vc + zn) + (-vc + zm) = zn + zm := by ring
  have e_ab3 : (-vc - zm) + (vc + zn) = zn - zm := by ring
  have e_abc3 : (-vc - zm) + (vc + zn) + (-vc + zm) = -vc + zn := by ring
  have e_bc4 : (vc + zm) + (-vc + zn) = zn + zm := by ring
  have e_ab4 : (-vc - zm) + (vc + zm) = 0 := by ring
  have e_abc4 : (-vc - zm) + (vc + zm) + (-vc + zn) = -vc + zn := by ring
  have e_bc5 : (-vc + zn) + (vc - zm) = zn - zm := by ring
  have e_ab5 : (vc + zm) + (-vc + zn) = zn + zm := by ring
  have e_abc5 : (vc + zm) + (-vc + zn) + (vc - zm) = vc + zn := by ring
  have e_bc6 : (-vc - zm) + (vc + zn) = zn - zm := by ring
  have e_ab6 : (vc + zm) + (-vc - zm) = 0 := by ring
  have e_abc6 : (vc + zm) + (-vc - zm) + (vc + zn) = vc + zn := by ring
  have hvn_m : vc - zn ≠ 0 := hne_m v wn hv_pos.ne'
  have h1 : -vc + zn = -(vc - zn) := by ring
  have h2 : -vc - zm = -(vc + zm) := by ring
  have h3 : -vc + zm = -(vc - zm) := by ring
  have h4 : vc ^ 2 - zn ^ 2 = (vc + zn) * (vc - zn) := by ring
  have h5 : vc ^ 2 - zm ^ 2 = (vc + zm) * (vc - zm) := by ring
  have h6 : ep + ep⁻¹ = (ep ^ 2 + 1) / ep := by field_simp [hep_ne]
  have h7 : ep - ep⁻¹ = (ep ^ 2 - 1) / ep := by field_simp [hep_ne]
  have hep2_ne : ep ^ 2 + 1 ≠ 0 := by
    intro h0; apply hZ0_ne; rw [h6, h0, zero_div]
  have hth_ep : (th : ℂ) = (ep ^ 2 - 1) / (ep ^ 2 + 1) := by
    rw [hth_c, h6, h7]; field_simp [hep_ne, hep2_ne]
  have h_term1 : ((v ^ 2 * (1 + th) / Dn ^ 2 : ℝ) : ℂ) =
      vc ^ 2 * (1 + (ep ^ 2 - 1) / (ep ^ 2 + 1)) / ((vc + zn) * (vc - zn)) ^ 2 := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_one, hth_ep, hDn_c, h4]; rfl
  have h_term2 : ((v ^ 2 * (1 - th) / Dn ^ 2 : ℝ) : ℂ) =
      vc ^ 2 * (1 - (ep ^ 2 - 1) / (ep ^ 2 + 1)) / ((vc + zn) * (vc - zn)) ^ 2 := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_one, hth_ep, hDn_c, h4]; rfl
  have h_term3 : ((v ^ 2 * th / (Dn * Dm) : ℝ) : ℂ) =
      vc ^ 2 * ((ep ^ 2 - 1) / (ep ^ 2 + 1)) / (((vc + zn) * (vc - zn)) * ((vc + zm) * (vc - zm))) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      hth_ep, hDn_c, hDm_c, h4, h5]; rfl
  have h_term4 : ((2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm) : ℝ) : ℂ) =
      2 * vc / ((β : ℂ) * ((vc + zn) * (vc - zn)) * ((vc + zm) * (vc - zm))) *
        (1 - 2 * vc ^ 2 / ((vc + zn) * (vc - zn)) - 2 * vc ^ 2 / ((vc + zm) * (vc - zm))) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat, hDn_c, hDm_c, h4, h5]; rfl
  by_cases hnm : n = m
  · subst hnm
    have hnot_opp : ¬ (n + n + 1 = 0) := by omega
    have hdiff0 : zn - zm = 0 := sub_self zn
    have hsum_ne : zn + zm ≠ 0 := by
      intro h0
      have hw : wn + wn = 0 := by
        have him := congrArg Complex.im h0
        simp only [zn, zm, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add, Complex.zero_im] at him
        exact him
      exact hnot_opp ((matsubara_freq_add_eq_zero_iff hβ n n).mp hw)
    simp only [↓reduceIte, hnot_opp, sub_zero, cSimplex3]
    simp only [e_abc3, e_abc4, e_abc5, e_abc6]
    simp only [e_bc1, e_ab1, e_bc2, e_ab2, e_ab3, e_bc4, e_ab4,
      e_ab6, hdiff0, hsum_ne, ↓reduceIte,
      cIntMulExp, cIntExp, hvzn, hmvzn, hvzm, hmvmzm]
    rw [hexp_pzn, hexp_mzn, hexp_mzm', hexp_sum]
    simp only [← hep_def, sub_self, zero_div]
    rw [h_term1, h_term3, h_term4, hDn_c, h1, h2, h4, h6]
    have hzn_ne : zn ≠ 0 := by
      have hzm_eq : zm = zn := rfl
      intro h0; apply hsum_ne; rw [hzm_eq, h0, add_zero]
    field_simp [hβc, hep_ne, hep2_ne, hvzn, hvn_m, hsum_ne, hzn_ne]
    ring
  · have hdiff_ne : zn - zm ≠ 0 := by
      intro h0
      have hw : wn = wm := by
        have him := congrArg Complex.im h0
        simp only [zn, zm, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add, Complex.zero_im] at him
        linarith
      exact hnm ((matsubara_freq_eq_iff hβ n m).mp hw)
    by_cases hopp : n + m + 1 = 0
    · have hsum0 : zn + zm = 0 := by
        have hw : wn + wm = 0 := (matsubara_freq_add_eq_zero_iff hβ n m).mpr hopp
        have hwc : (wn : ℂ) + (wm : ℂ) = 0 := by exact_mod_cast hw
        calc zn + zm = Complex.I * ((wn : ℂ) + (wm : ℂ)) := by ring
          _ = 0 := by rw [hwc, mul_zero]
      have hzm_eq : zm = -zn := eq_neg_of_add_eq_zero_right hsum0
      simp only [hnm, hopp, ↓reduceIte, zero_sub, cSimplex3]
      simp only [e_abc3, e_abc4, e_abc5, e_abc6]
      simp only [e_bc1, e_ab1, e_bc2, e_ab2, e_ab3, e_bc4, e_ab4,
        e_ab6, hdiff_ne, hsum0, ↓reduceIte,
        cIntMulExp, cIntExp, hvzn, hmvzn, hvzm, hmvmzm]
      rw [hexp_pzn, hexp_mzn, hexp_pzm, hexp_mzm', hexp_diff]
      simp only [← hep_def, sub_self, zero_div]
      rw [h_term2, h_term3, h_term4, hDn_c, hDm_c, h1, h2, h3, h4, h5, h6]
      have hzm1 : vc + zm = vc - zn := by rw [hzm_eq]; ring
      have hzm2 : vc - zm = vc + zn := by rw [hzm_eq]; ring
      have hzm3 : zn - zm = 2 * zn := by rw [hzm_eq]; ring
      have h2zn_ne : 2 * zn ≠ 0 := by rwa [← hzm3]
      have hzn_ne : zn ≠ 0 := by
        intro h0; apply h2zn_ne; rw [h0, mul_zero]
      rw [hzm1, hzm2, hzm3]
      rw [hzm_eq]
      field_simp [hβc, hep_ne, hep2_ne, hvzn, hvn_m, h2zn_ne, hzn_ne]
      ring
    · have hsum_ne : zn + zm ≠ 0 := by
        intro h0
        have hw : wn + wm = 0 := by
          have him := congrArg Complex.im h0
          simp only [zn, zm, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add, Complex.zero_im] at him
          exact him
        exact hopp ((matsubara_freq_add_eq_zero_iff hβ n m).mp hw)
      simp only [hnm, hopp, ↓reduceIte, zero_sub, cSimplex3]
      simp only [e_abc3, e_abc4, e_abc5, e_abc6]
      simp only [e_bc1, e_ab1, e_bc2, e_ab2, e_ab3, e_bc4, e_ab4,
        e_ab6, hdiff_ne, hsum_ne, ↓reduceIte,
        cIntMulExp, cIntExp, hvzn, hmvzn, hvzm, hmvmzm]
      rw [hexp_pzn, hexp_mzn, hexp_pzm, hexp_mzm', hexp_diff, hexp_sum]
      simp only [← hep_def, sub_self, zero_div]
      rw [h_term3, h_term4, hDn_c, hDm_c, h1, h2, h3, h4, h5, h6]
      field_simp [hβc, hep_ne, hep2_ne, hvzn, hvn_m, hvzm, hvmzm, hdiff_ne, hsum_ne]
      ring

/-! ### Elementary Matsubara Lorentzian Sum Bounds (ALL `β > 0, v > 0`) -/

private lemma integral_inv_sq_add_sq {v : ℝ} (hv : 0 < v) (a b : ℝ) :
    (∫ x in a..b, 1 / (x ^ 2 + v ^ 2)) = (Real.arctan (b / v) - Real.arctan (a / v)) / v := by
  let F : ℝ → ℝ := fun x => Real.arctan (x / v) / v
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (1 / (x ^ 2 + v ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / v) (1 / v) x := (hasDerivAt_id x).div_const v
    have h2 : HasDerivAt (fun t : ℝ => Real.arctan (t / v))
        ((1 + (x / v) ^ 2)⁻¹ * (1 / v)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (x / v)).comp x h1
    have h3 := h2.div_const v
    have hsimp : (1 + (x / v) ^ 2)⁻¹ * (1 / v) / v = 1 / (x ^ 2 + v ^ 2) := by
      have hden : 0 < x ^ 2 + v ^ 2 := by positivity
      have hden2 : 0 < 1 + (x / v) ^ 2 := by positivity
      field_simp [hv.ne', hden.ne', hden2.ne']
      ring
    rwa [hsimp] at h3
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (x ^ 2 + v ^ 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine Continuous.continuousOn ?_
    exact continuous_const.div ((continuous_pow 2).add continuous_const) (fun x => (by positivity : 0 < x ^ 2 + v ^ 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

/-- **Uniform upper and lower bounds on the fermionic Matsubara Lorentzian sum**
    `∑_{m ∈ ℤ} 1 / (ω_m^2 + v^2)` for ALL `β > 0, v > 0`:
    1. Summability over `ℤ`,
    2. Upper bound `∑'_{m ∈ ℤ} 1 / (ω_m^2 + v^2) ≤ β / v` for ALL `β > 0, v > 0`,
    3. Lower bound `β / (4 v) ≤ ∑'_{m ∈ ℤ} 1 / (ω_m^2 + v^2)` whenever `π ≤ β v`. -/
theorem matsubara_lorentzian_tsum_bounds {β v : ℝ} (hβ : 0 < β) (hv : 0 < v) :
    Summable (fun m : ℤ => 1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) ∧
    (∑' m : ℤ, 1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) ≤ β / v ∧
    (Real.pi ≤ β * v → β / (4 * v) ≤ ∑' m : ℤ, 1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) := by
  let g : ℕ → ℝ := fun k => 1 / ((dmftMatsubaraFreq β (k : ℤ)) ^ 2 + v ^ 2)
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k => by positivity
  have hf_cont : Continuous (fun x : ℝ => 1 / (x ^ 2 + v ^ 2)) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) (fun x => (by positivity : 0 < x ^ 2 + v ^ 2).ne')
  have hf_anti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → 1 / (y ^ 2 + v ^ 2) ≤ 1 / (x ^ 2 + v ^ 2) := by
    intro x y hx hxy
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  -- Partial sum upper bound `∑_{k=0}^{N-1} g k ≤ β / (2 v)`
  have hnat_ub : ∀ N : ℕ, (∑ k ∈ Finset.range N, g k) ≤ β / (2 * v) := by
    intro N
    cases N with
    | zero => simp; positivity
    | succ M =>
      have hstep0 : g 0 ≤ (β / Real.pi) * ∫ x in (0 : ℝ)..(Real.pi / β), 1 / (x ^ 2 + v ^ 2) := by
        have hle : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / β), g 0 ≤ 1 / (x ^ 2 + v ^ 2) := by
          intro x hx
          have hω0 : dmftMatsubaraFreq β ((0 : ℕ) : ℤ) = Real.pi / β := by
            unfold dmftMatsubaraFreq; simp
          simp only [g, hω0]
          exact hf_anti hx.1 hx.2
        have hint := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ Real.pi / β)
          intervalIntegrable_const (hf_cont.intervalIntegrable (μ := volume) _ _) hle
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
        have hpos : 0 < Real.pi / β := div_pos Real.pi_pos hβ
        have hdiv : g 0 ≤ (∫ x in (0 : ℝ)..(Real.pi / β), 1 / (x ^ 2 + v ^ 2)) / (Real.pi / β) :=
          (le_div_iff₀ hpos).mpr (by linarith)
        calc g 0 ≤ (∫ x in (0 : ℝ)..(Real.pi / β), 1 / (x ^ 2 + v ^ 2)) / (Real.pi / β) := hdiv
          _ = (β / Real.pi) * ∫ x in (0 : ℝ)..(Real.pi / β), 1 / (x ^ 2 + v ^ 2) := by
              field_simp [hβ.ne', Real.pi_ne_zero]
      have hstep_k : ∀ k : ℕ,
          g (k + 1) ≤ (β / Real.pi) *
            ∫ x in (((2 * k + 1 : ℕ) : ℝ) * Real.pi / β)..(((2 * k + 3 : ℕ) : ℝ) * Real.pi / β),
              1 / (x ^ 2 + v ^ 2) := by
        intro k
        set a : ℝ := ((2 * k + 1 : ℕ) : ℝ) * Real.pi / β
        set b : ℝ := ((2 * k + 3 : ℕ) : ℝ) * Real.pi / β
        have hab : a ≤ b := by
          simp only [a, b]; gcongr; linarith
        have hba : b - a = 2 * Real.pi / β := by
          simp only [a, b]; push_cast; ring
        have hω : dmftMatsubaraFreq β ((k + 1 : ℕ) : ℤ) = b := by
          unfold dmftMatsubaraFreq
          simp only [b]; push_cast; ring
        have hle : ∀ x ∈ Set.Icc a b, g (k + 1) ≤ 1 / (x ^ 2 + v ^ 2) := by
          intro x hx
          simp only [g, hω]
          have ha0 : 0 ≤ a := by positivity
          exact hf_anti (ha0.trans hx.1) hx.2
        have hint := intervalIntegral.integral_mono_on hab
          intervalIntegrable_const (hf_cont.intervalIntegrable (μ := volume) _ _) hle
        rw [intervalIntegral.integral_const, hba, smul_eq_mul] at hint
        have hpos : 0 < 2 * Real.pi / β := by positivity
        have h1 : g (k + 1) ≤ (β / (2 * Real.pi)) * ∫ x in a..b, 1 / (x ^ 2 + v ^ 2) := by
          have hdiv : g (k + 1) ≤ (∫ x in a..b, 1 / (x ^ 2 + v ^ 2)) / (2 * Real.pi / β) :=
            (le_div_iff₀ hpos).mpr (by linarith)
          calc g (k + 1) ≤ (∫ x in a..b, 1 / (x ^ 2 + v ^ 2)) / (2 * Real.pi / β) := hdiv
            _ = (β / (2 * Real.pi)) * ∫ x in a..b, 1 / (x ^ 2 + v ^ 2) := by
                field_simp [hβ.ne', Real.pi_ne_zero]
        have hint_nn : 0 ≤ ∫ x in a..b, 1 / (x ^ 2 + v ^ 2) :=
          intervalIntegral.integral_nonneg hab (fun x _ => by positivity)
        have hcoef : β / (2 * Real.pi) ≤ β / Real.pi := by
          have : 0 < β / Real.pi := by positivity
          linarith [show β / (2 * Real.pi) = (β / Real.pi) / 2 by ring]
        exact h1.trans (mul_le_mul_of_nonneg_right hcoef hint_nn)
      have htele : ∀ m : ℕ,
          (∑ k ∈ Finset.range (m + 1), g k) ≤
            (β / Real.pi) * ∫ x in (0 : ℝ)..(((2 * m + 1 : ℕ) : ℝ) * Real.pi / β),
              1 / (x ^ 2 + v ^ 2) := by
        intro m
        induction m with
        | zero => simpa using hstep0
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable (μ := volume) (0 : ℝ) (((2 * m + 1 : ℕ) : ℝ) * Real.pi / β))
            (hf_cont.intervalIntegrable (μ := volume) (((2 * m + 1 : ℕ) : ℝ) * Real.pi / β)
              (((2 * m + 3 : ℕ) : ℝ) * Real.pi / β))
          have hidx : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
          rw [hidx, ← hsplit, mul_add]
          exact add_le_add ih (hstep_k m)
      have hfinal := htele M
      rw [integral_inv_sq_add_sq hv, zero_div, Real.arctan_zero, sub_zero] at hfinal
      have harctan : Real.arctan ((((2 * M + 1 : ℕ) : ℝ) * Real.pi / β) / v) ≤ Real.pi / 2 :=
        (Real.arctan_lt_pi_div_two _).le
      calc ∑ k ∈ Finset.range (M + 1), g k
          ≤ (β / Real.pi) * (Real.arctan ((((2 * M + 1 : ℕ) : ℝ) * Real.pi / β) / v) / v) := hfinal
        _ ≤ (β / Real.pi) * ((Real.pi / 2) / v) := by gcongr
        _ = β / (2 * v) := by field_simp [Real.pi_ne_zero, hv.ne']
  have hg_sum : Summable g := summable_of_sum_range_le hg_nn hnat_ub
  have hg_tsum_le : (∑' k : ℕ, g k) ≤ β / (2 * v) :=
    hg_sum.tsum_le_of_sum_range_le hnat_ub
  -- Symmetry `ω_{-1 - k} = -ω_k`, so `f (-1 - k) = g k`
  have hsym : ∀ k : ℕ,
      1 / ((dmftMatsubaraFreq β (-(k : ℤ) - 1)) ^ 2 + v ^ 2) = g k := by
    intro k
    simp only [g, dmftMatsubaraFreq]
    have hneg : ((2 * (-(k : ℤ) - 1) + 1 : ℤ) : ℝ) = -(((2 * (k : ℤ) + 1 : ℤ) : ℝ)) := by
      push_cast; ring
    rw [hneg, neg_mul, neg_div, neg_sq]
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k : ℕ => (k : ℤ)) (fun k : ℕ => -(k : ℤ) - 1)
      invFun := fun m : ℤ => if 0 ≤ m then Sum.inl m.toNat else Sum.inr (-m - 1).toNat
      left_inv := fun s => by
        cases s with
        | inl k => simp
        | inr k =>
          have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) - 1 := by omega
          have hval : -(-(k : ℤ) - 1) - 1 = (k : ℤ) := by omega
          simp only [Sum.elim_inr, hneg, ↓reduceIte, hval, Int.toNat_natCast]
      right_inv := fun m => by
        by_cases hm : 0 ≤ m
        · simp only [hm, ↓reduceIte, Sum.elim_inl]
          omega
        · simp only [hm, ↓reduceIte, Sum.elim_inr]
          omega }
  have hcomp_pt : ∀ c : ℕ ⊕ ℕ,
      1 / ((dmftMatsubaraFreq β (e c)) ^ 2 + v ^ 2) = Sum.elim g g c := fun c => by
    cases c with
    | inl k => rfl
    | inr k => exact hsym k
  have hcomp : (fun m : ℤ => 1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) ∘ e =
      Sum.elim g g := funext hcomp_pt
  have hf_sum : Summable (fun m : ℤ => 1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) := by
    rw [← e.summable_iff, hcomp]
    exact Summable.sum (Sum.elim g g) hg_sum hg_sum
  have htsum_eq : (∑' m : ℤ, 1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) = 2 * ∑' k : ℕ, g k := by
    rw [← e.tsum_eq]
    simp_rw [hcomp_pt]
    rw [Summable.tsum_sum (f := Sum.elim g g) hg_sum hg_sum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  refine ⟨hf_sum, ?_, ?_⟩
  · rw [htsum_eq]
    have : 2 * (β / (2 * v)) = β / v := by ring
    linarith
  · intro hπ
    -- Lower bound: `(2 π / β) * g k ≥ ∫_{(2k+1)π/β}^{(2k+3)π/β} 1 / (x^2 + v^2) dx`
    have hstep_lb : ∀ k : ℕ,
        (β / (2 * Real.pi)) *
          ∫ x in (((2 * k + 1 : ℕ) : ℝ) * Real.pi / β)..(((2 * k + 3 : ℕ) : ℝ) * Real.pi / β),
            1 / (x ^ 2 + v ^ 2) ≤ g k := by
      intro k
      set a : ℝ := ((2 * k + 1 : ℕ) : ℝ) * Real.pi / β
      set b : ℝ := ((2 * k + 3 : ℕ) : ℝ) * Real.pi / β
      have hab : a ≤ b := by simp only [a, b]; gcongr; linarith
      have hba : b - a = 2 * Real.pi / β := by simp only [a, b]; push_cast; ring
      have hω : dmftMatsubaraFreq β (k : ℤ) = a := by
        unfold dmftMatsubaraFreq; simp only [a]; push_cast; ring
      have hle : ∀ x ∈ Set.Icc a b, 1 / (x ^ 2 + v ^ 2) ≤ g k := by
        intro x hx
        simp only [g, hω]
        exact hf_anti (by positivity) hx.1
      have hint := intervalIntegral.integral_mono_on hab (hf_cont.intervalIntegrable (μ := volume) _ _)
        intervalIntegrable_const hle
      rw [intervalIntegral.integral_const, hba, smul_eq_mul] at hint
      have hpos : 0 < 2 * Real.pi / β := by positivity
      have hdiv : (∫ x in a..b, 1 / (x ^ 2 + v ^ 2)) / (2 * Real.pi / β) ≤ g k :=
        (div_le_iff₀ hpos).mpr (by linarith)
      calc (β / (2 * Real.pi)) * ∫ x in a..b, 1 / (x ^ 2 + v ^ 2)
          = (∫ x in a..b, 1 / (x ^ 2 + v ^ 2)) / (2 * Real.pi / β) := by
              field_simp [hβ.ne', Real.pi_ne_zero]
        _ ≤ g k := hdiv
    have htele_lb : ∀ N : ℕ,
        (β / (2 * Real.pi)) *
          ((Real.arctan ((((2 * N + 1 : ℕ) : ℝ) * Real.pi / β) / v) -
            Real.arctan ((Real.pi / β) / v)) / v) ≤
          ∑ k ∈ Finset.range N, g k := by
      intro N
      have hsum_int : ∀ m : ℕ,
          (β / (2 * Real.pi)) *
            ∫ x in (Real.pi / β)..(((2 * m + 1 : ℕ) : ℝ) * Real.pi / β),
              1 / (x ^ 2 + v ^ 2) ≤ ∑ k ∈ Finset.range m, g k := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable (μ := volume) (Real.pi / β) (((2 * m + 1 : ℕ) : ℝ) * Real.pi / β))
            (hf_cont.intervalIntegrable (μ := volume) (((2 * m + 1 : ℕ) : ℝ) * Real.pi / β)
              (((2 * m + 3 : ℕ) : ℝ) * Real.pi / β))
          have hidx : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
          rw [hidx, ← hsplit, mul_add]
          exact add_le_add ih (hstep_lb m)
      have h1 := hsum_int N
      rwa [integral_inv_sq_add_sq hv] at h1
    -- Pass to the limit `N → ∞`: `arctan((2N+1)π/(β v)) → π / 2`
    have htend_arg : Tendsto (fun N : ℕ => (((2 * N + 1 : ℕ) : ℝ) * Real.pi / β) / v) atTop atTop := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ => (2 * Real.pi / (β * v)) * (N : ℝ) + Real.pi / (β * v)) atTop atTop :=
        (h1.const_mul_atTop (by positivity : 0 < 2 * Real.pi / (β * v))).atTop_add tendsto_const_nhds
      refine h2.congr fun N => ?_
      push_cast; field_simp [hβ.ne', hv.ne']
    have htend_atan : Tendsto (fun N : ℕ =>
        Real.arctan ((((2 * N + 1 : ℕ) : ℝ) * Real.pi / β) / v)) atTop (nhds (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp htend_arg
    have htend_lhs : Tendsto (fun N : ℕ =>
        (β / (2 * Real.pi)) *
          ((Real.arctan ((((2 * N + 1 : ℕ) : ℝ) * Real.pi / β) / v) -
            Real.arctan ((Real.pi / β) / v)) / v))
        atTop (nhds ((β / (2 * Real.pi)) * ((Real.pi / 2 - Real.arctan ((Real.pi / β) / v)) / v))) :=
      (((htend_atan.sub tendsto_const_nhds).div_const v).const_mul (β / (2 * Real.pi)))
    have hlim_le : (β / (2 * Real.pi)) * ((Real.pi / 2 - Real.arctan ((Real.pi / β) / v)) / v) ≤
        ∑' k : ℕ, g k :=
      le_of_tendsto_of_tendsto htend_lhs hg_sum.hasSum.tendsto_sum_nat
        (Filter.Eventually.of_forall htele_lb)
    have hatan_le : Real.arctan ((Real.pi / β) / v) ≤ Real.pi / 4 := by
      have harg_le1 : (Real.pi / β) / v ≤ 1 := by
        rw [div_le_one hv, div_le_iff₀ hβ]
        linarith
      calc Real.arctan ((Real.pi / β) / v) ≤ Real.arctan 1 := Real.arctan_mono harg_le1
        _ = Real.pi / 4 := Real.arctan_one
    have hnat_lb : β / (8 * v) ≤ ∑' k : ℕ, g k := by
      have h1 : β / (8 * v) = (β / (2 * Real.pi)) * ((Real.pi / 2 - Real.pi / 4) / v) := by
        field_simp [Real.pi_ne_zero, hv.ne']; ring
      rw [h1]
      refine le_trans ?_ hlim_le
      gcongr
    rw [htsum_eq]
    have : 2 * (β / (8 * v)) = β / (4 * v) := by ring
    linarith

/-! ### Exact Curie Cancellation and All-Temperature Paramagnetic Mott Contraction -/

private lemma beta_v_one_sub_tanh_le {x : ℝ} (hx : 0 < x) :
    x * (1 - Real.tanh (x / 2)) ≤ 2 / 3 := by
  have hexp_ge : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx.le 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h1sub : 1 - Real.tanh (x / 2) = 2 / (Real.exp x + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp (x / 2) + Real.exp (-(x / 2)) := by positivity
    have hsq : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    have hinv : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hden_pos : 0 < Real.exp x + 1 := by positivity
    field_simp [hpos.ne', hden_pos.ne']
    have hcalc : (Real.exp (x / 2) + Real.exp (-(x / 2)) - (Real.exp (x / 2) - Real.exp (-(x / 2)))) *
        (Real.exp x + 1) =
        2 * Real.exp (-(x / 2)) * (Real.exp (x / 2) * Real.exp (x / 2) + 1) := by
      rw [hsq]; ring
    rw [hcalc]
    linear_combination 2 * Real.exp (x / 2) * hinv
  rw [h1sub]
  have hden_pos : 0 < Real.exp x + 1 := by positivity
  rw [mul_div_assoc', div_le_iff₀ hden_pos]
  nlinarith [sq_nonneg (x - 2)]

/-- **Exact Curie Cancellation Theorem (`hubbard_mott_curie_cancellation`).**
    For the 4-state half-filled Hubbard atomic impurity `H_imp = U (n_↑ - 1/2)(n_↓ - 1/2)` (`U > 0`):
    1. **Spin-symmetric (paramagnetic) channel `K_para = K_↑ + K_↓`:**
       The `O(1)` rank-1 Curie terms `-v^2/(D_n D_m)` and `+v^2/(D_n D_m)` cancel identically,
       leaving only the exponentially suppressed factor `-(v^2 (1 - tanh(β v/2))) / (D_n D_m)`
       and gapped `1 / D_n` terms; hence `K_para(n, ·)` is summable and
       `∑'_{m ∈ ℤ} ‖K_para U β n m‖ ≤ 40 / U^2` **UNIFORMLY FOR ALL `β > 0` and ALL `n ∈ ℤ`**.
    2. **Spin-antisymmetric (Zeeman/magnetic) channel `K_anti = K_↑ - K_↓`:**
       The spin-1/2 doublet `{|↑⟩, |↓⟩}` produces a coherent rank-1 Curie term
       `-v^2 (1 + tanh(β v/2)) / (D_n D_m) = -2 v^2 / ((1 + e^{-β v}) D_n D_m)`
       whose `ℓ¹_m` norm at `n = 0` diverges linearly in `β`:
       `β / (10 * U) ≤ ∑'_{m ∈ ℤ} ‖K_anti U β 0 m‖` whenever `200 ≤ β * U`. -/
theorem hubbard_mott_curie_cancellation {U β : ℝ} (hU : 0 < U) (hβ : 0 < β) :
    (∀ n : ℤ,
      Summable (fun m : ℤ => ‖hubbardKernPara U β n m‖) ∧
      (∑' m : ℤ, ‖hubbardKernPara U β n m‖) ≤ 40 / U ^ 2) ∧
    (200 ≤ β * U →
      Summable (fun m : ℤ => ‖hubbardKernAnti U β 0 m‖) ∧
      β / (10 * U) ≤ ∑' m : ℤ, ‖hubbardKernAnti U β 0 m‖) := by
  set v : ℝ := U / 2
  have hv : 0 < v := by positivity
  set th : ℝ := Real.tanh (β * v / 2)
  have hth_pos : 0 < th := by
    simp only [th, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  have hth_lt1 : th < 1 := by
    simp only [th]
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-(β * v / 2))]
  obtain ⟨hlor_sum, hlor_ub, hlor_lb⟩ := matsubara_lorentzian_tsum_bounds hβ hv
  -- Part 1: Paramagnetic channel uniform bound
  have hpara : ∀ n : ℤ,
      Summable (fun m : ℤ => ‖hubbardKernPara U β n m‖) ∧
      (∑' m : ℤ, ‖hubbardKernPara U β n m‖) ≤ 40 / U ^ 2 := by
    intro n
    set wn : ℝ := dmftMatsubaraFreq β n
    set Dn : ℝ := wn ^ 2 + v ^ 2
    have hDn_pos : 0 < Dn := by positivity
    have hDn_ge : v ^ 2 ≤ Dn := by simp only [Dn]; linarith [sq_nonneg wn]
    -- Pointwise decomposition of `‖hubbardKernPara U β n m‖`
    let f1 : ℤ → ℝ := fun m => if n = m then (2 + th) / v ^ 2 else 0
    let f2 : ℤ → ℝ := fun m => if n + m + 1 = 0 then (1 - th) / v ^ 2 else 0
    let f3 : ℤ → ℝ := fun m =>
      (v ^ 2 * (1 - th) / Dn + 6 * v / (β * Dn)) * (1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2))
    have hpt_le : ∀ m : ℤ, ‖hubbardKernPara U β n m‖ ≤ f1 m + f2 m + f3 m := by
      intro m
      set wm : ℝ := dmftMatsubaraFreq β m
      set Dm : ℝ := wm ^ 2 + v ^ 2
      have hDm_pos : 0 < Dm := by positivity
      have hDm_ge : v ^ 2 ≤ Dm := by simp only [Dm]; linarith [sq_nonneg wm]
      have hker : hubbardKernPara U β n m =
          (((if n = m then ((2 + th) * v ^ 2 - wn ^ 2) / Dn ^ 2 else 0) -
            (if n + m + 1 = 0 then v ^ 2 * (1 - th) / Dn ^ 2 else 0) -
            v ^ 2 * (1 - th) / (Dn * Dm) +
            2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm) : ℝ) : ℂ) := by
        unfold hubbardKernPara
        rw [hubbardKernUp_eq hU hβ n m, hubbardKernDn_eq hU hβ n m]
        change ((if n = m then (((v ^ 2 - wn ^ 2) / Dn ^ 2 : ℝ) : ℂ) else 0) -
            ((v ^ 2 / (Dn * Dm) : ℝ) : ℂ)) +
          ((if n = m then ((v ^ 2 * (1 + th) / Dn ^ 2 : ℝ) : ℂ) else 0) -
            (if n + m + 1 = 0 then ((v ^ 2 * (1 - th) / Dn ^ 2 : ℝ) : ℂ) else 0) +
            ((v ^ 2 * th / (Dn * Dm) : ℝ) : ℂ) +
            ((2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm) : ℝ) : ℂ)) = _
        split_ifs <;> push_cast <;> ring
      rw [hker, Complex.norm_real, Real.norm_eq_abs]
      have hb1 : |if n = m then ((2 + th) * v ^ 2 - wn ^ 2) / Dn ^ 2 else 0| ≤ f1 m := by
        simp only [f1]
        split_ifs
        · rw [abs_div, abs_of_pos (sq_pos_of_pos hDn_pos)]
          have habs : |(2 + th) * v ^ 2 - wn ^ 2| ≤ (2 + th) * Dn := by
            rw [abs_le]
            constructor <;> simp only [Dn] <;> nlinarith [sq_nonneg wn, sq_nonneg v, hth_pos]
          calc |(2 + th) * v ^ 2 - wn ^ 2| / Dn ^ 2
              ≤ ((2 + th) * Dn) / Dn ^ 2 := div_le_div_of_nonneg_right habs (sq_nonneg Dn)
            _ = (2 + th) / Dn := by field_simp [hDn_pos.ne']
            _ ≤ (2 + th) / v ^ 2 := div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hv) hDn_ge
        · simp
      have hb2 : |if n + m + 1 = 0 then v ^ 2 * (1 - th) / Dn ^ 2 else 0| ≤ f2 m := by
        simp only [f2]
        split_ifs
        · rw [abs_of_nonneg (by positivity : 0 ≤ v ^ 2 * (1 - th) / Dn ^ 2)]
          have h1 : v ^ 2 / Dn ^ 2 ≤ 1 / v ^ 2 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hDn_pos) (sq_pos_of_pos hv), one_mul]
            nlinarith [sq_nonneg v]
          calc v ^ 2 * (1 - th) / Dn ^ 2 = (1 - th) * (v ^ 2 / Dn ^ 2) := by ring
            _ ≤ (1 - th) * (1 / v ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
            _ = (1 - th) / v ^ 2 := by ring
        · simp
      have hb3 : |-(v ^ 2 * (1 - th) / (Dn * Dm)) +
          2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm)| ≤ f3 m := by
        have htri := abs_add_le (-(v ^ 2 * (1 - th) / (Dn * Dm)))
          (2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm))
        have ht1 : |-(v ^ 2 * (1 - th) / (Dn * Dm))| = (v ^ 2 * (1 - th) / Dn) * (1 / Dm) := by
          rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ v ^ 2 * (1 - th) / (Dn * Dm))]
          ring
        have hfac : |1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm| ≤ 3 := by
          have ha : v ^ 2 / Dn ≤ 1 := (div_le_one hDn_pos).mpr hDn_ge
          have hb : v ^ 2 / Dm ≤ 1 := (div_le_one hDm_pos).mpr hDm_ge
          have ha0 : 0 ≤ v ^ 2 / Dn := by positivity
          have hb0 : 0 ≤ v ^ 2 / Dm := by positivity
          rw [mul_div_assoc, mul_div_assoc, abs_le]
          constructor <;> linarith
        have ht2 : |2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm)| ≤
            (6 * v / (β * Dn)) * (1 / Dm) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * v / (β * Dn * Dm))]
          calc 2 * v / (β * Dn * Dm) * |1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm|
              ≤ 2 * v / (β * Dn * Dm) * 3 :=
                mul_le_mul_of_nonneg_left hfac (by positivity)
            _ = (6 * v / (β * Dn)) * (1 / Dm) := by ring
        simp only [f3, wm, Dm]
        linarith
      have htri_all :
          |(if n = m then ((2 + th) * v ^ 2 - wn ^ 2) / Dn ^ 2 else 0) -
            (if n + m + 1 = 0 then v ^ 2 * (1 - th) / Dn ^ 2 else 0) -
            v ^ 2 * (1 - th) / (Dn * Dm) +
            2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm)| ≤
          |if n = m then ((2 + th) * v ^ 2 - wn ^ 2) / Dn ^ 2 else 0| +
          |if n + m + 1 = 0 then v ^ 2 * (1 - th) / Dn ^ 2 else 0| +
          |-(v ^ 2 * (1 - th) / (Dn * Dm)) +
            2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm)| := by
        have heq :
            (if n = m then ((2 + th) * v ^ 2 - wn ^ 2) / Dn ^ 2 else 0) -
              (if n + m + 1 = 0 then v ^ 2 * (1 - th) / Dn ^ 2 else 0) -
              v ^ 2 * (1 - th) / (Dn * Dm) +
              2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm) =
            ((if n = m then ((2 + th) * v ^ 2 - wn ^ 2) / Dn ^ 2 else 0) -
              (if n + m + 1 = 0 then v ^ 2 * (1 - th) / Dn ^ 2 else 0)) +
            (-(v ^ 2 * (1 - th) / (Dn * Dm)) +
              2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm)) := by ring
        rw [heq]
        have h1 := abs_add_le
          ((if n = m then ((2 + th) * v ^ 2 - wn ^ 2) / Dn ^ 2 else 0) -
            (if n + m + 1 = 0 then v ^ 2 * (1 - th) / Dn ^ 2 else 0))
          (-(v ^ 2 * (1 - th) / (Dn * Dm)) +
            2 * v / (β * Dn * Dm) * (1 - 2 * v ^ 2 / Dn - 2 * v ^ 2 / Dm))
        have h2 := abs_sub
          (if n = m then ((2 + th) * v ^ 2 - wn ^ 2) / Dn ^ 2 else 0)
          (if n + m + 1 = 0 then v ^ 2 * (1 - th) / Dn ^ 2 else 0)
        linarith
      linarith
    have hs1 : Summable f1 := by
      have : f1 = fun m => if m = n then (2 + th) / v ^ 2 else 0 := by ext m; simp only [f1, eq_comm]
      rw [this]; exact (hasSum_ite_eq n _).summable
    have hs2 : Summable f2 := by
      have : f2 = fun m => if m = -n - 1 then (1 - th) / v ^ 2 else 0 := by
        ext m; simp only [f2]
        have : n + m + 1 = 0 ↔ m = -n - 1 := by omega
        simp [this]
      rw [this]; exact (hasSum_ite_eq (-n - 1) _).summable
    have hs3 : Summable f3 := hlor_sum.mul_left _
    have hmaj_sum : Summable (fun m => f1 m + f2 m + f3 m) := (hs1.add hs2).add hs3
    have hnorm_sum : Summable (fun m => ‖hubbardKernPara U β n m‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le hmaj_sum
    refine ⟨hnorm_sum, ?_⟩
    have htsum_le : (∑' m : ℤ, ‖hubbardKernPara U β n m‖) ≤
        (∑' m : ℤ, f1 m) + (∑' m : ℤ, f2 m) + (∑' m : ℤ, f3 m) := by
      calc ∑' m : ℤ, ‖hubbardKernPara U β n m‖
          ≤ ∑' m : ℤ, (f1 m + f2 m + f3 m) := hnorm_sum.tsum_le_tsum hpt_le hmaj_sum
        _ = (∑' m : ℤ, (f1 m + f2 m)) + (∑' m : ℤ, f3 m) := (hs1.add hs2).tsum_add hs3
        _ = (∑' m : ℤ, f1 m) + (∑' m : ℤ, f2 m) + (∑' m : ℤ, f3 m) := by rw [hs1.tsum_add hs2]
    have ht1 : (∑' m : ℤ, f1 m) = (2 + th) / v ^ 2 := by
      have : f1 = fun m => if m = n then (2 + th) / v ^ 2 else 0 := by ext m; simp only [f1, eq_comm]
      rw [this, tsum_ite_eq]
    have ht2 : (∑' m : ℤ, f2 m) = (1 - th) / v ^ 2 := by
      have : f2 = fun m => if m = -n - 1 then (1 - th) / v ^ 2 else 0 := by
        ext m; simp only [f2]
        have : n + m + 1 = 0 ↔ m = -n - 1 := by omega
        simp [this]
      rw [this, tsum_ite_eq]
    have ht3 : (∑' m : ℤ, f3 m) ≤ (2 / 3 + 6) / v ^ 2 := by
      simp only [f3, tsum_mul_left]
      have hcoef_nn : 0 ≤ v ^ 2 * (1 - th) / Dn + 6 * v / (β * Dn) := by
        have : 0 ≤ 1 - th := by linarith
        positivity
      have hmul : (v ^ 2 * (1 - th) / Dn + 6 * v / (β * Dn)) *
          (∑' m : ℤ, 1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) ≤
          (v ^ 2 * (1 - th) / Dn + 6 * v / (β * Dn)) * (β / v) :=
        mul_le_mul_of_nonneg_left hlor_ub hcoef_nn
      have hsimp : (v ^ 2 * (1 - th) / Dn + 6 * v / (β * Dn)) * (β / v) =
          (β * v * (1 - th) + 6) / Dn := by
        field_simp [hβ.ne', hv.ne', hDn_pos.ne']
      have hcurie : β * v * (1 - th) ≤ 2 / 3 := beta_v_one_sub_tanh_le (by positivity)
      calc (v ^ 2 * (1 - th) / Dn + 6 * v / (β * Dn)) *
              (∑' m : ℤ, 1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2))
          ≤ (β * v * (1 - th) + 6) / Dn := hmul.trans_eq hsimp
        _ ≤ (2 / 3 + 6) / Dn := div_le_div_of_nonneg_right (by linarith) hDn_pos.le
        _ ≤ (2 / 3 + 6) / v ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hv) hDn_ge
    have h40 : 40 / U ^ 2 = 10 / v ^ 2 := by simp only [v]; field_simp [hU.ne']; ring
    have hsum_num : (2 + th) / v ^ 2 + (1 - th) / v ^ 2 + (2 / 3 + 6) / v ^ 2 ≤ 10 / v ^ 2 := by
      have heq : (2 + th) / v ^ 2 + (1 - th) / v ^ 2 + (2 / 3 + 6) / v ^ 2 = (29 / 3) / v ^ 2 := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg v)
    rw [h40]; linarith
  -- Part 2: Spin-antisymmetric Curie divergence at `n = 0` when `200 ≤ β * U`
  refine ⟨hpara, ?_⟩
  intro hβU
  have hβv : 100 ≤ β * v := by simp only [v]; linarith
  have hπ_le : Real.pi ≤ β * v := by linarith [Real.pi_lt_four]
  have hlb := hlor_lb hπ_le
  set w0 : ℝ := dmftMatsubaraFreq β 0
  set D0 : ℝ := w0 ^ 2 + v ^ 2
  have hD0_pos : 0 < D0 := by positivity
  have hD0_ge : v ^ 2 ≤ D0 := by simp only [D0]; linarith [sq_nonneg w0]
  have hD0_le : D0 ≤ 2 * v ^ 2 := by
    have hw0 : w0 = Real.pi / β := by simp [w0, dmftMatsubaraFreq]
    have hw0_le : w0 ≤ v := by
      rw [hw0, div_le_iff₀ hβ]; linarith [Real.pi_lt_four]
    have hw0_nn : 0 ≤ w0 := by rw [hw0]; positivity
    simp only [D0]
    nlinarith
  -- Summability of `‖hubbardKernAnti U β 0 m‖`
  have hanti_sum : Summable (fun m : ℤ => ‖hubbardKernAnti U β 0 m‖) := by
    let g_maj : ℤ → ℝ := fun m =>
      (if (0 : ℤ) = m then 4 / v ^ 2 else 0) +
      (if (0 : ℤ) + m + 1 = 0 then 1 / v ^ 2 else 0) +
      (2 * v ^ 2 / D0 + 6 * v / (β * D0)) * (1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2))
    have hmaj : Summable g_maj := by
      have s1 : Summable (fun m : ℤ => if (0 : ℤ) = m then 4 / v ^ 2 else 0) := by
        have : (fun m : ℤ => if (0 : ℤ) = m then 4 / v ^ 2 else 0) =
            fun m : ℤ => if m = 0 then 4 / v ^ 2 else 0 := by ext m; simp [eq_comm]
        rw [this]; exact (hasSum_ite_eq (0 : ℤ) _).summable
      have s2 : Summable (fun m : ℤ => if (0 : ℤ) + m + 1 = 0 then 1 / v ^ 2 else 0) := by
        have : (fun m : ℤ => if (0 : ℤ) + m + 1 = 0 then 1 / v ^ 2 else 0) =
            fun m : ℤ => if m = -1 then 1 / v ^ 2 else 0 := by
          ext m
          exact if_congr (by omega : ((0 : ℤ) + m + 1 = 0) ↔ m = -1) rfl rfl
        rw [this]; exact (hasSum_ite_eq (-1 : ℤ) _).summable
      exact (s1.add s2).add (hlor_sum.mul_left _)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hmaj
    set wm : ℝ := dmftMatsubaraFreq β m
    set Dm : ℝ := wm ^ 2 + v ^ 2
    have hDm_pos : 0 < Dm := by positivity
    have hDm_ge : v ^ 2 ≤ Dm := by simp only [Dm]; linarith [sq_nonneg wm]
    have hker : hubbardKernAnti U β 0 m =
        (((if (0 : ℤ) = m then (-(th * v ^ 2) - w0 ^ 2) / D0 ^ 2 else 0) +
          (if (0 : ℤ) + m + 1 = 0 then v ^ 2 * (1 - th) / D0 ^ 2 else 0) -
          v ^ 2 * (1 + th) / (D0 * Dm) -
          2 * v / (β * D0 * Dm) * (1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm) : ℝ) : ℂ) := by
      unfold hubbardKernAnti
      rw [hubbardKernUp_eq hU hβ 0 m, hubbardKernDn_eq hU hβ 0 m]
      change ((if (0 : ℤ) = m then (((v ^ 2 - w0 ^ 2) / D0 ^ 2 : ℝ) : ℂ) else 0) -
          ((v ^ 2 / (D0 * Dm) : ℝ) : ℂ)) -
        ((if (0 : ℤ) = m then ((v ^ 2 * (1 + th) / D0 ^ 2 : ℝ) : ℂ) else 0) -
          (if (0 : ℤ) + m + 1 = 0 then ((v ^ 2 * (1 - th) / D0 ^ 2 : ℝ) : ℂ) else 0) +
          ((v ^ 2 * th / (D0 * Dm) : ℝ) : ℂ) +
          ((2 * v / (β * D0 * Dm) * (1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm) : ℝ) : ℂ)) = _
      split_ifs <;> push_cast <;> ring
    rw [hker, Complex.norm_real, Real.norm_eq_abs]
    have ha1 : |if (0 : ℤ) = m then (-(th * v ^ 2) - w0 ^ 2) / D0 ^ 2 else 0| ≤
        if (0 : ℤ) = m then 4 / v ^ 2 else 0 := by
      split_ifs
      · rw [abs_div, abs_of_pos (sq_pos_of_pos hD0_pos)]
        have : |-(th * v ^ 2) - w0 ^ 2| ≤ 4 * D0 := by
          rw [abs_le]; constructor <;> simp only [D0] <;> nlinarith [sq_nonneg w0, sq_nonneg v]
        calc |-(th * v ^ 2) - w0 ^ 2| / D0 ^ 2 ≤ (4 * D0) / D0 ^ 2 :=
              div_le_div_of_nonneg_right this (sq_nonneg D0)
          _ = 4 / D0 := by field_simp [hD0_pos.ne']
          _ ≤ 4 / v ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hv) hD0_ge
      · simp
    have ha2 : |if (0 : ℤ) + m + 1 = 0 then v ^ 2 * (1 - th) / D0 ^ 2 else 0| ≤
        if (0 : ℤ) + m + 1 = 0 then 1 / v ^ 2 else 0 := by
      split_ifs
      · rw [abs_of_nonneg (by positivity : 0 ≤ v ^ 2 * (1 - th) / D0 ^ 2)]
        have : v ^ 2 * (1 - th) ≤ D0 := by simp only [D0]; nlinarith [sq_nonneg w0, sq_nonneg v]
        calc v ^ 2 * (1 - th) / D0 ^ 2 ≤ D0 / D0 ^ 2 :=
              div_le_div_of_nonneg_right this (sq_nonneg D0)
          _ = 1 / D0 := by field_simp [hD0_pos.ne']
          _ ≤ 1 / v ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hv) hD0_ge
      · simp
    have ha3 : |-(v ^ 2 * (1 + th) / (D0 * Dm)) -
        2 * v / (β * D0 * Dm) * (1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm)| ≤
        (2 * v ^ 2 / D0 + 6 * v / (β * D0)) * (1 / Dm) := by
      have htri := abs_sub (-(v ^ 2 * (1 + th) / (D0 * Dm)))
        (2 * v / (β * D0 * Dm) * (1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm))
      have ht1 : |-(v ^ 2 * (1 + th) / (D0 * Dm))| ≤ (2 * v ^ 2 / D0) * (1 / Dm) := by
        rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ v ^ 2 * (1 + th) / (D0 * Dm))]
        have h1 : v ^ 2 * (1 + th) ≤ 2 * v ^ 2 := by nlinarith [sq_pos_of_pos hv, hth_lt1]
        calc v ^ 2 * (1 + th) / (D0 * Dm) ≤ (2 * v ^ 2) / (D0 * Dm) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ = (2 * v ^ 2 / D0) * (1 / Dm) := by ring
      have hfac : |1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm| ≤ 3 := by
        have ha : v ^ 2 / D0 ≤ 1 := (div_le_one hD0_pos).mpr hD0_ge
        have hb : v ^ 2 / Dm ≤ 1 := (div_le_one hDm_pos).mpr hDm_ge
        have ha0 : 0 ≤ v ^ 2 / D0 := by positivity
        have hb0 : 0 ≤ v ^ 2 / Dm := by positivity
        rw [mul_div_assoc, mul_div_assoc, abs_le]
        constructor <;> linarith
      have ht2 : |2 * v / (β * D0 * Dm) * (1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm)| ≤
          (6 * v / (β * D0)) * (1 / Dm) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * v / (β * D0 * Dm))]
        calc 2 * v / (β * D0 * Dm) * |1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm|
            ≤ 2 * v / (β * D0 * Dm) * 3 := mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = (6 * v / (β * D0)) * (1 / Dm) := by ring
      linarith
    have hsplit :
        (if (0 : ℤ) = m then (-(th * v ^ 2) - w0 ^ 2) / D0 ^ 2 else 0) +
          (if (0 : ℤ) + m + 1 = 0 then v ^ 2 * (1 - th) / D0 ^ 2 else 0) -
          v ^ 2 * (1 + th) / (D0 * Dm) -
          2 * v / (β * D0 * Dm) * (1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm) =
        ((if (0 : ℤ) = m then (-(th * v ^ 2) - w0 ^ 2) / D0 ^ 2 else 0) +
          (if (0 : ℤ) + m + 1 = 0 then v ^ 2 * (1 - th) / D0 ^ 2 else 0)) +
        (-(v ^ 2 * (1 + th) / (D0 * Dm)) -
          2 * v / (β * D0 * Dm) * (1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm)) := by ring
    rw [hsplit]
    have htri1 := abs_add_le
      ((if (0 : ℤ) = m then (-(th * v ^ 2) - w0 ^ 2) / D0 ^ 2 else 0) +
        (if (0 : ℤ) + m + 1 = 0 then v ^ 2 * (1 - th) / D0 ^ 2 else 0))
      (-(v ^ 2 * (1 + th) / (D0 * Dm)) -
        2 * v / (β * D0 * Dm) * (1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm))
    have htri2 := abs_add_le
      (if (0 : ℤ) = m then (-(th * v ^ 2) - w0 ^ 2) / D0 ^ 2 else 0)
      (if (0 : ℤ) + m + 1 = 0 then v ^ 2 * (1 - th) / D0 ^ 2 else 0)
    simp only [g_maj, wm, Dm]
    linarith
  refine ⟨hanti_sum, ?_⟩
  -- Pointwise lower bound on `‖hubbardKernAnti U β 0 m‖` for all `m ≠ 0, -1`:
  -- For `m ∉ {0, -1}`, `K_anti(0, m) = -v^2(1+th)/(D0 Dm) - 2v/(β D0 Dm)*(1 - 2v^2/D0 - 2v^2/Dm)`
  -- Since `1 + th > 1` and `|2v/(β) * (1 - 2v^2/D0 - 2v^2/Dm)| ≤ 6v/β ≤ (6/100) v^2`,
  -- `‖K_anti(0, m)‖ ≥ (v^2 / (2 D0)) * (1 / Dm)` for all `m ∉ {0, -1}`!
  let lb_fn : ℤ → ℝ := fun m =>
    (v ^ 2 / (2 * D0)) * (1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) -
      (if m = 0 then (v ^ 2 / (2 * D0)) * (1 / D0) else 0) -
      (if m = -1 then (v ^ 2 / (2 * D0)) * (1 / D0) else 0)
  have hlb_pt : ∀ m : ℤ, lb_fn m ≤ ‖hubbardKernAnti U β 0 m‖ := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      have hnonpos : lb_fn 0 ≤ 0 := by
        simp only [lb_fn, ↓reduceIte, show (0 : ℤ) ≠ -1 by decide, D0, w0]
        linarith
      exact hnonpos.trans (norm_nonneg _)
    · by_cases hm1 : m = -1
      · subst hm1
        have hDneg : (dmftMatsubaraFreq β (-1)) ^ 2 + v ^ 2 = D0 := by
          simp only [D0, w0, dmftMatsubaraFreq]
          have : ((2 * (-1 : ℤ) + 1 : ℤ) : ℝ) = -(((2 * (0 : ℤ) + 1 : ℤ) : ℝ)) := by norm_num
          rw [this, neg_mul, neg_div, neg_sq]
        have hnonpos : lb_fn (-1) ≤ 0 := by
          simp only [lb_fn, hm0, ↓reduceIte, hDneg]
          linarith
        exact hnonpos.trans (norm_nonneg _)
      · have hnot0 : ¬ ((0 : ℤ) = m) := Ne.symm hm0
        have hnot1 : ¬ ((0 : ℤ) + m + 1 = 0) := by omega
        set wm : ℝ := dmftMatsubaraFreq β m
        set Dm : ℝ := wm ^ 2 + v ^ 2
        have hDm_pos : 0 < Dm := by positivity
        have hDm_ge : v ^ 2 ≤ Dm := by simp only [Dm]; linarith [sq_nonneg wm]
        have hker : hubbardKernAnti U β 0 m =
            ((-(v ^ 2 * (1 + th) / (D0 * Dm)) -
              2 * v / (β * D0 * Dm) * (1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm) : ℝ) : ℂ) := by
          unfold hubbardKernAnti
          rw [hubbardKernUp_eq hU hβ 0 m, hubbardKernDn_eq hU hβ 0 m]
          change ((if (0 : ℤ) = m then (((v ^ 2 - w0 ^ 2) / D0 ^ 2 : ℝ) : ℂ) else 0) -
              ((v ^ 2 / (D0 * Dm) : ℝ) : ℂ)) -
            ((if (0 : ℤ) = m then ((v ^ 2 * (1 + th) / D0 ^ 2 : ℝ) : ℂ) else 0) -
              (if (0 : ℤ) + m + 1 = 0 then ((v ^ 2 * (1 - th) / D0 ^ 2 : ℝ) : ℂ) else 0) +
              ((v ^ 2 * th / (D0 * Dm) : ℝ) : ℂ) +
              ((2 * v / (β * D0 * Dm) * (1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm) : ℝ) : ℂ)) = _
          simp only [hnot0, hnot1, ↓reduceIte]
          push_cast; ring
        rw [hker, Complex.norm_real, Real.norm_eq_abs]
        have hfac : |1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm| ≤ 3 := by
          have ha : v ^ 2 / D0 ≤ 1 := (div_le_one hD0_pos).mpr hD0_ge
          have hb : v ^ 2 / Dm ≤ 1 := (div_le_one hDm_pos).mpr hDm_ge
          have ha0 : 0 ≤ v ^ 2 / D0 := by positivity
          have hb0 : 0 ≤ v ^ 2 / Dm := by positivity
          rw [mul_div_assoc, mul_div_assoc, abs_le]
          constructor <;> linarith
        have hcorr : 2 * v / (β * D0 * Dm) * |1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm| ≤
            (v ^ 2 / (2 * D0)) * (1 / Dm) := by
          have h6 : 6 * v / β ≤ v ^ 2 / 2 := by
            rw [div_le_iff₀ hβ]; nlinarith [hβv]
          calc 2 * v / (β * D0 * Dm) * |1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm|
              ≤ 2 * v / (β * D0 * Dm) * 3 := mul_le_mul_of_nonneg_left hfac (by positivity)
            _ = (6 * v / β) / (D0 * Dm) := by ring
            _ ≤ (v ^ 2 / 2) / (D0 * Dm) := div_le_div_of_nonneg_right h6 (by positivity)
            _ = (v ^ 2 / (2 * D0)) * (1 / Dm) := by ring
        have hmain : (v ^ 2 / D0) * (1 / Dm) ≤ v ^ 2 * (1 + th) / (D0 * Dm) := by
          have : v ^ 2 * 1 ≤ v ^ 2 * (1 + th) := by nlinarith [sq_pos_of_pos hv, hth_pos]
          calc (v ^ 2 / D0) * (1 / Dm) = v ^ 2 * 1 / (D0 * Dm) := by ring
            _ ≤ v ^ 2 * (1 + th) / (D0 * Dm) := div_le_div_of_nonneg_right this (by positivity)
        have hrev := abs_sub_abs_le_abs_sub (-(v ^ 2 * (1 + th) / (D0 * Dm)))
          (2 * v / (β * D0 * Dm) * (1 - 2 * v ^ 2 / D0 - 2 * v ^ 2 / Dm))
        rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ v ^ 2 * (1 + th) / (D0 * Dm)),
          abs_mul, abs_of_pos (by positivity : 0 < 2 * v / (β * D0 * Dm))] at hrev
        have hhalf : (v ^ 2 / (2 * D0)) * (1 / Dm) = (v ^ 2 / D0) * (1 / Dm) - (v ^ 2 / (2 * D0)) * (1 / Dm) := by ring
        have hlb_eq : lb_fn m = (v ^ 2 / (2 * D0)) * (1 / Dm) := by
          simp only [lb_fn, hm0, hm1, ↓reduceIte, sub_zero, wm, Dm]
        rw [hlb_eq]
        linarith
  have hs_lb1 : Summable (fun m : ℤ => (v ^ 2 / (2 * D0)) * (1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2))) :=
    hlor_sum.mul_left _
  have hs_lb2 : Summable (fun m : ℤ => if m = 0 then (v ^ 2 / (2 * D0)) * (1 / D0) else 0) :=
    (hasSum_ite_eq (0 : ℤ) _).summable
  have hs_lb3 : Summable (fun m : ℤ => if m = -1 then (v ^ 2 / (2 * D0)) * (1 / D0) else 0) :=
    (hasSum_ite_eq (-1 : ℤ) _).summable
  have hs_lb : Summable lb_fn := (hs_lb1.sub hs_lb2).sub hs_lb3
  have hsum_lb := hs_lb.tsum_le_tsum hlb_pt hanti_sum
  have hlb_eval : (∑' m : ℤ, lb_fn m) =
      (v ^ 2 / (2 * D0)) * (∑' m : ℤ, 1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) -
      2 * ((v ^ 2 / (2 * D0)) * (1 / D0)) := by
    have hfn : lb_fn = fun m : ℤ =>
        ((v ^ 2 / (2 * D0)) * (1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) -
          (if m = 0 then (v ^ 2 / (2 * D0)) * (1 / D0) else 0)) -
          (if m = -1 then (v ^ 2 / (2 * D0)) * (1 / D0) else 0) := rfl
    rw [hfn, (hs_lb1.sub hs_lb2).tsum_sub hs_lb3, hs_lb1.tsum_sub hs_lb2,
      tsum_mul_left, tsum_ite_eq, tsum_ite_eq]
    ring
  rw [hlb_eval] at hsum_lb
  have h1 : (1 / 4 : ℝ) ≤ v ^ 2 / (2 * D0) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * D0)]
    linarith [hD0_le]
  have hterm1 : β / (16 * v) ≤ (v ^ 2 / (2 * D0)) * (∑' m : ℤ, 1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) := by
    have hmul := mul_le_mul h1 hlb (by positivity) (by positivity)
    calc β / (16 * v) = (1 / 4) * (β / (4 * v)) := by ring
      _ ≤ (v ^ 2 / (2 * D0)) * (∑' m : ℤ, 1 / ((dmftMatsubaraFreq β m) ^ 2 + v ^ 2)) := hmul
  have hterm2 : 2 * ((v ^ 2 / (2 * D0)) * (1 / D0)) ≤ 1 / v ^ 2 := by
    have h2 : 2 * ((v ^ 2 / (2 * D0)) * (1 / D0)) = v ^ 2 / D0 ^ 2 := by
      field_simp [hD0_pos.ne']
    rw [h2, div_le_div_iff₀ (sq_pos_of_pos hD0_pos) (sq_pos_of_pos hv), one_mul]
    nlinarith [sq_nonneg v]
  have hgoal : β / (10 * U) ≤ β / (16 * v) - 1 / v ^ 2 := by
    have h16 : β / (16 * v) = β / (8 * U) := by simp only [v]; ring
    have hv2 : 1 / v ^ 2 = 4 / U ^ 2 := by simp only [v]; field_simp [hU.ne']; ring
    rw [h16, hv2]
    have hU2 : 4 / U ^ 2 ≤ β / (40 * U) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hU) (by positivity)]
      nlinarith [hβU]
    have : β / (8 * U) - β / (40 * U) = β / (10 * U) := by field_simp [hU.ne']; ring
    linarith
  linarith

/-- Paramagnetic Bethe-lattice DMFT Fréchet derivative at the atomic Mott limit `Δ = 0`:
    `(D Φ_Mats(0) δΔ)_n = t_*^2 ∑'_{m ∈ ℤ} (K_↑(n, m) + K_↓(n, m)) δΔ_m`. -/
def hubbardMatsFrechet (U β tStar : ℝ) (δΔ : ℤ → ℂ) (n : ℤ) : ℂ :=
  ((tStar ^ 2 : ℝ) : ℂ) * ∑' m : ℤ, hubbardKernPara U β n m * δΔ m

/-- **All-Temperature Paramagnetic Hubbard Mott-Insulator Contraction Theorem:**
    For the exact 4-state half-filled Hubbard atomic impurity `H_imp = U (n_↑ - 1/2)(n_↓ - 1/2)`,
    for ALL `U > 0`, ALL `β ∈ (0, ∞)` (arbitrarily low temperature `β → ∞`, completely breaking
    the high-temperature `q = 4 n_s t_*^2 β^2 ≤ 1/4` barrier!), ALL `t_* > 0`, and EVERY
    bounded paramagnetic Matsubara perturbation `‖δΔ‖_{ℓ^∞} ≤ M`:
    1. The Fréchet series `∑'_{m ∈ ℤ} K_para(n, m) δΔ_m` converges absolutely for every `n ∈ ℤ`.
    2. `‖(D Φ_Mats(0) δΔ)_n‖ ≤ (40 * t_*^2 / U^2) * M` uniformly for ALL `n ∈ ℤ` and ALL `β > 0`.
    3. Whenever `t_* < U / √40`, the `ℓ^∞ → ℓ^∞` contraction factor `40 * t_*^2 / U^2 < 1` holds
       **UNIFORMLY FOR ALL `β ∈ (0, ∞)`**. -/
theorem hubbard_mott_matsubara_contraction_uniform_beta
    {U β tStar M : ℝ} (hU : 0 < U) (hβ : 0 < β) (htStar : 0 < tStar) (hM : 0 ≤ M)
    (δΔ : ℤ → ℂ) (hδΔ : ∀ m : ℤ, ‖δΔ m‖ ≤ M) :
    (∀ n : ℤ, Summable (fun m : ℤ => hubbardKernPara U β n m * δΔ m)) ∧
    (∀ n : ℤ, ‖hubbardMatsFrechet U β tStar δΔ n‖ ≤ (40 * tStar ^ 2 / U ^ 2) * M) ∧
    (tStar < U / Real.sqrt 40 → 40 * tStar ^ 2 / U ^ 2 < 1) := by
  have hcurie := (hubbard_mott_curie_cancellation hU hβ).1
  have hsum : ∀ n : ℤ, Summable (fun m : ℤ => hubbardKernPara U β n m * δΔ m) := by
    intro n
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((hcurie n).1.mul_right M)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hδΔ m) (norm_nonneg _)
  have hbound : ∀ n : ℤ, ‖hubbardMatsFrechet U β tStar δΔ n‖ ≤ (40 * tStar ^ 2 / U ^ 2) * M := by
    intro n
    unfold hubbardMatsFrechet
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg tStar)]
    have htsum_norm : ‖∑' m : ℤ, hubbardKernPara U β n m * δΔ m‖ ≤ (40 / U ^ 2) * M := by
      have hmaj : Summable (fun m : ℤ => ‖hubbardKernPara U β n m‖ * M) := (hcurie n).1.mul_right M
      have h1 : ‖∑' m : ℤ, hubbardKernPara U β n m * δΔ m‖ ≤
          ∑' m : ℤ, ‖hubbardKernPara U β n m * δΔ m‖ := norm_tsum_le_tsum_norm (hsum n).norm
      have h2 : (∑' m : ℤ, ‖hubbardKernPara U β n m * δΔ m‖) ≤
          ∑' m : ℤ, ‖hubbardKernPara U β n m‖ * M :=
        (hsum n).norm.tsum_le_tsum (fun m => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hδΔ m) (norm_nonneg _)) hmaj
      rw [tsum_mul_right] at h2
      have h3 : (∑' m : ℤ, ‖hubbardKernPara U β n m‖) * M ≤ (40 / U ^ 2) * M :=
        mul_le_mul_of_nonneg_right (hcurie n).2 hM
      linarith
    calc tStar ^ 2 * ‖∑' m : ℤ, hubbardKernPara U β n m * δΔ m‖
        ≤ tStar ^ 2 * ((40 / U ^ 2) * M) := mul_le_mul_of_nonneg_left htsum_norm (sq_nonneg tStar)
      _ = (40 * tStar ^ 2 / U ^ 2) * M := by ring
  refine ⟨hsum, hbound, ?_⟩
  intro ht_lt
  have hsq40 : 0 < Real.sqrt 40 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : tStar * Real.sqrt 40 < U := (lt_div_iff₀ hsq40).mp ht_lt
  have hsq : (tStar * Real.sqrt 40) ^ 2 < U ^ 2 := sq_lt_sq' (by nlinarith) hmul
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 40)] at hsq
  rw [div_lt_one (sq_pos_of_pos hU)]
  linarith

end HubbardMottAtom

/-! ============================================================================
## Part 3: Concrete Non-Vacuous Witnesses (`dmft_beyond_contractive_witness`)
============================================================================ -/

section Witness

/-- **Concrete non-vacuous witnesses for BOTH beyond-contractive DMFT theorems:**
    1. **Global Quench Real-Time Witness (`β = 0`, breaking `q ≤ 1/4`):**
       At `n_s = 2`, `t_* = 1`, `δ = 1/10`, `L_lip = 1`, `d_imp = 4`, and
       `t = √(log 10) / (4 √2)`:
       - `q = dmftRate 2 1 (2 t) = log 10 > 1/4` (strictly violates the contractive barrier!),
       - The exact global quench DMFT runtime satisfies the quasipolynomial bound
         `dmftOpCount R N_g K 4 ≤ 4^3 * exp(10000 * (log((1 + t) * 10))^2)`.
       - Concrete Volterra DMFT operator `Φ Δ T = 1` on `ℂ` converges unconditionally in
         `R = quenchIterCount (16 * 2 * 1^2) t 1 (1/10)` iterations to error `≤ 1/10`.
    2. **All-Temperature Hubbard Mott-Insulator Witness (breaking `q ≤ 1/4` at `β = 1000`):**
       At `U = 10`, `t_* = 1`, `β = 1000`, `n_s = 2`:
       - Naive contractive parameter `q = dmftRate 2 1 1000 = 8,000,000 ≫ 1/4`!
       - Atomic `L¹` norm satisfies `∫_0^{1000} ‖G₀(τ)‖ ≤ 1/5` uniformly in `β`.
       - Paramagnetic Mott Fréchet contraction factor is `40 * 1^2 / 10^2 = 2/5 < 1` at `β = 1000`
         (and uniformly for ALL `β > 0`!).
       - Spin-antisymmetric (Zeeman) channel at `n = 0, β = 1000` has `ℓ¹` norm `≥ 10 > 1`
         (Curie divergence!). -/
theorem dmft_beyond_contractive_witness :
    -- Part 1 witness
    (let n_s : ℝ := 2
     let tStar : ℝ := 1
     let L_lip : ℝ := 1
     let δ : ℝ := 1 / 10
     let d_imp : ℕ := 4
     let t : ℝ := Real.sqrt (Real.log (1 / δ)) / (4 * tStar * Real.sqrt n_s)
     let M : ℝ := n_s * tStar ^ 2 * t ^ 2
     let α : ℝ := 16 * n_s * tStar ^ 2
     let Λ₁ : ℝ := 8 * M
     let η : ℝ := (δ / 4) * Real.exp (-α * t ^ 2)
     let R : ℕ := quenchIterCount α t 1 δ
     let K : ℕ := quenchTruncOrder Λ₁ η
     let N_g : ℕ := quenchGridSize Λ₁ L_lip (2 * t) η
     1 / 4 < dmftRate n_s tStar (2 * t) ∧
     (dmftOpCount R N_g K d_imp : ℝ) ≤
       (d_imp : ℝ) ^ 3 * Real.exp (10000 * (Real.log ((1 + L_lip * t) / δ)) ^ 2)) ∧
    -- Part 2 witness
    (let U : ℝ := 10
     let tStar : ℝ := 1
     let β : ℝ := 1000
     let n_s : ℝ := 2
     dmftRate n_s tStar β = 8000000 ∧
     (∫ τ in (0 : ℝ)..β, ‖hubbardG0Tau U β τ‖) ≤ 1 / 5 ∧
     (∀ δΔ : ℤ → ℂ, (∀ m, ‖δΔ m‖ ≤ 1) → ∀ n,
       ‖hubbardMatsFrechet U β tStar δΔ n‖ ≤ 2 / 5) ∧
     (2 / 5 : ℝ) < 1 ∧
     (10 : ℝ) ≤ ∑' m : ℤ, ‖hubbardKernAnti U β 0 m‖) := by
  constructor
  · intro n_s tStar L_lip δ d_imp t M α Λ₁ η R K N_g
    have hq := dmft_global_quench_quasipoly_beyond_q (n_s := n_s) (tStar := tStar) (L_lip := L_lip)
      (δ := δ) (d_imp := d_imp) (by norm_num [n_s]) (by norm_num [tStar])
      (by norm_num [L_lip]) (by norm_num [δ]) (by norm_num [δ])
    exact ⟨hq.2.2.1, hq.2.2.2⟩
  · intro U tStar β n_s
    have hq : dmftRate n_s tStar β = 8000000 := by
      unfold dmftRate; norm_num [n_s, tStar, β]
    have hL1 : (∫ τ in (0 : ℝ)..β, ‖hubbardG0Tau U β τ‖) ≤ 1 / 5 := by
      have h := (hubbard_atomic_G0_L1_uniform (U := U) (β := β) (by norm_num [U]) (by norm_num [β])).2
      norm_num [U] at h
      exact h
    have hcon : ∀ δΔ : ℤ → ℂ, (∀ m, ‖δΔ m‖ ≤ 1) → ∀ n,
        ‖hubbardMatsFrechet U β tStar δΔ n‖ ≤ 2 / 5 := by
      intro δΔ hδΔ n
      have h := (hubbard_mott_matsubara_contraction_uniform_beta (U := U) (β := β)
        (tStar := tStar) (M := 1) (by norm_num [U]) (by norm_num [β]) (by norm_num [tStar])
        (by norm_num) δΔ hδΔ).2.1 n
      norm_num [U, tStar] at h
      exact h
    have hanti : (10 : ℝ) ≤ ∑' m : ℤ, ‖hubbardKernAnti U β 0 m‖ := by
      have h := ((hubbard_mott_curie_cancellation (U := U) (β := β) (by norm_num [U])
        (by norm_num [β])).2 (by norm_num [U, β])).2
      norm_num [U, β] at h
      exact h
    exact ⟨hq, hL1, hcon, by norm_num, hanti⟩

end Witness

end

end ImpurityComplexity.DMFTBeyondContractive
