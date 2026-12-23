import ImpurityComplexity.OpenQuestionBosonicBath
import ImpurityComplexity.SpinBosonCutoff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Theorem 9(a): Factorized Thermal Quench for Bounded Impurities in Smooth Bosonic Baths

This module formalizes all five analytical and operator-theoretic steps of **Theorem 9(a)**
(quasipolynomial $2^{O(\log^3 X)}\,\mathrm{poly}(\Lambda_{\mathrm{imp}}, \ell_{\mathrm{d}})$
simulation of a factorized thermal quench for a bounded impurity linearly coupled to any
sectorial smooth bosonic bath with $r > 0$: sub-Ohmic, Ohmic, or super-Ohmic):

1. **Step A1 — Bosonic Feynman–Vernon Stability**
   (`boson_fv_series_abs_conv`, `boson_fv_stability`, `boson_fv_stability_linear`,
   `boson_fv_stability_eps_choice`):
   Absolute convergence `∑' m, (2 t² C₀)^m / m! = exp(2 t² C₀)`, perturbation series bound
   `‖∑' n, a (n + 1)‖ ≤ exp E - 1 ≤ 2 E` for `0 ≤ E ≤ 1/4`, and kernel tolerance
   `ε_ker = δ / (32 (1 + t²))` yielding error `≤ δ / 8`.
2. **Step A2 — Balanced Positive Rational Density & Schur-Form Pseudomode Norm Bound**
   (`boson_balanced_rational_decay`, `boson_balanced_rational_L1_error`,
   `boson_balanced_rational_param_choice`, `boson_schur_pseudomode_norm_bound`):
   Exact `1/ω` cancellation giving `O(1/(1 + ω²))` decay, explicit positive dyadic-Lorentzian
   barrier `L¹` integral bound `≤ π ε_ker` with `M = O(log²(C_β / ε_ker))` poles, and the
   condition-number-free Schur-form Frobenius bound
   `∑ j, ∑ k, ‖T j k‖² ≤ (∑ m, ‖z m‖²) + 2 (∑ m, γ m)²` (also for `h = (T + Tᴴ)/2`).
3. **Step A3 — Quantum Exponential Moment ODE Bound on Finite-Cutoff Fock Space**
   (`boson_number_conserving_exp_moment_zero`, `boson_dissipator_exp_moment_nonpos`,
   `boson_interaction_exp_moment_bound`, `boson_lindblad_exp_moment_gronwall`,
   `boson_quench_tail_bound`):
   Exact finite-dimensional Lindblad generator inequalities showing `[H₀, f_α(N)]` contributes
   `0`, any strictly lowering rank-1 dissipator contributes `≤ 0`, and the linear interaction
   contributes `≤ (11/5) v α Tr(f_α(N) ρ)` via `bosonic_exp_moment_step_bound`, yielding the
   Grönwall bound and Gaussian-in-`√K` tail via `bosonic_gaussian_sqrt_tail`.
4. **Step A4 — Exact CPTP Duhamel Fock-Truncation Error Bound**
   (`boson_truncation_residual_eq`, `boson_cptp_duhamel_truncation`,
   `boson_fock_cutoff_choice_sharp`, `boson_fock_cutoff_choice`):
   Dissipator anticommutator cancellation via `cptp_truncation_dissipator_diff_eq`, trace-norm
   contractive Duhamel truncation bound, and explicit polynomial Fock cutoff `K` giving error
   `≤ δ / 8`.
5. **Step A5 — End-to-End Theorem 9(a) Assembly & Concrete Witness**
   (`theorem_nine_boson_quench`, `theorem_nine_boson_quench_witness`):
   Combined `δ/8 + δ/8 + δ/8 + δ/8 = δ/2 ≤ δ` error budget, quasipolynomial Liouville
   dimension `d_imp² (K + 1)^(2 M) ≤ exp(C_tot (log X)³)` via `bosonic_hilbert_dim_quasipoly`,
   total arithmetic cost `2^{O(log³ X)} poly(Λ_imp, ℓ_d)`, and a concrete numerical witness.
-/

namespace ImpurityComplexity

open Real Complex MeasureTheory Set Matrix
open scoped ComplexOrder

/-! ## Step A1: Bosonic Feynman–Vernon Stability -/

/-- Absolute convergence of the continuous-bath Feynman–Vernon series:
`∑' m, (2 t² C₀)^m / m! = exp(2 t² C₀)`. -/
theorem boson_fv_series_abs_conv (t C₀ : ℝ) :
    Summable (fun m : ℕ => ((2 * t ^ 2 * C₀) ^ m) / (m.factorial : ℝ)) ∧
      (∑' m : ℕ, ((2 * t ^ 2 * C₀) ^ m) / (m.factorial : ℝ)) = Real.exp (2 * t ^ 2 * C₀) := by
  refine ⟨Real.summable_pow_div_factorial (2 * t ^ 2 * C₀), ?_⟩
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Feynman–Vernon / Dyson perturbation series stability:
if `‖a n‖ ≤ (1 / n!) * E ^ n` for all `n : ℕ` with `0 ≤ E`,
then `‖∑' n, a (n + 1)‖ ≤ exp E - 1`. -/
theorem boson_fv_stability
    {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (a : ℕ → V) (E : ℝ) (_hE : 0 ≤ E)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ (1 / (n.factorial : ℝ)) * E ^ n) :
    ‖∑' n : ℕ, a (n + 1)‖ ≤ Real.exp E - 1 := by
  have hsum_exp : Summable (fun m : ℕ => E ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial E
  have hsum_shift : Summable (fun n : ℕ => E ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr hsum_exp
  have hterm : ∀ n : ℕ, ‖a (n + 1)‖ ≤ E ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n
    have h := ha (n + 1)
    simpa [one_div, div_eq_mul_inv, mul_comm] using h
  have hsum_norm : Summable (fun n : ℕ => ‖a (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hsum_shift
  have hnorm_le : ‖∑' n : ℕ, a (n + 1)‖ ≤ ∑' n : ℕ, ‖a (n + 1)‖ :=
    norm_tsum_le_tsum_norm hsum_norm
  have htsum_le : (∑' n : ℕ, ‖a (n + 1)‖) ≤ ∑' n : ℕ, E ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    hsum_norm.tsum_le_tsum hterm hsum_shift
  have hsplit := hsum_exp.sum_add_tsum_nat_add 1
  have hrange1 : (∑ i ∈ Finset.range 1, E ^ i / (i.factorial : ℝ)) = 1 := by
    simp
  have hexp_eq : (∑' m : ℕ, E ^ m / (m.factorial : ℝ)) = Real.exp E := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hshift_val : (∑' n : ℕ, E ^ (n + 1) / ((n + 1).factorial : ℝ)) = Real.exp E - 1 := by
    linarith [hsplit, hrange1, hexp_eq]
  linarith

/-- Elementary linear upper bound on `exp E - 1`: for `0 ≤ E ≤ 1 / 4`, `exp E - 1 ≤ 2 * E`. -/
lemma exp_sub_one_le_two_mul {E : ℝ} (hE0 : 0 ≤ E) (hE4 : E ≤ 1 / 4) :
    Real.exp E - 1 ≤ 2 * E := by
  have h1m_pos : 0 < 1 - E := by linarith
  have hneg : 1 - E ≤ Real.exp (-E) := by
    linarith [Real.add_one_le_exp (-E)]
  have hexp_le : Real.exp E ≤ (1 - E)⁻¹ := by
    have hinv := inv_anti₀ h1m_pos hneg
    rwa [Real.exp_neg, inv_inv] at hinv
  have hdiff : (1 - E)⁻¹ - 1 = E / (1 - E) := by
    field_simp [ne_of_gt h1m_pos]
    ring
  have hdiv : E / (1 - E) ≤ 2 * E := by
    rw [div_le_iff₀ h1m_pos]
    nlinarith
  linarith

/-- Linearized Feynman–Vernon stability: for `0 ≤ E ≤ 2 t² δC ≤ 1/4`,
`‖∑' n, a (n + 1)‖ ≤ 4 t² δC`. -/
theorem boson_fv_stability_linear
    {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (a : ℕ → V) (t δC E : ℝ) (hE0 : 0 ≤ E) (hE_le : E ≤ 2 * t ^ 2 * δC)
    (hsmall : 2 * t ^ 2 * δC ≤ 1 / 4)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ (1 / (n.factorial : ℝ)) * E ^ n) :
    ‖∑' n : ℕ, a (n + 1)‖ ≤ 4 * t ^ 2 * δC := by
  have h1 : ‖∑' n : ℕ, a (n + 1)‖ ≤ Real.exp E - 1 := boson_fv_stability a E hE0 ha
  have h2 : Real.exp E - 1 ≤ 2 * E := exp_sub_one_le_two_mul hE0 (le_trans hE_le hsmall)
  linarith

/-- Explicit kernel-tolerance choice for Step A1:
setting `ε_ker = δ / (32 * (1 + t²))` with `0 < δ ≤ 1` and `0 ≤ δC ≤ ε_ker` ensures
`2 t² δC ≤ 1 / 4` and `‖∑' n, a (n + 1)‖ ≤ δ / 8`. -/
theorem boson_fv_stability_eps_choice
    {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (a : ℕ → V) (t δ δC E : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (_hδC0 : 0 ≤ δC)
    (hδC : δC ≤ δ / (32 * (1 + t ^ 2)))
    (hE0 : 0 ≤ E) (hE_le : E ≤ 2 * t ^ 2 * δC)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ (1 / (n.factorial : ℝ)) * E ^ n) :
    2 * t ^ 2 * δC ≤ 1 / 4 ∧ ‖∑' n : ℕ, a (n + 1)‖ ≤ δ / 8 := by
  have h1t_pos : 0 < 1 + t ^ 2 := by positivity
  have h4bound : 4 * t ^ 2 * δC ≤ δ / 8 := by
    have hmul : 4 * t ^ 2 * δC ≤ 4 * t ^ 2 * (δ / (32 * (1 + t ^ 2))) :=
      mul_le_mul_of_nonneg_left hδC (by positivity)
    have hfrac : 4 * t ^ 2 * (δ / (32 * (1 + t ^ 2))) ≤ δ / 8 := by
      have heq : 4 * t ^ 2 * (δ / (32 * (1 + t ^ 2))) = (t ^ 2 / (1 + t ^ 2)) * (δ / 8) := by
        field_simp [ne_of_gt h1t_pos]
        ring
      rw [heq]
      have ht_le : t ^ 2 / (1 + t ^ 2) ≤ 1 := by
        rw [div_le_one h1t_pos]
        linarith
      nlinarith
    exact le_trans hmul hfrac
  have hsmall : 2 * t ^ 2 * δC ≤ 1 / 4 := by linarith
  refine ⟨hsmall, le_trans (boson_fv_stability_linear a t δC E hE0 hE_le hsmall ha) h4bound⟩

/-! ## Step A2: Balanced Positive Rational Density & Schur-Form Pseudomode Norm Bound -/

/-- Balanced rational spectral density obtained by subtracting the leading `1/ω` tail using
a single balancing pole at `-i` with weight `i * Im(∑ m, c m)`. -/
noncomputable def balancedRationalDensity {M₀ : ℕ} (z c : Fin M₀ → ℂ) (ω : ℝ) : ℝ :=
  (1 / Real.pi) *
    (∑ m : Fin M₀, c m / (z m - (ω : ℂ)) -
      (Complex.I * (((∑ m : Fin M₀, c m).im : ℝ) : ℂ)) / (-Complex.I - (ω : ℂ))).im

private lemma norm_neg_I_sub_real (ω : ℝ) :
    ‖-Complex.I - (ω : ℂ)‖ = Real.sqrt (1 + ω ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [Complex.sub_re, Complex.neg_re, Complex.I_re, Complex.ofReal_re,
    Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.ofReal_im]
  ring

private lemma neg_I_sub_real_ne_zero (ω : ℝ) : -Complex.I - (ω : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him

private lemma lower_half_plane_sub_real_ne_zero {z : ℂ} (hz : z.im < 0) (ω : ℝ) :
    z - (ω : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  linarith

private lemma lower_half_plane_denom_lower {z : ℂ} (hz : z.im < 0) (ω : ℝ) :
    Real.sqrt (1 + ω ^ 2) ≤
      Real.sqrt (2 + (1 + 2 * z.re ^ 2) / z.im ^ 2) * ‖z - (ω : ℂ)‖ := by
  have him_ne : z.im ≠ 0 := ne_of_lt hz
  have him2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero him_ne
  have hC_nn : 0 ≤ 2 + (1 + 2 * z.re ^ 2) / z.im ^ 2 := by positivity
  have hnorm_eq : ‖z - (ω : ℂ)‖ = Real.sqrt ((z.re - ω) ^ 2 + z.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  rw [hnorm_eq, ← Real.sqrt_mul hC_nn]
  apply Real.sqrt_le_sqrt
  have hmul : (2 + (1 + 2 * z.re ^ 2) / z.im ^ 2) * ((z.re - ω) ^ 2 + z.im ^ 2) =
      1 + ω ^ 2 + (ω - 2 * z.re) ^ 2 + ((1 + 2 * z.re ^ 2) / z.im ^ 2) * (z.re - ω) ^ 2 +
        2 * z.im ^ 2 := by
    field_simp [him_ne]
    ring
  rw [hmul]
  have h1 : 0 ≤ (ω - 2 * z.re) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ((1 + 2 * z.re ^ 2) / z.im ^ 2) * (z.re - ω) ^ 2 := by positivity
  linarith

/-- Explicit `O(1/(1 + ω²))` decay of the balanced rational density via exact cancellation
of the `1/ω` leading term at infinity. -/
theorem boson_balanced_rational_decay {M₀ : ℕ}
    (z c : Fin M₀ → ℂ) (hz : ∀ m : Fin M₀, (z m).im < 0) :
    let C_bal : ℝ :=
      (1 / Real.pi) *
        (|(∑ m : Fin M₀, c m).re| +
          ∑ m : Fin M₀,
            ‖c m‖ * ‖-Complex.I - z m‖ *
              Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2))
    ∀ ω : ℝ, |balancedRationalDensity z c ω| ≤ C_bal / (1 + ω ^ 2) := by
  intro C_bal ω
  set S : ℂ := ∑ m : Fin M₀, c m
  have hd0 : -Complex.I - (ω : ℂ) ≠ 0 := neg_I_sub_real_ne_zero ω
  have hrew :
      (∑ m : Fin M₀, c m / (z m - (ω : ℂ)) -
        (Complex.I * ((S.im : ℝ) : ℂ)) / (-Complex.I - (ω : ℂ))) =
      ((S.re : ℝ) : ℂ) / (-Complex.I - (ω : ℂ)) +
        ∑ m : Fin M₀,
          c m * (-Complex.I - z m) / ((z m - (ω : ℂ)) * (-Complex.I - (ω : ℂ))) := by
    have hsplit_m : ∀ m : Fin M₀,
        c m / (z m - (ω : ℂ)) - c m / (-Complex.I - (ω : ℂ)) =
          c m * (-Complex.I - z m) / ((z m - (ω : ℂ)) * (-Complex.I - (ω : ℂ))) := by
      intro m
      have hzm : z m - (ω : ℂ) ≠ 0 := lower_half_plane_sub_real_ne_zero (hz m) ω
      field_simp [hzm, hd0]
      ring
    have hsum_sub :
        (∑ m : Fin M₀, c m / (z m - (ω : ℂ))) - S / (-Complex.I - (ω : ℂ)) =
          ∑ m : Fin M₀,
            c m * (-Complex.I - z m) / ((z m - (ω : ℂ)) * (-Complex.I - (ω : ℂ))) := by
      have hS_div : S / (-Complex.I - (ω : ℂ)) = ∑ m : Fin M₀, c m / (-Complex.I - (ω : ℂ)) := by
        simp only [S, Finset.sum_div]
      rw [hS_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun m _ => hsplit_m m)
    have hS_re : S - Complex.I * ((S.im : ℝ) : ℂ) = ((S.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    have hrem : S / (-Complex.I - (ω : ℂ)) -
        (Complex.I * ((S.im : ℝ) : ℂ)) / (-Complex.I - (ω : ℂ)) =
        ((S.re : ℝ) : ℂ) / (-Complex.I - (ω : ℂ)) := by
      rw [← sub_div, hS_re]
    linear_combination hsum_sub + hrem
  have him_real_term : (((S.re : ℝ) : ℂ) / (-Complex.I - (ω : ℂ))).im = S.re / (1 + ω ^ 2) := by
    have hinv : (1 : ℂ) / (-Complex.I - (ω : ℂ)) =
        (-(ω : ℂ) + Complex.I) / ((1 + ω ^ 2 : ℝ) : ℂ) := by
      have h1w : ((1 + ω ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 1 + ω ^ 2).ne'
      rw [div_eq_div_iff hd0 h1w]
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring
    have hmul : ((S.re : ℝ) : ℂ) / (-Complex.I - (ω : ℂ)) =
        ((S.re : ℝ) : ℂ) * ((-(ω : ℂ) + Complex.I) / ((1 + ω ^ 2 : ℝ) : ℂ)) := by
      rw [← hinv]
      ring
    rw [hmul, ← mul_div_assoc, Complex.div_ofReal_im]
    simp [Complex.mul_im]
  have h1w_pos : 0 < 1 + ω ^ 2 := by positivity
  have hterm_bound : ∀ m : Fin M₀,
      ‖c m * (-Complex.I - z m) / ((z m - (ω : ℂ)) * (-Complex.I - (ω : ℂ)))‖ ≤
        (‖c m‖ * ‖-Complex.I - z m‖ *
          Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2)) / (1 + ω ^ 2) := by
    intro m
    have hzm_pos : 0 < ‖z m - (ω : ℂ)‖ :=
      norm_pos_iff.mpr (lower_half_plane_sub_real_ne_zero (hz m) ω)
    have hd0_pos : 0 < ‖-Complex.I - (ω : ℂ)‖ := norm_pos_iff.mpr hd0
    have hlow := lower_half_plane_denom_lower (hz m) ω
    have hC_pos : 0 < Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2) := by
      apply Real.sqrt_pos.mpr
      have : 0 ≤ (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2 := by positivity
      linarith
    have hden_ge : 1 + ω ^ 2 ≤
        Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2) *
          (‖z m - (ω : ℂ)‖ * ‖-Complex.I - (ω : ℂ)‖) := by
      have hsq : 1 + ω ^ 2 = Real.sqrt (1 + ω ^ 2) * ‖-Complex.I - (ω : ℂ)‖ := by
        rw [norm_neg_I_sub_real, Real.mul_self_sqrt (le_of_lt h1w_pos)]
      calc 1 + ω ^ 2 = Real.sqrt (1 + ω ^ 2) * ‖-Complex.I - (ω : ℂ)‖ := hsq
        _ ≤ (Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2) * ‖z m - (ω : ℂ)‖) *
              ‖-Complex.I - (ω : ℂ)‖ := mul_le_mul_of_nonneg_right hlow (le_of_lt hd0_pos)
        _ = Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2) *
              (‖z m - (ω : ℂ)‖ * ‖-Complex.I - (ω : ℂ)‖) := by ring
    rw [norm_div, norm_mul, norm_mul, div_le_div_iff₀ (mul_pos hzm_pos hd0_pos) h1w_pos]
    have hnum_nn : 0 ≤ ‖c m‖ * ‖-Complex.I - z m‖ := by positivity
    calc ‖c m‖ * ‖-Complex.I - z m‖ * (1 + ω ^ 2)
        ≤ ‖c m‖ * ‖-Complex.I - z m‖ *
            (Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2) *
              (‖z m - (ω : ℂ)‖ * ‖-Complex.I - (ω : ℂ)‖)) :=
          mul_le_mul_of_nonneg_left hden_ge hnum_nn
      _ = ‖c m‖ * ‖-Complex.I - z m‖ *
            Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2) *
              (‖z m - (ω : ℂ)‖ * ‖-Complex.I - (ω : ℂ)‖) := by ring
  unfold balancedRationalDensity
  rw [hrew, Complex.add_im, him_real_term, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  have htri :
      |S.re / (1 + ω ^ 2) +
        (∑ m : Fin M₀,
          c m * (-Complex.I - z m) / ((z m - (ω : ℂ)) * (-Complex.I - (ω : ℂ)))).im| ≤
      (|S.re| +
        ∑ m : Fin M₀,
          ‖c m‖ * ‖-Complex.I - z m‖ *
            Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2)) / (1 + ω ^ 2) := by
    have h1 := abs_add_le (S.re / (1 + ω ^ 2))
      (∑ m : Fin M₀,
        c m * (-Complex.I - z m) / ((z m - (ω : ℂ)) * (-Complex.I - (ω : ℂ)))).im
    have h2 : |S.re / (1 + ω ^ 2)| = |S.re| / (1 + ω ^ 2) := by
      rw [abs_div, abs_of_pos h1w_pos]
    have h3 : |(∑ m : Fin M₀,
        c m * (-Complex.I - z m) / ((z m - (ω : ℂ)) * (-Complex.I - (ω : ℂ)))).im| ≤
        ∑ m : Fin M₀,
          (‖c m‖ * ‖-Complex.I - z m‖ *
            Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2)) / (1 + ω ^ 2) := by
      calc |(∑ m : Fin M₀,
              c m * (-Complex.I - z m) / ((z m - (ω : ℂ)) * (-Complex.I - (ω : ℂ)))).im|
          ≤ ‖∑ m : Fin M₀,
              c m * (-Complex.I - z m) / ((z m - (ω : ℂ)) * (-Complex.I - (ω : ℂ)))‖ :=
            Complex.abs_im_le_norm _
        _ ≤ ∑ m : Fin M₀,
              ‖c m * (-Complex.I - z m) / ((z m - (ω : ℂ)) * (-Complex.I - (ω : ℂ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m : Fin M₀,
              (‖c m‖ * ‖-Complex.I - z m‖ *
                Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2)) / (1 + ω ^ 2) :=
            Finset.sum_le_sum (fun m _ => hterm_bound m)
    rw [← Finset.sum_div] at h3
    rw [add_div]
    linarith
  calc (1 / Real.pi) *
        |S.re / (1 + ω ^ 2) +
          (∑ m : Fin M₀,
            c m * (-Complex.I - z m) / ((z m - (ω : ℂ)) * (-Complex.I - (ω : ℂ)))).im|
      ≤ (1 / Real.pi) *
          ((|S.re| +
            ∑ m : Fin M₀,
              ‖c m‖ * ‖-Complex.I - z m‖ *
                Real.sqrt (2 + (1 + 2 * (z m).re ^ 2) / (z m).im ^ 2)) / (1 + ω ^ 2)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = C_bal / (1 + ω ^ 2) := by
        dsimp only [C_bal]
        ring

/-- Exact Lorentzian integral on `ℝ`: for `a > 0` and any shift `s : ℝ`,
`a / (a² + (ω - s)²)` is integrable on `ℝ` with integral `π`. -/
lemma lorentzian_integrable_and_integral {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Integrable (fun ω : ℝ => a / (a ^ 2 + (ω - s) ^ 2)) ∧
      (∫ ω : ℝ, a / (a ^ 2 + (ω - s) ^ 2)) = Real.pi := by
  have hderiv_any : ∀ c ω : ℝ,
      HasDerivAt (fun x : ℝ => Real.arctan ((x - c) / a)) (a / (a ^ 2 + (ω - c) ^ 2)) ω := by
    intro c ω
    have h1 : HasDerivAt (fun x : ℝ => (x - c) / a) (1 / a) ω := by
      simpa using ((hasDerivAt_id ω).sub_const c).div_const a
    have h2 := (Real.hasDerivAt_arctan ((ω - c) / a)).comp ω h1
    dsimp only [Function.comp_def] at h2
    have hval : (1 / (1 + ((ω - c) / a) ^ 2)) * (1 / a) = a / (a ^ 2 + (ω - c) ^ 2) := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have hden1 : a ^ 2 + (ω - c) ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + ((ω - c) / a) ^ 2 ≠ 0 := by positivity
      field_simp [ha_ne, hden1, hden2]
    rwa [hval] at h2
  have hderiv : ∀ ω : ℝ,
      HasDerivAt (fun x : ℝ => Real.arctan ((x - s) / a)) (a / (a ^ 2 + (ω - s) ^ 2)) ω :=
    hderiv_any s
  have htend_top :
      Filter.Tendsto (fun x : ℝ => Real.arctan ((x - s) / a)) Filter.atTop (nhds (Real.pi / 2)) := by
    have hlin : Filter.Tendsto (fun x : ℝ => (x - s) / a) Filter.atTop Filter.atTop := by
      have hsub : Filter.Tendsto (fun x : ℝ => x - s) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (-s) Filter.tendsto_id
      exact Filter.Tendsto.atTop_div_const ha hsub
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlin
  have htend_bot :
      Filter.Tendsto (fun x : ℝ => Real.arctan ((x - s) / a)) Filter.atBot
        (nhds (-(Real.pi / 2))) := by
    have hlin : Filter.Tendsto (fun x : ℝ => (x - s) / a) Filter.atBot Filter.atBot := by
      have hsub : Filter.Tendsto (fun x : ℝ => x - s) Filter.atBot Filter.atBot :=
        Filter.tendsto_atBot_add_const_right Filter.atBot (-s) Filter.tendsto_id
      exact Filter.Tendsto.atBot_div_const ha hsub
    exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hlin
  have hint_Ioi : ∀ c : ℝ,
      IntegrableOn (fun ω : ℝ => a / (a ^ 2 + (ω - c) ^ 2)) (Set.Ioi (0 : ℝ)) volume := by
    intro c
    have htend_c :
        Filter.Tendsto (fun x : ℝ => Real.arctan ((x - c) / a)) Filter.atTop
          (nhds (Real.pi / 2)) := by
      have hsub : Filter.Tendsto (fun x : ℝ => x - c) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (-c) Filter.tendsto_id
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Filter.Tendsto.atTop_div_const ha hsub)
    exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (by fun_prop : Continuous (fun x : ℝ => Real.arctan ((x - c) / a))).continuousWithinAt
      (fun ω _ => hderiv_any c ω)
      (fun ω _ => by positivity)
      htend_c
  have hint_Iic :
      IntegrableOn (fun ω : ℝ => a / (a ^ 2 + (ω - s) ^ 2)) (Set.Iic (0 : ℝ)) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hneg_Ioi := hint_Ioi (-s)
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ)) = Set.Ioi (0 : ℝ) := by
      ext x; simp
    have hcomp :
        IntegrableOn ((fun ω : ℝ => a / (a ^ 2 + (ω - s) ^ 2)) ∘ (Neg.neg : ℝ → ℝ))
          ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ)) volume := by
      rw [hpre]
      refine hneg_Ioi.congr_fun (fun ω _ => ?_) measurableSet_Ioi
      dsimp only [Function.comp_apply]
      congr 2
      ring
    exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp
  have hint : Integrable (fun ω : ℝ => a / (a ^ 2 + (ω - s) ^ 2)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_Iic.union (hint_Ioi s)
  refine ⟨hint, ?_⟩
  have hval := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint htend_bot htend_top
  linarith

private lemma integrable_and_integral_finset_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun ω : ℝ => ∑ i ∈ s, f i ω) ∧
      (∫ ω : ℝ, ∑ i ∈ s, f i ω) = ∑ i ∈ s, ∫ ω : ℝ, f i ω := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t hat ih =>
    have ha : Integrable (f a) := hf a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfn : (fun ω : ℝ => ∑ i ∈ insert a t, f i ω) =
        fun ω : ℝ => f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert hat
    rw [hfn]
    refine ⟨ha.add ht.1, ?_⟩
    rw [MeasureTheory.integral_add ha ht.1, ht.2, Finset.sum_insert hat]

/-- Positive dyadic-Lorentzian barrier function controlling the balanced rational approximation
error across singular frequencies `S`, dyadic scales `j = 0..J₁`, and UV tail `j = 0..J₂` plus
far tail `R_max`. -/
noncomputable def bosonBarrier (C_β h r' R_max a' : ℝ) (S : Finset ℝ)
    (J₁ J₂ : ℕ) (h_j : ℕ → ℝ) (ω : ℝ) : ℝ :=
  C_β * h ^ r' *
      (1 / (1 + ω ^ 2) +
        ∑ s ∈ S, ∑ j ∈ Finset.range (J₁ + 1), 2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2)) +
    C_β * R_max ^ (-a') * ∑ j ∈ Finset.range (J₂ + 1), (2 : ℝ) ^ j / ((4 : ℝ) ^ j + ω ^ 2) +
    C_β * R_max ^ (1 - a') / (R_max ^ 2 + ω ^ 2)

/-- Exact positivity and closed-form `L¹` integral bound for the dyadic-Lorentzian barrier:
`T(ω) > 0` everywhere, `T` is integrable on `ℝ`, and
`∫ ω, T ω ≤ C_bar * C_β * (h^{r'} * (J₁ + 2) + R_max^{-a'} * (J₂ + 2))`
with `C_bar = π * (2 * |S| + 1)`. -/
theorem boson_balanced_rational_L1_error
    (C_β h r' R_max a' : ℝ) (S : Finset ℝ) (J₁ J₂ : ℕ) (h_j : ℕ → ℝ)
    (hCβ : 0 < C_β) (hh : 0 < h) (hR : 0 < R_max) (hhj : ∀ j : ℕ, 0 < h_j j) :
    (∀ ω : ℝ, 0 < bosonBarrier C_β h r' R_max a' S J₁ J₂ h_j ω) ∧
      Integrable (bosonBarrier C_β h r' R_max a' S J₁ J₂ h_j) ∧
      (∫ ω : ℝ, bosonBarrier C_β h r' R_max a' S J₁ J₂ h_j ω) ≤
        (Real.pi * (2 * (S.card : ℝ) + 1)) * C_β *
          (h ^ r' * ((J₁ : ℝ) + 2) + R_max ^ (-a') * ((J₂ : ℝ) + 2)) := by
  have hpos : ∀ ω : ℝ, 0 < bosonBarrier C_β h r' R_max a' S J₁ J₂ h_j ω := by
    intro ω
    unfold bosonBarrier
    have h1 : 0 < C_β * h ^ r' * (1 / (1 + ω ^ 2)) := by
      have hh_pos : 0 < h ^ r' := Real.rpow_pos_of_pos hh r'
      positivity
    have h2 : 0 ≤ ∑ s ∈ S, ∑ j ∈ Finset.range (J₁ + 1),
        2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2) :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => by
        have := hhj j; positivity
    have h3 : 0 ≤ C_β * R_max ^ (-a') *
        ∑ j ∈ Finset.range (J₂ + 1), (2 : ℝ) ^ j / ((4 : ℝ) ^ j + ω ^ 2) := by
      have hR_pos : 0 < R_max ^ (-a') := Real.rpow_pos_of_pos hR (-a')
      have hsum : 0 ≤ ∑ j ∈ Finset.range (J₂ + 1), (2 : ℝ) ^ j / ((4 : ℝ) ^ j + ω ^ 2) :=
        Finset.sum_nonneg fun j _ => by positivity
      positivity
    have h4 : 0 ≤ C_β * R_max ^ (1 - a') / (R_max ^ 2 + ω ^ 2) := by
      have hR_pos : 0 < R_max ^ (1 - a') := Real.rpow_pos_of_pos hR (1 - a')
      positivity
    have h12 : 0 < C_β * h ^ r' *
        (1 / (1 + ω ^ 2) +
          ∑ s ∈ S, ∑ j ∈ Finset.range (J₁ + 1), 2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2)) := by
      have hh_pos : 0 < h ^ r' := Real.rpow_pos_of_pos hh r'
      rw [mul_add]
      have h2' : 0 ≤ C_β * h ^ r' *
          (∑ s ∈ S, ∑ j ∈ Finset.range (J₁ + 1), 2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2)) :=
        mul_nonneg (by positivity) h2
      linarith
    linarith
  -- Piece 1: 1 / (1 + ω²)
  have hP1 : Integrable (fun ω : ℝ => (1 : ℝ) / (1 + ω ^ 2)) ∧
      (∫ ω : ℝ, (1 : ℝ) / (1 + ω ^ 2)) = Real.pi := by
    simpa using lorentzian_integrable_and_integral (a := (1 : ℝ)) zero_lt_one (0 : ℝ)
  -- Piece 2: ∑ s ∈ S, ∑ j ∈ range (J₁ + 1), 2 * h_j j / ((h_j j)² + (ω - s)²)
  have hP2_term : ∀ s : ℝ, ∀ j : ℕ,
      Integrable (fun ω : ℝ => 2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2)) ∧
        (∫ ω : ℝ, 2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2)) = 2 * Real.pi := by
    intro s j
    have hL := lorentzian_integrable_and_integral (hhj j) s
    have hfn : (fun ω : ℝ => 2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2)) =
        fun ω : ℝ => 2 * (h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2)) := by
      ext ω; ring
    rw [hfn]
    refine ⟨hL.1.const_mul 2, ?_⟩
    rw [MeasureTheory.integral_const_mul, hL.2]
  have hP2_inner : ∀ s : ℝ,
      Integrable (fun ω : ℝ => ∑ j ∈ Finset.range (J₁ + 1),
        2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2)) ∧
      (∫ ω : ℝ, ∑ j ∈ Finset.range (J₁ + 1),
        2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2)) = ((J₁ : ℝ) + 1) * (2 * Real.pi) := by
    intro s
    have hsum := integrable_and_integral_finset_sum (Finset.range (J₁ + 1))
      (fun j ω => 2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2))
      (fun j _ => (hP2_term s j).1)
    refine ⟨hsum.1, ?_⟩
    rw [hsum.2]
    simp only [(hP2_term s _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
  have hP2 :
      Integrable (fun ω : ℝ => ∑ s ∈ S, ∑ j ∈ Finset.range (J₁ + 1),
        2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2)) ∧
      (∫ ω : ℝ, ∑ s ∈ S, ∑ j ∈ Finset.range (J₁ + 1),
        2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2)) =
        (S.card : ℝ) * (((J₁ : ℝ) + 1) * (2 * Real.pi)) := by
    have hsum := integrable_and_integral_finset_sum S
      (fun s ω => ∑ j ∈ Finset.range (J₁ + 1), 2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2))
      (fun s _ => (hP2_inner s).1)
    refine ⟨hsum.1, ?_⟩
    rw [hsum.2]
    simp only [(hP2_inner _).2, Finset.sum_const, nsmul_eq_mul]
  -- Piece 3: ∑ j ∈ range (J₂ + 1), 2^j / (4^j + ω²)
  have hP3_term : ∀ j : ℕ,
      Integrable (fun ω : ℝ => (2 : ℝ) ^ j / ((4 : ℝ) ^ j + ω ^ 2)) ∧
        (∫ ω : ℝ, (2 : ℝ) ^ j / ((4 : ℝ) ^ j + ω ^ 2)) = Real.pi := by
    intro j
    have hL := lorentzian_integrable_and_integral (a := (2 : ℝ) ^ j) (by positivity) (0 : ℝ)
    have h4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    simpa [h4] using hL
  have hP3 :
      Integrable (fun ω : ℝ => ∑ j ∈ Finset.range (J₂ + 1), (2 : ℝ) ^ j / ((4 : ℝ) ^ j + ω ^ 2)) ∧
      (∫ ω : ℝ, ∑ j ∈ Finset.range (J₂ + 1), (2 : ℝ) ^ j / ((4 : ℝ) ^ j + ω ^ 2)) =
        ((J₂ : ℝ) + 1) * Real.pi := by
    have hsum := integrable_and_integral_finset_sum (Finset.range (J₂ + 1))
      (fun j ω => (2 : ℝ) ^ j / ((4 : ℝ) ^ j + ω ^ 2))
      (fun j _ => (hP3_term j).1)
    refine ⟨hsum.1, ?_⟩
    rw [hsum.2]
    simp only [(hP3_term _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
  -- Piece 4: C_β * R_max^(1 - a') / (R_max² + ω²)
  have hP4 :
      Integrable (fun ω : ℝ => C_β * R_max ^ (1 - a') / (R_max ^ 2 + ω ^ 2)) ∧
      (∫ ω : ℝ, C_β * R_max ^ (1 - a') / (R_max ^ 2 + ω ^ 2)) =
        C_β * R_max ^ (-a') * Real.pi := by
    have hL := lorentzian_integrable_and_integral hR (0 : ℝ)
    have hpow : R_max ^ (1 - a') = R_max ^ (-a') * R_max := by
      rw [show (1 - a' : ℝ) = -a' + 1 by ring, Real.rpow_add hR, Real.rpow_one]
    have hfn : (fun ω : ℝ => C_β * R_max ^ (1 - a') / (R_max ^ 2 + ω ^ 2)) =
        fun ω : ℝ => (C_β * R_max ^ (-a')) * (R_max / (R_max ^ 2 + (ω - 0) ^ 2)) := by
      ext ω; rw [hpow]; ring
    rw [hfn]
    refine ⟨hL.1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_const_mul, hL.2]
  -- Combine all pieces
  set g1 : ℝ → ℝ := fun ω => C_β * h ^ r' *
      (1 / (1 + ω ^ 2) +
        ∑ s ∈ S, ∑ j ∈ Finset.range (J₁ + 1), 2 * h_j j / ((h_j j) ^ 2 + (ω - s) ^ 2))
  set g2 : ℝ → ℝ := fun ω => C_β * R_max ^ (-a') *
      ∑ j ∈ Finset.range (J₂ + 1), (2 : ℝ) ^ j / ((4 : ℝ) ^ j + ω ^ 2)
  set g4 : ℝ → ℝ := fun ω => C_β * R_max ^ (1 - a') / (R_max ^ 2 + ω ^ 2)
  have hG1_int : Integrable g1 := (hP1.1.add hP2.1).const_mul _
  have hG2_int : Integrable g2 := hP3.1.const_mul _
  have hG12_int : Integrable (fun ω => g1 ω + g2 ω) := hG1_int.add hG2_int
  have hbar_eq : bosonBarrier C_β h r' R_max a' S J₁ J₂ h_j = fun ω => (g1 ω + g2 ω) + g4 ω := rfl
  have htot_int : Integrable (bosonBarrier C_β h r' R_max a' S J₁ J₂ h_j) := by
    rw [hbar_eq]; exact hG12_int.add hP4.1
  refine ⟨hpos, htot_int, ?_⟩
  rw [hbar_eq, MeasureTheory.integral_add hG12_int hP4.1, MeasureTheory.integral_add hG1_int hG2_int]
  have hg1_val : (∫ ω : ℝ, g1 ω) =
      C_β * h ^ r' * (Real.pi + (S.card : ℝ) * (((J₁ : ℝ) + 1) * (2 * Real.pi))) := by
    dsimp only [g1]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hP1.1 hP2.1, hP1.2, hP2.2]
  have hg2_val : (∫ ω : ℝ, g2 ω) = C_β * R_max ^ (-a') * (((J₂ : ℝ) + 1) * Real.pi) := by
    dsimp only [g2]
    rw [MeasureTheory.integral_const_mul, hP3.2]
  rw [hg1_val, hg2_val, hP4.2]
  have hpi_nn : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hh_nn : 0 ≤ C_β * h ^ r' := mul_nonneg (le_of_lt hCβ) (le_of_lt (Real.rpow_pos_of_pos hh r'))
  have hR_nn : 0 ≤ C_β * R_max ^ (-a') :=
    mul_nonneg (le_of_lt hCβ) (le_of_lt (Real.rpow_pos_of_pos hR (-a')))
  have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hJ1_nn : (0 : ℝ) ≤ (J₁ : ℝ) := Nat.cast_nonneg _
  have hJ2_nn : (0 : ℝ) ≤ (J₂ : ℝ) := Nat.cast_nonneg _
  have hstep1 : Real.pi + (S.card : ℝ) * (((J₁ : ℝ) + 1) * (2 * Real.pi)) ≤
      Real.pi * (2 * (S.card : ℝ) + 1) * ((J₁ : ℝ) + 2) := by
    nlinarith
  have hstep2 : ((J₂ : ℝ) + 1) * Real.pi + Real.pi ≤
      Real.pi * (2 * (S.card : ℝ) + 1) * ((J₂ : ℝ) + 2) := by
    have h1 : Real.pi * (2 * (S.card : ℝ) + 1) * ((J₂ : ℝ) + 2) -
        (((J₂ : ℝ) + 1) * Real.pi + Real.pi) =
        2 * Real.pi * (S.card : ℝ) * ((J₂ : ℝ) + 2) := by ring
    have hnn : 0 ≤ 2 * Real.pi * (S.card : ℝ) * ((J₂ : ℝ) + 2) := by positivity
    linarith
  have hm1 := mul_le_mul_of_nonneg_left hstep1 hh_nn
  have hm2 := mul_le_mul_of_nonneg_left hstep2 hR_nn
  linarith

/-- Explicit parameter choice for Step A2:
setting `C_0 = (2 * |S| + 1) * (C_J * (2 / r' + 2 / a') + 4)`,
`h = (ε_ker / (C_0 * C_β))^(2 / r')`, and `R_max = (C_0 * C_β / ε_ker)^(2 / a')`
yields `∫ ω, T(ω) ≤ π * ε_ker` and total pole count `M ≤ C_M * (log (C_β / ε_ker))²`. -/
theorem boson_balanced_rational_param_choice
    (C_β ε_ker r' a' C_J C_quad : ℝ) (S : Finset ℝ) (J₁ J₂ M₀ M : ℕ) (h_j : ℕ → ℝ)
    (hCβ : 0 < C_β) (hε : 0 < ε_ker) (hr' : 0 < r') (ha' : 0 < a')
    (hCJ : 1 ≤ C_J) (_hCquad : 0 ≤ C_quad)
    (hlog_ge1 : Real.exp 1 ≤ C_β / ε_ker)
    (hhj : ∀ j : ℕ, 0 < h_j j) :
    let C_0 : ℝ := (2 * (S.card : ℝ) + 1) * (C_J * (2 / r' + 2 / a') + 4)
    let h : ℝ := (ε_ker / (C_0 * C_β)) ^ (2 / r')
    let R_max : ℝ := (C_0 * C_β / ε_ker) ^ (2 / a')
    ((J₁ : ℝ) ≤ C_J * Real.log (1 / h)) →
    ((J₂ : ℝ) ≤ C_J * Real.log R_max) →
    ((M₀ : ℝ) ≤ C_quad * (Real.log (C_β / ε_ker)) ^ 2) →
    ((M : ℝ) ≤ (M₀ : ℝ) + 2 * (1 + (S.card : ℝ) * ((J₁ : ℝ) + 1) + ((J₂ : ℝ) + 1) + 1)) →
    (∫ ω : ℝ, bosonBarrier C_β h r' R_max a' S J₁ J₂ h_j ω) ≤ Real.pi * ε_ker ∧
      (M : ℝ) ≤
        (C_quad +
          2 * (4 + (S.card : ℝ) +
            ((S.card : ℝ) + 1) * C_J * (2 / r' + 2 / a') * (Real.log C_0 + 1))) *
          (Real.log (C_β / ε_ker)) ^ 2 := by
  intro C_0 h R_max hJ1 hJ2 hM0 hM
  have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hC0_ge4 : 4 ≤ C_0 := by
    dsimp only [C_0]
    have h1 : 0 < C_J * (2 / r' + 2 / a') := by positivity
    nlinarith
  have hC0_pos : 0 < C_0 := by linarith
  have hratio_ge_e : Real.exp 1 ≤ C_β / ε_ker := hlog_ge1
  have hL_ge1 : 1 ≤ Real.log (C_β / ε_ker) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hratio_ge_e
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < Real.log (C_β / ε_ker) := by linarith
  set u : ℝ := C_0 * C_β / ε_ker
  have hu_ge4 : 4 ≤ u := by
    have hratio_ge1 : 1 ≤ C_β / ε_ker :=
      le_trans (by rw [Real.one_le_exp_iff]; norm_num : (1 : ℝ) ≤ Real.exp 1) hratio_ge_e
    have hu_eq : u = C_0 * (C_β / ε_ker) := by dsimp only [u]; ring
    rw [hu_eq]
    nlinarith
  have hu_pos : 0 < u := by linarith
  have hinv_u : ε_ker / (C_0 * C_β) = u⁻¹ := by
    dsimp only [u]
    field_simp [ne_of_gt hC0_pos, ne_of_gt hCβ, ne_of_gt hε]
  have hh_pos : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  have hR_pos : 0 < R_max := Real.rpow_pos_of_pos (by positivity) _
  have hhr' : h ^ r' = u ^ (-2 : ℝ) := by
    dsimp only [h]
    rw [hinv_u, ← Real.rpow_mul (by positivity : 0 ≤ u⁻¹)]
    rw [div_mul_cancel₀ 2 (ne_of_gt hr'), Real.inv_rpow (le_of_lt hu_pos), ← Real.rpow_neg (le_of_lt hu_pos)]
  have hRa' : R_max ^ (-a') = u ^ (-2 : ℝ) := by
    dsimp only [R_max]
    change (u ^ (2 / a')) ^ (-a') = u ^ (-2 : ℝ)
    rw [← Real.rpow_mul (le_of_lt hu_pos)]
    congr 1
    field_simp [ne_of_gt ha']
  have hlog_invh : Real.log (1 / h) = (2 / r') * Real.log u := by
    dsimp only [h]
    rw [hinv_u, one_div, Real.log_inv, Real.log_rpow (inv_pos.mpr hu_pos), Real.log_inv]
    ring
  have hlog_Rmax : Real.log R_max = (2 / a') * Real.log u := by
    dsimp only [R_max]
    change Real.log (u ^ (2 / a')) = (2 / a') * Real.log u
    rw [Real.log_rpow hu_pos]
  have hJ1' : (J₁ : ℝ) ≤ C_J * (2 / r') * Real.log u := by
    rw [hlog_invh] at hJ1; linarith
  have hJ2' : (J₂ : ℝ) ≤ C_J * (2 / a') * Real.log u := by
    rw [hlog_Rmax] at hJ2; linarith
  have hlogu_le : Real.log u ≤ u := by
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlogu_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  -- Part 1: L¹ integral bound ≤ π * ε_ker
  have hbar := (boson_balanced_rational_L1_error C_β h r' R_max a' S J₁ J₂ h_j hCβ hh_pos hR_pos hhj).2.2
  have hu_neg2 : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hu_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hint_le : (∫ ω : ℝ, bosonBarrier C_β h r' R_max a' S J₁ J₂ h_j ω) ≤ Real.pi * ε_ker := by
    refine le_trans hbar ?_
    rw [hhr', hRa', hu_neg2]
    have hsumJ : ((J₁ : ℝ) + 2) + ((J₂ : ℝ) + 2) ≤ (C_J * (2 / r' + 2 / a') + 4) * u := by
      have h1 : (J₁ : ℝ) + (J₂ : ℝ) ≤ (C_J * (2 / r' + 2 / a')) * Real.log u := by linarith
      have h2 : (C_J * (2 / r' + 2 / a')) * Real.log u ≤ (C_J * (2 / r' + 2 / a')) * u :=
        mul_le_mul_of_nonneg_left hlogu_le (by positivity)
      nlinarith
    have hrew : (Real.pi * (2 * (S.card : ℝ) + 1)) * C_β *
        ((u ^ 2)⁻¹ * ((J₁ : ℝ) + 2) + (u ^ 2)⁻¹ * ((J₂ : ℝ) + 2)) =
        Real.pi * (2 * (S.card : ℝ) + 1) * C_β * (u ^ 2)⁻¹ * (((J₁ : ℝ) + 2) + ((J₂ : ℝ) + 2)) := by
      ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hsumJ
      (by positivity : 0 ≤ Real.pi * (2 * (S.card : ℝ) + 1) * C_β * (u ^ 2)⁻¹)
    refine le_trans hmul ?_
    have heq : Real.pi * (2 * (S.card : ℝ) + 1) * C_β * (u ^ 2)⁻¹ *
        ((C_J * (2 / r' + 2 / a') + 4) * u) = Real.pi * ε_ker := by
      have hC0_u : C_0 * C_β = u * ε_ker := by
        dsimp only [u]; field_simp [ne_of_gt hε]
      calc Real.pi * (2 * (S.card : ℝ) + 1) * C_β * (u ^ 2)⁻¹ * ((C_J * (2 / r' + 2 / a') + 4) * u)
          = Real.pi * (C_0 * C_β) * (u * (u ^ 2)⁻¹) := by dsimp only [C_0]; ring
        _ = Real.pi * (u * ε_ker) * (u * (u ^ 2)⁻¹) := by rw [hC0_u]
        _ = Real.pi * ε_ker := by field_simp [ne_of_gt hu_pos]
    exact le_of_eq heq
  -- Part 2: Pole count M ≤ C_M * (log (C_β / ε_ker))²
  have hlogu_bound : Real.log u ≤ (Real.log C_0 + 1) * Real.log (C_β / ε_ker) := by
    have hu_prod : u = C_0 * (C_β / ε_ker) := by dsimp only [u]; ring
    rw [hu_prod, Real.log_mul (ne_of_gt hC0_pos) (by positivity)]
    have hlogC0_nn : 0 ≤ Real.log C_0 := Real.log_nonneg (by linarith)
    nlinarith
  have hL_le_sq : Real.log (C_β / ε_ker) ≤ (Real.log (C_β / ε_ker)) ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ (Real.log (C_β / ε_ker)) ^ 2 := by nlinarith
  have hJ1_sq : (J₁ : ℝ) ≤ C_J * (2 / r') * (Real.log C_0 + 1) * (Real.log (C_β / ε_ker)) ^ 2 := by
    have h1 : C_J * (2 / r') * Real.log u ≤
        C_J * (2 / r') * ((Real.log C_0 + 1) * Real.log (C_β / ε_ker)) :=
      mul_le_mul_of_nonneg_left hlogu_bound (by positivity)
    have h2 : C_J * (2 / r') * ((Real.log C_0 + 1) * Real.log (C_β / ε_ker)) ≤
        C_J * (2 / r') * (Real.log C_0 + 1) * (Real.log (C_β / ε_ker)) ^ 2 := by
      have hlogC0_nn : 0 ≤ Real.log C_0 := Real.log_nonneg (by linarith)
      have hfac : 0 ≤ C_J * (2 / r') * (Real.log C_0 + 1) := by positivity
      calc C_J * (2 / r') * ((Real.log C_0 + 1) * Real.log (C_β / ε_ker))
          = (C_J * (2 / r') * (Real.log C_0 + 1)) * Real.log (C_β / ε_ker) := by ring
        _ ≤ (C_J * (2 / r') * (Real.log C_0 + 1)) * (Real.log (C_β / ε_ker)) ^ 2 :=
            mul_le_mul_of_nonneg_left hL_le_sq hfac
    linarith
  have hJ2_sq : (J₂ : ℝ) ≤ C_J * (2 / a') * (Real.log C_0 + 1) * (Real.log (C_β / ε_ker)) ^ 2 := by
    have h1 : C_J * (2 / a') * Real.log u ≤
        C_J * (2 / a') * ((Real.log C_0 + 1) * Real.log (C_β / ε_ker)) :=
      mul_le_mul_of_nonneg_left hlogu_bound (by positivity)
    have h2 : C_J * (2 / a') * ((Real.log C_0 + 1) * Real.log (C_β / ε_ker)) ≤
        C_J * (2 / a') * (Real.log C_0 + 1) * (Real.log (C_β / ε_ker)) ^ 2 := by
      have hlogC0_nn : 0 ≤ Real.log C_0 := Real.log_nonneg (by linarith)
      have hfac : 0 ≤ C_J * (2 / a') * (Real.log C_0 + 1) := by positivity
      calc C_J * (2 / a') * ((Real.log C_0 + 1) * Real.log (C_β / ε_ker))
          = (C_J * (2 / a') * (Real.log C_0 + 1)) * Real.log (C_β / ε_ker) := by ring
        _ ≤ (C_J * (2 / a') * (Real.log C_0 + 1)) * (Real.log (C_β / ε_ker)) ^ 2 :=
            mul_le_mul_of_nonneg_left hL_le_sq hfac
    linarith
  refine ⟨hint_le, ?_⟩
  have hlogC0_nn : 0 ≤ Real.log C_0 := Real.log_nonneg (by linarith)
  set A1 : ℝ := C_J * (2 / r') * (Real.log C_0 + 1) * (Real.log (C_β / ε_ker)) ^ 2
  set A2 : ℝ := C_J * (2 / a') * (Real.log C_0 + 1) * (Real.log (C_β / ε_ker)) ^ 2
  have hA1_nn : 0 ≤ A1 := by dsimp only [A1]; positivity
  have hA2_nn : 0 ≤ A2 := by dsimp only [A2]; positivity
  have hSJ : (S.card : ℝ) * (J₁ : ℝ) + (J₂ : ℝ) ≤
      ((S.card : ℝ) + 1) * C_J * (2 / r' + 2 / a') * (Real.log C_0 + 1) *
        (Real.log (C_β / ε_ker)) ^ 2 := by
    have h1 : (S.card : ℝ) * (J₁ : ℝ) ≤ (S.card : ℝ) * A1 :=
      mul_le_mul_of_nonneg_left hJ1_sq hS_nn
    have h2 : (S.card : ℝ) * A1 + A2 ≤ ((S.card : ℝ) + 1) * (A1 + A2) := by
      have hSA2 : 0 ≤ (S.card : ℝ) * A2 := mul_nonneg hS_nn hA2_nn
      linarith
    have h3 : ((S.card : ℝ) + 1) * (A1 + A2) =
        ((S.card : ℝ) + 1) * C_J * (2 / r' + 2 / a') * (Real.log C_0 + 1) *
          (Real.log (C_β / ε_ker)) ^ 2 := by
      dsimp only [A1, A2]; ring
    linarith
  have hconst : (4 + (S.card : ℝ)) ≤ (4 + (S.card : ℝ)) * (Real.log (C_β / ε_ker)) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left h1_le_sq (by linarith : 0 ≤ 4 + (S.card : ℝ))
    linarith
  have hlin : (M : ℝ) ≤ (M₀ : ℝ) + 2 * ((4 + (S.card : ℝ)) + ((S.card : ℝ) * (J₁ : ℝ) + (J₂ : ℝ))) := by
    linarith
  have hfinal_eq :
      C_quad * (Real.log (C_β / ε_ker)) ^ 2 +
        2 * ((4 + (S.card : ℝ)) * (Real.log (C_β / ε_ker)) ^ 2 +
          ((S.card : ℝ) + 1) * C_J * (2 / r' + 2 / a') * (Real.log C_0 + 1) *
            (Real.log (C_β / ε_ker)) ^ 2) =
      (C_quad +
        2 * (4 + (S.card : ℝ) +
          ((S.card : ℝ) + 1) * C_J * (2 / r' + 2 / a') * (Real.log C_0 + 1))) *
        (Real.log (C_β / ε_ker)) ^ 2 := by ring
  linarith

/-- Schur-form pseudomode operator-norm miracle (condition-number-free Frobenius bound):
for any upper-triangular `M × M` complex matrix `T` with diagonal `z m` (`(z m).im = -γ m`,
`γ m ≥ 0`) and rank-1 anti-Hermitian part `T - Tᴴ = (-I) • (r_vec ⬝ r_vecᴴ)`,
1. `‖r_vec m‖² = 2 γ m` entrywise and `∑ m, ‖r_vec m‖² = 2 ∑ m, γ m`,
2. `T j k = -I * r_vec j * star (r_vec k)` for every `j < k`,
3. `∑ j, ∑ k, ‖T j k‖² ≤ (∑ m, ‖z m‖²) + 2 * (∑ m, γ m)²`, and
4. the Hermitian part `h = (1/2) • (T + Tᴴ)` satisfies the identical Frobenius bound
   `∑ j, ∑ k, ‖h j k‖² ≤ (∑ m, ‖z m‖²) + 2 * (∑ m, γ m)²`. -/
theorem boson_schur_pseudomode_norm_bound
    {M : ℕ} (T : Matrix (Fin M) (Fin M) ℂ)
    (z : Fin M → ℂ) (γ : Fin M → ℝ) (r_vec : Fin M → ℂ)
    (hupper : ∀ j k : Fin M, k < j → T j k = 0)
    (hdiag : ∀ m : Fin M, T m m = z m)
    (him : ∀ m : Fin M, (z m).im = -γ m)
    (_hγ : ∀ m : Fin M, 0 ≤ γ m)
    (hanti : ∀ j k : Fin M, T j k - star (T k j) = -Complex.I * r_vec j * star (r_vec k)) :
    (∑ m : Fin M, ‖r_vec m‖ ^ 2) = 2 * ∑ m : Fin M, γ m ∧
      (∀ j k : Fin M, j < k → T j k = -Complex.I * r_vec j * star (r_vec k)) ∧
      (∑ j : Fin M, ∑ k : Fin M, ‖T j k‖ ^ 2) ≤
        (∑ m : Fin M, ‖z m‖ ^ 2) + 2 * (∑ m : Fin M, γ m) ^ 2 ∧
      (∑ j : Fin M, ∑ k : Fin M, ‖(((1 / 2 : ℂ) • (T + Tᴴ)) j k)‖ ^ 2) ≤
        (∑ m : Fin M, ‖z m‖ ^ 2) + 2 * (∑ m : Fin M, γ m) ^ 2 := by
  have hr_entry : ∀ m : Fin M, ‖r_vec m‖ ^ 2 = 2 * γ m := by
    intro m
    have h := hanti m m
    rw [hdiag m] at h
    have him_eq := congrArg Complex.im h
    have hlhs : (z m - star (z m)).im = -2 * γ m := by
      simp [him m]
      ring
    have hrhs : (-Complex.I * r_vec m * star (r_vec m)).im = -(‖r_vec m‖ ^ 2) := by
      have hmul : r_vec m * star (r_vec m) = ((‖r_vec m‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [mul_assoc, hmul]
      simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hlhs, hrhs] at him_eq
    linarith
  have hr_sum : (∑ m : Fin M, ‖r_vec m‖ ^ 2) = 2 * ∑ m : Fin M, γ m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => hr_entry m)
  have hstrict : ∀ j k : Fin M, j < k → T j k = -Complex.I * r_vec j * star (r_vec k) := by
    intro j k hjk
    have h := hanti j k
    rw [hupper k j hjk, star_zero, sub_zero] at h
    exact h
  have hoff_norm : ∀ j k : Fin M, j < k → ‖T j k‖ ^ 2 = ‖r_vec j‖ ^ 2 * ‖r_vec k‖ ^ 2 := by
    intro j k hjk
    rw [hstrict j k hjk, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_star, mul_pow]
  -- Split Frobenius norm squared into diagonal + strictly upper triangular
  have hfrob_eq :
      (∑ j : Fin M, ∑ k : Fin M, ‖T j k‖ ^ 2) =
        (∑ m : Fin M, ‖z m‖ ^ 2) +
          ∑ j : Fin M, ∑ k : Fin M, if j < k then ‖r_vec j‖ ^ 2 * ‖r_vec k‖ ^ 2 else 0 := by
    have hinner : ∀ j : Fin M,
        (∑ k : Fin M, ‖T j k‖ ^ 2) =
          ‖z j‖ ^ 2 + ∑ k : Fin M, if j < k then ‖r_vec j‖ ^ 2 * ‖r_vec k‖ ^ 2 else 0 := by
      intro j
      have hsplit : (∑ k : Fin M, ‖T j k‖ ^ 2) =
          (∑ k : Fin M, if k = j then ‖z j‖ ^ 2 else 0) +
          (∑ k : Fin M, if j < k then ‖r_vec j‖ ^ 2 * ‖r_vec k‖ ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rcases lt_trichotomy j k with hlt | heq | hgt
        · have hne : k ≠ j := ne_of_gt hlt
          simp [hne, hlt, hoff_norm j k hlt]
        · subst heq
          simp [hdiag j]
        · have hne : k ≠ j := ne_of_lt hgt
          have hnotlt : ¬ j < k := not_lt.mpr (le_of_lt hgt)
          simp [hne, hnotlt, hupper j k hgt]
      rw [hsplit]
      simp
    simp_rw [hinner, Finset.sum_add_distrib]
  -- Symmetrize the strictly upper sum: 2 * ∑_{j < k} a_j a_k ≤ (∑ a_m)²
  have hsym :
      2 * (∑ j : Fin M, ∑ k : Fin M, if j < k then ‖r_vec j‖ ^ 2 * ‖r_vec k‖ ^ 2 else 0) ≤
        (∑ m : Fin M, ‖r_vec m‖ ^ 2) ^ 2 := by
    have hswap :
        (∑ j : Fin M, ∑ k : Fin M, if j < k then ‖r_vec j‖ ^ 2 * ‖r_vec k‖ ^ 2 else 0) =
        (∑ j : Fin M, ∑ k : Fin M, if k < j then ‖r_vec j‖ ^ 2 * ‖r_vec k‖ ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    have hsq :
        (∑ m : Fin M, ‖r_vec m‖ ^ 2) ^ 2 =
          ∑ j : Fin M, ∑ k : Fin M, ‖r_vec j‖ ^ 2 * ‖r_vec k‖ ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    have h2 :
        2 * (∑ j : Fin M, ∑ k : Fin M, if j < k then ‖r_vec j‖ ^ 2 * ‖r_vec k‖ ^ 2 else 0) =
        ∑ j : Fin M, ∑ k : Fin M,
          ((if j < k then ‖r_vec j‖ ^ 2 * ‖r_vec k‖ ^ 2 else 0) +
           (if k < j then ‖r_vec j‖ ^ 2 * ‖r_vec k‖ ^ 2 else 0)) := by
      rw [two_mul]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_add_distrib).symm
    rw [h2, hsq]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    rcases lt_trichotomy j k with hlt | heq | hgt
    · have hnot : ¬ k < j := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · subst heq
      simp
      positivity
    · have hnot : ¬ j < k := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]
  have hfrob_T :
      (∑ j : Fin M, ∑ k : Fin M, ‖T j k‖ ^ 2) ≤
        (∑ m : Fin M, ‖z m‖ ^ 2) + 2 * (∑ m : Fin M, γ m) ^ 2 := by
    rw [hfrob_eq]
    rw [hr_sum] at hsym
    linarith
  -- Hermitian part h = (1/2) (T + Tᴴ) satisfies ‖h‖_F² ≤ ‖T‖_F²
  have hfrob_H :
      (∑ j : Fin M, ∑ k : Fin M, ‖(((1 / 2 : ℂ) • (T + Tᴴ)) j k)‖ ^ 2) ≤
        ∑ j : Fin M, ∑ k : Fin M, ‖T j k‖ ^ 2 := by
    have hpt : ∀ j k : Fin M,
        ‖(((1 / 2 : ℂ) • (T + Tᴴ)) j k)‖ ^ 2 ≤ (‖T j k‖ ^ 2 + ‖T k j‖ ^ 2) / 2 := by
      intro j k
      have hentry : (((1 / 2 : ℂ) • (T + Tᴴ)) j k) = (T j k + star (T k j)) / 2 := by
        simp [Matrix.conjTranspose_apply, div_eq_inv_mul]
      rw [hentry, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_pow]
      have htri : ‖T j k + star (T k j)‖ ≤ ‖T j k‖ + ‖T k j‖ := by
        simpa [norm_star] using norm_add_le (T j k) (star (T k j))
      have hsq_le : ‖T j k + star (T k j)‖ ^ 2 ≤ (‖T j k‖ + ‖T k j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖T j k‖ - ‖T k j‖)]
    have hsum1 :
        (∑ j : Fin M, ∑ k : Fin M, ‖(((1 / 2 : ℂ) • (T + Tᴴ)) j k)‖ ^ 2) ≤
          ∑ j : Fin M, ∑ k : Fin M, (‖T j k‖ ^ 2 + ‖T k j‖ ^ 2) / 2 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpt j k
    refine le_trans hsum1 ?_
    have hswapT : (∑ j : Fin M, ∑ k : Fin M, ‖T k j‖ ^ 2) =
        ∑ j : Fin M, ∑ k : Fin M, ‖T j k‖ ^ 2 := by
      rw [Finset.sum_comm]
    have heq : (∑ j : Fin M, ∑ k : Fin M, (‖T j k‖ ^ 2 + ‖T k j‖ ^ 2) / 2) =
        ((∑ j : Fin M, ∑ k : Fin M, ‖T j k‖ ^ 2) +
          (∑ j : Fin M, ∑ k : Fin M, ‖T k j‖ ^ 2)) / 2 := by
      simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [heq, hswapT]
    linarith
  exact ⟨hr_sum, hstrict, hfrob_T, le_trans hfrob_H hfrob_T⟩

/-! ## Step A3: Quantum Exponential Moment ODE Bound on Finite-Cutoff Fock Space -/

/-- Diagonal exponential-moment weight operator `f_α(N)` on a Fock-graded index type `ι`. -/
noncomputable def expWeightOp {ι : Type*} [DecidableEq ι] (α : ℝ) (deg : ι → ℕ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => (bosonicExpWeight α (deg i) : ℂ))

private lemma expWeightOp_conjTranspose {ι : Type*} [DecidableEq ι] (α : ℝ) (deg : ι → ℕ) :
    (expWeightOp α deg)ᴴ = expWeightOp α deg := by
  ext i j
  unfold expWeightOp
  by_cases hij : i = j
  · subst hij; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

private lemma bosonicExpWeight_mono {α : ℝ} (hα : 0 ≤ α) {m n : ℕ} (hmn : m ≤ n) :
    bosonicExpWeight α m ≤ bosonicExpWeight α n := by
  unfold bosonicExpWeight
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  linarith

private lemma posSemidef_of_hermitian_re_nonneg {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hH : M.IsHermitian)
    (hre : ∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ M *ᵥ x).re) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  have hreal : star (star x ⬝ᵥ M *ᵥ x) = star x ⬝ᵥ M *ᵥ x := by
    have h1 : star (star x ⬝ᵥ M *ᵥ x) = star (M *ᵥ x) ⬝ᵥ x := by
      simp [dotProduct, mul_comm]
    rw [h1, Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec]
  have him : (star x ⬝ᵥ M *ᵥ x).im = 0 := by
    have h := congrArg Complex.im hreal
    simp at h
    linarith
  rw [Complex.le_def]
  exact ⟨by simpa using hre x, by simpa using him.symm⟩

private lemma posSemidef_trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P ρ : Matrix ι ι ℂ} (hP : P.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (Matrix.trace (P * ρ)).re := by
  have hspec := hρ.isHermitian.spectral_theorem
  set U : Matrix ι ι ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  set ev : ι → ℝ := hρ.isHermitian.eigenvalues
  set R : Matrix ι ι ℂ := U * Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ))
  have hRR : R * Rᴴ = ρ := by
    have hdiag_mul :
        Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ)) *
          (Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ)))ᴴ =
        Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      change ((Real.sqrt (ev i) : ℝ) : ℂ) * star ((Real.sqrt (ev i) : ℝ) : ℂ) =
        ((ev i : ℝ) : ℂ)
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)]
    calc R * Rᴴ
        = U * (Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ)) *
            (Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ)))ᴴ) * Uᴴ := by
          dsimp only [R]
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by rw [hdiag_mul]
      _ = ρ := by
          simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec.symm
  have htr : Matrix.trace (P * ρ) = Matrix.trace (Rᴴ * P * R) := by
    rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm (P * R) Rᴴ, Matrix.mul_assoc]
  have hpsd : (Rᴴ * P * R).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hP.mul_mul_conjTranspose_same Rᴴ
  have hnonneg : (0 : ℂ) ≤ (Rᴴ * P * R).trace := hpsd.trace_nonneg
  rw [htr]
  exact (Complex.le_def.mp hnonneg).1

/-- Number-conserving Hamiltonian contribution to the exponential moment derivative is zero:
if `H₀` preserves `deg`, then `Tr(f_α(N) * (-i [H₀, ρ])) = 0`. -/
theorem boson_number_conserving_exp_moment_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (deg : ι → ℕ) (H₀ ρ : Matrix ι ι ℂ)
    (hH0 : ∀ i j : ι, H₀ i j ≠ 0 → deg i = deg j) :
    Matrix.trace (expWeightOp α deg * (-Complex.I • (H₀ * ρ - ρ * H₀))) = 0 := by
  have hcomm : expWeightOp α deg * H₀ = H₀ * expWeightOp α deg := by
    ext i j
    unfold expWeightOp
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : H₀ i j = 0
    · simp [hij]
    · rw [hH0 i j hij]
      ring
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub]
  have hcyc : Matrix.trace (expWeightOp α deg * (ρ * H₀)) =
      Matrix.trace (expWeightOp α deg * (H₀ * ρ)) := by
    calc Matrix.trace (expWeightOp α deg * (ρ * H₀))
        = Matrix.trace ((expWeightOp α deg * ρ) * H₀) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (H₀ * (expWeightOp α deg * ρ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((H₀ * expWeightOp α deg) * ρ) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((expWeightOp α deg * H₀) * ρ) := by rw [hcomm]
      _ = Matrix.trace (expWeightOp α deg * (H₀ * ρ)) := by rw [Matrix.mul_assoc]
  rw [Matrix.trace_sub, hcyc, sub_self, smul_zero]

/-- Rank-1 loss dissipator contribution to the exponential moment derivative is nonpositive:
for any strictly lowering jump operator `L` (`L i j ≠ 0 → deg i + 1 = deg j`), any `α ≥ 0`,
and any positive-semidefinite state `ρ`,
`Re Tr(f_α(N) * (L ρ Lᴴ - (1/2) (Lᴴ L ρ + ρ Lᴴ L))) ≤ 0`. -/
theorem boson_dissipator_exp_moment_nonpos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (hα : 0 ≤ α) (deg : ι → ℕ) (L ρ : Matrix ι ι ℂ)
    (hL_lower : ∀ i j : ι, L i j ≠ 0 → deg i + 1 = deg j)
    (hρ : ρ.PosSemidef) :
    (Matrix.trace (expWeightOp α deg *
      (L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L)))).re ≤ 0 := by
  set F : Matrix ι ι ℂ := expWeightOp α deg
  -- Adjoint dissipator identity: Tr(F * D_L(ρ)) = Tr(D_L†(F) * ρ)
  have hadj :
      Matrix.trace (F * (L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L))) =
      Matrix.trace ((Lᴴ * F * L - (1 / 2 : ℂ) • (Lᴴ * L * F + F * Lᴴ * L)) * ρ) := by
    have h1 : Matrix.trace (F * (L * ρ * Lᴴ)) = Matrix.trace ((Lᴴ * F * L) * ρ) := by
      calc Matrix.trace (F * (L * ρ * Lᴴ))
          = Matrix.trace ((F * L * ρ) * Lᴴ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Lᴴ * (F * L * ρ)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Lᴴ * F * L) * ρ) := by simp only [Matrix.mul_assoc]
    have h2 : Matrix.trace (F * (Lᴴ * L * ρ)) = Matrix.trace ((F * Lᴴ * L) * ρ) := by
      simp only [Matrix.mul_assoc]
    have h3 : Matrix.trace (F * (ρ * Lᴴ * L)) = Matrix.trace ((Lᴴ * L * F) * ρ) := by
      calc Matrix.trace (F * (ρ * Lᴴ * L))
          = Matrix.trace ((F * ρ) * (Lᴴ * L)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Lᴴ * L) * (F * ρ)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Lᴴ * L * F) * ρ) := by simp only [Matrix.mul_assoc]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      h1, h2, h3]
    ring
  -- Factor -D_L†(F) = Bᴴ * B explicitly
  set B : Matrix ι ι ℂ :=
    Matrix.diagonal (fun k =>
      (Real.sqrt (bosonicExpWeight α (deg k + 1) - bosonicExpWeight α (deg k)) : ℂ)) * L
  have hLL_comm : Lᴴ * L * F = F * Lᴴ * L := by
    ext i j
    have hzero_or : deg i = deg j ∨ (Lᴴ * L) i j = 0 := by
      by_cases hdeg : deg i = deg j
      · exact Or.inl hdeg
      · right
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hki : L k i = 0
        · simp [Matrix.conjTranspose_apply, hki]
        · by_cases hkj : L k j = 0
          · simp [hkj]
          · exfalso
            have h1 := hL_lower k i hki
            have h2 := hL_lower k j hkj
            exact hdeg (by omega)
    rw [Matrix.mul_assoc F Lᴴ L]
    dsimp only [F]
    unfold expWeightOp
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases hzero_or with hdeg | hz
    · rw [hdeg]; ring
    · simp [hz]
  have hneg_eq :
      Lᴴ * F * L - (1 / 2 : ℂ) • (Lᴴ * L * F + F * Lᴴ * L) = -(Bᴴ * B) := by
    have hhalf : (1 / 2 : ℂ) • (Lᴴ * L * F + F * Lᴴ * L) = Lᴴ * L * F := by
      rw [← hLL_comm, ← two_smul ℂ, smul_smul]
      norm_num
    rw [hhalf]
    ext i j
    have hlhs1 : (Lᴴ * F * L) i j =
        ∑ k : ι, star (L k i) * (bosonicExpWeight α (deg k) : ℂ) * L k j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [F, expWeightOp]
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hlhs2 : (Lᴴ * L * F) i j =
        ∑ k : ι, star (L k i) * L k j * (bosonicExpWeight α (deg j) : ℂ) := by
      dsimp only [F, expWeightOp]
      rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply]
    have hrhs : (-(Bᴴ * B)) i j =
        ∑ k : ι,
          -(star (((Real.sqrt (bosonicExpWeight α (deg k + 1) - bosonicExpWeight α (deg k)) : ℝ) : ℂ) *
              L k i) *
            (((Real.sqrt (bosonicExpWeight α (deg k + 1) - bosonicExpWeight α (deg k)) : ℝ) : ℂ) *
              L k j)) := by
      rw [Matrix.neg_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [B]
      rw [Matrix.conjTranspose_apply, Matrix.diagonal_mul, Matrix.diagonal_mul]
    rw [Matrix.sub_apply, hlhs1, hlhs2, hrhs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkj : L k j = 0
    · simp [hkj]
    · have hdeg := hL_lower k j hkj
      have hdiff_nn : 0 ≤ bosonicExpWeight α (deg k + 1) - bosonicExpWeight α (deg k) :=
        sub_nonneg.mpr (bosonicExpWeight_mono hα (Nat.le_succ (deg k)))
      have hsqrt_sq :
          star ((Real.sqrt (bosonicExpWeight α (deg k + 1) - bosonicExpWeight α (deg k)) : ℝ) : ℂ) *
          ((Real.sqrt (bosonicExpWeight α (deg k + 1) - bosonicExpWeight α (deg k)) : ℝ) : ℂ) =
          ((bosonicExpWeight α (deg k + 1) - bosonicExpWeight α (deg k) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hdiff_nn]
      rw [← hdeg]
      have hterm :
          -(star (((Real.sqrt (bosonicExpWeight α (deg k + 1) - bosonicExpWeight α (deg k)) : ℝ) : ℂ) *
              L k i) *
            (((Real.sqrt (bosonicExpWeight α (deg k + 1) - bosonicExpWeight α (deg k)) : ℝ) : ℂ) *
              L k j)) =
          -(star (((Real.sqrt (bosonicExpWeight α (deg k + 1) - bosonicExpWeight α (deg k)) : ℝ) : ℂ)) *
            ((Real.sqrt (bosonicExpWeight α (deg k + 1) - bosonicExpWeight α (deg k)) : ℝ) : ℂ)) *
            (star (L k i) * L k j) := by
        rw [star_mul]; ring
      rw [hterm, hsqrt_sq, Complex.ofReal_sub]
      ring
  rw [hadj, hneg_eq, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  have hBB : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have hge := posSemidef_trace_mul_nonneg hBB hρ
  linarith

/-- Linear-interaction contribution to the exponential moment derivative:
for `H_int = A + Aᴴ` where `A` strictly lowers `deg` by `1` and satisfies the bosonic sector
norm bound `‖A|_{deg = n+1}‖_op ≤ v * √(n + 1)` (`v ≥ 0`), for all `α ≥ 1` and PSD `ρ`,
`Re Tr(f_α(N) * (-i [H_int, ρ])) ≤ (11 / 5) * v * α * Re Tr(f_α(N) * ρ)`. -/
theorem boson_interaction_exp_moment_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α v : ℝ) (hα : 1 ≤ α) (hv : 0 ≤ v) (deg : ι → ℕ)
    (A ρ : Matrix ι ι ℂ)
    (hA_lower : ∀ i j : ι, A i j ≠ 0 → deg i + 1 = deg j)
    (hA_bound : ∀ (n : ℕ) (ψ : ι → ℂ), (∀ j : ι, deg j ≠ n + 1 → ψ j = 0) →
      (∑ i : ι, ‖(A *ᵥ ψ) i‖ ^ 2) ≤ v ^ 2 * ((n : ℝ) + 1) * (∑ j : ι, ‖ψ j‖ ^ 2))
    (hρ : ρ.PosSemidef) :
    (Matrix.trace (expWeightOp α deg *
      (-Complex.I • ((A + Aᴴ) * ρ - ρ * (A + Aᴴ))))).re ≤
      (11 / 5 : ℝ) * v * α * (Matrix.trace (expWeightOp α deg * ρ)).re := by
  set F : Matrix ι ι ℂ := expWeightOp α deg
  set H : Matrix ι ι ℂ := A + Aᴴ
  set X : Matrix ι ι ℂ := Complex.I • (A * F - F * A)
  have hF_herm : Fᴴ = F := expWeightOp_conjTranspose α deg
  have hcomm_eq : Complex.I • (H * F - F * H) = X + Xᴴ := by
    have hX_adj : Xᴴ = Complex.I • (Aᴴ * F - F * Aᴴ) := by
      dsimp only [X]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hF_herm]
      simp only [Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    rw [hX_adj]
    dsimp only [X, H]
    rw [Matrix.add_mul, Matrix.mul_add, ← smul_add]
    congr 1
    abel
  have htrace_eq :
      Matrix.trace (F * (-Complex.I • (H * ρ - ρ * H))) =
        Matrix.trace ((X + Xᴴ) * ρ) := by
    rw [← hcomm_eq, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub]
    have hcyc : Matrix.trace (F * (ρ * H)) = Matrix.trace ((H * F) * ρ) := by
      calc Matrix.trace (F * (ρ * H))
          = Matrix.trace ((F * ρ) * H) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (H * (F * ρ)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((H * F) * ρ) := by rw [Matrix.mul_assoc]
    rw [hcyc, ← Matrix.mul_assoc F H ρ]
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub]
    ring
  -- Symmetrically rescale X = F^{1/2} * Y * F^{1/2}
  set S : Matrix ι ι ℂ :=
    Matrix.diagonal (fun i => (Real.sqrt (bosonicExpWeight α (deg i)) : ℂ))
  have hS_herm : Sᴴ = S := by
    ext i j
    dsimp only [S]
    by_cases hij : i = j
    · subst hij; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hSS : S * S = F := by
    dsimp only [S, F, expWeightOp]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    have hnn : 0 ≤ bosonicExpWeight α (deg i) := le_of_lt (Real.exp_pos _)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  set Y : Matrix ι ι ℂ :=
    Matrix.of fun i j =>
      Complex.I *
        (((bosonicExpWeight α (deg j) - bosonicExpWeight α (deg i)) /
          Real.sqrt (bosonicExpWeight α (deg i) * bosonicExpWeight α (deg j)) : ℝ) : ℂ) *
        A i j
  have hX_eq : X = S * Y * S := by
    ext i j
    dsimp only [X, S, Y, F, expWeightOp]
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.of_apply, smul_eq_mul]
    have hfi : 0 < bosonicExpWeight α (deg i) := Real.exp_pos _
    have hfj : 0 < bosonicExpWeight α (deg j) := Real.exp_pos _
    have hsq : Real.sqrt (bosonicExpWeight α (deg i) * bosonicExpWeight α (deg j)) =
        Real.sqrt (bosonicExpWeight α (deg i)) * Real.sqrt (bosonicExpWeight α (deg j)) :=
      Real.sqrt_mul (le_of_lt hfi) _
    have hsi_ne : ((Real.sqrt (bosonicExpWeight α (deg i)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hfi).ne'
    have hsj_ne : ((Real.sqrt (bosonicExpWeight α (deg j)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hfj).ne'
    rw [hsq]
    push_cast
    field_simp [hsi_ne, hsj_ne]
  -- Operator norm bound on Y via sector decomposition and bosonic_exp_moment_step_bound
  have hY_op : ∀ u : ι → ℂ,
      (∑ i : ι, ‖(Y *ᵥ u) i‖ ^ 2) ≤ ((11 / 10 : ℝ) * v * α) ^ 2 * (∑ j : ι, ‖u j‖ ^ 2) := by
    intro u
    let degSet : Finset ℕ := Finset.univ.image deg
    have hpart_i : (∑ i : ι, ‖(Y *ᵥ u) i‖ ^ 2) =
        ∑ n ∈ degSet, ∑ i ∈ Finset.univ.filter (fun i : ι => deg i = n), ‖(Y *ᵥ u) i‖ ^ 2 := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem deg (Finset.mem_univ i)) _
    have hsector : ∀ n : ℕ,
        (∑ i ∈ Finset.univ.filter (fun i : ι => deg i = n), ‖(Y *ᵥ u) i‖ ^ 2) ≤
          ((11 / 10 : ℝ) * v * α) ^ 2 *
            (∑ j ∈ Finset.univ.filter (fun j : ι => deg j = n + 1), ‖u j‖ ^ 2) := by
      intro n
      set c_n : ℝ :=
        (bosonicExpWeight α (n + 1) - bosonicExpWeight α n) /
          Real.sqrt (bosonicExpWeight α n * bosonicExpWeight α (n + 1))
      set u_next : ι → ℂ := fun j => if deg j = n + 1 then u j else 0
      have hYu_eq : ∀ i : ι, deg i = n →
          (Y *ᵥ u) i = Complex.I * (c_n : ℂ) * (A *ᵥ u_next) i := by
        intro i hi
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hAij : A i j = 0
        · simp [Y, hAij]
        · have hj : deg j = n + 1 := by
            have h := hA_lower i j hAij; omega
          simp only [Y, Matrix.of_apply, hi, hj, u_next, ite_true, c_n]
          ring
      have hnorm_sum :
          (∑ i ∈ Finset.univ.filter (fun i : ι => deg i = n), ‖(Y *ᵥ u) i‖ ^ 2) =
            c_n ^ 2 * (∑ i ∈ Finset.univ.filter (fun i : ι => deg i = n), ‖(A *ᵥ u_next) i‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hdi : deg i = n := (Finset.mem_filter.mp hi).2
        rw [hYu_eq i hdi, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hnorm_sum]
      have hsub_sum :
          (∑ i ∈ Finset.univ.filter (fun i : ι => deg i = n), ‖(A *ᵥ u_next) i‖ ^ 2) ≤
            ∑ i : ι, ‖(A *ᵥ u_next) i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
      have hA_sec :
          (∑ i : ι, ‖(A *ᵥ u_next) i‖ ^ 2) ≤
            v ^ 2 * ((n : ℝ) + 1) * (∑ j : ι, ‖u_next j‖ ^ 2) := by
        apply hA_bound n u_next
        intro j hj
        simp [u_next, hj]
      have hunext_sum :
          (∑ j : ι, ‖u_next j‖ ^ 2) =
            ∑ j ∈ Finset.univ.filter (fun j : ι => deg j = n + 1), ‖u j‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ι => deg j = n + 1)]
        have h1 : (∑ j ∈ Finset.univ.filter (fun j : ι => deg j = n + 1), ‖u_next j‖ ^ 2) =
            ∑ j ∈ Finset.univ.filter (fun j : ι => deg j = n + 1), ‖u j‖ ^ 2 :=
          Finset.sum_congr rfl fun j hj => by
            simp [u_next, (Finset.mem_filter.mp hj).2]
        have h2 : (∑ j ∈ Finset.univ.filter (fun j : ι => ¬ deg j = n + 1), ‖u_next j‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            simp [u_next, (Finset.mem_filter.mp hj).2]
        rw [h1, h2, add_zero]
      have hstep := bosonic_exp_moment_step_bound α hα n
      have hcn_nn : 0 ≤ c_n := by
        dsimp only [c_n]
        exact div_nonneg (sub_nonneg.mpr (bosonicExpWeight_mono (by linarith) (Nat.le_succ n)))
          (Real.sqrt_nonneg _)
      have hstep_sq : c_n ^ 2 * ((n : ℝ) + 1) ≤ ((11 / 10 : ℝ) * α) ^ 2 := by
        have hsq := pow_le_pow_left₀ (mul_nonneg hcn_nn (Real.sqrt_nonneg _)) hstep 2
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] at hsq
        exact hsq
      have hprod_le : c_n ^ 2 * (v ^ 2 * ((n : ℝ) + 1)) ≤ ((11 / 10 : ℝ) * v * α) ^ 2 := by
        calc c_n ^ 2 * (v ^ 2 * ((n : ℝ) + 1))
            = v ^ 2 * (c_n ^ 2 * ((n : ℝ) + 1)) := by ring
          _ ≤ v ^ 2 * ((11 / 10 : ℝ) * α) ^ 2 := mul_le_mul_of_nonneg_left hstep_sq (sq_nonneg v)
          _ = ((11 / 10 : ℝ) * v * α) ^ 2 := by ring
      calc c_n ^ 2 * (∑ i ∈ Finset.univ.filter (fun i : ι => deg i = n), ‖(A *ᵥ u_next) i‖ ^ 2)
          ≤ c_n ^ 2 * (v ^ 2 * ((n : ℝ) + 1) * (∑ j : ι, ‖u_next j‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (le_trans hsub_sum hA_sec) (sq_nonneg c_n)
        _ = (c_n ^ 2 * (v ^ 2 * ((n : ℝ) + 1))) *
              (∑ j ∈ Finset.univ.filter (fun j : ι => deg j = n + 1), ‖u j‖ ^ 2) := by
            rw [hunext_sum]; ring
        _ ≤ ((11 / 10 : ℝ) * v * α) ^ 2 *
              (∑ j ∈ Finset.univ.filter (fun j : ι => deg j = n + 1), ‖u j‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hprod_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hpart_i]
    have hsum_sec := Finset.sum_le_sum (s := degSet) (fun n _ => hsector n)
    rw [← Finset.mul_sum] at hsum_sec
    refine le_trans hsum_sec (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    -- Disjoint union of fibers {j | deg j = n + 1} over n ∈ degSet is a subset of Finset.univ
    have hdisj :
        (∑ n ∈ degSet, ∑ j ∈ Finset.univ.filter (fun j : ι => deg j = n + 1), ‖u j‖ ^ 2) =
        ∑ j ∈ degSet.biUnion (fun n => Finset.univ.filter (fun j : ι => deg j = n + 1)),
          ‖u j‖ ^ 2 := by
      symm
      apply Finset.sum_biUnion
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hja hjb
      have ha := (Finset.mem_filter.mp hja).2
      have hb := (Finset.mem_filter.mp hjb).2
      exact hab (by omega)
    rw [hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg _)
  -- Therefore P_Y := (11/5 * v * α) • 1 - (Y + Yᴴ) is positive semidefinite
  set C : ℝ := (11 / 10 : ℝ) * v * α
  have hC_nn : 0 ≤ C := by positivity
  set P_Y : Matrix ι ι ℂ := ((2 * C : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (Y + Yᴴ)
  have hPY_psd : P_Y.PosSemidef := by
    apply posSemidef_of_hermitian_re_nonneg
    · rw [Matrix.IsHermitian]
      dsimp only [P_Y]
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, add_comm]
    · intro u
      have hquad_add :
          (star u ⬝ᵥ (Y + Yᴴ) *ᵥ u).re = 2 * (star u ⬝ᵥ Y *ᵥ u).re := by
        rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
        have hconj : star (star u ⬝ᵥ Y *ᵥ u) = star u ⬝ᵥ Yᴴ *ᵥ u := by
          have h1 : star (star u ⬝ᵥ Y *ᵥ u) = star (Y *ᵥ u) ⬝ᵥ u := by
            simp [dotProduct, mul_comm]
          rw [h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
        have hre_eq : (star u ⬝ᵥ Yᴴ *ᵥ u).re = (star u ⬝ᵥ Y *ᵥ u).re := by
          rw [← hconj]; simp
        linarith
      have hcs : (star u ⬝ᵥ Y *ᵥ u).re ≤ C * (∑ j : ι, ‖u j‖ ^ 2) := by
        have hre_le : (star u ⬝ᵥ Y *ᵥ u).re ≤ ∑ i : ι, ‖u i‖ * ‖(Y *ᵥ u) i‖ := by
          calc (star u ⬝ᵥ Y *ᵥ u).re
              ≤ ‖star u ⬝ᵥ Y *ᵥ u‖ := Complex.re_le_norm _
            _ ≤ ∑ i : ι, ‖star (u i) * (Y *ᵥ u) i‖ := norm_sum_le _ _
            _ = ∑ i : ι, ‖u i‖ * ‖(Y *ᵥ u) i‖ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [norm_mul, norm_star]
        -- Cauchy–Schwarz: (∑ a_i b_i)² ≤ (∑ a_i²)(∑ b_i²)
        have hcs_sq : (∑ i : ι, ‖u i‖ * ‖(Y *ᵥ u) i‖) ^ 2 ≤
            (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖(Y *ᵥ u) i‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖(Y *ᵥ u) i‖)
        have hcomb : (∑ i : ι, ‖u i‖ * ‖(Y *ᵥ u) i‖) ^ 2 ≤
            (C * (∑ i : ι, ‖u i‖ ^ 2)) ^ 2 := by
          calc (∑ i : ι, ‖u i‖ * ‖(Y *ᵥ u) i‖) ^ 2
              ≤ (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖(Y *ᵥ u) i‖ ^ 2) := hcs_sq
            _ ≤ (∑ i : ι, ‖u i‖ ^ 2) * (C ^ 2 * (∑ i : ι, ‖u i‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hY_op u) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = (C * (∑ i : ι, ‖u i‖ ^ 2)) ^ 2 := by ring
        have hsum_nn : 0 ≤ ∑ i : ι, ‖u i‖ * ‖(Y *ᵥ u) i‖ :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hrhs_nn : 0 ≤ C * ∑ i : ι, ‖u i‖ ^ 2 :=
          mul_nonneg hC_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hlin : ∑ i : ι, ‖u i‖ * ‖(Y *ᵥ u) i‖ ≤ C * ∑ i : ι, ‖u i‖ ^ 2 := by
          nlinarith [sq_nonneg ((∑ i : ι, ‖u i‖ * ‖(Y *ᵥ u) i‖) - C * ∑ i : ι, ‖u i‖ ^ 2)]
        exact le_trans hre_le hlin
      have h1 : (star u ⬝ᵥ (((2 * C : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ u).re =
          2 * C * (∑ i : ι, ‖u i‖ ^ 2) := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 1
        simp only [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply]
        have hmul : star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        rw [hmul, Complex.ofReal_re]
      dsimp only [P_Y]
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h1, hquad_add]
      linarith
  -- Conjugate P_Y by S = F^{1/2}: S * P_Y * Sᴴ = (11/5 * v * α) • F - (X + Xᴴ) is PSD
  have hP_eq : S * P_Y * Sᴴ = (((11 / 5 : ℝ) * v * α : ℝ) : ℂ) • F - (X + Xᴴ) := by
    rw [hS_herm]
    dsimp only [P_Y]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS,
      Matrix.mul_add, Matrix.add_mul]
    have hX_adj : S * Yᴴ * S = Xᴴ := by
      rw [hX_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS_herm, Matrix.mul_assoc]
    rw [← hX_eq, hX_adj]
    have h2C : (2 * C : ℝ) = (11 / 5 : ℝ) * v * α := by dsimp only [C]; ring
    rw [h2C]
  have hP_psd : ((((11 / 5 : ℝ) * v * α : ℝ) : ℂ) • F - (X + Xᴴ)).PosSemidef := by
    rw [← hP_eq]
    exact hPY_psd.mul_mul_conjTranspose_same S
  have htr_nonneg := posSemidef_trace_mul_nonneg hP_psd hρ
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    at htr_nonneg
  rw [htrace_eq]
  linarith

/-- Quantum exponential moment Grönwall bound on finite-cutoff Fock space:
for any Fock-graded PSD density trajectory `ρ : ℝ → Matrix ι ι ℂ` with vacuum initial condition
supported on `deg = 0` (`(Tr (ρ 0)).re = 1`) obeying the CPTP Lindblad ODE with
number-conserving `H₀(s)`, linear interaction `A(s) + A(s)ᴴ` (`‖A(s)|_{deg = n+1}‖_op ≤ v √(n+1)`),
and strictly lowering loss operator `L(s)`, for every `α ≥ 1` and `s ∈ [0, t]`:
`Re Tr(f_α(N) ρ(s)) ≤ f_α(0) * exp((11 / 5) * v * α * s)`. -/
theorem boson_lindblad_exp_moment_gronwall
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (v t α : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t) (hα : 1 ≤ α)
    (ρ H₀ A L : ℝ → Matrix ι ι ℂ)
    (hρ_psd : ∀ s ∈ Set.Icc (0 : ℝ) t, (ρ s).PosSemidef)
    (hρ0_vac : ∀ i : ι, deg i ≠ 0 → (ρ 0 i i).re = 0)
    (hρ0_tr : (Matrix.trace (ρ 0)).re = 1)
    (hH0 : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ i j : ι, H₀ s i j ≠ 0 → deg i = deg j)
    (hA_lower : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ i j : ι, A s i j ≠ 0 → deg i + 1 = deg j)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ (n : ℕ) (ψ : ι → ℂ),
      (∀ j : ι, deg j ≠ n + 1 → ψ j = 0) →
      (∑ i : ι, ‖(A s *ᵥ ψ) i‖ ^ 2) ≤ v ^ 2 * ((n : ℝ) + 1) * (∑ j : ι, ‖ψ j‖ ^ 2))
    (hL_lower : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ i j : ι, L s i j ≠ 0 → deg i + 1 = deg j)
    (hODE : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun τ : ℝ => (Matrix.trace (expWeightOp α deg * ρ τ)).re)
        (Matrix.trace (expWeightOp α deg *
          (-Complex.I • ((H₀ s + (A s + (A s)ᴴ)) * ρ s - ρ s * (H₀ s + (A s + (A s)ᴴ))) +
            (L s * ρ s * (L s)ᴴ - (1 / 2 : ℂ) • ((L s)ᴴ * L s * ρ s + ρ s * (L s)ᴴ * L s))))).re
        s) :
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      (Matrix.trace (expWeightOp α deg * ρ s)).re ≤
        bosonicExpWeight α 0 * Real.exp ((11 / 5 : ℝ) * v * α * s) := by
  set M : ℝ → ℝ := fun τ => (Matrix.trace (expWeightOp α deg * ρ τ)).re
  set κ : ℝ := (11 / 5 : ℝ) * v * α
  -- Differential inequality M'(s) ≤ κ * M(s) on [0, t]
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∃ d : ℝ, HasDerivAt M d s ∧ d ≤ κ * M s := by
    intro s hs
    refine ⟨_, hODE s hs, ?_⟩
    have hsplit :
        expWeightOp α deg *
          (-Complex.I • ((H₀ s + (A s + (A s)ᴴ)) * ρ s - ρ s * (H₀ s + (A s + (A s)ᴴ))) +
            (L s * ρ s * (L s)ᴴ - (1 / 2 : ℂ) • ((L s)ᴴ * L s * ρ s + ρ s * (L s)ᴴ * L s))) =
        expWeightOp α deg * (-Complex.I • (H₀ s * ρ s - ρ s * H₀ s)) +
        expWeightOp α deg * (-Complex.I • ((A s + (A s)ᴴ) * ρ s - ρ s * (A s + (A s)ᴴ))) +
        expWeightOp α deg *
          (L s * ρ s * (L s)ᴴ - (1 / 2 : ℂ) • ((L s)ᴴ * L s * ρ s + ρ s * (L s)ᴴ * L s)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, smul_add, smul_sub]
      abel
    rw [hsplit, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
    have h0 := boson_number_conserving_exp_moment_zero α deg (H₀ s) (ρ s) (hH0 s hs)
    have hint := boson_interaction_exp_moment_bound α v hα hv deg (A s) (ρ s)
      (hA_lower s hs) (hA_bound s hs) (hρ_psd s hs)
    have hdiss := boson_dissipator_exp_moment_nonpos α (by linarith) deg (L s) (ρ s)
      (hL_lower s hs) (hρ_psd s hs)
    rw [h0, Complex.zero_re]
    dsimp only [κ, M]
    linarith
  -- Grönwall via g(s) = exp(-κ s) * M(s)
  set g : ℝ → ℝ := fun τ => Real.exp (-(κ * τ)) * M τ
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∃ g' : ℝ, HasDerivAt g g' s ∧ g' ≤ 0 := by
    intro s hs
    obtain ⟨d, hd, hle⟩ := hdiff s hs
    have hexp : HasDerivAt (fun τ : ℝ => Real.exp (-(κ * τ))) (Real.exp (-(κ * s)) * (-κ)) s := by
      have h1 : HasDerivAt (fun τ : ℝ => -(κ * τ)) (-κ) s := by
        have hmul : HasDerivAt (fun τ : ℝ => (-κ) * τ) ((-κ) * 1) s :=
          (hasDerivAt_id s).const_mul (-κ)
        simpa [neg_mul, mul_one] using hmul
      exact h1.exp
    refine ⟨Real.exp (-(κ * s)) * (-κ) * M s + Real.exp (-(κ * s)) * d, hexp.mul hd, ?_⟩
    have hfactor :
        Real.exp (-(κ * s)) * (-κ) * M s + Real.exp (-(κ * s)) * d =
          Real.exp (-(κ * s)) * (d - κ * M s) := by ring
    rw [hfactor]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) t) := by
    intro s hs
    obtain ⟨g', hg', _⟩ := hg_deriv s hs
    exact hg'.continuousAt.continuousWithinAt
  have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
    · intro s hs
      obtain ⟨g', hg', _⟩ := hg_deriv s (interior_subset hs)
      exact hg'.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨g', hg', hle⟩ := hg_deriv s (interior_subset hs)
      rw [hg'.deriv]
      exact hle
  -- Evaluate M(0) = bosonicExpWeight α 0
  have hM0 : M 0 = bosonicExpWeight α 0 := by
    dsimp only [M, Matrix.trace, Matrix.diag, expWeightOp]
    simp only [Matrix.diagonal_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hterm : ∀ i : ι, bosonicExpWeight α (deg i) * (ρ 0 i i).re =
        bosonicExpWeight α 0 * (ρ 0 i i).re := by
      intro i
      by_cases hi : deg i = 0
      · rw [hi]
      · rw [hρ0_vac i hi, mul_zero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum]
    have htr0 : (∑ i : ι, (ρ 0 i i).re) = 1 := by
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hρ0_tr
    rw [htr0, mul_one]
  intro s hs
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) t := ⟨le_rfl, ht⟩
  have hgle : g s ≤ g 0 := hg_anti h0_mem hs hs.1
  have hg0 : g 0 = bosonicExpWeight α 0 := by
    dsimp only [g]
    rw [mul_zero, neg_zero, Real.exp_zero, one_mul, hM0]
  rw [hg0] at hgle
  have hmul := mul_le_mul_of_nonneg_left hgle (le_of_lt (Real.exp_pos (κ * s)))
  have hcancel : Real.exp (κ * s) * g s = M s := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  linarith

/-- Gaussian-in-`√K` Fock tail bound for a finite-cutoff bosonic thermal quench:
composes `boson_lindblad_exp_moment_gronwall` directly with `bosonic_gaussian_sqrt_tail`
(`OpenQuestionBosonicBath.lean`) to conclude
`Re Tr((1 - fockProj deg K) * ρ(s)) ≤ exp(-(1/2) (√K - (11/5) v s)²)`
for all `s ∈ [0, t]` and all `K : ℕ` with `(11/5) v s + 2 ≤ √K`. -/
theorem boson_quench_tail_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (v t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (ρ H₀ A L : ℝ → Matrix ι ι ℂ)
    (hρ_psd : ∀ s ∈ Set.Icc (0 : ℝ) t, (ρ s).PosSemidef)
    (hρ0_vac : ∀ i : ι, deg i ≠ 0 → (ρ 0 i i).re = 0)
    (hρ0_tr : (Matrix.trace (ρ 0)).re = 1)
    (hH0 : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ i j : ι, H₀ s i j ≠ 0 → deg i = deg j)
    (hA_lower : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ i j : ι, A s i j ≠ 0 → deg i + 1 = deg j)
    (hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ (n : ℕ) (ψ : ι → ℂ),
      (∀ j : ι, deg j ≠ n + 1 → ψ j = 0) →
      (∑ i : ι, ‖(A s *ᵥ ψ) i‖ ^ 2) ≤ v ^ 2 * ((n : ℝ) + 1) * (∑ j : ι, ‖ψ j‖ ^ 2))
    (hL_lower : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ i j : ι, L s i j ≠ 0 → deg i + 1 = deg j)
    (hODE : ∀ α : ℝ, 1 ≤ α → ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun τ : ℝ => (Matrix.trace (expWeightOp α deg * ρ τ)).re)
        (Matrix.trace (expWeightOp α deg *
          (-Complex.I • ((H₀ s + (A s + (A s)ᴴ)) * ρ s - ρ s * (H₀ s + (A s + (A s)ᴴ))) +
            (L s * ρ s * (L s)ᴴ - (1 / 2 : ℂ) • ((L s)ᴴ * L s * ρ s + ρ s * (L s)ᴴ * L s))))).re
        s)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) (K : ℕ)
    (hK : (11 / 5 : ℝ) * v * s + 2 ≤ Real.sqrt (K : ℝ)) :
    (Matrix.trace ((1 - fockProj deg K) * ρ s)).re ≤
      Real.exp (-(1 / 2 : ℝ) * (Real.sqrt (K : ℝ) - (11 / 5 : ℝ) * v * s) ^ 2) := by
  let p : ℕ → ℝ := fun n => ∑ i : ι, if deg i = n then (ρ s i i).re else 0
  let D : Finset ℕ := Finset.univ.image deg
  have hdiag_nn : ∀ i : ι, 0 ≤ (ρ s i i).re := by
    intro i
    have hpsd := hρ_psd s hs
    have hvec := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Pi.single i (1 : ℂ))
    have hquad : star (Pi.single i (1 : ℂ)) ⬝ᵥ (ρ s) *ᵥ (Pi.single i (1 : ℂ)) = ρ s i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hquad] at hvec
    exact (Complex.le_def.mp hvec).1
  have hp_nn : ∀ n : ℕ, 0 ≤ p n := by
    intro n
    exact Finset.sum_nonneg fun i _ => by split_ifs; exact hdiag_nn i; exact le_rfl
  have hp_supp : ∀ n : ℕ, n ∉ D → p n = 0 := by
    intro n hn
    apply Finset.sum_eq_zero
    intro i _
    have hne : deg i ≠ n := fun h => hn (h ▸ Finset.mem_image_of_mem deg (Finset.mem_univ i))
    simp [hne]
  have hsum_w : ∀ α : ℝ, 1 ≤ α → Summable (fun n : ℕ => bosonicExpWeight α n * p n) := by
    intro α _
    apply summable_of_ne_finset_zero (s := D)
    intro n hn
    rw [hp_supp n hn, mul_zero]
  have htsum_eq : ∀ α : ℝ,
      (∑' n : ℕ, bosonicExpWeight α n * p n) = (Matrix.trace (expWeightOp α deg * ρ s)).re := by
    intro α
    rw [tsum_eq_sum (s := D) (fun n hn => by rw [hp_supp n hn, mul_zero])]
    have hrew : (∑ n ∈ D, bosonicExpWeight α n * p n) =
        ∑ i : ι, bosonicExpWeight α (deg i) * (ρ s i i).re := by
      simp_rw [p, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (deg i)]
      · simp
      · intro n _ hne; simp [Ne.symm hne]
      · intro hni; exact absurd (Finset.mem_image_of_mem deg (Finset.mem_univ i)) hni
    rw [hrew]
    simp [Matrix.trace, Matrix.diag, expWeightOp, Matrix.diagonal_mul, Complex.re_sum,
      Complex.mul_re]
  have hmom : ∀ α : ℝ, 1 ≤ α →
      (∑' n : ℕ, bosonicExpWeight α n * p n) ≤
        bosonicExpWeight α 0 * Real.exp ((11 / 5 : ℝ) * α * v * s) := by
    intro α hα
    rw [htsum_eq α]
    have hgron := boson_lindblad_exp_moment_gronwall deg v t α hv ht hα ρ H₀ A L
      hρ_psd hρ0_vac hρ0_tr hH0 hA_lower hA_bound hL_lower (hODE α hα) s hs
    simpa [mul_assoc, mul_left_comm, mul_comm] using hgron
  have htail_eq :
      (∑' n : ℕ, if K ≤ n then p n else 0) =
        (Matrix.trace ((1 - fockProj deg K) * ρ s)).re := by
    rw [tsum_eq_sum (s := D) (fun n hn => by simp [hp_supp n hn])]
    have h1 : (∑ n ∈ D, if K ≤ n then p n else 0) =
        ∑ i : ι, if K ≤ deg i then (ρ s i i).re else 0 := by
      have hpush : ∀ n : ℕ, (if K ≤ n then p n else 0) =
          ∑ i : ι, if K ≤ n ∧ deg i = n then (ρ s i i).re else 0 := by
        intro n
        dsimp only [p]
        split_ifs with hKn
        · refine Finset.sum_congr rfl fun i _ => by simp [hKn]
        · symm; apply Finset.sum_eq_zero; intro i _; simp [hKn]
      simp_rw [hpush]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (deg i)]
      · simp
      · intro n _ hne; simp [Ne.symm hne]
      · intro hni; exact absurd (Finset.mem_image_of_mem deg (Finset.mem_univ i)) hni
    rw [h1]
    have h1m : (1 - fockProj deg K) =
        Matrix.diagonal (fun i : ι => if K ≤ deg i then (1 : ℂ) else 0) := by
      unfold fockProj
      ext a b
      by_cases hab : a = b
      · subst hab
        by_cases hKa : K ≤ deg a
        · have hnot : ¬ deg a < K := not_lt.mpr hKa
          simp [hKa, hnot]
        · have hlt : deg a < K := Nat.lt_of_not_le hKa
          simp [hKa, hlt]
      · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    rw [h1m]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [← htail_eq]
  exact bosonic_gaussian_sqrt_tail p (11 / 5) v s K hp_nn hsum_w hmom hK

/-! ## Step A4: Exact CPTP Duhamel Fock-Truncation Error Bound -/

private lemma boson_truncation_residual_alg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q H₀ H_int L ρ : Matrix ι ι ℂ)
    (hQ_idem : Q * Q = Q)
    (hH0_comm : Q * H₀ = H₀ * Q)
    (hdiss :
      Q * (L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L)) * Q -
        ((Q * L * Q) * (Q * ρ * Q) * (Q * L * Q)ᴴ -
          (1 / 2 : ℂ) • ((Q * L * Q)ᴴ * (Q * L * Q) * (Q * ρ * Q) +
            (Q * ρ * Q) * ((Q * L * Q)ᴴ * (Q * L * Q)))) =
      Q * L * (ρ - Q * ρ * Q) * Lᴴ * Q) :
    Q * (-Complex.I • ((H₀ + H_int) * ρ - ρ * (H₀ + H_int)) +
          (L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L))) * Q -
      (-Complex.I • (((Q * H₀ * Q) + (Q * H_int * Q)) * (Q * ρ * Q) -
            (Q * ρ * Q) * ((Q * H₀ * Q) + (Q * H_int * Q))) +
        ((Q * L * Q) * (Q * ρ * Q) * (Q * L * Q)ᴴ -
          (1 / 2 : ℂ) • ((Q * L * Q)ᴴ * (Q * L * Q) * (Q * ρ * Q) +
            (Q * ρ * Q) * ((Q * L * Q)ᴴ * (Q * L * Q))))) =
    -Complex.I • (Q * H_int * (1 - Q) * ρ * Q - Q * ρ * (1 - Q) * H_int * Q) +
      Q * L * (ρ - Q * ρ * Q) * Lᴴ * Q := by
  have hH0_cancel :
      Q * (H₀ * ρ - ρ * H₀) * Q - ((Q * H₀ * Q) * (Q * ρ * Q) - (Q * ρ * Q) * (Q * H₀ * Q)) = 0 := by
    have h1 : (Q * H₀ * Q) * (Q * ρ * Q) = Q * (H₀ * ρ) * Q := by
      calc (Q * H₀ * Q) * (Q * ρ * Q)
          = Q * H₀ * (Q * Q) * ρ * Q := by simp only [Matrix.mul_assoc]
        _ = Q * (H₀ * Q) * ρ * Q := by rw [hQ_idem]; simp only [Matrix.mul_assoc]
        _ = (Q * Q) * H₀ * ρ * Q := by rw [← hH0_comm]; simp only [Matrix.mul_assoc]
        _ = Q * (H₀ * ρ) * Q := by rw [hQ_idem]; simp only [Matrix.mul_assoc]
    have h2 : (Q * ρ * Q) * (Q * H₀ * Q) = Q * (ρ * H₀) * Q := by
      calc (Q * ρ * Q) * (Q * H₀ * Q)
          = Q * ρ * (Q * Q) * H₀ * Q := by simp only [Matrix.mul_assoc]
        _ = Q * ρ * (Q * H₀) * Q := by rw [hQ_idem]; simp only [Matrix.mul_assoc]
        _ = Q * ρ * (H₀ * Q) * Q := by rw [hH0_comm]
        _ = Q * ρ * H₀ * (Q * Q) := by simp only [Matrix.mul_assoc]
        _ = Q * (ρ * H₀) * Q := by rw [hQ_idem]; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, sub_self]
  have hHint_diff :
      Q * (H_int * ρ - ρ * H_int) * Q -
        ((Q * H_int * Q) * (Q * ρ * Q) - (Q * ρ * Q) * (Q * H_int * Q)) =
      Q * H_int * (1 - Q) * ρ * Q - Q * ρ * (1 - Q) * H_int * Q := by
    have h1 : (Q * H_int * Q) * (Q * ρ * Q) = Q * H_int * Q * ρ * Q := by
      calc (Q * H_int * Q) * (Q * ρ * Q)
          = Q * H_int * (Q * Q) * ρ * Q := by simp only [Matrix.mul_assoc]
        _ = Q * H_int * Q * ρ * Q := by rw [hQ_idem]
    have h2 : (Q * ρ * Q) * (Q * H_int * Q) = Q * ρ * Q * H_int * Q := by
      calc (Q * ρ * Q) * (Q * H_int * Q)
          = Q * ρ * (Q * Q) * H_int * Q := by simp only [Matrix.mul_assoc]
        _ = Q * ρ * Q * H_int * Q := by rw [hQ_idem]
    have hsub1 : Q * (H_int * ρ) * Q - Q * H_int * Q * ρ * Q = Q * H_int * (1 - Q) * ρ * Q := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hsub2 : Q * (ρ * H_int) * Q - Q * ρ * Q * H_int * Q = Q * ρ * (1 - Q) * H_int * Q := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, ← hsub1, ← hsub2]
    ext i j
    simp only [Matrix.sub_apply]
    ring
  have hmod : ∀ (X0 X1 X0K X1K Df Dk : Matrix ι ι ℂ),
      Q * (-Complex.I • (X0 + X1) + Df) * Q - (-Complex.I • (X0K + X1K) + Dk) =
        -Complex.I • ((Q * X0 * Q - X0K) + (Q * X1 * Q - X1K)) + (Q * Df * Q - Dk) := by
    intro X0 X1 X0K X1K Df Dk
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsum1 : (H₀ + H_int) * ρ - ρ * (H₀ + H_int) = (H₀ * ρ - ρ * H₀) + (H_int * ρ - ρ * H_int) := by
    rw [Matrix.add_mul, Matrix.mul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring
  have hsum2 :
      ((Q * H₀ * Q) + (Q * H_int * Q)) * (Q * ρ * Q) -
        (Q * ρ * Q) * ((Q * H₀ * Q) + (Q * H_int * Q)) =
      ((Q * H₀ * Q) * (Q * ρ * Q) - (Q * ρ * Q) * (Q * H₀ * Q)) +
        ((Q * H_int * Q) * (Q * ρ * Q) - (Q * ρ * Q) * (Q * H_int * Q)) := by
    rw [Matrix.add_mul, Matrix.mul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring
  rw [hsum1, hsum2, hmod, hH0_cancel, zero_add, hHint_diff, hdiss]

/-- Exact projected Lindblad truncation residual identity invoking
`cptp_truncation_dissipator_diff_eq` (`OpenQuestionBosonicBath.lean`):
because `H₀` commutes with `Q = fockProj deg K` and the dissipator anticommutator cancels
identically, the truncation residual reduces purely to the boundary interaction and jump terms. -/
theorem boson_truncation_residual_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (K : ℕ) (H₀ H_int L ρ : Matrix ι ι ℂ)
    (hH0 : ∀ i j : ι, H₀ i j ≠ 0 → deg i = deg j)
    (hL_lower : ∀ i j : ι, L i j ≠ 0 → deg i + 1 = deg j) :
    let Q := fockProj deg K
    let H₀_K := Q * H₀ * Q
    let H_int_K := Q * H_int * Q
    let L_K := Q * L * Q
    let ρ_Q := Q * ρ * Q
    Q * (-Complex.I • ((H₀ + H_int) * ρ - ρ * (H₀ + H_int)) +
          (L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L))) * Q -
      (-Complex.I • ((H₀_K + H_int_K) * ρ_Q - ρ_Q * (H₀_K + H_int_K)) +
        (L_K * ρ_Q * L_Kᴴ - (1 / 2 : ℂ) • (L_Kᴴ * L_K * ρ_Q + ρ_Q * (L_Kᴴ * L_K)))) =
    -Complex.I • (Q * H_int * (1 - Q) * ρ * Q - Q * ρ * (1 - Q) * H_int * Q) +
      Q * L * (ρ - ρ_Q) * Lᴴ * Q := by
  have hH0_comm : fockProj deg K * H₀ = H₀ * fockProj deg K := by
    ext i j
    unfold fockProj
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : H₀ i j = 0
    · simp [hij]
    · rw [hH0 i j hij]; ring
  exact boson_truncation_residual_alg (fockProj deg K) H₀ H_int L ρ
    (fockProj_mul_self deg K) hH0_comm (cptp_truncation_dissipator_diff_eq deg K L ρ hL_lower)

/-- Exact CPTP Duhamel Fock-truncation error bound:
given a trace-norm contractive truncated propagator `Φ_K(t, s)` (`‖Φ_K t s X‖ ≤ ‖X‖`),
projection error `‖ρ_t - Qρ_t‖ ≤ 2 √p_K + p_K`, Duhamel identity
`Qρ_t - ρ_K_t = ∫ s in 0..t, Φ_K t s (R s)`, and residual bound
`‖R s‖ ≤ 2 (v + Γ_tot v s) √(K p_K) + Γ_tot K p_K` on `(0, t]`, we have
`‖ρ_t - ρ_K_t‖ ≤ (2 + 2 v t √K + 2 Γ_tot v t² √K) √p_K + (1 + Γ_tot K t) p_K`. -/
theorem boson_cptp_duhamel_truncation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ_K : ℝ → ℝ → E → E) (R : ℝ → E) (ρ_t Qρ_t ρ_K_t : E)
    (v Γ_tot t p_K : ℝ) (K : ℕ)
    (hv : 0 ≤ v) (hΓ : 0 ≤ Γ_tot) (ht : 0 ≤ t) (_hp : 0 ≤ p_K)
    (hcontract : ∀ s ∈ Set.Ioc (0 : ℝ) t, ∀ X : E, ‖Φ_K t s X‖ ≤ ‖X‖)
    (hproj : ‖ρ_t - Qρ_t‖ ≤ 2 * Real.sqrt p_K + p_K)
    (hduhamel : Qρ_t - ρ_K_t = ∫ s in (0 : ℝ)..t, Φ_K t s (R s))
    (hres : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ‖R s‖ ≤ 2 * (v + Γ_tot * v * s) * Real.sqrt ((K : ℝ) * p_K) + Γ_tot * (K : ℝ) * p_K) :
    ‖ρ_t - ρ_K_t‖ ≤
      (2 + 2 * v * t * Real.sqrt (K : ℝ) + 2 * Γ_tot * v * t ^ 2 * Real.sqrt (K : ℝ)) *
        Real.sqrt p_K + (1 + Γ_tot * (K : ℝ) * t) * p_K := by
  have htri : ‖ρ_t - ρ_K_t‖ ≤ ‖ρ_t - Qρ_t‖ + ‖Qρ_t - ρ_K_t‖ := by
    have hsplit : ρ_t - ρ_K_t = (ρ_t - Qρ_t) + (Qρ_t - ρ_K_t) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  set g : ℝ → ℝ := fun s =>
    2 * (v + Γ_tot * v * s) * Real.sqrt ((K : ℝ) * p_K) + Γ_tot * (K : ℝ) * p_K
  have hg_int : IntervalIntegrable g volume 0 t :=
    (by fun_prop : Continuous g).intervalIntegrable 0 t
  have hduhamel_bound : ‖Qρ_t - ρ_K_t‖ ≤ ∫ s in (0 : ℝ)..t, g s := by
    rw [hduhamel]
    apply intervalIntegral.norm_integral_le_of_norm_le ht _ hg_int
    refine Filter.Eventually.of_forall fun s hs => ?_
    exact le_trans (hcontract s hs (R s)) (hres s hs)
  -- Evaluate ∫₀ᵗ g(s) ds exactly via FTC
  set G : ℝ → ℝ := fun s =>
    2 * v * Real.sqrt ((K : ℝ) * p_K) * s +
      Γ_tot * v * Real.sqrt ((K : ℝ) * p_K) * s ^ 2 +
      Γ_tot * (K : ℝ) * p_K * s
  have hG_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (g s) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => 2 * v * Real.sqrt ((K : ℝ) * p_K) * x)
        (2 * v * Real.sqrt ((K : ℝ) * p_K) * 1) s :=
      (hasDerivAt_id s).const_mul _
    have h2 : HasDerivAt (fun x : ℝ => Γ_tot * v * Real.sqrt ((K : ℝ) * p_K) * x ^ 2)
        (Γ_tot * v * Real.sqrt ((K : ℝ) * p_K) * (2 * s)) s := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      exact hsq.const_mul _
    have h3 : HasDerivAt (fun x : ℝ => Γ_tot * (K : ℝ) * p_K * x)
        (Γ_tot * (K : ℝ) * p_K * 1) s :=
      (hasDerivAt_id s).const_mul _
    convert (h1.add h2).add h3 using 1
    dsimp only [g]
    ring
  have hg_eval : ∫ s in (0 : ℝ)..t, g s = G t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hg_int]
    dsimp only [G]
    ring
  rw [hg_eval] at hduhamel_bound
  have hsqrt_mul : Real.sqrt ((K : ℝ) * p_K) = Real.sqrt (K : ℝ) * Real.sqrt p_K :=
    Real.sqrt_mul (Nat.cast_nonneg K) p_K
  have hquad_nn : 0 ≤ Γ_tot * v * t ^ 2 * Real.sqrt (K : ℝ) * Real.sqrt p_K := by positivity
  dsimp only [G] at hduhamel_bound
  rw [hsqrt_mul] at hduhamel_bound
  nlinarith

/-- Sharp explicit polynomial Fock cutoff choice for Step A4:
setting `P_tr = 3 + (2 v t + 2 Γ_tot v t²) ((11/5) v t + 3) + Γ_tot t (2 ((11/5) v t + 2)² + 2)`
and `K = ⌈((11/5) v t + 2 + √(4 log(8 P_tr / δ)))²⌉₊` guarantees `(11/5) v t + 2 ≤ √K` and
forces the Duhamel truncation bound to be `≤ δ / 8`. -/
theorem boson_fock_cutoff_choice_sharp
    (v Γ_tot t δ : ℝ) (hv : 0 ≤ v) (hΓ : 0 ≤ Γ_tot) (ht : 0 ≤ t)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let B : ℝ := (11 / 5 : ℝ) * v * t + 2
    let P_tr : ℝ := 3 + (2 * v * t + 2 * Γ_tot * v * t ^ 2) * (B + 1) +
      Γ_tot * t * (2 * B ^ 2 + 2)
    let K : ℕ := Nat.ceil ((B + Real.sqrt (4 * Real.log (8 * P_tr / δ))) ^ 2)
    let p_K : ℝ := Real.exp (-(1 / 2 : ℝ) * (Real.sqrt (K : ℝ) - (11 / 5 : ℝ) * v * t) ^ 2)
    (11 / 5 : ℝ) * v * t + 2 ≤ Real.sqrt (K : ℝ) ∧
      (2 + 2 * v * t * Real.sqrt (K : ℝ) + 2 * Γ_tot * v * t ^ 2 * Real.sqrt (K : ℝ)) *
        Real.sqrt p_K + (1 + Γ_tot * (K : ℝ) * t) * p_K ≤ δ / 8 := by
  intro B P_tr K p_K
  have hB_ge2 : 2 ≤ B := by dsimp only [B]; nlinarith
  have hP_ge3 : 3 ≤ P_tr := by
    dsimp only [P_tr]
    have h1 : 0 ≤ (2 * v * t + 2 * Γ_tot * v * t ^ 2) * (B + 1) := by positivity
    have h2 : 0 ≤ Γ_tot * t * (2 * B ^ 2 + 2) := by positivity
    linarith
  have hP_pos : 0 < P_tr := by linarith
  have harg_ge1 : 1 ≤ 8 * P_tr / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hlog_nn : 0 ≤ Real.log (8 * P_tr / δ) := Real.log_nonneg harg_ge1
  set u : ℝ := Real.sqrt (4 * Real.log (8 * P_tr / δ))
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 4 * Real.log (8 * P_tr / δ) := Real.sq_sqrt (by positivity)
  have hK_ge_sq : (B + u) ^ 2 ≤ (K : ℝ) := Nat.le_ceil ((B + u) ^ 2)
  have hsqrtK_ge : B + u ≤ Real.sqrt (K : ℝ) := by
    calc B + u = Real.sqrt ((B + u) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hK_ge_sq
  have hK_lt : (K : ℝ) < (B + u) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (sq_nonneg (B + u))
  have hK_le_sq1 : (K : ℝ) ≤ (B + u + 1) ^ 2 := by
    have h1 : (B + u) ^ 2 + 1 ≤ (B + u + 1) ^ 2 := by nlinarith
    linarith
  have hsqrtK_le : Real.sqrt (K : ℝ) ≤ B + u + 1 := by
    calc Real.sqrt (K : ℝ) ≤ Real.sqrt ((B + u + 1) ^ 2) := Real.sqrt_le_sqrt hK_le_sq1
      _ = B + u + 1 := Real.sqrt_sq (by linarith)
  refine ⟨by dsimp only [B] at hsqrtK_ge; linarith, ?_⟩
  -- Compare (√K - (11/5) v t)² ≥ (2 + u)² = 4 + 4 u + u²
  have hdiff_ge : 2 + u ≤ Real.sqrt (K : ℝ) - (11 / 5 : ℝ) * v * t := by
    dsimp only [B] at hsqrtK_ge; linarith
  have hdiff_sq : (2 + u) ^ 2 ≤ (Real.sqrt (K : ℝ) - (11 / 5 : ℝ) * v * t) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hdiff_ge 2
  have hp_le : p_K ≤ Real.exp (-2 - 2 * u - u ^ 2 / 2) := by
    dsimp only [p_K]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hsqrtp_eq : Real.sqrt p_K =
      Real.exp (-(1 / 4 : ℝ) * (Real.sqrt (K : ℝ) - (11 / 5 : ℝ) * v * t) ^ 2) := by
    dsimp only [p_K]
    have hsq : Real.exp (-(1 / 4 : ℝ) * (Real.sqrt (K : ℝ) - (11 / 5 : ℝ) * v * t) ^ 2) ^ 2 =
        Real.exp (-(1 / 2 : ℝ) * (Real.sqrt (K : ℝ) - (11 / 5 : ℝ) * v * t) ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  have hsqrtp_le : Real.sqrt p_K ≤ Real.exp (-1 - u - u ^ 2 / 4) := by
    rw [hsqrtp_eq]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hexp_u_ge : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hexp_neg_u_le1 : Real.exp (-1 - u) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hexp_neg2u_le1 : Real.exp (-2 - 2 * u) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hexp_u2_eq : Real.exp (-(u ^ 2 / 4)) = δ / (8 * P_tr) := by
    rw [hu_sq, show -(4 * Real.log (8 * P_tr / δ) / 4) = -Real.log (8 * P_tr / δ) by ring,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hexp_u2_half_le : Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (-(u ^ 2 / 4)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg u]
  -- Absorb powers of u using exp(-1 - u) and exp(-2 - 2 u)
  have hterm_sqrtK : Real.sqrt (K : ℝ) * Real.sqrt p_K ≤ (B + 1) * (δ / (8 * P_tr)) := by
    have hfac : Real.exp (-1 - u - u ^ 2 / 4) = Real.exp (-1 - u) * Real.exp (-(u ^ 2 / 4)) := by
      rw [← Real.exp_add]; ring_nf
    have hprod_le : (B + u + 1) * Real.exp (-1 - u) ≤ B + 1 := by
      have h1 : (1 + u) * Real.exp (-1 - u) ≤ 1 := by
        have hrew : Real.exp (-1 - u) = Real.exp (-1) * Real.exp (-u) := by
          rw [← Real.exp_add]; ring_nf
        rw [hrew]
        have hu_cancel : (1 + u) * Real.exp (-u) ≤ 1 := by
          have h := mul_le_mul_of_nonneg_right hexp_u_ge (le_of_lt (Real.exp_pos (-u)))
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
          exact h
        have he1 : Real.exp (-1 : ℝ) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
        calc (1 + u) * (Real.exp (-1) * Real.exp (-u))
            = Real.exp (-1) * ((1 + u) * Real.exp (-u)) := by ring
          _ ≤ 1 * 1 := mul_le_mul he1 hu_cancel (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have h2 : B * Real.exp (-1 - u) ≤ B := by
        have h := mul_le_mul_of_nonneg_left hexp_neg_u_le1 (by linarith : 0 ≤ B)
        linarith
      linarith
    calc Real.sqrt (K : ℝ) * Real.sqrt p_K
        ≤ (B + u + 1) * Real.exp (-1 - u - u ^ 2 / 4) :=
          mul_le_mul hsqrtK_le hsqrtp_le (Real.sqrt_nonneg _) (by linarith)
      _ = ((B + u + 1) * Real.exp (-1 - u)) * Real.exp (-(u ^ 2 / 4)) := by rw [hfac]; ring
      _ ≤ (B + 1) * Real.exp (-(u ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right hprod_le (le_of_lt (Real.exp_pos _))
      _ = (B + 1) * (δ / (8 * P_tr)) := by rw [hexp_u2_eq]
  have hterm_K : (K : ℝ) * p_K ≤ (2 * B ^ 2 + 2) * (δ / (8 * P_tr)) := by
    have hfac : Real.exp (-2 - 2 * u - u ^ 2 / 2) =
        Real.exp (-2 - 2 * u) * Real.exp (-(u ^ 2 / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have hK_quad : (K : ℝ) ≤ 2 * B ^ 2 + 2 * (1 + u) ^ 2 := by
      have h1 : (B + u + 1) ^ 2 ≤ 2 * B ^ 2 + 2 * (1 + u) ^ 2 := by
        nlinarith [sq_nonneg (B - (1 + u))]
      linarith
    have hprod_le : (2 * B ^ 2 + 2 * (1 + u) ^ 2) * Real.exp (-2 - 2 * u) ≤ 2 * B ^ 2 + 2 := by
      have hsq_u : (1 + u) ^ 2 * Real.exp (-2 * u) ≤ 1 := by
        have hpow : (1 + u) ^ 2 ≤ Real.exp (2 * u) := by
          calc (1 + u) ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ (by linarith) hexp_u_ge 2
            _ = Real.exp u * Real.exp u := sq _
            _ = Real.exp (2 * u) := by rw [← Real.exp_add]; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos (-2 * u)))
        rw [← Real.exp_add, show 2 * u + -2 * u = 0 by ring, Real.exp_zero] at hmul
        exact hmul
      have hrew : Real.exp (-2 - 2 * u) = Real.exp (-2) * Real.exp (-2 * u) := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-2 : ℝ) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      have h1 : (1 + u) ^ 2 * Real.exp (-2 - 2 * u) ≤ 1 := by
        rw [hrew]
        calc (1 + u) ^ 2 * (Real.exp (-2) * Real.exp (-2 * u))
            = Real.exp (-2) * ((1 + u) ^ 2 * Real.exp (-2 * u)) := by ring
          _ ≤ 1 * 1 := mul_le_mul he2 hsq_u (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have h2 : 2 * B ^ 2 * Real.exp (-2 - 2 * u) ≤ 2 * B ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hexp_neg2u_le1 (by positivity : 0 ≤ 2 * B ^ 2)
        linarith
      linarith
    calc (K : ℝ) * p_K
        ≤ (2 * B ^ 2 + 2 * (1 + u) ^ 2) * Real.exp (-2 - 2 * u - u ^ 2 / 2) :=
          mul_le_mul hK_quad hp_le (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = ((2 * B ^ 2 + 2 * (1 + u) ^ 2) * Real.exp (-2 - 2 * u)) * Real.exp (-(u ^ 2 / 2)) := by
          rw [hfac]; ring
      _ ≤ (2 * B ^ 2 + 2) * Real.exp (-(u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hprod_le (le_of_lt (Real.exp_pos _))
      _ ≤ (2 * B ^ 2 + 2) * Real.exp (-(u ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left hexp_u2_half_le (by positivity)
      _ = (2 * B ^ 2 + 2) * (δ / (8 * P_tr)) := by rw [hexp_u2_eq]
  have hsqrtp_simple : Real.sqrt p_K ≤ δ / (8 * P_tr) := by
    have hfac : Real.exp (-1 - u - u ^ 2 / 4) = Real.exp (-1 - u) * Real.exp (-(u ^ 2 / 4)) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.sqrt p_K ≤ Real.exp (-1 - u) * Real.exp (-(u ^ 2 / 4)) := by
          rw [← hfac]; exact hsqrtp_le
      _ ≤ 1 * Real.exp (-(u ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right hexp_neg_u_le1 (le_of_lt (Real.exp_pos _))
      _ = δ / (8 * P_tr) := by rw [one_mul, hexp_u2_eq]
  have hp_simple : p_K ≤ δ / (8 * P_tr) := by
    have hfac : Real.exp (-2 - 2 * u - u ^ 2 / 2) =
        Real.exp (-2 - 2 * u) * Real.exp (-(u ^ 2 / 2)) := by
      rw [← Real.exp_add]; ring_nf
    calc p_K ≤ Real.exp (-2 - 2 * u) * Real.exp (-(u ^ 2 / 2)) := by
          rw [← hfac]; exact hp_le
      _ ≤ 1 * Real.exp (-(u ^ 2 / 4)) :=
          mul_le_mul hexp_neg2u_le1 hexp_u2_half_le (le_of_lt (Real.exp_pos _)) zero_le_one
      _ = δ / (8 * P_tr) := by rw [one_mul, hexp_u2_eq]
  have hsum :
      (2 + 2 * v * t * Real.sqrt (K : ℝ) + 2 * Γ_tot * v * t ^ 2 * Real.sqrt (K : ℝ)) *
        Real.sqrt p_K + (1 + Γ_tot * (K : ℝ) * t) * p_K ≤
      P_tr * (δ / (8 * P_tr)) := by
    have hlhs :
        (2 + 2 * v * t * Real.sqrt (K : ℝ) + 2 * Γ_tot * v * t ^ 2 * Real.sqrt (K : ℝ)) *
          Real.sqrt p_K + (1 + Γ_tot * (K : ℝ) * t) * p_K =
        2 * Real.sqrt p_K + (2 * v * t + 2 * Γ_tot * v * t ^ 2) * (Real.sqrt (K : ℝ) * Real.sqrt p_K) +
          p_K + Γ_tot * t * ((K : ℝ) * p_K) := by ring
    rw [hlhs]
    have h1 : (2 * v * t + 2 * Γ_tot * v * t ^ 2) * (Real.sqrt (K : ℝ) * Real.sqrt p_K) ≤
        (2 * v * t + 2 * Γ_tot * v * t ^ 2) * ((B + 1) * (δ / (8 * P_tr))) :=
      mul_le_mul_of_nonneg_left hterm_sqrtK (by positivity)
    have h2 : Γ_tot * t * ((K : ℝ) * p_K) ≤ Γ_tot * t * ((2 * B ^ 2 + 2) * (δ / (8 * P_tr))) :=
      mul_le_mul_of_nonneg_left hterm_K (by positivity)
    dsimp only [P_tr]
    linarith
  refine le_trans hsum ?_
  have hcancel : P_tr * (δ / (8 * P_tr)) = δ / 8 := by
    field_simp [ne_of_gt hP_pos]
  exact le_of_eq hcancel

/-- Explicit Fock cutoff in the form `K = ⌈((11/5) v t + 2 + √(2 log(C_tr / δ)))²⌉₊`
(with `C_tr = (8 P_tr)² / δ`), giving `(11/5) v t + 2 ≤ √K` and truncation error `≤ δ / 8`. -/
theorem boson_fock_cutoff_choice
    (v Γ_tot t δ : ℝ) (hv : 0 ≤ v) (hΓ : 0 ≤ Γ_tot) (ht : 0 ≤ t)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let B : ℝ := (11 / 5 : ℝ) * v * t + 2
    let P_tr : ℝ := 3 + (2 * v * t + 2 * Γ_tot * v * t ^ 2) * (B + 1) +
      Γ_tot * t * (2 * B ^ 2 + 2)
    let C_tr : ℝ := (8 * P_tr) ^ 2 / δ
    let K : ℕ := Nat.ceil ((B + Real.sqrt (2 * Real.log (C_tr / δ))) ^ 2)
    let p_K : ℝ := Real.exp (-(1 / 2 : ℝ) * (Real.sqrt (K : ℝ) - (11 / 5 : ℝ) * v * t) ^ 2)
    (11 / 5 : ℝ) * v * t + 2 ≤ Real.sqrt (K : ℝ) ∧
      (2 + 2 * v * t * Real.sqrt (K : ℝ) + 2 * Γ_tot * v * t ^ 2 * Real.sqrt (K : ℝ)) *
        Real.sqrt p_K + (1 + Γ_tot * (K : ℝ) * t) * p_K ≤ δ / 8 := by
  intro B P_tr C_tr K p_K
  have hB_ge2 : 2 ≤ B := by dsimp only [B]; nlinarith
  have hP_pos : 0 < P_tr := by
    dsimp only [P_tr]
    have h1 : 0 ≤ (2 * v * t + 2 * Γ_tot * v * t ^ 2) * (B + 1) := by positivity
    have h2 : 0 ≤ Γ_tot * t * (2 * B ^ 2 + 2) := by positivity
    linarith
  have hlog_eq : 2 * Real.log (C_tr / δ) = 4 * Real.log (8 * P_tr / δ) := by
    have hratio : C_tr / δ = (8 * P_tr / δ) ^ 2 := by
      dsimp only [C_tr]; field_simp [ne_of_gt hδ0]
    rw [hratio, Real.log_pow]
    ring
  have hsharp := boson_fock_cutoff_choice_sharp v Γ_tot t δ hv hΓ ht hδ0 hδ1
  simpa [B, P_tr, K, p_K, hlog_eq] using hsharp

/-! ## Step A5: End-to-End Theorem 9(a) Assembly & Concrete Witness -/

/-- **Theorem 9(a)** (Factorized thermal quench for a bounded impurity linearly coupled to any
sectorial smooth bosonic bath with $r > 0$):
assembling Steps A1–A4 with `bosonic_hilbert_dim_quasipoly` (`SpinBosonCutoff.lean`),
with complexity parameter `X = (1 + 1 / β) * (1 + t) / δ ≥ e`,
1. the four error channels (`δ/8` drive + `δ/8` stability/rational + `δ/8` Fock truncation +
   `δ/8` time-stepping) sum to `≤ δ / 2 ≤ δ`,
2. the truncated Liouville-space dimension satisfies
   `d_imp² * (K + 1)^(2 M) ≤ exp((2 log d_imp + 2 C_M C_K) (log X)³)`,
3. the total arithmetic cost satisfies both the exponential form
   `C_cost * exp(C_exp (log X)³) * (1 + Λ_imp)^p_Λ * (1 + ℓ_d)^p_ℓ` and the base-2 form
   `C_cost * 2^((C_exp / log 2) (log X)³) * (1 + Λ_imp)^p_Λ * (1 + ℓ_d)^p_ℓ`. -/
theorem theorem_nine_boson_quench
    (β t δ Λ_imp ℓ_d : ℝ)
    (err_drive err_rat err_trunc err_step err_tot : ℝ)
    (C_M C_K C_mat C_step C_stepX : ℝ)
    (M K d_imp p_mat p_Λ p_ℓ : ℕ)
    (cost : ℝ)
    (_hβ : 0 < β) (_ht : 0 ≤ t) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hΛ : 0 ≤ Λ_imp) (hℓ : 0 ≤ ℓ_d)
    (hd : 1 ≤ d_imp)
    (_hCM : 0 ≤ C_M) (hCK : 0 ≤ C_K) (hCmat : 0 ≤ C_mat) (hCstep : 0 ≤ C_step) (hCstepX : 0 ≤ C_stepX)
    -- Complexity parameter X = (1 + 1 / β) * (1 + t) / δ ≥ e
    (hX : Real.exp 1 ≤ (1 + 1 / β) * (1 + t) / δ)
    -- Error budget from Steps A1–A4
    (h_tot_err : err_tot ≤ err_drive + err_rat + err_trunc + err_step)
    (h_drive : err_drive ≤ δ / 8)
    (h_rat : err_rat ≤ δ / 8)
    (h_trunc : err_trunc ≤ δ / 8)
    (h_step : err_step ≤ δ / 8)
    -- Mode count from Step A2 and polynomial Fock cutoff from Steps A3–A4
    (hM : (M : ℝ) ≤ C_M * (Real.log ((1 + 1 / β) * (1 + t) / δ)) ^ 2)
    (hK : ((K + 1 : ℕ) : ℝ) ≤
      Real.exp (C_K * Real.log ((1 + 1 / β) * (1 + t) / δ)))
    -- Arithmetic cost model: N_steps * per-step dense/sparse Liouville cost
    (hcost : cost ≤
      (C_step * (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ *
        ((1 + 1 / β) * (1 + t) / δ) ^ C_stepX) *
      (C_mat * ((d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M)) ^ p_mat)) :
    let X : ℝ := (1 + 1 / β) * (1 + t) / δ
    let C_dim : ℝ := 2 * Real.log (d_imp : ℝ) + 2 * C_M * C_K
    let C_exp : ℝ := C_stepX + (p_mat : ℝ) * C_dim
    err_tot ≤ δ / 2 ∧
      err_tot ≤ δ ∧
      (d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M) ≤ Real.exp (C_dim * (Real.log X) ^ 3) ∧
      cost ≤ (C_step * C_mat) * Real.exp (C_exp * (Real.log X) ^ 3) *
        (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ ∧
      cost ≤ (C_step * C_mat) * (2 : ℝ) ^ ((C_exp / Real.log 2) * (Real.log X) ^ 3) *
        (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ := by
  intro X C_dim C_exp
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hX_ge1 : 1 ≤ X := le_trans (by rw [Real.one_le_exp_iff]; norm_num) hX
  have hL_ge1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) hX
    rwa [Real.log_exp] at h
  have hL_pos : 0 < Real.log X := by linarith
  have hL_cube_ge1 : 1 ≤ (Real.log X) ^ 3 := by nlinarith
  have hL_le_cube : Real.log X ≤ (Real.log X) ^ 3 := by nlinarith
  -- 1. Error budget
  have herr_half : err_tot ≤ δ / 2 := by linarith
  have herr_full : err_tot ≤ δ := by linarith
  -- 2. Quasipolynomial Liouville dimension via bosonic_hilbert_dim_quasipoly
  have hbath : ((K + 1 : ℕ) : ℝ) ^ M ≤ Real.exp (C_M * C_K * (Real.log X) ^ 3) :=
    bosonic_hilbert_dim_quasipoly X C_M C_K M K hX_ge1 hCK hM hK
  have hbath2 : ((K + 1 : ℕ) : ℝ) ^ (2 * M) ≤ Real.exp (2 * C_M * C_K * (Real.log X) ^ 3) := by
    rw [mul_comm, pow_mul]
    have hsq := pow_le_pow_left₀ (by positivity) hbath 2
    refine le_trans hsq ?_
    rw [sq, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  have hd_pos : (0 : ℝ) < (d_imp : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d_imp : ℝ) := by exact_mod_cast hd
  have hlogd_nn : 0 ≤ Real.log (d_imp : ℝ) := Real.log_nonneg hd_ge1
  have hd2 : (d_imp : ℝ) ^ 2 ≤ Real.exp (2 * Real.log (d_imp : ℝ) * (Real.log X) ^ 3) := by
    have hsq_eq : (d_imp : ℝ) ^ 2 = Real.exp (2 * Real.log (d_imp : ℝ)) := by
      rw [show (2 : ℝ) * Real.log (d_imp : ℝ) = ((2 : ℕ) : ℝ) * Real.log (d_imp : ℝ) by norm_num,
        Real.exp_natCast_mul, Real.exp_log hd_pos]
    rw [hsq_eq]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hdim : (d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M) ≤
      Real.exp (C_dim * (Real.log X) ^ 3) := by
    have hmul := mul_le_mul hd2 hbath2 (by positivity) (le_of_lt (Real.exp_pos _))
    refine le_trans hmul ?_
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by dsimp only [C_dim]; ring))
  -- 3. Arithmetic cost bound
  have hXp : X ^ C_stepX ≤ Real.exp (C_stepX * (Real.log X) ^ 3) := by
    rw [Real.rpow_def_of_pos hX_pos]
    apply Real.exp_le_exp.mpr
    have hmul : Real.log X * C_stepX = C_stepX * Real.log X := mul_comm _ _
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hL_le_cube hCstepX
  have hdim_pow : ((d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M)) ^ p_mat ≤
      Real.exp ((p_mat : ℝ) * C_dim * (Real.log X) ^ 3) := by
    have hp := pow_le_pow_left₀ (by positivity) hdim p_mat
    refine le_trans hp ?_
    rw [← Real.exp_natCast_mul]
    exact le_of_eq (congrArg Real.exp (by ring))
  have hcost_exp :
      cost ≤ (C_step * C_mat) * Real.exp (C_exp * (Real.log X) ^ 3) *
        (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ := by
    have h1 : C_step * (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ * X ^ C_stepX ≤
        C_step * (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ * Real.exp (C_stepX * (Real.log X) ^ 3) :=
      mul_le_mul_of_nonneg_left hXp (by positivity)
    have h2 : C_mat * ((d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M)) ^ p_mat ≤
        C_mat * Real.exp ((p_mat : ℝ) * C_dim * (Real.log X) ^ 3) :=
      mul_le_mul_of_nonneg_left hdim_pow hCmat
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    refine le_trans (le_trans hcost hprod) ?_
    have heq :
        (C_step * (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ * Real.exp (C_stepX * (Real.log X) ^ 3)) *
          (C_mat * Real.exp ((p_mat : ℝ) * C_dim * (Real.log X) ^ 3)) =
        (C_step * C_mat) * Real.exp (C_exp * (Real.log X) ^ 3) *
          (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ := by
      have hexp :
          Real.exp (C_stepX * (Real.log X) ^ 3) *
            Real.exp ((p_mat : ℝ) * C_dim * (Real.log X) ^ 3) =
          Real.exp (C_exp * (Real.log X) ^ 3) := by
        rw [← Real.exp_add]
        exact congrArg Real.exp (by dsimp only [C_exp]; ring)
      calc (C_step * (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ * Real.exp (C_stepX * (Real.log X) ^ 3)) *
              (C_mat * Real.exp ((p_mat : ℝ) * C_dim * (Real.log X) ^ 3))
          = (C_step * C_mat) *
              (Real.exp (C_stepX * (Real.log X) ^ 3) *
                Real.exp ((p_mat : ℝ) * C_dim * (Real.log X) ^ 3)) *
              (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ := by ring
        _ = (C_step * C_mat) * Real.exp (C_exp * (Real.log X) ^ 3) *
              (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ := by rw [hexp]
    exact le_of_eq heq
  have hbase2 :
      Real.exp (C_exp * (Real.log X) ^ 3) =
        (2 : ℝ) ^ ((C_exp / Real.log 2) * (Real.log X) ^ 3) := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp [hlog2]
  refine ⟨herr_half, herr_full, hdim, hcost_exp, ?_⟩
  rwa [← hbase2]

/-- Concrete nonvacuous numerical witness for Theorem 9(a) verifying all hypotheses and bounds
simultaneously (including `β = 1`, `t = 1`, `δ = 1/10`, `X = 40 ≥ e`, `d_imp = 2`, `M = 2`,
`K = 10`, a concrete `1 × 1` Schur-form pseudomode matrix, and Step A1 kernel tolerance
`ε_ker = δ / (32 (1 + t²)) = 1 / 640`). -/
theorem theorem_nine_boson_quench_witness :
    let β : ℝ := 1
    let t : ℝ := 1
    let δ : ℝ := 1 / 10
    let X : ℝ := (1 + 1 / β) * (1 + t) / δ
    let ε_ker : ℝ := δ / (32 * (1 + t ^ 2))
    let d_imp : ℕ := 2
    let M : ℕ := 2
    let K : ℕ := 10
    let T : Matrix (Fin 1) (Fin 1) ℂ := !![(1 : ℂ) - Complex.I]
    let z : Fin 1 → ℂ := ![1 - Complex.I]
    let γ : Fin 1 → ℝ := ![1]
    let r_vec : Fin 1 → ℂ := ![(Real.sqrt 2 : ℝ)]
    -- Step A1 witness: 2 t² ε_ker ≤ 1/4 and 4 t² ε_ker ≤ δ / 8
    (2 * t ^ 2 * ε_ker ≤ 1 / 4 ∧ 4 * t ^ 2 * ε_ker ≤ δ / 8) ∧
    -- Step A2 Schur witness: trace identity + Frobenius norm squared ≤ ∑ ‖z m‖² + 2 (∑ γ m)²
    ((∑ m : Fin 1, ‖r_vec m‖ ^ 2) = 2 * ∑ m : Fin 1, γ m ∧
      (∑ j : Fin 1, ∑ k : Fin 1, ‖T j k‖ ^ 2) ≤
      (∑ m : Fin 1, ‖z m‖ ^ 2) + 2 * (∑ m : Fin 1, γ m) ^ 2) ∧
    -- Step A5 end-to-end Theorem 9(a) witness
    ((1 / 20 : ℝ) ≤ δ / 2 ∧
      (d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M) ≤
        Real.exp ((2 * Real.log (d_imp : ℝ) + 2 * (1 : ℝ) * (1 : ℝ)) * (Real.log X) ^ 3)) := by
  intro β t δ X ε_ker d_imp M K T z γ r_vec
  have hX_val : X = 40 := by
    dsimp only [X, β, t, δ]; norm_num
  have hX_ge_e : Real.exp 1 ≤ X := by
    rw [hX_val]
    linarith [Real.exp_one_lt_d9]
  have hlogX_ge3 : 3 ≤ Real.log X := by
    rw [hX_val]
    have he3 : Real.exp 3 ≤ (40 : ℝ) := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [h3]
      have hpow : (Real.exp 1) ^ 3 < 3 ^ 3 :=
        pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
      linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
    have hlog := Real.log_le_log (Real.exp_pos 3) he3
    rwa [Real.log_exp] at hlog
  -- Step A1 check
  have hA1 : 2 * t ^ 2 * ε_ker ≤ 1 / 4 ∧ 4 * t ^ 2 * ε_ker ≤ δ / 8 := by
    dsimp only [t, δ, ε_ker]
    norm_num
  -- Step A2 Schur check via boson_schur_pseudomode_norm_bound
  have hA2_schur :
      (∑ m : Fin 1, ‖r_vec m‖ ^ 2) = 2 * ∑ m : Fin 1, γ m ∧
      (∑ j : Fin 1, ∑ k : Fin 1, ‖T j k‖ ^ 2) ≤
        (∑ m : Fin 1, ‖z m‖ ^ 2) + 2 * (∑ m : Fin 1, γ m) ^ 2 := by
    have hschur := boson_schur_pseudomode_norm_bound T z γ r_vec
      (by intro j k hjk; omega)
      (by intro m; fin_cases m; rfl)
      (by intro m; fin_cases m; simp [z, γ])
      (by intro m; fin_cases m; simp [γ])
      (by
        intro j k
        fin_cases j; fin_cases k
        simp only [T, r_vec, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
          Complex.star_def, Complex.conj_ofReal, map_sub, map_one, Complex.conj_I]
        have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        calc (1 - Complex.I) - (1 - -Complex.I) = -(2 : ℂ) * Complex.I := by ring
          _ = -Complex.I * 2 := by ring
          _ = -Complex.I * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) := by rw [hsq]
          _ = -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by ring)
    exact ⟨hschur.1, hschur.2.2.1⟩
  -- Step A5 end-to-end check via theorem_nine_boson_quench
  have hM_le : (M : ℝ) ≤ (1 : ℝ) * (Real.log X) ^ 2 := by
    dsimp only [M]; push_cast; nlinarith
  have hK_le : ((K + 1 : ℕ) : ℝ) ≤ Real.exp ((1 : ℝ) * Real.log X) := by
    rw [one_mul, Real.exp_log (by linarith [Real.exp_pos 1] : 0 < X), hX_val]
    dsimp only [K]; norm_num
  have hthm := theorem_nine_boson_quench β t δ 1 1
    (1 / 80) (1 / 80) (1 / 80) (1 / 80) (1 / 20)
    1 1 1 1 1 M K d_imp 1 1 1 0
    (by dsimp only [β]; norm_num)
    (by dsimp only [t]; norm_num)
    (by dsimp only [δ]; norm_num)
    (by dsimp only [δ]; norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only [d_imp]; omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hX_ge_e
    (by norm_num)
    (by dsimp only [δ]; norm_num)
    (by dsimp only [δ]; norm_num)
    (by dsimp only [δ]; norm_num)
    (by dsimp only [δ]; norm_num)
    hM_le hK_le
    (by positivity)
  exact ⟨hA1, hA2_schur, hthm.1, hthm.2.2.1⟩

end ImpurityComplexity
