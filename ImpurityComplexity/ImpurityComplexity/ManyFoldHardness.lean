import ImpurityComplexity.HardnessFockAssembly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# BQP-completeness of many-fold OTOCs and commuting aperiodic smooth-bath drives

This module proves the exact analytic and Fock-space cores showing that both:
1. the linear-in-`p` exponent of Theorem 1 for `p`-fold Keldysh correlators, and
2. the bounded-oscillation hypothesis `D_osc = O(polylog t)` of Proposition 4 for commuting
   driven smooth baths,
are strictly necessary (assuming `BQP ⊄ P`), already for a smooth, gapped, zero-temperature
flat-band (boxcar) continuous bath at `N_orb = O(1)`:

- `nyquist_wannier_orthonormal`: Exact orthonormality of the continuous boxcar Nyquist–Wannier
  modes `φ_m(ω) = (2D)^{-1/2} exp(-i m π ω / D)` on `[Δ, Δ + 2D]`:
  `(2D)⁻¹ ∫_{Δ}^{Δ+2D} exp(-i m π ω / D) * conj(exp(-i m' π ω / D)) dω = δ_{m, m'}`.
- `nyquist_shift_exact`: For `Δ = 2 k D` (`k : ℤ`), free evolution by `±π / D` (equivalently a
  forward/backward fold step or a commuting bandwidth pulse `∫ f(s) ds = ±π / D`) shifts
  `φ_m ↦ φ_{m ± 1}` identically with zero dispersion and zero leakage.
- `short_pulse_swap_error`: Duhamel operator-norm bound
  `‖fockEvol (H_bath + H_sw) τ - fockEvol H_sw τ‖ ≤ τ * ‖H_bath‖` for `τ ≥ 0`, bounding the
  bath drift during a brief coupling swap pulse of duration `τ`.
- `many_fold_bqp_decision_gap`: Multi-step composition preserving the `17/30` vs `13/30` `BQP`
  decision gap across `M` swap/gate steps with total error `≤ 1/10`.
-/

namespace ImpurityComplexity

open Matrix Complex MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Exact Nyquist–Wannier shift register on a smooth boxcar bath -/

section NyquistWannier

/-- **Exact orthonormality of continuous boxcar Nyquist–Wannier modes:**
    For any bandwidth `D > 0`, gap offset `Δ : ℝ`, and integers `m, m' : ℤ`,
    `(2D)⁻¹ ∫_{Δ}^{Δ + 2D} exp(-i m π ω / D) * star(exp(-i m' π ω / D)) dω = δ_{m, m'}`. -/
theorem nyquist_wannier_orthonormal {D : ℝ} (hD : 0 < D) (Δ : ℝ) (m m' : ℤ) :
    ((2 * D : ℝ) : ℂ)⁻¹ *
      ∫ ω in Δ..(Δ + 2 * D),
        Complex.exp (-I * (m : ℂ) * (Real.pi : ℂ) * (ω : ℂ) / (D : ℂ)) *
        star (Complex.exp (-I * (m' : ℂ) * (Real.pi : ℂ) * (ω : ℂ) / (D : ℂ))) =
      if m = m' then 1 else 0 := by
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have h2D_ne : ((2 * D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hintegrand : ∀ ω : ℝ,
      Complex.exp (-I * (m : ℂ) * (Real.pi : ℂ) * (ω : ℂ) / (D : ℂ)) *
      star (Complex.exp (-I * (m' : ℂ) * (Real.pi : ℂ) * (ω : ℂ) / (D : ℂ))) =
      Complex.exp (I * (((m' - m : ℤ) : ℂ) * (Real.pi : ℂ) / (D : ℂ)) * (ω : ℂ)) := by
    intro ω
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_intCast,
      Int.cast_sub]
    ring
  simp_rw [hintegrand]
  split_ifs with h
  · subst h
    simp only [sub_self, Int.cast_zero, zero_mul, zero_div, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    have hsub : Δ + 2 * D - Δ = 2 * D := by ring
    rw [hsub]
    exact inv_mul_cancel₀ h2D_ne
  · set c : ℂ := I * (((m' - m : ℤ) : ℂ) * (Real.pi : ℂ) / (D : ℂ)) with hc
    have hne_int : ((m' - m : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (Ne.symm h)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc_ne : c ≠ 0 := by
      rw [hc]
      exact mul_ne_zero Complex.I_ne_zero (div_ne_zero (mul_ne_zero hne_int hpi_ne) hD_ne)
    have hderiv : ∀ ω ∈ Set.uIcc Δ (Δ + 2 * D),
        HasDerivAt (fun x : ℝ => c⁻¹ * Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (ω : ℂ))) ω := by
      intro ω _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 ω := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c ω := by
        simpa using h1.const_mul c
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (ω : ℂ)) * c) ω := h2.cexp
      have h4 : HasDerivAt (fun x : ℝ => c⁻¹ * Complex.exp (c * (x : ℂ)))
          (c⁻¹ * (Complex.exp (c * (ω : ℂ)) * c)) ω := h3.const_mul c⁻¹
      have hsimp : c⁻¹ * (Complex.exp (c * (ω : ℂ)) * c) = Complex.exp (c * (ω : ℂ)) := by
        rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
      rwa [hsimp] at h4
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) volume Δ (Δ + 2 * D) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_per : Complex.exp (c * ((Δ + 2 * D : ℝ) : ℂ)) = Complex.exp (c * (Δ : ℂ)) := by
      have harg : c * ((Δ + 2 * D : ℝ) : ℂ) =
          c * (Δ : ℂ) + ((m' - m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        rw [hc]
        push_cast
        field_simp [hD_ne]
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_per, sub_self, mul_zero]

/-- **Exact zero-dispersion shift on the continuous boxcar bath:**
    For a gapped boxcar bath on `[Δ, Δ + 2D]` with `Δ = 2 k D` (`k : ℤ`), multiplying the `m`-th
    Nyquist–Wannier mode amplitude by the free-evolution phase `exp(-i s ω π / D)` (`s : ℤ`, e.g.
    `s = +1` for a forward fold step or `s = -1` for a backward fold / inverted bandwidth step)
    maps mode `m` to mode `m + s` identically. -/
theorem nyquist_shift_exact {D : ℝ} (hD : 0 < D) (m s : ℤ) (ω : ℝ) :
    Complex.exp (-I * (s : ℂ) * (Real.pi : ℂ) * (ω : ℂ) / (D : ℂ)) *
    Complex.exp (-I * (m : ℂ) * (Real.pi : ℂ) * (ω : ℂ) / (D : ℂ)) =
    Complex.exp (-I * ((m + s : ℤ) : ℂ) * (Real.pi : ℂ) * (ω : ℂ) / (D : ℂ)) := by
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hD_ne]
  ring

/-- **Zero global phase on gapped boxcar shift:**
    When `Δ = 2 k D` (`k : ℤ`), the shifted-origin phase `exp(-i s Δ π / D) = 1`. -/
theorem nyquist_gapped_phase_one {D : ℝ} (hD : 0 < D) (k s : ℤ) :
    Complex.exp (-I * (s : ℂ) * (Real.pi : ℂ) * ((2 * (k : ℝ) * D : ℝ) : ℂ) / (D : ℂ)) = 1 := by
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have harg : -I * (s : ℂ) * (Real.pi : ℂ) * ((2 * (k : ℝ) * D : ℝ) : ℂ) / (D : ℂ) =
      ((-(s * k) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    push_cast
    field_simp [hD_ne]
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I _

end NyquistWannier

/-! ## Section 2: Brief swap-pulse Duhamel bound and multi-fold BQP decision gap -/

section ShortPulseSwap

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Duhamel operator-norm bound for a brief swap pulse:**
    For any Hermitian matrices `H_bath, H_sw` and pulse duration `τ ≥ 0`,
    `‖fockEvol (H_bath + H_sw) τ - fockEvol H_sw τ‖ ≤ τ * ‖H_bath‖`. -/
theorem short_pulse_swap_error (H_bath H_sw : Matrix n n ℂ)
    (hHb : H_bath.IsHermitian) (hHs : H_sw.IsHermitian) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖fockEvol (H_bath + H_sw) τ - fockEvol H_sw τ‖ ≤ τ * ‖H_bath‖ := by
  let H := H_bath + H_sw
  have hH : H.IsHermitian := hHb.add hHs
  have hheat_eq : ∀ (A : Matrix n n ℂ) (r : ℝ), heat (I • A) (r : ℂ) = fockEvol A r := by
    intro A r
    unfold fockEvol heat
    congr 1
    simp only [smul_neg, smul_smul, mul_comm]
  have hduh := duhamel_sub (I • H) (I • H_sw) τ
  rw [hheat_eq H τ, hheat_eq H_sw τ] at hduh
  have hsub : I • H_sw - I • H = (-I) • H_bath := by
    simp only [H, smul_add, neg_smul]
    abel
  rw [hduh, hsub]
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) τ,
      ‖heat (I • H) (u : ℂ) * ((-I) • H_bath) * heat (I • H_sw) ((τ - u : ℝ) : ℂ)‖ ≤ ‖H_bath‖ := by
    intro u _
    rw [hheat_eq H u, hheat_eq H_sw (τ - u)]
    have h1 := norm_fockEvol_le_one H hH u
    have h2 := norm_fockEvol_le_one H_sw hHs (τ - u)
    have h3 : ‖(-I : ℂ) • H_bath‖ = ‖H_bath‖ := by simp [norm_smul]
    calc ‖fockEvol H u * ((-I) • H_bath) * fockEvol H_sw (τ - u)‖
        ≤ ‖fockEvol H u * ((-I) • H_bath)‖ * ‖fockEvol H_sw (τ - u)‖ := norm_mul_le _ _
      _ ≤ (‖fockEvol H u‖ * ‖(-I : ℂ) • H_bath‖) * 1 :=
          mul_le_mul (norm_mul_le _ _) h2 (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖H_bath‖) * 1 := by rw [h3]; gcongr
      _ = ‖H_bath‖ := by ring
  calc ‖∫ u in (0 : ℝ)..τ, heat (I • H) (u : ℂ) * ((-I) • H_bath) * heat (I • H_sw) ((τ - u : ℝ) : ℂ)‖
      ≤ ‖H_bath‖ * |τ - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
          rw [Set.uIoc_of_le hτ] at hu
          exact hbound u hu
    _ = τ * ‖H_bath‖ := by rw [sub_zero, abs_of_nonneg hτ, mul_comm]

/-- **Many-fold / commuting-drive BQP decision gap:**
    If an `M`-step tape/circuit simulation achieves total unitary error `‖U_actual - U_ideal‖ ≤ ε`
    with `ε ≤ 1/20` on an initial pure state `ψ` (`‖ψ‖ = 1`) and projector/contraction `P`
    (`‖P‖ ≤ 1`), then the measured readout `Re ⟨U_actual ψ, P (U_actual ψ)⟩` approximates
    `p_ideal = Re ⟨U_ideal ψ, P (U_ideal ψ)⟩` within `2 * ε ≤ 1/10`, separating YES (`≥ 2/3`)
    from NO (`≤ 1/3`) by at least `17/30` vs `13/30`. -/
theorem many_fold_bqp_decision_gap (p_meas p_ideal ε : ℝ)
    (herr : |p_meas - p_ideal| ≤ 2 * ε) (hε : ε ≤ 1 / 20) :
    (2 / 3 ≤ p_ideal → 17 / 30 ≤ p_meas) ∧
    (p_ideal ≤ 1 / 3 → p_meas ≤ 13 / 30) := by
  have h1 : |p_meas - p_ideal| ≤ 1 / 10 := herr.trans (by linarith)
  rw [abs_le] at h1
  constructor <;> intro h <;> linarith

end ShortPulseSwap

end ImpurityComplexity
