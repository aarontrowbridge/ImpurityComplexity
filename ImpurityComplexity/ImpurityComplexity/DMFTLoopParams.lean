import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Parameters and operation count of the DMFT iteration with a fit in every step

`full_params`: from one number `Y`, a polynomial in the data of the problem and `1/δ`, the accuracy
`ε = 1/Y` of the quadrature, then the regularization `μ = Y^(-4K-2)`, then the grid spacing
`h = Y^(-p)`, `p = ⌈(3K + 10)/κ⌉`, make every error of a step at most `1/Y`, with `O(log² Y)` modes
and polynomially many grid points. `params_small`: this is what the iteration needs. `full_count`:
`R + 1` steps, each with one call of the solver per grid point and one fit, take `exp (O (log² X))`
operations.
-/

namespace ImpurityComplexity.Hyb

/-- Multiples of a logarithm are below a power. -/
lemma nat_mul_log_le_pow (K : ℕ) {x : ℝ} (hx : 2 ≤ x) : K * Real.log x ≤ x ^ (K + 1) := by
  have h1 : (K : ℝ) ≤ x ^ K := calc
    (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ x ^ K := by gcongr
  have h2 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc _ ≤ x ^ K * x := mul_le_mul h1 h2 (Real.log_nonneg (by linarith)) (by positivity)
    _ = _ := (pow_succ x K).symm

/-- **The parameters.** `Y ≥ 2` bounds the constant `X ≥ 1` of the quadrature, the length `L`, the
    Hölder constant `c₀` of one mode and the error `E` of the data of the fit. First the quadrature
    has the accuracy `ε = 1/Y`; this fixes its number `M ≤ K log² (X/ε)` of nodes and the mass
    `C ≤ (X/ε)^K` of its weights (`nat_mul_log_le_pow` for a mass `K log (X/ε)`). Then the fit is
    regularized with `μ = Y^(-4K-2)`, which costs `√μ C ≤ 1/Y`. The fitted weights have the mass
    `√M (E/√μ + C)`, so the grid spacing `h = Y^(-p)`, `p = ⌈(3K + 10)/κ⌉`, makes the variation in a
    cell at most `1/Y`. The number of modes is `O(log² Y)`, and `1/μ`, `1/h` and the number
    `12 n²` of grid points, `n ≤ L/h + 1`, are at most `Y^K'`, `K' = 4K + 2p + 8`. -/
theorem full_params {κ : ℝ} (hκ : 0 < κ) (K : ℕ) {Y ε μ h X L c₀ E C : ℝ} {M : ℕ} (hY : 2 ≤ Y)
    (hε : ε = 1 / Y) (hμ : μ = 1 / Y ^ (4 * K + 2)) (hh : h = 1 / Y ^ ⌈(3 * K + 10) / κ⌉₊)
    (hX : 1 ≤ X) (hXY : X ≤ Y) (hLY : L ≤ Y) (hc₀Y : c₀ ≤ Y) (hE : 0 ≤ E) (hEY : E ≤ Y)
    (hM : (M : ℝ) ≤ K * Real.log (X / ε) ^ 2) (hC : 0 ≤ C) (hCY : C ≤ (X / ε) ^ K) :
    √μ * C ≤ 1 / Y ∧ c₀ * (√M * (E / √μ + C) + C) * h ^ κ ≤ 1 / Y ∧
      (M : ℝ) ≤ 4 * K * Real.log Y ^ 2 ∧
      1 / μ ≤ Y ^ (4 * K + 2 * ⌈(3 * K + 10) / κ⌉₊ + 8) ∧
      1 / h ≤ Y ^ (4 * K + 2 * ⌈(3 * K + 10) / κ⌉₊ + 8) ∧
      ∀ n : ℕ, (n : ℝ) ≤ L / h + 1 →
        12 * (n : ℝ) ^ 2 ≤ Y ^ (4 * K + 2 * ⌈(3 * K + 10) / κ⌉₊ + 8) := by
  set p := ⌈(3 * (K : ℝ) + 10) / κ⌉₊ with hp
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hXε : X / ε = X * Y := by rw [hε]; field_simp
  have hXY2 : X * Y ≤ Y ^ 2 := by rw [sq]; gcongr
  have hXY1 : 1 ≤ X * Y := by nlinarith
  rw [hXε] at hM hCY
  have hC2 : C ≤ Y ^ (2 * K) := hCY.trans (by rw [pow_mul]; gcongr)
  have hlog : Real.log (X * Y) ≤ 2 * Real.log Y := by
    have := Real.log_le_log (by linarith) hXY2
    rwa [Real.log_pow] at this
  have hM2 : (M : ℝ) ≤ 4 * K * Real.log Y ^ 2 := by
    refine hM.trans ?_
    have h1 : Real.log (X * Y) ^ 2 ≤ (2 * Real.log Y) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hXY1) hlog 2
    calc _ ≤ (K : ℝ) * (2 * Real.log Y) ^ 2 := by gcongr
      _ = _ := by ring
  have hsμ : √μ = 1 / Y ^ (2 * K + 1) := by
    have h1 : μ = (1 / Y ^ (2 * K + 1)) ^ 2 := by rw [hμ, div_pow, one_pow, ← pow_mul]; ring_nf
    rw [h1, Real.sqrt_sq (by positivity)]
  have hpow : ∀ {i j : ℕ}, i ≤ j → Y ^ i ≤ Y ^ j := fun h => pow_le_pow_right₀ hY1 h
  have hsM : √(M : ℝ) ≤ Y ^ (K + 4) := by
    have h1 : (M : ℝ) ≤ Y ^ (K + 4) := by
      have h2 : (K : ℝ) ≤ Y ^ K := calc
        (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
        _ ≤ Y ^ K := by gcongr
      have h3 : Real.log Y ≤ Y := (Real.log_le_sub_one_of_pos hY0).trans (by linarith)
      have h4 : (4 : ℝ) ≤ Y ^ 2 := by nlinarith
      calc _ ≤ 4 * K * Real.log Y ^ 2 := hM2
        _ ≤ Y ^ 2 * Y ^ K * Y ^ 2 := by gcongr
        _ = _ := by ring
    refine Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans ?_⟩
    have h2 : 1 ≤ Y ^ (K + 4) := one_le_pow₀ hY1
    nlinarith
  refine ⟨?_, ?_, hM2, ?_, ?_, fun n hn => ?_⟩
  · rw [hsμ]
    calc _ ≤ 1 / Y ^ (2 * K + 1) * Y ^ (2 * K) := by gcongr
      _ = 1 / Y := by rw [pow_succ]; field_simp
  · have h1 : c₀ * (√M * (E / √μ + C) + C) ≤ Y ^ (3 * K + 9) := by
      have h2 : E / √μ ≤ Y ^ (2 * K + 2) := by
        rw [hsμ, div_div_eq_mul_div, div_one]
        calc _ ≤ Y * Y ^ (2 * K + 1) := by gcongr
          _ = _ := by ring
      have h3 : C ≤ Y ^ (2 * K + 2) := hC2.trans (hpow (by omega))
      have h4 : C ≤ Y ^ (3 * K + 6) := hC2.trans (hpow (by omega))
      have h5 : (3 : ℝ) ≤ Y ^ 2 := by nlinarith
      calc _ ≤ Y * (Y ^ (K + 4) * (Y ^ (2 * K + 2) + Y ^ (2 * K + 2)) + Y ^ (3 * K + 6)) := by
            have : 0 ≤ E / √μ := by positivity
            gcongr
        _ = Y * (3 * Y ^ (3 * K + 6)) := by ring
        _ ≤ Y * (Y ^ 2 * Y ^ (3 * K + 6)) := by gcongr
        _ = _ := by ring
    have h2 : h ^ κ ≤ 1 / Y ^ (3 * K + 10) := by
      have h3 : 3 * (K : ℝ) + 10 ≤ p * κ := by
        rw [← div_le_iff₀ hκ]; exact Nat.le_ceil _
      rw [hh, Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      refine Real.rpow_le_rpow_of_exponent_le hY1 ?_
      push_cast
      exact h3
    have h0 : 0 ≤ h := by rw [hh]; positivity
    calc _ ≤ Y ^ (3 * K + 9) * (1 / Y ^ (3 * K + 10)) := by gcongr
      _ = 1 / Y := by
        rw [mul_one_div, div_eq_div_iff (by positivity) hY0.ne']
        ring
  · rw [hμ, one_div_one_div]; exact hpow (by omega)
  · rw [hh, one_div_one_div]; exact hpow (by omega)
  · have h1 : (n : ℝ) ≤ Y ^ (p + 2) := by
      have h2 : L / h ≤ Y ^ (p + 1) := by
        rw [hh, div_div_eq_mul_div, div_one, pow_succ']
        gcongr
      have h3 : 1 ≤ Y ^ (p + 1) := one_le_pow₀ hY1
      calc _ ≤ 2 * Y ^ (p + 1) := by linarith
        _ ≤ Y * Y ^ (p + 1) := by gcongr
        _ = _ := by ring
    have h4 : (12 : ℝ) ≤ Y ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ Y ^ 4 := by gcongr
      linarith
    calc _ ≤ Y ^ 4 * (Y ^ (p + 2)) ^ 2 := by gcongr
      _ = Y ^ (2 * p + 8) := by ring
      _ ≤ _ := hpow (by omega)

/-- **What the iteration needs.** With `q = 4 m t² L² ≤ 1/4`, a solver error `η ≤ δ/8` and a sum of
    `a` errors `1/Y` per step, `64 m L² a ≤ δ Y`, the hypothesis `32 m s ≤ δ` of `full_iteration`
    holds for `s = 2 L² t² η + L² (a/Y)`. -/
theorem params_small {m t L η δ a Y : ℝ} (hq : 4 * m * t ^ 2 * L ^ 2 ≤ 1 / 4) (hη : 0 ≤ η)
    (hηδ : η ≤ δ / 8) (hY : 0 < Y) (hYδ : 64 * m * L ^ 2 * a ≤ δ * Y) :
    32 * m * (2 * L ^ 2 * t ^ 2 * η + L ^ 2 * (a / Y)) ≤ δ := by
  have h1 : 32 * m * (L ^ 2 * (a / Y)) ≤ δ / 2 := by
    have : 32 * m * (L ^ 2 * (a / Y)) = 64 * m * L ^ 2 * a / Y / 2 := by ring
    rw [this]
    have h2 : 64 * m * L ^ 2 * a / Y ≤ δ := by rwa [div_le_iff₀ hY]
    linarith
  have h2 : 32 * m * (2 * L ^ 2 * t ^ 2 * η) = 16 * (4 * m * t ^ 2 * L ^ 2) * η := by ring
  have h3 : 16 * (4 * m * t ^ 2 * L ^ 2) * η ≤ 16 * (1 / 4) * η := by gcongr
  rw [mul_add, h2]
  linarith

/-- **The operation count.** `R + 1 ≤ log (4/δ) + 2` steps; in each step `N ≤ X^k` calls of the
    solver of `solve_step` with `M ≤ κ log² X` modes, at `2^m 4^(m (M + 1)) X^K` operations each,
    and one fit with `F ≤ (N + M + 2)^c` operations. If `8/δ ≤ X`, all steps together take at most
    `exp (K'' log² X)` operations, `K'' = K + k + 2 + m (2κ + 3) + c (k + κ + 2)`. -/
theorem full_count {m M N K k c : ℕ} {R F S X δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hX : 8 / δ ≤ X)
    (hκ : 0 ≤ κ) (hM : (M : ℝ) ≤ κ * Real.log X ^ 2) (hN : (N : ℝ) ≤ X ^ k)
    (hR0 : 0 ≤ R) (hR : R ≤ Real.log (4 / δ) + 2) (hS : S ≤ 2 ^ m * 4 ^ (m * (M + 1)) * X ^ K)
    (hF : F ≤ (N + M + 2) ^ c) :
    R * (N * S + F) ≤
      Real.exp ((K + k + 2 + m * (2 * κ + 3) + c * (k + κ + 2)) * Real.log X ^ 2) := by
  have h8 : 8 ≤ 8 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hX8 : 8 ≤ X := h8.trans hX
  have hX0 : 0 < X := by linarith
  set l := Real.log X with hl
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le hX0]
    linarith [Real.exp_one_lt_d9]
  have hll : l ≤ l ^ 2 := by nlinarith
  have hl2 : 1 ≤ l ^ 2 := by nlinarith
  have hexp : ∀ i : ℕ, X ^ i = Real.exp (i * l) := fun i => by
    rw [Real.exp_natCast_mul, hl, Real.exp_log hX0]
  have a1 : R ≤ Real.exp l := by
    rw [hl, Real.exp_log hX0]
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 4 / δ by positivity)
    have h4 : 8 / δ = 2 * (4 / δ) := by ring
    linarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have a2 : (2 : ℝ) ^ m * 4 ^ (m * (M + 1)) ≤ Real.exp (m * (2 * M + 3)) := by
    have h3 : (4 : ℝ) ^ (m * (M + 1)) = 2 ^ (2 * (m * (M + 1))) := by
      rw [pow_mul (2 : ℝ) 2 (m * (M + 1))]; norm_num
    rw [h3, ← pow_add]
    calc (2 : ℝ) ^ (m + 2 * (m * (M + 1))) ≤ Real.exp 1 ^ (m + 2 * (m * (M + 1))) := by gcongr
      _ = _ := by
        rw [← Real.exp_natCast_mul]
        congr 1; push_cast; ring
  have a3 : N * S ≤ Real.exp ((K + k + m * (2 * κ + 3)) * l ^ 2) := by
    calc (N : ℝ) * S ≤ N * (2 ^ m * 4 ^ (m * (M + 1)) * X ^ K) := by gcongr
      _ ≤ Real.exp (k * l) * (Real.exp (m * (2 * M + 3)) * Real.exp (K * l)) := by
          rw [← hexp, ← hexp]; gcongr
      _ = Real.exp (k * l + (m * (2 * M + 3) + K * l)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have b1 : (m : ℝ) * (2 * M + 3) ≤ m * (2 * (κ * l ^ 2) + 3 * l ^ 2) := by gcongr; linarith
        have b2 : (K : ℝ) * l ≤ K * l ^ 2 := by gcongr
        have b3 : (k : ℝ) * l ≤ k * l ^ 2 := by gcongr
        nlinarith
  have a4 : F ≤ Real.exp (c * (k + κ + 2) * l ^ 2) := by
    refine hF.trans ?_
    have b0 : (N : ℝ) + M + 2 ≤ Real.exp ((k + κ + 2) * l ^ 2) := by
      have e1 : (N : ℝ) ≤ Real.exp (k * l ^ 2) := hN.trans (by
        rw [hexp]; exact Real.exp_le_exp.mpr (by gcongr))
      have e2 : (M : ℝ) + 1 ≤ Real.exp (κ * l ^ 2) :=
        (add_le_add_left hM 1).trans (Real.add_one_le_exp _)
      have e3 : 4 ≤ Real.exp (2 * l ^ 2) := by
        have : Real.exp 2 ≤ Real.exp (2 * l ^ 2) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have e4 : 1 ≤ Real.exp (k * l ^ 2) := Real.one_le_exp (by positivity)
      have e5 : 1 ≤ Real.exp (κ * l ^ 2) := Real.one_le_exp (by positivity)
      rw [show ((k : ℝ) + κ + 2) * l ^ 2 = k * l ^ 2 + κ * l ^ 2 + 2 * l ^ 2 by ring, Real.exp_add,
        Real.exp_add]
      set A := Real.exp (k * l ^ 2)
      set B := Real.exp (κ * l ^ 2)
      have e6 : A + B ≤ 2 * (A * B) := by nlinarith
      have e7 : 1 ≤ A * B := by nlinarith
      calc (N : ℝ) + M + 2 ≤ A + B + 1 := by linarith
        _ ≤ A * B * 4 := by linarith
        _ ≤ _ := by gcongr
    calc _ ≤ Real.exp ((k + κ + 2) * l ^ 2) ^ c := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  set A := (K + k + m * (2 * κ + 3) : ℝ) * l ^ 2 with hA
  set B := (c * (k + κ + 2) : ℝ) * l ^ 2 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have a5 : Real.exp A + Real.exp B ≤ Real.exp (A + B + l ^ 2) := by
    have e1 : 1 ≤ Real.exp A := Real.one_le_exp hA0
    have e2 : 1 ≤ Real.exp B := Real.one_le_exp hB0
    have e3 : 2 ≤ Real.exp (l ^ 2) := h2e.trans (Real.exp_le_exp.mpr hl2)
    rw [Real.exp_add, Real.exp_add]
    have e4 : Real.exp A + Real.exp B ≤ Real.exp A * Real.exp B * 2 := by nlinarith
    exact e4.trans (by gcongr)
  calc _ ≤ R * (Real.exp A + Real.exp B) := by gcongr
    _ ≤ Real.exp l * Real.exp (A + B + l ^ 2) := by gcongr
    _ = Real.exp (l + (A + B + l ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [hA, hB]; nlinarith)

end ImpurityComplexity.Hyb
