import ImpurityComplexity.DMFTLoopParams

/-!
# Numbers for the DMFT iteration that finds its modes

`fit_params`: with one number `Y ≥ 16`, the accuracy `ε = 1/Y` of the quadrature, the regularization
`μ = Y^(-(4K+2))`, the grid spacing `h ≤ Y^(-p)`, `p = ⌈(3K+10)/κ⌉`, and the tolerance
`τ = Y^(-(2K+8))` make all errors of one step together at most `8/Y`, and all weights at most
`Q = Y^(3K+8)`. `size_params` and `scale_params` bound the sizes that enter the operation counts and
the numbers of bits by powers of the size `X` of the problem.
-/

namespace ImpurityComplexity.Hyb

/-- **Errors of one step** with `M ≤ K log² Y` modes, a mass `C ≤ Y^K` of the weights of a
    quadrature, and `S` in the place of `∑ (1 + |z_k|)^κ`. -/
theorem fit_params {κ : ℝ} (hκ : 0 < κ) (K : ℕ) {Y h C S : ℝ} {M : ℕ} (hY : 16 ≤ Y) (hh0 : 0 ≤ h)
    (hh : h ≤ 1 / Y ^ ⌈(3 * K + 10) / κ⌉₊) (hM : (M : ℝ) ≤ K * Real.log Y ^ 2) (hC : 0 ≤ C)
    (hCY : C ≤ Y ^ K) (hSY : S ≤ M * Y ^ (K + 1)) :
    (M : ℝ) ≤ Y ^ (K + 2) ∧
      √M * ((1 / Y + 1) / √(1 / Y ^ (4 * K + 2)) + C) + 1 / Y ^ (2 * K + 8) * S ≤ Y ^ (3 * K + 8) ∧
      C + 1 / Y ^ (2 * K + 8) * S ≤ Y ^ (3 * K + 8) ∧
      2 * (1 / Y ^ (2 * K + 8)) + 2 * (1 / Y) + √(1 / Y ^ (4 * K + 2)) * C +
        2 * M * (1 / Y ^ (2 * K + 8)) + 8 * (Y ^ (3 * K + 8) + C) * h ^ κ ≤ 8 / Y := by
  set p := ⌈(3 * (K : ℝ) + 10) / κ⌉₊ with hp
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hpow : ∀ {i j : ℕ}, i ≤ j → Y ^ i ≤ Y ^ j := fun h => pow_le_pow_right₀ hY1 h
  have hM2 : (M : ℝ) ≤ Y ^ (K + 2) := by
    have h2 : (K : ℝ) ≤ Y ^ K := calc
      (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ Y ^ K := by gcongr; linarith
    have h3 : Real.log Y ≤ Y := (Real.log_le_sub_one_of_pos hY0).trans (by linarith)
    have h4 := Real.log_nonneg hY1
    calc _ ≤ K * Real.log Y ^ 2 := hM
      _ ≤ Y ^ K * Y ^ 2 := by gcongr
      _ = _ := by ring
  have hsM : √(M : ℝ) ≤ Y ^ (K + 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hM2.trans ?_⟩
    have h2 : 1 ≤ Y ^ (K + 2) := one_le_pow₀ hY1
    nlinarith
  have hsμ : √(1 / Y ^ (4 * K + 2)) = 1 / Y ^ (2 * K + 1) := by
    have h1 : 1 / Y ^ (4 * K + 2) = (1 / Y ^ (2 * K + 1)) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul]; ring_nf
    rw [h1, Real.sqrt_sq (by positivity)]
  have hinv : ∀ i : ℕ, 1 / Y ^ i ≤ 1 := fun i => by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hY1
  have hquot : ∀ i j : ℕ, i + 1 ≤ j → Y ^ i * (1 / Y ^ j) ≤ 1 / Y := fun i j h => by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hY0, one_mul, ← pow_succ]
    exact hpow h
  have hτS : 1 / Y ^ (2 * K + 8) * S ≤ 1 := by
    calc _ ≤ 1 / Y ^ (2 * K + 8) * (Y ^ (K + 2) * Y ^ (K + 1)) := by
          gcongr; exact hSY.trans (by gcongr)
      _ = Y ^ (2 * K + 3) * (1 / Y ^ (2 * K + 8)) := by ring
      _ ≤ 1 / Y := hquot _ _ (by omega)
      _ ≤ 1 := by rw [div_le_one hY0]; exact hY1
  have h1Y : 1 / Y ≤ 1 := by rw [div_le_one hY0]; exact hY1
  have hone : ∀ i : ℕ, 1 ≤ Y ^ i := fun i => one_le_pow₀ hY1
  rw [hsμ]
  refine ⟨hM2, ?_, ?_, ?_⟩
  · have h2 : (1 / Y + 1) / (1 / Y ^ (2 * K + 1)) ≤ 2 * Y ^ (2 * K + 1) := by
      rw [div_div_eq_mul_div, div_one]; gcongr; linarith
    have h3 : C ≤ Y ^ (2 * K + 1) := hCY.trans (hpow (by omega))
    have h0 : 0 ≤ (1 / Y + 1) / (1 / Y ^ (2 * K + 1)) := by positivity
    calc _ ≤ Y ^ (K + 2) * (2 * Y ^ (2 * K + 1) + Y ^ (2 * K + 1)) + 1 := by gcongr
      _ = 3 * Y ^ (3 * K + 3) + 1 := by ring
      _ ≤ 4 * Y ^ (3 * K + 3) := by linarith [hone (3 * K + 3)]
      _ ≤ Y * Y ^ (3 * K + 3) := by gcongr; linarith
      _ = Y ^ (3 * K + 4) := by ring
      _ ≤ _ := hpow (by omega)
  · calc _ ≤ Y ^ K + 1 := by gcongr
      _ ≤ 2 * Y ^ K := by linarith [hone K]
      _ ≤ Y * Y ^ K := by gcongr; linarith
      _ = Y ^ (K + 1) := by ring
      _ ≤ _ := hpow (by omega)
  · have a1 : 1 / Y ^ (2 * K + 8) ≤ 1 / Y := by simpa using hquot 0 (2 * K + 8) (by omega)
    have a2 : 1 / Y ^ (2 * K + 1) * C ≤ 1 / Y := by
      calc _ ≤ 1 / Y ^ (2 * K + 1) * Y ^ (2 * K) := by gcongr; exact hCY.trans (hpow (by omega))
        _ = Y ^ (2 * K) * (1 / Y ^ (2 * K + 1)) := by ring
        _ ≤ _ := hquot _ _ le_rfl
    have a3 : 2 * M * (1 / Y ^ (2 * K + 8)) ≤ 1 / Y := by
      calc _ ≤ Y * Y ^ (K + 2) * (1 / Y ^ (2 * K + 8)) := by gcongr; linarith
        _ = Y ^ (K + 3) * (1 / Y ^ (2 * K + 8)) := by ring
        _ ≤ _ := hquot _ _ (by omega)
    have a4 : h ^ κ ≤ 1 / Y ^ (3 * K + 10) := by
      have h3 : 3 * (K : ℝ) + 10 ≤ p * κ := by
        rw [← div_le_iff₀ hκ]; exact Nat.le_ceil _
      refine (Real.rpow_le_rpow hh0 hh hκ.le).trans ?_
      rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      refine Real.rpow_le_rpow_of_exponent_le hY1 ?_
      push_cast
      exact h3
    have a5 : 8 * (Y ^ (3 * K + 8) + C) * h ^ κ ≤ 1 / Y := by
      have h3 : C ≤ Y ^ (3 * K + 8) := hCY.trans (hpow (by omega))
      calc _ ≤ 8 * (Y ^ (3 * K + 8) + Y ^ (3 * K + 8)) * (1 / Y ^ (3 * K + 10)) := by gcongr
        _ = 16 * Y ^ (3 * K + 8) * (1 / Y ^ (3 * K + 10)) := by ring
        _ ≤ Y * Y ^ (3 * K + 8) * (1 / Y ^ (3 * K + 10)) := by gcongr
        _ = Y ^ (3 * K + 9) * (1 / Y ^ (3 * K + 10)) := by ring
        _ ≤ _ := hquot _ _ le_rfl
    have a6 : 8 / Y = 8 * (1 / Y) := by ring
    have a7 : 0 < 1 / Y := by positivity
    rw [a6]
    linarith only [a1, a2, a3, a5, a7]

/-- The number of grid points and the size of the fit. -/
theorem size_params (K p : ℕ) {Y L : ℝ} {M n : ℕ} (hY : 16 ≤ Y) (hLY : L ≤ Y)
    (hM : (M : ℝ) ≤ Y ^ (K + 2)) (hn : (n : ℝ) ≤ L * Y ^ p + 1) :
    ((n * n : ℕ) : ℝ) ≤ Y ^ (2 * p + 4) ∧
      4 * ((M : ℝ) + 1) * ((n * n : ℕ) + 1) * Y ^ (3 * K + 8) /
        (1 / Y ^ (4 * K + 2) * (1 / Y ^ (2 * K + 8))) ≤ Y ^ (10 * K + 2 * p + 27) := by
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hone : ∀ i : ℕ, 1 ≤ Y ^ i := fun i => one_le_pow₀ hY1
  have h1 : (n : ℝ) ≤ Y ^ (p + 2) := by
    calc _ ≤ Y * Y ^ p + 1 := hn.trans (by gcongr)
      _ = Y ^ (p + 1) + 1 := by ring
      _ ≤ 2 * Y ^ (p + 1) := by linarith [hone (p + 1)]
      _ ≤ Y * Y ^ (p + 1) := by gcongr; linarith
      _ = _ := by ring
  have h2 : ((n * n : ℕ) : ℝ) ≤ Y ^ (2 * p + 4) := by
    push_cast
    calc _ ≤ Y ^ (p + 2) * Y ^ (p + 2) := by gcongr
      _ = _ := by ring
  refine ⟨h2, ?_⟩
  have h3 : (M : ℝ) + 1 ≤ Y ^ (K + 3) := by
    calc _ ≤ 2 * Y ^ (K + 2) := by linarith [hone (K + 2)]
      _ ≤ Y * Y ^ (K + 2) := by gcongr; linarith
      _ = _ := by ring
  have h4 : ((n * n : ℕ) : ℝ) + 1 ≤ Y ^ (2 * p + 5) := by
    calc _ ≤ 2 * Y ^ (2 * p + 4) := by linarith [hone (2 * p + 4)]
      _ ≤ Y * Y ^ (2 * p + 4) := by gcongr; linarith
      _ = _ := by ring
  have h5 : ∀ x : ℝ, x / (1 / Y ^ (4 * K + 2) * (1 / Y ^ (2 * K + 8))) = x * Y ^ (6 * K + 10) := by
    intro x
    field_simp
    ring
  rw [h5]
  calc _ ≤ Y * Y ^ (K + 3) * Y ^ (2 * p + 5) * Y ^ (3 * K + 8) * Y ^ (6 * K + 10) := by
        gcongr; linarith
    _ = Y ^ (10 * K + 2 * p + 27) := by ring

/-- The numbers `Y` and the size of the solver in terms of the size `X = (1 + B) L/δ` of the
    problem. -/
theorem scale_params (m K : ℕ) {L δ B X Y : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hB : 0 ≤ B) (hX : X = (1 + B) * L / δ) (hY : Y = 512 * (m + 1) * (L / δ) ^ 2) :
    2 ≤ X ∧ 2 ≤ L / δ ∧ L / δ ≤ X ∧ 2048 ≤ Y ∧ L ≤ Y ∧ 512 / δ ≤ Y ∧ 512 * m * L ^ 2 ≤ δ * Y ∧
      Y ≤ (L / δ) ^ (m + 11) ∧
      4 * ((m : ℝ) + 1) * L * (1 + B) * Y ^ (3 * K + 8) / (4 * (1 / Y ^ (2 * K + 8))) ≤
        X ^ (m + 1 + (m + 11) * (5 * K + 16)) ∧
      Y ≤ 4 * ((m : ℝ) + 1) * L * (1 + B) * Y ^ (3 * K + 8) / (4 * (1 / Y ^ (2 * K + 8))) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hLd : 2 ≤ L / δ := by rw [le_div_iff₀ hδ]; linarith
  have hLX : L / δ ≤ X := by
    rw [hX, mul_div_assoc]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hX2 : 2 ≤ X := hLd.trans hLX
  have hY4 : 2048 ≤ Y := by
    rw [hY]
    have : (4 : ℝ) ≤ (L / δ) ^ 2 := by nlinarith
    nlinarith
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hYm : Y ≤ (L / δ) ^ (m + 11) := by
    have h1 : 512 * ((m : ℝ) + 1) ≤ (L / δ) ^ (m + 9) := by
      have h2 : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
      calc _ ≤ 512 * (2 : ℝ) ^ m := by gcongr
        _ = 2 ^ (m + 9) := by ring
        _ ≤ _ := by gcongr
    calc Y ≤ (L / δ) ^ (m + 9) * (L / δ) ^ 2 := by rw [hY]; gcongr
      _ = _ := by ring
  have h5 : 4 * ((m : ℝ) + 1) * L * (1 + B) * Y ^ (3 * K + 8) / (4 * (1 / Y ^ (2 * K + 8))) =
      (m + 1) * (L * (1 + B)) * Y ^ (5 * K + 16) := by
    field_simp; ring
  have hLB : 1 ≤ L * (1 + B) := by nlinarith
  have hsq : L / δ ≤ (L / δ) ^ 2 := by nlinarith
  refine ⟨hX2, hLd, hLX, hY4, ?_, ?_, ?_, hYm, ?_, ?_⟩
  · have h1 : L ≤ L / δ := by rw [le_div_iff₀ hδ]; nlinarith
    have h2 : 0 ≤ (m : ℝ) * (L / δ) ^ 2 := by positivity
    rw [hY]; nlinarith
  · have h1 : 512 / δ ≤ 512 * (L / δ) := by rw [mul_div_assoc']; gcongr; linarith
    have h2 : 0 ≤ (m : ℝ) * (L / δ) ^ 2 := by positivity
    rw [hY]; nlinarith
  · have h1 : δ * Y = 512 * (m + 1) * L ^ 2 * (1 / δ) := by rw [hY]; field_simp
    rw [h1]
    have h2 : 0 ≤ 512 * ((m : ℝ) + 1) * L ^ 2 := by positivity
    nlinarith [sq_nonneg L]
  · rw [h5]
    have h1 : (m : ℝ) + 1 ≤ X ^ m := by
      have h2 : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
      exact h2.trans (by gcongr)
    have h2 : L * (1 + B) ≤ X := by
      rw [hX, le_div_iff₀ hδ]; nlinarith
    have h3 : Y ≤ X ^ (m + 11) := hYm.trans (by gcongr)
    calc _ ≤ X ^ m * X * (X ^ (m + 11)) ^ (5 * K + 16) := by gcongr
      _ = _ := by rw [← pow_mul]; ring
  · rw [h5]
    have h1 : Y ≤ Y ^ (5 * K + 16) := le_self_pow₀ hY1 (by omega)
    have h2 : (1 : ℝ) ≤ (m + 1) * (L * (1 + B)) := by nlinarith
    calc Y ≤ 1 * Y ^ (5 * K + 16) := by rw [one_mul]; exact h1
      _ ≤ _ := by gcongr

end ImpurityComplexity.Hyb
