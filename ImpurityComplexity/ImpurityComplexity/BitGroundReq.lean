import ImpurityComplexity.BitGround

/-!
# Bounds for Theorem 2 with rounding

The polynomial `X^K` that bounds the parameters of the program of `theorem_two_cost`, the
bounds on its values that `bcost_ground` asks for, and the count of bits.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Thermofield Exchange DiscreteModel Arith ComplexConjugate Power GappedHam Sectorial
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

universe u
variable {m : ℕ}

namespace GConst
variable (C : GConst) (K₇ : ℝ)

/-- The parameters that bound the values of the program. -/
noncomputable def bitF (T g δ : ℝ) : ℝ :=
  ((C.N T g δ : ℝ) + 1) + 2 ^ C.N T g δ + C.Kq * C.lq T g δ ^ 2 + (C.n0 T g δ : ℝ) +
    (C.kN T g δ : ℝ) + (C.kp T g δ : ℝ) + Real.exp (K₇ * lxg T g δ) + C.gG T g δ +
    (T + Real.pi / 2 * C.u T g δ) + 4 * (1 / δ) + Real.exp (C.Kq * C.lq T g δ) + C.B T g δ +
    C.gam T g δ + (C.b T g δ + 1) + (C.u T g δ : ℝ) + (C.rN T g δ : ℝ) + (C.R T g δ : ℝ) +
    (2 * C.sB T g δ + 2) + (3 : ℝ) ^ C.kN T g δ + 1 / g + gX T g δ +
    (C.E + (1 + 2 / C.E) + (C.Λ + 1) + 2 ^ C.m + (C.m + C.m + 1))

lemma powX_bitF : PowX (C.bitF K₇) := by
  have p3 : PowX fun T g δ => C.Kq * C.lq T g δ ^ 2 :=
    ((powX_const C.Kq).mul (C.logX_lq.powX.mul C.logX_lq.powX fun T g δ hd => C.lq_nonneg hd)
      fun T g δ hd => by have := C.lq_nonneg hd; positivity).mono
        fun _ _ _ _ => le_of_eq (by ring)
  have p10 : PowX fun _ _ δ => 4 * (1 / δ) :=
    (powX_const 4).mul powX_inv_δ fun T g δ hd => by have := hd.2.2.1; positivity
  have p18 : PowX fun T g δ => 2 * C.sB T g δ + 2 :=
    ((powX_const 2).mul C.powX_sB fun T g δ hd => C.sB_nonneg hd).add (powX_const 2)
  have a1 := (C.powX_N.add C.powX_two).add p3
  have a2 := ((a1.add C.logX_n0.powX).add C.logX_kN.powX).add C.logX_kp.powX
  have a3 := ((a2.add (⟨K₇, fun _ _ _ _ => le_rfl⟩ :
    PowX fun T g δ => Real.exp (K₇ * lxg T g δ))).add C.powX_gG).add C.powX_Tu
  have a4 := ((a3.add p10).add (C.logX_lq.exp C.hKq.le)).add C.powX_B
  have a5 := ((a4.add C.powX_gam).add (C.powX_b.add (powX_const 1))).add C.powX_u
  have a6 := ((a5.add C.powX_rN).add C.powX_R).add p18
  have a7 := ((a6.add (C.logX_kN.pow (by norm_num : (1 : ℝ) ≤ 3))).add powX_inv_g).add powX_X
  have a8 := a7.add (powX_const (C.E + (1 + 2 / C.E) + (C.Λ + 1) + 2 ^ C.m + (C.m + C.m + 1)))
  exact a8

end GConst

variable {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

lemma norm_herm_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ‖herm X‖ ≤ ‖X‖ := by
  unfold herm
  rw [norm_rsmul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := norm_add_le X Xᴴ
  rw [l2_opNorm_conjTranspose] at this
  linarith

set_option maxHeartbeats 2000000 in
/-- The bounds on the values of the program of Theorem 2 from bounds on its parameters. -/
lemma ground_reqs {Xk W Y Λ E Rn B B1 gam β c gG T' dK Rp : ℝ} {m M N L Ns R r kN u : ℕ}
    (hXk : 1 ≤ Xk) (hW : 1 ≤ W) (hΛ : 0 ≤ Λ) (hRn : 0 ≤ Rn) (hB0 : 0 ≤ B)
    (hgam : 0 ≤ gam) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hgG : 0 ≤ gG) (hT' : 0 ≤ T') (hdK : 0 ≤ dK)
    (bE : E ≤ Xk) (bΛ : Λ + 1 ≤ Xk) (b2m : (2 : ℝ) ^ m ≤ Xk) (bm : (m : ℝ) + m + 1 ≤ Xk)
    (bN : (N : ℝ) + 1 ≤ Xk) (bMN : M ≤ N) (b2M : (2 : ℝ) ^ M ≤ Xk) (bL : (L : ℝ) ≤ Xk)
    (bNs : (Ns : ℝ) ≤ Xk) (bR : (R : ℝ) ≤ Xk) (br : (r : ℝ) ≤ Xk) (bu : (u : ℝ) ≤ Xk)
    (bRn : Rn ≤ Xk) (bB : B ≤ Xk) (bB1 : B1 ≤ Xk * Xk) (hB1 : 0 ≤ B1) (bgam : gam ≤ Xk)
    (bβ : β ≤ Xk) (bc : c ≤ Xk) (bgG : gG ≤ Xk) (bT' : T' ≤ Xk) (bdK : dK ≤ Xk * Xk)
    (hYe : gG * T' + 3 * (3 : ℝ) ^ kN ≤ Y) (hRp : Rp = 2048 * Xk ^ 8 * (W * W) * Real.exp Y) :
    Xk ≤ Rp ∧ W ≤ Rp ∧ Rn + E ≤ Rp ∧ ((R : ℝ) ^ 2 + 1) * (Rn + 1) ^ 2 ≤ Rp ∧
    (L + 1) * ((R + 1) * B1 ^ 2 * (W * W + 1)) ≤ Rp ∧
    2 * gam + 2 * (M + 1) * ((r : ℝ) ^ 2 + 1) * 4 ^ 3 ^ kN ≤ Rp ∧ 2 * (u : ℝ) ≤ Rp ∧
    1 + β + N * (β * gam) + N * (N * (β * gam) * β) +
      ((2 ^ m * 2 ^ m : ℝ) * Λ + 2 * ((m + m) * M * (N * (β * gam))) +
        M * M * (N * (N * (β * gam) * β))) ≤ Rp ∧
    dK * (2 * c + 1) ≤ Rp ∧ (2 ^ m * 2 ^ m : ℝ) * (Λ + 1) + M + dK * dK ≤ Rp ∧
    genBound (2 ^ m * 2 ^ M) (L * m) N (Rn + (W * W + 1) * B + Λ + 1) +
      evoBound Ns 2 gG 1 T' 1 * (1 + 1) ≤ Rp := by
  have hY0 : 0 ≤ Y := by
    have : 0 ≤ gG * T' + 3 * (3 : ℝ) ^ kN := by positivity
    linarith
  have heY : 1 ≤ Real.exp Y := Real.one_le_exp hY0
  have hW2 : 1 ≤ W * W := by nlinarith
  have hX0 : 0 ≤ Xk := by linarith
  have up : ∀ (k : ℝ) (j : ℕ), 0 ≤ k → k ≤ 2048 → j ≤ 8 →
      k * Xk ^ j * (W * W) * Real.exp Y ≤ Rp := fun k j hk hk' hj => by
    have := pow_le_pow_right₀ hXk hj
    rw [hRp]
    gcongr
  have up' : ∀ (k : ℝ) (j : ℕ), 0 ≤ k → k ≤ 2048 → j ≤ 8 → k * Xk ^ j ≤ Rp :=
    fun k j hk hk' hj => by
      refine le_trans ?_ (up k j hk hk' hj)
      have : 0 ≤ k * Xk ^ j := by positivity
      have : 1 ≤ W * W * Real.exp Y := one_le_mul_of_one_le_of_one_le hW2 heY
      calc k * Xk ^ j = k * Xk ^ j * 1 := (mul_one _).symm
        _ ≤ k * Xk ^ j * (W * W * Real.exp Y) := by gcongr
        _ = _ := by ring
  have pw : ∀ i j : ℕ, i ≤ j → Xk ^ i ≤ Xk ^ j := fun i j h => pow_le_pow_right₀ hXk h
  have hM : (M : ℝ) ≤ N := by exact_mod_cast bMN
  have bM : (M : ℝ) + 1 ≤ Xk := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have r1 : Xk ≤ Rp := by simpa using up' 1 1 (by norm_num) (by norm_num) (by norm_num)
  have r2 : W ≤ Rp := by
    have := up 1 0 (by norm_num) (by norm_num) (by norm_num)
    simp only [one_mul, pow_zero] at this
    have : W ≤ W * W := le_mul_of_one_le_left (by linarith) hW
    have : W * W ≤ W * W * Real.exp Y := le_mul_of_one_le_right (by positivity) heY
    linarith
  refine ⟨r1, r2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := up' 2 1 (by norm_num) (by norm_num) (by norm_num)
    rw [pow_one] at this
    linarith
  · refine le_trans ?_ (up' 8 4 (by norm_num) (by norm_num) (by norm_num))
    have h1 : (R : ℝ) ^ 2 + 1 ≤ 2 * Xk ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) R]
    have h2 : (Rn + 1) ^ 2 ≤ 4 * Xk ^ 2 := by nlinarith
    calc ((R : ℝ) ^ 2 + 1) * (Rn + 1) ^ 2 ≤ (2 * Xk ^ 2) * (4 * Xk ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 8 * Xk ^ 4 := by ring
  · refine le_trans ?_ (up 8 6 (by norm_num) (by norm_num) (by norm_num))
    have h1 : (L : ℝ) + 1 ≤ 2 * Xk := by linarith
    have h2 : (R : ℝ) + 1 ≤ 2 * Xk := by linarith
    have h3 : B1 ^ 2 ≤ (Xk * Xk) ^ 2 := pow_le_pow_left₀ hB1 bB1 2
    have h4 : W * W + 1 ≤ 2 * (W * W) := by linarith
    calc ((L : ℝ) + 1) * (((R : ℝ) + 1) * B1 ^ 2 * (W * W + 1)) ≤
          (2 * Xk) * ((2 * Xk) * (Xk * Xk) ^ 2 * (2 * (W * W))) := by gcongr
      _ = 8 * Xk ^ 6 * (W * W) * 1 := by ring
      _ ≤ 8 * Xk ^ 6 * (W * W) * Real.exp Y := by gcongr
  · have e4 : (4 : ℝ) ^ 3 ^ kN = Real.exp (((3 ^ kN : ℕ) : ℝ) * Real.log 4) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    have h4 : (4 : ℝ) ^ 3 ^ kN ≤ Real.exp Y := by
      rw [e4]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      have : (0 : ℝ) ≤ 3 ^ kN := by positivity
      nlinarith
    refine le_trans ?_ (up 6 3 (by norm_num) (by norm_num) (by norm_num))
    have h1 : (r : ℝ) ^ 2 + 1 ≤ 2 * Xk ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) r) br 2
      have : (1 : ℝ) ≤ Xk ^ 2 := one_le_pow₀ hXk
      linarith
    have h2 : 2 * ((M : ℝ) + 1) * ((r : ℝ) ^ 2 + 1) * 4 ^ 3 ^ kN ≤
        2 * Xk * (2 * Xk ^ 2) * Real.exp Y := by
      have a1 : 2 * ((M : ℝ) + 1) ≤ 2 * Xk := by linarith
      have a2 : 2 * ((M : ℝ) + 1) * ((r : ℝ) ^ 2 + 1) ≤ 2 * Xk * (2 * Xk ^ 2) :=
        mul_le_mul a1 h1 (by positivity) (by positivity)
      exact mul_le_mul a2 h4 (by positivity) (by positivity)
    have h3 : 2 * gam ≤ 2 * Xk ^ 3 * Real.exp Y := by
      have h6 : Xk ≤ Xk ^ 3 := by simpa using pw 1 3 (by norm_num)
      have : gam ≤ Xk ^ 3 * Real.exp Y :=
        bgam.trans (h6.trans (le_mul_of_one_le_right (by positivity) heY))
      linarith
    calc 2 * gam + 2 * ((M : ℝ) + 1) * ((r : ℝ) ^ 2 + 1) * 4 ^ 3 ^ kN ≤
          2 * Xk ^ 3 * Real.exp Y + 2 * Xk * (2 * Xk ^ 2) * Real.exp Y := add_le_add h3 h2
      _ = 6 * Xk ^ 3 * 1 * Real.exp Y := by ring
      _ ≤ 6 * Xk ^ 3 * (W * W) * Real.exp Y := by gcongr
  · have := up' 2 1 (by norm_num) (by norm_num) (by norm_num)
    rw [pow_one] at this
    linarith
  · refine le_trans ?_ (up' 8 7 (by norm_num) (by norm_num) (by norm_num))
    have hNX : (N : ℝ) ≤ Xk := by linarith
    have hMX : (M : ℝ) ≤ Xk := by linarith
    have hmX : (m : ℝ) + m ≤ Xk := by linarith
    have hΛX : Λ ≤ Xk := by linarith
    have mm : ∀ {a b A B : ℝ}, a ≤ A → b ≤ B → 0 ≤ a → 0 ≤ b → a * b ≤ A * B :=
      fun ha hb ha0 hb0 => mul_le_mul ha hb hb0 (ha0.trans ha)
    have hP0 : 0 ≤ β * gam := mul_nonneg hβ hgam
    have hP : β * gam ≤ Xk * Xk := mm bβ bgam hβ hgam
    have t1 : (N : ℝ) * (β * gam) ≤ Xk * (Xk * Xk) := mm hNX hP hN0 hP0
    have t20 : 0 ≤ (N : ℝ) * (β * gam) * β := by positivity
    have t2' : (N : ℝ) * (β * gam) * β ≤ Xk * (Xk * Xk) * Xk := mm t1 bβ (by positivity) hβ
    have t2 : (N : ℝ) * ((N : ℝ) * (β * gam) * β) ≤ Xk * (Xk * (Xk * Xk) * Xk) :=
      mm hNX t2' hN0 t20
    have t3 : (2 ^ m * 2 ^ m : ℝ) * Λ ≤ Xk * Xk * Xk :=
      mm (mm b2m b2m (by positivity) (by positivity)) hΛX (by positivity) hΛ
    have t4 : (m + m : ℝ) * M * (N * (β * gam)) ≤ Xk * Xk * (Xk * (Xk * Xk)) :=
      mm (mm hmX hMX (by positivity) hM0) t1 (by positivity) (by positivity)
    have t5 : (M : ℝ) * M * (N * (N * (β * gam) * β)) ≤ Xk * Xk * (Xk * (Xk * (Xk * Xk) * Xk)) :=
      mm (mm hMX hMX hM0 hM0) t2 (by positivity) (by positivity)
    have e : 1 + Xk + Xk * (Xk * Xk) + Xk * (Xk * (Xk * Xk) * Xk) +
          (Xk * Xk * Xk + 2 * (Xk * Xk * (Xk * (Xk * Xk))) +
            Xk * Xk * (Xk * (Xk * (Xk * Xk) * Xk))) =
        Xk ^ 0 + Xk ^ 1 + Xk ^ 3 + Xk ^ 5 + (Xk ^ 3 + 2 * Xk ^ 5 + Xk ^ 7) := by ring
    linarith [pw 0 7 (by norm_num), pw 1 7 (by norm_num), pw 3 7 (by norm_num),
      pw 5 7 (by norm_num)]
  · refine le_trans ?_ (up' 3 3 (by norm_num) (by norm_num) (by norm_num))
    calc dK * (2 * c + 1) ≤ (Xk * Xk) * (2 * Xk + Xk) :=
          mul_le_mul bdK (by linarith) (by positivity) (by positivity)
      _ = 3 * Xk ^ 3 := by ring
  · refine le_trans ?_ (up' 3 4 (by norm_num) (by norm_num) (by norm_num))
    have hMX : (M : ℝ) ≤ Xk := by linarith
    calc (2 ^ m * 2 ^ m : ℝ) * (Λ + 1) + M + dK * dK ≤
          Xk * Xk * Xk + Xk + (Xk * Xk) * (Xk * Xk) := by gcongr
      _ = Xk ^ 3 + Xk ^ 1 + Xk ^ 4 := by ring
      _ ≤ 3 * Xk ^ 4 := by linarith [pw 3 4 (by norm_num), pw 1 4 (by norm_num)]
  · have hg : genBound (2 ^ m * 2 ^ M) (L * m) N (Rn + (W * W + 1) * B + Λ + 1) ≤
        640 * Xk ^ 8 * (W * W) := by
      unfold genBound
      push_cast
      have h1 : (2 : ℝ) ^ m * 2 ^ M * (2 ^ m * 2 ^ M) + 1 ≤ 2 * Xk ^ 4 := by
        have : (2 : ℝ) ^ m * 2 ^ M ≤ Xk * Xk := mul_le_mul b2m b2M (by positivity) (by positivity)
        have : (2 : ℝ) ^ m * 2 ^ M * (2 ^ m * 2 ^ M) ≤ (Xk * Xk) * (Xk * Xk) :=
          mul_le_mul this this (by positivity) (by positivity)
        have : (1 : ℝ) ≤ Xk ^ 4 := one_le_pow₀ hXk
        nlinarith
      have h2 : (L : ℝ) * m + 1 ≤ 2 * Xk ^ 2 := by
        have : (L : ℝ) * m ≤ Xk * Xk := mul_le_mul bL (by linarith) hm0 hX0
        nlinarith
      have h3 : Rn + (W * W + 1) * B + Λ + 1 + 1 ≤ 5 * Xk * (W * W) := by
        have : (W * W + 1) * B ≤ (2 * (W * W)) * Xk :=
          mul_le_mul (by linarith) bB hB0 (by positivity)
        nlinarith
      calc 32 * (((2 : ℝ) ^ m * 2 ^ M * (2 ^ m * 2 ^ M) + 1) * ((L : ℝ) * m + 1) * ((N : ℝ) + 1)) *
            (Rn + (W * W + 1) * B + Λ + 1 + 1) ≤
          32 * ((2 * Xk ^ 4) * (2 * Xk ^ 2) * Xk) * (5 * Xk * (W * W)) := by gcongr
        _ = 640 * Xk ^ 8 * (W * W) := by ring
    have he : evoBound Ns 2 gG 1 T' 1 * (1 + 1) ≤ 384 * Xk ^ 5 * Real.exp Y := by
      unfold evoBound
      have h1 : Real.exp (gG * T') ≤ Real.exp Y := Real.exp_le_exp.mpr (by
        have : (0 : ℝ) ≤ 3 ^ kN := by positivity
        linarith)
      calc 3 * ((Ns : ℝ) + 1) ^ 3 * (1 + T') * (1 + gG) * 1 ^ (2 + 1) * Real.exp (gG * T') *
            (1 + 1) * (1 + 1) ≤
          3 * (2 * Xk) ^ 3 * (2 * Xk) * (2 * Xk) * 1 * Real.exp Y * (1 + 1) * (1 + 1) := by
            rw [one_pow]; gcongr <;> linarith
        _ = 384 * Xk ^ 5 * Real.exp Y := by ring
    have h5 : Xk ^ 5 ≤ Xk ^ 8 := pw 5 8 (by norm_num)
    have := up 1024 8 (by norm_num) (by norm_num) (by norm_num)
    have : 384 * Xk ^ 5 * Real.exp Y ≤ 384 * Xk ^ 8 * (W * W) * Real.exp Y := by
      have : Xk ^ 5 ≤ Xk ^ 8 * (W * W) := h5.trans (le_mul_of_one_le_right (by positivity) hW2)
      have := Real.exp_pos Y
      nlinarith
    have : 640 * Xk ^ 8 * (W * W) ≤ 640 * Xk ^ 8 * (W * W) * Real.exp Y :=
      le_mul_of_one_le_right (by positivity) heY
    nlinarith

lemma rpow_combine {X K₀ K : ℝ} (hX : 1 ≤ X) (a b j : ℕ) (hK : a + b + K₀ * j ≤ K) :
    X ^ a * X ^ b * (X ^ K₀) ^ j ≤ X ^ K := by
  have hX0 : 0 < X := by linarith
  rw [← Real.rpow_natCast (X ^ K₀) j, ← Real.rpow_mul hX0.le, ← Real.rpow_natCast X a,
    ← Real.rpow_natCast X b, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
  exact Real.rpow_le_rpow_of_exponent_le hX hK

lemma ground_count {X Xk P F kp d n : ℝ} (hX : 4 ≤ X) (hXk : 1 ≤ Xk) (hP : 1 ≤ P)
    (hn : n ≤ F + kp * (d * d + d + 1)) (hF : F ≤ P) (hkp : kp ≤ Xk)
    (hd0 : 0 ≤ d) (hd : d ≤ Xk * Xk) : n + 1 ≤ X ^ 2 * P * Xk ^ 5 := by
  have hXk0 : 0 ≤ Xk := by linarith
  have h4 : 1 ≤ Xk ^ 4 := one_le_pow₀ hXk
  have hX2 : Xk * Xk ≤ Xk ^ 4 := by
    calc Xk * Xk = Xk ^ 2 := (sq Xk).symm
      _ ≤ Xk ^ 4 := pow_le_pow_right₀ hXk (by norm_num)
  have hdd : d * d + d + 1 ≤ 3 * Xk ^ 4 := by
    have : d * d ≤ (Xk * Xk) * (Xk * Xk) := mul_le_mul hd hd hd0 (mul_nonneg hXk0 hXk0)
    have e : (Xk * Xk) * (Xk * Xk) = Xk ^ 4 := by ring
    linarith
  have hk : kp * (d * d + d + 1) ≤ Xk * (3 * Xk ^ 4) :=
    mul_le_mul hkp hdd (by positivity) hXk0
  have h5 : 1 ≤ Xk ^ 5 := one_le_pow₀ hXk
  have hPQ1 : P ≤ P * Xk ^ 5 := le_mul_of_one_le_right (by linarith) h5
  have hPQ2 : Xk ^ 5 ≤ P * Xk ^ 5 := le_mul_of_one_le_left (by linarith) hP
  have hX16 : (16 : ℝ) ≤ X ^ 2 := by nlinarith
  have h0 : 0 ≤ P * Xk ^ 5 := mul_nonneg (by linarith) (by linarith)
  have e : Xk * (3 * Xk ^ 4) = 3 * Xk ^ 5 := by ring
  calc n + 1 ≤ P + 3 * Xk ^ 5 + 1 := by linarith
    _ ≤ 16 * (P * Xk ^ 5) := by linarith
    _ ≤ X ^ 2 * (P * Xk ^ 5) := mul_le_mul_of_nonneg_right hX16 h0
    _ = X ^ 2 * P * Xk ^ 5 := by ring

lemma bits_ground {X Xk Xn W Y μ δ Rp : ℝ} {n : ℕ} (hX : 4 ≤ X) (hXk : 1 ≤ Xk) (hW : 1 ≤ W)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hμi : 1 / μ ≤ Xk ^ 3)
    (hδi : 4 * (1 / δ) ≤ Xk) (hY0 : 0 ≤ Y) (hY : Y ≤ 4 * Xk ^ 2) (hn : (n : ℝ) + 1 ≤ Xn)
    (hRp : Rp = 2048 * Xk ^ 8 * (W * W) * Real.exp Y) :
    (bits (n + 1) (4 * Rp) μ δ : ℝ) ≤ X ^ 9 * Xn * Xk ^ 14 * (1 + Real.log W) := by
  have hXk0 : 0 < Xk := by linarith
  have hW0 : 0 < W := by linarith
  have hlW : 0 ≤ Real.log W := Real.log_nonneg hW
  have heY := Real.exp_pos Y
  have hR : 1 ≤ 4 * Rp := by
    have a1 : 1 ≤ Xk ^ 8 := one_le_pow₀ hXk
    have a2 : 1 ≤ W * W := one_le_mul_of_one_le_of_one_le hW hW
    have a3 : 1 ≤ Real.exp Y := Real.one_le_exp hY0
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    rw [hRp]; linarith
  have hb := bits_le (n + 1) hR hμ hμ1 hδ hδ1
  set a : ℝ := 40960 * Xk ^ 8 * (1 / μ) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have e : 5 * (4 * Rp) / μ ^ 2 = a * (W * W) * Real.exp Y := by
    rw [hRp, ha]; field_simp; ring
  have hL1 : Real.log (5 * (4 * Rp) / μ ^ 2) = Real.log a + 2 * Real.log W + Y := by
    rw [e, Real.log_mul (by positivity) heY.ne', Real.log_mul ha0.ne' (by positivity),
      Real.log_mul hW0.ne' hW0.ne', Real.log_exp]
    ring
  have hμ2 : (1 / μ) ^ 2 ≤ Xk ^ 6 := by
    calc (1 / μ) ^ 2 ≤ (Xk ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hμi 2
      _ = Xk ^ 6 := by ring
  have p2 : Xk ^ 2 ≤ Xk ^ 14 := pow_le_pow_right₀ hXk (by norm_num)
  have p4 : Xk ^ 4 ≤ Xk ^ 14 := pow_le_pow_right₀ hXk (by norm_num)
  have p14 : 1 ≤ Xk ^ 14 := one_le_pow₀ hXk
  have hla : Real.log a ≤ 40960 * Xk ^ 14 := by
    have h1 := Real.log_le_sub_one_of_pos ha0
    have h2 : a ≤ 40960 * Xk ^ 14 := by
      calc a ≤ 40960 * Xk ^ 8 * Xk ^ 6 := by rw [ha]; gcongr
        _ = 40960 * Xk ^ 14 := by ring
    linarith
  have hL1' : Real.log (5 * (4 * Rp) / μ ^ 2) ≤ 40964 * Xk ^ 14 + 2 * Real.log W := by
    rw [hL1]; linarith
  have hL0 : 0 ≤ Real.log (5 * (4 * Rp) / μ ^ 2) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hL2 : Real.log (2 / (μ * δ)) ≤ Xk ^ 14 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 / (μ * δ) by positivity)
    have h2 : 2 / (μ * δ) = 2 * (1 / μ) * (1 / δ) := by field_simp
    have h3' : 1 / δ ≤ Xk / 4 := by linarith
    have h3 : 2 * (1 / μ) * (1 / δ) ≤ 2 * Xk ^ 3 * (Xk / 4) :=
      mul_le_mul (by linarith) h3' (by positivity) (by positivity)
    have h4 : 2 * Xk ^ 3 * (Xk / 4) = Xk ^ 4 / 2 := by ring
    have h5 : 0 ≤ Xk ^ 4 := by positivity
    linarith
  have hnX : (((n + 1 : ℕ)) : ℝ) ≤ Xn := by push_cast; exact hn
  have hXn1 : 1 ≤ Xn := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have t1 : ((n + 1 : ℕ) : ℝ) * Real.log (5 * (4 * Rp) / μ ^ 2) ≤
      Xn * (40964 * Xk ^ 14 + 2 * Real.log W) :=
    mul_le_mul hnX hL1' hL0 (by linarith)
  set Z := Xn * Xk ^ 14 with hZ
  have hZ1 : Xk ^ 14 ≤ Z := le_mul_of_one_le_left (by linarith) hXn1
  have hZ2 : Xn * Real.log W ≤ Z * Real.log W := by
    rw [hZ]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) p14) hlW
  have hZ0 : 0 ≤ Z * (1 + Real.log W) := mul_nonneg (by linarith) (by linarith)
  have hZl : 0 ≤ Z * Real.log W := mul_nonneg (by linarith) hlW
  have hX9 : (262144 : ℝ) ≤ X ^ 9 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hX 9
    norm_num at this
    exact this
  have e2 : Xn * (40964 * Xk ^ 14 + 2 * Real.log W) = 40964 * Z + 2 * (Xn * Real.log W) := by
    rw [hZ]; ring
  calc (bits (n + 1) (4 * Rp) μ δ : ℝ) ≤ 81931 * (Z * (1 + Real.log W)) := by
        have : Z * (1 + Real.log W) = Z + Z * Real.log W := by ring
        linarith
    _ ≤ X ^ 9 * (Z * (1 + Real.log W)) := mul_le_mul_of_nonneg_right (by linarith) hZ0
    _ = X ^ 9 * Xn * Xk ^ 14 * (1 + Real.log W) := by rw [hZ]; ring

end ImpurityComplexity.Quench
