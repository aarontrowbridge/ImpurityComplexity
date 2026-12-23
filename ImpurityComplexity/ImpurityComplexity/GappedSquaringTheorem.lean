import ImpurityComplexity.GappedSquaringClosed

/-!
# Theorem 4 as stated in the paper

`gapped_closed_form`: at fixed ratios `W/Δ`, `v/Δ`, `Λ/Δ` the ground-state correlators of all gapped
discrete baths with `L ≥ 1` levels and `0 ≤ H_imp ≤ Λ` are computed with
`(L+1)^{O(ℓ*/log ℓ*)}` operations, `ℓ* = 4 + log((1 + vT + v/g)/δ)`, times a power of
`log(2 + TΔ + Δ/g)`, which is polynomial in the number of input bits; the same holds for the bits
after the point. `gapped_quasipoly`: if `vT`, `v/g` and `1/δ` are at most `L^p`, the count is
`L^{O(log L/log log L)}`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix Arith DiscreteModel GappedHam Exchange
open scoped Matrix.Norms.L2Operator

universe u

/-- **Theorem 4 (ground state, gapped discrete baths).** Fix the number `m` of impurity
    spin-orbitals and bounds `a`, `b`, `c` for the ratios `W/Δ`, `v/Δ`, `Λ/Δ`. There is a constant
    `C` such that for all `L ≥ 1`, all energies within these ratios, every ground-state gap `g`,
    time bound `T` and error `δ < 1/2`, one program computes `Tr(ρ_∞ e^{iHt} A e^{-iHt} B)` for
    every family of baths with `L` levels, impurity operators of norm at most `1` and times
    `|t| ≤ T`. The inputs are the entries of `H_imp`, `V`, `A`, `B`, the levels with their sign
    bits, and `t`. The number of operations is at most
    `(L+1)^{C ℓ*/log ℓ*} (1 + log(2 + TΔ + Δ/g))^C`, and so is the number of bits after the point,
    with the magnitudes of all inputs in the second factor. The error is `δ/2` in exact arithmetic
    and `δ` with rounding. `H_imp` need not have the eigenvalue `0`, and the levels may have any
    signs. -/
theorem gapped_closed_form (m : ℕ) {a b c : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ), 1 ≤ L → ∀ {Δ W Λ v g T δ : ℝ}, GapParams a b c Δ W Λ v g T δ →
      ∀ {Ω : Type u} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (t : Ω → ℝ),
        (∀ ω, (D ω).Bounds Δ W Λ v) → (∀ ω, ‖A ω‖ ≤ 1) → (∀ ω, ‖B ω‖ ≤ 1) → (∀ ω, |t ω| ≤ T) →
        ∃ n β : ℕ, Solves D A B t g δ n β ∧
          (n : ℝ) ≤ ((L : ℝ) + 1) ^ (C * (ellStar v T g δ / Real.log (ellStar v T g δ))) *
            (1 + Real.log (2 + T * Δ + Δ / g)) ^ C ∧
          (β : ℝ) ≤ ((L : ℝ) + 1) ^ (C * (ellStar v T g δ / Real.log (ellStar v T g δ))) *
            (1 + Real.log (inSize Δ T g)) ^ C := by
  obtain ⟨C, hC, H⟩ := gapped_closed_all.{u} m ha hb hc
  refine ⟨2 * C, by linarith, fun L hL Δ W Λ v g T δ h Ω D A B t hD hA hB ht => ?_⟩
  obtain ⟨n, β, h1, h2, h3⟩ := H L h D A B t hD hA hB ht
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓ := ellStar_four_le (T := T) h.v_pos.le h.g_pos h.δ_pos h.δ_lt
  have hy := one_le_div_log hℓ
  set y := ellStar v T g δ / Real.log (ellStar v T g δ)
  have hbase : ((L : ℝ) + 2) ^ (C * y) ≤ ((L : ℝ) + 1) ^ (2 * C * y) := by
    calc ((L : ℝ) + 2) ^ (C * y) ≤ (((L : ℝ) + 1) ^ (2 : ℝ)) ^ (C * y) := by
          refine Real.rpow_le_rpow (by linarith) ?_ (by positivity)
          rw [Real.rpow_two]; nlinarith
      _ = _ := by rw [← Real.rpow_mul (by linarith)]; congr 1; ring
  have hlog : ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ C ≤ (1 + Real.log x) ^ (2 * C) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.log_nonneg hx]) (by linarith)
  have hΔ := h.Δ_pos
  have hg := h.g_pos
  have hT := h.T_nonneg
  have x1 : 1 ≤ 2 + T * Δ + Δ / g := by
    have : 0 ≤ T * Δ := by positivity
    have : 0 ≤ Δ / g := by positivity
    linarith
  have x2 : 1 ≤ inSize Δ T g := by
    have : 0 < Δ⁻¹ := inv_pos.mpr hΔ
    have : 0 < g⁻¹ := inv_pos.mpr hg
    unfold inSize; linarith
  have n1 := Real.log_nonneg x1
  have n2 := Real.log_nonneg x2
  exact ⟨n, β, h1, h2.trans (mul_le_mul hbase (hlog _ x1) (by positivity) (by positivity)),
    h3.trans (mul_le_mul hbase (hlog _ x2) (by positivity) (by positivity))⟩

/-- **Theorem 4, polynomial parameters.** If in addition `v ≥ b₀ Δ` and `vT`, `v/g`, `1/δ` are at
    most `L^p`, the number of operations is at most `L^{C log L/log log L}` for all `L ≥ 3`, with
    `C` depending only on `m`, `p`, `b₀` and the ratios. The number of bits obeys the same bound up
    to a power of `log(2 + Δ + 1/Δ + g)`, the size of the energies in the units of the inputs. -/
theorem gapped_quasipoly (m : ℕ) {a b c b₀ p : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hb₀ : 0 < b₀) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ), 3 ≤ L → ∀ {Δ W Λ v g T δ : ℝ}, GapParams a b c Δ W Λ v g T δ →
      b₀ * Δ ≤ v → v * T ≤ (L : ℝ) ^ p → v / g ≤ (L : ℝ) ^ p → 1 / δ ≤ (L : ℝ) ^ p →
      ∀ {Ω : Type u} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (t : Ω → ℝ),
        (∀ ω, (D ω).Bounds Δ W Λ v) → (∀ ω, ‖A ω‖ ≤ 1) → (∀ ω, ‖B ω‖ ≤ 1) → (∀ ω, |t ω| ≤ T) →
        ∃ n β : ℕ, Solves D A B t g δ n β ∧
          (n : ℝ) ≤ (L : ℝ) ^ (C * (Real.log L / Real.log (Real.log L))) ∧
          (β : ℝ) ≤ (L : ℝ) ^ (C * (Real.log L / Real.log (Real.log L))) *
            (1 + Real.log (2 + Δ + Δ⁻¹ + g)) ^ C := by
  obtain ⟨C₀, hC₀, H⟩ := gapped_closed_all.{u} m ha hb hc
  set A₁ := 6 + 2 * p with hA₁
  set A₂ := 3 + 2 / b₀ + p with hA₂
  have hbi : 0 < 2 / b₀ := by positivity
  refine ⟨2 * C₀ * A₁ + (A₂ + 1) * C₀, by positivity,
    fun L hL Δ W Λ v g T δ h hvΔ h1 h2 h3 Ω D A B t hD hA hB ht => ?_⟩
  obtain ⟨n, β, s1, s2, s3⟩ := H L h D A B t hD hA hB ht
  refine ⟨n, β, s1, ?_⟩
  obtain ⟨hΔ, -, -, -, -, hv0, -, hg, hT, hδ, hδ1⟩ := h
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog1 : 1 < Real.log L := by
    rw [Real.lt_log_iff_exp_lt hL0]; linarith [Real.exp_one_lt_d9]
  have hll : 0 < Real.log (Real.log L) := Real.log_pos hlog1
  have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hP1 : 1 ≤ (L : ℝ) ^ p := Real.one_le_rpow (by linarith) hp
  have hP0 : 0 < (L : ℝ) ^ p := by linarith
  have hlP : Real.log ((L : ℝ) ^ p) = p * Real.log L := Real.log_rpow hL0 p
  set r := Real.log L / Real.log (Real.log L) with hr
  have hr1 : 1 ≤ r := by
    rw [hr, le_div_iff₀ hll, one_mul]
    linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log L by linarith)]
  -- the exponent
  have hℓ := ellStar_four_le (T := T) hv0.le hg hδ hδ1
  have hℓ2 : ellStar v T g δ ≤ A₁ * Real.log L := by
    have e1 : (1 + v * |T| + v / g) / δ ≤ 3 * ((L : ℝ) ^ p * (L : ℝ) ^ p) := by
      rw [abs_of_nonneg hT, div_eq_mul_one_div]
      have : 0 ≤ v / g := by positivity
      have : 0 ≤ v * T := by positivity
      calc (1 + v * T + v / g) * (1 / δ) ≤ (3 * (L : ℝ) ^ p) * (L : ℝ) ^ p :=
            mul_le_mul (by linarith) h3 (by positivity) (by positivity)
        _ = _ := by ring
    have e2 := Real.log_le_log (by positivity) e1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hP0.ne' hP0.ne', hlP] at e2
    have e3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    rw [ellStar, hA₁]
    nlinarith
  have hy : ellStar v T g δ / Real.log (ellStar v T g δ) ≤ A₁ * r := by
    refine (div_log_mono hℓ hℓ2).trans ?_
    rw [hr, ← mul_div_assoc]
    refine div_le_div_of_nonneg_left (by positivity) hll ?_
    refine Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) ?_)
    rw [hA₁]; linarith
  have hbase : ((L : ℝ) + 2) ^ (C₀ * (ellStar v T g δ / Real.log (ellStar v T g δ))) ≤
      (L : ℝ) ^ (2 * C₀ * A₁ * r) := by
    calc _ ≤ ((L : ℝ) + 2) ^ (C₀ * (A₁ * r)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_left hy hC₀.le)
      _ ≤ ((L : ℝ) ^ (2 : ℝ)) ^ (C₀ * (A₁ * r)) := by
          refine Real.rpow_le_rpow (by linarith) ?_ (by positivity)
          rw [Real.rpow_two]; nlinarith
      _ = _ := by rw [← Real.rpow_mul hL0.le]; congr 1; ring
  -- the logarithms
  have hTΔ : T * Δ ≤ (L : ℝ) ^ p / b₀ := by
    rw [le_div_iff₀ hb₀]
    calc T * Δ * b₀ = b₀ * Δ * T := by ring
      _ ≤ v * T := mul_le_mul_of_nonneg_right hvΔ hT
      _ ≤ _ := h1
  have hΔg : Δ / g ≤ (L : ℝ) ^ p / b₀ := by
    rw [le_div_iff₀ hb₀]
    calc Δ / g * b₀ = b₀ * Δ / g := by ring
      _ ≤ v / g := div_le_div_of_nonneg_right hvΔ hg.le
      _ ≤ _ := h2
  have hTΔ0 : 0 ≤ T * Δ := by positivity
  have hΔg0 : 0 ≤ Δ / g := by positivity
  have hu : 2 + T * Δ + Δ / g ≤ (2 + 2 / b₀) * (L : ℝ) ^ p := by
    have : (2 + 2 / b₀) * (L : ℝ) ^ p = 2 * (L : ℝ) ^ p + 2 * ((L : ℝ) ^ p / b₀) := by ring
    linarith
  have hw : 1 + Real.log ((2 + 2 / b₀) * (L : ℝ) ^ p) ≤ (L : ℝ) ^ (A₂ + 1) := by
    rw [Real.log_mul (by positivity) hP0.ne', hlP]
    have e1 := Real.log_le_sub_one_of_pos (show 0 < 2 + 2 / b₀ by positivity)
    have e2 : 1 + (Real.log (2 + 2 / b₀) + p * Real.log L) ≤ A₂ * L := by
      have : p * Real.log L ≤ p * L := mul_le_mul_of_nonneg_left hlogL hp
      have : (2 + 2 / b₀) * 1 ≤ (2 + 2 / b₀) * L := mul_le_mul_of_nonneg_left (by linarith)
        (by positivity)
      rw [hA₂]; linarith
    refine e2.trans ?_
    rw [Real.rpow_add hL0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (le_rpow_self (by linarith) (by positivity)) hL0.le
  have hw' : ((L : ℝ) ^ (A₂ + 1)) ^ C₀ ≤ (L : ℝ) ^ ((A₂ + 1) * C₀ * r) := by
    rw [← Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith)
      (le_mul_of_one_le_right (by positivity) hr1)
  have hsum : (L : ℝ) ^ (2 * C₀ * A₁ * r) * (L : ℝ) ^ ((A₂ + 1) * C₀ * r) =
      (L : ℝ) ^ ((2 * C₀ * A₁ + (A₂ + 1) * C₀) * r) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  constructor
  · refine s2.trans ?_
    rw [← hsum]
    refine mul_le_mul hbase (le_trans ?_ hw') (by
      have := Real.log_nonneg (show 1 ≤ 2 + T * Δ + Δ / g by linarith)
      positivity) (by positivity)
    refine Real.rpow_le_rpow (by
      have := Real.log_nonneg (show 1 ≤ 2 + T * Δ + Δ / g by linarith)
      linarith) (le_trans ?_ hw) hC₀.le
    linarith [Real.log_le_log (by linarith) hu]
  · refine s3.trans ?_
    have i1 : 0 < Δ⁻¹ := inv_pos.mpr hΔ
    have i2 : 0 < g⁻¹ := inv_pos.mpr hg
    set G := 2 + Δ + Δ⁻¹ + g with hG
    have hG2 : 2 ≤ G := by linarith
    have hlG : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
    have hsize : inSize Δ T g ≤ G * ((2 + 2 / b₀) * (L : ℝ) ^ p) := by
      have t1 : T ≤ Δ⁻¹ * ((L : ℝ) ^ p / b₀) := by
        calc T = Δ⁻¹ * (T * Δ) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hTΔ i1.le
      have t2 : g⁻¹ ≤ Δ⁻¹ * ((L : ℝ) ^ p / b₀) := by
        calc g⁻¹ = Δ⁻¹ * (Δ / g) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hΔg i1.le
      have t3 : Δ⁻¹ * ((L : ℝ) ^ p / b₀) ≤ G * ((L : ℝ) ^ p / b₀) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have t4 : G ≤ G * (L : ℝ) ^ p := le_mul_of_one_le_right (by linarith) hP1
      have e : G * ((2 + 2 / b₀) * (L : ℝ) ^ p) =
          2 * (G * (L : ℝ) ^ p) + 2 * (G * ((L : ℝ) ^ p / b₀)) := by ring
      rw [e, show inSize Δ T g = G + T + g⁻¹ by unfold inSize; ring]
      linarith
    have hin1 : 1 ≤ inSize Δ T g := by unfold inSize; linarith
    have hU1 : 1 ≤ (2 + 2 / b₀) * (L : ℝ) ^ p := one_le_mul_of_one_le_of_one_le (by linarith) hP1
    have hlog : 1 + Real.log (inSize Δ T g) ≤ (L : ℝ) ^ (A₂ + 1) * (1 + Real.log G) := by
      have q1 := Real.log_le_log (by linarith) hsize
      rw [Real.log_mul (by linarith) (by linarith)] at q1
      have q2 := Real.log_nonneg hU1
      calc 1 + Real.log (inSize Δ T g) ≤
            (1 + Real.log ((2 + 2 / b₀) * (L : ℝ) ^ p)) * (1 + Real.log G) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hw (by linarith)
    have hB : (1 + Real.log (inSize Δ T g)) ^ C₀ ≤ (L : ℝ) ^ ((A₂ + 1) * C₀ * r) *
        (1 + Real.log G) ^ (2 * C₀ * A₁ + (A₂ + 1) * C₀) := by
      calc _ ≤ ((L : ℝ) ^ (A₂ + 1) * (1 + Real.log G)) ^ C₀ :=
            Real.rpow_le_rpow (by linarith [Real.log_nonneg hin1]) hlog hC₀.le
        _ = ((L : ℝ) ^ (A₂ + 1)) ^ C₀ * (1 + Real.log G) ^ C₀ :=
            Real.mul_rpow (by positivity) (by linarith)
        _ ≤ _ := by
            refine mul_le_mul hw' (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
              (by positivity) (by positivity)
            have : 1 ≤ A₂ + 1 := by rw [hA₂]; linarith
            have : C₀ ≤ (A₂ + 1) * C₀ := le_mul_of_one_le_left hC₀.le this
            have : 0 ≤ 2 * C₀ * A₁ := by positivity
            linarith
    rw [← hsum, mul_assoc]
    exact mul_le_mul hbase hB (by
      have := Real.log_nonneg hin1
      positivity) (by positivity)

end ImpurityComplexity.Quench
