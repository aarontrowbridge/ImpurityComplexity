import ImpurityComplexity.ThermalZeroBeta
import ImpurityComplexity.AnalyticCost

/-!
# Theorem 1 for every `β ≥ 0`

`theorem_one_full_of_nonneg` and `theorem_one_full_analytic_of_nonneg` are `theorem_one_full` and
`theorem_one_full_analytic` with `0 ≤ β` in place of `0 < β`, so they include infinite temperature.
`analytic_rules_of_nonneg` gives the rules for analytic sectorial densities, with the sizes that
enter the cost. At `β = 0` the thermal factor is the constant `1/2`, and the rule for `β = 1`
serves.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Exchange Sectorial MeasureTheory
open AnalyticSectorial (IsAnalyticSectorial)
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-! ## The thermal factor at infinite temperature -/

lemma gu_zero (z : ℂ) : gu 0 0 z = 1 / 2 := by
  rw [gu, Complex.ofReal_zero, zero_mul, Complex.exp_zero]; norm_num

/-- At `β = 0` the factors of the kernel are admissible at every inverse temperature. -/
lemma admB_zero (β' : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    AnalyticSectorial.AdmB β' fun z => gu 0 0 z * Complex.exp (-Complex.I * z * s) where
  diff := by
    simp only [gu_zero]
    fun_prop
  bound := by
    intro z _ h0
    have h1 : ‖Complex.exp (-Complex.I * z * s)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp; nlinarith
    rw [gu_zero, norm_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]; linarith

/-! ## Rules for analytic sectorial densities -/

section count
variable {β W δ : ℝ}

/-- `log(2 + β) + log log(W/δ)` is bounded below, `β ≥ 0`. -/
lemma loglog_ge_of_nonneg (hW : 1 ≤ W) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hβ : 0 ≤ β) :
    1 / 4 ≤ Real.log (2 + β) + Real.log (Real.log (W / δ)) := by
  have h := log_ge hW hδ hδ2
  rw [← Real.log_mul (by positivity) (by positivity)]
  have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  have h2 : Real.log (4 / 3) ≤ Real.log ((2 + β) * Real.log (W / δ)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  norm_num at h1
  linarith

/-- `log(2 + β) + log log(W/δ) ≤ 3 log(W/δ)`, `β ≥ 0`. -/
lemma loglog_le_of_nonneg {P : ℕ} {T : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) (hW : 1 ≤ 4 * m * (P + 1) * (T + β)) :
    Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ)) ≤
      3 * Real.log (4 * m * (P + 1) * (T + β) / δ) := by
  set Y := 4 * m * (P + 1) * (T + β) / δ with hY
  have hm : (1 : ℝ) ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hW; norm_num at hW
    · exact_mod_cast h
  have hP : (1 : ℝ) ≤ P + 1 := by linarith [(P.cast_nonneg : (0 : ℝ) ≤ P)]
  have hmP : (1 : ℝ) ≤ m * (P + 1) := by nlinarith
  have hY2 : 2 ≤ Y := by rw [hY, le_div_iff₀ hδ]; linarith
  have hβY : 8 * β ≤ Y := by
    rw [hY, le_div_iff₀ hδ]
    have a : T + β ≤ m * (P + 1) * (T + β) := le_mul_of_one_le_left (by linarith) hmP
    have b : 8 * β * δ ≤ 4 * β := by nlinarith
    nlinarith
  have h1 : 2 + β ≤ Y ^ 2 := by nlinarith
  have h2 : Real.log (2 + β) ≤ 2 * Real.log Y := by
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hL : 0 < Real.log Y := Real.log_pos (by linarith)
  linarith [Real.log_le_sub_one_of_pos hL]

variable {S : Finset ℝ} {σ h₁ C c₁ : ℝ}

/-- **Rules for analytic sectorial densities, `β ≥ 0`**: `K [log(2 + β) + log log(W/δ)] log(W/δ)`
    nodes in the lower half plane, in the region of bounded thermal factors, of norm at most
    `K log(W/δ)`, with weights of total mass at most `K`, give the kernels up to `δ/(16 W²)`. -/
theorem analytic_rules_of_nonneg (G : IsAnalyticSectorial Γ S σ h₁ C c₁) : ∃ K : ℝ, 0 < K ∧
    ∀ β W δ : ℝ, 0 ≤ β → 1 ≤ W → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤
        K * (Real.log (2 + β) + Real.log (Real.log (W / δ))) * Real.log (W / δ) ∧
      (∀ p ∈ q, p.1.im < 0 ∧ (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2) ∧
        ‖p.1‖ ≤ K * Real.log (W / δ)) ∧ mass Γ q ≤ K ∧
      ∀ T, IsQuad Γ β T (δ / (16 * W ^ 2)) q := by
  obtain ⟨K, hK, hq⟩ := AnalyticSectorial.quadrature_reg G
  refine ⟨234 * K, by positivity, fun β W δ hβ hW hδ hδ2 => ?_⟩
  obtain ⟨h1, h2, -⟩ := eps_ok hW hδ hδ2
  obtain ⟨-, l2⟩ := log_eps_le hW hδ hδ2
  have hL := log_ge hW hδ hδ2
  have hX := loglog_ge_of_nonneg hW hδ hδ2 hβ
  have hn : K * Real.log (1 / (δ / (16 * W ^ 2))) ≤ 234 * K * Real.log (W / δ) := by nlinarith
  rcases hβ.eq_or_lt with rfl | hβ
  · obtain ⟨q, a1, a2, a3, a4, -⟩ := hq 1 _ one_pos h1 h2
    refine ⟨q, (a1.trans (count_analytic hW hδ hδ2 one_pos hK)).trans ?_, fun p hp =>
      ⟨(a2 p hp).2.1, .inr (by rw [zero_mul]; positivity), (a2 p hp).2.2.1.trans hn⟩,
      a3.trans (by linarith), fun T s u hs _ hu hu0 => ?_⟩
    · have h3 : Real.log (2 + 1) ≤ Real.log (2 + 0) + 1 / 2 := by
        have e : (2 + 1 : ℝ) = (2 + 0) * (3 / 2) := by norm_num
        rw [e, Real.log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
      have h4 : Real.log (2 + 1) + Real.log (Real.log (W / δ)) ≤
          3 * (Real.log (2 + 0) + Real.log (Real.log (W / δ))) := by linarith
      calc _ ≤ 78 * K * (3 * (Real.log (2 + 0) + Real.log (Real.log (W / δ)))) *
            Real.log (W / δ) := by gcongr
        _ = _ := by ring
    · obtain rfl : u = 0 := le_antisymm hu0 hu
      exact (a4 _ (admB_zero 1 hs)).2
  · obtain ⟨q, a1, a2, a3, -, a4⟩ := hq β _ hβ h1 h2
    refine ⟨q, (a1.trans (count_analytic hW hδ hδ2 hβ hK)).trans ?_, fun p hp =>
      ⟨(a2 p hp).2.1, (a2 p hp).2.2.2.imp le_of_lt le_of_lt, (a2 p hp).2.2.1.trans hn⟩,
      a3.trans (by linarith), fun T s u hs _ hu huβ => (a4 u s hu huβ hs).2⟩
    have : 0 ≤ (Real.log (2 + β) + Real.log (Real.log (W / δ))) * Real.log (W / δ) := by nlinarith
    nlinarith

end count

/-! ## Theorem 1 -/

/-- **Theorem 1, sectorial densities, `β ≥ 0`.** `theorem_one_full` including infinite temperature:
    let `Γ` be sectorial and positive on the real axis, and `W = 4m(P + 1)(T + β) ≥ 1`, `δ < 1/2`.
    For `P + 1` folds and Lipschitz drives of the impurity and of the couplings the correlator of
    the continuous bath exists. At most `K log²(W/δ)` quadrature nodes in the lower half plane and
    `N ≥ K (P + 1) ℓ T²/δ` constant steps for each leg give it up to `δ`, in an auxiliary model of
    dimension at most `4^(K (P + 1) m log²(W/δ))`. `K` depends only on `Γ`. -/
theorem theorem_one_full_of_nonneg {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) : ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℕ) (β T δ : ℝ), 0 ≤ β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * (T + β) →
      ∃ q : List (ℂ × ℂ), (∀ p ∈ q, p.1.im < 0) ∧
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        (Fintype.card (AuxIxF m P (Lex (Fin q.length × Fin m))) : ℝ) ≤
          4 ^ (K * ((P + 1) * m) * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) ∧
        ∀ (h₀ : IOp m) (l : List (FLeg m P)) (ℓ : ℝ), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          0 ≤ ℓ → (∀ g ∈ l, g.toLeg.Good ℓ) → (l.map fun g => g.t).sum ≤ T →
          ∃ c, IsDrivenCorrF Γ β T h₀ l c ∧
            auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ∀ N : ℕ, N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
              ‖auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤ δ := by
  obtain ⟨K, hK, hr⟩ := sectorial_rules G
  have hb := bΓ_nonneg Γ
  refine ⟨K + 6 + 8 * (1 + bΓ Γ), by positivity, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := hr _ δ hW hδ hδ2
  have hx := log_ge hW hδ hδ2
  refine ⟨q, h2, h1.trans (by gcongr; linarith), (card_le (by nlinarith) h1).trans ?_,
    fun h₀ l ℓ H hh hℓ hl hlT => driven_of_rule_of_nonneg (by linarith) (sectorial_int G) hp hβ hT
      hδ hδ2 hW (h3 β T) H hh hℓ hl hlT⟩
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : K + 6 ≤ K + 6 + 8 * (1 + bΓ Γ) := by linarith
  gcongr

/-- **Theorem 1, analytic sectorial densities, `β ≥ 0`.** `theorem_one_full_analytic` including
    infinite temperature: at most `K [log(2 + β) + log log(W/δ)] log(W/δ)` nodes and an auxiliary
    model of dimension at most `(W/δ)^(K (P + 1) m [log(2 + β) + log log(W/δ)])`. -/
theorem theorem_one_full_analytic_of_nonneg {S : Finset ℝ} {σ h₁ C c₁ : ℝ}
    (G : IsAnalyticSectorial Γ S σ h₁ C c₁) (hp : ∀ x : ℝ, (Γ x).PosSemidef) : ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℕ) (β T δ : ℝ), 0 ≤ β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * (T + β) →
      ∃ q : List (ℂ × ℂ), (∀ p ∈ q, p.1.im < 0) ∧
        (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        (Fintype.card (AuxIxF m P (Lex (Fin q.length × Fin m))) : ℝ) ≤
          (4 * m * (P + 1) * (T + β) / δ) ^ (K * ((P + 1) * m) *
            (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ)))) ∧
        ∀ (h₀ : IOp m) (l : List (FLeg m P)) (ℓ : ℝ), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          0 ≤ ℓ → (∀ g ∈ l, g.toLeg.Good ℓ) → (l.map fun g => g.t).sum ≤ T →
          ∃ c, IsDrivenCorrF Γ β T h₀ l c ∧
            auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ∀ N : ℕ, N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
              ‖auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤ δ := by
  obtain ⟨K, hK, hr⟩ := analytic_rules_of_nonneg G
  have hb := bΓ_nonneg Γ
  refine ⟨2 * (K + 6) + 8 * (1 + bΓ Γ), by positivity, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, h1, h2, -, h3⟩ := hr β _ δ hβ hW hδ hδ2
  have hx := log_ge hW hδ hδ2
  have hX := loglog_ge_of_nonneg hW hδ hδ2 hβ
  have hy : 1 ≤ 4 * m * (P + 1) * (T + β) / δ := by rw [le_div_iff₀ hδ]; linarith
  refine ⟨q, fun p hp => (h2 p hp).1, h1.trans (by gcongr; linarith), ?_,
    fun h₀ l ℓ H hh hℓ hl hlT => driven_of_rule_of_nonneg (by linarith) (analytic_int G) hp hβ hT
      hδ hδ2 hW (h3 T) H hh hℓ hl hlT⟩
  set y := 4 * m * (P + 1) * (T + β) / δ
  set X := Real.log (2 + β) + Real.log (Real.log y)
  rw [mul_assoc] at h1
  refine (card_le (by nlinarith) h1).trans ?_
  rw [← mul_assoc]
  refine (four_rpow_le (by positivity) hy).trans
    (Real.rpow_le_rpow_of_exponent_le hy ?_)
  calc 2 * ((K + 6) * ((P + 1) * m) * X) = 2 * (K + 6) * ((P + 1) * m) * X := by ring
    _ ≤ _ := by gcongr; linarith

end ImpurityComplexity.Folds
