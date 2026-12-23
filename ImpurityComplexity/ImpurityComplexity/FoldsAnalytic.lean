import ImpurityComplexity.Folds
import ImpurityComplexity.DriveTheorem
import ImpurityComplexity.AnalyticSectorial

/-!
# Theorem 1 for several folds, analytic sectorial densities

`IsQuad Γ β T ε q`: the rule `q` reproduces the kernels of `Γ` up to `ε`. The correlator of the
continuous bath exists for every positive integrable density (`exists_corrF`), and every such rule
gives it up to `4 ε W²`, `W = 4 m (P + 1) (T + β)` (`quad_folds`). `sectorial_rules` and
`analytic_rules` provide rules with `O(log²(W/δ))` and `O([log(2 + β) + log log(W/δ)] log(W/δ))`
nodes. `theorem_one_folds_analytic` is Theorem 1 for analytic sectorial densities.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Exchange Sectorial MeasureTheory
open AnalyticSectorial (IsAnalyticSectorial)
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {β T ε ε' δ : ℝ} {q : List (ℂ × ℂ)}

/-! ## Any quadrature rule -/

/-- The quadrature rule `q` reproduces the kernels of `Γ` up to `ε`. -/
def IsQuad (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (β T ε : ℝ) (q : List (ℂ × ℂ)) : Prop :=
  ∀ s u : ℝ, 0 ≤ s → s ≤ T → 0 ≤ u → u ≤ β →
    ‖KΓ Γ β s u - ruleSum q fun z => (gu β u z * Complex.exp (-Complex.I * z * s)) • Γ z‖ ≤ ε

lemma IsQuad.close {D : DiscreteModel m L} (hq : IsQuad Γ β T ε q)
    (hD : Approximates D Γ β T ε') : Fam.Close (physFam D) (ruleFam Γ q) β T (ε + ε') := by
  intro α α' s u hs hsT hu huβ
  have a1 := hD α α' s u hs hsT hu huβ
  have a2 : ‖KΓ Γ β s u α α' - (ruleFam Γ q).K β α α' s u‖ ≤ ε := by
    rw [ruleFam_K, ← Matrix.sub_apply]
    exact (norm_apply_le_l2_opNorm _ α α').trans (hq s u hs hsT hu huβ)
  calc _ = ‖((ruleFam Γ q).K β α α' s u - KΓ Γ β s u α α') +
        (KΓ Γ β s u α α' - (physFam D).K β α α' s u)‖ := by congr 1; ring
    _ ≤ ε + ε' := norm_add_le_of_le (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])

/-- A rule and a discrete bath that both represent `Γ`. -/
lemma quad_discrete {D : DiscreteModel m L} (hq : IsQuad Γ β T ε q) (hD : Approximates D Γ β T ε')
    (hβ : 0 < β) (hε : 0 ≤ ε + ε') (h1 : 4 * ((ε + ε') * (4 * m * (P + 1) * (T + β)) ^ 2) ≤ 1)
    {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) {l : List (FStep m P)}
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) (hT : (l.map fun s => s.t).sum ≤ T) :
    auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrF (ruleFam Γ q) β h₀ l - corrF D β h₀ l‖ ≤
        4 * ((ε + ε') * (4 * m * (P + 1) * (T + β)) ^ 2) :=
  folds (ruleFam Γ q) D H hh hβ l hl hT hε (hq.close hD) (by linarith)

/-- A small error `ε'` with `4 ε' W² ≤ κ`. -/
lemma exists_err (W : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∃ e > 0, 4 * (e * W ^ 2) ≤ κ := by
  refine ⟨κ / (4 * (W ^ 2 + 1)), by positivity, ?_⟩
  have h : κ / (4 * (W ^ 2 + 1)) * (4 * (W ^ 2 + 1)) = κ := div_mul_cancel₀ _ (by positivity)
  have : 0 < κ / (4 * (W ^ 2 + 1)) := by positivity
  nlinarith

/-- Correlators of discrete baths that approximate `Γ` are close to each other. -/
lemma corrF_cauchy (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hβ : 0 < β)
    {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) {l : List (FStep m P)}
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) (hT : (l.map fun s => s.t).sum ≤ T) :
    ∀ κ > 0, ∃ z : ℂ, ∃ e > 0, ∀ (L : ℕ) (D : DiscreteModel m L), Approximates D Γ β T e →
      ‖corrF D β h₀ l - z‖ ≤ κ := by
  intro κ hκ
  obtain ⟨e, he, h⟩ := exists_err (4 * m * (P + 1) * (T + β)) (show 0 < min κ 1 / 2 by positivity)
  obtain ⟨L₀, D₀, hD₀⟩ := exists_discrete hi hp (β := β) (T := T) he
  refine ⟨auxCorrF (physFam D₀) β h₀ l, e, he, fun L D hD => ?_⟩
  have hc : Fam.Close (physFam D) (physFam D₀) β T (2 * e) := by
    intro α α' s u hs hsT hu huβ
    have a1 := hD α α' s u hs hsT hu huβ
    have a2 := hD₀ α α' s u hs hsT hu huβ
    calc _ = ‖((physFam D₀).K β α α' s u - KΓ Γ β s u α α') -
          ((physFam D).K β α α' s u - KΓ Γ β s u α α')‖ := by congr 1; ring
      _ ≤ e + e := norm_sub_le_of_le a2 a1
      _ = _ := by ring
  have h1 := min_le_left κ 1
  have h2 := min_le_right κ 1
  have := (folds (physFam D₀) D H hh hβ l hl hT (by positivity) hc (by linarith)).2
  rw [norm_sub_rev] at this
  linarith

/-- **The correlator of the continuous bath exists** for every positive integrable density. -/
theorem exists_corrF (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hβ : 0 < β) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    {l : List (FStep m P)} (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1)
    (hT : (l.map fun s => s.t).sum ≤ T) : ∃ c, IsCorrF Γ β T h₀ l c := by
  obtain ⟨c, hc⟩ := exists_limit hi hp (β := β) (T := T) (fun L D x => x = corrF D β h₀ l)
    (fun L D => ⟨_, rfl⟩) (fun κ hκ => by
      obtain ⟨z, e, he, h⟩ := corrF_cauchy hi hp hβ H hh hl hT κ hκ
      exact ⟨z, e, he, by rintro L D hD _ rfl; exact h L D hD⟩)
  exact ⟨c, fun κ hκ => by
    obtain ⟨e, he, h⟩ := hc κ hκ; exact ⟨e, he, fun L D hD => h L D hD _ rfl⟩⟩

/-- **Error bound for any quadrature rule.** If the rule reproduces the kernels of a positive
    integrable density up to `ε`, the auxiliary correlator equals the one of the continuous bath up
    to `4 ε W²`, `W = 4 m (P + 1) (T + β)`. -/
theorem quad_folds (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hβ : 0 < β)
    (hq : IsQuad Γ β T ε q) (hε : 0 ≤ ε) (h1 : 4 * (ε * (4 * m * (P + 1) * (T + β)) ^ 2) < 1)
    {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) {l : List (FStep m P)}
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) (hT : (l.map fun s => s.t).sum ≤ T) {c : ℂ}
    (hc : IsCorrF Γ β T h₀ l c) :
    auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrF (ruleFam Γ q) β h₀ l - c‖ ≤ 4 * (ε * (4 * m * (P + 1) * (T + β)) ^ 2) := by
  set W : ℝ := 4 * m * (P + 1) * (T + β)
  have key : ∀ κ > 0, auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrF (ruleFam Γ q) β h₀ l - c‖ ≤ 4 * (ε * W ^ 2) + κ := by
    intro κ hκ
    obtain ⟨e, he, h⟩ := exists_err W (show 0 < min (κ / 2) (1 - 4 * (ε * W ^ 2)) from
      lt_min (by positivity) (by linarith))
    obtain ⟨e', he', h'⟩ := hc (κ / 2) (by positivity)
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) (lt_min he he')
    have b1 := h.trans (min_le_left _ _)
    have b2 := h.trans (min_le_right _ _)
    obtain ⟨a1, a2⟩ := quad_discrete (P := P) hq (hD.mono (min_le_left _ _)) hβ (by positivity)
      (by linarith) H hh hl hT
    have a3 := h' L D (hD.mono (min_le_right _ _))
    refine ⟨a1, ?_⟩
    calc _ = ‖(auxCorrF (ruleFam Γ q) β h₀ l - corrF D β h₀ l) + (corrF D β h₀ l - c)‖ := by
          congr 1; ring
      _ ≤ 4 * ((ε + e) * W ^ 2) + κ / 2 := norm_add_le_of_le a2 a3
      _ ≤ _ := by linarith
  exact ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun κ hκ => (key κ hκ).2⟩

/-! ## Number of nodes -/

section count
variable {W : ℝ} (hW : 1 ≤ W) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
include hW hδ hδ2

lemma eps_ok : 0 < δ / (16 * W ^ 2) ∧ δ / (16 * W ^ 2) < 1 / 2 ∧
    4 * (δ / (16 * W ^ 2) * W ^ 2) = δ / 4 := by
  have hW0 : 0 < W := by linarith
  refine ⟨by positivity, ?_, by field_simp; norm_num⟩
  rw [div_lt_iff₀ (by positivity)]; nlinarith

lemma log_ge : 2 / 3 ≤ Real.log (W / δ) := by
  have h : 2 ≤ W / δ := by rw [le_div_iff₀ hδ]; linarith
  linarith [Real.log_two_gt_d9, Real.log_le_log two_pos h]

lemma log_eps_le : 0 < Real.log (1 / (δ / (16 * W ^ 2))) ∧
    Real.log (1 / (δ / (16 * W ^ 2))) ≤ 6 * Real.log (W / δ) := by
  have hW0 : 0 < W := by linarith
  obtain ⟨h1, h2, -⟩ := eps_ok hW hδ hδ2
  have hx : 2 ≤ W / δ := by rw [le_div_iff₀ hδ]; linarith
  refine ⟨Real.log_pos (by rw [lt_div_iff₀ h1]; linarith), ?_⟩
  have e : (6 : ℝ) * Real.log (W / δ) = Real.log ((W / δ) ^ 6) := by rw [Real.log_pow]; norm_num
  rw [e]
  refine Real.log_le_log (by positivity) ?_
  have e1 : (16 : ℝ) ≤ (W / δ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  have e2 : W ^ 2 / δ ≤ (W / δ) ^ 2 := by
    rw [div_pow, div_le_div_iff_of_pos_left (by positivity) hδ (by positivity)]
    nlinarith
  calc 1 / (δ / (16 * W ^ 2)) = 16 * (W ^ 2 / δ) := by rw [one_div_div]; ring
    _ ≤ (W / δ) ^ 4 * (W / δ) ^ 2 := by gcongr
    _ = _ := by ring

/-- `log(2 + β) + log log(W/δ)` is bounded below. -/
lemma loglog_ge (hβ : 0 < β) : 1 / 4 ≤ Real.log (2 + β) + Real.log (Real.log (W / δ)) := by
  have h := log_ge hW hδ hδ2
  rw [← Real.log_mul (by positivity) (by positivity)]
  have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  have h2 : Real.log (4 / 3) ≤ Real.log ((2 + β) * Real.log (W / δ)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  norm_num at h1
  linarith

lemma count_analytic (hβ : 0 < β) {K : ℝ} (hK : 0 < K) :
    K * (Real.log (2 + β) + Real.log (Real.log (1 / (δ / (16 * W ^ 2)))) + 1) *
      Real.log (1 / (δ / (16 * W ^ 2))) ≤
    78 * K * (Real.log (2 + β) + Real.log (Real.log (W / δ))) * Real.log (W / δ) := by
  obtain ⟨h1, h2⟩ := log_eps_le hW hδ hδ2
  have h3 := log_ge hW hδ hδ2
  have h4 := loglog_ge hW hδ hδ2 hβ
  set x := Real.log (1 / (δ / (16 * W ^ 2)))
  set y := Real.log (W / δ)
  have h5 : Real.log x ≤ 2 + Real.log y := by
    refine (Real.log_le_log h1 h2).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h6 : Real.log 6 ≤ 2 := by
      have h7 : Real.log 6 ≤ Real.log (Real.exp 1 ^ 2) := Real.log_le_log (by norm_num) (by
        nlinarith [Real.exp_one_gt_d9])
      rwa [Real.log_pow, Real.log_exp, mul_one, Nat.cast_ofNat] at h7
    linarith
  calc _ ≤ K * (13 * (Real.log (2 + β) + Real.log y)) * x := by gcongr; linarith
    _ ≤ K * (13 * (Real.log (2 + β) + Real.log y)) * (6 * y) := by gcongr
    _ = _ := by ring

end count

variable {S : Finset ℝ} {σ C r a h₁ c₁ : ℝ}

/-- Sectorial densities are integrable. -/
lemma sectorial_int (G : IsSectorial Γ S σ C r a) : Integrable fun x : ℝ => Γ x := by
  obtain ⟨_, -, hq⟩ := quadrature G
  obtain ⟨_, -, -, -, h⟩ := hq (1 / 4) (by norm_num) (by norm_num)
  simpa using (h (fun _ => 1) ⟨differentiableOn_const _, fun _ _ _ => by simp⟩).1

/-- Analytic sectorial densities are integrable. -/
lemma analytic_int (G : IsAnalyticSectorial Γ S σ h₁ C c₁) : Integrable fun x : ℝ => Γ x := by
  obtain ⟨_, -, hq⟩ := AnalyticSectorial.quadrature G
  obtain ⟨_, -, -, -, h, -⟩ := hq 1 (1 / 4) one_pos (by norm_num) (by norm_num)
  simpa using (h (fun _ => 1) ⟨differentiableOn_const _, fun _ _ _ => by simp⟩).1

/-- Rules for sectorial densities. -/
theorem sectorial_rules (G : IsSectorial Γ S σ C r a) : ∃ K : ℝ, 0 < K ∧ ∀ W δ : ℝ, 1 ≤ W →
    0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤ K * Real.log (W / δ) ^ 2 ∧
      (∀ p ∈ q, p.1.im < 0) ∧ ∀ β T, IsQuad Γ β T (δ / (16 * W ^ 2)) q := by
  obtain ⟨K, hK, hq⟩ := quadrature G
  refine ⟨36 * K, by positivity, fun W δ hW hδ hδ2 => ?_⟩
  obtain ⟨h1, h2, -⟩ := eps_ok hW hδ hδ2
  obtain ⟨h3, h4⟩ := log_eps_le hW hδ hδ2
  obtain ⟨q, a1, a2, -, a4⟩ := hq _ h1 h2
  refine ⟨q, a1.trans ?_, fun p hp => (a2 p hp).2.1, fun β T s u hs _ hu huβ =>
    (a4 _ (adm_kernel hu huβ hs)).2⟩
  calc _ ≤ K * (6 * Real.log (W / δ)) ^ 2 := by gcongr
    _ = _ := by ring

/-- Rules for analytic sectorial densities. -/
theorem analytic_rules (G : IsAnalyticSectorial Γ S σ h₁ C c₁) : ∃ K : ℝ, 0 < K ∧
    ∀ β W δ : ℝ, 0 < β → 1 ≤ W → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤
        K * (Real.log (2 + β) + Real.log (Real.log (W / δ))) * Real.log (W / δ) ∧
      (∀ p ∈ q, p.1.im < 0) ∧ ∀ T, IsQuad Γ β T (δ / (16 * W ^ 2)) q := by
  obtain ⟨K, hK, hq⟩ := AnalyticSectorial.quadrature G
  refine ⟨78 * K, by positivity, fun β W δ hβ hW hδ hδ2 => ?_⟩
  obtain ⟨h1, h2, -⟩ := eps_ok hW hδ hδ2
  obtain ⟨q, a1, a2, -, -, a4⟩ := hq β _ hβ h1 h2
  exact ⟨q, a1.trans (count_analytic hW hδ hδ2 hβ hK), fun p hp => (a2 p hp).2.1,
    fun T s u hs _ hu huβ => (a4 u s hu huβ hs).2⟩

/-! ## Theorem 1 -/

/-- **Theorem 1 for several folds, error bound, analytic sectorial densities.** At most
    `K [log(2 + β) + log log(W/δ)] log(W/δ)` nodes in the lower half plane give a correlator within
    `δ` of the correlator of every discrete bath that approximates `Γ`. -/
theorem continuous_folds_analytic (G : IsAnalyticSectorial Γ S σ h₁ C c₁) : ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * (T + β) →
      ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧ (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (L : ℕ) (D : DiscreteModel m L) (h₀ : IOp m) (l : List (FStep m P)),
          Approximates D Γ β T (δ / (8 * (4 * m * (P + 1) * (T + β)) ^ 2)) →
          pp m * h₀ = h₀ * pp m → h₀.IsHermitian → (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
          (l.map fun s => s.t).sum ≤ T →
          auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ‖auxCorrF (ruleFam Γ q) β h₀ l - corrF D β h₀ l‖ ≤ δ := by
  obtain ⟨K, hK, hr⟩ := analytic_rules G
  refine ⟨K, hK, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := hr β _ δ hβ hW hδ hδ2
  obtain ⟨e1, -, e2⟩ := eps_ok hW hδ hδ2
  refine ⟨q, h1, h2, fun L D h₀ l hD H hh hl hlT => ?_⟩
  set W : ℝ := 4 * m * (P + 1) * (T + β)
  have hW0 : 0 < W := by linarith
  have e3 : 4 * ((δ / (16 * W ^ 2) + δ / (8 * W ^ 2)) * W ^ 2) = 3 / 4 * δ := by
    field_simp; norm_num
  obtain ⟨a1, a2⟩ := quad_discrete (P := P) (h3 T) hD hβ (by positivity)
    (e3.trans_le (by linarith)) H hh hl hlT
  exact ⟨a1, a2.trans (e3.trans_le (by linarith))⟩

/-- **Theorem 1 for several folds, analytic sectorial densities.** Let `Γ` be analytic sectorial and
    positive on the real axis. The correlator of the continuous bath exists, and with at most
    `K [log(2 + β) + log log(W/δ)] log(W/δ)` quadrature nodes in the lower half plane,
    `W = 4m(P + 1)(T + β) ≥ 1`, the correlator of the impurity with `2m` damped modes per node equals
    it up to `δ < 1/2`. `K` depends only on `Γ`, not on the number `P + 1` of folds. -/
theorem theorem_one_folds_analytic (G : IsAnalyticSectorial Γ S σ h₁ C c₁)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) : ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * (T + β) →
      ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧ (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (h₀ : IOp m) (l : List (FStep m P)), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) → (l.map fun s => s.t).sum ≤ T →
          ∃ c, IsCorrF Γ β T h₀ l c ∧ auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ‖auxCorrF (ruleFam Γ q) β h₀ l - c‖ ≤ δ := by
  obtain ⟨K, hK, hr⟩ := analytic_rules G
  refine ⟨K, hK, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := hr β _ δ hβ hW hδ hδ2
  obtain ⟨e1, -, e2⟩ := eps_ok hW hδ hδ2
  refine ⟨q, h1, h2, fun h₀ l H hh hl hlT => ?_⟩
  have hi := analytic_int G
  obtain ⟨c, hc⟩ := exists_corrF hi hp hβ H hh hl hlT
  obtain ⟨a1, a2⟩ := quad_folds hi hp hβ (h3 T) e1.le (e2.trans_lt (by linarith)) H hh hl hlT hc
  exact ⟨c, hc, a1, a2.trans (e2.trans_le (by linarith))⟩

end ImpurityComplexity.Folds
