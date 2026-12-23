import ImpurityComplexity.ModesDense
import ImpurityComplexity.ModesBits
import ImpurityComplexity.ThermalZeroBetaTheorem

/-!
# Theorem 1 with rounding and the cost in the number of modes for every `β ≥ 0`

`prop_modes_of_nonneg` and `prop_modes_discrete_of_nonneg` are `prop_modes` and
`prop_modes_discrete` for `β ≥ 0`, for contours of positive length `2 (P + 1) T + β`.
`theorem_one_level_bits_of_nonneg` and `theorem_one_level_bits_analytic_of_nonneg` are
`theorem_one_level_bits` and `theorem_one_level_bits_analytic` for `β ≥ 0`, with
`2 (P + 1) T + β ≥ 1` as before. At infinite temperature the thermal factor is `1/2`, the mean of
the factors `g_0` and `g_1` at `β = 1`, so a rule for `β = 1` serves (`IsQuad.zero`).
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Exchange Sectorial MeasureTheory Arith Set
open AnalyticSectorial (IsAnalyticSectorial)
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

/-! ## Cost in the number of modes -/

/-- **Proposition `prop:modes` for `β ≥ 0`**, with dense Hamiltonians: `prop_modes`, including
    infinite temperature. -/
theorem prop_modes_of_nonneg : ∃ K : ℕ, ∀ (m P M : ℕ) (T L δ Q B ℓ : ℝ), 0 ≤ T → 1 ≤ L → 0 < δ →
    δ < 1 / 2 → 1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → 0 ≤ ℓ → ∀ (Ω : Type u) (β : Ω → ℝ)
      (Γ : Ω → ℂ → Matrix (Fin m) (Fin m) ℂ) (z : Ω → Fin M → ℂ)
      (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)),
      ModeData₀ P T L δ Q β Γ z W → DriveAdmissible T B ℓ h₀ l →
        ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
          LevelBits (modeInputs β z W h₀ l N) {out} k b (δ / 2) ∧
          (∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          (k : ℝ) ≤ 2 ^ m * 4 ^ ((P + 1) * (m * (M + 1))) *
            ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (b : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (N : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          ∀ ω, ∃ c, IsDrivenCorrF (Γ ω) (β ω) T (h₀ ω) (l.map fun g => g ω) c ∧
            ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K, hK⟩ := prop_modes_sparse.{u}
  refine ⟨K, fun m P M T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ Ω β Γ z W h₀ l A H => ?_⟩
  have h := hK m P M (2 ^ m) T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ Nat.one_le_two_pow Ω β Γ z W h₀
    l A H (.dense h₀ l)
  push_cast at h
  exact h

/-- **Proposition `prop:modes` for discrete baths and `β ≥ 0`.** -/
theorem prop_modes_discrete_of_nonneg : ∃ K : ℕ, ∀ (m P M : ℕ) (T L δ Q B ℓ : ℝ), 0 ≤ T → 1 ≤ L →
    0 < δ → δ < 1 / 2 → 1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → 0 ≤ ℓ → ∀ (Ω : Type u) (β : Ω → ℝ)
      (Lb : Ω → ℕ)
      (D : ∀ ω, DiscreteModel m (Lb ω)) (z : Ω → Fin M → ℂ)
      (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)),
      DiscreteData₀ P T L δ Q β D z W → DriveAdmissible T B ℓ h₀ l →
        ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
          LevelBits (modeInputs β z W h₀ l N) {out} k b (δ / 2) ∧
          (∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          (k : ℝ) ≤ 2 ^ m * 4 ^ ((P + 1) * (m * (M + 1))) *
            ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (b : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (N : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          ∀ ω, ∃ U, Props (D ω) (l.map fun g => g ω) U ∧
            ‖out ω - corrD (D ω) (β ω) (h₀ ω) (l.map fun g => g ω) U‖ ≤ δ / 2 := by
  obtain ⟨K, hK⟩ := prop_modes_sparse_discrete.{u}
  refine ⟨K, fun m P M T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ Ω β Lb D z W h₀ l A H => ?_⟩
  have h := hK m P M (2 ^ m) T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ Nat.one_le_two_pow Ω β Lb D z W h₀
    l A H (.dense h₀ l)
  push_cast at h
  exact h

/-! ## Quadrature rules at infinite temperature -/

section rules
variable {m : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a h₁ c₁ : ℝ}

/-- **A rule for `β = 1` serves for `β = 0`**, if no node is a pole of the Fermi function. -/
lemma IsQuad.zero {T ε : ℝ} {q : List (ℂ × ℂ)} (hi : Integrable fun x : ℝ => Γ x)
    (hq : ∀ p ∈ q, 1 + Complex.exp ((1 : ℝ) * p.1) ≠ 0) (h : IsQuad Γ 1 T ε q) :
    IsQuad Γ 0 T ε q := by
  intro s u hs hsT hu hu0
  obtain rfl : u = 0 := le_antisymm hu0 hu
  have hg : ∀ z : ℂ, 1 + Complex.exp ((1 : ℝ) * z) ≠ 0 →
      gu 0 0 z = (1 / 2 : ℂ) * (gu 1 0 z + gu 1 1 z) := fun z hz => by
    rw [gu_compl hz, gu_zero]; ring
  have hint : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Integrable fun x : ℝ =>
      (gu 1 u x * Complex.exp (-Complex.I * x * s)) • Γ x := fun u h0 h1 =>
    integrable_FF hi (s := s) h0 h1
  have e1 : KΓ Γ 0 s 0 = (1 / 2 : ℂ) • (KΓ Γ 1 s 0 + KΓ Γ 1 s 1) := by
    rw [KΓ, KΓ, KΓ, ← integral_add (hint 0 le_rfl zero_le_one) (hint 1 zero_le_one le_rfl),
      ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx : 1 + Complex.exp ((1 : ℝ) * (x : ℂ)) ≠ 0 :=
      AnalyticSectorial.one_add_exp_ne' zero_le_one (.inl (by simp))
    show (gu 0 0 x * _) • Γ x = (1 / 2 : ℂ) • ((gu 1 0 x * _) • Γ x + (gu 1 1 x * _) • Γ x)
    rw [hg _ hx, ← add_smul, smul_smul]; congr 1; ring
  have e2 : (ruleSum q fun z => (gu 0 0 z * Complex.exp (-Complex.I * z * s)) • Γ z) =
      (1 / 2 : ℂ) • ((ruleSum q fun z => (gu 1 0 z * Complex.exp (-Complex.I * z * s)) • Γ z) +
        ruleSum q fun z => (gu 1 1 z * Complex.exp (-Complex.I * z * s)) • Γ z) := by
    clear h
    induction q with
    | nil => simp [ruleSum]
    | cons p q ih =>
      have ih := ih fun p hp => hq p (List.mem_cons_of_mem _ hp)
      simp only [ruleSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, hg _ (hq p List.mem_cons_self)]
      module
  have h0 := h s 0 hs hsT le_rfl zero_le_one
  have h1 := h s 1 hs hsT zero_le_one le_rfl
  rw [e1, e2, ← smul_sub, norm_smul]
  have e3 : KΓ Γ 1 s 0 + KΓ Γ 1 s 1 -
      ((ruleSum q fun z => (gu 1 0 z * Complex.exp (-Complex.I * z * s)) • Γ z) +
        ruleSum q fun z => (gu 1 1 z * Complex.exp (-Complex.I * z * s)) • Γ z) =
      (KΓ Γ 1 s 0 - ruleSum q fun z => (gu 1 0 z * Complex.exp (-Complex.I * z * s)) • Γ z) +
        (KΓ Γ 1 s 1 - ruleSum q fun z => (gu 1 1 z * Complex.exp (-Complex.I * z * s)) • Γ z) := by
    abel
  rw [e3]
  have h2 := norm_add_le_of_le h0 h1
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h3]; linarith

lemma loglog_ge_of_nonneg' {β Y : ℝ} (hβ : 0 ≤ β) (hY : 2 ≤ Y) :
    1 / 4 ≤ Real.log (2 + β) + Real.log (Real.log Y) := by
  obtain ⟨h, -⟩ := log_facts hY
  rw [← Real.log_mul (by positivity) (by positivity)]
  have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  have h2 : Real.log (4 / 3) ≤ Real.log ((2 + β) * Real.log Y) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  norm_num at h1
  linarith

/-- A family of rules for `β > 0` gives one for `β ≥ 0`: at `β = 0` the rule for `β = 1`. -/
lemma rules_of_nonneg (hi : Integrable fun x : ℝ => Γ x) {G : ℝ → ℝ → ℝ} {K₁ c : ℝ} {k₁ : ℕ}
    (hK : 0 ≤ K₁) (hc : 1 ≤ c) (hG0 : ∀ β Y, 0 < β → 2 ≤ Y → 0 ≤ G β Y)
    (hG : ∀ Y, 2 ≤ Y → G 1 Y ≤ c * G 0 Y)
    (hr : ∀ β W δ : ℝ, 0 < β → β ≤ W → 1 ≤ W → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ K₁ * G β (W / δ) ∧ (q.length : ℝ) ≤ (W / δ) ^ k₁ ∧
      (∀ p ∈ q, p.1.im < 0 ∧ ‖p.1‖ ≤ (W / δ) ^ k₁ ∧ ‖p.2‖ * ‖Γ p.1‖ ≤ (W / δ) ^ k₁ ∧
        (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2)) ∧
      ∀ T, IsQuad Γ β T (δ / (32 * W ^ 2)) q) :
    ∀ β W δ : ℝ, 0 ≤ β → β ≤ W → 1 ≤ W → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ (c * K₁) * G β (W / δ) ∧ (q.length : ℝ) ≤ (W / δ) ^ k₁ ∧
      (∀ p ∈ q, p.1.im < 0 ∧ ‖p.1‖ ≤ (W / δ) ^ k₁ ∧ ‖p.2‖ * ‖Γ p.1‖ ≤ (W / δ) ^ k₁ ∧
        (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2)) ∧
      ∀ T, IsQuad Γ β T (δ / (32 * W ^ 2)) q := by
  intro β W δ hβ hβW hW hδ hδ2
  have hY : 2 ≤ W / δ := by rw [le_div_iff₀ hδ]; linarith
  rcases hβ.eq_or_lt with rfl | hβ
  · obtain ⟨q, a1, a2, a3, a4⟩ := hr 1 W δ one_pos hW hW hδ hδ2
    refine ⟨q, a1.trans ?_, a2, fun p hp => ⟨(a3 p hp).1, (a3 p hp).2.1, (a3 p hp).2.2.1,
      .inr (by rw [zero_mul]; positivity)⟩, fun T => (a4 T).zero hi fun p hp =>
        AnalyticSectorial.one_add_exp_ne' zero_le_one (a3 p hp).2.2.2⟩
    calc K₁ * G 1 (W / δ) ≤ K₁ * (c * G 0 (W / δ)) := mul_le_mul_of_nonneg_left (hG _ hY) hK
      _ = _ := by ring
  · obtain ⟨q, a1, a2, a3, a4⟩ := hr β W δ hβ hβW hW hδ hδ2
    refine ⟨q, a1.trans ?_, a2, a3, a4⟩
    have := mul_nonneg hK (hG0 β _ hβ hY)
    calc K₁ * G β (W / δ) ≤ c * (K₁ * G β (W / δ)) := le_mul_of_one_le_left this hc
      _ = _ := by ring

/-- Rules for sectorial densities, `β ≥ 0`. -/
lemma sectorial_rules_poly_of_nonneg (G : IsSectorial Γ S σ C r a) : ∃ (K₁ : ℝ) (k₁ : ℕ),
    0 ≤ K₁ ∧ ∀ β W δ : ℝ, 0 ≤ β → β ≤ W → 1 ≤ W → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ K₁ * Real.log (W / δ) ^ 2 ∧ (q.length : ℝ) ≤ (W / δ) ^ k₁ ∧
      (∀ p ∈ q, p.1.im < 0 ∧ ‖p.1‖ ≤ (W / δ) ^ k₁ ∧ ‖p.2‖ * ‖Γ p.1‖ ≤ (W / δ) ^ k₁ ∧
        (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2)) ∧
      ∀ T, IsQuad Γ β T (δ / (32 * W ^ 2)) q := by
  obtain ⟨K₁, k₁, hK₁, hr⟩ := sectorial_rules_poly G
  exact ⟨1 * K₁, k₁, by positivity, rules_of_nonneg (sectorial_int G)
    (G := fun _ Y => Real.log Y ^ 2) hK₁ le_rfl (fun _ _ _ _ => sq_nonneg _)
      (fun Y _ => (one_mul _).ge) hr⟩

/-- Rules for analytic sectorial densities, `β ≥ 0`. -/
lemma analytic_rules_poly_of_nonneg (G : IsAnalyticSectorial Γ S σ h₁ C c₁) :
    ∃ (K₁ : ℝ) (k₁ : ℕ), 0 ≤ K₁ ∧
    ∀ β W δ : ℝ, 0 ≤ β → β ≤ W → 1 ≤ W → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ K₁ * ((Real.log (2 + β) + Real.log (Real.log (W / δ))) *
        Real.log (W / δ)) ∧ (q.length : ℝ) ≤ (W / δ) ^ k₁ ∧
      (∀ p ∈ q, p.1.im < 0 ∧ ‖p.1‖ ≤ (W / δ) ^ k₁ ∧ ‖p.2‖ * ‖Γ p.1‖ ≤ (W / δ) ^ k₁ ∧
        (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2)) ∧
      ∀ T, IsQuad Γ β T (δ / (32 * W ^ 2)) q := by
  obtain ⟨K₁, k₁, hK₁, hr⟩ := analytic_rules_poly G
  refine ⟨3 * K₁, k₁, by positivity, rules_of_nonneg (analytic_int G)
    (G := fun β Y => (Real.log (2 + β) + Real.log (Real.log Y)) * Real.log Y) hK₁ (by norm_num)
      (fun β Y hβ hY => ?_) (fun Y hY => ?_) hr⟩
  · obtain ⟨f1, -⟩ := log_facts hY
    have := loglog_ge_of_nonneg' hβ.le hY
    exact mul_nonneg (by linarith) (by linarith)
  · obtain ⟨f1, -⟩ := log_facts hY
    have h2 : 1 / 4 ≤ Real.log (2 + 0) + Real.log (Real.log Y) := loglog_ge_of_nonneg' le_rfl hY
    have h3 : Real.log (2 + 1) ≤ Real.log (2 + 0) + 1 / 2 := by
      have e : (2 + 1 : ℝ) = (2 + 0) * (3 / 2) := by norm_num
      rw [e, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
    have h4 : Real.log (2 + 1) + Real.log (Real.log Y) ≤
        3 * (Real.log (2 + 0) + Real.log (Real.log Y)) := by
      generalize Real.log (2 + 0) = a at h2 h3 ⊢
      generalize Real.log (2 + 1) = b at h3 ⊢
      linarith
    calc (Real.log (2 + 1) + Real.log (Real.log Y)) * Real.log Y ≤
          (3 * (Real.log (2 + 0) + Real.log (Real.log Y))) * Real.log Y :=
          mul_le_mul_of_nonneg_right h4 (by linarith)
      _ = _ := by ring

end rules

/-! ## Theorem 1 -/

variable {m P : ℕ} {Ω : Type u}

/-- **`bits_of_rules` for `β ≥ 0`**: Theorem 1 with rounding from quadrature rules. -/
theorem bits_of_rules_of_nonneg {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hm : 0 < m)
    (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef) {G : ℝ → ℝ → ℝ}
    (hG : ∀ β Y, 0 ≤ β → 2 ≤ Y → 1 ≤ 8 * G β Y ∧ Real.log Y ≤ 4 * G β Y) {K₁ : ℝ} {k₁ : ℕ}
    (hr : ∀ β W δ : ℝ, 0 ≤ β → β ≤ W → 1 ≤ W → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ K₁ * G β (W / δ) ∧ (q.length : ℝ) ≤ (W / δ) ^ k₁ ∧
      (∀ p ∈ q, p.1.im < 0 ∧ ‖p.1‖ ≤ (W / δ) ^ k₁ ∧ ‖p.2‖ * ‖Γ p.1‖ ≤ (W / δ) ^ k₁ ∧
        (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2)) ∧
      ∀ T, IsQuad Γ β T (δ / (32 * W ^ 2)) q) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 ≤ β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 2 * (P + 1) * T + β → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K₁ * G β (m * (2 * (P + 1) * T + β) / δ) ∧ (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
            LevelBits (ruleInputs Γ q β h₀ l N) {out} k b (δ / 2) ∧
            (∀ x ∈ ruleInputs Γ q β h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * G β (m * (2 * (P + 1) * T + β) / δ)) *
              ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            (b : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            (N : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧
              ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K₀, hK₀⟩ := prop_modes_of_nonneg.{u}
  obtain ⟨j, hj⟩ := exists_pow_ge (3 + ∫ x : ℝ, ‖Γ x‖)
  have hI : 0 ≤ ∫ x : ℝ, ‖Γ x‖ := integral_nonneg fun _ => norm_nonneg _
  set k₂ := j + k₁ with hk₂
  set K : ℕ := 8 * m + 2 * m * (⌈K₁⌉₊ + 8) + 8 * K₀ + 4 * (k₂ + 2) * K₀ with hK
  refine ⟨K, fun P β T δ hβ hT hδ hδ2 hL => ?_⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = 2 * ((P : ℝ) + 1) * T + β := ⟨_, rfl⟩
  rw [← hLdef] at hL ⊢
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hβL : β ≤ L := by rw [hLdef]; have : 0 ≤ 2 * ((P : ℝ) + 1) * T := by positivity
                         linarith
  have hW : 1 ≤ m * L := one_le_mul_of_one_le_of_one_le hm1 hL
  obtain ⟨q, q1, q2, q3, q4⟩ := hr β (m * L) δ hβ
    (hβL.trans (le_mul_of_one_le_left (by linarith) hm1)) hW hδ hδ2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = m * L / δ := ⟨_, rfl⟩
  rw [← hY] at q1 q2 q3 ⊢
  have hY2 : 2 ≤ Y := by rw [hY, le_div_iff₀ hδ]; linarith
  have hY1 : 1 ≤ Y := by linarith
  obtain ⟨g1, g2⟩ := hG β Y hβ hY2
  refine ⟨q, q1, fun p hp => (q3 p hp).1, fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  have p1 : Y ^ k₁ ≤ Y ^ k₂ := pow_le_pow_right₀ hY1 (by omega)
  have p2 : 3 + ∫ x : ℝ, ‖Γ x‖ ≤ Y ^ k₂ := (hj Y hY2).trans (pow_le_pow_right₀ hY1 (by omega))
  have hgu : ∀ p ∈ q, ‖gu β 0 p.1‖ ≤ 2 ∧ 1 + Complex.exp (β * p.1) ≠ 0 := fun p hp =>
    ⟨AnalyticSectorial.norm_gu_le' le_rfl hβ (q3 p hp).2.2.2,
      AnalyticSectorial.one_add_exp_ne' hβ (q3 p hp).2.2.2⟩
  have A : ModeData₀ (Ω := Ω) P T L δ (Y ^ k₂) (fun _ => β) (fun _ => Γ)
      (fun _ (i : Fin q.length) => (q.get i).1) fun _ i => (q.get i).2 • Γ (q.get i).1 :=
    { β_nonneg := fun _ => hβ
      len := fun _ => hLdef.symm.le
      len_pos := fun _ => by rw [← hLdef]; linarith
      int := fun _ => hi
      pos := fun _ => hp
      mass := fun _ => by linarith
      quad := fun _ => by
        have e : δ / (32 * (m : ℝ) ^ 2 * (2 * (P + 1) * T + β) ^ 2) = δ / (32 * (m * L) ^ 2) := by
          rw [← hLdef]; congr 1; ring
        rw [e]; exact (q4 T).node
      node_le := fun _ i => ((q3 _ (node_mem i)).2.1).trans p1
      weight_le := fun _ i => by
        rw [norm_smul]; exact ((q3 _ (node_mem i)).2.2.1).trans p1
      fermi_le := fun _ i => (hgu _ (node_mem i)).1.trans (by linarith)
      no_pole := fun _ i => (hgu _ (node_mem i)).2 }
  obtain ⟨N, out, k, b, r1, r2, r3, r4, r5, r6⟩ := hK₀ m P q.length T L δ (Y ^ k₂) B ℓ hT hL hδ hδ2
    (one_le_pow₀ hY1) (q2.trans p1) hB hℓ Ω _ _ _ _ h₀ l A H
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) := ⟨_, rfl⟩
  have hn : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hZ1 : 1 ≤ Z := by
    rw [hZ]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
      (by linarith)) (by linarith)
  have hP1 : (1 : ℝ) ≤ P + 1 := by linarith
  have hX : ((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Y ^ k₂ / δ ≤
      Z * (P + 1) * Y ^ (k₂ + 2) := by
    have e : ((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Y ^ k₂ / δ =
        Z * (P + 1) * (((m : ℝ) + 1) * L / δ * Y ^ k₂) := by rw [hZ]; ring
    have h1 : ((m : ℝ) + 1) * L / δ ≤ Y ^ 2 := by
      have h2 : ((m : ℝ) + 1) * L / δ ≤ 2 * Y := by
        rw [hY, mul_div_assoc', div_le_div_iff_of_pos_right hδ]; nlinarith
      nlinarith
    have h3 : Y ^ (k₂ + 2) = Y ^ 2 * Y ^ k₂ := by rw [pow_add, mul_comm]
    rw [e, h3]
    gcongr
  have hX0 : 0 ≤ ((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Y ^ k₂ / δ := by
    have : 0 ≤ L := by linarith
    positivity
  have hXK : (((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Y ^ k₂ / δ) ^ K₀ ≤
      Z ^ K₀ * ((P + 1) ^ K₀ * Y ^ ((k₂ + 2) * K₀)) := by
    refine (pow_le_pow_left₀ hX0 hX K₀).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, ← pow_mul, mul_assoc]
  have hK0K : K₀ ≤ K ∧ (k₂ + 2) * K₀ ≤ K := by
    constructor
    · omega
    · rw [hK]
      have : (k₂ + 2) * K₀ ≤ 4 * (k₂ + 2) * K₀ := by nlinarith [Nat.zero_le ((k₂ + 2) * K₀)]
      omega
  have hpoly : (((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Y ^ k₂ / δ) ^
      K₀ ≤ ((P + 1) * Y * Z) ^ K := by
    refine hXK.trans ?_
    rw [mul_pow, mul_pow]
    have a1 := pow_le_pow_right₀ hZ1 hK0K.1
    have a2 := pow_le_pow_right₀ hP1 hK0K.1
    have a3 := pow_le_pow_right₀ hY1 hK0K.2
    calc Z ^ K₀ * ((P + 1) ^ K₀ * Y ^ ((k₂ + 2) * K₀)) ≤ Z ^ K * ((P + 1) ^ K * Y ^ K) := by gcongr
      _ = _ := by ring
  refine ⟨N, out, k, b, r1, r2, r3.trans ?_, ?_, ?_, r6⟩
  · -- the count
    rw [← hZ]
    exact count_exp hP1 hY1 hZ1 g1 g2 q1 (pow_nonneg hX0 _) hXK
  · rw [← hZ]; exact r4.trans hpoly
  · rw [← hZ]; exact r5.trans hpoly

/-- **Theorem 1 with rounding, sectorial densities and Lipschitz drives, `β ≥ 0`.** Let `Γ` be
    sectorial and positive on the real axis, `m > 0`, `L = 2 (P + 1) T + β ≥ 1` the length of the
    contour and `Y = m L/δ`. With a constant `K` that depends only on `Γ`, one rule with `K log² Y`
    nodes in the lower half plane serves all driven legs on `P + 1` folds with total time at most
    `T`: for `n` legs with Hamiltonians of norm at most `B` and Lipschitz constant `ℓ`, one program
    computes the correlators of the continuous bath up to `δ/2` from the `ruleInputs` in at most
    `exp(K (P + 1) log² Y) ((n + 1)(1 + B)(1 + ℓ))^K` steps. Every run rounded to `2^{-b}` stays
    within `δ/2` of the exact run (`LevelBits`), with `b ≤ ((P + 1) Y (n + 1)(1 + B)(1 + ℓ))^K` bits
    after the point and values of modulus at most `2^b`. -/
theorem theorem_one_level_bits_of_nonneg {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ}
    {σ C r a : ℝ}
    (hm : 0 < m) (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 ≤ β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 2 * (P + 1) * T + β → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (m * (2 * (P + 1) * T + β) / δ) ^ 2 ∧
        (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
            LevelBits (ruleInputs Γ q β h₀ l N) {out} k b (δ / 2) ∧
            (∀ x ∈ ruleInputs Γ q β h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * Real.log (m * (2 * (P + 1) * T + β) / δ) ^ 2) *
              ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            (b : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            (N : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧
              ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K₁, k₁, hK₁, hr⟩ := sectorial_rules_poly_of_nonneg G
  obtain ⟨K, hK⟩ := bits_of_rules_of_nonneg.{u} hm (sectorial_int G) hp
    (G := fun _ Y => Real.log Y ^ 2) (fun β Y _ hY => by
      obtain ⟨f1, -⟩ := log_facts hY
      constructor <;> nlinarith) hr
  refine ⟨max K ⌈K₁⌉₊, fun P β T δ hβ hT hδ hδ2 hL => ?_⟩
  obtain ⟨q, q1, q2, q3⟩ := hK P β T δ hβ hT hδ hδ2 hL
  have hKK : (K : ℝ) ≤ (max K ⌈K₁⌉₊ : ℕ) := by exact_mod_cast le_max_left _ _
  have hK1 : K₁ ≤ (max K ⌈K₁⌉₊ : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨q, q1.trans (by gcongr), q2, fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  obtain ⟨N, out, k, b, r1, r2, r3, r4, r5, r6⟩ := q3 Ω B ℓ h₀ l hB hℓ H
  have hn : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hZ1 : 1 ≤ ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith)
  have hY1 : 1 ≤ m * (2 * (P + 1) * T + β) / δ := by
    rw [le_div_iff₀ hδ]
    have := one_le_mul_of_one_le_of_one_le hm1 hL
    linarith
  have hX1 : 1 ≤ (P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
      ((l.length + 1) * (1 + B) * (1 + ℓ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hY1) hZ1
  refine ⟨N, out, k, b, r1, r2, r3.trans ?_, r4.trans (pow_le_pow_right₀ hX1 (le_max_left _ _)),
    r5.trans (pow_le_pow_right₀ hX1 (le_max_left _ _)), r6⟩
  have := pow_le_pow_right₀ hZ1 (le_max_left K ⌈K₁⌉₊)
  gcongr

/-- **Theorem 1 with rounding, analytic sectorial densities and Lipschitz drives, `β ≥ 0`.** As
    `theorem_one_level_bits_of_nonneg`, with `K [log(2 + β) + log log Y] log Y` nodes and at most
    `Y^(K (P + 1) [log(2 + β) + log log Y]) ((n + 1)(1 + B)(1 + ℓ))^K` steps. -/
theorem theorem_one_level_bits_analytic_of_nonneg {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ}
    {σ h₁ C c₁ : ℝ} (hm : 0 < m) (G : IsAnalyticSectorial Γ S σ h₁ C c₁)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 ≤ β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 2 * (P + 1) * T + β → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * (Real.log (2 + β) +
          Real.log (Real.log (m * (2 * (P + 1) * T + β) / δ))) *
            Real.log (m * (2 * (P + 1) * T + β) / δ) ∧ (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
            LevelBits (ruleInputs Γ q β h₀ l N) {out} k b (δ / 2) ∧
            (∀ x ∈ ruleInputs Γ q β h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            (k : ℝ) ≤ (m * (2 * (P + 1) * T + β) / δ) ^ ((K : ℝ) * (P + 1) * (Real.log (2 + β) +
              Real.log (Real.log (m * (2 * (P + 1) * T + β) / δ)))) *
                ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            (b : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            (N : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧
              ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K₁, k₁, hK₁, hr⟩ := analytic_rules_poly_of_nonneg G
  have hG : ∀ β Y : ℝ, 0 ≤ β → 2 ≤ Y →
      1 ≤ 8 * ((Real.log (2 + β) + Real.log (Real.log Y)) * Real.log Y) ∧
        Real.log Y ≤ 4 * ((Real.log (2 + β) + Real.log (Real.log Y)) * Real.log Y) := by
    intro β Y hβ hY
    obtain ⟨f1, -⟩ := log_facts hY
    have f2 := loglog_ge_of_nonneg' hβ hY
    constructor <;> nlinarith
  obtain ⟨K, hK⟩ := bits_of_rules_of_nonneg.{u} hm (analytic_int G) hp hG hr
  refine ⟨max K ⌈K₁⌉₊, fun P β T δ hβ hT hδ hδ2 hL => ?_⟩
  obtain ⟨q, q1, q2, q3⟩ := hK P β T δ hβ hT hδ hδ2 hL
  have hKK : (K : ℝ) ≤ (max K ⌈K₁⌉₊ : ℕ) := by exact_mod_cast le_max_left _ _
  have hK1 : K₁ ≤ (max K ⌈K₁⌉₊ : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hY2 : 2 ≤ m * (2 * (P + 1) * T + β) / δ := by
    rw [le_div_iff₀ hδ]
    have := one_le_mul_of_one_le_of_one_le hm1 hL
    linarith
  obtain ⟨g1, -⟩ := hG β _ hβ hY2
  refine ⟨q, q1.trans ?_, q2, fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  · rw [mul_assoc ((max K ⌈K₁⌉₊ : ℕ) : ℝ)]
    exact mul_le_mul_of_nonneg_right hK1 (by linarith)
  obtain ⟨N, out, k, b, r1, r2, r3, r4, r5, r6⟩ := q3 Ω B ℓ h₀ l hB hℓ H
  have hn : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hZ1 : 1 ≤ ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith)
  have hX1 : 1 ≤ (P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
      ((l.length + 1) * (1 + B) * (1 + ℓ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      hZ1
  refine ⟨N, out, k, b, r1, r2, r3.trans ?_, r4.trans (pow_le_pow_right₀ hX1 (le_max_left _ _)),
    r5.trans (pow_le_pow_right₀ hX1 (le_max_left _ _)), r6⟩
  have h1 := pow_le_pow_right₀ hZ1 (le_max_left K ⌈K₁⌉₊)
  rw [Real.rpow_def_of_pos (by linarith)]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) h1 (by positivity) (Real.exp_pos _).le
  set g := (Real.log (2 + β) + Real.log (Real.log (m * (2 * (P + 1) * T + β) / δ))) *
    Real.log (m * (2 * (P + 1) * T + β) / δ)
  have hg0 : 0 ≤ g := by linarith
  calc (K : ℝ) * (P + 1) * g ≤ (max K ⌈K₁⌉₊ : ℕ) * (P + 1) * g := by gcongr
    _ = _ := by simp only [g]; ring

end ImpurityComplexity.Folds
