import ImpurityComplexity.QuenchSize

/-!
# Theorem 3: quench into a gapped continuous bath

`theorem_three`: for a sectorial density `Γ ≥ 0` in the band `Δ ≤ |ω| ≤ E` the correlator
`C(t, t')` after a quench exists, and an explicit matrix model whose dimension is a power of
`(2+T)/δ` gives it to error `δ` for all `0 ≤ t' ≤ t ≤ T`, all impurity Hamiltonians, all initial
states of the impurity and all pairs of operators.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Thermofield Exchange DiscreteModel Sectorial MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {m : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- Basis of the small model: states of the impurity, two counters below `k`, and the occupied
    auxiliary modes. -/
abbrev SmallIx (m : ℕ) (q : List (ℂ × ℂ)) (k : ℕ) :=
  Sec (· = 0) (Finset (Fin m)) (Lex (Fin q.length × Fin m)) k

noncomputable instance (q : List (ℂ × ℂ)) (k : ℕ) : DecidableEq (SmallIx m q k) := inferInstance

/-- Generator of the small model. -/
noncomputable def smallGen (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (k : ℕ) (h : IOp m) :
    Matrix (SmallIx m q k) (SmallIx m q k) ℂ :=
  secGen (· = 0) (ruleQ Γ q) (parity (Fin m)) k h (chO m) true

lemma norm_smallGen_le {q : List (ℂ × ℂ)} {k : ℕ} {h : IOp m} {R : ℝ} (hR : ∀ p ∈ q, ‖p.1‖ ≤ R) :
    ‖smallGen Γ q k h‖ ≤ 2 * ‖h‖ + (q.length * m : ℕ) *
      (2 * R + 4 * (m + m : ℕ) * (1 + mass Γ q)) := by
  have h1 := norm_secGen_le (K := k) (h := h) (R := (· = 0)) (ruleQ Γ q) (par_parity m) chO_le
    (ruleQ_w_le hR) ruleQ_a_le ruleQ_b_le true
  have h2 : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [h2] at h1; exact h1

lemma card_small_le (q : List (ℂ × ℂ)) (k : ℕ) : Fintype.card (SmallIx m q k) ≤
    Fintype.card (Finset (Fin m)) ^ 2 * k ^ 2 * (q.length * m + 1) ^ (2 * k) := by
  have h1 := card_sec_le (· = 0) (Finset (Fin m)) (Lex (Fin q.length × Fin m)) k
  have h2 : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rwa [h2] at h1

/-- The sum of the errors over the parities of the two operators. -/
lemma sum_parts {f g : Bool → Bool → ℂ} {κ : ℝ} (h : ∀ o o', ‖f o o' - g o o'‖ ≤ κ) :
    ‖∑ o, ∑ o', f o o' - ∑ o, ∑ o', g o o'‖ ≤ 4 * κ := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun o _ => norm_sum_le_of_le _ fun o' _ => h o o').trans_eq ?_
  simp; ring

/-- **Error of the small model** for a rule with the error `epsQ` and the cutoff of `quench_cutoff`. -/
theorem small_error {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ T δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) {q : List (ℂ × ℂ)}
    (hq : ∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤
      epsQ (m + m : ℕ) T δ) {k : ℕ} (hk0 : 0 < k)
    (hk : quenchConst Δ E Λ (vΓ Γ) * (ellQ (vΓ Γ) T (δ / 4) / Real.log (ellQ (vΓ Γ) T (δ / 4))) ≤ k)
    {h : IOp m} (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef)
    (h2 : ((Λ : ℂ) • 1 - h).PosSemidef) {σ A B : IOp m} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {t t' : ℝ} (ht : 0 ≤ t') (htt : t' ≤ t) (htT : t ≤ T) :
    ∃ c, IsQuench Γ Δ E h σ A B t t' c ∧
      ‖auxQuench Γ q k h hh σ A B (sub_nonneg.mpr htt) ht - c‖ ≤ δ := by
  obtain ⟨c, hc⟩ := exists_quench G hp h0 hΔ hE hh h1 h2 hσ hσ1 hA hB ht htt
  refine ⟨c, hc, ?_⟩
  have hT : 0 ≤ T := ht.trans (htt.trans htT)
  have hε0 := epsQ_pos (n := ((m + m : ℕ) : ℝ)) (T := T) hδ
  obtain ⟨ε₁, hε₁, hc1⟩ := hc (δ / 2) (by positivity)
  have hY0 : 0 < 1 + T + 1 / Δ := by positivity
  obtain ⟨L, D, rfl, hD⟩ := exists_approx (integrable_sectorial G) hp h0 hΔ hE
    (lt_min (lt_min one_pos hε₁) (div_pos hε0 hY0)) h
  have hB' := bounds_of hD ((min_le_left _ _).trans (min_le_left _ _)) hΔ hE h1 h2
  have hc2 := hc1 L D rfl (hD.mono ((min_le_left _ _).trans (min_le_right _ _)))
  have hc' : Close0 (qFam (fun p => |D.ε p|) (amp1 D)) (ruleQ Γ q) T (2 * epsQ (m + m : ℕ) T δ) := by
    have h3 := quench_close hq (hD.mono (min_le_right _ _)) hΔ one_pos le_rfl
      (fun _ : Fin (m + m) => Mult.one (Δ := Δ) (E := E) le_rfl) (ch := chan m) T
    have e : (1 : ℝ) ^ 2 * epsQ (m + m : ℕ) T δ + Cq 1 0 Δ T *
        (epsQ (m + m : ℕ) T δ / (1 + T + 1 / Δ)) = 2 * epsQ (m + m : ℕ) T δ := by
      rw [Cq]; field_simp; ring
    rw [e] at h3; exact h3
  have key : ∀ o o', ‖qsec (· = 0) (ruleQ Γ q) (σ ⊗ₖ zeroK k)
      (twoS D.Himp hh A B o o' (sub_nonneg.mpr htt) ht) -
      quenchCorr D σ (part A o) (part B o') t t'‖ ≤ δ / 8 := by
    intro o o'
    have h3 := aux_error hB' hh hσ hσ1 hA hB o o' (sub_nonneg.mpr htt) ht (T := T) (by linarith)
      (by positivity) hc' (δ := δ / 4) (by positivity) (by linarith) hk0 hk
    rw [show t' + (t - t') = t by ring] at h3
    have h4 := exp_small (n := ((m + m : ℕ) : ℝ)) (T := T) hε0.le (κ := δ / 4) (by linarith)
      (epsQ_mul hδ)
    refine h3.trans ?_
    linarith
  have h3 := sum_parts key
  rw [← quenchCorr_parts] at h3
  calc _ ≤ 4 * (δ / 8) + δ / 2 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 hc2)
    _ = δ := by ring

/-- **Theorem 3.** Let `Γ ≥ 0` be sectorial and zero outside the band `Δ ≤ |ω| ≤ E`, `Δ > 0`. There is
    a constant `K` such that for all `T ≥ 0` and `δ < 1/2` a quadrature rule `q` of the bath and a
    cutoff `k` give a matrix model of dimension at most `((2+T)/δ)^K`, with a generator of norm at
    most `((2+T)/δ)^K`, whose correlators `auxQuench` have error at most `δ`, for every impurity
    Hamiltonian `0 ≤ h ≤ Λ`, every density matrix `σ`, all `‖A‖, ‖B‖ ≤ 1` and `0 ≤ t' ≤ t ≤ T`. -/
theorem theorem_three {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T δ : ℝ, 0 ≤ T → 0 < δ → δ < 1 / 2 → ∃ (q : List (ℂ × ℂ)) (k : ℕ),
      GoodNodes S s (((2 + T) / δ) ^ K) q ∧
      (q.length : ℝ) ≤ K * Real.log ((2 + T) / δ) ^ 2 ∧
      (Fintype.card (SmallIx m q k) : ℝ) ≤ ((2 + T) / δ) ^ K ∧
      ∀ (h : IOp m) (hh : HasPar (parity (Fin m)) h false), h.PosSemidef →
        ((Λ : ℂ) • 1 - h).PosSemidef →
        ‖smallGen Γ q k h‖ ≤ ((2 + T) / δ) ^ K ∧
        ∀ σ A B : IOp m, σ.PosSemidef → σ.trace = 1 → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
          ∀ (t t' : ℝ) (ht : 0 ≤ t') (htt : t' ≤ t), t ≤ T →
            ∃ c, IsQuench Γ Δ E h σ A B t t' c ∧
              ‖auxQuench Γ q k h hh σ A B (sub_nonneg.mpr htt) ht - c‖ ≤ δ := by
  have hn0 : (0 : ℝ) ≤ ((m + m : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨K₀, hK₀, hrule⟩ := rule_size G hn0
  have hv1 : 1 ≤ vΓ Γ := one_le_vΓ
  have hb1 : 1 ≤ 5 + Real.log (4 * vΓ Γ) := by
    have := Real.log_nonneg (show 1 ≤ 4 * vΓ Γ by linarith); linarith
  have hC1 : 1 ≤ quenchConst Δ E Λ (vΓ Γ) := by
    have h1 : 1 ≤ (E / Δ) ^ 2 := one_le_pow₀ ((one_le_div hΔ).mpr hE)
    have h2 : 0 ≤ 2 * Real.exp 1 ^ 2 * (vΓ Γ / Δ) * (E / Δ) ^ 2 := by positivity
    have h3 : 0 ≤ 4 * (|Λ| / Δ) * (E / Δ) := by have := hΔ.trans_le hE; positivity
    rw [quenchConst]; linarith
  have ha₁ : 0 ≤ (m : ℝ) * K₀ := by positivity
  obtain ⟨K₁, hK₁, hcount⟩ := poly_count (Fintype.card (Finset (Fin m))) Fintype.card_pos ha₁ hC1 hb1
  obtain ⟨K₂, hK₂, hgen⟩ := gen_count hΛ ha₁ hK₀.le hK₀.le hn0
  refine ⟨K₁ + K₂ + K₀, by positivity, fun T δ hT hδ hδ2 => ?_⟩
  have hX : 0 < (2 + T) / δ := by positivity
  have hx1 := one_le_lx hT hδ hδ2
  have hpow : ∀ κ : ℝ, κ ≤ K₁ + K₂ + K₀ → Real.exp (κ * lx T δ) ≤ ((2 + T) / δ) ^ (K₁ + K₂ + K₀) := by
    intro κ hκ
    rw [Real.rpow_def_of_pos hX, mul_comm (Real.log _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (by linarith))
  obtain ⟨hl4, hl1, hlb⟩ := cut_size hv1 hT hδ hδ2
  obtain ⟨q, hq2, hq3, hq1, hq4⟩ := hrule T δ hT hδ hδ2
  have hJ : ((q.length * m : ℕ) : ℝ) ≤ m * K₀ * lx T δ ^ 2 := by
    push_cast
    calc (q.length : ℝ) * m ≤ K₀ * lx T δ ^ 2 * m := by gcongr
      _ = _ := by ring
  have hlog := one_le_log_of hl4
  have hk0 : 0 < ⌈quenchConst Δ E Λ (vΓ Γ) *
      (ellQ (vΓ Γ) T (δ / 4) / Real.log (ellQ (vΓ Γ) T (δ / 4)))⌉₊ := Nat.ceil_pos.mpr (by positivity)
  refine ⟨q, ⌈quenchConst Δ E Λ (vΓ Γ) *
      (ellQ (vΓ Γ) T (δ / 4) / Real.log (ellQ (vΓ Γ) T (δ / 4)))⌉₊, fun p hp' => ⟨(hq2 p hp').1, (hq2 p hp').2.1, (hq2 p hp').2.2.trans
    (hpow _ (by linarith))⟩, ?_, ?_, fun h hh h1 h2 => ⟨?_, ?_⟩⟩
  · refine hq1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · refine le_trans ?_ ((hcount _ _ hx1 hl4 hl1 hlb _ hJ).trans (hpow _ (by linarith)))
    exact_mod_cast card_small_le q _
  · refine (norm_smallGen_le fun p hp' => (hq2 p hp').2.2).trans ?_
    refine le_trans ?_ ((hgen _ hx1).trans (hpow _ (by linarith)))
    have h3 := norm_of_psd h1 h2
    have h4 : 0 ≤ mass Γ q := by
      refine List.sum_nonneg ?_
      intro y hy; obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy; positivity
    have h5 : (0 : ℝ) ≤ Real.exp (K₀ * lx T δ) := (Real.exp_pos _).le
    gcongr
  · intro σ A B hσ hσ1 hA hB t t' ht htt htT
    exact small_error G hp h0 hΔ hE hδ hδ2 hq4 hk0 (Nat.le_ceil _) hh h1 h2 hσ hσ1 hA hB ht htt htT

end ImpurityComplexity.Quench
