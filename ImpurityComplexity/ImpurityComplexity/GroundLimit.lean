import ImpurityComplexity.GroundTheorem

/-!
# The ground-state correlator of a continuous bath

`IsGroundCorr`: `c` is the ground-state correlator for the density `Γ`, the limit over discrete baths
in the band whose ground space has gap `g`. `theorem_two_limit`: such a limit exists and the model of
`theorem_two` gives it to error `δ`. `IsGroundCorr.unique`: the limit is unique once such baths come
arbitrarily close to `Γ`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange DiscreteModel GappedHam Sectorial MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

/-! ## Limits along closeness -/

section lim
variable {F : ℝ → Set ℂ}

/-- A family of sets of numbers, shrinking with `ε`, that is determined to any precision by small `ε`
    has a limit; if it lies within `δ` of `z₀` for some `ε₀`, the limit can be taken within `δ` of
    `z₀`. -/
lemma exists_lim_of_mono (hF : ∀ ε ε', ε ≤ ε' → F ε ⊆ F ε')
    (hP : ∀ κ > 0, ∃ z : ℂ, ∃ ε > 0, ∀ w ∈ F ε, ‖w - z‖ ≤ κ) {z₀ : ℂ} {δ ε₀ : ℝ} (hδ : 0 ≤ δ)
    (hε₀ : 0 < ε₀) (h₀ : ∀ w ∈ F ε₀, ‖w - z₀‖ ≤ δ) :
    ∃ c : ℂ, (∀ κ > 0, ∃ ε > 0, ∀ w ∈ F ε, ‖w - c‖ ≤ κ) ∧ ‖c - z₀‖ ≤ δ := by
  by_cases hA : ∀ ε > 0, (F ε).Nonempty
  · choose! z ε hε hz using hP
    have hn : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
    have hcauchy : CauchySeq fun n : ℕ => z (1 / (n + 1)) := by
      refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) ?_ ?_
      · intro n k N hn' hk'
        obtain ⟨w, hw⟩ := hA _ (lt_min (hε _ (hn n)) (hε _ (hn k)))
        have a1 := hz _ (hn n) w (hF _ _ (min_le_left _ _) hw)
        have a2 := hz _ (hn k) w (hF _ _ (min_le_right _ _) hw)
        have b : ∀ j : ℕ, N ≤ j → (1 : ℝ) / (j + 1) ≤ 1 / (N + 1) := fun j hj => by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have : (N : ℝ) ≤ j := by exact_mod_cast hj
          linarith
        rw [dist_eq_norm]
        calc _ = ‖(w - z (1 / (k + 1))) - (w - z (1 / (n + 1)))‖ := by congr 1; ring
          _ ≤ 1 / (N + 1) + 1 / (N + 1) :=
            norm_sub_le_of_le (a2.trans (b k hk')) (a1.trans (b n hn'))
          _ = _ := by ring
      · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
    have close : ∀ κ > 0, ∃ n : ℕ, (1 : ℝ) / (n + 1) ≤ κ / 2 ∧ ‖z (1 / (n + 1)) - c‖ < κ / 2 :=
      fun κ hκ => by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) (κ / 2) (by positivity)
        obtain ⟨N', hN'⟩ := exists_nat_one_div_lt (show (0 : ℝ) < κ / 2 by positivity)
        refine ⟨max N N', ?_, ?_⟩
        · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hN'.le
          have : (N' : ℝ) ≤ max N N' := by exact_mod_cast le_max_right _ _
          linarith
        · have := hN (max N N') (le_max_left _ _)
          rwa [dist_eq_norm] at this
    refine ⟨c, fun κ hκ => ?_, ?_⟩
    · obtain ⟨n, h1, h2⟩ := close κ hκ
      refine ⟨ε (1 / (n + 1)), hε _ (hn n), fun w hw => ?_⟩
      calc ‖w - c‖ = ‖(w - z (1 / (n + 1))) + (z (1 / (n + 1)) - c)‖ := by congr 1; ring
        _ ≤ 1 / (n + 1) + κ / 2 := norm_add_le_of_le (hz _ (hn n) w hw) h2.le
        _ ≤ κ := by linarith
    · refine le_of_forall_pos_lt_add fun κ hκ => ?_
      obtain ⟨n, h1, h2⟩ := close κ hκ
      obtain ⟨w, hw⟩ := hA _ (lt_min (hε _ (hn n)) hε₀)
      have a1 := hz _ (hn n) w (hF _ _ (min_le_left _ _) hw)
      have a2 := h₀ w (hF _ _ (min_le_right _ _) hw)
      calc ‖c - z₀‖ = ‖(w - z₀) - (w - z (1 / (n + 1))) - (z (1 / (n + 1)) - c)‖ := by
            congr 1; ring
        _ ≤ ‖(w - z₀) - (w - z (1 / (n + 1)))‖ + ‖z (1 / (n + 1)) - c‖ := _root_.norm_sub_le _ _
        _ ≤ ‖w - z₀‖ + ‖w - z (1 / (n + 1))‖ + ‖z (1 / (n + 1)) - c‖ := by
            gcongr; exact _root_.norm_sub_le _ _
        _ < δ + κ := by linarith
  · obtain ⟨ε₁, hε₁, h1⟩ : ∃ ε > 0, F ε = ∅ := by
      simpa [Set.not_nonempty_iff_eq_empty] using hA
    refine ⟨z₀, fun κ _ => ⟨ε₁, hε₁, fun w hw => ?_⟩, by simpa using hδ⟩
    simp [h1] at hw

/-- Two limits agree once the sets are nonempty for every `ε > 0`. -/
lemma lim_unique (hF : ∀ ε ε', ε ≤ ε' → F ε ⊆ F ε') (hA : ∀ ε > 0, (F ε).Nonempty) {c c' : ℂ}
    (hc : ∀ κ > 0, ∃ ε > 0, ∀ w ∈ F ε, ‖w - c‖ ≤ κ)
    (hc' : ∀ κ > 0, ∃ ε > 0, ∀ w ∈ F ε, ‖w - c'‖ ≤ κ) : c = c' := by
  refine eq_of_forall_dist_le fun κ hκ => ?_
  obtain ⟨ε, hε, h1⟩ := hc (κ / 2) (by positivity)
  obtain ⟨ε', hε', h2⟩ := hc' (κ / 2) (by positivity)
  obtain ⟨w, hw⟩ := hA _ (lt_min hε hε')
  rw [dist_eq_norm]
  calc ‖c - c'‖ = ‖(w - c') - (w - c)‖ := by congr 1; ring
    _ ≤ κ / 2 + κ / 2 :=
      norm_sub_le_of_le (h2 w (hF _ _ (min_le_right _ _) hw)) (h1 w (hF _ _ (min_le_left _ _) hw))
    _ = κ := by ring

end lim

/-! ## The ground-state correlator -/

variable {m : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- The ground-state correlators of the discrete baths within `ε` of `Γ` with impurity `h` whose
    ground space has gap `g`. -/
def groundVals (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (Δ E : ℝ) (h : IOp m) (g : ℝ) (A B : IOp m)
    (t ε : ℝ) : Set ℂ :=
  {w | ∃ (L : ℕ) (D : DiscreteModel m L)
      (P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)) (e₀ : ℝ),
      D.Himp = h ∧ Approx D Γ Δ E ε ∧ IsGround (op D.Ham) P₀ e₀ g ∧ P₀ ≠ 0 ∧
      w = corr D.Ham (imp A) (imp B) P₀ t}

/-- `c` is the ground-state correlator of the impurity `h` in the bath with density `Γ`: the limit
    over discrete baths in the band whose ground space has gap `g`. -/
def IsGroundCorr (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (Δ E : ℝ) (h : IOp m) (g : ℝ) (A B : IOp m)
    (t : ℝ) (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ ε > 0, ∀ w ∈ groundVals Γ Δ E h g A B t ε, ‖w - c‖ ≤ κ

lemma groundVals_mono {h : IOp m} {g : ℝ} {A B : IOp m} {t : ℝ} :
    ∀ ε ε', ε ≤ ε' → groundVals Γ Δ E h g A B t ε ⊆ groundVals Γ Δ E h g A B t ε' :=
  fun _ _ hε _ ⟨L, D, P₀, e₀, h1, h2, h3, h4, h5⟩ => ⟨L, D, P₀, e₀, h1, h2.mono hε, h3, h4, h5⟩

/-- **The limit is unique** when discrete baths with gap `g` come arbitrarily close to `Γ`. -/
theorem IsGroundCorr.unique {h : IOp m} {g : ℝ} {A B : IOp m} {t : ℝ} {c c' : ℂ}
    (hA : ∀ ε > 0, ∃ (L : ℕ) (D : DiscreteModel m L)
      (P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)) (e₀ : ℝ),
      D.Himp = h ∧ Approx D Γ Δ E ε ∧ IsGround (op D.Ham) P₀ e₀ g ∧ P₀ ≠ 0)
    (hc : IsGroundCorr Γ Δ E h g A B t c) (hc' : IsGroundCorr Γ Δ E h g A B t c') : c = c' :=
  lim_unique groundVals_mono
    (fun ε hε => by
      obtain ⟨L, D, P₀, e₀, h1, h2, h3, h4⟩ := hA ε hε
      exact ⟨_, L, D, P₀, e₀, h1, h2, h3, h4, rfl⟩) hc hc'

/-- **Theorem 2 for the continuous bath.** Under the hypotheses of `theorem_two`, with the same sizes,
    the ground-state correlator of the continuous bath exists and the auxiliary model gives it to
    error `δ`, for all `‖A‖, ‖B‖ ≤ 1` and `0 ≤ t ≤ T`. -/
theorem theorem_two_limit {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∀ (h : IOp m) (hh : HasPar (parity (Fin m)) h false), h.PosSemidef →
        ((Λ : ℂ) • 1 - h).PosSemidef →
        (∃ χ : EuclideanSpace ℂ (Finset (Fin m)), ‖χ‖ = 1 ∧ op h χ = 0) →
        ∃ (n₀ M k : ℕ) (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (u : ℝ) (hu : 0 < u)
          (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (q : List (ℂ × ℂ))
          (σ : Matrix (Kept m M k) (Kept m M k) ℂ),
          (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
          (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
          (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
          u ≤ ((2 + T + 1 / g) / δ) ^ K ∧
          (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
            ((2 + T + 1 / g) / δ) ^ K ∧
          σ.PosSemidef ∧ σ.trace = 1 ∧
          ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ (t : ℝ) (ht : 0 ≤ t), t ≤ T →
            ∃ c : ℂ, IsGroundCorr Γ Δ E h g A B t c ∧
              ‖c - auxGround Γ q E k U hu hU h hh (fill k σ) A B ht‖ ≤ δ := by
  obtain ⟨K, hK, H⟩ := theorem_two G hp h0 hΔ hE hΛ
  refine ⟨K, hK, fun T g δ hT hg hδ hδ2 h hh h1 h2 hχ => ?_⟩
  obtain ⟨n₀, M, k, U, u, hu, hU, q, σ, s1, s2, s3, s4, s5, s6, s7, s8, ε₀, hε₀, hc⟩ :=
    H T g δ hT hg hδ hδ2 h hh h1 h2 hχ
  refine ⟨n₀, M, k, U, u, hu, hU, q, σ, s1, s2, s3, s4, s5, s6, s7, s8,
    fun A B hA hB t ht htT => ?_⟩
  refine exists_lim_of_mono groundVals_mono (fun κ hκ => ?_) hδ.le hε₀ ?_
  · obtain ⟨n₁, M₁, k₁, U₁, u₁, hu₁, hU₁, q₁, σ₁, -, -, -, -, -, -, -, -, ε, hε, hc'⟩ :=
      H T g (min κ (1 / 4)) hT hg (lt_min hκ (by norm_num))
        ((min_le_right _ _).trans_lt (by norm_num)) h hh h1 h2 hχ
    refine ⟨auxGround Γ q₁ E k₁ U₁ hu₁ hU₁ h hh (fill k₁ σ₁) A B ht, ε, hε,
      fun w ⟨L, D, P₀, e₀, d1, d2, d3, d4, d5⟩ => ?_⟩
    rw [d5]
    exact (hc' L D d1 d2 P₀ e₀ d3 d4 A B hA hB t ht htT).trans (min_le_left _ _)
  · rintro w ⟨L, D, P₀, e₀, d1, d2, d3, d4, d5⟩
    rw [d5]
    exact hc L D d1 d2 P₀ e₀ d3 d4 A B hA hB t ht htT

end ImpurityComplexity.Quench
