import ImpurityComplexity.GroundClusterContinuum
import ImpurityComplexity.GroundClusterCost

/-!
# The cost of Theorem 2 for a gapped continuous model

`theorem_two_gap_bits`, `theorem_two_gap_cost`: one program computes the ground-state correlators
(`IsGroundLimit`) of all impurities for which the continuous model has a gap `g`, in `X^K` steps and
with `X^K (1 + K log X)` bits, `X = (2 + T + 1/g)/δ`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Thermofield Exchange DiscreteModel Arith ComplexConjugate GappedHam Sectorial
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

universe u
variable {m : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- A number that approximates the correlators of all narrow clusters with gap `g₁ < g` approximates
    the ground-state correlator of a continuous model with gap `g`. -/
lemma groundLimit_close {h : IOp m} {g g₁ w₁ δ : ℝ} (hgap : HasGap Γ Δ E h g) (hΔ : 0 < Δ)
    (hg₁0 : 0 < g₁) (hg₁ : g₁ < g) (hw₁ : 0 < w₁) {A B : IOp m} {t : ℝ} {c z : ℂ}
    (hc : IsGroundLimit Γ Δ E h g A B t c)
    (H : ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h → Approx D Γ Δ E ε →
      ∀ P₀ e₀ w, IsCluster (op D.Ham) P₀ e₀ w g₁ → w ≤ w₁ → P₀ ≠ 0 →
        ‖corr D.Ham (imp A) (imp B) P₀ t - z‖ ≤ δ) : ‖c - z‖ ≤ δ := by
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  have h3 : 0 < min g₁ Δ := lt_min hg₁0 hΔ
  have h4 := min_le_left g₁ Δ
  have h5 := min_le_right g₁ Δ
  obtain ⟨w, hw, ε, hε, hlim⟩ := hc (min g₁ Δ / 2) (by linarith) (by linarith) (by linarith) κ hκ
  obtain ⟨ε', hε', hz⟩ := H
  obtain ⟨L, D, P₀, e₀, hD, hA, hC, hP⟩ := hgap g₁ hg₁ (min (min ε ε') (min w w₁)) (by positivity)
  have k1 := (hlim L D hD (hA.mono ((min_le_left _ _).trans (min_le_left _ _)))).2 P₀ e₀
    (hC.mono ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)) hP
  have k2 := hz L D hD (hA.mono ((min_le_left _ _).trans (min_le_right _ _))) P₀ e₀ _ hC
    ((min_le_right _ _).trans (min_le_right _ _)) hP
  calc ‖c - z‖ = ‖(corr D.Ham (imp A) (imp B) P₀ t - z) -
        (corr D.Ham (imp A) (imp B) P₀ t - c)‖ := by congr 1; ring
    _ ≤ δ + κ := norm_sub_le_of_le k2 k1

/-- **The bit complexity of Theorem 2 for a gapped continuous model.** Let `Γ ≥ 0` be sectorial
and zero outside the band `Δ ≤ |ω| ≤ E`, `Δ > 0`, and `Λ ≥ 0`. There is `K` such that for all `T ≥
0`, `g > 0` and `δ < 1/2`, with `X = (2 + T + 1/g)/δ`, there are `n₀, k ≤ K log X` and a rule `q`
with at most `K log² X` nodes, whose weights and values of `Γ` are at most `X^K`, for which one
program with at most `X^K` steps, rounded to at most `X^K (1 + K log X)` bits after the point,
computes for all instances `ClusterFam Λ T` such that the continuous model has a gap `g` the
ground-state correlator up to `2δ`, and up to `3δ` with rounding. The inputs are the times, `E`,
`π`, the entries of `h`, `A`, `B`, and for each node its position, its weight and the entries of
`Γ`. -/
theorem theorem_two_gap_bits {S : Finset ℝ} {σ Cs r a : ℝ} (G : IsSectorial Γ S σ Cs r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∃ (n₀ M k : ℕ) (q : List (ℂ × ℂ)),
        (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
        (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
        (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
        GoodNodes S σ (((2 + T + 1 / g) / δ) ^ K) q ∧
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
          ((2 + T + 1 / g) / δ) ^ K ∧
        (∀ p ∈ q, ‖p.2‖ ≤ ((2 + T + 1 / g) / δ) ^ K ∧
          ∀ α α', ‖Γ p.1 α α'‖ ≤ ((2 + T + 1 / g) / δ) ^ K) ∧
        ∀ (Ω : Type u) (h A B : Ω → IOp m) (t : Ω → ℝ), ClusterFam Λ T h A B t →
          (∀ ω, HasGap Γ Δ E (h ω) g) →
          ∃ (z : Ω → ℂ) (n b : ℕ), BitComputes (groundIn Γ q E h A B t) {z} n b δ ∧
            (n : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K ∧
            (b : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K * (1 + K * Real.log ((2 + T + 1 / g) / δ)) ∧
            (∀ x ∈ groundIn Γ q E h A B t, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            ∀ ω, ∃ c : ℂ, IsGroundLimit Γ Δ E (h ω) g (A ω) (B ω) (t ω) c ∧
              (∀ c', IsGroundLimit Γ Δ E (h ω) g (A ω) (B ω) (t ω) c' → c' = c) ∧
              ‖c - z ω‖ ≤ 2 * δ := by
  obtain ⟨K, c₁, hK, hc₁, H⟩ := theorem_two_cluster_bits (m := m) G hp h0 hΔ hE hΛ
  obtain ⟨_, _, Hex⟩ := theorem_two_gap G hp h0 hΔ hE hΛ
  refine ⟨4 * K, by positivity, fun T g δ hT hg hδ hδ2 => ?_⟩
  obtain ⟨n₀, M, k, q, s1, s2, s3, s4, s5, s6, s7, H'⟩ := H T (g / 2) δ hT (by positivity) hδ hδ2
  obtain ⟨hl1, hl2, hpow⟩ := half_gap_sizes ⟨hT, hg, hδ, hδ2⟩ hK
  have hlog : 0 ≤ Real.log ((2 + T + 1 / (g / 2)) / δ) := Real.log_nonneg
    (by linarith [Dom.four_le (T := T) (g := g / 2) ⟨hT, by positivity, hδ, hδ2⟩,
      show gX T (g / 2) δ = (2 + T + 1 / (g / 2)) / δ from rfl])
  refine ⟨n₀, M, k, q, s1.trans hl1, s2, s3.trans hl1, s4.trans hl2,
    fun p hp => ⟨(s5 p hp).1, (s5 p hp).2.1, (s5 p hp).2.2.trans hpow⟩, s6.trans hpow,
    fun p hp => ⟨(s7 p hp).1.trans hpow, fun α α' => ((s7 p hp).2 α α').trans hpow⟩,
    fun Ω h A B t hF hgap => ?_⟩
  obtain ⟨z, n, b, hz, hn, hb, hin, hcorr⟩ := H' Ω h A B t hF
  refine ⟨z, n, b, hz, hn.trans hpow, hb.trans (mul_le_mul hpow (by linarith) (by positivity)
    (by positivity)), hin, fun ω => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩ :=
    Hex T g (1 / 4) hT hg (by norm_num) (by norm_num) (h ω) (hF.even ω) (hF.pos ω) (hF.le ω)
      (hgap ω)
  obtain ⟨c, hc1, hc2, -⟩ := hc (A ω) (B ω) (hF.A_le ω) (hF.B_le ω) (t ω)
    (by rw [abs_of_nonneg (hF.t_nonneg ω)]; exact hF.t_le ω)
  refine ⟨c, hc1, hc2, groundLimit_close (hgap ω) hΔ (by positivity : 0 < g / 2) (by linarith) ?_
    hc1 (hcorr ω)⟩
  have h1 : 4 ≤ (2 + T + 1 / (g / 2)) / δ :=
    Dom.four_le (T := T) (g := g / 2) ⟨hT, by positivity, hδ, hδ2⟩
  have h2 : 0 < Real.log ((2 + T + 1 / (g / 2)) / δ) := Real.log_pos (by linarith)
  have h3 : 0 < min 1 (g / 2) := lt_min one_pos (by positivity)
  positivity

/-- **The cost of Theorem 2 for a gapped continuous model**: the operation count alone. One program
for all instances computes the ground-state correlators up to `2δ` in at most `X^K` operations. -/
theorem theorem_two_gap_cost {S : Finset ℝ} {σ Cs r a : ℝ} (G : IsSectorial Γ S σ Cs r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∃ (n₀ M k : ℕ) (q : List (ℂ × ℂ)),
        (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
        (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
        (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
          ((2 + T + 1 / g) / δ) ^ K ∧
        ∀ (Ω : Type u) (h A B : Ω → IOp m) (t : Ω → ℝ), ClusterFam Λ T h A B t →
          (∀ ω, HasGap Γ Δ E (h ω) g) →
          ∃ (z : Ω → ℂ) (n : ℕ), Computes (groundIn Γ q E h A B t) {z} n ∧
            (n : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K ∧
            ∀ ω, ∃ c : ℂ, IsGroundLimit Γ Δ E (h ω) g (A ω) (B ω) (t ω) c ∧
              (∀ c', IsGroundLimit Γ Δ E (h ω) g (A ω) (B ω) (t ω) c' → c' = c) ∧
              ‖c - z ω‖ ≤ 2 * δ := by
  obtain ⟨K, hK, H⟩ := theorem_two_gap_bits (m := m) G hp h0 hΔ hE hΛ
  refine ⟨K, hK, fun T g δ hT hg hδ hδ2 => ?_⟩
  obtain ⟨n₀, M, k, q, c1, c2, c3, c4, -, c6, -, c7⟩ := H T g δ hT hg hδ hδ2
  refine ⟨n₀, M, k, q, c1, c2, c3, c4, c6, fun Ω h A B t hF hgap => ?_⟩
  obtain ⟨z, n, b, ⟨μ, hμ, l, hl, hr, hs, -, -⟩, hn, -, -, hcorr⟩ := c7 Ω h A B t hF hgap
  exact ⟨z, n, ⟨l, hl, hr.runs hμ, hs⟩, hn, hcorr⟩

end ImpurityComplexity.Quench
