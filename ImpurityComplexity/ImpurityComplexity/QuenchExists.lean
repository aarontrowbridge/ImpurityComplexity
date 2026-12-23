import ImpurityComplexity.QuenchCount
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The correlator after a quench exists

`exists_quench`: for a sectorial density `Γ ≥ 0` in the band `Δ ≤ |ω| ≤ E`, `Δ > 0`, the correlators
of discrete baths converge as the baths approach `Γ`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Thermofield Exchange DiscreteModel Sectorial MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {m : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- A bound on `v = Σ_α ‖V_α‖` for baths close to `Γ`. -/
noncomputable def vΓ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  1 + ∑ α, √(((∫ x : ℝ, Γ x) α α).re + 1)

lemma one_le_vΓ : 1 ≤ vΓ Γ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)

lemma bounds_of {L : ℕ} {D : DiscreteModel m L} {ε Λ : ℝ} (hD : Approx D Γ Δ E ε) (hε : ε ≤ 1)
    (hΔ : 0 < Δ) (hE : Δ ≤ E) (h1 : D.Himp.PosSemidef) (h2 : ((Λ : ℂ) • 1 - D.Himp).PosSemidef) :
    D.Bounds Δ E Λ (vΓ Γ) where
  Δ_pos := hΔ
  Δ_le := hE
  v_pos := zero_lt_one.trans_le one_le_vΓ
  gap p := (hD.1 p).1
  band p := (hD.1 p).2
  imp_nonneg := h1
  imp_le := h2
  hyb := by
    refine (approx_v_le hD).trans ?_
    have : ∑ α, √(((∫ x : ℝ, Γ x) α α).re + ε) ≤ ∑ α, √(((∫ x : ℝ, Γ x) α α).re + 1) :=
      Finset.sum_le_sum fun α _ => Real.sqrt_le_sqrt (by linarith)
    rw [vΓ]; linarith

lemma norm_of_psd {h : IOp m} {Λ : ℝ} (h1 : h.PosSemidef) (h2 : ((Λ : ℂ) • 1 - h).PosSemidef) :
    ‖h‖ ≤ Λ := by
  have hΛ : 0 ≤ Λ := by
    have h3 := (h2.add h1).diag_nonneg (i := ∅)
    rw [sub_add_cancel, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
    exact_mod_cast h3
  refine (CStarAlgebra.norm_le_iff_le_algebraMap h hΛ (Matrix.nonneg_iff_posSemidef.mpr h1)).mpr ?_
  rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one]
  convert h2 using 2

/-- The error of the exchange for `η = 2ε` small. -/
lemma exp_small {n T ε : ℝ} (hε : 0 ≤ ε) {κ : ℝ} (hκ1 : κ ≤ 1)
    (h : ε * (4 * n * T) ^ 2 ≤ κ / 16) : Real.exp (2 * ε * (4 * n * T) ^ 2) - 1 ≤ κ / 4 := by
  have h0 : 0 ≤ ε * (4 * n * T) ^ 2 := by positivity
  have h1 := exp_sub_one_le_four_thirds (x := 2 * ε * (4 * n * T) ^ 2) (by linarith) (by linarith)
  linarith

/-- **The correlator after a quench exists** for a continuous bath with a sectorial density. -/
theorem exists_quench {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} {h : IOp m} (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef)
    (h2 : ((Λ : ℂ) • 1 - h).PosSemidef) {σ A B : IOp m} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {t t' : ℝ} (ht : 0 ≤ t') (htt : t' ≤ t) :
    ∃ c, IsQuench Γ Δ E h σ A B t t' c := by
  obtain ⟨K, hK, hq⟩ := quench_rule_one G
  refine exists_limit_approx (integrable_sectorial G) hp h0 hΔ hE h
    (fun L D => quenchCorr D σ A B t t') fun κ hκ => ?_
  have hT : 0 ≤ t := ht.trans htt
  set κ₁ := min κ 1
  have hκ₁ : 0 < κ₁ := lt_min hκ one_pos
  set ε := κ₁ / (16 * (1 + (4 * (m + m : ℕ) * t) ^ 2)) with hε
  have hε0 : 0 < ε := by positivity
  have hY : ε * (4 * (m + m : ℕ) * t) ^ 2 ≤ κ₁ / 16 := by
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (4 * ((m + m : ℕ) : ℝ) * t)]
  have hε2 : ε < 1 / 2 := by
    rw [hε, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (4 * ((m + m : ℕ) : ℝ) * t), min_le_right κ 1]
  obtain ⟨q, -, -, -, hc⟩ := hq ε hε0 hε2
  have hu : 0 ≤ t - t' := by linarith
  refine ⟨∑ o, ∑ o', qaux (ruleQ Γ q) σ (twoS h hh A B o o' hu ht), min 1 (ε / (1 + t + 1 / Δ)),
    by positivity, ?_⟩
  rintro L D rfl hD
  have hB' := bounds_of hD (min_le_left _ _) hΔ hE h1 h2
  have hc' := hc Δ E t _ hΔ L D (hD.mono (min_le_right _ _))
  have e : ε + (1 + t + 1 / Δ) * (ε / (1 + t + 1 / Δ)) = 2 * ε := by
    have : 1 + t + 1 / Δ ≠ 0 := by positivity
    field_simp; ring
  rw [e] at hc'
  rw [quenchCorr_parts, norm_sub_rev, ← Finset.sum_sub_distrib]
  have key : ∀ o o', ‖qaux (ruleQ Γ q) σ (twoS D.Himp hh A B o o' hu ht) -
      quenchCorr D σ (part A o) (part B o') t t'‖ ≤ κ₁ / 4 := by
    intro o o'
    have h3 := aux_error_plain hB' hh hσ hσ1 hA hB o o' hu ht (T := t) (by linarith)
      (by positivity) hc'
    rw [show t' + (t - t') = t by ring] at h3
    exact h3.trans (exp_small hε0.le (min_le_right _ _) hY)
  simp only [Fintype.sum_bool]
  have k1 := key true true; have k2 := key true false
  have k3 := key false true; have k4 := key false false
  have hκκ : κ₁ ≤ κ := min_le_left _ _
  calc _ = ‖((qaux (ruleQ Γ q) σ (twoS D.Himp hh A B true true hu ht) -
        quenchCorr D σ (part A true) (part B true) t t') +
        (qaux (ruleQ Γ q) σ (twoS D.Himp hh A B true false hu ht) -
        quenchCorr D σ (part A true) (part B false) t t')) +
        ((qaux (ruleQ Γ q) σ (twoS D.Himp hh A B false true hu ht) -
        quenchCorr D σ (part A false) (part B true) t t') +
        (qaux (ruleQ Γ q) σ (twoS D.Himp hh A B false false hu ht) -
        quenchCorr D σ (part A false) (part B false) t t'))‖ := by congr 1; ring
    _ ≤ (κ₁ / 4 + κ₁ / 4) + (κ₁ / 4 + κ₁ / 4) :=
        norm_add_le_of_le (norm_add_le_of_le k1 k2) (norm_add_le_of_le k3 k4)
    _ ≤ κ := by linarith

end ImpurityComplexity.Quench
