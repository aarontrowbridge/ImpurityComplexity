import ImpurityComplexity.ModeDynamics

/-!
# Modes that generate no kernel can be dropped

A special case of `mode_stability` with `η = 0`. This is how the physical bath is exchanged for
auxiliary modes: the bath and its auxiliary copy with the opposite sign cancel.
-/

namespace ImpurityComplexity.ModeWords

open NormedSpace

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [NormOneClass R]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Modes R κ}

lemma norm_exp_le' (x : R) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  rw [exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, exp_eq_tsum_div]
  refine tsum_of_norm_bounded (expSeries_div_summable ‖x‖).hasSum fun n => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  gcongr
  exact norm_pow_le _ _

lemma Piece.norm_le {s : Seg M} (hD : ∀ c, ‖s.D c‖ ≤ 1) {t : ℝ} {U : R} (h : Piece s t U) :
    ‖U‖ ≤ Real.exp (t * ‖s.L‖) := by
  induction h with
  | nil => simp
  | @prop t τ U hτ _ ih =>
    refine (norm_mul_le _ _).trans ?_
    have h1 : ‖exp ((τ : ℂ) • s.L)‖ ≤ Real.exp (τ * ‖s.L‖) := by
      refine (norm_exp_le' _).trans_eq ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
    calc _ ≤ Real.exp (τ * ‖s.L‖) * Real.exp (t * ‖s.L‖) := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  | ins c _ ih =>
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hD c)).trans ih)

lemma exists_bound (l : List (Seg M)) (hD : ∀ s ∈ l, ∀ c, ‖s.D c‖ ≤ 1) :
    ∃ Z, 0 ≤ Z ∧ ∀ Y, SysWord l Y → ‖Y‖ ≤ Z := by
  induction l with
  | nil => exact ⟨1, zero_le_one, fun Y hY => by cases hY; simp⟩
  | cons s r ih =>
    obtain ⟨Z, h0, h1⟩ := ih fun s hs => hD s (by simp [hs])
    refine ⟨‖s.X‖ * Real.exp (s.t * ‖s.L‖) * Z, by positivity, fun Y hY => ?_⟩
    cases hY with
    | cons hU hY =>
      refine (norm_mul_le _ _).trans ?_
      gcongr
      · exact (norm_mul_le _ _).trans (by gcongr; exact hU.norm_le (hD s (by simp)))
      · exact h1 _ hY

theorem zero_kernel (hφ : Continuous M.φ) (l : List (Seg M)) (hD : ∀ s ∈ l, ∀ c, ‖s.D c‖ ≤ 1)
    (hK : KB 0 l) : M.φ (full l) = M.φ (bareC l) := by
  obtain ⟨Z, h0, h1⟩ := exists_bound l hD
  let ψ : R →L[ℂ] ℂ := ⟨M.φ, hφ⟩
  have h := mode_stability hφ l (Z := ‖ψ‖ * Z) (by positivity) le_rfl
    (fun Y hY => (ψ.le_opNorm Y).trans (by gcongr; exact h1 Y hY)) hK
  rw [zero_mul, Real.exp_zero, sub_self, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Vectors that see a pair of opposite modes in the same way. -/
lemma pair_opposite {κ₀ : Type*} [Fintype κ₀] (x y : κ₀ → ℂ) :
    pair (Sum.elim x x) (Sum.elim y (-y)) = 0 := by
  simp [pair]

end ImpurityComplexity.ModeWords
