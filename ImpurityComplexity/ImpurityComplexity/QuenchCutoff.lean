import ImpurityComplexity.QuenchTruncate
import ImpurityComplexity.QuenchTwoPoint

/-!
# The cutoff after a quench

`quench_truncated` bounds the error of the correlator `Tr[(σ ⊗ |Ω⟩⟨Ω|) e^{iHt} A e^{-iH(t-t')} B
e^{-iHt'}]` through the weight `τ` above the cutoff, `quench_cutoff` chooses `K = O(ℓ / log ℓ)`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace ContinuousLinearMap Thermofield Exchange DiscreteModel GappedHam
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ} {D : DiscreteModel m L} {Δ W Λ v : ℝ}

variable (hh : HasPar (parity (Fin m)) D.Himp false) {A B : IOp m} {o o' : Bool}
  (hA : HasPar (parity (Fin m)) A o) (hB : HasPar (parity (Fin m)) B o') {u t' : ℝ}
  (hu : 0 ≤ u) (ht : 0 ≤ t')

lemma kstate_two (K : ℕ) (ρ : Matrix (Few (Finset (Fin m)) L K) (Few (Finset (Fin m)) L K) ℂ) :
    kstate K (fun p => |D.ε p|) (amp1 D) (twoSteps hh hA hB hu ht) ρ =
    few K (imp A) * (exp ((-(Complex.I * u)) • few K (HQ D)) * (few K (imp B) *
      (exp ((-(Complex.I * t')) • few K (HQ D)) * ρ * exp ((Complex.I * t') • few K (HQ D)))) *
      exp ((Complex.I * u) • few K (HQ D))) := by
  have e1 := HS_eq (D := D) (mstep D.Himp hh u hu A o hA) rfl rfl rfl
  have e2 := HS_eq (D := D) (mstep D.Himp hh t' ht B o' hB) rfl rfl rfl
  rw [← e1]; nth_rewrite 2 3 [e1]; rw [← e2]; rfl

/-- A correlator is linear in the initial state. -/
lemma trace_sum_two {a ι : Type*} [Fintype a] [DecidableEq a] (s : Finset ι) (ρ : ι → Matrix a a ℂ)
    (X Y U U' V V' : Matrix a a ℂ) :
    (X * (U * (Y * (V * (∑ k ∈ s, ρ k) * V')) * U')).trace =
      ∑ k ∈ s, (X * (U * (Y * (V * ρ k * V')) * U')).trace := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, trace_sum]

/-- **Truncation error after a quench**, in terms of the weight `τ` above the cutoff. -/
theorem quench_truncated (h : D.Bounds Δ W Λ v) {σ : IOp m} (hσ : σ.PosSemidef)
    (hσ1 : σ.trace = 1) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {K : ℕ} {τ : ℝ}
    (hτ : ∀ (Y : IOp m), ‖Y‖ ≤ 1 → ∀ (χ : EuclideanSpace ℂ (Finset (Fin m))) (s s' : ℝ),
      ‖(cutoff h K).P ((gapped h).U s (op (imp Y) ((gapped h).U s' (withVac L χ))))‖ ≤ τ * ‖χ‖) :
    ‖(kstate K (fun p => |D.ε p|) (amp1 D) (twoSteps hh hA hB hu ht)
        (few K (σ ⊗ₖ vacB L))).trace -
      qcorr (fun p => |D.ε p|) (amp1 D) σ (twoSteps hh hA hB hu ht)‖ ≤
      3 * τ + 2 * (u + t') * (v * τ) := by
  obtain ⟨b, hb, hb1⟩ := sum_ket hσ hσ1
  have e1 : σ ⊗ₖ vacB L = ∑ k, ket (withVac L (b k)) := by
    rw [hb]; simp_rw [← ket_withVac]
    ext x y; simp [Matrix.sum_apply, Finset.sum_mul]
  have e2 : few K (σ ⊗ₖ vacB L) =
      ∑ k, ket (adjoint (trunc h K).J (withVac L (b k))) := by
    rw [e1, few_sum]; simp_rw [few_ket K h]
  have hH := HQ_herm h
  have hHK : (few K (HQ D)).IsHermitian := hH.submatrix _
  rw [qcorr_two, kstate_two, e2, e1, trace_sum_two, trace_sum_two, ← Finset.sum_sub_distrib]
  have key : ∀ k, ‖(few K (imp A) * (exp ((-(Complex.I * u)) • few K (HQ D)) * (few K (imp B) *
      (exp ((-(Complex.I * t')) • few K (HQ D)) * ket (adjoint (trunc h K).J (withVac L (b k))) *
        exp ((Complex.I * t') • few K (HQ D)))) * exp ((Complex.I * u) • few K (HQ D)))).trace -
      (imp A * (exp ((-(Complex.I * u)) • HQ D) * (imp B * (exp ((-(Complex.I * t')) • HQ D) *
        ket (withVac L (b k)) * exp ((Complex.I * t') • HQ D))) *
          exp ((Complex.I * u) • HQ D))).trace‖ ≤
      (3 * τ + 2 * (u + t') * (v * τ)) * ‖b k‖ ^ 2 := by
    intro k
    have cA : op (few K (imp A)) = (trunc h K).cut (op (imp A)) := (cut_eq h K _).symm
    have cB : op (few K (imp B)) = (trunc h K).cut (op (imp B)) := (cut_eq h K _).symm
    rw [trace_two hH, trace_two hHK, op_HQ h, op_few_HQ h, cA, cB, norm_sub_rev]
    have h1 : ∀ s, ‖(cutoff h K).P ((gapped h).U s (withVac L (b k)))‖ ≤ τ * ‖withVac L (b k)‖ := by
      intro s
      have h2 := hτ 1 (by simp) (b k) s 0
      have e3 : op (imp (1 : IOp m) : Matrix (Occ m L) (Occ m L) ℂ) = 1 := by
        rw [imp, one_kronecker_one, op, map_one]
      have e4 : (gapped h).U 0 = 1 := evol_zero _
      rw [e3, e4] at h2
      rw [norm_withVac]; exact h2
    have h3 := (trunc h K).two_point ((norm_op_imp_le A).trans hA1) ((norm_op_imp_le B).trans hB1)
      hu ht h1 (fun s => by rw [norm_withVac]; exact hτ B hB1 (b k) s t')
    rw [norm_withVac] at h3
    exact h3
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => key k).trans_eq ?_)
  rw [← Finset.mul_sum, hb1, mul_one]

/-- The constant in the cutoff after a quench. -/
noncomputable def quenchConst (Δ W Λ v : ℝ) : ℝ :=
  4 * (W / Δ) ^ 2 + 2 * Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) ^ 2 + 4 * (|Λ| / Δ) * (W / Δ)

/-- `ℓ = 4 + log ((1 + vT)/δ)`. -/
noncomputable def ellQ (v T δ : ℝ) : ℝ := 4 + Real.log ((1 + v * T) / δ)

lemma Λ_nonneg (h : D.Bounds Δ W Λ v) : 0 ≤ Λ := by
  have h1 := (h.imp_le.add h.imp_nonneg).diag_nonneg (i := ∅)
  rw [sub_add_cancel, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  exact_mod_cast h1

/-- The weight above the cutoff is at most `e^{-ℓ}`. -/
lemma quench_weight_le (h : D.Bounds Δ W Λ v) {l : ℝ} (hl : 4 ≤ l) {K : ℕ}
    (hK : quenchConst Δ W Λ v * (l / Real.log l) ≤ K) {Y : IOp m} (hY : ‖Y‖ ≤ 1)
    (χ : EuclideanSpace ℂ (Finset (Fin m))) (s s' : ℝ) :
    ‖(cutoff h K).P ((gapped h).U s (op (imp Y) ((gapped h).U s' (withVac L χ))))‖ ≤
      Real.exp (-l) * ‖χ‖ := by
  have hΔ := h.Δ_pos
  have hW : 0 < W := hΔ.trans_le h.Δ_le
  have hv := h.v_pos
  have hΛ := Λ_nonneg h
  have hexp : 1 ≤ Real.exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
  have hKC : quenchConst Δ W Λ v ≤ K := by
    refine le_trans ?_ hK
    refine le_mul_of_one_le_right ?_ (one_le_div_log hl)
    rw [quenchConst]; positivity
  have hC : quenchConst Δ W Λ v = 4 * (W / Δ) ^ 2 + 2 * Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) ^ 2 +
    4 * (Λ / Δ) * (W / Δ) := by rw [quenchConst, abs_of_nonneg hΛ]
  have p1 : 0 ≤ 4 * (W / Δ) ^ 2 := by positivity
  have p2 : 0 ≤ 2 * Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) ^ 2 := by positivity
  have p3 : 0 ≤ 4 * (Λ / Δ) * (W / Δ) := by positivity
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le (by rw [hC]; positivity) hKC
  have hκ : 0 < Δ ^ 3 / (2 * v * W ^ 2) := by positivity
  have hK1 : 1 ≤ Δ ^ 3 / (2 * v * W ^ 2) * K := by
    have h1 : 2 * (v / Δ) * (W / Δ) ^ 2 ≤ K := by
      refine le_trans ?_ hKC
      have : 2 * (v / Δ) * (W / Δ) ^ 2 ≤ 2 * Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) ^ 2 := by
        have h0 : 0 ≤ 2 * (v / Δ) * (W / Δ) ^ 2 := by positivity
        nlinarith
      rw [hC]; linarith
    have e : (1 : ℝ) = Δ ^ 3 / (2 * v * W ^ 2) * (2 * (v / Δ) * (W / Δ) ^ 2) := by field_simp
    calc (1 : ℝ) = _ := e
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hκ.le
  have hK2 : 4 * Λ * W / Δ ^ 2 ≤ K := by
    have e : 4 * Λ * W / Δ ^ 2 = 4 * (Λ / Δ) * (W / Δ) := by field_simp
    rw [e]; refine le_trans ?_ hKC; rw [hC]; linarith
  have hle : l ≤ Δ ^ 2 / W ^ 2 * K * (Real.log (Δ ^ 3 / (2 * v * W ^ 2) * K) / 2 - 1) := by
    have h1 := cutoff_choice (a := 2 * (W / Δ) ^ 2) (c := 2 * Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) ^ 2)
      (C := quenchConst Δ W Λ v) (l := l) (K := K) (by positivity) (by positivity)
      (by rw [hC]; linarith) (by rw [hC]; linarith) hl hK
    refine h1.trans_eq ?_
    have e1 : K / (2 * Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) ^ 2) =
        Δ ^ 3 / (2 * v * W ^ 2) * K / Real.exp 1 ^ 2 := by field_simp
    rw [e1, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    push_cast; field_simp
  rcases eq_or_ne χ 0 with hz | hz
  · have : withVac L χ = 0 := norm_eq_zero.mp (by rw [norm_withVac, hz, norm_zero])
    rw [this]; simp [hz]
  have hn : 0 < ‖χ‖ := norm_pos_iff.mpr hz
  have hn' : (‖χ‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set Φ := (‖χ‖⁻¹ : ℂ) • withVac L χ with hΦ
  have h1 : ‖Φ‖ = 1 := by rw [hΦ, norm_smul, norm_withVac]; simp [hn.ne']
  have h2 : (gapped h).N Φ = 0 := by
    rw [hΦ, map_smul]; show _ • op (num m L) _ = 0; rw [num_withVac, smul_zero]
  have hcom : Commute (gapped h).N (op (imp Y)) := by
    show op _ * op _ = op _ * op _
    rw [← map_mul, ← map_mul, DiscreteModel.num, imp, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp
  have h3 := quench_tail (cutoff h K) hv hΛ ((norm_op_imp_le Y).trans hY) hcom h1 h2 hκ le_rfl hK1
    hK2 s s'
  have h4 : withVac L χ = (‖χ‖ : ℂ) • Φ := by rw [hΦ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  rw [h4, map_smul, map_smul, map_smul, map_smul, norm_smul, Complex.norm_real, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right (h3.trans (Real.exp_le_exp.mpr (neg_le_neg hle))) hn.le

/-- **The cutoff after a quench.** With `K ≥ C ℓ / log ℓ`, `ℓ = 4 + log ((1+vT)/δ)`, the correlator
    truncated to fewer than `K` quanta has error at most `δ/4` for all times up to `T`. -/
theorem quench_cutoff (h : D.Bounds Δ W Λ v) {σ : IOp m} (hσ : σ.PosSemidef)
    (hσ1 : σ.trace = 1) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {T δ : ℝ} (hT : u + t' ≤ T) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {K : ℕ}
    (hK : quenchConst Δ W Λ v * (ellQ v T δ / Real.log (ellQ v T δ)) ≤ K) :
    ‖(kstate K (fun p => |D.ε p|) (amp1 D) (twoSteps hh hA hB hu ht)
        (few K (σ ⊗ₖ vacB L))).trace -
      qcorr (fun p => |D.ε p|) (amp1 D) σ (twoSteps hh hA hB hu ht)‖ ≤ δ / 4 := by
  have hv := h.v_pos
  have hX : 1 ≤ 1 + v * T := by nlinarith [mul_nonneg hv.le ((add_nonneg hu ht).trans hT)]
  have hl : 4 ≤ ellQ v T δ := by
    have : 0 ≤ Real.log ((1 + v * T) / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr (hδ1.trans hX))
    rw [ellQ]; linarith
  refine (quench_truncated hh hA hB hu ht h hσ hσ1 hA1 hB1
    fun Y hY χ s s' => quench_weight_le h hl hK hY χ s s').trans ?_
  have e3 : Real.exp (-(ellQ v T δ)) = Real.exp (-4) * (δ / (1 + v * T)) := by
    rw [ellQ, neg_add, Real.exp_add, ← Real.log_inv, Real.exp_log (by positivity), inv_div]
  have h16 : 16 * Real.exp (-4) ≤ 1 := by
    have : (16 : ℝ) ≤ Real.exp 4 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := by gcongr
        _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact this
  set τ := Real.exp (-(ellQ v T δ))
  have hτ0 : 0 < τ := Real.exp_pos _
  have e : τ * (1 + v * T) = Real.exp (-4) * δ := by
    rw [e3]; have : 1 + v * T ≠ 0 := by linarith
    field_simp
  have h1 : (u + t') * (v * τ) ≤ T * (v * τ) := by gcongr
  nlinarith

end ImpurityComplexity.Quench
