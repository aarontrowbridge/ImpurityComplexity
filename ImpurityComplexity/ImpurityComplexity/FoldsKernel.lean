import ImpurityComplexity.FoldsGen

/-!
# The kernel along the contour with several folds

A coupling sees the modes of every fold with one of the two one-fold amplitudes, so closeness of the
one-fold kernels bounds the kernel on all folds.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix ModeWords DiscreteModel Exchange
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} (D : DiscreteModel m L) {β : ℝ}
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- Preparation of the thermal state on the first fold. -/
def prepF (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) : FStep m P where
  toStep := prep h H hβ
  fold := 0

/-- The contour: real-time segments, latest first, after the preparation. -/
noncomputable def contourF (l : List (FStep m P)) (h : IOp m) (H : pp m * h = h * pp m)
    (hβ : 0 ≤ β) : List (Piece' (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))) :=
  l.map (pieceF D β G' true) ++ [pieceF D β G' false (prepF h H hβ)]

/-- An evolved vector emitted on fold `j`. -/
noncomputable def vF (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ) (s τ : ℝ) :
    All (TwoF P L) (Lex (Fin (P + 1) × Lex (J ⊕ J))) → ℂ :=
  el (fx (physFam D) j t α σ s τ) (fx G' j t α σ s τ)

section one
variable {I : Type*} [Fintype I] (G : Fam I m)

lemma fx_flow (re t : Bool) (j : Fin (P + 1)) (α : Fin m) (σ : ℂ) (s τ u : ℝ)
    (v : Lex (Fin (P + 1) × Lex (I ⊕ I))) :
    fx G j t α σ s τ v * Complex.exp (u * fz G P re v) =
      if re then fx G j t α σ (s + u) τ v else fx G j t α σ s (τ + u) v := by
  have := congrFun (G.fv_flow re t α σ s τ u) (ofLex v).2
  by_cases h : (ofLex v).1 = j
  · simp only [fx, fz, h, ite_true]
    refine this.trans ?_
    cases re <;> simp
  · cases re <;> simp [fx, h]

lemma fx_smul (t : Bool) (j : Fin (P + 1)) (α : Fin m) (σ' σ : ℂ) (s τ : ℝ)
    (v : Lex (Fin (P + 1) × Lex (I ⊕ I))) :
    σ' * fx G j t α σ s τ v = fx G j t α (σ' * σ) s τ v := by
  have := congrFun (G.fv_smul t α σ' σ s τ) (ofLex v).2
  by_cases h : (ofLex v).1 = j
  · simp only [fx, h, ite_true]; exact this
  · simp [fx, h]

end one

lemma flow_vF (re : Bool) (p : FStep m P) (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ)
    (s τ u : ℝ) : flow (segA (pieceF D β G' re p)) (vF D G' j t α σ s τ) u =
      if re then vF D G' j t α σ (s + u) τ else vF D G' j t α σ s (τ + u) := by
  funext k
  have e : flow (segA (pieceF D β G' re p)) (vF D G' j t α σ s τ) u k =
      el (fx (physFam D) j t α σ s τ) (fx G' j t α σ s τ) k *
        Complex.exp (u * el (fz (physFam D) P re) (fz G' P re) k) := rfl
  rw [e]
  rcases h : ofLex k with i | i
  · have := fx_flow (physFam D) re t j α σ s τ u i
    simp only [el, h, Sum.elim_inl]
    refine this.trans ?_
    cases re <;> simp [vF, el, h]
  · have := fx_flow G' re t j α σ s τ u i
    simp only [el, h, Sum.elim_inr]
    refine this.trans ?_
    cases re <;> simp [vF, el, h]

lemma smul_vF (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ' σ : ℂ) (s τ : ℝ) :
    σ' • vF D G' j t α σ s τ = vF D G' j t α (σ' * σ) s τ := by
  funext k
  rcases h : ofLex k with i | i
  · have := fx_smul (physFam D) t j α σ' σ s τ i
    simpa [vF, el, h] using this
  · have := fx_smul G' t j α σ' σ s τ i
    simpa [vF, el, h] using this

variable {T η : ℝ} (hc : Fam.Close (physFam D) G' β T η) (hη : 0 ≤ η)
include hc hη

lemma pair_vF (re : Bool) (p : FStep m P) (j : Fin (P + 1)) (t : Bool) (α : Fin m) {σ : ℂ}
    (hσ : ‖σ‖ = 1) {s τ : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hτ : 0 ≤ τ) (hτβ : τ ≤ β)
    (hre : re = true → τ = 0) (c : Fin (segA (pieceF D β G' re p)).C) :
    ‖pair (vF D G' j t α σ s τ) ((segA (pieceF D β G' re p)).β c)‖ ≤ η := by
  have h := Fam.pair_close β hc hη re t α (dec (decF c).2).2 hσ hs hsT hτ hτβ hre
    (kk j (decF c).1 (dec (decF c).2).1)
  rw [← pair_fold, ← pair_fold] at h
  convert h using 2
  rw [pair, sum_all, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show fx (physFam D) j t α σ s τ i * -(fy (physFam D) β re _ _ _ i) = _
  rw [mul_neg]

variable (hβ : 0 ≤ β) {h : IOp m} (H : pp m * h = h * pp m)

lemma sum_nonneg_steps (l : List (FStep m P)) : 0 ≤ (l.map fun s => s.t).sum :=
  List.sum_nonneg (by intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)

lemma into_contourF (l : List (FStep m P)) : ∀ (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ)
    (s : ℝ), ‖σ‖ = 1 → 0 ≤ s → s + (l.map fun s => s.t).sum ≤ T →
    Into η (vF D G' j t α σ s 0) ((contourF D G' l h H hβ).map segA) := by
  induction l with
  | nil =>
    intro j t α σ s hσ hs hT
    simp only [List.map_nil, List.sum_nil, add_zero] at hT
    refine ⟨fun c u hu => ?_, trivial⟩
    rw [smul_vF, flow_vF, zero_add]
    exact pair_vF D G' hc hη false _ j t α (by rw [norm_mul, hσ, mul_one]; exact norm_sg _) hs hT
      hu.1 hu.2 (by simp) c
  | cons p l ih =>
    intro j t α σ s hσ hs hT
    rw [List.map_cons, List.sum_cons] at hT
    have hl := sum_nonneg_steps D G' hc hη l
    have hσ' : ‖(segA (pieceF D β G' true p)).σ * σ‖ = 1 := by
      rw [norm_mul, hσ, mul_one]; exact norm_sg _
    refine ⟨fun c u hu => ?_, ?_⟩
    · rw [smul_vF, flow_vF]
      exact pair_vF D G' hc hη true _ j t α hσ' (add_nonneg hs hu.1)
        (by have := hu.2; change u ≤ p.t at this; linarith) le_rfl hβ (fun _ => rfl) c
    · rw [smul_vF, flow_vF]
      refine ih j t α _ _ hσ' (add_nonneg hs p.t_nonneg) ?_
      show s + p.t + _ ≤ T
      linarith

omit hc hη in
lemma flow_startF (re : Bool) (p : FStep m P) (c : Fin (segA (pieceF D β G' re p)).C) (u : ℝ) :
    flow (segA (pieceF D β G' re p)) ((segA (pieceF D β G' re p)).α c) u =
      vF D G' (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1
        (if re then u else 0) (if re then 0 else u) := by
  have := flow_vF D G' (β := β) re p (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1 0 0 u
  refine Eq.trans this ?_
  cases re <;> simp

/-- **The added modes generate a small kernel on all folds.** -/
theorem kb_contourF (l : List (FStep m P)) (hT : (l.map fun s => s.t).sum ≤ T) :
    KB η ((contourF D G' l h H hβ).map segA) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hT
    refine ⟨fun c u hu => ⟨fun c' => ?_, trivial⟩, trivial⟩
    rw [flow_startF]
    exact pair_vF D G' hc hη false _ _ _ _ (by simp) le_rfl hT hu.1 hu.2 (by simp) c'
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons] at hT
    have hl := sum_nonneg_steps D G' hc hη l
    refine ⟨fun c u hu => ?_, ih (by linarith [p.t_nonneg])⟩
    have hu2 : u ≤ p.t := hu.2
    refine ⟨fun c' => ?_, ?_⟩
    · rw [flow_startF]
      exact pair_vF D G' hc hη true _ _ _ _ (by simp) hu.1 (by show u ≤ T; linarith) le_rfl hβ
        (fun _ => rfl) c'
    · rw [flow_startF]
      exact into_contourF D G' hc hη hβ H l _ _ _ _ _ (by simp) hu.1
        (by show u + _ ≤ T; linarith)

omit hc hη in
/-- The length of the contour. -/
lemma Wt_contourF (l : List (FStep m P)) : Wt ((contourF D G' l h H hβ).map segA) =
    4 * m * (P + 1) * ((l.map fun s => s.t).sum + β) := by
  have h4 : (((P + 1) * (4 * m) : ℕ) : ℝ) = 4 * m * (P + 1) := by push_cast; ring
  induction l with
  | nil =>
    show (((P + 1) * (4 * m) : ℕ) : ℝ) * β + 0 = 4 * m * (P + 1) * (0 + β)
    rw [h4]; ring
  | cons p l ih =>
    show (((P + 1) * (4 * m) : ℕ) : ℝ) * p.t + Wt ((contourF D G' l h H hβ).map segA) = _
    rw [ih, h4, List.map_cons, List.sum_cons]; ring

end ImpurityComplexity.Folds
