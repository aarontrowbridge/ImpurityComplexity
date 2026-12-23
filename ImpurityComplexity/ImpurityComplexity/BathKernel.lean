import ImpurityComplexity.BathContour

/-!
# The kernel along the contour

If the auxiliary family reproduces the bath kernels up to `η`, the modes added in `segA` generate a
kernel bounded by `η` along the whole contour (`kb_contour`).
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix ModeWords DiscreteModel
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {m L : ℕ} (D : DiscreteModel m L) {β : ℝ}
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- The preparation of the thermal state of the Hamiltonian with impurity part `h` and undriven
    couplings. -/
def prep (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) : Step m where
  h := h
  lam := fun _ => 1
  t := β
  A := 1
  left := true
  o := false
  h_even := H
  lam_le := by simp
  t_nonneg := hβ
  A_par := by simp [sg]

/-- The contour: real-time segments, latest first, after the preparation. -/
noncomputable def contour (l : List (Step m)) (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) :
    List (Piece' (setup D β) (Lex (J ⊕ J))) :=
  l.map (piece D β G' true) ++ [piece D β G' false (prep h H hβ)]

/-- An evolved vector on the physical copy and the auxiliary modes. -/
noncomputable def vv (t : Bool) (α : Fin m) (σ : ℂ) (s τ : ℝ) : All (Two L) (Lex (J ⊕ J)) → ℂ :=
  el ((physFam D).fv t α σ s τ) (G'.fv t α σ s τ)

lemma flow_vv (re : Bool) (p : Step m) (t : Bool) (α : Fin m) (σ : ℂ) (s τ u : ℝ) :
    flow (segA (piece D β G' re p)) (vv D G' t α σ s τ) u =
      if re then vv D G' t α σ (s + u) τ else vv D G' t α σ s (τ + u) := by
  have h1 := (physFam D).fv_flow re t α σ s τ u
  have h2 := G'.fv_flow re t α σ s τ u
  funext k
  rcases h : ofLex k with i | i
  · have := congrFun h1 i
    have e : flow (segA (piece D β G' re p)) (vv D G' t α σ s τ) u k =
      (physFam D).fv t α σ s τ i * Complex.exp (u * (physFam D).z re i) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inl]; rfl
    rw [e]; refine this.trans ?_
    cases re <;> simp [vv, el, h]
  · have := congrFun h2 i
    have e : flow (segA (piece D β G' re p)) (vv D G' t α σ s τ) u k =
      G'.fv t α σ s τ i * Complex.exp (u * G'.z re i) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inr]; rfl
    rw [e]; refine this.trans ?_
    cases re <;> simp [vv, el, h]

lemma smul_vv (t : Bool) (α : Fin m) (σ' σ : ℂ) (s τ : ℝ) :
    σ' • vv D G' t α σ s τ = vv D G' t α (σ' * σ) s τ := by
  funext k
  rcases h : ofLex k with i | i
  · have := congrFun ((physFam D).fv_smul t α σ' σ s τ) i
    simpa [vv, el, h] using this
  · have := congrFun (G'.fv_smul t α σ' σ s τ) i
    simpa [vv, el, h] using this

variable {T η : ℝ} (hc : Fam.Close (physFam D) G' β T η) (hη : 0 ≤ η)
include hc hη

lemma pair_vv (re : Bool) (p : Step m) (t : Bool) (α : Fin m) {σ : ℂ} (hσ : ‖σ‖ = 1) {s τ : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hτ : 0 ≤ τ) (hτβ : τ ≤ β) (hre : re = true → τ = 0)
    (c : Fin (segA (piece D β G' re p)).C) :
    ‖pair (vv D G' t α σ s τ) ((segA (piece D β G' re p)).β c)‖ ≤ η := by
  have h := Fam.pair_close β hc hη re t α (dec c).2 hσ hs hsT hτ hτβ hre (dec c).1
  convert h using 2
  rw [pair, sum_all, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show (physFam D).fv t α σ s τ i * -((physFam D).y β re _ _ i) = _
  rw [mul_neg]

variable (hβ : 0 ≤ β) {h : IOp m} (H : pp m * h = h * pp m)

lemma into_contour (l : List (Step m)) : ∀ (t : Bool) (α : Fin m) (σ : ℂ) (s : ℝ), ‖σ‖ = 1 → 0 ≤ s →
    s + (l.map Step.t).sum ≤ T →
    Into η (vv D G' t α σ s 0) ((contour D G' l h H hβ).map segA) := by
  induction l with
  | nil =>
    intro t α σ s hσ hs hT
    simp only [List.map_nil, List.sum_nil, add_zero] at hT
    refine ⟨fun c u hu => ?_, trivial⟩
    rw [smul_vv, flow_vv, zero_add]
    exact pair_vv D G' hc hη false _ t α (by rw [norm_mul, hσ, mul_one]; exact norm_sg _) hs hT hu.1
      hu.2 (by simp) c
  | cons p l ih =>
    intro t α σ s hσ hs hT
    rw [List.map_cons, List.sum_cons] at hT
    have hl : 0 ≤ (l.map Step.t).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
    have hσ' : ‖(segA (piece D β G' true p)).σ * σ‖ = 1 := by
      rw [norm_mul, hσ, mul_one]; exact norm_sg _
    refine ⟨fun c u hu => ?_, ?_⟩
    · rw [smul_vv, flow_vv]
      exact pair_vv D G' hc hη true _ t α hσ' (add_nonneg hs hu.1)
        (by have := hu.2; change u ≤ p.t at this; linarith) le_rfl hβ (fun _ => rfl) c
    · rw [smul_vv, flow_vv]
      refine ih t α _ _ hσ' (add_nonneg hs p.t_nonneg) ?_
      show s + p.t + _ ≤ T
      linarith

omit hc hη in
lemma flow_start (re : Bool) (p : Step m) (c : Fin (segA (piece D β G' re p)).C) (u : ℝ) :
    flow (segA (piece D β G' re p)) ((segA (piece D β G' re p)).α c) u =
      vv D G' (Fam.ty (dec c).1) (dec c).2 1 (if re then u else 0) (if re then 0 else u) := by
  have := flow_vv D G' (β := β) re p (Fam.ty (dec c).1) (dec c).2 1 0 0 u
  refine Eq.trans this ?_
  cases re <;> simp

/-- **The added modes generate a small kernel.** -/
theorem kb_contour (l : List (Step m)) (hT : (l.map Step.t).sum ≤ T) : KB η ((contour D G' l h H hβ).map segA) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hT
    refine ⟨fun c u hu => ⟨fun c' => ?_, trivial⟩, trivial⟩
    rw [flow_start]
    exact pair_vv D G' hc hη false _ _ _ (by simp) le_rfl hT hu.1 hu.2 (by simp) c'
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons] at hT
    have hl : 0 ≤ (l.map Step.t).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
    refine ⟨fun c u hu => ?_, ih (by linarith [p.t_nonneg])⟩
    have hu2 : u ≤ p.t := hu.2
    refine ⟨fun c' => ?_, ?_⟩
    · rw [flow_start]
      exact pair_vv D G' hc hη true _ _ _ (by simp) hu.1 (by show u ≤ T; linarith) le_rfl hβ
        (fun _ => rfl) c'
    · rw [flow_start]
      exact into_contour D G' hc hη hβ H l _ _ _ _ (by simp) hu.1 (by show u + _ ≤ T; linarith)

omit hc hη in
/-- The length of the contour. -/
lemma Wt_contour (l : List (Step m)) : Wt ((contour D G' l h H hβ).map segA) =
    4 * m * ((l.map Step.t).sum + β) := by
  have h4 : ((4 * m : ℕ) : ℝ) = 4 * m := by push_cast; ring
  induction l with
  | nil =>
    show ((4 * m : ℕ) : ℝ) * β + 0 = 4 * m * (0 + β)
    rw [h4]; ring
  | cons p l ih =>
    show ((4 * m : ℕ) : ℝ) * p.t + Wt ((contour D G' l h H hβ).map segA) = _
    rw [ih, h4, List.map_cons, List.sum_cons]; ring

end ImpurityComplexity.Exchange
