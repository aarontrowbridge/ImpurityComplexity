import ImpurityComplexity.ModesSparseKernel
import ImpurityComplexity.TheoremOneCost
import ImpurityComplexity.FoldsDrive

/-!
# Error of a quadrature with the length of the contour

`Lc m P T β = m (2 (P + 1) T + β)` is the number of channels times the length of the contour: the
`2 (P + 1)` branches of duration `T` and the imaginary leg. If auxiliary modes reproduce the bath
kernels up to `η`, the auxiliary correlator is within `4 η Lc²` of the correlator of the bath
(`folds_sharp`). `nodeFam z W` are the modes of an arbitrary quadrature with nodes `z` and matrix
weights `W`; `node_driven` is the error bound for a continuous bath and driven legs.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Exchange Sectorial MeasureTheory Set
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} (D : DiscreteModel m L) {β : ℝ}
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-! ## The contour with weights -/

/-- The couplings that act: all in real time, those from the left on the first fold in imaginary
    time. -/
def act (re : Bool) (c : Fin ((P + 1) * (4 * m))) : Bool :=
  re || (decide ((decF c).1 = 0) && lft (dec (decF c).2).1)

/-- Whether the coupling contains `d†`. -/
def tyF (c : Fin ((P + 1) * (4 * m))) : Bool := Fam.ty (dec (decF c).2).1

lemma clF_off (lam : Fin m → ℂ) {re : Bool} {c : Fin ((P + 1) * (4 * m))} (h : act re c = false) :
    clF lam re (decF c).1 (dec (decF c).2) = 0 := by
  cases re
  · simp only [act, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    rcases h with h | h
    · simp [clF, h]
    · have : co false (dec (decF c).2).1 = 0 := by
        revert h
        generalize (dec (decF c).2).1 = q
        fin_cases q <;> simp [lft, co]
      simp [clF, cl, this]
  · simp [act] at h

/-- The segment of the contour with the weights of its couplings. -/
noncomputable def wsegF (re : Bool) (s : FStep m P) :
    WSeg (MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))) where
  toSeg := trim (segA (pieceF D β G' re s)) (act re)
  u c := if act re c ∧ tyF c = true then 1 else 0
  v c := if act re c ∧ tyF c = false then 1 else 0
  u_nonneg c := by show (0 : ℝ) ≤ ite _ _ _; split_ifs <;> norm_num
  v_nonneg c := by show (0 : ℝ) ≤ ite _ _ _; split_ifs <;> norm_num

/-- The contour with weights. -/
noncomputable def wcontourF (l : List (FStep m P)) (h : IOp m) (H : pp m * h = h * pp m)
    (hβ : 0 ≤ β) : List (WSeg (MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J))))) :=
  l.map (wsegF D G' true) ++ [wsegF D G' false (prepF h H hβ)]

lemma D_off {re : Bool} (s : FStep m P) (c : Fin ((P + 1) * (4 * m))) (h : act re c = false) :
    (segA (pieceF D β G' re s)).D c = 0 := by
  show ext _ (clF s.lam re (decF c).1 (dec (decF c).2) • _) = 0
  rw [clF_off s.lam h, zero_smul]; exact ext_zero

lemma trimOf_wsegF (re : Bool) (s : FStep m P) :
    TrimOf (wsegF D G' (β := β) re s).toSeg (segA (pieceF D β G' re s)) :=
  ⟨act re, rfl, fun c hc => D_off D G' s c hc⟩

lemma trimOf_wcontourF (l : List (FStep m P)) (h : IOp m) (H : pp m * h = h * pp m)
    (hβ : 0 ≤ β) : List.Forall₂ TrimOf ((wcontourF D G' l h H hβ).map WSeg.toSeg)
      ((contourF D G' l h H hβ).map segA) := by
  induction l with
  | nil => exact .cons (trimOf_wsegF D G' false (prepF h H hβ)) .nil
  | cons s l ih => exact .cons (trimOf_wsegF D G' true s) ih

/-! ## The kernel between couplings -/

lemma ty_kk (j k : Fin (P + 1)) (q : Fin 4) : Fam.ty (kk j k q) = Fam.ty q := by
  unfold kk
  split_ifs
  · fin_cases q <;> rfl
  · fin_cases q <;> rfl
  · rfl

/-- Couplings of the same kind do not meet. -/
lemma pair_same {I : Type*} [Fintype I] (G : Fam I m) (re t : Bool) (α α' : Fin m) (σ : ℂ)
    (s τ : ℝ) {k : Fin 4} (hk : Fam.ty k = t) :
    ∑ q, G.fv t α σ s τ q * G.y β re k α' q = 0 := by
  rw [Fam.pair_eq]
  subst hk
  fin_cases k <;> rfl

section kernel
variable {T η : ℝ} (hc : Fam.Close (physFam D) G' β T η) (hη : 0 ≤ η)
include hc hη

lemma wpair_vF (re : Bool) (p : FStep m P) (j : Fin (P + 1)) (t : Bool) (α : Fin m) {σ : ℂ}
    (hσ : ‖σ‖ = 1) {s τ : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hτ : 0 ≤ τ) (hτβ : τ ≤ β)
    (hre : re = true → τ = 0) (c : Fin ((P + 1) * (4 * m))) :
    ‖pair (vF D G' j t α σ s τ) ((wsegF D G' (β := β) re p).β c)‖ ≤
      η * ((if t = true then 1 else 0) * (wsegF D G' (β := β) re p).v c +
        (if t = true then 0 else 1) * (wsegF D G' (β := β) re p).u c) := by
  have e1 : (wsegF D G' (β := β) re p).β c =
      if act re c then (segA (pieceF D β G' re p)).β c else 0 := rfl
  have e2 : (wsegF D G' (β := β) re p).v c = if act re c ∧ tyF c = false then 1 else 0 := rfl
  have e3 : (wsegF D G' (β := β) re p).u c = if act re c ∧ tyF c = true then 1 else 0 := rfl
  rw [e1, e2, e3]
  by_cases ha : act re c = true
  · have h1 := pair_vF D G' hc hη re p j t α hσ hs hsT hτ hτβ hre c
    by_cases ht : tyF c = t
    · -- couplings of the same kind
      have h2 : pair (vF D G' j t α σ s τ) ((segA (pieceF D β G' re p)).β c) = 0 := by
        have hk : Fam.ty (kk j (decF c).1 (dec (decF c).2).1) = t := (ty_kk _ _ _).trans ht
        have a1 := pair_same (β := β) (physFam D) re t α (dec (decF c).2).2 σ s τ hk
        have a2 := pair_same (β := β) G' re t α (dec (decF c).2).2 σ s τ hk
        rw [← pair_fold] at a1 a2
        rw [pair, sum_all]
        have b1 : ∑ i, fx (physFam D) j t α σ s τ i *
            -(fy (physFam D) β re (decF c).1 (dec (decF c).2).1 (dec (decF c).2).2 i) = 0 := by
          simp only [mul_neg, Finset.sum_neg_distrib, a1, neg_zero]
        exact (congrArg₂ (· + ·) b1 a2).trans (add_zero 0)
      simp only [ha, ite_true, h2, norm_zero]
      split_ifs <;> positivity
    · have h3 : tyF c = !t := by cases h : tyF c <;> cases t <;> simp_all
      cases t
      · simpa [ha, h3] using h1
      · simpa [ha, h3] using h1
  · have : act re c = false := by simpa using ha
    simp [this, pair_zero]

omit hc hη in
lemma wflow_vF (re : Bool) (p : FStep m P) (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ)
    (s τ u : ℝ) : flow (wsegF D G' (β := β) re p).toSeg
      ((wsegF D G' (β := β) re p).σ • vF D G' j t α σ s τ) u =
      if re then vF D G' j t α (sg p.o * σ) (s + u) τ else
        vF D G' j t α (sg p.o * σ) s (τ + u) :=
  (congrArg (fun x => flow (segA (pieceF D β G' re p)) x u)
    (smul_vF D G' j t α (sg p.o) σ s τ)).trans (flow_vF D G' re p j t α _ s τ u)

omit hc hη in
lemma wflow_start (re : Bool) (p : FStep m P) (c : Fin ((P + 1) * (4 * m))) (u : ℝ) :
    flow (wsegF D G' (β := β) re p).toSeg ((wsegF D G' (β := β) re p).α c) u =
      if act re c then vF D G' (decF c).1 (tyF c) (dec (decF c).2).2 1
        (if re then u else 0) (if re then 0 else u) else 0 := by
  by_cases ha : act re c = true
  · have e : (wsegF D G' (β := β) re p).α c = (segA (pieceF D β G' re p)).α c := ite_eq_left ha
    rw [e, ite_eq_left ha]
    exact flow_startF D G' re p c u
  · have e : (wsegF D G' (β := β) re p).α c = 0 := ite_eq_right ha
    rw [e, ite_eq_right ha]
    funext i; simp [flow]

omit hc hη in
lemma weights_on (re : Bool) (p : FStep m P) {c : Fin ((P + 1) * (4 * m))} (ha : act re c = true) :
    (wsegF D G' (β := β) re p).u c = (if tyF c = true then 1 else 0) ∧
      (wsegF D G' (β := β) re p).v c = if tyF c = true then 0 else 1 := by
  have e2 : (wsegF D G' (β := β) re p).v c = if act re c ∧ tyF c = false then 1 else 0 := rfl
  have e3 : (wsegF D G' (β := β) re p).u c = if act re c ∧ tyF c = true then 1 else 0 := rfl
  rw [e2, e3]
  cases h : tyF c <;> simp [ha]

omit hc hη in
lemma weights_off (re : Bool) (p : FStep m P) {c : Fin ((P + 1) * (4 * m))}
    (ha : ¬ act re c = true) : (wsegF D G' (β := β) re p).u c = 0 ∧
      (wsegF D G' (β := β) re p).v c = 0 := by
  have e2 : (wsegF D G' (β := β) re p).v c = if act re c ∧ tyF c = false then 1 else 0 := rfl
  have e3 : (wsegF D G' (β := β) re p).u c = if act re c ∧ tyF c = true then 1 else 0 := rfl
  rw [e2, e3]
  simp [ha]

/-- Couplings of one segment. -/
lemma wkb_seg (re : Bool) (p : FStep m P) (c c' : Fin ((P + 1) * (4 * m))) {u : ℝ} (h0 : 0 ≤ u)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (h1 : re = true → u ≤ T) (h2 : re = false → u ≤ β) :
    ‖pair (flow (wsegF D G' (β := β) re p).toSeg ((wsegF D G' (β := β) re p).α c) u)
      ((wsegF D G' (β := β) re p).β c')‖ ≤ η * ((wsegF D G' (β := β) re p).u c *
        (wsegF D G' (β := β) re p).v c' + (wsegF D G' (β := β) re p).v c *
          (wsegF D G' (β := β) re p).u c') := by
  rw [wflow_start]
  by_cases ha : act re c = true
  · obtain ⟨w1, w2⟩ := weights_on D G' (β := β) re p ha
    rw [ite_eq_left ha, w1, w2]
    cases re
    · exact wpair_vF D G' hc hη false p _ _ _ (by simp) le_rfl hT h0 (h2 rfl) (by simp) c'
    · exact wpair_vF D G' hc hη true p _ _ _ (by simp) h0 (h1 rfl) le_rfl hβ (fun _ => rfl) c'
  · obtain ⟨w1, w2⟩ := weights_off D G' (β := β) re p ha
    rw [ite_eq_right ha, w1, w2]; simp [pair]

variable (hβ : 0 ≤ β) {h : IOp m} (H : pp m * h = h * pp m)

lemma winto_contourF (l : List (FStep m P)) : ∀ (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ)
    (s : ℝ), ‖σ‖ = 1 → 0 ≤ s → s + (l.map fun s => s.t).sum ≤ T →
    WInto η (if t = true then 1 else 0) (if t = true then 0 else 1) (vF D G' j t α σ s 0)
      (wcontourF D G' l h H hβ) := by
  have hσ' : ∀ (p : FStep m P) {σ : ℂ}, ‖σ‖ = 1 → ‖sg p.o * σ‖ = 1 := fun p σ hσ => by
    rw [norm_mul, hσ, mul_one]; exact norm_sg _
  induction l with
  | nil =>
    intro j t α σ s hσ hs hT
    simp only [List.map_nil, List.sum_nil, add_zero] at hT
    let p₀ : FStep m P := prepF h H hβ
    have key : ∀ (c : Fin ((P + 1) * (4 * m))), ∀ u ∈ Set.Icc 0 β,
        ‖pair (flow (wsegF D G' (β := β) false p₀).toSeg ((wsegF D G' (β := β) false p₀).σ •
          vF D G' j t α σ s 0) u) ((wsegF D G' (β := β) false p₀).β c)‖ ≤
        η * ((if t = true then 1 else 0) * (wsegF D G' (β := β) false p₀).v c +
          (if t = true then 0 else 1) * (wsegF D G' (β := β) false p₀).u c) := fun c u hu => by
      rw [wflow_vF]
      exact wpair_vF D G' hc hη false p₀ j t α (hσ' p₀ hσ) hs hT (by linarith [hu.1])
        (by linarith [hu.2]) (by simp) c
    exact ⟨key, trivial⟩
  | cons p l ih =>
    intro j t α σ s hσ hs hT
    rw [List.map_cons, List.sum_cons] at hT
    have hl := sum_nonneg_steps D G' hc hη l
    have key : ∀ (c : Fin ((P + 1) * (4 * m))), ∀ u ∈ Set.Icc 0 p.t,
        ‖pair (flow (wsegF D G' (β := β) true p).toSeg ((wsegF D G' (β := β) true p).σ •
          vF D G' j t α σ s 0) u) ((wsegF D G' (β := β) true p).β c)‖ ≤
        η * ((if t = true then 1 else 0) * (wsegF D G' (β := β) true p).v c +
          (if t = true then 0 else 1) * (wsegF D G' (β := β) true p).u c) := fun c u hu => by
      rw [wflow_vF]
      exact wpair_vF D G' hc hη true p j t α (hσ' p hσ) (add_nonneg hs hu.1)
        (by linarith [hu.2]) le_rfl hβ (fun _ => rfl) c
    have key2 : WInto η (if t = true then 1 else 0) (if t = true then 0 else 1)
        (flow (wsegF D G' (β := β) true p).toSeg ((wsegF D G' (β := β) true p).σ •
          vF D G' j t α σ s 0) p.t) (wcontourF D G' l h H hβ) := by
      rw [wflow_vF]
      exact ih j t α _ _ (hσ' p hσ) (add_nonneg hs p.t_nonneg) (by linarith)
    exact ⟨key, key2⟩

/-- **The added modes generate a small kernel between couplings of different kinds.** -/
theorem wkb_contourF (l : List (FStep m P)) (hT : (l.map fun s => s.t).sum ≤ T) :
    WKB η (wcontourF D G' l h H hβ) := by
  have hT0 : 0 ≤ T := (sum_nonneg_steps D G' hc hη l).trans hT
  induction l with
  | nil =>
    exact ⟨fun c u hu => ⟨fun c' => wkb_seg D G' hc hη false (prepF h H hβ) c c' hu.1 hT0 hβ
      (by simp) fun _ => hu.2, trivial⟩, trivial⟩
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons] at hT
    have hl := sum_nonneg_steps D G' hc hη l
    have key : ∀ (c : Fin ((P + 1) * (4 * m))), ∀ u ∈ Set.Icc 0 p.t,
        WInto η ((wsegF D G' (β := β) true p).u c) ((wsegF D G' (β := β) true p).v c)
          (flow (wsegF D G' (β := β) true p).toSeg ((wsegF D G' (β := β) true p).α c) u)
          (wcontourF D G' l h H hβ) := fun c u hu => by
      rw [wflow_start]
      by_cases ha : act true c = true
      · obtain ⟨w1, w2⟩ := weights_on D G' (β := β) true p ha
        rw [ite_eq_left ha, w1, w2]
        exact winto_contourF D G' hc hη hβ H l _ _ _ _ _ (by simp) hu.1 (by
          show u + _ ≤ T; linarith [hu.2])
      · obtain ⟨w1, w2⟩ := weights_off D G' (β := β) true p ha
        rw [ite_eq_right ha, w1, w2]; exact WInto.zero _
    refine ⟨fun c u hu => ⟨fun c' => wkb_seg D G' hc hη true p c c' hu.1 hT0 hβ
      (fun _ => ?_) (by simp), key c u hu⟩, ih (by linarith [p.t_nonneg])⟩
    have : u ≤ p.t := hu.2
    linarith

end kernel

/-! ## The length of the contour -/

/-- The number of channels times the length of the contour. -/
noncomputable def Lc (m P : ℕ) (T β : ℝ) : ℝ := m * (2 * (P + 1) * T + β)

lemma sum_couplings (f : Fin (P + 1) → Fin 4 → ℝ) :
    ((List.finRange ((P + 1) * (4 * m))).map fun c => f (decF c).1 (dec (decF c).2).1).sum =
      m * ∑ j, ∑ q, f j q := by
  rw [← Fin.sum_univ_def]
  have e1 := (finProdFinEquiv (m := P + 1) (n := 4 * m)).symm.sum_comp
    fun p : Fin (P + 1) × Fin (4 * m) => f p.1 (dec p.2).1
  have e2 : ∀ j, ∑ c : Fin (4 * m), f j (dec c).1 = m * ∑ q, f j q := fun j => by
    have e3 := (finProdFinEquiv (m := 4) (n := m)).symm.sum_comp
      fun p : Fin 4 × Fin m => f j p.1
    refine e3.trans ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by simp
  refine e1.trans ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => e2 j

lemma weights_sum (re : Bool) (p : FStep m P) :
    ((List.finRange ((P + 1) * (4 * m))).map (wsegF D G' (β := β) re p).u).sum =
        m * (if re then 2 * (P + 1) else 1) ∧
      ((List.finRange ((P + 1) * (4 * m))).map (wsegF D G' (β := β) re p).v).sum =
        m * (if re then 2 * (P + 1) else 1) := by
  have q1 : ∀ (b : Bool) (j : Fin (P + 1)), ∑ q : Fin 4,
      (if (re || (decide (j = 0) && lft q)) = true ∧ Fam.ty q = b then (1 : ℝ) else 0) =
        if re then 2 else if j = 0 then 1 else 0 := by
    intro b j
    have l0 : lft 0 = true := rfl
    have l1 : lft 1 = true := rfl
    have l2 : lft 2 = false := rfl
    have l3 : lft 3 = false := rfl
    have t0 : Fam.ty 0 = true := rfl
    have t1 : Fam.ty 1 = false := rfl
    have t2 : Fam.ty 2 = true := rfl
    have t3 : Fam.ty 3 = false := rfl
    rw [Fin.sum_univ_four, l0, l1, l2, l3, t0, t1, t2, t3]
    cases re <;> cases b <;> by_cases h : j = 0 <;> simp [h] <;> norm_num
  have q2 : ∀ b : Bool, m * ∑ j : Fin (P + 1), ∑ q : Fin 4,
      (if (re || (decide (j = 0) && lft q)) = true ∧ Fam.ty q = b then (1 : ℝ) else 0) =
        m * (if re then 2 * (P + 1) else 1) := by
    intro b
    simp only [q1]
    cases re
    · simp
    · simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
  exact ⟨(sum_couplings (m := m) (P := P) fun j q =>
    if (re || (decide (j = 0) && lft q)) = true ∧ Fam.ty q = true then 1 else 0).trans (q2 true),
    (sum_couplings (m := m) (P := P) fun j q =>
      if (re || (decide (j = 0) && lft q)) = true ∧ Fam.ty q = false then 1 else 0).trans
        (q2 false)⟩

lemma W_wcontourF (l : List (FStep m P)) (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) :
    Wu (wcontourF D G' l h H hβ) = Lc m P (l.map fun s => s.t).sum β ∧
      Wv (wcontourF D G' l h H hβ) = Lc m P (l.map fun s => s.t).sum β := by
  induction l with
  | nil =>
    obtain ⟨h1, h2⟩ := weights_sum D G' (β := β) false (prepF (P := P) h H hβ)
    constructor
    · show ((List.finRange ((P + 1) * (4 * m))).map (wsegF D G' false _).u).sum * β + 0 = _
      rw [h1, Lc]; simp
    · show ((List.finRange ((P + 1) * (4 * m))).map (wsegF D G' false _).v).sum * β + 0 = _
      rw [h2, Lc]; simp
  | cons s l ih =>
    obtain ⟨h1, h2⟩ := weights_sum D G' (β := β) true s
    constructor
    · show ((List.finRange ((P + 1) * (4 * m))).map (wsegF D G' true s).u).sum * s.t +
        Wu (wcontourF D G' l h H hβ) = _
      rw [h1, ih.1, Lc, Lc, List.map_cons, List.sum_cons]; simp; ring
    · show ((List.finRange ((P + 1) * (4 * m))).map (wsegF D G' true s).v).sum * s.t +
        Wv (wcontourF D G' l h H hβ) = _
      rw [h2, ih.2, Lc, Lc, List.map_cons, List.sum_cons]; simp; ring

/-! ## Discrete baths -/

/-- **Theorem 1 for a discrete bath, with the length of the contour.** If the modes `G'` reproduce
    the bath kernels up to `η` and `η Lc² ≤ 1/4`, `Lc = m (2 (P + 1) T + β)`, the denominator is at
    least `e^{-β‖h₀‖}/2`, the numerator at most twice the denominator, and the auxiliary correlator
    equals the contour-ordered one up to `4 η Lc²`. -/
theorem folds_sharp {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 < β)
    (l : List (FStep m P)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T η : ℝ}
    (hT : (l.map fun s => s.t).sum ≤ T) (hη : 0 ≤ η) (hc : Fam.Close (physFam D) G' β T η)
    (hsmall : η * Lc m P T β ^ 2 ≤ 1 / 4) :
    (Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValF G' β h₀ l‖ ≤ 2 * ‖auxValF G' β h₀ ([] : List (FStep m P))‖) ∧
        ‖auxCorrF G' β h₀ l - corrF D β h₀ l‖ ≤ 4 * (η * Lc m P T β ^ 2) := by
  set W : ℝ := Lc m P T β with hW
  set p : ℝ := (heat (HW D h₀ fun _ => 1) β).trace.re with hp
  set Z : ℝ := (Zb D β)⁻¹ * p with hZ
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh _) hβ.le
  have hZpos : 0 < Z := mul_pos (inv_pos.mpr hb) hPpos
  have hs0 : ∀ l' : List (FStep m P), 0 ≤ (l'.map fun s => s.t).sum := fun l' =>
    List.sum_nonneg (by intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  have hexp : Real.exp (η * W ^ 2) - 1 ≤ 1 / 3 := by
    have := exp_sub_one_le_four_thirds (by positivity : 0 ≤ η * W ^ 2) hsmall
    linarith
  have main : ∀ l' : List (FStep m P), (∀ s ∈ l', s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
      (l'.map fun s => s.t).sum ≤ T →
      ‖auxValF G' β h₀ l' - sgnF l' * (Cw D l' * thermal D β h₀).trace‖ ≤
        Z * (Real.exp (η * W ^ 2) - 1) ∧ ‖sgnF l' * (Cw D l' * thermal D β h₀).trace‖ ≤ Z := by
    intro l' hl' hT'
    have h0 := hs0 l'
    have h1 := exchange_sharp (contourF D G' l' h₀ H hβ.le) (wcontourF D G' l' h₀ H hβ.le) hZpos.le
      hη (trimOf_wcontourF D G' l' h₀ H hβ.le) (sys_boundF D G' H hh hβ l' hl')
      (wkb_contourF D G' hc hη hβ.le H l' hT')
    rw [contourF_value, small_eq_auxF] at h1
    constructor
    · obtain ⟨w1, w2⟩ := W_wcontourF D G' l' h₀ H hβ.le
      refine h1.trans ((le_of_eq (congrArg₂ (fun x y => Z * (Real.exp (η * (x * y)) - 1))
        w1 w2)).trans ?_)
      simp only [← sq]
      have h2 : 0 ≤ Lc m P (l'.map fun s => s.t).sum β := by unfold Lc; positivity
      have h3 : Lc m P (l'.map fun s => s.t).sum β ≤ W := by rw [hW]; unfold Lc; gcongr
      gcongr
    · rw [← contourF_value D G' h₀ H hβ.le l']
      exact sys_boundF D G' H hh hβ l' hl' _ (bare_sysWord _)
  have e : ∀ l' : List (FStep m P), (Cw D l' * thermal D β h₀).trace =
      ((Zb D β : ℂ))⁻¹ * (Cw D l' * heat (HW D h₀ fun _ => 1) β).trace := by
    intro l'; rw [thermal, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hC0 : Cw D ([] : List (FStep m P)) = 1 := Cw_nil D
  have e0 : (Cw D ([] : List (FStep m P)) * thermal D β h₀).trace = (Z : ℂ) := by
    rw [e, hC0, Matrix.one_mul, him, hZ]; push_cast; rfl
  have hcorr : corrF D β h₀ l = (Cw D l * thermal D β h₀).trace / (Z : ℂ) := by
    rw [← e0, e, e, corrF, hC0, Matrix.one_mul, mul_div_mul_left]
    exact inv_ne_zero (by exact_mod_cast hb.ne')
  obtain ⟨a1, hle⟩ := main l hl hT
  have b1 : ‖auxValF G' β h₀ ([] : List (FStep m P)) - (Z : ℂ)‖ ≤
      Z * (Real.exp (η * W ^ 2) - 1) := by
    have h1 := (main [] (by simp) (by simpa using (hs0 l).trans hT)).1
    rw [e0] at h1
    have h2 : sgnF ([] : List (FStep m P)) = 1 := rfl
    rwa [h2, one_mul] at h1
  constructor
  · have hZn : ‖(Z : ℂ)‖ = Z := by rw [Complex.norm_real, Real.norm_of_nonneg hZpos.le]
    have hz3 : Z * (Real.exp (η * W ^ 2) - 1) ≤ Z * (1 / 3) :=
      mul_le_mul_of_nonneg_left hexp hZpos.le
    have c1 : 2 / 3 * Z ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ := by
      have := norm_le_norm_add_norm_sub' (Z : ℂ) (auxValF G' β h₀ ([] : List (FStep m P)))
      rw [hZn, norm_sub_rev] at this
      linarith
    have c2 : ‖auxValF G' β h₀ l‖ ≤ 4 / 3 * Z := by
      have := norm_le_norm_add_norm_sub' (auxValF G' β h₀ l)
        (sgnF l * (Cw D l * thermal D β h₀).trace)
      linarith
    have c3 := partition_lower D hβ.le hh
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨-, k2⟩ := ratio_stability (N := sgnF l * (Cw D l * thermal D β h₀).trace)
      (N_tilde := auxValF G' β h₀ l) (Z_tilde := auxValF G' β h₀ ([] : List (FStep m P))) hZpos
      (by positivity : 0 ≤ η * W ^ 2) hsmall
      (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
        exact (div_le_one hZpos).mpr hle)
      (by rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]; exact a1)
      (by rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]; exact b1)
    have e1 : auxCorrF G' β h₀ l - corrF D β h₀ l = sgnF l * (auxValF G' β h₀ l /
        auxValF G' β h₀ ([] : List (FStep m P)) -
          sgnF l * (Cw D l * thermal D β h₀).trace / (Z : ℂ)) := by
      rw [auxCorrF, hcorr]
      exact sign_out (sgnF_sq l) _ _ _
    rw [e1, norm_mul, norm_sgnF, one_mul]
    exact k2

/-! ## Arbitrary quadratures -/

variable {M : ℕ}

/-- The auxiliary modes of a quadrature with nodes `z i` and matrix weights `W i`: `m` for each
    node. -/
noncomputable def nodeFam (z : Fin M → ℂ) (W : Fin M → Matrix (Fin m) (Fin m) ℂ) :
    Fam (Lex (Fin M × Fin m)) m where
  w k := z (ofLex k).1
  a α k := if α = (ofLex k).2 then 1 else 0
  b α k := W (ofLex k).1 (ofLex k).2 α

lemma nodeFam_K (z : Fin M → ℂ) (W : Fin M → Matrix (Fin m) (Fin m) ℂ) (β : ℝ) (α α' : Fin m)
    (s u : ℝ) : (nodeFam z W).K β α α' s u =
      (∑ i, (gu β u (z i) * Complex.exp (-Complex.I * z i * s)) • W i) α α' := by
  have h1 : (nodeFam z W).K β α α' s u = ∑ q : Fin M × Fin m,
      (if α = q.2 then 1 else 0) * W q.1 q.2 α' *
        (gu β u (z q.1) * Complex.exp (-Complex.I * z q.1 * s)) := rfl
  rw [h1, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single α (fun γ _ hγ => by simp [hγ.symm]) (by simp)]
  rw [Matrix.smul_apply, smul_eq_mul]
  simp; ring

/-- **An `ε`-quadrature** for the density `Γ` up to time `T` (eq:quadrature): nodes `z i` and matrix
    weights `W i` that reproduce `J(s, u) = ∫ g_u(ω) e^{-iωs} Γ(ω) dω` up to `ε` for `0 ≤ s ≤ T` and
    `0 ≤ u ≤ β`. -/
def IsNodeQuad (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (β T ε : ℝ) (z : Fin M → ℂ)
    (W : Fin M → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ s u : ℝ, 0 ≤ s → s ≤ T → 0 ≤ u → u ≤ β →
    ‖KΓ Γ β s u - ∑ i, (gu β u (z i) * Complex.exp (-Complex.I * z i * s)) • W i‖ ≤ ε

/-- A rule for scalar functions is a quadrature with the weights `w Γ(z)`. -/
lemma IsQuad.node {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {β T ε : ℝ} {q : List (ℂ × ℂ)}
    (h : IsQuad Γ β T ε q) :
    IsNodeQuad Γ β T ε (fun i : Fin q.length => (q.get i).1)
      fun i => (q.get i).2 • Γ (q.get i).1 := by
  intro s u hs hsT hu huβ
  have h2 : ruleSum q (fun z => (gu β u z * Complex.exp (-Complex.I * z * s)) • Γ z) =
      ∑ i, (gu β u (q.get i).1 * Complex.exp (-Complex.I * (q.get i).1 * s)) •
        ((q.get i).2 • Γ (q.get i).1) := by
    have h3 : q = List.ofFn q.get := (List.ofFn_get q).symm
    conv_lhs => rw [h3]
    rw [ruleSum_ofFn]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [← h2]; exact h s u hs hsT hu huβ

section continuous
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {T ε ε' δ ℓ : ℝ} {z : Fin M → ℂ}
  {W : Fin M → Matrix (Fin m) (Fin m) ℂ} {h₀ : IOp m}

lemma IsNodeQuad.close {D : DiscreteModel m L} (hq : IsNodeQuad Γ β T ε z W)
    (hD : Approximates D Γ β T ε') : Fam.Close (physFam D) (nodeFam z W) β T (ε + ε') := by
  intro α α' s u hs hsT hu huβ
  have a1 := hD α α' s u hs hsT hu huβ
  have a2 : ‖KΓ Γ β s u α α' - (nodeFam z W).K β α α' s u‖ ≤ ε := by
    rw [nodeFam_K, ← Matrix.sub_apply]
    exact (norm_apply_le_l2_opNorm _ α α').trans (hq s u hs hsT hu huβ)
  calc _ = ‖((nodeFam z W).K β α α' s u - KΓ Γ β s u α α') +
        (KΓ Γ β s u α α' - (physFam D).K β α α' s u)‖ := by congr 1; ring
    _ ≤ ε + ε' := norm_add_le_of_le (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])

/-- **Error bound for an arbitrary quadrature, with drives.** Let the quadrature reproduce the
    kernels of a positive integrable density up to `ε`, and `4 ε Lc² < 1`, `Lc = m (2 (P + 1) T +
    β)`. The auxiliary correlator with `N` constant steps for each leg equals the one of the
    continuous bath up to `4 ε Lc² + 4 (P + 1) ℓ (1 + b) T²/N`, where `b` depends only on `Γ`. The
    denominator is at least `e^{-β‖h₀‖}/2`, the numerator at most twice as large. -/
theorem node_driven (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hβ : 0 < β) (hT : 0 ≤ T) (hq : IsNodeQuad Γ β T ε z W) (hε : 0 ≤ ε)
    (h1 : 4 * (ε * Lc m P T β ^ 2) < 1) (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    (hℓ : 0 ≤ ℓ) {l : List (FLeg m P)} (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) {c : ℂ} (hc : IsDrivenCorrF Γ β T h₀ l c) {N : ℕ}
    (hN : N ≠ 0) :
    (Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF (nodeFam z W) β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValF (nodeFam z W) β h₀ (l.flatMap (FLeg.refine N))‖ ≤
        2 * ‖auxValF (nodeFam z W) β h₀ ([] : List (FStep m P))‖) ∧
      ‖auxCorrF (nodeFam z W) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤
        4 * (ε * Lc m P T β ^ 2) + 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) := by
  have key : ∀ κ > 0,
      (Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF (nodeFam z W) β h₀ ([] : List (FStep m P))‖ ∧
        ‖auxValF (nodeFam z W) β h₀ (l.flatMap (FLeg.refine N))‖ ≤
          2 * ‖auxValF (nodeFam z W) β h₀ ([] : List (FStep m P))‖) ∧
      ‖auxCorrF (nodeFam z W) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤
        4 * (ε * Lc m P T β ^ 2) + 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) + κ := by
    intro κ hκ
    obtain ⟨r1, r2⟩ := refine_okF hN l hl
    obtain ⟨e, he, h⟩ := exists_err (Lc m P T β) (show 0 < min (κ / 2) (1 - 4 *
      (ε * Lc m P T β ^ 2)) from lt_min (by positivity) (by linarith))
    obtain ⟨e', he', h'⟩ := hc (κ / 2) (by positivity)
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T)
      (lt_min he (lt_min he' one_pos))
    obtain ⟨U, hU⟩ := exists_props D hℓ hl
    have b1 := h.trans (min_le_left _ _)
    have b2 := h.trans (min_le_right _ _)
    have hD' := hD.mono (min_le_right _ _)
    obtain ⟨a1, a2⟩ := folds_sharp D (nodeFam z W) H hh hβ (l.flatMap (FLeg.refine N)) r1
      (r2.trans_le hlT) (by positivity) (hq.close (hD.mono (min_le_left _ _))) (by linarith)
    have a3 := h' L D (hD'.mono (min_le_left _ _)) U hU
    have a4 := corrD_sub_le D hβ.le hℓ (v_le_bΓ hi hβ.le hT hD' (min_le_right _ _)) hN hh hl hlT hU
    rw [norm_sub_rev] at a4
    refine ⟨a1, ?_⟩
    have t1 := norm_sub_le_norm_sub_add_norm_sub
      (auxCorrF (nodeFam z W) β h₀ (l.flatMap (FLeg.refine N)))
      (corrF D β h₀ (l.flatMap (FLeg.refine N))) c
    have t2 := norm_sub_le_norm_sub_add_norm_sub (corrF D β h₀ (l.flatMap (FLeg.refine N)))
      (corrD D β h₀ l U) c
    linarith
  exact ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun κ hκ => (key κ hκ).2⟩

end continuous

end ImpurityComplexity.Folds
