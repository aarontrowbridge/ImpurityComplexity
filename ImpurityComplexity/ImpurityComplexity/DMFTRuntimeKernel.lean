import ImpurityComplexity.DMFTRuntimeLeg

/-!
# The auxiliary model with operators on the imaginary leg

`folds_leg`: if auxiliary modes reproduce the kernels of a discrete bath up to `η`, the auxiliary
correlator with operators on the real folds and on the imaginary leg equals the correlator of
impurity and bath up to `4 η Lc²`, `Lc = m (2 (P + 1) T + β)`, for `β ≥ 0`. This is `folds_sharp`
with operators at all points of the contour.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory Arith Set
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} {β : ℝ} (D : DiscreteModel m L)
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- The contour with weights. -/
noncomputable def wcontourI (I : List (ILeg m)) (l : List (FStep m P)) (h : IOp m)
    (H : pp m * h = h * pp m) :
    List (WSeg (MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J))))) :=
  l.map (wsegF D G' true) ++ I.map fun i => wsegF D G' false (i.step P h H)

lemma trimOf_wcontourI (I : List (ILeg m)) (l : List (FStep m P)) (h : IOp m)
    (H : pp m * h = h * pp m) :
    List.Forall₂ TrimOf ((wcontourI (β := β) D G' I l h H).map WSeg.toSeg)
      ((contourI (β := β) D G' I l h H).map segA) := by
  induction l with
  | nil =>
    induction I with
    | nil => exact .nil
    | cons i I ih => exact .cons (trimOf_wsegF D G' false (i.step P h H)) ih
  | cons s l ih => exact .cons (trimOf_wsegF D G' true s) ih

lemma leg_sum_nonneg (I : List (ILeg m)) : 0 ≤ (I.map fun i => i.t).sum :=
  List.sum_nonneg (by intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)

section kernel
variable {T η : ℝ} (hc : Fam.Close (physFam D) G' β T η) (hη : 0 ≤ η)
include hc hη

/-- A vector that arrives at the imaginary leg. -/
lemma winto_leg {h : IOp m} (H : pp m * h = h * pp m) (I : List (ILeg m)) :
    ∀ (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ) (s τ : ℝ), ‖σ‖ = 1 → 0 ≤ s → s ≤ T →
      0 ≤ τ → τ + (I.map fun i => i.t).sum ≤ β →
    WInto η (if t = true then 1 else 0) (if t = true then 0 else 1) (vF D G' j t α σ s τ)
      (wcontourI (β := β) D G' I [] h H) := by
  induction I with
  | nil => intro j t α σ s τ _ _ _ _ _; trivial
  | cons i I ih =>
    intro j t α σ s τ hσ hs hsT hτ hI
    rw [List.map_cons, List.sum_cons] at hI
    have hI0 := leg_sum_nonneg I
    let p : FStep m P := i.step P h H
    have hσ' : ‖sg p.o * σ‖ = 1 := by rw [norm_mul, hσ, mul_one]; exact norm_sg _
    have key : ∀ (c : Fin ((P + 1) * (4 * m))), ∀ u ∈ Set.Icc 0 i.t,
        ‖pair (flow (wsegF D G' (β := β) false p).toSeg ((wsegF D G' (β := β) false p).σ •
          vF D G' j t α σ s τ) u) ((wsegF D G' (β := β) false p).β c)‖ ≤
        η * ((if t = true then 1 else 0) * (wsegF D G' (β := β) false p).v c +
          (if t = true then 0 else 1) * (wsegF D G' (β := β) false p).u c) := fun c u hu => by
      rw [wflow_vF]
      exact wpair_vF D G' hc hη false p j t α hσ' hs hsT (add_nonneg hτ hu.1)
        (by linarith [hu.2]) (by simp) c
    have key2 : WInto η (if t = true then 1 else 0) (if t = true then 0 else 1)
        (flow (wsegF D G' (β := β) false p).toSeg ((wsegF D G' (β := β) false p).σ •
          vF D G' j t α σ s τ) i.t) (wcontourI (β := β) D G' I [] h H) := by
      rw [wflow_vF]
      exact ih j t α _ _ _ hσ' hs hsT (add_nonneg hτ i.t_nonneg) (by linarith)
    exact ⟨key, key2⟩

lemma winto_contourI (hβ : 0 ≤ β) {h : IOp m} (H : pp m * h = h * pp m) (I : List (ILeg m))
    (hI : (I.map fun i => i.t).sum = β) (l : List (FStep m P)) :
    ∀ (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ) (s : ℝ), ‖σ‖ = 1 → 0 ≤ s →
      s + (l.map fun s => s.t).sum ≤ T →
    WInto η (if t = true then 1 else 0) (if t = true then 0 else 1) (vF D G' j t α σ s 0)
      (wcontourI (β := β) D G' I l h H) := by
  induction l with
  | nil =>
    intro j t α σ s hσ hs hT
    simp only [List.map_nil, List.sum_nil, add_zero] at hT
    exact winto_leg D G' hc hη H I j t α σ s 0 hσ hs hT le_rfl (by rw [zero_add, hI])
  | cons p l ih =>
    intro j t α σ s hσ hs hT
    rw [List.map_cons, List.sum_cons] at hT
    have hl := sum_nonneg_steps D G' hc hη l
    have hσ' : ‖sg p.o * σ‖ = 1 := by rw [norm_mul, hσ, mul_one]; exact norm_sg _
    have key : ∀ (c : Fin ((P + 1) * (4 * m))), ∀ u ∈ Set.Icc 0 p.t,
        ‖pair (flow (wsegF D G' (β := β) true p).toSeg ((wsegF D G' (β := β) true p).σ •
          vF D G' j t α σ s 0) u) ((wsegF D G' (β := β) true p).β c)‖ ≤
        η * ((if t = true then 1 else 0) * (wsegF D G' (β := β) true p).v c +
          (if t = true then 0 else 1) * (wsegF D G' (β := β) true p).u c) := fun c u hu => by
      rw [wflow_vF]
      exact wpair_vF D G' hc hη true p j t α hσ' (add_nonneg hs hu.1)
        (by linarith [hu.2]) le_rfl hβ (fun _ => rfl) c
    have key2 : WInto η (if t = true then 1 else 0) (if t = true then 0 else 1)
        (flow (wsegF D G' (β := β) true p).toSeg ((wsegF D G' (β := β) true p).σ •
          vF D G' j t α σ s 0) p.t) (wcontourI (β := β) D G' I l h H) := by
      rw [wflow_vF]
      exact ih j t α _ _ hσ' (add_nonneg hs p.t_nonneg) (by linarith)
    exact ⟨key, key2⟩

/-- **The added modes generate a small kernel**, with operators on the imaginary leg. -/
theorem wkb_contourI (hβ : 0 ≤ β) {h : IOp m} (H : pp m * h = h * pp m) (I : List (ILeg m))
    (hI : (I.map fun i => i.t).sum = β) (l : List (FStep m P))
    (hT : (l.map fun s => s.t).sum ≤ T) : WKB η (wcontourI (β := β) D G' I l h H) := by
  have hT0 : 0 ≤ T := (sum_nonneg_steps D G' hc hη l).trans hT
  induction l with
  | nil =>
    have key : ∀ I : List (ILeg m), (I.map fun i => i.t).sum ≤ β →
        WKB η (wcontourI (P := P) (β := β) D G' I [] h H) := by
      intro I
      induction I with
      | nil => intro _; trivial
      | cons i I ih =>
        intro hI
        rw [List.map_cons, List.sum_cons] at hI
        have hI0 := leg_sum_nonneg I
        let p : FStep m P := i.step P h H
        have key : ∀ (c : Fin ((P + 1) * (4 * m))), ∀ u ∈ Set.Icc 0 i.t,
            WInto η ((wsegF D G' (β := β) false p).u c) ((wsegF D G' (β := β) false p).v c)
              (flow (wsegF D G' (β := β) false p).toSeg ((wsegF D G' (β := β) false p).α c) u)
              (wcontourI (β := β) D G' I [] h H) := fun c u hu => by
          rw [wflow_start]
          by_cases ha : act false c = true
          · obtain ⟨w1, w2⟩ := weights_on D G' (β := β) false p ha
            rw [ite_eq_left ha, w1, w2]
            exact winto_leg D G' hc hη H I _ _ _ _ _ _ (by simp) le_rfl hT0 hu.1 (by
              show u + _ ≤ β; linarith [hu.2])
          · obtain ⟨w1, w2⟩ := weights_off D G' (β := β) false p ha
            rw [ite_eq_right ha, w1, w2]; exact WInto.zero _
        exact ⟨fun c u hu => ⟨fun c' => wkb_seg D G' hc hη false p c c' hu.1 hT0 hβ
          (by simp) (fun _ => by have : u ≤ i.t := hu.2; linarith), key c u hu⟩,
          ih (by linarith [i.t_nonneg])⟩
    exact key I hI.le
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons] at hT
    have hl := sum_nonneg_steps D G' hc hη l
    have key : ∀ (c : Fin ((P + 1) * (4 * m))), ∀ u ∈ Set.Icc 0 p.t,
        WInto η ((wsegF D G' (β := β) true p).u c) ((wsegF D G' (β := β) true p).v c)
          (flow (wsegF D G' (β := β) true p).toSeg ((wsegF D G' (β := β) true p).α c) u)
          (wcontourI (β := β) D G' I l h H) := fun c u hu => by
      rw [wflow_start]
      by_cases ha : act true c = true
      · obtain ⟨w1, w2⟩ := weights_on D G' (β := β) true p ha
        rw [ite_eq_left ha, w1, w2]
        exact winto_contourI D G' hc hη hβ H I hI l _ _ _ _ _ (by simp) hu.1 (by
          show u + _ ≤ T; linarith [hu.2])
      · obtain ⟨w1, w2⟩ := weights_off D G' (β := β) true p ha
        rw [ite_eq_right ha, w1, w2]; exact WInto.zero _
    refine ⟨fun c u hu => ⟨fun c' => wkb_seg D G' hc hη true p c c' hu.1 hT0 hβ
      (fun _ => ?_) (by simp), key c u hu⟩, ih (by linarith [p.t_nonneg])⟩
    have : u ≤ p.t := hu.2
    linarith

end kernel

lemma W_wcontourI (I : List (ILeg m)) (l : List (FStep m P)) (h : IOp m)
    (H : pp m * h = h * pp m) : Wu (wcontourI (β := β) D G' I l h H) =
        Lc m P (l.map fun s => s.t).sum (I.map fun i => i.t).sum ∧
      Wv (wcontourI (β := β) D G' I l h H) =
        Lc m P (l.map fun s => s.t).sum (I.map fun i => i.t).sum := by
  induction l with
  | nil =>
    induction I with
    | nil =>
      constructor
      · show (0 : ℝ) = _
        simp [Lc]
      · show (0 : ℝ) = _
        simp [Lc]
    | cons i I ih =>
      obtain ⟨h1, h2⟩ := weights_sum D G' (β := β) false (i.step P h H)
      constructor
      · show ((List.finRange ((P + 1) * (4 * m))).map (wsegF D G' false _).u).sum * i.t +
          Wu (wcontourI (P := P) (β := β) D G' I [] h H) = _
        rw [h1, ih.1, Lc, Lc, List.map_cons, List.sum_cons]; simp; ring
      · show ((List.finRange ((P + 1) * (4 * m))).map (wsegF D G' false _).v).sum * i.t +
          Wv (wcontourI (P := P) (β := β) D G' I [] h H) = _
        rw [h2, ih.2, Lc, Lc, List.map_cons, List.sum_cons]; simp; ring
  | cons s l ih =>
    obtain ⟨h1, h2⟩ := weights_sum D G' (β := β) true s
    constructor
    · show ((List.finRange ((P + 1) * (4 * m))).map (wsegF D G' true s).u).sum * s.t +
        Wu (wcontourI (β := β) D G' I l h H) = _
      rw [h1, ih.1, Lc, Lc, List.map_cons, List.sum_cons]; simp; ring
    · show ((List.finRange ((P + 1) * (4 * m))).map (wsegF D G' true s).v).sum * s.t +
        Wv (wcontourI (β := β) D G' I l h H) = _
      rw [h2, ih.2, Lc, Lc, List.map_cons, List.sum_cons]; simp; ring

lemma small_eq_auxI (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) (I : List (ILeg m))
    (l : List (FStep m P)) : (MS (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ
      (full ((contourI (β := β) D G' I l h₀ H).map segS)) = auxValI G' β h₀ I l := by
  have e : full ((contourI (β := β) D G' I l h₀ H).map segS) = auxProdI G' β h₀ I l := by
    induction l with
    | nil =>
      induction I with
      | nil => rfl
      | cons i I ih =>
        have : full ((contourI (P := P) (β := β) D G' (i :: I) [] h₀ H).map segS) =
          ext _ (dr (sp (pp m)) i.o (0 : Fin (P + 1)) (eo i.A true i.o)) *
            exp ((i.t : ℂ) • auxGenF G' P β false h₀ fun _ => 1) *
            full ((contourI (P := P) (β := β) D G' I [] h₀ H).map segS) := rfl
        rw [this, ih]; rfl
    | cons s l ih =>
      have : full ((contourI (β := β) D G' I (s :: l) h₀ H).map segS) =
        ext _ (dr (sp (pp m)) s.o s.fold (eo s.A s.left s.o)) *
          exp ((s.t : ℂ) • auxGenF G' P β true s.h s.lam) *
          full ((contourI (β := β) D G' I l h₀ H).map segS) := rfl
      rw [this, ih]; rfl
  rw [e, auxValI]
  show fn (vac _ (rr (Occ m L) (P + 1) ᵥ* JF D β P)) _ _ = _
  rw [rr_JF]; rfl

/-! ## The error -/

/-- The correlator of impurity and bath with operators at any points of the contour, in the thermal
    state of `H(h₀)`. -/
noncomputable def corrI (β : ℝ) (h₀ : IOp m) (I : List (ILeg m)) (l : List (FStep m P)) : ℂ :=
  (Cw D l * Wleg D h₀ I).trace / (heat (HW D h₀ fun _ => 1) β).trace

/-- **Theorem 1 for a discrete bath with operators on the imaginary leg.** If the modes `G'`
    reproduce the bath kernels up to `η` and `η Lc² ≤ 1/4`, the denominator is at least
    `e^{-β‖h₀‖}/2`, the numerator at most twice the denominator, and the auxiliary correlator equals
    the contour-ordered one up to `4 η Lc²`. -/
theorem folds_leg {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 ≤ β)
    (I : List (ILeg m)) (hI : (I.map fun i => i.t).sum = β) (hA : ∀ i ∈ I, ‖i.A‖ ≤ 1)
    (l : List (FStep m P)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T η : ℝ}
    (hT : (l.map fun s => s.t).sum ≤ T) (hη : 0 ≤ η) (hc : Fam.Close (physFam D) G' β T η)
    (hsmall : η * Lc m P T β ^ 2 ≤ 1 / 4) :
    (Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValI G' β h₀ I l‖ ≤ 2 * ‖auxValF G' β h₀ ([] : List (FStep m P))‖) ∧
        ‖sgnF l * (auxValI G' β h₀ I l / auxValF G' β h₀ ([] : List (FStep m P))) -
          corrI D β h₀ I l‖ ≤ 4 * (η * Lc m P T β ^ 2) := by
  set W : ℝ := Lc m P T β with hW
  set p : ℝ := (heat (HW D h₀ fun _ => 1) β).trace.re with hp
  set Z : ℝ := (Zb D β)⁻¹ * p with hZ
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh _) hβ
  have hZpos : 0 < Z := mul_pos (inv_pos.mpr hb) hPpos
  have hs0 : ∀ l' : List (FStep m P), 0 ≤ (l'.map fun s => s.t).sum := fun l' =>
    List.sum_nonneg (by intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  have hexp : Real.exp (η * W ^ 2) - 1 ≤ 1 / 3 := by
    have := exp_sub_one_le_four_thirds (by positivity : 0 ≤ η * W ^ 2) hsmall
    linarith
  have main : ∀ (I' : List (ILeg m)) (l' : List (FStep m P)), (I'.map fun i => i.t).sum = β →
      (∀ i ∈ I', ‖i.A‖ ≤ 1) → (∀ s ∈ l', s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
      (l'.map fun s => s.t).sum ≤ T →
      ‖auxValI G' β h₀ I' l' - sgnF l' * (Cw D l' * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I')).trace‖ ≤
        Z * (Real.exp (η * W ^ 2) - 1) ∧
      ‖sgnF l' * (Cw D l' * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I')).trace‖ ≤ Z := by
    intro I' l' hI' hA' hl' hT'
    have h0 := hs0 l'
    have h1 := exchange_sharp (contourI (β := β) D G' I' l' h₀ H)
      (wcontourI (β := β) D G' I' l' h₀ H) hZpos.le hη (trimOf_wcontourI D G' I' l' h₀ H)
      (sys_boundI D G' H hh I' hI' hA' l' hl') (wkb_contourI D G' hc hη hβ H I' hI' l' hT')
    rw [contourI_value D G' h₀ H I' hI', small_eq_auxI] at h1
    constructor
    · obtain ⟨w1, w2⟩ := W_wcontourI (β := β) D G' I' l' h₀ H
      rw [hI'] at w1 w2
      refine h1.trans ((le_of_eq (congrArg₂ (fun x y => Z * (Real.exp (η * (x * y)) - 1))
        w1 w2)).trans ?_)
      simp only [← sq]
      have h2 : 0 ≤ Lc m P (l'.map fun s => s.t).sum β := by unfold Lc; positivity
      have h3 : Lc m P (l'.map fun s => s.t).sum β ≤ W := by rw [hW]; unfold Lc; gcongr
      gcongr
    · rw [← contourI_value D G' h₀ H I' hI' l']
      exact sys_boundI D G' H hh I' hI' hA' l' hl' _ (bare_sysWord _)
  have e : ∀ (I' : List (ILeg m)) (l' : List (FStep m P)),
      (Cw D l' * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I')).trace =
      ((Zb D β : ℂ))⁻¹ * (Cw D l' * Wleg D h₀ I').trace := by
    intro I' l'; rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hC0 : Cw D ([] : List (FStep m P)) = 1 := Cw_nil D
  have e0 : (Cw D ([] : List (FStep m P)) *
      (((Zb D β : ℂ))⁻¹ • Wleg D h₀ [ILeg.idle m hβ])).trace = (Z : ℂ) := by
    rw [e, hC0, Matrix.one_mul, Wleg_idle, him, hZ]; push_cast; rfl
  have hcorr : corrI D β h₀ I l =
      (Cw D l * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I)).trace / (Z : ℂ) := by
    rw [← e0, e, e, corrI, hC0, Matrix.one_mul, Wleg_idle, mul_div_mul_left]
    exact inv_ne_zero (by exact_mod_cast hb.ne')
  obtain ⟨a1, hle⟩ := main I l hI hA hl hT
  have b1 : ‖auxValF G' β h₀ ([] : List (FStep m P)) - (Z : ℂ)‖ ≤
      Z * (Real.exp (η * W ^ 2) - 1) := by
    have h1 := (main [ILeg.idle m hβ] [] (by simp [ILeg.idle]) (by
      intro i hi
      rw [List.mem_singleton.mp hi]
      exact norm_one_matrix_le) (by simp) (by simpa using (hs0 l).trans hT)).1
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
    have c2 : ‖auxValI G' β h₀ I l‖ ≤ 4 / 3 * Z := by
      have := norm_le_norm_add_norm_sub' (auxValI G' β h₀ I l)
        (sgnF l * (Cw D l * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I)).trace)
      linarith
    have c3 := partition_lower D hβ hh
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨-, k2⟩ := ratio_stability
      (N := sgnF l * (Cw D l * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I)).trace)
      (N_tilde := auxValI G' β h₀ I l) (Z_tilde := auxValF G' β h₀ ([] : List (FStep m P))) hZpos
      (by positivity : 0 ≤ η * W ^ 2) hsmall
      (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
        exact (div_le_one hZpos).mpr hle)
      (by rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]; exact a1)
      (by rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]; exact b1)
    have e1 : sgnF l * (auxValI G' β h₀ I l / auxValF G' β h₀ ([] : List (FStep m P))) -
        corrI D β h₀ I l = sgnF l * (auxValI G' β h₀ I l /
        auxValF G' β h₀ ([] : List (FStep m P)) -
          sgnF l * (Cw D l * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I)).trace / (Z : ℂ)) := by
      rw [hcorr]
      exact sign_out (sgnF_sq l) _ _ _
    rw [e1, norm_mul, norm_sgnF, one_mul]
    exact k2

end ImpurityComplexity.Folds
