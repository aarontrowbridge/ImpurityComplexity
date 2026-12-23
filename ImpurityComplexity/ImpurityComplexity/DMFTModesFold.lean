import ImpurityComplexity.DMFTModesSeg
import ImpurityComplexity.DMFTModesDef

/-!
# The kernel sum along the contour

For a contour with one fold and an imaginary leg, and modes whose kernel differs from that of the
bath by `f(s, u)` in every channel, the sum of the difference over pairs of slices is at most
`m NJ(f)` up to an error that vanishes with the size of the slices (`Q_contour`). `NJ` is the norm
in `L¹(C × C)`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Exchange Sectorial MeasureTheory Set Hyb Filter
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L : ℕ} (D : DiscreteModel m L) {β : ℝ}
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- The difference of the kernels between a vector in real time and all couplings at one time. -/
noncomputable def gR (f : ℝ → ℝ → ℂ) (β s : ℝ) : ℝ := ‖f s β‖ + ‖f s 0‖
/-- The same for couplings on the imaginary leg. -/
noncomputable def gL (f : ℝ → ℝ → ℂ) (β : ℝ) (t : Bool) (s τ : ℝ) : ℝ :=
  if t then ‖f s (β - τ)‖ else ‖f s τ‖

/-- The kernel of the modes differs from that of the bath by `f` in every channel. -/
def DiffK (β : ℝ) (f : ℝ → ℝ → ℂ) : Prop := ∀ α α' s u,
  G'.K β α α' s u - (physFam D).K β α α' s u = if α = α' then f s u else 0

/-- The table of kernels. -/
noncomputable def Nt (f : ℝ → ℝ → ℂ) (β : ℝ) (re t : Bool) (s τ : ℝ) (q : Fin 4) : ℝ :=
  match t, q with
  | true, 0 => 0
  | true, 1 => ‖f s (β - τ)‖
  | true, 2 => 0
  | true, 3 => if re then ‖f s (-τ)‖ else 0
  | false, 0 => ‖f s τ‖
  | false, 1 => 0
  | false, 2 => if re then ‖f s (β + τ)‖ else 0
  | false, 3 => 0

section values
variable {f : ℝ → ℝ → ℂ} (hf : DiffK D G' β f)
include hf

lemma pair_diff (re t : Bool) (α α' : Fin m) {σ : ℂ} (hσ : ‖σ‖ = 1) (s τ : ℝ) (q : Fin 4) :
    ‖-(∑ a, (physFam D).fv t α σ s τ a * (physFam D).y β re q α' a) +
      ∑ a, G'.fv t α σ s τ a * G'.y β re q α' a‖ = if α = α' then Nt f β re t s τ q else 0 := by
  rw [Fam.pair_eq, Fam.pair_eq]
  have k1 : ∀ u, ‖-(σ * (physFam D).K β α α' s u) + σ * G'.K β α α' s u‖ =
      if α = α' then ‖f s u‖ else 0 := by
    intro u
    have : -(σ * (physFam D).K β α α' s u) + σ * G'.K β α α' s u =
        σ * (if α = α' then f s u else 0) := by rw [← hf]; ring
    rw [this, norm_mul, hσ, one_mul]; split_ifs <;> simp
  have k2 : ∀ u, ‖-(σ * (starRingEnd ℂ) ((physFam D).K β α α' s u)) +
      σ * (starRingEnd ℂ) (G'.K β α α' s u)‖ = if α = α' then ‖f s u‖ else 0 := by
    intro u
    have : -(σ * (starRingEnd ℂ) ((physFam D).K β α α' s u)) +
        σ * (starRingEnd ℂ) (G'.K β α α' s u) =
        σ * (starRingEnd ℂ) (if α = α' then f s u else 0) := by rw [← hf, map_sub]; ring
    rw [this, norm_mul, hσ, one_mul, Complex.norm_conj]; split_ifs <;> simp
  have k3 : ∀ x y : ℂ, ‖- -(σ * x) + -(σ * y)‖ = ‖-(σ * x) + σ * y‖ := by
    intro x y; rw [← norm_neg]; congr 1; ring
  cases t <;> fin_cases q
  · exact k2 τ
  · simp [Nt]
  · cases re
    · simp [Nt]
    · exact (k3 _ _).trans (k2 (β + τ))
  · simp [Nt]
  · simp [Nt]
  · exact k1 (β - τ)
  · simp [Nt]
  · cases re
    · simp [Nt]
    · exact (k3 _ _).trans (k1 (-τ))

/-- The difference of the kernels between a vector and one coupling. -/
lemma pair_w (re : Bool) (p : FStep m 0) (j : Fin (0 + 1)) (t : Bool) (α : Fin m) {σ : ℂ}
    (hσ : ‖σ‖ = 1) (s τ : ℝ) (c : Fin ((0 + 1) * (4 * m))) :
    ‖pair (vF D G' j t α σ s τ) ((wsegF D G' (β := β) re p).β c)‖ =
      if α = (dec (decF c).2).2 then Nt f β re t s τ (dec (decF c).2).1 else 0 := by
  have e1 : (wsegF D G' (β := β) re p).β c =
      if act re c then (segA (pieceF D β G' re p)).β c else 0 := rfl
  have hj : j = (decF c).1 := Fin.ext (by omega)
  have hk : kk j (decF c).1 (dec (decF c).2).1 = (dec (decF c).2).1 := by
    rw [hj]; simp [kk]
  have h := pair_diff D G' hf re t α (dec (decF c).2).2 hσ s τ
    (kk j (decF c).1 (dec (decF c).2).1)
  rw [← pair_fold, ← pair_fold, hk] at h
  have h2 : ‖pair (vF D G' j t α σ s τ) ((segA (pieceF D β G' re p)).β c)‖ =
      if α = (dec (decF c).2).2 then Nt f β re t s τ (dec (decF c).2).1 else 0 := by
    rw [← h, pair, sum_all, ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    show fx (physFam D) j t α σ s τ i * -(fy (physFam D) β re _ _ _ i) = _
    rw [mul_neg]
  rw [e1]
  by_cases ha : act re c = true
  · rw [ite_eq_left ha]; exact h2
  · rw [ite_eq_right ha, pair_zero, norm_zero]
    have hj0 : (decF c).1 = 0 := Fin.ext (by omega)
    have h3 : re = false ∧ lft (dec (decF c).2).1 = false := by
      cases re
      · simpa [act, hj0] using ha
      · simp [act] at ha
    obtain ⟨rfl, h3⟩ := h3
    split_ifs
    · revert h3
      generalize (dec (decF c).2).1 = q
      fin_cases q <;> cases t <;> simp [lft, Nt]
    · rfl

/-- The difference of the kernels between a vector and all couplings of a segment. -/
lemma gS_vF (re : Bool) (p : FStep m 0) (j : Fin (0 + 1)) (t : Bool) (α : Fin m) {σ : ℂ}
    (hσ : ‖σ‖ = 1) (s τ : ℝ) :
    gS (wsegF D G' (β := β) re p).toSeg (vF D G' j t α σ s τ) = ∑ q, Nt f β re t s τ q := by
  have e : gS (wsegF D G' (β := β) re p).toSeg (vF D G' j t α σ s τ) =
      ∑ c : Fin ((0 + 1) * (4 * m)), if α = (dec (decF c).2).2 then
        Nt f β re t s τ (dec (decF c).2).1 else 0 :=
    Finset.sum_congr rfl fun c _ => pair_w D G' hf re p j t α hσ s τ c
  rw [e]
  have e1 := (finProdFinEquiv (m := 0 + 1) (n := 4 * m)).symm.sum_comp
    fun p : Fin (0 + 1) × Fin (4 * m) =>
      if α = (dec p.2).2 then Nt f β re t s τ (dec p.2).1 else 0
  refine e1.trans ?_
  rw [Fintype.sum_prod_type]
  have e3 := (finProdFinEquiv (m := 4) (n := m)).symm.sum_comp
    fun p : Fin 4 × Fin m => if α = p.2 then Nt f β re t s τ p.1 else 0
  have e4 : ∀ j : Fin (0 + 1), (∑ c : Fin (4 * m), if α = (dec c).2 then
      Nt f β re t s τ (dec c).1 else 0) = ∑ q, Nt f β re t s τ q := fun j => by
    refine e3.trans ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun q _ => by simp
  refine (Finset.sum_congr rfl fun j _ => e4 j).trans ?_
  simp

lemma gS_real (p : FStep m 0) (j : Fin (0 + 1)) (t : Bool) (α : Fin m) {σ : ℂ}
    (hσ : ‖σ‖ = 1) (s : ℝ) :
    gS (wsegF D G' (β := β) true p).toSeg (vF D G' j t α σ s 0) = gR f β s := by
  rw [gS_vF D G' hf true p j t α hσ, Fin.sum_univ_four]
  cases t <;> simp [Nt, gR, add_comm]

lemma gS_leg (p : FStep m 0) (j : Fin (0 + 1)) (t : Bool) (α : Fin m) {σ : ℂ}
    (hσ : ‖σ‖ = 1) (s τ : ℝ) :
    gS (wsegF D G' (β := β) false p).toSeg (vF D G' j t α σ s τ) = gL f β t s τ := by
  rw [gS_vF D G' hf false p j t α hσ, Fin.sum_univ_four]
  cases t <;> simp [Nt, gL]

end values

/-! ## Along the contour -/

section contour
variable {f : ℝ → ℝ → ℂ} (hf : DiffK D G' β f) (hfc : Continuous fun p : ℝ × ℝ => f p.1 p.2)

/-- The kernel between a coupling at physical time `x` and all earlier ones. -/
noncomputable def PR (f : ℝ → ℝ → ℂ) (β : ℝ) (t : Bool) (x : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..x, gR f β y) + ∫ u in (0 : ℝ)..β, gL f β t x u
/-- The kernel between a coupling at imaginary time `y` and all earlier ones. -/
noncomputable def PL (f : ℝ → ℝ → ℂ) (β : ℝ) (t : Bool) (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, gL f β t 0 u

include hfc in
lemma cont_gR : Continuous (gR f β) := by
  have h1 : ∀ u : ℝ, Continuous fun s => f s u := fun u =>
    hfc.comp (continuous_id.prodMk continuous_const)
  exact (h1 β).norm.add (h1 0).norm

include hfc in
lemma cont_gL (t : Bool) : Continuous fun p : ℝ × ℝ => gL f β t p.1 p.2 := by
  cases t
  · simpa [gL] using hfc.norm
  · have : Continuous fun p : ℝ × ℝ => f p.1 (β - p.2) :=
      hfc.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
    simpa [gL] using this.norm

include hfc in
lemma cont_gL' (t : Bool) (s : ℝ) : Continuous (gL f β t s) :=
  (cont_gL hfc t).comp (continuous_const.prodMk continuous_id)

include hfc in
lemma cont_PR (t : Bool) : Continuous (PR f β t) := by
  have h1 := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => (cont_gR (β := β) hfc).intervalIntegrable a b) 0
  have h2 : Continuous fun x => ∫ u in (0 : ℝ)..β, gL f β t x u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (cont_gL hfc t) 0 β
  exact h1.add h2

include hfc in
lemma cont_PL (t : Bool) : Continuous (PL f β t) :=
  intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => (cont_gL' (β := β) hfc t 0).intervalIntegrable a b) 0

/-- All moduli of continuity that are needed. -/
structure Mods (f : ℝ → ℝ → ℂ) (T β ρ ε : ℝ) : Prop where
  r : Mod (gR f β) 0 T ρ ε
  l : ∀ t, ∀ s ∈ Icc 0 T, Mod (gL f β t s) 0 β ρ ε
  pr : ∀ t, Mod (PR f β t) 0 T ρ ε
  pl : ∀ t, Mod (PL f β t) 0 β ρ ε

include hfc in
lemma exists_mods (T β : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, Mods f T β ρ ε := by
  have one : ∀ {g : ℝ → ℝ} (_ : Continuous g) (q : ℝ), ∃ ρ > 0, Mod g 0 q ρ ε := by
    intro g hg q
    have hu := (isCompact_Icc (a := (0 : ℝ)) (b := q)).uniformContinuousOn_of_continuous
      hg.continuousOn
    obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    refine ⟨ρ / 2, by positivity, fun y hy y' hy' hd => ?_⟩
    have := h y hy y' hy' (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have two : ∀ t : Bool, ∃ ρ > 0, ∀ s ∈ Icc (0 : ℝ) T, Mod (gL f β t s) 0 β ρ ε := by
    intro t
    have hu := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := β))).uniformContinuousOn_of_continuous
        (cont_gL (β := β) hfc t).continuousOn
    obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    refine ⟨ρ / 2, by positivity, fun s hs y hy y' hy' hd => ?_⟩
    have := h (s, y) ⟨hs, hy⟩ (s, y') ⟨hs, hy'⟩ (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hρ (by linarith))
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  obtain ⟨a, ha, ha'⟩ := one (cont_gR (β := β) hfc) T
  obtain ⟨b, hb, hb'⟩ := two true
  obtain ⟨c, hc, hc'⟩ := two false
  obtain ⟨d, hd, hd'⟩ := one (cont_PR (β := β) hfc true) T
  obtain ⟨e, he, he'⟩ := one (cont_PR (β := β) hfc false) T
  obtain ⟨g, hg, hg'⟩ := one (cont_PL (β := β) hfc true) β
  obtain ⟨i, hi, hi'⟩ := one (cont_PL (β := β) hfc false) β
  refine ⟨min a (min b (min c (min d (min e (min g i))))), by positivity, ?_, ?_, ?_, ?_⟩
  · exact ha'.mono le_rfl le_rfl (by simp)
  · intro t s hs
    cases t
    · exact (hc' s hs).mono le_rfl le_rfl (by simp)
    · exact (hb' s hs).mono le_rfl le_rfl (by simp)
  · intro t
    cases t
    · exact he'.mono le_rfl le_rfl (by simp)
    · exact hd'.mono le_rfl le_rfl (by simp)
  · intro t
    cases t
    · exact hi'.mono le_rfl le_rfl (by simp)
    · exact hg'.mono le_rfl le_rfl (by simp)

variable {T ρ ε : ℝ} (hM : Mods f T β ρ ε) {n : ℕ} (hn : n ≠ 0) (hnT : T / n ≤ ρ) (hnβ : β / n ≤ ρ)

lemma steps_sum_nonneg (l : List (FStep m 0)) : 0 ≤ (l.map fun s => s.t).sum :=
  List.sum_nonneg (by intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)

lemma int_split {g : ℝ → ℝ} (hg : Continuous g) (a b c : ℝ) : (∫ y in a..a + (b + c), g y) =
    (∫ y in a..a + b, g y) + ∫ y in a + b..a + b + c, g y := by
  rw [← add_assoc]
  exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm

section cw
include hf hfc hM hn hnT hnβ

/-- A vector that arrives at the imaginary leg. -/
lemma cw_leg {h : IOp m} (H : pp m * h = h * pp m) (I : List (ILeg m)) :
    ∀ (j : Fin (0 + 1)) (t : Bool) (α : Fin m) (σ : ℂ) (s τ : ℝ), ‖σ‖ = 1 → 0 ≤ s → s ≤ T →
      0 ≤ τ → τ + (I.map fun i => i.t).sum ≤ β →
    cw (vF D G' j t α σ s τ)
      (allLive (sites n ((wcontourI (β := β) D G' I [] h H).map WSeg.toSeg))) ≤
      (∫ u in τ..τ + (I.map fun i => i.t).sum, gL f β t s u) + ε * (I.map fun i => i.t).sum := by
  induction I with
  | nil =>
    intro j t α σ s τ _ _ _ _ _
    show (0 : ℝ) ≤ _
    simp
  | cons i I ih =>
    intro j t α σ s τ hσ hs hsT hτ hI
    rw [List.map_cons, List.sum_cons] at hI ⊢
    have hI0 := leg_sum_nonneg I
    have hi0 := i.t_nonneg
    let p : FStep m 0 := i.step 0 h H
    have hσ' : ‖sg p.o * σ‖ = 1 := by rw [norm_mul, hσ, mul_one]; exact norm_sg _
    have ht : i.t / n ≤ ρ := (by gcongr; linarith : i.t / n ≤ β / n).trans hnβ
    have h1 := cw_seg (wsegF D G' (β := β) false p).toSeg hn
      ((wcontourI (β := β) D G' I [] h H).map WSeg.toSeg) (vF D G' j t α σ s τ)
      (cont_gL' (β := β) hfc t s) (p := τ) (ε := ε)
      (fun v _ => by rw [wflow_vF]; exact gS_leg D G' hf p j t α hσ' s (τ + v))
      ((hM.l t s ⟨hs, hsT⟩).mono hτ (by show τ + i.t ≤ β; linarith) ht)
    rw [wflow_vF] at h1
    have h2 := ih j t α _ s (τ + i.t) hσ' hs hsT (by linarith) (by linarith)
    refine (h1.trans (add_le_add le_rfl h2)).trans_eq ?_
    have hc := cont_gL' (β := β) hfc t s
    rw [int_split hc]
    show (∫ u in τ..τ + i.t, gL f β t s u) + ε * i.t + (_ + _) = _
    ring

/-- A vector that arrives from later segments in real time. -/
lemma cw_real {h : IOp m} (H : pp m * h = h * pp m) (I : List (ILeg m))
    (hI : (I.map fun i => i.t).sum = β) (l : List (FStep m 0)) :
    ∀ (j : Fin (0 + 1)) (t : Bool) (α : Fin m) (σ : ℂ) (s : ℝ), ‖σ‖ = 1 → 0 ≤ s →
      s + (l.map fun s => s.t).sum ≤ T →
    cw (vF D G' j t α σ s 0)
      (allLive (sites n ((wcontourI (β := β) D G' I l h H).map WSeg.toSeg))) ≤
      (∫ y in s..s + (l.map fun s => s.t).sum, gR f β y) +
        (∫ u in (0 : ℝ)..β, gL f β t (s + (l.map fun s => s.t).sum) u) +
        ε * ((l.map fun s => s.t).sum + β) := by
  induction l with
  | nil =>
    intro j t α σ s hσ hs hT
    simp only [List.map_nil, List.sum_nil, add_zero] at hT ⊢
    have h1 := cw_leg D G' hf hfc hM hn hnT hnβ H I j t α σ s 0 hσ hs hT le_rfl
      (by rw [zero_add, hI])
    have h2 : 0 + (I.map fun i => i.t).sum = β := by rw [zero_add, hI]
    rw [h2, hI] at h1
    refine h1.trans_eq ?_
    rw [intervalIntegral.integral_same]
    ring
  | cons p l ih =>
    intro j t α σ s hσ hs hT
    rw [List.map_cons, List.sum_cons] at hT ⊢
    have hl := steps_sum_nonneg l
    have hp0 := p.t_nonneg
    have hσ' : ‖sg p.o * σ‖ = 1 := by rw [norm_mul, hσ, mul_one]; exact norm_sg _
    have ht : p.t / n ≤ ρ := (by gcongr; linarith : p.t / n ≤ T / n).trans hnT
    have h1 := cw_seg (wsegF D G' (β := β) true p).toSeg hn
      ((wcontourI (β := β) D G' I l h H).map WSeg.toSeg) (vF D G' j t α σ s 0)
      (cont_gR (β := β) hfc) (p := s) (ε := ε)
      (fun v _ => by rw [wflow_vF]; exact gS_real D G' hf p j t α hσ' (s + v))
      (hM.r.mono hs (by show s + p.t ≤ T; linarith) ht)
    rw [wflow_vF] at h1
    have h2 := ih j t α _ (s + p.t) hσ' (by linarith) (by linarith)
    refine (h1.trans (add_le_add le_rfl h2)).trans_eq ?_
    have hc := cont_gR (β := β) hfc
    rw [int_split hc, ← add_assoc s]
    show (∫ u in s..s + p.t, gR f β u) + ε * p.t + (_ + _ + _) = _
    ring

/-! ## Pairs of slices -/

omit hf hfc hM hn hnT hnβ in
lemma start_vF (re : Bool) (p : FStep m 0) (c : Fin ((0 + 1) * (4 * m))) (ha : act re c = true) :
    (wsegF D G' (β := β) re p).toSeg.α c =
      vF D G' (decF c).1 (tyF c) (dec (decF c).2).2 1 0 0 := by
  have h1 := wflow_start D G' (β := β) re p c 0
  rw [ite_eq_left ha] at h1
  have h2 := (flow_zero (wsegF D G' (β := β) re p).toSeg
    ((wsegF D G' (β := β) re p).toSeg.α c)).symm.trans h1
  cases re <;> exact h2

variable {ζ : ℝ} (hε : 0 ≤ ε)
  (hζ : 2 * (4 * m * (ε * (T + β + 1))) + ρ * (4 * m * gR f β 0) ≤ ζ)

omit hf hfc hM hn hnT hnβ in
lemma sum_c (F : Fin 4 → ℝ) : ∑ c : Fin ((0 + 1) * (4 * m)), F (dec (decF c).2).1 =
    m * ∑ q, F q := by
  have h := sum_couplings (m := m) (P := 0) fun _ q => F q
  rw [← Fin.sum_univ_def] at h
  rw [h]; simp

omit hf hfc hM hn hnT hnβ in
lemma zeta_le {t : ℝ} (ht : t ≤ ρ) :
    2 * ((((0 + 1) * (4 * m) : ℕ) : ℝ) * (ε * (T + β + 1))) +
      t * ((((0 + 1) * (4 * m) : ℕ) : ℝ) * gR f β 0) ≤
    2 * (4 * m * (ε * (T + β + 1))) + ρ * (4 * m * gR f β 0) := by
  have h0 : 0 ≤ gR f β 0 := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1 : (((0 + 1) * (4 * m) : ℕ) : ℝ) = 4 * m := by push_cast; ring
  rw [h1]
  gcongr

include hε hζ

omit hn in
lemma start_leg {h : IOp m} (H : pp m * h = h * pp m) (hT : 0 ≤ T) (i : ILeg m) (hn : n ≠ 0)
    (I : List (ILeg m)) (hI : i.t + (I.map fun i => i.t).sum ≤ β)
    (c : Fin ((0 + 1) * (4 * m))) (ha : act false c = true) (k : ℕ) (hk : k < n) :
    cw ((wsegF D G' (β := β) false (i.step 0 h H)).α c)
      (allLive (steps (wsegF D G' (β := β) false (i.step 0 h H)).toSeg (i.t / n) k) ++
        allLive (sites n ((wcontourI (β := β) D G' I [] h H).map WSeg.toSeg))) ≤
      PL f β (tyF c) ((I.map fun i => i.t).sum + k * (i.t / n)) + ε * (T + β + 1) := by
  have hI0 := leg_sum_nonneg I
  have hi0 := i.t_nonneg
  have hτ : 0 ≤ i.t / n := div_nonneg hi0 (Nat.cast_nonneg n)
  have hn' : (n : ℝ) * (i.t / n) = i.t := by field_simp
  have hk1 : (k : ℝ) * (i.t / n) ≤ i.t := by
    calc _ ≤ (n : ℝ) * (i.t / n) := by gcongr
      _ = _ := hn'
  have hk0 : 0 ≤ (k : ℝ) * (i.t / n) := by positivity
  have ht : i.t / n ≤ ρ := (by gcongr; linarith : i.t / n ≤ β / n).trans hnβ
  have hfl : ∀ u, flow (wsegF D G' (β := β) false (i.step 0 h H)).toSeg
      ((wsegF D G' (β := β) false (i.step 0 h H)).α c) u =
        vF D G' (decF c).1 (tyF c) (dec (decF c).2).2 1 0 u := fun u => by
    rw [wflow_start, ite_eq_left ha]; rfl
  have h1 := cw_part (wsegF D G' (β := β) false (i.step 0 h H)).toSeg hτ
    (allLive (sites n ((wcontourI (β := β) D G' I [] h H).map WSeg.toSeg)))
    ((wsegF D G' (β := β) false (i.step 0 h H)).α c) (cont_gL' (β := β) hfc (tyF c) 0)
    (p := 0) (ε := ε) k
    (fun v _ => by
      rw [hfl, gS_leg D G' hf _ _ _ _ (by simp)]
      exact congrArg _ (zero_add v).symm)
    ((hM.l _ 0 ⟨le_rfl, hT⟩).mono le_rfl (by linarith) ht)
  rw [hfl] at h1
  have h2 := cw_leg D G' hf hfc hM hn hnT hnβ H I (decF c).1 (tyF c) (dec (decF c).2).2 1 0
    (k * (i.t / n)) (by simp) le_rfl hT hk0 (by linarith)
  refine (h1.trans (add_le_add le_rfl h2)).trans ?_
  have e1 : PL f β (tyF c) ((I.map fun i => i.t).sum + k * (i.t / n)) =
      (∫ y in (0 : ℝ)..0 + k * (i.t / n), gL f β (tyF c) 0 y) +
        ∫ y in k * (i.t / n)..k * (i.t / n) + (I.map fun i => i.t).sum, gL f β (tyF c) 0 y := by
    have := int_split (cont_gL' (β := β) hfc (tyF c) 0) 0 (k * (i.t / n))
      (I.map fun i => i.t).sum
    simp only [zero_add] at this ⊢
    rw [PL, add_comm, this]
  rw [e1]
  have h3 : ε * (k * (i.t / n)) + ε * (I.map fun i => i.t).sum ≤ ε * (T + β + 1) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hε
  linarith

lemma Q_leg {h : IOp m} (H : pp m * h = h * pp m) (hT : 0 ≤ T) (I : List (ILeg m)) :
    (I.map fun i => i.t).sum ≤ β →
    Q (allLive (sites n ((wcontourI (P := 0) (β := β) D G' I [] h H).map WSeg.toSeg))) ≤
      (∫ y in (0 : ℝ)..(I.map fun i => i.t).sum, m * (PL f β true y + PL f β false y)) +
        ζ * (I.map fun i => i.t).sum := by
  induction I with
  | nil =>
    intro _
    show (0 : ℝ) ≤ _
    simp
  | cons i I ih =>
    intro hI
    rw [List.map_cons, List.sum_cons] at hI ⊢
    have hI0 := leg_sum_nonneg I
    have hi0 := i.t_nonneg
    have ht : i.t / n ≤ ρ := (by gcongr; linarith : i.t / n ≤ β / n).trans hnβ
    have hβ : 0 ≤ β := by linarith
    have he : 0 ≤ ε * (T + β + 1) := by positivity
    have hε' : ε ≤ ε * (T + β + 1) := by nlinarith
    set G : Fin ((0 + 1) * (4 * m)) → ℝ → ℝ := fun c y =>
      if act false c = true then PL f β (tyF c) y else 0 with hG
    have hGc : ∀ c, Continuous (G c) := fun c => by
      by_cases ha : act false c = true
      · simpa only [hG, ha, ite_true] using cont_PL (β := β) hfc (tyF c)
      · have : G c = fun _ => 0 := by funext y; exact ite_eq_right ha
        rw [this]; exact continuous_const
    have h1 := Q_seg (wsegF D G' (β := β) false (i.step 0 h H)).toSeg hn
      ((wcontourI (P := 0) (β := β) D G' I [] h H).map WSeg.toSeg) (G := G) hGc
      (p := (I.map fun i => i.t).sum) (e := ε * (T + β + 1)) (B := gR f β 0) (ζ := ζ)
      (fun c k hk => by
        by_cases ha : act false c = true
        · simp only [hG, ha, ite_true]
          exact start_leg D G' hf hfc hM hnT hnβ hε hζ H hT i hn I hI c ha k hk
        · have h0 : (wsegF D G' (β := β) false (i.step 0 h H)).toSeg.α c = 0 := ite_eq_right ha
          refine (cw_eq_zero h0 _).le.trans (add_nonneg (le_of_eq ?_) he)
          exact (ite_eq_right ha).symm)
      (fun c => by
        by_cases ha : act false c = true
        · intro y hy y' hy' hd
          simp only [hG, ha, ite_true]
          have h3 := hM.pl (tyF c) y ⟨hI0.trans hy.1, hy.2.trans (by show _ + i.t ≤ β; linarith)⟩ y'
            ⟨hI0.trans hy'.1, hy'.2.trans (by show _ + i.t ≤ β; linarith)⟩ (hd.trans ht)
          linarith
        · intro y hy y' hy' hd
          simp only [hG, ha]
          simpa using he)
      (fun c => by
        by_cases ha : act false c = true
        · refine (congrArg (gS _) (start_vF D G' false _ c ha)).trans_le ?_
          rw [gS_leg D G' hf _ _ _ _ (by simp)]
          cases tyF c <;> simp [gL, gR]
        · have h0 : (wsegF D G' (β := β) false (i.step 0 h H)).toSeg.α c = 0 := ite_eq_right ha
          refine (gS_eq_zero _ h0).trans_le ?_
          exact add_nonneg (norm_nonneg _) (norm_nonneg _))
      ((zeta_le (T := T) (f := f) (β := β) ht).trans hζ)
    have e1 : ∀ y, ∑ c, G c y = m * (PL f β true y + PL f β false y) := fun y => by
      refine (Finset.sum_congr rfl fun c _ => ?_).trans ((sum_c (m := m) fun q =>
        if lft q = true then PL f β (Fam.ty q) y else 0).trans ?_)
      · have hj0 : (decF c).1 = 0 := Fin.ext (by omega)
        simp [hG, act, hj0, tyF]
      · rw [Fin.sum_univ_four]; simp [lft, Fam.ty]
    have h2 := ih (by linarith)
    have hc : Continuous fun y => (m : ℝ) * (PL f β true y + PL f β false y) :=
      continuous_const.mul ((cont_PL (β := β) hfc true).add (cont_PL (β := β) hfc false))
    refine (h1.trans (add_le_add le_rfl h2)).trans_eq ?_
    have e2 := int_split hc 0 (I.map fun i => i.t).sum i.t
    rw [zero_add, zero_add, add_comm _ i.t] at e2
    rw [e2]
    have e3 : (∫ y in (I.map fun i => i.t).sum..(I.map fun i => i.t).sum + i.t, ∑ c, G c y) =
        ∫ y in (I.map fun i => i.t).sum..(I.map fun i => i.t).sum + i.t,
          (m : ℝ) * (PL f β true y + PL f β false y) :=
      intervalIntegral.integral_congr fun y _ => e1 y
    show (∫ y in (I.map fun i => i.t).sum..(I.map fun i => i.t).sum + i.t, ∑ c, G c y) + ζ * i.t +
      (_ + _) = _
    rw [e3, add_comm i.t]
    ring

omit hn in
lemma start_real {h : IOp m} (H : pp m * h = h * pp m) (p : FStep m 0) (hn : n ≠ 0)
    (I : List (ILeg m)) (hI : (I.map fun i => i.t).sum = β) (l : List (FStep m 0))
    (hl : p.t + (l.map fun s => s.t).sum ≤ T)
    (c : Fin ((0 + 1) * (4 * m))) (k : ℕ) (hk : k < n) :
    cw ((wsegF D G' (β := β) true p).α c)
      (allLive (steps (wsegF D G' (β := β) true p).toSeg (p.t / n) k) ++
        allLive (sites n ((wcontourI (β := β) D G' I l h H).map WSeg.toSeg))) ≤
      PR f β (tyF c) ((l.map fun s => s.t).sum + k * (p.t / n)) + ε * (T + β + 1) := by
  have hl0 := steps_sum_nonneg l
  have hp0 := p.t_nonneg
  have hτ : 0 ≤ p.t / n := div_nonneg hp0 (Nat.cast_nonneg n)
  have hn' : (n : ℝ) * (p.t / n) = p.t := by field_simp
  have hk1 : (k : ℝ) * (p.t / n) ≤ p.t := by
    calc _ ≤ (n : ℝ) * (p.t / n) := by gcongr
      _ = _ := hn'
  have hk0 : 0 ≤ (k : ℝ) * (p.t / n) := by positivity
  have ht : p.t / n ≤ ρ := (by gcongr; linarith : p.t / n ≤ T / n).trans hnT
  have hfl : ∀ u, flow (wsegF D G' (β := β) true p).toSeg ((wsegF D G' (β := β) true p).α c) u =
        vF D G' (decF c).1 (tyF c) (dec (decF c).2).2 1 u 0 := fun u => by
    rw [wflow_start, ite_eq_left (by simp [act])]; rfl
  have h1 := cw_part (wsegF D G' (β := β) true p).toSeg hτ
    (allLive (sites n ((wcontourI (β := β) D G' I l h H).map WSeg.toSeg)))
    ((wsegF D G' (β := β) true p).α c) (cont_gR (β := β) hfc) (p := 0) (ε := ε) k
    (fun v _ => by
      rw [hfl, gS_real D G' hf _ _ _ _ (by simp)]
      exact congrArg _ (zero_add v).symm)
    (hM.r.mono le_rfl (by linarith) ht)
  rw [hfl] at h1
  have h2 := cw_real D G' hf hfc hM hn hnT hnβ H I hI l (decF c).1 (tyF c) (dec (decF c).2).2 1
    (k * (p.t / n)) (by simp) hk0 (by linarith)
  refine (h1.trans (add_le_add le_rfl h2)).trans ?_
  have e1 : PR f β (tyF c) ((l.map fun s => s.t).sum + k * (p.t / n)) =
      (∫ y in (0 : ℝ)..0 + k * (p.t / n), gR f β y) +
        (∫ y in k * (p.t / n)..k * (p.t / n) + (l.map fun s => s.t).sum, gR f β y) +
        ∫ u in (0 : ℝ)..β, gL f β (tyF c) (k * (p.t / n) + (l.map fun s => s.t).sum) u := by
    have := int_split (cont_gR (β := β) hfc) 0 (k * (p.t / n)) (l.map fun s => s.t).sum
    simp only [zero_add] at this ⊢
    rw [PR, add_comm (l.map fun s => s.t).sum, this]
  rw [e1]
  have h3 : ε * (k * (p.t / n)) + ε * ((l.map fun s => s.t).sum + β) ≤ ε * (T + β + 1) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hε
  linarith

lemma Q_real {h : IOp m} (H : pp m * h = h * pp m) (hT : 0 ≤ T) (hβ : 0 ≤ β) (I : List (ILeg m))
    (hI : (I.map fun i => i.t).sum = β) (l : List (FStep m 0)) :
    (l.map fun s => s.t).sum ≤ T →
    Q (allLive (sites n ((wcontourI (P := 0) (β := β) D G' I l h H).map WSeg.toSeg))) ≤
      (∫ x in (0 : ℝ)..(l.map fun s => s.t).sum, m * (2 * (PR f β true x + PR f β false x))) +
        (∫ y in (0 : ℝ)..β, m * (PL f β true y + PL f β false y)) +
        ζ * ((l.map fun s => s.t).sum + β) := by
  induction l with
  | nil =>
    intro _
    have h1 := Q_leg D G' hf hfc hM hn hnT hnβ hε hζ H hT I hI.le
    rw [hI] at h1
    refine h1.trans_eq ?_
    simp
  | cons p l ih =>
    intro hl
    rw [List.map_cons, List.sum_cons] at hl ⊢
    have hl0 := steps_sum_nonneg l
    have hp0 := p.t_nonneg
    have ht : p.t / n ≤ ρ := (by gcongr; linarith : p.t / n ≤ T / n).trans hnT
    have hε' : ε ≤ ε * (T + β + 1) := by nlinarith
    set G : Fin ((0 + 1) * (4 * m)) → ℝ → ℝ := fun c y => PR f β (tyF c) y with hG
    have hGc : ∀ c, Continuous (G c) := fun c => cont_PR (β := β) hfc (tyF c)
    have h1 := Q_seg (wsegF D G' (β := β) true p).toSeg hn
      ((wcontourI (β := β) D G' I l h H).map WSeg.toSeg) (G := G) hGc
      (p := (l.map fun s => s.t).sum) (e := ε * (T + β + 1)) (B := gR f β 0) (ζ := ζ)
      (fun c k hk => start_real D G' hf hfc hM hnT hnβ hε hζ H p hn I hI l hl c k hk)
      (fun c y hy y' hy' hd => by
        have h3 := hM.pr (tyF c) y ⟨hl0.trans hy.1, hy.2.trans (by show _ + p.t ≤ T; linarith)⟩ y'
            ⟨hl0.trans hy'.1, hy'.2.trans (by show _ + p.t ≤ T; linarith)⟩ (hd.trans ht)
        show PR f β (tyF c) y ≤ PR f β (tyF c) y' + _
        linarith)
      (fun c => by
        refine (congrArg (gS _) (start_vF D G' true p c (by simp [act]))).trans_le ?_
        rw [gS_real D G' hf _ _ _ _ (by simp)])
      ((zeta_le (T := T) (f := f) (β := β) ht).trans hζ)
    have e1 : ∀ y, ∑ c, G c y = m * (2 * (PR f β true y + PR f β false y)) := fun y => by
      refine (sum_c (m := m) fun q => PR f β (Fam.ty q) y).trans ?_
      rw [Fin.sum_univ_four]; simp only [Fam.ty]; ring
    have h2 := ih (by linarith)
    have hc : Continuous fun y => (m : ℝ) * (2 * (PR f β true y + PR f β false y)) :=
      continuous_const.mul (continuous_const.mul
        ((cont_PR (β := β) hfc true).add (cont_PR (β := β) hfc false)))
    refine (h1.trans (add_le_add le_rfl h2)).trans_eq ?_
    have e2 := int_split hc 0 (l.map fun s => s.t).sum p.t
    rw [zero_add, zero_add, add_comm _ p.t] at e2
    rw [e2]
    have e3 : (∫ y in (l.map fun s => s.t).sum..(l.map fun s => s.t).sum + p.t, ∑ c, G c y) =
        ∫ y in (l.map fun s => s.t).sum..(l.map fun s => s.t).sum + p.t,
          (m : ℝ) * (2 * (PR f β true y + PR f β false y)) :=
      intervalIntegral.integral_congr fun y _ => e1 y
    show (∫ y in (l.map fun s => s.t).sum..(l.map fun s => s.t).sum + p.t, ∑ c, G c y) +
      ζ * p.t + (_ + _ + _) = _
    rw [e3, add_comm p.t]
    ring

end cw

/-! ## The norm -/

lemma gR_nonneg (x : ℝ) : 0 ≤ gR f β x := add_nonneg (norm_nonneg _) (norm_nonneg _)

include hfc in
/-- The sum over all pairs is at most the norm. -/
lemma pairs_le_NJ {S : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) (hβ : 0 ≤ β) :
    (∫ x in (0 : ℝ)..S, m * (2 * (PR f β true x + PR f β false x))) +
      (∫ y in (0 : ℝ)..β, m * (PL f β true y + PL f β false y)) ≤ m * NJ T β f := by
  have c1 : ∀ s, Continuous fun u => ‖f s u‖ := fun s =>
    hfc.norm.comp (continuous_const.prodMk continuous_id)
  have c2 : ∀ s, Continuous fun u => ‖f s (β - u)‖ := fun s =>
    (c1 s).comp (continuous_const.sub continuous_id)
  have e1 : ∀ x, m * (2 * (PR f β true x + PR f β false x)) =
      m * (4 * ((∫ v in (0 : ℝ)..x, gR f β v) + ∫ u in (0 : ℝ)..β, ‖f x u‖)) := by
    intro x
    have h : (∫ u in (0 : ℝ)..β, ‖f x (β - u)‖) = ∫ u in (0 : ℝ)..β, ‖f x u‖ := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := β) (fun u => ‖f x u‖) β
      simpa using this
    simp only [PR, gL, ite_true, Bool.false_eq_true, ite_false, h]
    ring
  have e2 : ∀ y, m * (PL f β true y + PL f β false y) =
      m * ∫ u in (0 : ℝ)..y, (‖f 0 (β - u)‖ + ‖f 0 u‖) := by
    intro y
    rw [intervalIntegral.integral_add ((c2 0).intervalIntegrable _ _)
      ((c1 0).intervalIntegrable _ _)]
    simp only [PL, gL, ite_true, Bool.false_eq_true, ite_false]
  simp only [e1, e2, intervalIntegral.integral_const_mul]
  rw [← mul_add, NJ]
  have hP := (cont_PR (β := β) hfc false)
  have hi : ∀ a b, IntervalIntegrable (fun x => (∫ v in (0 : ℝ)..x, gR f β v) +
      ∫ u in (0 : ℝ)..β, ‖f x u‖) volume a b := fun a b => by
    have h : (fun x => (∫ v in (0 : ℝ)..x, gR f β v) + ∫ u in (0 : ℝ)..β, ‖f x u‖) =
        PR f β false := by funext x; simp [PR, gL]
    rw [h]; exact hP.intervalIntegrable a b
  gcongr ?_ * (?_ * ?_ + ?_)
  · exact intervalIntegral.integral_mono_interval le_rfl hS hST
      (by
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
        exact add_nonneg (intervalIntegral.integral_nonneg hx.1.le fun u _ => gR_nonneg u)
          (intervalIntegral.integral_nonneg hβ fun u _ => norm_nonneg _)) (hi 0 T)
  · exact le_rfl

include hf hfc in
/-- **The kernel sum over pairs of slices tends to `m NJ(f)`** at most, for contours of duration at
    most `T` on the fold. -/
theorem Q_contour {h : IOp m} (H : pp m * h = h * pp m) (hβ : 0 ≤ β) (I : List (ILeg m))
    (hI : (I.map fun i => i.t).sum = β) (l : List (FStep m 0)) (hl : (l.map fun s => s.t).sum ≤ T) :
    ∀ e > 0, ∀ᶠ n : ℕ in atTop,
      Q (allLive (sites n ((wcontourI (P := 0) (β := β) D G' I l h H).map WSeg.toSeg))) ≤
        m * NJ T β f + e := by
  intro e he
  have hl0 := steps_sum_nonneg l
  have hT : 0 ≤ T := hl0.trans hl
  have hB := gR_nonneg (f := f) (β := β) 0
  set A : ℝ := T + β + 1 with hA
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  set ζ : ℝ := e / A with hζ
  have hζ0 : 0 < ζ := by positivity
  obtain ⟨ρ, hρ, hM⟩ := exists_mods hfc T β
    (ε := ζ / (16 * (m + 1) * A)) (by positivity)
  set ρ' : ℝ := min ρ (ζ / (8 * (m + 1) * (gR f β 0 + 1))) with hρ'
  have hρ0 : 0 < ρ' := by positivity
  have hM' : Mods f T β ρ' (ζ / (16 * (m + 1) * A)) :=
    ⟨hM.r.mono le_rfl le_rfl (min_le_left _ _), fun t s hs => (hM.l t s hs).mono le_rfl le_rfl
      (min_le_left _ _), fun t => (hM.pr t).mono le_rfl le_rfl (min_le_left _ _),
      fun t => (hM.pl t).mono le_rfl le_rfl (min_le_left _ _)⟩
  have ev : ∀ c : ℝ, ∀ᶠ n : ℕ in atTop, c / n ≤ ρ' := fun c =>
    (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const hρ0
  filter_upwards [eventually_ne_atTop 0, ev T, ev β] with n hn h1 h2
  have h3 := Q_real D G' hf hfc hM' hn h1 h2 (ζ := ζ) (by positivity) (by
    have a1 : 2 * (4 * (m : ℝ) * (ζ / (16 * (m + 1) * A) * A)) ≤ ζ / 2 := by
      have : 2 * (4 * (m : ℝ) * (ζ / (16 * (m + 1) * A) * A)) = ζ / 2 * (m / (m + 1)) := by
        field_simp; ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    have a2 : ρ' * (4 * m * gR f β 0) ≤ ζ / 2 := by
      have b1 : ρ' * (4 * m * gR f β 0) ≤
          ζ / (8 * (m + 1) * (gR f β 0 + 1)) * (4 * (m + 1) * (gR f β 0 + 1)) := by
        gcongr
        · exact min_le_right _ _
        · linarith
        · linarith
      refine b1.trans_eq ?_
      field_simp; ring
    linarith) H hT hβ I hI l hl
  have h4 := pairs_le_NJ (m := m) hfc hl0 hl hβ
  have h5 : ζ * ((l.map fun s => s.t).sum + β) ≤ e := by
    calc _ ≤ ζ * A := by gcongr; linarith
      _ = e := by rw [hζ]; field_simp
  linarith

end contour

end ImpurityComplexity.Folds
