import ImpurityComplexity.ContourDeformation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tools for analytic sectorial densities

`seg_rule`: the circle rule on a straight segment of the complex plane.
`trapezoid`: Cauchy's theorem for the trapezoid between the axis and a lowered segment.
`count`: panels of length `(σ/48) max(d, h)` cover `[-R, R]` after `O(log (R/h))` steps.
-/

namespace ImpurityComplexity.AnalyticSectorial

open Complex Finset Metric CircleRule MeasureTheory Sectorial

section Segments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The integral of `f` along the segment from `p` to `q`. -/
noncomputable def seg (f : ℂ → E) (p q : ℂ) : E := ∫ t in (0 : ℝ)..1, (q - p) • f (p + t * (q - p))

lemma norm_seg_le {f : ℂ → E} {p q : ℂ} {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f (p + t * (q - p))‖ ≤ B) : ‖seg f p q‖ ≤ ‖q - p‖ * B := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => (q - p) • f (p + t * (q - p))) (C := ‖q - p‖ * B) (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB t ⟨ht.1.le, ht.2⟩) (norm_nonneg _))
  simpa [seg] using this

variable [CompleteSpace E]

/-- **The circle rule on a short segment.** The nodes lie on the circle of radius `r`. -/
lemma seg_rule {c q : ℂ} {r : ℝ} (hr : 0 < r) (hq : ‖q - c‖ ≤ r / 2) {N : ℕ} (hN : N ≠ 0) :
    ∃ l : List (ℂ × ℂ), l.length = N ∧ (∀ p ∈ l, p.1 ∈ closedBall c (2 * r)) ∧
      ∀ (f : ℂ → E) (B : ℝ), (∀ z ∈ closedBall c (2 * r), ‖f z‖ ≤ B) →
        mass f l ≤ 2 * ‖q - c‖ * B ∧ (DifferentiableOn ℂ f (closedBall c (2 * r)) →
          ‖seg f c q - ruleSum l f‖ ≤ 6 * B * (1 / 2) ^ N * ‖q - c‖) := by
  let γ : ℝ → ℂ := fun t => c + t * (q - c)
  have hγ : Continuous γ := by fun_prop
  have hnear : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t - c‖ ≤ r / 2 := by
    intro t ht
    have : γ t - c = t * (q - c) := by simp [γ]
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hq
  have hell : ∀ i, Continuous fun t => ell c r N i (γ t) := by
    intro i; unfold ell; fun_prop
  let g : Fin N → ℂ × ℂ := fun i =>
    (node c r N i, ∫ t in (0 : ℝ)..1, (q - c) * ell c r N i (γ t))
  have hnode : ∀ i, node c r N i ∈ closedBall c (2 * r) := fun i => by
    rw [mem_closedBall, dist_node c hr.le]; linarith
  refine ⟨List.ofFn g, by simp, ?_, fun f B hB => ⟨?_, fun hf => ?_⟩⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hnode i
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB c (by simp [hr.le]))
    rw [mass_ofFn]
    have hw : ∀ i : Fin N, ‖(g i).2‖ ≤ ∫ t in (0 : ℝ)..1, ‖q - c‖ * ‖ell c r N i (γ t)‖ := by
      intro i
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
      simp only [norm_mul]
    calc ∑ i, ‖(g i).2‖ * ‖f (g i).1‖
        ≤ ∑ i : Fin N, (∫ t in (0 : ℝ)..1, ‖q - c‖ * ‖ell c r N i (γ t)‖) * B := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul (hw i) (hB _ (hnode i)) (norm_nonneg _) ((norm_nonneg _).trans (hw i))
      _ = (∫ t in (0 : ℝ)..1, ∑ i : Fin N, ‖q - c‖ * ‖ell c r N i (γ t)‖) * B := by
          rw [← Finset.sum_mul, intervalIntegral.integral_finsetSum]
          exact fun i _ => (continuous_const.mul (hell i).norm).intervalIntegrable _ _
      _ ≤ (∫ _t in (0 : ℝ)..1, 2 * ‖q - c‖) * B := by
          gcongr
          refine intervalIntegral.integral_mono_on zero_le_one ?_ (by simp) fun t ht => ?_
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => ‖ell c r N i _‖), mul_comm]
            exact mul_le_mul_of_nonneg_right (sum_norm_ell_le hr hN (hnear t ht)) (norm_nonneg _)
      _ = 2 * ‖q - c‖ * B := by simp
  · have hcont : ContinuousOn (fun t => f (γ t)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine hf.continuousOn.comp hγ.continuousOn fun x hx => ?_
      rw [mem_closedBall, dist_eq_norm]; linarith [hnear x hx]
    rw [ruleSum_ofFn]
    have e1 : ∑ i, (g i).2 • f (g i).1 = ∫ t in (0 : ℝ)..1, (q - c) •
        ∑ i ∈ range N, ell c r N i (γ t) • f (node c r N i) :=
      sum_integral_smul hell (q - c) (fun i => f (node c r N i)) 0 1
    rw [e1, seg, ← intervalIntegral.integral_sub]
    · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun t => (q - c) • f (γ t) - (q - c) •
          ∑ i ∈ range N, ell c r N i (γ t) • f (node c r N i))
        (C := ‖q - c‖ * (6 * B * (1 / 2) ^ N)) (fun x hx => by
          rw [Set.uIoc_of_le zero_le_one] at hx
          rw [← smul_sub, norm_smul]
          gcongr
          exact circle_rule hr hf hB hN (hnear x ⟨hx.1.le, hx.2⟩))
      refine h.trans (le_of_eq ?_)
      rw [sub_zero, abs_one]; ring
    · exact (hcont.const_smul _).intervalIntegrable
    · refine Continuous.intervalIntegrable ?_ _ _
      fun_prop

lemma seg_eq {U : Set ℂ} (hU : Convex ℝ U) {f Φ : ℂ → E} (hf : ContinuousOn f U)
    (hΦ : ∀ z ∈ U, HasDerivAt Φ (f z) z) {p q : ℂ} (hp : p ∈ U) (hq : q ∈ U) :
    seg f p q = Φ q - Φ p := by
  have hm : ∀ t ∈ Set.uIcc (0 : ℝ) 1, p + t * (q - p) ∈ U := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have := hU.add_smul_sub_mem hp hq ht
    simpa using this
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Φ (p + t * (q - p)))
      ((q - p) • f (p + t * (q - p))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => p + t * (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (q - p)).const_add p
    exact (hΦ _ (hm t ht)).scomp t h1
  rw [seg, intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · simp
  · exact (continuousOn_const.smul (hf.comp (by fun_prop) hm)).intervalIntegrable

/-- **Cauchy's theorem for one trapezoid.** -/
lemma trapezoid {U : Set ℂ} (hU : Convex ℝ U) (ho : IsOpen U) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f U) {x y : ℝ} {p q : ℂ} (hx : (x : ℂ) ∈ U) (hy : (y : ℂ) ∈ U)
    (hp : p ∈ U) (hq : q ∈ U) :
    ∫ t in x..y, f t = seg f x p - seg f y q + seg f p q := by
  obtain ⟨Φ, hΦ⟩ := exists_primitive hU ho hf
  have hc := hf.continuousOn
  rw [seg_eq hU hc hΦ hx hp, seg_eq hU hc hΦ hy hq, seg_eq hU hc hΦ hp hq]
  have hm : ∀ t ∈ Set.uIcc x y, (t : ℂ) ∈ U := by
    intro t ht
    have h1 : Convex ℝ ((fun t : ℝ => (t : ℂ)) ⁻¹' U) := hU.is_linear_preimage
      ⟨fun a b => by push_cast; ring, fun a b => by simp⟩
    exact h1.ordConnected.uIcc_subset hx hy ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Φ t)
    (fun t ht => ((hΦ _ (hm t ht)).scomp t (hasDerivAt_id t).ofReal_comp).congr_deriv (by simp))]
  · abel
  · exact (hc.comp (by fun_prop) hm).intervalIntegrable

end Segments

/-! ## The panels -/

variable {S : Finset ℝ} {σ h R : ℝ}

/-- `max (d x) h`. -/
noncomputable def mm (S : Finset ℝ) (h x : ℝ) : ℝ := max (dS S x) h

lemma mm_pos (hh : 0 < h) (x : ℝ) : 0 < mm S h x := hh.trans_le (le_max_right _ _)

lemma mm_lip (x y : ℝ) : mm S h x ≤ mm S h y + |x - y| := by
  have h1 := dS_lip S x y
  have h2 := abs_nonneg (x - y)
  have h3 := le_max_left (dS S y) h
  have h4 := le_max_right (dS S y) h
  unfold mm
  exact max_le (by linarith) (by linarith)

lemma mm_cont : Continuous (mm S h) := by
  unfold mm dS; exact (continuous_infDist_pt _).max continuous_const

/-- Ends of the panels. -/
noncomputable def pt (S : Finset ℝ) (σ h R : ℝ) : ℕ → ℝ
  | 0 => -R
  | n + 1 => pt S σ h R n + σ / 48 * mm S h (pt S σ h R n)

lemma pt_succ (n : ℕ) :
    pt S σ h R (n + 1) = pt S σ h R n + σ / 48 * mm S h (pt S σ h R n) := rfl

lemma pt_le_succ (hσ : 0 < σ) (hh : 0 < h) (n : ℕ) : pt S σ h R n ≤ pt S σ h R (n + 1) := by
  have := mm_pos (S := S) hh (pt S σ h R n)
  rw [pt_succ]; linarith [show 0 < σ / 48 * mm S h (pt S σ h R n) by positivity]

lemma le_pt (hσ : 0 < σ) (hh : 0 < h) (n : ℕ) : -R ≤ pt S σ h R n :=
  monotone_nat_of_le_succ (pt_le_succ (S := S) (R := R) hσ hh) (Nat.zero_le n)

lemma inv_cont (hh : 0 < h) : Continuous fun t => (mm S h t)⁻¹ :=
  mm_cont.inv₀ fun t => (mm_pos hh t).ne'

/-- Every panel adds at least `σ/96` to `∫ dt / max(d, h)`. -/
lemma steps_le (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hh : 0 < h) (n : ℕ) :
    n * (σ / 96) ≤ ∫ t in (-R)..(pt S σ h R n), (mm S h t)⁻¹ := by
  induction n with
  | zero => simp [pt]
  | succ n ih =>
    have hi : ∀ u v, IntervalIntegrable (fun t => (mm S h t)⁻¹) volume u v :=
      fun u v => (inv_cont hh).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (pt S σ h R n)) (hi _ _)]
    set x := pt S σ h R n with hx
    have hm := mm_pos (S := S) hh x
    have hle : x ≤ pt S σ h R (n + 1) := pt_le_succ hσ hh n
    have : σ / 96 ≤ ∫ t in x..(pt S σ h R (n + 1)), (mm S h t)⁻¹ := by
      have h1 : ∫ _t in x..(pt S σ h R (n + 1)), (2 * mm S h x)⁻¹ = σ / 96 := by
        rw [intervalIntegral.integral_const, pt_succ, ← hx, smul_eq_mul]
        field_simp; ring
      rw [← h1]
      refine intervalIntegral.integral_mono_on hle (by simp) (hi _ _) fun t ht => ?_
      have h2 := mm_lip (S := S) (h := h) t x
      rw [pt_succ, ← hx] at ht
      rw [abs_of_nonneg (by linarith [ht.1])] at h2
      have h3 : σ / 48 * mm S h x ≤ mm S h x := mul_le_of_le_one_left hm.le (by linarith)
      exact inv_anti₀ (mm_pos hh t) (by linarith [ht.2])
    push_cast; linarith

lemma inv_mm_le (hS : S.Nonempty) (hh : 0 < h) (t : ℝ) :
    (mm S h t)⁻¹ ≤ ∑ s ∈ S, 2 * (|t - s| + h)⁻¹ := by
  obtain ⟨s, hs, h1⟩ := S.finite_toSet.isCompact.exists_infDist_eq_dist
    (Finset.coe_nonempty.mpr hS) t
  rw [Real.dist_eq] at h1
  refine le_trans ?_ (Finset.single_le_sum (f := fun s => 2 * (|t - s| + h)⁻¹)
    (fun _ _ => by positivity) hs)
  show (max (infDist t S) h)⁻¹ ≤ 2 * (|t - s| + h)⁻¹
  rw [h1]
  have h2 : 0 < |t - s| + h := by positivity
  rw [← div_eq_mul_inv, inv_le_comm₀ (lt_max_of_lt_right hh) (by positivity), inv_div]
  linarith [le_max_left |t - s| h, le_max_right |t - s| h]

lemma integral_one (hR : 0 < R) (hh : 0 < h) {s : ℝ} (hs : |s| ≤ R) :
    ∫ t in (-R)..R, 2 * (|t - s| + h)⁻¹ ≤ 4 * Real.log ((2 * R + h) / h) := by
  have hc : Continuous fun t : ℝ => 2 * (|t| + h)⁻¹ :=
    continuous_const.mul ((continuous_abs.add continuous_const).inv₀
      fun t => (add_pos_of_nonneg_of_pos (abs_nonneg _) hh).ne')
  have hi : ∀ u v, IntervalIntegrable (fun t : ℝ => 2 * (|t| + h)⁻¹) volume u v :=
    fun u v => hc.intervalIntegrable _ _
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  rw [intervalIntegral.integral_comp_sub_right (fun t => 2 * (|t| + h)⁻¹) s]
  have e : ∫ t in (0 : ℝ)..(2 * R), 2 * (|t| + h)⁻¹ = 2 * Real.log ((2 * R + h) / h) := by
    have : ∫ t in (0 : ℝ)..(2 * R), 2 * (|t| + h)⁻¹ = ∫ t in (0 : ℝ)..(2 * R), 2 * (t + h)⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp only [abs_of_nonneg ht.1]
    rw [this, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t => t⁻¹) h, zero_add,
      integral_inv_of_pos hh (by linarith)]
  have e' : ∫ t in (-(2 * R))..0, 2 * (|t| + h)⁻¹ = 2 * Real.log ((2 * R + h) / h) := by
    rw [← e]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 2 * R)
      (fun t : ℝ => 2 * (|t| + h)⁻¹)
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  calc _ ≤ ∫ t in (-(2 * R))..(2 * R), 2 * (|t| + h)⁻¹ := by
        refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
          (Filter.Eventually.of_forall fun t => ?_) (hi _ _)
        show 0 ≤ 2 * (|t| + h)⁻¹
        positivity
    _ = 4 * Real.log ((2 * R + h) / h) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 _), e, e']; ring

/-- **Number of panels.** -/
lemma count (hS : S.Nonempty) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hh : 0 < h) (hR : 0 < R)
    (hSR : ∀ s ∈ S, |s| ≤ R) {n : ℕ} (hn : pt S σ h R n ≤ R) :
    n * (σ / 96) ≤ #S * (4 * Real.log ((2 * R + h) / h)) := by
  have hi : ∀ s, Continuous fun t : ℝ => 2 * (|t - s| + h)⁻¹ := fun s =>
    continuous_const.mul (((continuous_id.sub continuous_const).abs.add continuous_const).inv₀
      fun t => (add_pos_of_nonneg_of_pos (abs_nonneg _) hh).ne')
  calc _ ≤ ∫ t in (-R)..(pt S σ h R n), (mm S h t)⁻¹ := steps_le hσ hσ1 hh n
    _ ≤ ∫ t in (-R)..R, (mm S h t)⁻¹ :=
        intervalIntegral.integral_mono_interval le_rfl (le_pt hσ hh n) hn
          (Filter.Eventually.of_forall fun t => (inv_pos.mpr (mm_pos hh t)).le)
          ((inv_cont hh).intervalIntegrable _ _)
    _ ≤ ∫ t in (-R)..R, ∑ s ∈ S, 2 * (|t - s| + h)⁻¹ :=
        intervalIntegral.integral_mono_on (by linarith) ((inv_cont hh).intervalIntegrable _ _)
          ((continuous_finsetSum _ fun s _ => hi s).intervalIntegrable _ _)
          fun t _ => inv_mm_le hS hh t
    _ = ∑ s ∈ S, ∫ t in (-R)..R, 2 * (|t - s| + h)⁻¹ :=
        intervalIntegral.integral_finsetSum fun s _ => (hi s).intervalIntegrable _ _
    _ ≤ ∑ _s ∈ S, 4 * Real.log ((2 * R + h) / h) :=
        Finset.sum_le_sum fun s hs => integral_one hR hh (hSR s hs)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The first end beyond `R`. -/
lemma exists_last (hS : S.Nonempty) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hh : 0 < h) (hR : 0 < R)
    (hSR : ∀ s ∈ S, |s| ≤ R) : ∃ n : ℕ, R < pt S σ h R n ∧ (∀ i < n, pt S σ h R i ≤ R) ∧
      (n : ℝ) ≤ 96 / σ * (#S * (4 * Real.log ((2 * R + h) / h))) + 1 := by
  classical
  set B := (#S : ℝ) * (4 * Real.log ((2 * R + h) / h)) with hB
  have key : ∀ n : ℕ, pt S σ h R n ≤ R → (n : ℝ) ≤ 96 / σ * B := fun n hn => by
    have := count hS hσ hσ1 hh hR hSR hn
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; linarith
  have hex : ∃ n : ℕ, R < pt S σ h R n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (96 / σ * B)
    exact ⟨n, not_le.mp fun h => absurd (key n h) (not_le.mpr hn)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_lt.mp (Nat.find_min hex hi), ?_⟩
  have h0 : Nat.find hex ≠ 0 := fun h0 => by
    have := Nat.find_spec hex
    rw [h0] at this
    simp only [pt] at this
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have := key k (not_lt.mp (Nat.find_min hex (by omega)))
  rw [hk]; push_cast; linarith

end ImpurityComplexity.AnalyticSectorial
