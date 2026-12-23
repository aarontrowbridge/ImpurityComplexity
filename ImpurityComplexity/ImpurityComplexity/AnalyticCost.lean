import ImpurityComplexity.SmoothCost
import ImpurityComplexity.FoldsAnalytic

/-!
# The number of operations in Theorem 1, analytic sectorial densities

`quadrature_reg` is the quadrature lemma for analytic sectorial densities with the nodes in the
region `|Im ω| < |Re ω|` or `β |Im ω| < π/2`, where the thermal factors are bounded by `2`.
`theorem_one_cost_analytic`: one program computes the correlators of the continuous bath up to
`2δ` with `M ≤ K [log(2 + β) + log log(W/δ)] log(W/δ)` nodes in at most
`d³ ((J + 1)(P + 1)(1 + B) W/δ)^K` operations, `d = 4^((P + 1) m (M + 1))`.
`theorem_one_cost_analytic_smooth` is the same for Lipschitz drives with `n (N + 1)` steps. The
`_exp` versions bound the counts by `(W/δ)^(K (P + 1) [log(2 + β) + log log(W/δ)])` times
`((J + 1)(1 + B))^K`, resp. `((n + 1)(1 + B)(1 + ℓ))^K`.
-/

/-! ## The quadrature lemma with the region of the nodes -/

namespace ImpurityComplexity.AnalyticSectorial

open Complex Finset Metric CircleRule MeasureTheory Sectorial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {Γ : ℂ → E} {S : Finset ℝ} {σ h₀ C c β h ρ : ℝ}

namespace IsAnalyticSectorial
variable (G : IsAnalyticSectorial Γ S σ h₀ C c)
include G

/-- `panel` with the nodes in the region where the thermal factors are bounded. -/
lemma panel_reg (hh : 0 < h) (hh0 : h ≤ h₀) (hβ : 0 ≤ β) (hβh : β * h ≤ Real.pi / 2)
    (hρ : ∀ s ∈ S, |s| ≤ ρ) {N : ℕ} (hN : N ≠ 0) {x x' : ℝ} (hx' : x' = x + σ / 48 * mm S h x) :
    ∃ l : List (ℂ × ℂ), l.length = N ∧
      (∀ p ∈ l, p.1 ∈ adom S σ h₀ ∧ p.1.im < 0 ∧ ‖p.1‖ ≤ |x| + mm S h x ∧
        (|p.1.im| < |p.1.re| ∨ β * |p.1.im| < Real.pi / 2)) ∧
      mass Γ l ≤ 3 * AA h₀ C c ρ * ∫ t in x..x', wt c t ∧
      ∀ F, AdmB β F → ‖(∫ t in x..x', F (t : ℂ) • Γ t) - (seg (fun z => F z • Γ z) x (low S σ h x) -
        seg (fun z => F z • Γ z) x' (low S σ h x')) - ruleSum l (fun z => F z • Γ z)‖ ≤
          18 * AA h₀ C c ρ * (1 / 2) ^ N * ∫ t in x..x', wt c t := by
  have hσ := G.σ_pos
  have hσ1 := G.σ_le
  have hA := G.AA_nonneg (ρ := ρ)
  set A := AA h₀ C c ρ with hAdef
  set m := mm S h x with hm
  have hm0 : 0 < m := mm_pos hh x
  have hs : 0 < σ * m := by positivity
  have hsm : σ * m ≤ m := mul_le_of_le_one_left hm0.le hσ1
  have hxx : x ≤ x' := by rw [hx']; linarith
  set r := σ * m / 16 with hr
  have hr0 : 0 < r := by positivity
  set p := low S σ h x with hp
  set q := low S σ h x' with hq
  have hpre : p.re = x := rfl
  have hpim : p.im = -(σ / 2 * m) := rfl
  have hqre : q.re = x' := rfl
  have hqim : q.im = -(σ / 2 * mm S h x') := rfl
  have hl := mm_lip (S := S) (h := h) x' x
  have hl' := mm_lip (S := S) (h := h) x x'
  rw [abs_sub_comm] at hl'
  rw [show |x' - x| = σ / 48 * m by rw [hx', add_sub_cancel_left, abs_of_pos (by positivity)],
    ← hm] at hl hl'
  have hm' := mm_pos (S := S) hh x'
  have k1 : σ * mm S h x' ≤ σ * m + σ * (1 / 48 * m) := by
    rw [← mul_add]; gcongr; linarith
  have k2 : σ * m ≤ σ * mm S h x' + σ * (1 / 48 * m) := by
    rw [← mul_add]; gcongr; linarith
  have k3 : σ * (1 / 48 * m) = σ * m / 48 := by ring
  rw [k3] at k1 k2
  have hqp : ‖q - p‖ ≤ 3 / 2 * (x' - x) := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have h0 : x' - x = σ / 48 * m := by rw [hx', add_sub_cancel_left]
    rw [sub_re, sub_im, hpre, hpim, hqre, hqim, abs_of_nonneg (by linarith : 0 ≤ x' - x)]
    have : |-(σ / 2 * mm S h x') - -(σ / 2 * m)| ≤ σ * m / 96 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  -- the box around the panel
  have hball : ∀ z ∈ closedBall p (2 * r), |z.re - x| ≤ m / 8 ∧ |z.im| ≤ 3 / 4 * σ * m ∧
      z.im < 0 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := (abs_re_le_norm _).trans hz
    have h2 := (abs_im_le_norm _).trans hz
    rw [sub_re, hpre] at h1
    rw [sub_im, hpim] at h2
    obtain ⟨h3, h4⟩ := abs_le.mp h2
    refine ⟨by linarith, ?_, by linarith⟩
    rw [abs_le]; constructor <;> linarith
  have hbox := fun z hz => box (β := β) (x := x) (z := z) G.zero_mem hσ hσ1 hh hh0 hβ hβh
    (hball z hz).1 (hball z hz).2.1
  -- the smallest value of the majorant
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hxx)
    (wt_cont c).continuousOn
  have hB : ∀ z ∈ closedBall p (2 * r), ‖Γ z‖ ≤ A * wt c t₀ := fun z hz =>
    G.norm_le hρ hh0 (hbox z hz).1 (hball z hz).1 (by
      rw [← hm, abs_of_nonneg (by linarith [ht₀.1])]
      have := ht₀.2; rw [hx'] at this; linarith)
  have hint : (x' - x) * wt c t₀ ≤ ∫ t in x..x', wt c t := by
    have : ∫ _t in x..x', wt c t₀ = (x' - x) * wt c t₀ := by simp
    rw [← this]
    exact intervalIntegral.integral_mono_on hxx (by simp) ((wt_cont c).intervalIntegrable _ _)
      fun t ht => hmin ht
  have hw0 := (wt_pos c t₀).le
  obtain ⟨l, a1, a2, a3⟩ := seg_rule (E := E) (c := p) (q := q) hr0
    (by refine hqp.trans ?_; rw [hx', hr]; linarith) hN
  refine ⟨l, a1, fun y hy => ⟨(hbox _ (a2 y hy)).1, (hball _ (a2 y hy)).2.2, ?_,
    (hbox _ (a2 y hy)).2⟩, ?_,
    fun F hF => ?_⟩
  · refine (norm_le_abs_re_add_abs_im _).trans ?_
    obtain ⟨h1, h2, -⟩ := hball _ (a2 y hy)
    have h3 := abs_sub_abs_le_abs_sub y.1.re x
    have h4 : 3 / 4 * σ * m ≤ 3 / 4 * m := by linarith
    linarith
  · refine (a3 Γ _ hB).1.trans ?_
    calc 2 * ‖q - p‖ * (A * wt c t₀) ≤ 2 * (3 / 2 * (x' - x)) * (A * wt c t₀) := by gcongr
      _ = 3 * A * ((x' - x) * wt c t₀) := by ring
      _ ≤ _ := by gcongr
  · set f : ℂ → E := fun z => F z • Γ z with hf
    let U : Set ℂ := Set.Ioo (x - m / 8) (x + m / 8) ×ℂ Set.Ioo (-(3 / 4 * σ * m)) (3 / 4 * σ * m)
    have hU : ∀ z ∈ U, z ∈ adom S σ h₀ ∧ (|z.im| < |z.re| ∨ β * |z.im| < Real.pi / 2) := by
      intro z hz
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Complex.mem_reProdIm.mp hz
      exact box G.zero_mem hσ hσ1 hh hh0 hβ hβh
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h3.le, h4.le⟩)
    have hUm : ∀ z : ℂ, x ≤ z.re → z.re ≤ x' → z.im ≤ 0 → -(5 / 8 * (σ * m)) ≤ z.im → z ∈ U := by
      intro z h1 h2 h3 h4
      rw [hx'] at h2
      exact Complex.mem_reProdIm.mpr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hUc : Convex ℝ U := ((convex_Ioo _ _).is_linear_preimage reLm.isLinear).inter
      ((convex_Ioo _ _).is_linear_preimage imLm.isLinear)
    have ht := trapezoid hUc
      (isOpen_Ioo.reProdIm isOpen_Ioo) (G.diff_box hF hU) (x := x) (y := x') (p := p) (q := q)
      (hUm _ (by simp) (by simpa using hxx) (by simp) (by simp; positivity))
      (hUm _ (by simpa using hxx) (by simp) (by simp) (by simp; positivity))
      (hUm _ (by rw [hpre]) (by rw [hpre]; exact hxx) (by rw [hpim]; linarith)
        (by rw [hpim]; linarith))
      (hUm _ (by rw [hqre]; exact hxx) (by rw [hqre])
        (by rw [hqim]; have : 0 < σ * mm S h x' := by positivity
            linarith) (by rw [hqim]; linarith))
    have h5 := (a3 f (2 * (A * wt c t₀)) fun z hz =>
      smul_bound hF (hbox z hz).2 (hball z hz).2.2.le (hB z hz)).2 (G.diff_box hF hbox)
    rw [show (∫ t in x..x', F (t : ℂ) • Γ t) = ∫ t in x..x', f t from rfl, ht, add_sub_cancel_left]
    refine h5.trans ?_
    calc 6 * (2 * (A * wt c t₀)) * (1 / 2) ^ N * ‖q - p‖
        ≤ 6 * (2 * (A * wt c t₀)) * (1 / 2) ^ N * (3 / 2 * (x' - x)) := by gcongr
      _ = 18 * A * (1 / 2) ^ N * ((x' - x) * wt c t₀) := by ring
      _ ≤ _ := by gcongr


/-- `chain` with the nodes in the region where the thermal factors are bounded. -/
theorem chain_reg (hh : 0 < h) (hh0 : h ≤ h₀) (hβ : 0 ≤ β) (hβh : β * h ≤ Real.pi / 2)
    (hρ : ∀ s ∈ S, |s| ≤ ρ) {N : ℕ} (hN : N ≠ 0) (R : ℝ) (n : ℕ)
    (hn : ∀ i < n, pt S σ h R i ≤ R) :
    ∃ l : List (ℂ × ℂ), l.length = n * N ∧
      (∀ p ∈ l, p.1 ∈ adom S σ h₀ ∧ p.1.im < 0 ∧ ‖p.1‖ ≤ 2 * R + h₀ ∧
        (|p.1.im| < |p.1.re| ∨ β * |p.1.im| < Real.pi / 2)) ∧
      mass Γ l ≤ 3 * AA h₀ C c ρ * ∫ t in (-R)..(pt S σ h R n), wt c t ∧
      ∀ F, AdmB β F → ‖(∫ t in (-R)..(pt S σ h R n), F (t : ℂ) • Γ t) -
        (seg (fun z => F z • Γ z) ((-R : ℝ) : ℂ) (low S σ h (-R)) -
          seg (fun z => F z • Γ z) (pt S σ h R n) (low S σ h (pt S σ h R n))) -
          ruleSum l (fun z => F z • Γ z)‖ ≤
            18 * AA h₀ C c ρ * (1 / 2) ^ N * ∫ t in (-R)..(pt S σ h R n), wt c t := by
  induction n with
  | zero => exact ⟨[], by simp, by simp, by simp [mass, pt], by simp [ruleSum, pt]⟩
  | succ n ih =>
    obtain ⟨l, a1, a2, a3, a4⟩ := ih fun i hi => hn i (by omega)
    obtain ⟨l', b1, b2, b3, b4⟩ := G.panel_reg hh hh0 hβ hβh hρ hN (pt_succ (S := S) (R := R) n)
    have hw : ∀ u v, IntervalIntegrable (wt c) volume u v :=
      fun u v => (wt_cont c).intervalIntegrable _ _
    have hs := intervalIntegral.integral_add_adjacent_intervals (hw (-R) (pt S σ h R n))
      (hw _ (pt S σ h R (n + 1)))
    refine ⟨l ++ l', by rw [List.length_append, a1, b1]; ring, fun p hp => ?_, ?_, fun F hF => ?_⟩
    · rcases List.mem_append.mp hp with h1 | h1
      · exact a2 p h1
      · obtain ⟨c1, c2, c3, c4⟩ := b2 p h1
        refine ⟨c1, c2, c3.trans ?_, c4⟩
        have d1 : |pt S σ h R n| ≤ R := abs_le.mpr ⟨le_pt G.σ_pos hh n, hn n (by omega)⟩
        have d2 : mm S h (pt S σ h R n) ≤ R + h₀ := max_le
          (by linarith [dS_le_abs G.zero_mem (pt S σ h R n), G.h_pos])
          (by linarith [(abs_nonneg _).trans d1])
        linarith
    · rw [mass_append, ← hs, mul_add]; exact add_le_add a3 b3
    · have hc := G.cont_real hh hh0 hβ hβh hF
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable (pt S σ h R n) _), ruleSum_append, ← hs, mul_add]
      refine le_trans (le_of_eq ?_) (norm_add_le_of_le (a4 F hF) (b4 F hF))
      congr 1; abel


end IsAnalyticSectorial

/-- `IsAnalyticSectorial.rule` with the nodes in the region where the thermal factors are
    bounded. -/
theorem IsAnalyticSectorial.rule_reg (G : IsAnalyticSectorial Γ S σ h₀ C c) (hh : 0 < h)
    (hh0 : h ≤ h₀) (hβ : 0 ≤ β) (hβh : β * h ≤ Real.pi / 2) (hρ : ∀ s ∈ S, |s| ≤ ρ) {N : ℕ}
    (hN : N ≠ 0)
    {R : ℝ} (hR : 0 < R) (hρR : ρ ≤ R) :
    ∃ l : List (ℂ × ℂ),
      (l.length : ℝ) ≤ (96 / σ * (#S * (4 * Real.log ((2 * R + h) / h))) + 1) * N ∧
      (∀ p ∈ l, p.1 ∈ adom S σ h₀ ∧ p.1.im < 0 ∧ ‖p.1‖ ≤ 2 * R + h₀ ∧
        (|p.1.im| < |p.1.re| ∨ β * |p.1.im| < Real.pi / 2)) ∧
      mass Γ l ≤ 3 * AA h₀ C c ρ * ∫ t, vt c t ∧
      ∀ F, AdmB β F → Integrable (fun x : ℝ => F x • Γ x) ∧
        ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤
          18 * AA h₀ C c ρ * (∫ t, vt c t) * (1 / 2) ^ N +
          (2 * AA h₀ C c ρ * (∫ t, vt c t) + 2 * AA h₀ C c ρ * (4 / c + h₀)) *
            Real.exp (-(c / 4 * R)) := by
  have hc := G.c_pos
  have hσ := G.σ_pos
  have hA := G.AA_nonneg (ρ := ρ)
  have hh₀ := G.h_pos
  have hv := vt_int hc
  have hv0 : ∀ t, 0 ≤ vt c t := fun t => (Real.exp_pos _).le
  have hwv : ∀ t, wt c t ≤ vt c t := fun t => by
    rw [wt_eq]; exact mul_le_of_le_one_left (hv0 t) (vt_le_one hc t)
  have hw : Integrable (wt c) := hv.mono' (wt_cont c).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (wt_pos c t).le]; exact hwv t)
  obtain ⟨n, n1, n2, n3⟩ := exists_last ⟨0, G.zero_mem⟩ hσ G.σ_le hh hR
    fun s hs => (hρ s hs).trans hρR
  obtain ⟨l, a1, a2, a3, a4⟩ := G.chain_reg hh hh0 hβ hβh hρ hN R n n2
  set y := pt S σ h R n with hy
  set A := AA h₀ C c ρ
  set W := ∫ t, vt c t
  set e := Real.exp (-(c / 4 * R))
  have he : 0 < e := Real.exp_pos _
  have hRy : -R ≤ y := by linarith
  have hwW : ∫ t in (-R)..y, wt c t ≤ W := by
    rw [intervalIntegral.integral_of_le hRy]
    exact (setIntegral_le_integral hw (Filter.Eventually.of_forall fun t => (wt_pos c t).le)).trans
      (integral_mono hw hv hwv)
  refine ⟨l, ?_, a2, a3.trans (by gcongr), fun F hF => ?_⟩
  · rw [a1]; push_cast; gcongr
  have hcont := G.cont_real hh hh0 hβ hβh hF
  have hn := G.norm_real hh hh0 hβ hβh hρ hF
  have hi : Integrable (fun x : ℝ => F x • Γ x) :=
    ((hw.const_mul A).const_mul 2).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hn)
  refine ⟨hi, ?_⟩
  -- the two ends
  have hout : ‖∫ x in (Set.Ioc (-R) y)ᶜ, F (x : ℂ) • Γ x‖ ≤ 2 * A * W * e := by
    have hg : Integrable fun t => 2 * A * e * vt c t := hv.const_mul _
    calc _ ≤ ∫ t in (Set.Ioc (-R) y)ᶜ, 2 * A * e * vt c t := by
          refine norm_integral_le_of_norm_le hg.integrableOn
            ((ae_restrict_iff' measurableSet_Ioc.compl).mpr (Filter.Eventually.of_forall
              fun t ht => (hn t).trans ?_))
          have hRt : R ≤ |t| := by
            by_contra h1
            obtain ⟨h2, h3⟩ := abs_lt.mp (not_le.mp h1)
            exact ht ⟨h2, by linarith⟩
          have := vt_far hc hRt
          rw [wt_eq]
          calc 2 * (A * (vt c t * vt c t)) ≤ 2 * (A * (e * vt c t)) := by
                gcongr; exact hv0 t
            _ = _ := by ring
      _ ≤ ∫ t, 2 * A * e * vt c t := setIntegral_le_integral hg
          (Filter.Eventually.of_forall fun t => mul_nonneg (by positivity) (hv0 t))
      _ = _ := by rw [integral_const_mul]; ring
  have hvert : ∀ x, R ≤ |x| →
      ‖seg (fun z => F z • Γ z) x (low S σ h x)‖ ≤ A * (4 / c + h₀) * e := by
    intro x hx
    refine (G.vert hh hh0 hβ hβh hρ hF x).trans ?_
    have h1 : mm S h x ≤ |x| + h₀ := max_le (by linarith [dS_le_abs G.zero_mem x])
      (by linarith [abs_nonneg x])
    have h2 := vt_far hc hx
    have h3 := abs_mul_vt hc x
    have h4 := vt_le_one hc x
    rw [wt_eq]
    calc _ ≤ (|x| + h₀) * (A * (vt c x * vt c x)) := by
          have h5 := mul_nonneg (hv0 x) (hv0 x)
          gcongr
      _ = A * (|x| * vt c x + h₀ * vt c x) * vt c x := by ring
      _ ≤ A * (4 / c + h₀ * 1) * e := by
          have := hv0 x
          gcongr
      _ = _ := by ring
  have v1 := hvert (-R) (by rw [abs_neg]; exact le_abs_self R)
  have v2 := hvert y (n1.le.trans (le_abs_self y))
  have h4 := a4 F hF
  rw [← integral_add_compl measurableSet_Ioc hi, ← intervalIntegral.integral_of_le hRy]
  set P := seg (fun z => F z • Γ z) ((-R : ℝ) : ℂ) (low S σ h (-R))
  set Q := seg (fun z => F z • Γ z) (y : ℂ) (low S σ h y)
  have h5 := norm_add_le_of_le (norm_add_le_of_le h4 (norm_sub_le_of_le v1 v2)) hout
  have h6 : 18 * A * (1 / 2) ^ N * ∫ t in (-R)..y, wt c t ≤ 18 * A * (1 / 2) ^ N * W := by gcongr
  refine le_trans (le_of_eq ?_) (h5.trans ?_)
  · congr 1; abel
  · linarith

/-- **Lemma 3, analytic sectorial densities, with the nodes in the region** where the thermal
    factors `g_u`, `0 ≤ u ≤ β`, are bounded by `2`. -/
theorem quadrature_reg (G : IsAnalyticSectorial Γ S σ h₀ C c) : ∃ K : ℝ, 0 < K ∧
    ∀ β ε : ℝ, 0 < β → 0 < ε → ε < 1 / 2 → ∃ l : List (ℂ × ℂ),
      (l.length : ℝ) ≤
        K * (Real.log (2 + β) + Real.log (Real.log (1 / ε)) + 1) * Real.log (1 / ε) ∧
      (∀ p ∈ l, p.1 ∈ adom S σ h₀ ∧ p.1.im < 0 ∧ ‖p.1‖ ≤ K * Real.log (1 / ε) ∧
        (|p.1.im| < |p.1.re| ∨ β * |p.1.im| < Real.pi / 2)) ∧
      mass Γ l ≤ K ∧
      (∀ F, AdmB β F → Integrable (fun x : ℝ => F x • Γ x) ∧
        ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε) ∧
      ∀ u s : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s →
        Integrable (fun x : ℝ => (gu β u x * exp (-I * x * s)) • Γ x) ∧
        ‖(∫ x : ℝ, (gu β u x * exp (-I * x * s)) • Γ x) -
          ruleSum l (fun z => (gu β u z * exp (-I * z * s)) • Γ z)‖ ≤ ε := by
  have hc := G.c_pos
  have hσ := G.σ_pos
  have hh₀ := G.h_pos
  set ρ : ℝ := ∑ s ∈ S, |s| with hρdef
  have hρ : ∀ s ∈ S, |s| ≤ ρ := fun s hs =>
    Finset.single_le_sum (f := fun s : ℝ => |s|) (fun _ _ => abs_nonneg _) hs
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA := G.AA_nonneg (ρ := ρ)
  set A := AA h₀ C c ρ
  set W := ∫ t, vt c t
  have hW : 0 ≤ W := integral_nonneg fun t => (Real.exp_pos _).le
  obtain ⟨E0, hE0⟩ : ∃ x, x = 2 * A * W + 2 * A * (4 / c + h₀) := ⟨_, rfl⟩
  have hE00 : 0 ≤ E0 := by rw [hE0]; positivity
  obtain ⟨T, hT⟩ : ∃ x, x = 2 * (18 * A * W) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨r1, hr1⟩ : ∃ x, x = 4 / c * (1 + 4 * E0) + 2 * ρ + 2 := ⟨_, rfl⟩
  have hr10 : 0 < r1 := by rw [hr1]; positivity
  obtain ⟨q, hq⟩ : ∃ x, x = (2 * r1 + 2) * (1 / h₀ + 1) := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by
    have : 0 ≤ 1 / h₀ := by positivity
    rw [hq]; nlinarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1
  obtain ⟨c3, hc3⟩ : ∃ x, x = 96 / σ * (#S * (4 * (Real.log q + 1))) + 1 := ⟨_, rfl⟩
  have hc30 : 0 < c3 := by rw [hc3]; positivity
  obtain ⟨c2, hc2⟩ : ∃ x, x = 6 + 4 * T := ⟨_, rfl⟩
  have hc20 : 0 < c2 := by rw [hc2]; positivity
  obtain ⟨K, hK⟩ : ∃ x, x = c3 * c2 + 3 * A * W + (2 * r1 + 2 * h₀) + 1 := ⟨_, rfl⟩
  refine ⟨K, by rw [hK]; positivity, fun β ε hβ hε hε2 => ?_⟩
  set L := Real.log (1 / ε) with hL
  have hl2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  have hL1 : 1 ≤ 2 * L := by
    have h1 : Real.log 2 ≤ L := Real.log_le_log two_pos (by
      rw [le_div_iff₀ hε]; linarith)
    linarith
  have hL0 : 0 < L := by linarith
  have hεL : ε = Real.exp (-L) := by
    rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  set X := Real.log (2 + β) + Real.log L + 1 with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ Real.log (2 + β) + Real.log L := by
      rw [← Real.log_mul (by positivity) hL0.ne']
      exact Real.log_nonneg (by nlinarith)
    linarith
  obtain ⟨h, hhp, hh0, hβh, hinv⟩ := exists_depth hh₀ hβ
  obtain ⟨R, hR0, hρR, hR1, he⟩ := exists_cutoff hc hρ0 hE00 hL1
  rw [← hr1] at hR1
  rw [← hεL] at he
  obtain ⟨N, hN, hNc, hNe⟩ := exists_nodes (T := T) hT0 hL1
  rw [← hεL, hT] at hNe
  rw [← hc2] at hNc
  obtain ⟨l, a1, a2, a3, a4⟩ := G.rule_reg hhp hh0 hβ.le hβh hρ hN hR0 hρR
  have hmain : ∀ F, AdmB β F → Integrable (fun x : ℝ => F x • Γ x) ∧
      ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε := by
    intro F hF
    obtain ⟨b1, b2⟩ := a4 F hF
    rw [← hE0] at b2
    exact ⟨b1, b2.trans (error_le (by positivity) hE00 hε hNe he)⟩
  have hc32 : 0 ≤ c3 * c2 := by positivity
  have hAW : 0 ≤ 3 * A * W := by positivity
  have hrh : 0 ≤ 2 * r1 + 2 * h₀ := by positivity
  refine ⟨l, ?_, fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1, (a2 p hp).2.2.1.trans ?_,
    (a2 p hp).2.2.2⟩,
    a3.trans (by rw [hK]; linarith), hmain, fun u s hu huβ hs => ?_⟩
  · have h1 : Real.log ((2 * R + h) / h) ≤ (Real.log q + 1) * X :=
      log_panels hh₀ hβ hhp hR0 hr10 hL1 hinv hR1 hq
    have h2 : 96 / σ * (#S * (4 * Real.log ((2 * R + h) / h))) + 1 ≤ c3 * X := by
      calc _ ≤ 96 / σ * (#S * (4 * ((Real.log q + 1) * X))) + X := by gcongr
        _ = _ := by rw [hc3]; ring
    have hX0 : 0 < X := by linarith
    calc (l.length : ℝ) ≤ c3 * X * (c2 * L) := a1.trans (by gcongr)
      _ = c3 * c2 * X * L := by ring
      _ ≤ K * X * L := by gcongr; rw [hK]; linarith
  · calc 2 * R + h₀ ≤ 2 * (r1 * L) + h₀ * (2 * L) := by
          gcongr; exact le_mul_of_one_le_right hh₀.le hL1
      _ = (2 * r1 + 2 * h₀) * L := by ring
      _ ≤ K * L := by gcongr; rw [hK]; linarith
  · have hF := admB_kernel hu huβ hs
    exact hmain (fun ω => gu β u ω * exp (-I * ω * s)) hF

end ImpurityComplexity.AnalyticSectorial

/-! ## The rule with bounds on nodes and weights -/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory Arith ComplexConjugate
open ModeWords hiding sg
open AnalyticSectorial (IsAnalyticSectorial)
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

section rule

variable {m : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ h₁ C c₁ : ℝ}

/-- **Theorem 1 for analytic sectorial densities, with the sizes that enter the cost**: nodes in
    the region of bounded thermal factors, of norm at most `(W/δ)^K`, weights of total mass at most
    `K log(W/δ)`, and the denominator. -/
theorem rule_folds_analytic (G : IsAnalyticSectorial Γ S σ h₁ C c₁)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        (∀ p ∈ q, (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2) ∧
          ‖p.1‖ ≤ Real.exp (K * Real.log (4 * m * (P + 1) * (T + β) / δ))) ∧
        mass Γ q ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        ∀ (h₀ : IOp m) (l : List (FStep m P)), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) → (l.map fun s => s.t).sum ≤ T →
          ∃ c, IsCorrF Γ β T h₀ l c ∧ ‖auxCorrF (ruleFam Γ q) β h₀ l - c‖ ≤ δ ∧
            Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P))‖ ∧
            ‖auxValF (ruleFam Γ q) β h₀ l‖ ≤
              2 * ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P))‖ := by
  have hi := analytic_int G
  obtain ⟨K, hK, hq⟩ := AnalyticSectorial.quadrature_reg G
  refine ⟨78 * K, by positivity, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hWdef
  have hW0 : 0 < W := by linarith
  obtain ⟨e1, e2, e3⟩ := eps_ok hW hδ hδ2
  obtain ⟨l1, l2⟩ := log_eps_le hW hδ hδ2
  have hL := log_ge hW hδ hδ2
  obtain ⟨q, a1, a2, a3, -, a4⟩ := hq β _ hβ e1 e2
  have hquad : IsQuad Γ β T (δ / (16 * W ^ 2)) q := fun s u hs _ hu huβ => (a4 u s hu huβ hs).2
  refine ⟨q, a1.trans (count_analytic hW hδ hδ2 hβ hK), fun p hp => ⟨?_, ?_⟩, ?_,
    fun h₀ l H hh hl hlT => ?_⟩
  · exact (a2 p hp).2.2.2.imp le_of_lt le_of_lt
  · calc ‖p.1‖ ≤ K * Real.log (1 / (δ / (16 * W ^ 2))) := (a2 p hp).2.2.1
      _ ≤ 78 * K * Real.log (W / δ) := by nlinarith
      _ ≤ _ := by linarith [Real.add_one_le_exp (78 * K * Real.log (W / δ))]
  · nlinarith
  · obtain ⟨c, hc⟩ := exists_corrF hi hp hβ H hh hl hlT
    obtain ⟨-, b2⟩ := quad_folds hi hp hβ hquad e1.le (by rw [e3]; linarith) H hh hl hlT hc
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) e1
    have hs : (δ / (16 * W ^ 2) + δ / (16 * W ^ 2)) * W ^ 2 ≤ 1 / 4 := by
      have : (δ / (16 * W ^ 2) + δ / (16 * W ^ 2)) * W ^ 2 = 2 * (δ / (16 * W ^ 2) * W ^ 2) := by
        ring
      rw [this]; linarith
    exact ⟨c, hc, b2.trans (by rw [e3]; linarith),
      auxValF_bounds D (ruleFam Γ q) H hh hβ l hl hlT (by positivity) (hquad.close hD) hs⟩

end rule

/-! ## The generator -/

section generator

variable {m P : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {β : ℝ}

/-- The absorbed amplitudes for nodes in the region of bounded thermal factors. -/
lemma norm_ampY_reg {μ : ℝ} (hμ : mass Γ q ≤ μ) (hβ : 0 ≤ β)
    (hq : ∀ p ∈ q, |p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2)
    (re : Bool) (c : Fin ((P + 1) * (4 * m))) (k : Mode P (Lex (Fin q.length × Fin m))) :
    ‖ampY (ruleFam Γ q) β re c k‖ ≤ 2 * μ := by
  have hμ0 : 0 ≤ μ := le_trans (List.sum_nonneg fun x hx => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; positivity) hμ
  have h0 : ∀ α i, ‖(ruleFam Γ q).b α i * gu β 0 ((ruleFam Γ q).w i)‖ ≤ 2 * μ := fun α i => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (AnalyticSectorial.norm_gu_le' le_rfl hβ (hq _ (node_mem _)))
      (norm_b_le hμ α i) (norm_nonneg _) zero_le_two
  have h1 : ∀ α i, ‖(ruleFam Γ q).b α i * gu β β ((ruleFam Γ q).w i)‖ ≤ 2 * μ := fun α i => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (AnalyticSectorial.norm_gu_le' hβ le_rfl (hq _ (node_mem _)))
      (norm_b_le hμ α i) (norm_nonneg _) zero_le_two
  have hz : ‖(0 : ℂ)‖ ≤ 2 * μ := by rw [norm_zero]; positivity
  obtain ⟨j, i⟩ := k
  unfold ampY fy
  generalize kk _ (decF c).1 (dec (decF c).2).1 = r
  generalize (dec (decF c).2).2 = α
  rcases i with i | i <;> fin_cases r
  · exact hz
  · exact h1 α i
  · exact hz
  · cases re
    · exact hz
    · show ‖-(_ * _)‖ ≤ _
      rw [norm_neg]; exact h0 α i
  · show ‖conj (_ * _)‖ ≤ _
    rw [Complex.norm_conj]; exact h0 α i
  · exact hz
  · cases re
    · exact hz
    · show ‖-conj (_ * _)‖ ≤ _
      rw [norm_neg, Complex.norm_conj]; exact h1 α i
  · exact hz

end generator

/-! ## The number of operations for a given rule -/

section count

variable {m : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- **The count of `theorem_one_cost` for a given rule** whose nodes lie in the region of bounded
    thermal factors and have norm at most `(W/δ)^K₀`, whose weights have mass at most `K₀ log(W/δ)`,
    with at most `K₀ log²(W/δ)` nodes, and which gives the correlators of the continuous bath. -/
lemma cost_of_rule {K₀ : ℝ} (hK₀ : 0 < K₀) {k₀ : ℕ} (hk₀ : ∀ θ : Par m K₀, θ.F ≤ θ.X ^ k₀)
    {P : ℕ} {β T δ : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hW : 1 ≤ 4 * m * (P + 1) * (T + β)) {q : List (ℂ × ℂ)}
    (q1 : (q.length : ℝ) ≤ K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2)
    (q2 : ∀ p ∈ q, (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2) ∧
      ‖p.1‖ ≤ Real.exp (K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ)))
    (q3 : mass Γ q ≤ K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ))
    (q4 : ∀ (h₀ : IOp m) (l : List (FStep m P)), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
      (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) → (l.map fun s => s.t).sum ≤ T →
      ∃ c, IsCorrF Γ β T h₀ l c ∧ ‖auxCorrF (ruleFam Γ q) β h₀ l - c‖ ≤ δ ∧
        Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P))‖ ∧
        ‖auxValF (ruleFam Γ q) β h₀ l‖ ≤
          2 * ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P))‖)
    (Ω : Type u) (B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)) (hB : 0 ≤ B)
    (H : Admissible T B h₀ l) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputs Γ q β h₀ l) {z} k ∧
      (k : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
        ((l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ k₀ ∧
      ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨hk, H0, H1, H2⟩ := H
  let θ : Par m K₀ := ⟨l.length, P, q.length, β, T, δ, B, hβ, hT, hδ, hδ1, hW, hB, q1⟩
  have hin : ruleIn Ω Γ q β ⊆ inputs Γ q β h₀ l := fun x hx => .inr (.inl hx)
  have gen : ∀ (re : Bool) (h : IOp m) (lam : Fin m → ℂ), ‖h‖ ≤ B → (∀ α, ‖lam α‖ ≤ 1) →
      ‖auxGenF (ruleFam Γ q) P β re h lam‖ ≤ θ.g := fun re h lam hh hlam => by
    refine (norm_gen_le _ β re h hlam (norm_fz_le (fun p hp => (q2 p hp).2) re) norm_ampX_le
      (norm_ampY_reg q3 hβ.le (fun p hp => (q2 p hp).1) re) (card_mode m P _) rfl).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl
  set z₀ := Real.exp (-β * B) / 2 with hz₀
  have hz : 0 < z₀ := by positivity
  have hz1 : z₀ ≤ 1 := by
    have : Real.exp (-β * B) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  obtain ⟨za, zb, k, hc, hkle, hval⟩ := cost_values (known_rule hin) hβ.le (.inl rfl) (h₀ := h₀)
    (fun x hx => .inr (.inr (.inl hx))) (l := l)
    (fun s hs => ⟨fun x hx => .inr (.inr (.inr ⟨s, hs, hx⟩)), hk s hs⟩) (card_auxF m P q.length)
    (by rw [Fintype.card_finset, Fintype.card_fin]) (card_mode m P _) rfl (g := θ.g)
    (θ.g_nonneg hK₀) hT (δ := z₀ * δ / 8) (by positivity) (by nlinarith)
    (fun ω => gen _ _ _ (H0 ω).2.2 fun _ => by simp)
    (fun ω s hs => ⟨gen _ _ _ (H1 ω s hs).2.1 (s ω).lam_le, (H1 ω s hs).2.2⟩) H2
  obtain ⟨-, c₀, hc₀, hsgn⟩ := sgn_const l hk
  have key : ∀ ω, zb ω ≠ 0 ∧ ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧
      ‖c₀ * (za ω / zb ω) - c‖ ≤ 2 * δ := fun ω => by
    obtain ⟨c, c1, c2, c3, c4⟩ := q4 (h₀ ω) (l.map fun s => s ω) (H0 ω).1 (H0 ω).2.1 (fun s hs => by
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact ⟨(H1 ω s' hs').1, (H1 ω s' hs').2.2⟩) (by rw [List.map_map]; exact H2 ω)
    have hz2 : z₀ ≤ ‖auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))‖ := by
      refine le_trans ?_ c3
      rw [hz₀]
      have := (H0 ω).2.2
      gcongr ?_ / 2
      exact Real.exp_le_exp.mpr (by nlinarith)
    obtain ⟨d1, d2⟩ := norm_div_sub_div_le hz hδ hδ1 hz2 c4 (hval ω).1 (hval ω).2
    refine ⟨d1, c, c1, ?_⟩
    have hs1 : ‖c₀‖ ≤ 1 := by rw [← hsgn ω]; exact (norm_sgnF _).le
    have e : c₀ * (za ω / zb ω) - c = c₀ * (za ω / zb ω - auxValF (ruleFam Γ q) β (h₀ ω)
        (l.map fun s => s ω) / auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))) +
        (auxCorrF (ruleFam Γ q) β (h₀ ω) (l.map fun s => s ω) - c) := by
      rw [auxCorrF, hsgn ω]; ring
    rw [e, two_mul]
    refine norm_add_le_of_le ?_ c2
    rw [norm_mul]
    exact (mul_le_mul hs1 d2 (norm_nonneg _) zero_le_one).trans (one_mul δ).le
  refine ⟨fun ω => c₀ * (za ω / zb ω), k + 3, ?_, ?_, fun ω => (key ω).2⟩
  · refine hc.bind fun S₁ s1 g1 => ((cost_gauss hc₀).mul (k' := 1) (.op (.div (g1 (.inl rfl))
      (g1 (.inr rfl)) fun ω => (key ω).1))).le (by omega)
  · have hN : 1 ≤ 4 ^ ((P + 1) * m * (q.length + 1)) := Nat.one_le_pow _ _ (by norm_num)
    have h1 := steps_le hK₀ θ hN (stageCost_dim m P q.length) hkle
    push_cast at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_left (hk₀ θ) (by positivity))

end count

/-! ## Theorem 1 with the number of operations, analytic sectorial densities -/

section main

variable {m : ℕ}

/-- `log(2 + β) + log log(W/δ) ≤ 3 log(W/δ)`. -/
lemma loglog_le {P : ℕ} {β T δ : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hW : 1 ≤ 4 * m * (P + 1) * (T + β)) :
    Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ)) ≤
      3 * Real.log (4 * m * (P + 1) * (T + β) / δ) := by
  set Y := 4 * m * (P + 1) * (T + β) / δ with hY
  have hm : (1 : ℝ) ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hW; norm_num at hW
    · exact_mod_cast h
  have hP : (1 : ℝ) ≤ P + 1 := by linarith [(P.cast_nonneg : (0 : ℝ) ≤ P)]
  have hmP : (1 : ℝ) ≤ m * (P + 1) := by nlinarith
  have hY2 : 2 ≤ Y := by rw [hY, le_div_iff₀ hδ]; linarith
  have hβY : 8 * β ≤ Y := by
    rw [hY, le_div_iff₀ hδ]
    have a : T + β ≤ m * (P + 1) * (T + β) := le_mul_of_one_le_left (by linarith) hmP
    have b : 8 * β * δ ≤ 4 * β := by nlinarith
    nlinarith
  have h1 : 2 + β ≤ Y ^ 2 := by nlinarith
  have h2 : Real.log (2 + β) ≤ 2 * Real.log Y := by
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hL : 0 < Real.log Y := Real.log_pos (by linarith)
  have h3 : Real.log (Real.log Y) ≤ Real.log Y := by
    linarith [Real.log_le_sub_one_of_pos hL]
  linarith

/-- **Theorem 1 as a statement about cost, analytic sectorial densities.** Let the spectral density
    `Γ` be analytic sectorial and positive on the real axis. There is a constant `K`, which depends
    only on `Γ`, such that for all `P`, `β`, `T` and `δ` one rule with
    `M ≤ K [log(2 + β) + log log(W/δ)] log(W/δ)` nodes serves all impurities,
    `W = 4m(P + 1)(T + β) ≥ 1`: for every family `Ω` of instances with `J` steps on `P + 1` folds,
    total time at most `T` and impurity Hamiltonians of norm at most `B`, one program without
    branches computes the correlators of the continuous bath up to `2δ` from the finitely many
    `inputs`, in at most `d³ ((J + 1)(P + 1)(1 + B) W/δ)^K` operations, where
    `d = 4^((P + 1) m (M + 1))` is the dimension of the auxiliary model. -/
theorem theorem_one_cost_analytic {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ}
    {σ h₁ C c₁ : ℝ} (G : IsAnalyticSectorial Γ S σ h₁ C c₁) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        ∀ (Ω : Type u) (B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)), 0 ≤ B →
          Admissible T B h₀ l → ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputs Γ q β h₀ l) {z} k ∧
            (k : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
              ((l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K ∧
            ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨Ka, hKa, hr⟩ := rule_folds_analytic G hp
  obtain ⟨k₀, hk₀⟩ := Par.F_poly (m := m) (K := 3 * Ka) (by positivity)
  refine ⟨max ⌈Ka⌉₊ k₀, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2, q3, q4⟩ := hr P β T δ hβ hT hδ hδ1 hW
  have hX := loglog_ge hW hδ hδ1 hβ
  have hXL := loglog_le hβ hT hδ hδ1 hW
  have hL := log_ge hW hδ hδ1
  set Y := 4 * m * (P + 1) * (T + β) / δ with hY
  set X := Real.log (2 + β) + Real.log (Real.log Y) with hXdef
  have hKa' : Ka ≤ (max ⌈Ka⌉₊ k₀ : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  have hLY : 0 ≤ Real.log Y := by linarith
  refine ⟨q, q1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKa' (by linarith))
    hLY), fun Ω B h₀ l hB H => ?_⟩
  have r1 : (q.length : ℝ) ≤ 3 * Ka * Real.log Y ^ 2 := by
    calc (q.length : ℝ) ≤ Ka * X * Real.log Y := q1
      _ ≤ Ka * (3 * Real.log Y) * Real.log Y := by gcongr
      _ = _ := by ring
  have r2 : Ka * Real.log Y ≤ 3 * Ka * Real.log Y := by nlinarith
  obtain ⟨z, k, k1, k2, k3⟩ := cost_of_rule (K₀ := 3 * Ka) (by positivity) hk₀ hβ hT hδ hδ1 hW r1
    (fun p hp => ⟨(q2 p hp).1, (q2 p hp).2.trans (Real.exp_le_exp.mpr r2)⟩) (q3.trans r2) q4
    Ω B h₀ l hB H
  refine ⟨z, k, k1, k2.trans ?_, k3⟩
  have hY1 : 1 ≤ Y := by rw [hY, le_div_iff₀ hδ]; linarith
  have h1 : (1 : ℝ) ≤ (l.length + 1) * (P + 1) * (1 + B) * Y := by
    have a : (1 : ℝ) ≤ l.length + 1 := by linarith [(l.length.cast_nonneg : (0 : ℝ) ≤ l.length)]
    have b : (1 : ℝ) ≤ P + 1 := by linarith [(P.cast_nonneg : (0 : ℝ) ≤ P)]
    have c : (1 : ℝ) ≤ 1 + B := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) (by positivity)

/-- **Theorem 1 as a statement about cost, analytic sectorial densities, Lipschitz drives.** As
    `theorem_one_cost_smooth`: for `N ≥ K (P + 1) ℓ T²/δ` constant steps for each of the `n` legs
    one program computes the driven correlators up to `3δ` from the values of the drives at the
    points `k t/N`, in at most `d³ ((n (N + 1) + 1)(P + 1)(1 + B) W/δ)^K` operations, with
    `M ≤ K [log(2 + β) + log log(W/δ)] log(W/δ)` nodes and `d = 4^((P + 1) m (M + 1))`. -/
theorem theorem_one_cost_analytic_smooth {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ}
    {σ h₁ C c₁ : ℝ} (G : IsAnalyticSectorial Γ S σ h₁ C c₁) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)) (N : ℕ), 0 ≤ B →
          0 ≤ ℓ → DriveAdmissible T B ℓ h₀ l → N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
          ∃ (z : Ω → ℂ) (k : ℕ), Computes (smoothInputs Γ q β h₀ l N) {z} k ∧
            (k : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
              ((l.length * (N + 1) + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧ ‖z ω - c‖ ≤ 3 * δ := by
  obtain ⟨K₁, h⟩ := theorem_one_cost_analytic.{u} G hp
  have hb := bΓ_nonneg Γ
  set K := max K₁ ⌈4 * (1 + bΓ Γ)⌉₊ with hK
  have hK₁ : (K₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
  have hKb : 4 * (1 + bΓ Γ) ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨K, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2⟩ := h P β T δ hβ hT hδ hδ1 hW
  have hX := loglog_ge hW hδ hδ1 hβ
  have hL := log_ge hW hδ hδ1
  refine ⟨q, q1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁ (by linarith))
    (by linarith)), fun Ω B ℓ h₀ l N hB hℓ H hN hNK => ?_⟩
  have hNK' : 4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ ≤ N := by
    refine le_trans ?_ hNK
    have : 0 ≤ (P + 1) * ℓ * T ^ 2 / δ := div_nonneg (by positivity) hδ.le
    calc 4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ =
          4 * (1 + bΓ Γ) * ((P + 1) * ℓ * T ^ 2 / δ) := by ring
      _ ≤ K * ((P + 1) * ℓ * T ^ 2 / δ) := mul_le_mul_of_nonneg_right hKb this
      _ = _ := by ring
  obtain ⟨z, k, k1, k2, k3⟩ := smooth_of_steps (analytic_int G) hp hβ hT hδ
    (Φ := fun J B => (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
      ((J + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K₁) q2 hB hℓ H hN hNK'
  refine ⟨z, k, k1, k2.trans ?_, k3⟩
  push_cast
  have hY : 1 ≤ 4 * m * (P + 1) * (T + β) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have h1 : (1 : ℝ) ≤ (l.length * (N + 1) + 1) * (P + 1) * (1 + B) *
      (4 * m * (P + 1) * (T + β) / δ) := by
    have a : (1 : ℝ) ≤ l.length * (N + 1) + 1 := by
      have : (0 : ℝ) ≤ l.length * (N + 1) := by positivity
      linarith
    have b : (1 : ℝ) ≤ P + 1 := by linarith [(P.cast_nonneg : (0 : ℝ) ≤ P)]
    have c : (1 : ℝ) ≤ 1 + B := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) (by positivity)

end main

/-! ## The bounds as powers of `W/δ` -/

section power

variable {m : ℕ}

lemma half_le_log {Y : ℝ} (hY : 2 ≤ Y) : 1 / 2 ≤ Real.log Y := by
  have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))
  have := Real.log_le_log two_pos hY
  norm_num at *; linarith

/-- The bound of `theorem_one_cost_analytic` as a power of `Y = W/δ`, with
    `X = log(2 + β) + log log(W/δ)`. -/
lemma cost_pow_analytic {K J P M : ℕ} {B Y X : ℝ} (hB : 0 ≤ B) (hY : 2 ≤ Y) (hX : 1 / 4 ≤ X)
    (hM : (M : ℝ) ≤ K * X * Real.log Y) :
    ((4 : ℝ) ^ ((P + 1) * m * (M + 1))) ^ 3 * ((J + 1) * (P + 1) * (1 + B) * Y) ^ K ≤
      Y ^ (((6 * m * (K + 8) + 12 * K : ℕ) : ℝ) * (P + 1) * X) *
        ((J + 1) * (1 + B)) ^ (6 * m * (K + 8) + 12 * K) := by
  set L := Real.log Y with hLdef
  have hL2 := half_le_log hY
  have hXL0 : 0 ≤ X * L := by nlinarith
  have hXL : 1 ≤ 8 * (X * L) := by nlinarith
  have hP : (0 : ℝ) ≤ P := P.cast_nonneg
  have hJ : (0 : ℝ) ≤ J := J.cast_nonneg
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by gcongr <;> linarith
      _ = _ := by rw [← Real.exp_add]; norm_num
  have a1 : ((4 : ℝ) ^ ((P + 1) * m * (M + 1))) ^ 3 ≤
      Real.exp (6 * m * (K + 8) * ((P + 1) * (X * L))) := by
    have hM1 : (M : ℝ) + 1 ≤ (K + 8) * (X * L) := by nlinarith
    calc _ ≤ (Real.exp 2 ^ ((P + 1) * m * (M + 1))) ^ 3 := by gcongr
      _ = Real.exp (6 * m * (P + 1) * (M + 1)) := by
        rw [← pow_mul, ← Real.exp_natCast_mul]; push_cast; ring_nf
      _ ≤ Real.exp (6 * m * (P + 1) * ((K + 8) * (X * L))) := by
        refine Real.exp_le_exp.mpr ?_
        have : 0 ≤ 6 * m * ((P : ℝ) + 1) := by positivity
        exact mul_le_mul_of_nonneg_left hM1 this
      _ = _ := by ring_nf
  have a2 : ((P : ℝ) + 1) * Y ≤ Real.exp (12 * ((P + 1) * (X * L))) := by
    have e1 : (P : ℝ) + 1 ≤ Real.exp (P + 1) := by linarith [Real.add_one_le_exp ((P : ℝ) + 1)]
    have e2 : L ≤ 4 * (X * L) := by nlinarith
    have e3 : 4 * (X * L) ≤ (P + 1) * (4 * (X * L)) := le_mul_of_one_le_left (by positivity)
      (by linarith)
    have e4 : (P : ℝ) + 1 ≤ (P + 1) * (8 * (X * L)) := le_mul_of_one_le_right (by positivity) hXL
    calc _ ≤ Real.exp (P + 1) * Real.exp L := by
          rw [hLdef, Real.exp_log (by linarith)]; gcongr
      _ = Real.exp ((P + 1) + L) := by rw [← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have a3 : (1 : ℝ) ≤ (J + 1) * (1 + B) := by nlinarith
  rw [Real.rpow_def_of_pos (by linarith), ← hLdef]
  calc _ = ((4 : ℝ) ^ ((P + 1) * m * (M + 1))) ^ 3 * ((((P : ℝ) + 1) * Y) ^ K *
        ((J + 1) * (1 + B)) ^ K) := by rw [← mul_pow]; ring_nf
    _ ≤ Real.exp (6 * m * (K + 8) * ((P + 1) * (X * L))) *
        (Real.exp (12 * ((P + 1) * (X * L))) ^ K *
          ((J + 1) * (1 + B)) ^ (6 * m * (K + 8) + 12 * K)) := by
        have a4 : ((P : ℝ) + 1) * Y ≥ 0 := by positivity
        gcongr ?_ * (?_ ^ K * ?_)
        exact pow_le_pow_right₀ a3 (by omega)
    _ = _ := by
        rw [← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf

/-- **Theorem 1 as a statement about cost, analytic sectorial densities, power form.** As
    `theorem_one_cost_analytic`, with at most
    `(W/δ)^(K (P + 1) [log(2 + β) + log log(W/δ)]) ((J + 1)(1 + B))^K` operations. -/
theorem theorem_one_cost_analytic_exp {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ}
    {σ h₁ C c₁ : ℝ} (G : IsAnalyticSectorial Γ S σ h₁ C c₁) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        ∀ (Ω : Type u) (B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)), 0 ≤ B →
          Admissible T B h₀ l → ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputs Γ q β h₀ l) {z} k ∧
            (k : ℝ) ≤ (4 * m * (P + 1) * (T + β) / δ) ^ ((K : ℝ) * (P + 1) *
                (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ)))) *
              ((l.length + 1) * (1 + B)) ^ K ∧
            ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K, h⟩ := theorem_one_cost_analytic.{u} G hp
  refine ⟨6 * m * (K + 8) + 12 * K, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2⟩ := h P β T δ hβ hT hδ hδ1 hW
  have hX := loglog_ge hW hδ hδ1 hβ
  have hL := log_ge hW hδ hδ1
  have hK : (K : ℝ) ≤ (6 * m * (K + 8) + 12 * K : ℕ) := by exact_mod_cast (by omega)
  refine ⟨q, q1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith))
    (by linarith)), fun Ω B h₀ l hB H => ?_⟩
  obtain ⟨z, k, k1, k2, k3⟩ := q2 Ω B h₀ l hB H
  exact ⟨z, k, k1, k2.trans (cost_pow_analytic hB (by rw [le_div_iff₀ hδ]; linarith) hX q1), k3⟩

/-- `(c + 3) Y²` as an exponential of `log Y`. -/
lemma sq_le_exp_log {c Y : ℝ} (hc : 0 ≤ c) (hY : 2 ≤ Y) :
    (c + 3) * Y ^ 2 ≤ Real.exp ((2 * c + 6) * Real.log Y) := by
  have hL2 := half_le_log hY
  have a1 : Real.log (c + 3) ≤ c + 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < c + 3 by linarith); linarith
  have e : (c + 3) * Y ^ 2 = Real.exp (Real.log (c + 3) + 2 * Real.log Y) := by
    rw [Real.exp_add, Real.exp_log (by linarith), ← Real.log_rpow (by linarith),
      Real.exp_log (by positivity)]
    norm_cast
  rw [e]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

/-- **Theorem 1 as a statement about cost, analytic sectorial densities, Lipschitz drives, power
    form.** As `theorem_one_cost_smooth_exp`: with `N = ⌈4 (1 + b) (P + 1) ℓ T²/δ⌉₊ + 1` constant
    steps for each of the `n` legs, `b = bΓ Γ`, one program computes the driven correlators up to
    `3δ` from the values of the drives at the points `k t/N` in at most
    `(W/δ)^(K (P + 1) [log(2 + β) + log log(W/δ)]) ((n + 1)(1 + B)(1 + ℓ))^K` operations. -/
theorem theorem_one_cost_analytic_smooth_exp {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ}
    {σ h₁ C c₁ : ℝ} (G : IsAnalyticSectorial Γ S σ h₁ C c₁) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (z : Ω → ℂ) (k : ℕ),
            Computes (smoothInputs Γ q β h₀ l
              (⌈4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1)) {z} k ∧
            (k : ℝ) ≤ (4 * m * (P + 1) * (T + β) / δ) ^ ((K : ℝ) * (P + 1) *
                (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ)))) *
              ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧ ‖z ω - c‖ ≤ 3 * δ := by
  obtain ⟨K₁, h⟩ := theorem_one_cost_analytic_exp.{u} G hp
  have hb := bΓ_nonneg Γ
  set c := 4 * (1 + bΓ Γ) with hc
  have hc0 : 0 ≤ c := by positivity
  set K := max K₁ ⌈K₁ * (8 * c + 25)⌉₊ with hK
  have hK₁ : (K₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
  have hKc : K₁ * (8 * c + 25) ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨K, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2⟩ := h P β T δ hβ hT hδ hδ1 hW
  have hX := loglog_ge hW hδ hδ1 hβ
  have hL := log_ge hW hδ hδ1
  refine ⟨q, q1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁ (by linarith))
    (by linarith)), fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  set N := ⌈c * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1 with hN
  set Y := 4 * m * (P + 1) * (T + β) / δ with hY
  set X := Real.log (2 + β) + Real.log (Real.log Y) with hXdef
  obtain ⟨z, k, k1, k2, k3⟩ := smooth_of_steps (analytic_int G) hp hβ hT hδ
    (Φ := fun J B => Y ^ ((K₁ : ℝ) * (P + 1) * X) * ((J + 1) * (1 + B)) ^ K₁) q2 hB hℓ H
    (N := N) (by rw [hN]; omega) ((Nat.le_ceil _).trans (by rw [hN]; push_cast; linarith))
  refine ⟨z, k, k1, k2.trans ?_, k3⟩
  set L := Real.log Y with hLdef
  have hY2 : 2 ≤ Y := by rw [hY, le_div_iff₀ hδ]; linarith
  have hY0 : 0 < Y := by linarith
  have hP : (0 : ℝ) ≤ P := P.cast_nonneg
  have hXL0 : 0 ≤ X * L := by nlinarith
  set Xn := ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) with hXn
  have hX1 : 1 ≤ Xn := by
    have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have a : (1 : ℝ) ≤ l.length + 1 := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Xn := by rw [hXn]; gcongr <;> linarith
  have s1 := smooth_steps_le (n := l.length) hW hβ hT hδ hδ1 hℓ hc0
  have s2 : (((l.length * (N + 1) : ℕ) : ℝ) + 1) * (1 + B) ≤ ((c + 3) * Y ^ 2) * Xn := by
    calc _ ≤ (c + 3) * Y ^ 2 * ((l.length + 1) * (1 + ℓ)) * (1 + B) := by
          gcongr
      _ = _ := by rw [hXn]; ring
  have s3 : (c + 3) * Y ^ 2 ≤ Real.exp ((8 * c + 24) * ((P + 1) * (X * L))) := by
    refine (sq_le_exp_log hc0 hY2).trans (Real.exp_le_exp.mpr ?_)
    have e1 : L ≤ 4 * (X * L) := by nlinarith
    have e2 : 4 * (X * L) ≤ (P + 1) * (4 * (X * L)) := le_mul_of_one_le_left (by positivity)
      (by linarith)
    have e3 : 0 ≤ 2 * c + 6 := by positivity
    nlinarith
  have s4 : ((((l.length * (N + 1) : ℕ) : ℝ) + 1) * (1 + B)) ^ K₁ ≤
      Real.exp (K₁ * (8 * c + 24) * ((P + 1) * (X * L))) * Xn ^ K := by
    calc _ ≤ (((c + 3) * Y ^ 2) * Xn) ^ K₁ := by gcongr
      _ = ((c + 3) * Y ^ 2) ^ K₁ * Xn ^ K₁ := mul_pow _ _ _
      _ ≤ Real.exp ((8 * c + 24) * ((P + 1) * (X * L))) ^ K₁ * Xn ^ K := by
          gcongr
          exact le_max_left _ _
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  rw [Real.rpow_def_of_pos hY0, Real.rpow_def_of_pos hY0, ← hLdef]
  calc Real.exp (L * (K₁ * (P + 1) * X)) * ((((l.length * (N + 1) : ℕ) : ℝ) + 1) * (1 + B)) ^ K₁
      ≤ Real.exp (L * (K₁ * (P + 1) * X)) *
          (Real.exp (K₁ * (8 * c + 24) * ((P + 1) * (X * L))) * Xn ^ K) := by gcongr
    _ = Real.exp (K₁ * (8 * c + 25) * ((P + 1) * (X * L))) * Xn ^ K := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (L * (K * (P + 1) * X)) * Xn ^ K := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
          have : 0 ≤ (P + 1) * (X * L) := by positivity
          nlinarith

end power

end ImpurityComplexity.Folds
