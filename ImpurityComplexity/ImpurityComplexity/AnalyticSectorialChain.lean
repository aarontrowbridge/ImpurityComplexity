import ImpurityComplexity.AnalyticSectorialPanels
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic sectorial densities: the chain of panels

`IsAnalyticSectorial` is the second half of Definition 1. The contour runs at depth
`(σ/2) max(d(x), h)` with `h ≤ h₀` and `β h ≤ π/2`, so it stays away from the poles of the thermal
factor at `±iπ/β`. `chain` adds the panels between `-R` and the end of the `n`-th panel.
-/

namespace ImpurityComplexity.AnalyticSectorial

open Complex Finset Metric CircleRule MeasureTheory Sectorial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The single domain `|Im ω| < σ max(d(Re ω), h₀)`. -/
def adom (S : Finset ℝ) (σ h₀ : ℝ) : Set ℂ := {z | |z.im| < σ * max (dS S z.re) h₀}

/-- **Definition 1**, analytic sectorial density. As `d ≥ 0`, the bound `C e^{-c d}` contains the
    bound `C`. -/
structure IsAnalyticSectorial (Γ : ℂ → E) (S : Finset ℝ) (σ h₀ C c : ℝ) : Prop where
  zero_mem : (0 : ℝ) ∈ S
  σ_pos : 0 < σ
  σ_le : σ ≤ 1
  h_pos : 0 < h₀
  c_pos : 0 < c
  diff : DifferentiableOn ℂ Γ (adom S σ h₀)
  bound : ∀ z ∈ adom S σ h₀, ‖Γ z‖ ≤ C * Real.exp (-(c * dS S z.re))

/-- The smooth factors at inverse temperature `β`: holomorphic where `|Im ω| < |Re ω|` or
    `β |Im ω| < π/2`, and bounded by `2` below the axis. -/
structure AdmB (β : ℝ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F {z | |z.im| < |z.re| ∨ β * |z.im| < Real.pi / 2}
  bound : ∀ z : ℂ, |z.im| ≤ |z.re| ∨ β * |z.im| ≤ Real.pi / 2 → z.im ≤ 0 → ‖F z‖ ≤ 2

/-- The majorant along the axis. -/
noncomputable def wt (c t : ℝ) : ℝ := Real.exp (-(c / 2 * |t|))

/-- Constant of the majorant. -/
noncomputable def AA (h₀ C c ρ : ℝ) : ℝ := C * Real.exp (c * (h₀ + ρ / 2))

/-- The lowered contour. -/
noncomputable def low (S : Finset ℝ) (σ h x : ℝ) : ℂ := ⟨x, -(σ / 2 * mm S h x)⟩

lemma wt_cont (c : ℝ) : Continuous (wt c) := by unfold wt; fun_prop

lemma wt_pos (c t : ℝ) : 0 < wt c t := Real.exp_pos _

variable {Γ : ℂ → E} {S : Finset ℝ} {σ h₀ C c β h ρ : ℝ}

/-- The box of width `m/8` and height `(3/4) σ m` around `x`, `m = max(d(x), h)`. -/
lemma box (hz : (0 : ℝ) ∈ S) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hh : 0 < h) (hh0 : h ≤ h₀) (hβ : 0 ≤ β)
    (hβh : β * h ≤ Real.pi / 2) {x : ℝ} {z : ℂ} (h1 : |z.re - x| ≤ mm S h x / 8)
    (h2 : |z.im| ≤ 3 / 4 * σ * mm S h x) :
    z ∈ adom S σ h₀ ∧ (|z.im| < |z.re| ∨ β * |z.im| < Real.pi / 2) := by
  have hpi := Real.pi_pos
  show |z.im| < σ * max (dS S z.re) h₀ ∧ _
  rcases le_total (dS S x) h with h3 | h3
  · rw [mm, max_eq_right h3] at h1 h2
    have h4 : 0 < σ * h := by positivity
    constructor
    · calc |z.im| < σ * h := by linarith
        _ ≤ σ * max (dS S z.re) h₀ := by gcongr; exact hh0.trans (le_max_right _ _)
    · right
      have h5 : |z.im| ≤ 3 / 4 * h := by nlinarith
      calc β * |z.im| ≤ β * (3 / 4 * h) := by gcongr
        _ < Real.pi / 2 := by linarith
  · rw [mm, max_eq_left h3] at h1 h2
    have h0 : 0 < dS S x := hh.trans_le h3
    have h4 := dS_lip S x z.re
    rw [abs_sub_comm] at h4
    have h5 : 7 / 8 * dS S x ≤ dS S z.re := by linarith
    have h6 : 0 < σ * dS S x := by positivity
    constructor
    · calc |z.im| < σ * (7 / 8 * dS S x) := by linarith
        _ ≤ σ * max (dS S z.re) h₀ := by gcongr; exact h5.trans (le_max_left _ _)
    · left
      have h7 := dS_le_abs hz z.re
      nlinarith

lemma le_dS (hz : S.Nonempty) (hρ : ∀ s ∈ S, |s| ≤ ρ) (t : ℝ) : |t| - ρ ≤ dS S t := by
  refine (le_infDist (Finset.coe_nonempty.mpr hz)).mpr fun s hs => ?_
  rw [Real.dist_eq]
  have := abs_sub_abs_le_abs_sub t s
  linarith [hρ s hs]

lemma smul_bound {F : ℂ → ℂ} (hF : AdmB β F) {z : ℂ} {B : ℝ}
    (h1 : |z.im| < |z.re| ∨ β * |z.im| < Real.pi / 2) (h2 : z.im ≤ 0) (h3 : ‖Γ z‖ ≤ B) :
    ‖F z • Γ z‖ ≤ 2 * B := by
  rw [norm_smul]
  exact mul_le_mul (hF.bound z (h1.imp le_of_lt le_of_lt) h2) h3 (norm_nonneg _) zero_le_two

namespace IsAnalyticSectorial
variable (G : IsAnalyticSectorial Γ S σ h₀ C c)
include G

lemma C_nonneg : 0 ≤ C := by
  have h0 : ((0 : ℝ) : ℂ) ∈ adom S σ h₀ := by
    show |((0 : ℝ) : ℂ).im| < _
    rw [ofReal_im, abs_zero]
    exact mul_pos G.σ_pos (lt_max_of_lt_right G.h_pos)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (G.bound _ h0)) (Real.exp_pos _)

lemma AA_nonneg : 0 ≤ AA h₀ C c ρ := mul_nonneg G.C_nonneg (Real.exp_pos _).le

/-- The density on the box around `x` against the majorant near `x`. -/
lemma norm_le (hρ : ∀ s ∈ S, |s| ≤ ρ) (hh0 : h ≤ h₀) {x t : ℝ} {z : ℂ} (hz : z ∈ adom S σ h₀)
    (h1 : |z.re - x| ≤ mm S h x / 8) (h2 : |t - x| ≤ mm S h x / 8) :
    ‖Γ z‖ ≤ AA h₀ C c ρ * wt c t := by
  refine (G.bound z hz).trans ?_
  rw [AA, wt, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) G.C_nonneg
  have a1 := le_dS ⟨0, G.zero_mem⟩ hρ t
  have a2 := dS_lip S x t
  have a3 := dS_lip S t z.re
  have a4 : |t - z.re| ≤ |t - x| + |z.re - x| := by
    rw [abs_sub_comm z.re x]; exact abs_sub_le _ _ _
  have a5 : mm S h x ≤ dS S x + h₀ :=
    max_le (by linarith [G.h_pos]) (by linarith [dS_nonneg S x])
  have a6 := dS_nonneg S t
  rw [abs_sub_comm x t] at a2
  have a7 : 0 ≤ dS S z.re - (|t| / 2 - h₀ - ρ / 2) := by linarith [G.h_pos]
  have := mul_nonneg G.c_pos.le a7
  linarith

/-- The integrand is holomorphic on the box. -/
lemma diff_box {F : ℂ → ℂ} (hF : AdmB β F) {X : Set ℂ}
    (hX : ∀ z ∈ X, z ∈ adom S σ h₀ ∧ (|z.im| < |z.re| ∨ β * |z.im| < Real.pi / 2)) :
    DifferentiableOn ℂ (fun z => F z • Γ z) X :=
  (hF.diff.mono fun z hz => (hX z hz).2).smul (G.diff.mono fun z hz => (hX z hz).1)

/-- The vertical edge at `x`. -/
lemma vert (hh : 0 < h) (hh0 : h ≤ h₀) (hβ : 0 ≤ β) (hβh : β * h ≤ Real.pi / 2)
    (hρ : ∀ s ∈ S, |s| ≤ ρ) {F : ℂ → ℂ} (hF : AdmB β F) (x : ℝ) :
    ‖seg (fun z => F z • Γ z) x (low S σ h x)‖ ≤ mm S h x * (AA h₀ C c ρ * wt c x) := by
  have hσ := G.σ_pos
  have hσ1 := G.σ_le
  have hm := mm_pos (S := S) hh x
  have hA : 0 ≤ AA h₀ C c ρ * wt c x := mul_nonneg G.AA_nonneg (wt_pos _ _).le
  have e : low S σ h x - x = ((-(σ / 2 * mm S h x) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [low]
  have hn : ‖low S σ h x - x‖ = σ / 2 * mm S h x := by
    rw [e, norm_mul, norm_I, mul_one, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg (by positivity)]
  have hs : 0 < σ * mm S h x := by positivity
  refine (norm_seg_le (B := 2 * (AA h₀ C c ρ * wt c x)) fun t ht => ?_).trans ?_
  · set z : ℂ := x + t * (low S σ h x - x) with hz
    have hre : z.re = x := by rw [hz, e]; simp
    have him : z.im = -(t * (σ / 2 * mm S h x)) := by rw [hz, e]; simp
    have h0 : 0 ≤ t * (σ / 2 * mm S h x) := mul_nonneg ht.1 (by positivity)
    have h1 : t * (σ / 2 * mm S h x) ≤ 1 * (σ / 2 * mm S h x) := by gcongr; exact ht.2
    have hx : |z.re - x| ≤ mm S h x / 8 := by rw [hre, sub_self, abs_zero]; positivity
    obtain ⟨b1, b2⟩ := box G.zero_mem hσ hσ1 hh hh0 hβ hβh hx
      (by rw [him, abs_neg, abs_of_nonneg h0]; linarith)
    exact smul_bound hF b2 (by rw [him]; linarith) (G.norm_le hρ hh0 b1 hx
      (by rw [sub_self, abs_zero]; positivity))
  · rw [hn]
    have : σ * mm S h x ≤ mm S h x := mul_le_of_le_one_left hm.le hσ1
    calc _ = σ * mm S h x * (AA h₀ C c ρ * wt c x) := by ring
      _ ≤ _ := by gcongr

variable [CompleteSpace E]

/-- **One panel.** -/
lemma panel (hh : 0 < h) (hh0 : h ≤ h₀) (hβ : 0 ≤ β) (hβh : β * h ≤ Real.pi / 2)
    (hρ : ∀ s ∈ S, |s| ≤ ρ) {N : ℕ} (hN : N ≠ 0) {x x' : ℝ} (hx' : x' = x + σ / 48 * mm S h x) :
    ∃ l : List (ℂ × ℂ), l.length = N ∧
      (∀ p ∈ l, p.1 ∈ adom S σ h₀ ∧ p.1.im < 0 ∧ ‖p.1‖ ≤ |x| + mm S h x) ∧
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
  refine ⟨l, a1, fun y hy => ⟨(hbox _ (a2 y hy)).1, (hball _ (a2 y hy)).2.2, ?_⟩, ?_,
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

omit [CompleteSpace E] in
/-- The real axis lies in all domains. -/
lemma real_mem (hh : 0 < h) (hh0 : h ≤ h₀) (hβ : 0 ≤ β) (hβh : β * h ≤ Real.pi / 2) (x : ℝ) :
    (x : ℂ) ∈ adom S σ h₀ ∧ (|(x : ℂ).im| < |(x : ℂ).re| ∨ β * |(x : ℂ).im| < Real.pi / 2) := by
  have hm := mm_pos (S := S) hh x
  have hσ := G.σ_pos
  exact box G.zero_mem hσ G.σ_le hh hh0 hβ hβh (x := x) (by simp; positivity)
    (by simp; positivity)

omit [CompleteSpace E] in
lemma cont_real (hh : 0 < h) (hh0 : h ≤ h₀) (hβ : 0 ≤ β) (hβh : β * h ≤ Real.pi / 2)
    {F : ℂ → ℂ} (hF : AdmB β F) : Continuous fun x : ℝ => F (x : ℂ) • Γ x := by
  have h1 := G.diff_box hF (X := Set.range ((↑) : ℝ → ℂ)) (by
    rintro _ ⟨x, rfl⟩; exact G.real_mem hh hh0 hβ hβh x)
  exact h1.continuousOn.comp_continuous continuous_ofReal fun x => ⟨x, rfl⟩

omit [CompleteSpace E] in
lemma norm_real (hh : 0 < h) (hh0 : h ≤ h₀) (hβ : 0 ≤ β) (hβh : β * h ≤ Real.pi / 2)
    (hρ : ∀ s ∈ S, |s| ≤ ρ) {F : ℂ → ℂ} (hF : AdmB β F) (x : ℝ) :
    ‖F (x : ℂ) • Γ x‖ ≤ 2 * (AA h₀ C c ρ * wt c x) := by
  obtain ⟨b1, b2⟩ := G.real_mem hh hh0 hβ hβh x
  have hm := mm_pos (S := S) hh x
  exact smul_bound hF b2 (by simp) (G.norm_le hρ hh0 b1 (x := x) (by simp; positivity)
    (by simp; positivity))

/-- **The chain of panels** from `-R` to the end of the `n`-th panel. -/
theorem chain (hh : 0 < h) (hh0 : h ≤ h₀) (hβ : 0 ≤ β) (hβh : β * h ≤ Real.pi / 2)
    (hρ : ∀ s ∈ S, |s| ≤ ρ) {N : ℕ} (hN : N ≠ 0) (R : ℝ) (n : ℕ)
    (hn : ∀ i < n, pt S σ h R i ≤ R) :
    ∃ l : List (ℂ × ℂ), l.length = n * N ∧
      (∀ p ∈ l, p.1 ∈ adom S σ h₀ ∧ p.1.im < 0 ∧ ‖p.1‖ ≤ 2 * R + h₀) ∧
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
    obtain ⟨l', b1, b2, b3, b4⟩ := G.panel hh hh0 hβ hβh hρ hN (pt_succ (S := S) (R := R) n)
    have hw : ∀ u v, IntervalIntegrable (wt c) volume u v :=
      fun u v => (wt_cont c).intervalIntegrable _ _
    have hs := intervalIntegral.integral_add_adjacent_intervals (hw (-R) (pt S σ h R n))
      (hw _ (pt S σ h R (n + 1)))
    refine ⟨l ++ l', by rw [List.length_append, a1, b1]; ring, fun p hp => ?_, ?_, fun F hF => ?_⟩
    · rcases List.mem_append.mp hp with h1 | h1
      · exact a2 p h1
      · obtain ⟨c1, c2, c3⟩ := b2 p h1
        refine ⟨c1, c2, c3.trans ?_⟩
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

end ImpurityComplexity.AnalyticSectorial
