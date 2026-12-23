import ImpurityComplexity.CircleRule
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Sectorial densities: panels on a ray in the lower half plane

`IsSectorial` is Definition 1 of the paper. `ray_rule` integrates `F Γ` along the ray
`s + (e - iσ/2) ρ`, `h ≤ ρ ≤ ℓ`, with `J N` nodes that do not depend on the smooth factor `F`.
The panels grow geometrically and each uses the circle rule.
-/

namespace ImpurityComplexity.Sectorial

open Complex Finset Metric CircleRule MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Distance to the singular points. -/
noncomputable def dS (S : Finset ℝ) (x : ℝ) : ℝ := infDist x (S : Set ℝ)

/-- The sectors `|Im ω| < σ d(Re ω)`. -/
def dom (S : Finset ℝ) (σ : ℝ) : Set ℂ := {z | |z.im| < σ * dS S z.re}

/-- **Definition 1**, sectorial density. -/
structure IsSectorial (Γ : ℂ → E) (S : Finset ℝ) (σ C r a : ℝ) : Prop where
  zero_mem : (0 : ℝ) ∈ S
  σ_pos : 0 < σ
  σ_le : σ ≤ 1
  r_pos : 0 < r
  a_pos : 0 < a
  diff : DifferentiableOn ℂ Γ (dom S σ)
  near : ∀ z ∈ dom S σ, dS S z.re ≤ 1 → ‖Γ z‖ ≤ C * dS S z.re ^ (r - 1)
  far : ∀ z ∈ dom S σ, 1 ≤ dS S z.re → ‖Γ z‖ ≤ C * dS S z.re ^ (-1 - a)

/-- The smooth factors: holomorphic for `|Im ω| < |Re ω|` and bounded by `2` below the axis. -/
structure Adm (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F {z | |z.im| < |z.re|}
  bound : ∀ z : ℂ, |z.im| ≤ |z.re| → z.im ≤ 0 → ‖F z‖ ≤ 2

lemma dS_nonneg (S : Finset ℝ) (x : ℝ) : 0 ≤ dS S x := infDist_nonneg

lemma dS_lip (S : Finset ℝ) (x y : ℝ) : dS S x ≤ dS S y + |x - y| := by
  have := infDist_le_infDist_add_dist (s := (S : Set ℝ)) (x := x) (y := y)
  rwa [Real.dist_eq] at this

lemma dS_le_abs {S : Finset ℝ} (h : (0 : ℝ) ∈ S) (x : ℝ) : dS S x ≤ |x| := by
  have := infDist_le_dist_of_mem (x := x) (show (0 : ℝ) ∈ (S : Set ℝ) from h)
  rwa [Real.dist_eq, sub_zero] at this

lemma dom_open (S : Finset ℝ) (σ : ℝ) : IsOpen (dom S σ) :=
  isOpen_lt (by fun_prop) (continuous_const.mul ((continuous_infDist_pt _).comp continuous_re))

variable {Γ : ℂ → E} {S : Finset ℝ} {σ C r a : ℝ}

lemma dom_sub (hz : (0 : ℝ) ∈ S) (_hσ : 0 < σ) (hσ1 : σ ≤ 1) {z : ℂ} (h : z ∈ dom S σ) :
    |z.im| < |z.re| := by
  have h1 : |z.im| < σ * dS S z.re := h
  have := dS_le_abs hz z.re
  nlinarith [dS_nonneg S z.re]

lemma dS_pos_of_dom (hσ : 0 < σ) {z : ℂ} (h : z ∈ dom S σ) : 0 < dS S z.re := by
  have h1 : |z.im| < σ * dS S z.re := h
  have := (abs_nonneg _).trans_lt h1
  exact pos_of_mul_pos_right this hσ.le

namespace IsSectorial
variable (G : IsSectorial Γ S σ C r a)
include G

lemma C_nonneg {z : ℂ} (h : z ∈ dom S σ) : 0 ≤ C := by
  have hd := dS_pos_of_dom G.σ_pos h
  rcases le_total (dS S z.re) 1 with h1 | h1
  · exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (G.near z h h1))
      (Real.rpow_pos_of_pos hd _)
  · exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (G.far z h h1))
      (Real.rpow_pos_of_pos hd _)

/-- Scale-invariant bound. -/
lemma norm_mul_le {z : ℂ} (h : z ∈ dom S σ) : ‖Γ z‖ * dS S z.re ≤ C := by
  have hd := dS_pos_of_dom G.σ_pos h
  have hC := G.C_nonneg h
  rcases le_total (dS S z.re) 1 with h1 | h1
  · calc _ ≤ C * dS S z.re ^ (r - 1) * dS S z.re := by gcongr; exact G.near z h h1
      _ = C * dS S z.re ^ r := by
          rw [mul_assoc, ← Real.rpow_add_one hd.ne']; ring_nf
      _ ≤ C * 1 := by gcongr; exact Real.rpow_le_one hd.le h1 G.r_pos.le
      _ = C := mul_one C
  · calc _ ≤ C * dS S z.re ^ (-1 - a) * dS S z.re := by gcongr; exact G.far z h h1
      _ = C * dS S z.re ^ (-a) := by
          rw [mul_assoc, ← Real.rpow_add_one hd.ne']; ring_nf
      _ ≤ C * 1 := by
          gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [G.a_pos])
      _ = C := mul_one C

lemma diff_smul {F : ℂ → ℂ} (hF : Adm F) : DifferentiableOn ℂ (fun z => F z • Γ z) (dom S σ) :=
  (hF.diff.mono fun _ h => dom_sub G.zero_mem G.σ_pos G.σ_le h).smul G.diff

end IsSectorial

/-- A quadrature rule is a list of nodes and weights. -/
noncomputable def ruleSum (l : List (ℂ × ℂ)) (f : ℂ → E) : E := (l.map fun p => p.2 • f p.1).sum

/-- `∑ |w| ‖Γ(ω)‖`. -/
noncomputable def mass (Γ : ℂ → E) (l : List (ℂ × ℂ)) : ℝ :=
  (l.map fun p => ‖p.2‖ * ‖Γ p.1‖).sum

lemma ruleSum_append (l l' : List (ℂ × ℂ)) (f : ℂ → E) :
    ruleSum (l ++ l') f = ruleSum l f + ruleSum l' f := by simp [ruleSum]

omit [NormedSpace ℂ E] in
lemma mass_append (l l' : List (ℂ × ℂ)) : mass Γ (l ++ l') = mass Γ l + mass Γ l' := by
  simp [mass]

lemma ruleSum_ofFn {N : ℕ} (g : Fin N → ℂ × ℂ) (f : ℂ → E) :
    ruleSum (List.ofFn g) f = ∑ i, (g i).2 • f (g i).1 := by
  simp [ruleSum, List.map_ofFn, List.sum_ofFn]

omit [NormedSpace ℂ E] in
lemma mass_ofFn {N : ℕ} (g : Fin N → ℂ × ℂ) :
    mass Γ (List.ofFn g) = ∑ i, ‖(g i).2‖ * ‖Γ (g i).1‖ := by
  simp [mass, List.map_ofFn, List.sum_ofFn]

/-- Admissible nodes: in the sectors, below the axis, of modulus at most `R`. -/
def GoodNodes (S : Finset ℝ) (σ R : ℝ) (l : List (ℂ × ℂ)) : Prop :=
  ∀ p ∈ l, p.1 ∈ dom S σ ∧ p.1.im < 0 ∧ ‖p.1‖ ≤ R

lemma GoodNodes.append {R : ℝ} {l l' : List (ℂ × ℂ)} (h : GoodNodes S σ R l)
    (h' : GoodNodes S σ R l') : GoodNodes S σ R (l ++ l') := fun p hp =>
  (List.mem_append.mp hp).elim (h p) (h' p)

/-- Direction of the ray. -/
noncomputable def dir (e σ : ℝ) : ℂ := ⟨e, -(σ / 2)⟩

/-- The point `s + (e - iσ/2) ρ`. -/
noncomputable def ray (s e σ ρ : ℝ) : ℂ := s + dir e σ * ρ

lemma ray_re (s e σ ρ : ℝ) : (ray s e σ ρ).re = s + e * ρ := by simp [ray, dir]
lemma ray_im (s e σ ρ : ℝ) : (ray s e σ ρ).im = -(σ / 2 * ρ) := by simp [ray, dir]

lemma norm_dir_le {e : ℝ} (he : |e| = 1) (h0 : 0 < σ) (h1 : σ ≤ 1) : ‖dir e σ‖ ≤ 3 / 2 := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp only [dir, he, abs_neg]
  rw [abs_of_pos (by linarith)]; linarith

lemma hasDerivAt_ray (s e σ ρ : ℝ) : HasDerivAt (ray s e σ) (dir e σ) ρ := by
  have := ((hasDerivAt_id ρ).ofReal_comp.const_mul (dir e σ)).const_add (s : ℂ)
  rw [ofReal_one, mul_one] at this
  exact this

/-- The discs of the circle rule lie in the sectors, strictly below the axis. -/
lemma ball_sub {s e ρ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hρ : 0 < ρ)
    (hd : dS S (s + e * ρ) = ρ) {z : ℂ} (hz : z ∈ closedBall (ray s e σ ρ) (2 * (σ * ρ / 16))) :
    z ∈ dom S σ ∧ z.im < 0 ∧ 7 / 8 * ρ ≤ dS S z.re := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 := (abs_re_le_norm _).trans hz
  have h2 := (abs_im_le_norm _).trans hz
  rw [sub_re, ray_re] at h1
  rw [sub_im, ray_im] at h2
  have h3 := dS_lip S (s + e * ρ) z.re
  rw [hd, abs_sub_comm] at h3
  have hσρ : 0 < σ * ρ := by positivity
  have hσρ' : σ * ρ ≤ ρ := by nlinarith
  obtain ⟨h4, h5⟩ := abs_le.mp h2
  have h6 : 7 / 8 * ρ ≤ dS S z.re := by linarith
  refine ⟨?_, by linarith, h6⟩
  show |z.im| < σ * dS S z.re
  have : σ * (7 / 8 * ρ) ≤ σ * dS S z.re := by gcongr
  rw [abs_lt]; constructor <;> nlinarith

variable [CompleteSpace E]

/-- Integrating an interpolation formula gives a quadrature rule. -/
lemma sum_integral_smul {N : ℕ} {w : ℕ → ℝ → ℂ} (hw : ∀ i, Continuous (w i)) (ν : ℂ) (v : ℕ → E)
    (x y : ℝ) : ∑ i : Fin N, (∫ t in x..y, ν * w i t) • v i =
      ∫ t in x..y, ν • ∑ i ∈ range N, w i t • v i := by
  have e : (fun t => ν • ∑ i ∈ range N, w i t • v i) =
      fun t => ∑ i ∈ range N, (ν * w i t) • v i := by
    funext t; simp only [Finset.smul_sum, smul_smul]
  rw [e, intervalIntegral.integral_finsetSum, Fin.sum_univ_eq_sum_range
    (fun i => (∫ t in x..y, ν * w i t) • v i)]
  · exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_smul_const _ _).symm
  · intro i _
    have := hw i
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- One panel. -/
lemma panel_rule (G : IsSectorial Γ S σ C r a) {s e ρ ρ' : ℝ} (he : |e| = 1) (hρ : 0 < ρ)
    (hρρ' : ρ ≤ ρ') (hq : ρ' ≤ (1 + σ / 48) * ρ) (hd : dS S (s + e * ρ) = ρ)
    {N : ℕ} (hN : N ≠ 0) :
    ∃ l : List (ℂ × ℂ), l.length = N ∧ GoodNodes S σ (|s| + 2 * ρ) l ∧ mass Γ l ≤ C ∧
      ∀ F, Adm F → ‖(∫ x in ρ..ρ', dir e σ • (F (ray s e σ x) • Γ (ray s e σ x))) -
        ruleSum l (fun z => F z • Γ z)‖ ≤ C * (1 / 2) ^ N := by
  have hσ := G.σ_pos
  have hσ1 := G.σ_le
  set c := ray s e σ ρ with hc
  set r' := σ * ρ / 16 with hr'
  have hr0 : 0 < r' := by positivity
  have hball := fun z hz => ball_sub (S := S) (s := s) (e := e) (z := z) hσ hσ1 hρ hd hz
  have hcd : c ∈ dom S σ := (hball c (by simp [← hc, ← hr', hr0.le])).1
  have hC := G.C_nonneg hcd
  have hν := norm_dir_le (σ := σ) he hσ hσ1
  -- bounds on the discs
  have hΓ : ∀ z ∈ closedBall c (2 * r'), ‖Γ z‖ ≤ 8 / 7 * C / ρ := by
    intro z hz
    obtain ⟨h1, _, h3⟩ := hball z hz
    have h4 := G.norm_mul_le h1
    rw [le_div_iff₀ hρ]
    have : ‖Γ z‖ * (7 / 8 * ρ) ≤ C := (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans h4
    linarith
  have hnear : ∀ x ∈ Set.Icc ρ ρ', ‖ray s e σ x - c‖ ≤ r' / 2 := by
    intro x hx
    have : ray s e σ x - c = dir e σ * ((x - ρ : ℝ) : ℂ) := by simp [hc, ray]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1])]
    have h1 : x - ρ ≤ σ / 48 * ρ := by linarith [hx.2]
    calc _ ≤ 3 / 2 * (σ / 48 * ρ) := by
          gcongr; linarith [hx.1]
      _ = r' / 2 := by rw [hr']; ring
  have hray : Continuous (ray s e σ) := by unfold ray; fun_prop
  have hell : ∀ i, Continuous fun x => ell c r' N i (ray s e σ x) := by
    intro i; unfold ell; fun_prop
  let g : Fin N → ℂ × ℂ := fun i =>
    (node c r' N i, ∫ x in ρ..ρ', dir e σ * ell c r' N i (ray s e σ x))
  have hnode : ∀ i, node c r' N i ∈ closedBall c (2 * r') := fun i => by
    rw [mem_closedBall, dist_node c hr0.le]; linarith
  have hlen : ρ' - ρ ≤ σ / 48 * ρ := by linarith
  refine ⟨List.ofFn g, by simp, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    obtain ⟨h1, h2, _⟩ := hball _ (hnode i)
    refine ⟨h1, h2, ?_⟩
    have h3 : ‖node c r' N i - c‖ = r' := by rw [← dist_eq_norm, dist_node c hr0.le]
    have h4 : ‖c‖ ≤ |s| + 3 / 2 * ρ := by
      rw [hc, ray]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hρ.le]
      gcongr
    have h5 := norm_le_norm_add_norm_sub' (node c r' N i) c
    have h6 : r' ≤ ρ / 16 := by rw [hr']; nlinarith
    show ‖node c r' N i‖ ≤ _
    linarith
  · rw [mass_ofFn]
    have hw : ∀ i : Fin N, ‖(g i).2‖ ≤ ∫ x in ρ..ρ', 3 / 2 * ‖ell c r' N i (ray s e σ x)‖ := by
      intro i
      refine (intervalIntegral.norm_integral_le_integral_norm hρρ').trans ?_
      refine intervalIntegral.integral_mono_on hρρ' ?_ ?_ fun x _ => ?_
      · exact ((continuous_const.mul (hell i)).norm).intervalIntegrable _ _
      · exact (continuous_const.mul (hell i).norm).intervalIntegrable _ _
      · rw [norm_mul]; gcongr
    calc ∑ i, ‖(g i).2‖ * ‖Γ (g i).1‖
        ≤ ∑ i : Fin N, (∫ x in ρ..ρ', 3 / 2 * ‖ell c r' N i (ray s e σ x)‖) * (8 / 7 * C / ρ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul (hw i) (hΓ _ (hnode i)) (norm_nonneg _)
            ((norm_nonneg _).trans (hw i))
      _ = (∫ x in ρ..ρ', ∑ i : Fin N, 3 / 2 * ‖ell c r' N i (ray s e σ x)‖) *
            (8 / 7 * C / ρ) := by
          rw [← Finset.sum_mul, intervalIntegral.integral_finsetSum]
          exact fun i _ => (continuous_const.mul (hell i).norm).intervalIntegrable _ _
      _ ≤ (∫ _x in ρ..ρ', (3 : ℝ)) * (8 / 7 * C / ρ) := by
          gcongr
          refine intervalIntegral.integral_mono_on hρρ' ?_ (by simp) fun x hx => ?_
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => ‖ell c r' N i _‖)]
            have := sum_norm_ell_le (c := c) hr0 hN (hnear x hx)
            linarith
      _ ≤ (σ / 48 * ρ * 3) * (8 / 7 * C / ρ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; gcongr
      _ = σ / 14 * C := by field_simp; ring
      _ ≤ C := by nlinarith
  · intro F hF
    have hdiff : DifferentiableOn ℂ (fun z => F z • Γ z) (closedBall c (2 * r')) :=
      (G.diff_smul hF).mono fun z hz => (hball z hz).1
    have hB : ∀ z ∈ closedBall c (2 * r'), ‖F z • Γ z‖ ≤ 3 * C / ρ := by
      intro z hz
      obtain ⟨h1, h2, _⟩ := hball z hz
      rw [norm_smul]
      calc _ ≤ 2 * (8 / 7 * C / ρ) := by
            gcongr
            · exact hF.bound z (dom_sub G.zero_mem hσ hσ1 h1).le h2.le
            · exact hΓ z hz
        _ ≤ 3 * C / ρ := by
            rw [mul_div_assoc', div_le_div_iff_of_pos_right hρ]; linarith
    have hcont : ContinuousOn (fun x => F (ray s e σ x) • Γ (ray s e σ x)) (Set.uIcc ρ ρ') := by
      rw [Set.uIcc_of_le hρρ']
      refine hdiff.continuousOn.comp hray.continuousOn fun x hx => ?_
      rw [mem_closedBall, dist_eq_norm]; linarith [hnear x hx]
    rw [ruleSum_ofFn]
    have e1 : ∑ i, (g i).2 • (F (g i).1 • Γ (g i).1) = ∫ x in ρ..ρ', dir e σ •
        ∑ i ∈ range N, ell c r' N i (ray s e σ x) • (F (node c r' N i) • Γ (node c r' N i)) := by
      exact sum_integral_smul hell (dir e σ) (fun i => F (node c r' N i) • Γ (node c r' N i)) ρ ρ'
    rw [e1, ← intervalIntegral.integral_sub]
    · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ρ) (b := ρ')
        (f := fun x => dir e σ • (F (ray s e σ x) • Γ (ray s e σ x)) - dir e σ •
          ∑ i ∈ range N, ell c r' N i (ray s e σ x) • (F (node c r' N i) • Γ (node c r' N i)))
        (C := 3 / 2 * (6 * (3 * C / ρ) * (1 / 2) ^ N)) (fun x hx => by
          rw [Set.uIoc_of_le hρρ'] at hx
          rw [← smul_sub, norm_smul]
          gcongr
          exact circle_rule (f := fun z => F z • Γ z) hr0 hdiff hB hN
            (hnear x ⟨hx.1.le, hx.2⟩))
      refine h.trans ?_
      rw [abs_of_nonneg (by linarith)]
      calc _ ≤ 3 / 2 * (6 * (3 * C / ρ) * (1 / 2) ^ N) * (σ / 48 * ρ) := by gcongr
        _ = 27 / 48 * σ * (C * (1 / 2) ^ N) := by field_simp; ring
        _ ≤ C * (1 / 2) ^ N := by
            have : 0 ≤ C * (1 / 2 : ℝ) ^ N := by positivity
            nlinarith
    · exact (hcont.const_smul _).intervalIntegrable
    · refine Continuous.intervalIntegrable ?_ _ _
      fun_prop

/-- **Geometric panels on a ray.** `J N` nodes suffice when `ℓ ≤ h (1 + σ/48)^J`. -/
theorem ray_rule (G : IsSectorial Γ S σ C r a) {s e h ℓ : ℝ} (he : |e| = 1) (hh : 0 < h)
    (hhl : h ≤ ℓ) (hd : ∀ ρ ∈ Set.Icc h ℓ, dS S (s + e * ρ) = ρ) {N : ℕ} (hN : N ≠ 0) (J : ℕ)
    (hJ : ℓ ≤ h * (1 + σ / 48) ^ J) :
    ∃ l : List (ℂ × ℂ), l.length = J * N ∧ GoodNodes S σ (|s| + 2 * ℓ) l ∧ mass Γ l ≤ J * C ∧
      ∀ F, Adm F → ‖(∫ x in h..ℓ, dir e σ • (F (ray s e σ x) • Γ (ray s e σ x))) -
        ruleSum l (fun z => F z • Γ z)‖ ≤ J * (C * (1 / 2) ^ N) := by
  have hσ := G.σ_pos
  have hq1 : 1 ≤ 1 + σ / 48 := by linarith
  let p : ℕ → ℝ := fun j => min (h * (1 + σ / 48) ^ j) ℓ
  have hp0 : p 0 = h := by simp [p, hhl]
  have hpJ : p J = ℓ := min_eq_right hJ
  have hpge : ∀ j, h ≤ p j := fun j =>
    le_min (le_mul_of_one_le_right hh.le (one_le_pow₀ hq1)) hhl
  have hple : ∀ j, p j ≤ ℓ := fun j => min_le_right _ _
  have hpmono : ∀ j, p j ≤ p (j + 1) := fun j => by
    refine min_le_min_right _ ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (by omega)) hh.le
  have hpq : ∀ j, p (j + 1) ≤ (1 + σ / 48) * p j := fun j => by
    simp only [p]
    rcases le_total (h * (1 + σ / 48) ^ j) ℓ with h1 | h1
    · rw [min_eq_left h1]; refine (min_le_left _ _).trans_eq ?_; rw [pow_succ]; ring
    · rw [min_eq_right h1]; refine (min_le_right _ _).trans ?_
      nlinarith [hh.trans_le hhl]
  have hint : ∀ F, Adm F → ∀ j k, IntervalIntegrable
      (fun x => dir e σ • (F (ray s e σ x) • Γ (ray s e σ x))) volume (p j) (p k) := by
    intro F hF j k
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.smul ((G.diff_smul hF).continuousOn.comp
      (by unfold ray; fun_prop) fun x hx => ?_)
    have hx' : x ∈ Set.Icc h ℓ := by
      have := Set.uIcc_subset_Icc (a₂ := h) (b₂ := ℓ) ⟨hpge j, hple j⟩ ⟨hpge k, hple k⟩ hx
      exact this
    have h0 : 0 < x := hh.trans_le hx'.1
    exact (ball_sub hσ G.σ_le h0 (hd x hx') (mem_closedBall_self (by positivity))).1
  suffices H : ∀ j, ∃ l : List (ℂ × ℂ), l.length = j * N ∧ GoodNodes S σ (|s| + 2 * ℓ) l ∧
      mass Γ l ≤ j * C ∧ ∀ F, Adm F →
        ‖(∫ x in p 0..p j, dir e σ • (F (ray s e σ x) • Γ (ray s e σ x))) -
          ruleSum l (fun z => F z • Γ z)‖ ≤ j * (C * (1 / 2) ^ N) by
    have := H J; rwa [hp0, hpJ] at this
  intro j
  induction j with
  | zero => exact ⟨[], by simp, by simp [GoodNodes], by simp [mass], by simp [ruleSum]⟩
  | succ j ih =>
    obtain ⟨l, h1, h2, h3, h4⟩ := ih
    obtain ⟨l', h1', h2', h3', h4'⟩ := panel_rule G (s := s) he (hh.trans_le (hpge j)) (hpmono j)
      (hpq j) (hd _ ⟨hpge j, hple j⟩) hN
    refine ⟨l ++ l', by rw [List.length_append, h1, h1']; ring, h2.append fun q hq => ?_, ?_, ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h2' q hq
      exact ⟨a1, a2, a3.trans (by linarith [hple j])⟩
    · rw [mass_append]; push_cast; linarith
    · intro F hF
      rw [ruleSum_append, ← intervalIntegral.integral_add_adjacent_intervals (hint F hF 0 j)
        (hint F hF j (j + 1))]
      have := norm_add_le_of_le (h4 F hF) (h4' F hF)
      push_cast
      calc _ = _ := by congr 1; abel
        _ ≤ _ := this
        _ = _ := by ring

end ImpurityComplexity.Sectorial
