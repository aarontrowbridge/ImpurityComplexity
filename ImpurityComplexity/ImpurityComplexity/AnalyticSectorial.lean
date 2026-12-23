import ImpurityComplexity.AnalyticSectorialChain
import ImpurityComplexity.ThermalFactor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The quadrature lemma for analytic sectorial densities

`quadrature`: `O([log(2 + β) + log log (1/ε)] log (1/ε))` nodes for all factors that are admissible
at inverse temperature `β`, in particular for the thermal kernels `g_u(ω) e^{-iωs}`.
Energies are measured in units of the bath scale `D`.
-/

namespace ImpurityComplexity.AnalyticSectorial

open Complex Finset Metric MeasureTheory Sectorial

/-! ## The thermal factors near the origin -/

/-- `max(1, |e^z|) ≤ |1 + e^z|` on `|Im z| ≤ π/2`. -/
lemma max_le_norm {z : ℂ} (h : |z.im| ≤ Real.pi / 2) : max 1 ‖exp z‖ ≤ ‖1 + exp z‖ := by
  have hc : 0 ≤ (exp z).re := by
    rw [exp_re]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (abs_le.mp h).1 (abs_le.mp h).2)
  refine max_le ?_ ?_
  · refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm _))
    simp only [add_re, one_re]; linarith
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]
    nlinarith

/-- `max(1, |e^{βω}|) ≤ 2 |1 + e^{βω}|` on both regions. -/
lemma max_le_region {β : ℝ} (hβ : 0 ≤ β) {ω : ℂ}
    (h : |ω.im| ≤ |ω.re| ∨ β * |ω.im| ≤ Real.pi / 2) :
    max 1 ‖exp (β * ω)‖ ≤ 2 * ‖1 + exp (β * ω)‖ := by
  rcases h with h | h
  · refine max_le_two_mul ?_
    rw [re_ofReal_mul, im_ofReal_mul, abs_mul, abs_mul]; gcongr
  · refine (max_le_norm ?_).trans (by linarith [norm_nonneg (1 + exp (β * ω))])
    rwa [im_ofReal_mul, abs_mul, abs_of_nonneg hβ]

lemma one_add_exp_ne' {β : ℝ} (hβ : 0 ≤ β) {ω : ℂ}
    (h : |ω.im| ≤ |ω.re| ∨ β * |ω.im| ≤ Real.pi / 2) : 1 + exp (β * ω) ≠ 0 := by
  have := (le_max_left _ _).trans (max_le_region hβ h)
  intro h0; rw [h0, norm_zero] at this; linarith

/-- **`|g_u| ≤ 2`** for `|Im ω| ≤ |Re ω|` and for `β |Im ω| ≤ π/2`. -/
lemma norm_gu_le' {β u : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) {ω : ℂ}
    (h : |ω.im| ≤ |ω.re| ∨ β * |ω.im| ≤ Real.pi / 2) : ‖gu β u ω‖ ≤ 2 := by
  have hβ := hu.trans huβ
  have h3 : ‖exp (u * ω)‖ ≤ max 1 ‖exp (β * ω)‖ := by
    rw [norm_exp, norm_exp, re_ofReal_mul, re_ofReal_mul]
    rcases le_total 0 ω.re with h4 | h4
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (by gcongr))
    · exact le_max_of_le_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu h4))
  rw [gu, norm_div, div_le_iff₀ (norm_pos_iff.mpr (one_add_exp_ne' hβ h))]
  exact h3.trans (max_le_region hβ h)

/-- The factors of the kernel are admissible at inverse temperature `β`. -/
theorem admB_kernel {β u s : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) (hs : 0 ≤ s) :
    AdmB β fun ω => gu β u ω * exp (-I * ω * s) where
  diff := by
    intro z hz
    have := one_add_exp_ne' (hu.trans huβ) (ω := z) (hz.imp le_of_lt le_of_lt)
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold gu
    fun_prop (disch := assumption)
  bound := by
    intro z hz h0
    rw [norm_mul]
    have h1 : ‖exp (-I * z * s)‖ ≤ 1 := by
      rw [norm_exp, Real.exp_le_one_iff]
      simp; nlinarith
    calc _ ≤ 2 * 1 := mul_le_mul (norm_gu_le' hu huβ hz) h1 (norm_nonneg _) zero_le_two
      _ = 2 := by norm_num

/-! ## Decay on the axis -/

/-- `e^{-c|t|/4}`. -/
noncomputable def vt (c t : ℝ) : ℝ := Real.exp (-(c / 4 * |t|))

lemma vt_int {c : ℝ} (hc : 0 < c) : Integrable (vt c) := by
  have hcont : Continuous (vt c) := by unfold vt; fun_prop
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic (a := c / 4) (by positivity) 0).congr_fun (fun t ht => ?_)
      measurableSet_Iic
    simp only [vt, abs_of_nonpos (Set.mem_Iic.mp ht)]; congr 1; ring
  · refine (integrableOn_exp_mul_Ioi (a := -(c / 4)) (by linarith) 0).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    simp only [vt, abs_of_pos (Set.mem_Ioi.mp ht)]; congr 1; ring

lemma wt_eq (c t : ℝ) : wt c t = vt c t * vt c t := by
  rw [wt, vt, ← Real.exp_add]; congr 1; ring

lemma vt_le_one {c : ℝ} (hc : 0 < c) (t : ℝ) : vt c t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma vt_far {c R t : ℝ} (hc : 0 < c) (ht : R ≤ |t|) : vt c t ≤ Real.exp (-(c / 4 * R)) :=
  Real.exp_le_exp.mpr (neg_le_neg (by gcongr))

lemma abs_mul_vt {c : ℝ} (hc : 0 < c) (t : ℝ) : |t| * vt c t ≤ 4 / c := by
  have h1 := Real.add_one_le_exp (c / 4 * |t|)
  rw [vt, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc |t| = 4 / c * (c / 4 * |t|) := by field_simp
    _ ≤ _ := by gcongr; linarith

/-- `x e^{-2x} ≤ 1/2`. -/
lemma mul_exp_le {x : ℝ} : x * Real.exp (-(2 * x)) ≤ 1 / 2 := by
  have h1 := Real.add_one_le_exp (2 * x)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith

/-! ## Choice of the parameters -/

/-- The depth `min(h₀, π/(2β))` of the contour at the singular points. -/
lemma exists_depth {h₀ β : ℝ} (hh₀ : 0 < h₀) (hβ : 0 < β) : ∃ h : ℝ, 0 < h ∧ h ≤ h₀ ∧
    β * h ≤ Real.pi / 2 ∧ 1 / h ≤ (1 / h₀ + 1) * (2 + β) := by
  have hpi := Real.pi_gt_three
  have h0 : 0 < 1 / h₀ := by positivity
  refine ⟨min h₀ (Real.pi / (2 * β)), lt_min hh₀ (by positivity), min_le_left _ _, ?_, ?_⟩
  · calc β * min h₀ (Real.pi / (2 * β)) ≤ β * (Real.pi / (2 * β)) := by
          gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  · rcases min_choice h₀ (Real.pi / (2 * β)) with h1 | h1
    · rw [h1]; nlinarith
    · rw [h1, one_div_div]
      have : 2 * β / Real.pi ≤ β := by rw [div_le_iff₀ (by positivity)]; nlinarith
      nlinarith

/-- The number of nodes per panel. -/
lemma exists_nodes {L T : ℝ} (hT0 : 0 ≤ T) (hL1 : 1 ≤ 2 * L) : ∃ N : ℕ, N ≠ 0 ∧
    (N : ℝ) ≤ (6 + 4 * T) * L ∧ (1 / 2 : ℝ) ^ N ≤ Real.exp (-L) * Real.exp (-T) := by
  have hl2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  have hL0 : 0 < L := by linarith
  set Y := (L + T) / Real.log 2 with hY
  have hY0 : 0 ≤ Y := by positivity
  refine ⟨⌈Y⌉₊ + 1, by omega, ?_, ?_⟩
  · have h1 : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY0
    have h2 : Y ≤ 2 * (L + T) := by
      rw [hY, div_le_iff₀ hl2']; nlinarith
    have h3 : T ≤ T * (2 * L) := le_mul_of_one_le_right hT0 hL1
    push_cast; linarith
  · set N := ⌈Y⌉₊ + 1 with hN
    have h1 : Y * Real.log 2 ≤ N * Real.log 2 := by
      gcongr; exact (Nat.le_ceil Y).trans (by rw [hN]; push_cast; linarith)
    rw [hY, div_mul_cancel₀ _ hl2'.ne'] at h1
    have h2 : (1 / 2 : ℝ) ^ N = Real.exp (-(N * Real.log 2)) := by
      rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast, one_div,
        inv_pow]
    rw [h2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

/-- The cutoff. -/
lemma exists_cutoff {c ρ E0 L : ℝ} (hc : 0 < c) (hρ0 : 0 ≤ ρ) (hE00 : 0 ≤ E0) (hL1 : 1 ≤ 2 * L) :
    ∃ R : ℝ, 0 < R ∧ ρ ≤ R ∧ R ≤ (4 / c * (1 + 4 * E0) + 2 * ρ + 2) * L ∧
      Real.exp (-(c / 4 * R)) ≤ Real.exp (-L) * Real.exp (-(2 * E0)) := by
  have hL0 : 0 < L := by linarith
  have h0 : 0 ≤ 4 / c * (L + 2 * E0) := by positivity
  refine ⟨4 / c * (L + 2 * E0) + ρ + 1, by positivity, by linarith, ?_, ?_⟩
  · have h1 : E0 ≤ E0 * (2 * L) := le_mul_of_one_le_right hE00 hL1
    have h2 : ρ ≤ ρ * (2 * L) := le_mul_of_one_le_right hρ0 hL1
    have h3 : 4 / c * (L + 2 * E0) ≤ 4 / c * (L + 2 * (E0 * (2 * L))) := by gcongr
    calc _ ≤ 4 / c * (L + 2 * (E0 * (2 * L))) + ρ * (2 * L) + 2 * L := by linarith
      _ = _ := by ring
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : c / 4 * (4 / c * (L + 2 * E0) + ρ + 1) = L + 2 * E0 + c / 4 * (ρ + 1) := by
      field_simp; ring
    have h2 : 0 ≤ c / 4 * (ρ + 1) := by positivity
    linarith

/-- The two parts of the error. -/
lemma error_le {B E0 ε e p : ℝ} (hB : 0 ≤ B) (hE00 : 0 ≤ E0) (hε : 0 < ε)
    (hp : p ≤ ε * Real.exp (-(2 * B))) (he : e ≤ ε * Real.exp (-(2 * E0))) :
    B * p + E0 * e ≤ ε := by
  have h1 : B * p ≤ 1 / 2 * ε := by
    calc _ ≤ B * (ε * Real.exp (-(2 * B))) := by gcongr
      _ = B * Real.exp (-(2 * B)) * ε := by ring
      _ ≤ _ := by gcongr; exact mul_exp_le
  have h2 : E0 * e ≤ 1 / 2 * ε := by
    calc _ ≤ E0 * (ε * Real.exp (-(2 * E0))) := by gcongr
      _ = E0 * Real.exp (-(2 * E0)) * ε := by ring
      _ ≤ _ := by gcongr; exact mul_exp_le
  linarith

/-- The logarithm in the number of panels. -/
lemma log_panels {h₀ β h R L r1 q : ℝ} (hh₀ : 0 < h₀) (hβ : 0 < β) (hh : 0 < h) (hR : 0 < R)
    (hr1 : 0 < r1) (hL1 : 1 ≤ 2 * L) (hinv : 1 / h ≤ (1 / h₀ + 1) * (2 + β)) (hRL : R ≤ r1 * L)
    (hq : q = (2 * r1 + 2) * (1 / h₀ + 1)) :
    Real.log ((2 * R + h) / h) ≤
      (Real.log q + 1) * (Real.log (2 + β) + Real.log L + 1) := by
  have hL0 : 0 < L := by linarith
  have h0 : 0 < 1 / h₀ := by positivity
  have hq1 : 1 ≤ q := by rw [hq]; nlinarith
  have hX : 0 ≤ Real.log (2 + β) + Real.log L := by
    rw [← Real.log_mul (by positivity) hL0.ne']
    exact Real.log_nonneg (by nlinarith)
  have h2 : (2 * R + h) / h ≤ q * ((2 + β) * L) := by
    have h3 : (2 * R + h) / h = 2 * R * (1 / h) + 1 := by field_simp
    have h5 : 1 ≤ (1 / h₀ + 1) * (2 + β) := by nlinarith
    have h4 : 1 ≤ 2 * L * ((1 / h₀ + 1) * (2 + β)) := by nlinarith
    calc _ ≤ 2 * (r1 * L) * ((1 / h₀ + 1) * (2 + β)) + 2 * L * ((1 / h₀ + 1) * (2 + β)) := by
          rw [h3]; gcongr
      _ = _ := by rw [hq]; ring
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hL0.ne'] at h3
  have := mul_nonneg (Real.log_nonneg hq1) hX
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {Γ : ℂ → E} {S : Finset ℝ} {σ h₀ C c β h ρ : ℝ}

/-- The rule at given cutoff `R` and `N` nodes per panel. -/
theorem IsAnalyticSectorial.rule (G : IsAnalyticSectorial Γ S σ h₀ C c) (hh : 0 < h) (hh0 : h ≤ h₀)
    (hβ : 0 ≤ β) (hβh : β * h ≤ Real.pi / 2) (hρ : ∀ s ∈ S, |s| ≤ ρ) {N : ℕ} (hN : N ≠ 0)
    {R : ℝ} (hR : 0 < R) (hρR : ρ ≤ R) :
    ∃ l : List (ℂ × ℂ),
      (l.length : ℝ) ≤ (96 / σ * (#S * (4 * Real.log ((2 * R + h) / h))) + 1) * N ∧
      (∀ p ∈ l, p.1 ∈ adom S σ h₀ ∧ p.1.im < 0 ∧ ‖p.1‖ ≤ 2 * R + h₀) ∧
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
  obtain ⟨l, a1, a2, a3, a4⟩ := G.chain hh hh0 hβ hβh hρ hN R n n2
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

/-- **Lemma 3, quadrature, analytic sectorial densities.** At inverse temperature `β` one rule with
    `O([log(2 + β) + log log (1/ε)] log (1/ε))` nodes in the lower half plane serves every
    admissible factor, in particular all kernels `g_u(ω) e^{-iωs}` with `0 ≤ u ≤ β` and `s ≥ 0`.
    The constant depends only on the density, and the sum of the weights is bounded. -/
theorem quadrature (G : IsAnalyticSectorial Γ S σ h₀ C c) : ∃ K : ℝ, 0 < K ∧
    ∀ β ε : ℝ, 0 < β → 0 < ε → ε < 1 / 2 → ∃ l : List (ℂ × ℂ),
      (l.length : ℝ) ≤
        K * (Real.log (2 + β) + Real.log (Real.log (1 / ε)) + 1) * Real.log (1 / ε) ∧
      (∀ p ∈ l, p.1 ∈ adom S σ h₀ ∧ p.1.im < 0 ∧ ‖p.1‖ ≤ K * Real.log (1 / ε)) ∧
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
  obtain ⟨l, a1, a2, a3, a4⟩ := G.rule hhp hh0 hβ.le hβh hρ hN hR0 hρR
  have hmain : ∀ F, AdmB β F → Integrable (fun x : ℝ => F x • Γ x) ∧
      ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε := by
    intro F hF
    obtain ⟨b1, b2⟩ := a4 F hF
    rw [← hE0] at b2
    exact ⟨b1, b2.trans (error_le (by positivity) hE00 hε hNe he)⟩
  have hc32 : 0 ≤ c3 * c2 := by positivity
  have hAW : 0 ≤ 3 * A * W := by positivity
  have hrh : 0 ≤ 2 * r1 + 2 * h₀ := by positivity
  refine ⟨l, ?_, fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1, (a2 p hp).2.2.trans ?_⟩,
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
