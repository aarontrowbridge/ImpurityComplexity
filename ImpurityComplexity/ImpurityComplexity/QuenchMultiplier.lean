import ImpurityComplexity.QuenchApprox
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Liouville

/-!
# Channel multipliers

A channel of the quench problem may carry a multiplier `φ(|ω|)`. `Mult`: `φ` and `φ'` are holomorphic
in the sector `|Im ω| < Re ω`, bounded by `B`, and `φ' = φ̄` in the band. The kernel of two channels
is the integral of `Γ` against a function `half`, which lives on one half plane. It is admissible for
the quadrature rule (`half_adm`) and a multiple of a test function in the band (`half_lip`).
`mult_reflect`: a bounded holomorphic `φ` is a multiplier with `φ'(z) = conj φ(z̄)`.
-/

namespace ImpurityComplexity.Quench

open Sectorial ComplexConjugate

/-- Multipliers: `φ` is holomorphic in the sector and bounded by `B`, `φ'` continues `φ̄` from the
    band, and `M` is a Lipschitz constant in the band. -/
structure Mult (Δ E B M : ℝ) (φ φ' : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ {z | |z.im| < z.re}
  diff' : DifferentiableOn ℂ φ' {z | |z.im| < z.re}
  bound : ∀ z : ℂ, 0 < z.re → |z.im| ≤ z.re → ‖φ z‖ ≤ B
  bound' : ∀ z : ℂ, 0 < z.re → |z.im| ≤ z.re → ‖φ' z‖ ≤ B
  conj_eq : ∀ x : ℝ, Δ ≤ x → x ≤ E → φ' x = conj (φ x)
  lip : ∀ x y : ℝ, Δ ≤ x → x ≤ E → Δ ≤ y → y ≤ E → ‖φ x - φ y‖ ≤ M * |x - y|

variable {Δ E B M : ℝ} {f f' g g' : ℂ → ℂ}

lemma Mult.symm (h : Mult Δ E B M f f') : Mult Δ E B M f' f where
  diff := h.diff'
  diff' := h.diff
  bound := h.bound'
  bound' := h.bound
  conj_eq x h1 h2 := by rw [h.conj_eq x h1 h2, Complex.conj_conj]
  lip x y h1 h2 h3 h4 := by
    rw [h.conj_eq x h1 h2, h.conj_eq y h3 h4, ← map_sub, Complex.norm_conj]
    exact h.lip x y h1 h2 h3 h4

lemma Mult.one (hB : 1 ≤ B) : Mult Δ E B 0 (fun _ => 1) fun _ => 1 where
  diff := differentiableOn_const _
  diff' := differentiableOn_const _
  bound _ _ _ := by simpa using hB
  bound' _ _ _ := by simpa using hB
  conj_eq _ _ _ := by simp
  lip _ _ _ _ _ _ := by simp

/-- **Every bounded holomorphic function on the sector is a multiplier**, with `φ'(z) = conj φ(z̄)` and
    Lipschitz constant `2B/Δ` in the band. -/
theorem mult_reflect (hΔ : 0 < Δ) (hf : DifferentiableOn ℂ f {z | |z.im| < z.re})
    (hb : ∀ z : ℂ, 0 < z.re → |z.im| ≤ z.re → ‖f z‖ ≤ B) :
    Mult Δ E B (2 * B / Δ) f fun z => conj (f (conj z)) := by
  have ho : IsOpen {z : ℂ | |z.im| < z.re} := isOpen_lt (by fun_prop) (by fun_prop)
  refine ⟨hf, fun z hz => ?_, hb, fun z h1 h2 => ?_, fun x _ _ => ?_, ?_⟩
  · have hz' : conj z ∈ {z : ℂ | |z.im| < z.re} := by
      show |(conj z).im| < (conj z).re
      rw [Complex.conj_im, Complex.conj_re, abs_neg]; exact hz
    have h := (hf.differentiableAt (ho.mem_nhds hz')).conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  · rw [Complex.norm_conj]
    exact hb _ (by simpa using h1) (by simpa using h2)
  · show conj (f (conj (x : ℂ))) = _
    rw [Complex.conj_ofReal]
  · intro x y hx _ hy _
    -- Cauchy's estimate on the disc of radius `z / 2` about `z`
    have hin : ∀ z ∈ {z : ℂ | Δ ≤ z.re ∧ z.im = 0}, ∀ w ∈ Metric.closedBall z (z.re / 2),
        |w.im| < w.re := by
      intro z hz w hw
      have h0 : 0 < z.re := hΔ.trans_le hz.1
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have h1 : (w.re - z.re) ^ 2 + w.im ^ 2 ≤ (z.re / 2) ^ 2 := by
        calc _ = ‖w - z‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
                hz.2]; ring
          _ ≤ _ := by gcongr
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg (w.re - z.re - w.im), sq_nonneg (w.re - z.re + w.im)]
    have hd : ∀ z ∈ {z : ℂ | Δ ≤ z.re ∧ z.im = 0}, ‖deriv f z‖ ≤ 2 * B / Δ := by
      intro z hz
      have h0 : 0 < z.re := hΔ.trans_le hz.1
      have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := z.re / 2) (C := B)
        (f := f) (by linarith) (DifferentiableOn.diffContOnCl_ball (U := {z | |z.im| < z.re}) hf
          fun w hw => hin z hz w hw) fun w hw => by
          have := hin z hz w (Metric.sphere_subset_closedBall hw)
          exact hb w ((abs_nonneg _).trans_lt this) this.le
      have hB : 0 ≤ B := (norm_nonneg _).trans (hb z h0 (by rw [hz.2, abs_zero]; exact h0.le))
      refine h1.trans ?_
      rw [div_div_eq_mul_div, mul_comm B 2]
      gcongr
      exact hz.1
    have hc : Convex ℝ {z : ℂ | Δ ≤ z.re ∧ z.im = 0} := by
      intro z hz w hw s t hs ht hst
      obtain ⟨h1, h2⟩ := hz
      obtain ⟨h3, h4⟩ := hw
      refine ⟨?_, by simp [h2, h4]⟩
      have : (s • z + t • w).re = s * z.re + t * w.re := by simp
      rw [this]
      calc Δ = s * Δ + t * Δ := by rw [← add_mul, hst, one_mul]
        _ ≤ _ := by gcongr
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 2 * B / Δ)
      (s := {z : ℂ | Δ ≤ z.re ∧ z.im = 0}) (x := (y : ℂ)) (y := (x : ℂ))
      (fun z hz => hf.differentiableAt (ho.mem_nhds (hin z hz z (Metric.mem_closedBall_self
        (by have := hΔ.trans_le hz.1; positivity))))) hd hc ⟨by simpa using hy, by simp⟩
      ⟨by simpa using hx, by simp⟩
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h

/-- The factor `f(eω) g(eω) e^{-iωs}` on the half plane `e Re ω > 0`, `e = ±1`. -/
noncomputable def half (e : ℝ) (f g : ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  if 0 < e * z.re then f (e * z) * g (e * z) * Complex.exp (-Complex.I * z * s) else 0

section half
variable {e s T : ℝ} (he : |e| = 1) (hΔ : 0 < Δ) (hB : 0 < B) (hM : 0 ≤ M) (hs : 0 ≤ s) (hsT : s ≤ T)
  (hf : Mult Δ E B M f f') (hg : Mult Δ E B M g g')

include he in
lemma sector_mul {z : ℂ} (h : 0 < e * z.re) :
    ((e : ℂ) * z).re = |z.re| ∧ |((e : ℂ) * z).im| = |z.im| := by
  have h1 : ((e : ℂ) * z).re = e * z.re := by simp
  have h2 : ((e : ℂ) * z).im = e * z.im := by simp
  rw [h1, h2, abs_mul, he, one_mul]
  exact ⟨by rw [← abs_of_pos h, abs_mul, he, one_mul], rfl⟩

include he hs hf hg in
lemma half_norm {z : ℂ} (h : |z.im| ≤ |z.re|) (hz : z.im ≤ 0) : ‖half e f g s z‖ ≤ B ^ 2 := by
  unfold half
  split_ifs with h1
  · obtain ⟨a1, a2⟩ := sector_mul he h1
    have h0 : 0 < ((e : ℂ) * z).re := by simpa using h1
    have b1 := hf.bound _ h0 (by rw [a1, a2]; exact h)
    have b2 := hg.bound _ h0 (by rw [a1, a2]; exact h)
    have b3 : ‖Complex.exp (-Complex.I * z * s)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp; nlinarith
    rw [norm_mul, norm_mul]
    calc _ ≤ B * B * 1 := by
          have := (norm_nonneg _).trans b1
          gcongr
      _ = _ := by ring
  · rw [norm_zero]; positivity

include he hB hs hf hg in
/-- The factors are admissible for the quadrature rule. -/
lemma half_adm : Adm fun z => ((B : ℂ) ^ 2)⁻¹ * half e f g s z where
  diff := by
    intro z hz
    have hz' : |z.im| < |z.re| := hz
    have hr : z.re ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hz'; exact absurd hz' (not_lt.mpr (abs_nonneg _))
    have he0 : e ≠ 0 := fun h0 => by simp [h0] at he
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.const_mul ?_ _)
    rcases lt_or_gt_of_ne (mul_ne_zero he0 hr) with h1 | h1
    · have hev : half e f g s =ᶠ[nhds z] fun _ => 0 := by
        have : ∀ᶠ y : ℂ in nhds z, e * y.re < 0 :=
          (by fun_prop : Continuous fun y : ℂ => e * y.re).continuousAt.eventually (gt_mem_nhds h1)
        filter_upwards [this] with y hy
        simp [half, not_lt.mpr hy.le]
      exact (differentiableAt_const _).congr_of_eventuallyEq hev
    · have hev : half e f g s =ᶠ[nhds z] fun y => f (e * y) * g (e * y) *
          Complex.exp (-Complex.I * y * s) := by
        have : ∀ᶠ y : ℂ in nhds z, 0 < e * y.re :=
          (by fun_prop : Continuous fun y : ℂ => e * y.re).continuousAt.eventually (lt_mem_nhds h1)
        filter_upwards [this] with y hy
        simp [half, hy]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      obtain ⟨a1, a2⟩ := sector_mul he h1
      have ho : IsOpen {z : ℂ | |z.im| < z.re} := isOpen_lt (by fun_prop) (by fun_prop)
      have hm : {z : ℂ | |z.im| < z.re} ∈ nhds ((e : ℂ) * z) := ho.mem_nhds (by
        show |((e : ℂ) * z).im| < ((e : ℂ) * z).re
        rw [a1, a2]; exact hz')
      have d1 : DifferentiableAt ℂ (fun y : ℂ => (e : ℂ) * y) z := by fun_prop
      have d2 : DifferentiableAt ℂ (fun y => f (e * y)) z :=
        DifferentiableAt.comp z (hf.diff.differentiableAt hm) d1
      have d3 : DifferentiableAt ℂ (fun y => g (e * y)) z :=
        DifferentiableAt.comp z (hg.diff.differentiableAt hm) d1
      exact (d2.mul d3).mul (by fun_prop)
  bound := by
    intro z hz h0
    have hn : ‖((B : ℂ) ^ 2)⁻¹‖ = (B ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hB.le]
    rw [norm_mul, hn, inv_mul_le_iff₀ (by positivity)]
    have := half_norm he hs hf hg hz h0
    nlinarith [sq_nonneg B]

include he hΔ hB hM hs hsT hf hg in
lemma half_bound {x : ℝ} (_hx : Band Δ E x) :
    ‖half e f g s x‖ ≤ B ^ 2 * (1 + T + 1 / Δ) + 2 * B * M := by
  have h1 := half_norm he hs hf hg (z := x) (by simp) (by simp)
  have h2 : 0 ≤ T := hs.trans hsT
  have h3 : 0 ≤ B ^ 2 * (T + 1 / Δ) + 2 * B * M := by positivity
  linarith

lemma norm_phase_real (s x : ℝ) : ‖Complex.exp (-Complex.I * x * s)‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma phase_lip (hs : 0 ≤ s) (x y : ℝ) :
    ‖Complex.exp (-Complex.I * x * s) - Complex.exp (-Complex.I * y * s)‖ ≤ s * |x - y| := by
  have e1 : Complex.exp (-Complex.I * x * s) - Complex.exp (-Complex.I * y * s) =
      Complex.exp (-Complex.I * y * s) * (Complex.exp (Complex.I * ((-(s * (x - y)) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [e1, norm_mul, norm_phase_real, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hs]

include he hΔ hB hM hs hsT hf hg in
/-- The factors are multiples of test functions in the band. -/
lemma half_lip {x y : ℝ} (hx : Band Δ E x) (hy : Band Δ E y) :
    ‖half e f g s x - half e f g s y‖ ≤ (B ^ 2 * (1 + T + 1 / Δ) + 2 * B * M) * |x - y| := by
  have hT : 0 ≤ T := hs.trans hsT
  have n1 := half_norm he hs hf hg (z := x) (by simp) (by simp)
  have n2 := half_norm he hs hf hg (z := y) (by simp) (by simp)
  have hpos : ∀ v : ℝ, 0 < e * v → e * v = |v| := fun v hv => by
    rw [← abs_of_pos hv, abs_mul, he, one_mul]
  have hneg : ∀ v : ℝ, ¬ 0 < e * v → -(e * v) = |v| := fun v hv => by
    rw [← abs_of_nonpos (not_lt.mp hv), abs_mul, he, one_mul]
  -- opposite half axes are `2Δ` apart
  have far : Δ ≤ |x - y| → ∀ t, t ≤ B ^ 2 → t ≤ (B ^ 2 * (1 + T + 1 / Δ) + 2 * B * M) * |x - y| := by
    intro h t ht
    calc t ≤ B ^ 2 * (1 / Δ) * Δ := by rw [mul_assoc, one_div_mul_cancel hΔ.ne', mul_one]; exact ht
      _ ≤ (B ^ 2 * (1 + T + 1 / Δ) + 2 * B * M) * |x - y| := by
        have : 0 ≤ B ^ 2 * (1 + T) + 2 * B * M := by positivity
        gcongr
        linarith
  have hd : |x - y| = |e * x - e * y| := by rw [← mul_sub, abs_mul, he, one_mul]
  by_cases h1 : 0 < e * x <;> by_cases h2 : 0 < e * y
  · have r1 := hpos x h1
    have r2 := hpos y h2
    have c1 : ((e : ℂ) * x) = ((e * x : ℝ) : ℂ) := by push_cast; rfl
    have c2 : ((e : ℂ) * y) = ((e * y : ℝ) : ℂ) := by push_cast; rfl
    simp only [half, Complex.ofReal_re, h1, h2, ite_true, c1, c2]
    have x1 := hx.1; have x2 := hx.2; have y1 := hy.1; have y2 := hy.2
    rw [← r1] at x1 x2
    rw [← r2] at y1 y2
    have l1 := hf.lip _ _ x1 x2 y1 y2
    have l2 := hg.lip _ _ x1 x2 y1 y2
    rw [← hd] at l1 l2
    have b1 := hf.bound ((e * y : ℝ) : ℂ) (by simpa using h2) (by simpa using h2.le)
    have b2 := hg.bound ((e * x : ℝ) : ℂ) (by simpa using h1) (by simpa using h1.le)
    have b3 := hg.bound ((e * y : ℝ) : ℂ) (by simpa using h2) (by simpa using h2.le)
    have p1 := norm_phase_real s x
    have p2 := phase_lip hs x y
    generalize Complex.exp (-Complex.I * x * s) = Px at p1 p2 ⊢
    generalize Complex.exp (-Complex.I * y * s) = Py at p2 ⊢
    generalize f ((e * x : ℝ) : ℂ) = fx at l1 ⊢
    generalize f ((e * y : ℝ) : ℂ) = fy at l1 b1 ⊢
    generalize g ((e * x : ℝ) : ℂ) = gx at l2 b2 ⊢
    generalize g ((e * y : ℝ) : ℂ) = gy at l2 b3 ⊢
    have e1 : fx * gx * Px - fy * gy * Py =
        (fx - fy) * gx * Px + fy * (gx - gy) * Px + fy * gy * (Px - Py) := by ring
    have t1 : ‖(fx - fy) * gx * Px‖ ≤ M * |x - y| * B := by
      rw [norm_mul, norm_mul, p1, mul_one]; gcongr
    have t2 : ‖fy * (gx - gy) * Px‖ ≤ B * (M * |x - y|) := by
      rw [norm_mul, norm_mul, p1, mul_one]; gcongr
    have t3 : ‖fy * gy * (Px - Py)‖ ≤ B * B * (T * |x - y|) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul (mul_le_mul b1 b3 (norm_nonneg _) hB.le) (p2.trans ?_) (norm_nonneg _)
        (by positivity)
      gcongr
    rw [e1]
    refine (norm_add₃_le).trans ((add_le_add_three t1 t2 t3).trans ?_)
    have : 0 ≤ B ^ 2 * (1 + 1 / Δ) * |x - y| := by positivity
    linarith
  · have e2 : half e f g s y = 0 := by simp [half, h2]
    rw [e2, sub_zero]
    refine far ?_ _ n1
    rw [hd]
    have := hneg y h2
    have := hpos x h1
    have := le_abs_self (e * x - e * y)
    linarith [hx.1, hy.1]
  · have e2 : half e f g s x = 0 := by simp [half, h1]
    rw [e2, zero_sub, norm_neg]
    refine far ?_ _ n2
    rw [hd]
    have := hneg x h1
    have := hpos y h2
    have := neg_abs_le (e * x - e * y)
    linarith [hx.1, hy.1]
  · have e2 : half e f g s x = 0 := by simp [half, h1]
    have e3 : half e f g s y = 0 := by simp [half, h2]
    rw [e2, e3, sub_zero, norm_zero]
    positivity

end half

end ImpurityComplexity.Quench
