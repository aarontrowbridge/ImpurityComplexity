import ImpurityComplexity.FoldsAnalytic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Rescaled bands

Level `x` of the bath has energy `α(v) x + μ(v)` at time `v`. `drivenFam_band'`: the driven family
is the phase `e^{-i(φ(s) - φ(s'))}` times the undriven family at time `τ(s) - τ(s')` and temperature
`α(0) β`, with `τ = ∫₀ α`, `φ = ∫₀ μ`, if `μ(0) = 0`. `band_rule`, `band_isQuad`, `band_quadrature`:
the nodes and weights of Lemma 3 serve every rescaled band. `fam_sub_le_sectorial`: the family moves
by at most `C (R |s - s'| + R^{-a})` in time. `band_discretize_sectorial`, `steps_sectorial`: the
error of a nearby, or piecewise constant, `α̃`.
-/

namespace ImpurityComplexity.Rescaled

open Complex MeasureTheory Set Sectorial Exchange
open scoped Interval

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {Γ : ℂ → E}

/-- The primitive `∫₀ˢ f`. -/
noncomputable def prim (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ v in (0 : ℝ)..s, f v

/-- **The driven family** `J(s, s', u)`: level `x` has energy `ε x v` at time `v`. -/
noncomputable def drivenFam (Γ : ℂ → E) (β u : ℝ) (ε : ℝ → ℝ → ℝ) (s s' : ℝ) : E :=
  ∫ x : ℝ, (gu β u (ε x 0) * exp (-I * ((prim (ε x) s - prim (ε x) s' : ℝ) : ℂ))) • Γ x

/-- Rescaled band: `ε_x(v) = α(v) x + μ(v)`. -/
def band (α μ : ℝ → ℝ) (x v : ℝ) : ℝ := α v * x + μ v

/-- The rule `l` applied to a rescaled band: node `z` has energy `α(v) z + μ(v)` at time `v`. -/
noncomputable def bandRule (l : List (ℂ × ℂ)) (Γ : ℂ → E) (β u : ℝ) (α μ : ℝ → ℝ) (s s' : ℝ) : E :=
  ruleSum l fun z => (gu β u (α 0 * z + μ 0) *
    exp (-I * ((z * prim α s + prim μ s) - (z * prim α s' + prim μ s')))) • Γ z

/-! ## The kernel identity -/

lemma prim_band {α μ : ℝ → ℝ} {s : ℝ} (hα : IntervalIntegrable α volume 0 s)
    (hμ : IntervalIntegrable μ volume 0 s) (x : ℝ) :
    prim (band α μ x) s = prim α s * x + prim μ s := by
  unfold prim band
  rw [intervalIntegral.integral_add (hα.mul_const x) hμ, intervalIntegral.integral_mul_const]

/-- The phase of node `z` is the integral of its energy. -/
lemma node_phase {α μ : ℝ → ℝ} {s : ℝ} (hα : IntervalIntegrable α volume 0 s)
    (hμ : IntervalIntegrable μ volume 0 s) (z : ℂ) :
    z * prim α s + prim μ s = ∫ v in (0 : ℝ)..s, ((α v : ℂ) * z + μ v) := by
  have h1 : IntervalIntegrable (fun v => (α v : ℂ)) volume 0 s :=
    ⟨Integrable.ofReal hα.1, Integrable.ofReal hα.2⟩
  have h2 : IntervalIntegrable (fun v => (μ v : ℂ)) volume 0 s :=
    ⟨Integrable.ofReal hμ.1, Integrable.ofReal hμ.2⟩
  unfold prim
  rw [intervalIntegral.integral_add (h1.mul_const z) h2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, mul_comm]

lemma gu_scale (β u c : ℝ) (z : ℂ) : gu β u (c * z) = gu (c * β) (c * u) z := by
  unfold gu; push_cast; ring_nf

lemma phase_split (z : ℂ) (a b c d : ℝ) :
    exp (-I * ((z * a + b) - (z * c + d))) =
      exp (-I * (b - d : ℝ)) * exp (-I * z * (a - c : ℝ)) := by
  rw [← exp_add]; congr 1; push_cast; ring

/-- **Kernel identity for rescaled bands.** -/
theorem drivenFam_band {α μ : ℝ → ℝ} {s s' : ℝ} (hα : IntervalIntegrable α volume 0 s)
    (hα' : IntervalIntegrable α volume 0 s') (hμ : IntervalIntegrable μ volume 0 s)
    (hμ' : IntervalIntegrable μ volume 0 s') (β u : ℝ) :
    drivenFam Γ β u (band α μ) s s' = exp (-I * (prim μ s - prim μ s' : ℝ)) •
      ∫ x : ℝ, (gu β u (α 0 * x + μ 0) * exp (-I * x * (prim α s - prim α s' : ℝ))) • Γ x := by
  unfold drivenFam
  rw [← integral_smul]
  congr 1; funext x
  rw [prim_band hα hμ, prim_band hα' hμ', smul_smul]
  congr 1
  have := phase_split x (prim α s) (prim μ s) (prim α s') (prim μ s')
  simp only [band]
  push_cast at this ⊢
  rw [mul_comm (x : ℂ) _, mul_comm (x : ℂ) _] at this
  rw [this]; ring

/-- **Kernel identity, `μ(0) = 0`.** The driven family is the phase times the undriven family at
    time `τ(s) - τ(s')` and temperature `α(0) β`. -/
theorem drivenFam_band' {α μ : ℝ → ℝ} {s s' : ℝ} (hα : IntervalIntegrable α volume 0 s)
    (hα' : IntervalIntegrable α volume 0 s') (hμ : IntervalIntegrable μ volume 0 s)
    (hμ' : IntervalIntegrable μ volume 0 s') (hμ0 : μ 0 = 0) (β u : ℝ) :
    drivenFam Γ β u (band α μ) s s' = exp (-I * (prim μ s - prim μ s' : ℝ)) •
      ∫ x : ℝ, (gu (α 0 * β) (α 0 * u) x *
        exp (-I * x * (prim α s - prim α s' : ℝ))) • Γ x := by
  rw [drivenFam_band hα hα' hμ hμ' β u, hμ0, ofReal_zero]
  simp_rw [add_zero, gu_scale]

lemma ruleSum_smul (l : List (ℂ × ℂ)) (c : ℂ) (f : ℂ → E) :
    ruleSum l (fun z => c • f z) = c • ruleSum l f := by
  induction l with
  | nil => simp [ruleSum]
  | cons p l ih =>
    simp only [ruleSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, smul_comm]

lemma bandRule_eq (l : List (ℂ × ℂ)) {α μ : ℝ → ℝ} (hμ0 : μ 0 = 0) (β u s s' : ℝ) :
    bandRule l Γ β u α μ s s' = exp (-I * (prim μ s - prim μ s' : ℝ)) •
      ruleSum l (fun z => (gu (α 0 * β) (α 0 * u) z *
        exp (-I * z * (prim α s - prim α s' : ℝ))) • Γ z) := by
  rw [← ruleSum_smul]
  unfold bandRule
  congr 1; funext z
  rw [smul_smul, phase_split, hμ0, ofReal_zero, add_zero, gu_scale]; ring_nf

/-! ## One rule for all rescaled bands -/

lemma norm_phase (r : ℝ) : ‖exp (-I * (r : ℂ))‖ = 1 := by
  rw [norm_exp]; simp

lemma prim_sub_nonneg {α : ℝ → ℝ} (hα : ∀ v, 0 ≤ α v) (hαi : ∀ s, IntervalIntegrable α volume 0 s)
    {s s' : ℝ} (hs : s' ≤ s) : 0 ≤ prim α s - prim α s' := by
  unfold prim
  rw [intervalIntegral.integral_interval_sub_left (hαi s) (hαi s')]
  exact intervalIntegral.integral_nonneg hs fun v _ => hα v

/-- **Rescaled quadrature.** A rule for all admissible factors (Lemma 3) serves the driven family of
    every rescaled band with `α ≥ 0`, `μ(0) = 0`: same nodes and weights, node `z` with energy
    `α(v) z + μ(v)`, uniformly in `s' ≤ s`, `u` and `β`. -/
theorem band_rule {q : List (ℂ × ℂ)} {ε : ℝ}
    (hq : ∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤ ε)
    {α μ : ℝ → ℝ} (hα : ∀ v, 0 ≤ α v) (hμ0 : μ 0 = 0) (hαi : ∀ s, IntervalIntegrable α volume 0 s)
    (hμi : ∀ s, IntervalIntegrable μ volume 0 s) {β u s s' : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β)
    (hs : s' ≤ s) :
    ‖drivenFam Γ β u (band α μ) s s' - bandRule q Γ β u α μ s s'‖ ≤ ε := by
  rw [drivenFam_band' (hαi s) (hαi s') (hμi s) (hμi s') hμ0, bandRule_eq q hμ0, ← smul_sub,
    norm_smul, norm_phase, one_mul]
  exact hq (fun z => gu (α 0 * β) (α 0 * u) z * exp (-I * z * (prim α s - prim α s' : ℝ)))
    (adm_kernel (mul_nonneg (hα 0) hu) (mul_le_mul_of_nonneg_left huβ (hα 0))
      (prim_sub_nonneg hα hαi hs))

/-- **Rescaled quadrature, Lemma 3.** For sectorial `Γ`, one rule with `O(log² (1/ε))` nodes serves
    the driven families of all rescaled bands, at all temperatures and times. -/
theorem band_quadrature {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
      GoodNodes S σ (Real.exp (K * Real.log (1 / ε))) q ∧ mass Γ q ≤ K * Real.log (1 / ε) ∧
      ∀ α μ : ℝ → ℝ, (∀ v, 0 ≤ α v) → μ 0 = 0 → (∀ s, IntervalIntegrable α volume 0 s) →
        (∀ s, IntervalIntegrable μ volume 0 s) → ∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → s' ≤ s →
        ‖drivenFam Γ β u (band α μ) s s' - bandRule q Γ β u α μ s s'‖ ≤ ε := by
  obtain ⟨K, hK, h⟩ := quadrature G
  refine ⟨K, hK, fun ε hε hε2 => ?_⟩
  obtain ⟨q, a1, a2, a3, a4⟩ := h ε hε hε2
  exact ⟨q, a1, a2, a3, fun α μ hα hμ0 hαi hμi β u s s' hu huβ hs =>
    band_rule (fun F hF => (a4 F hF).2) hα hμ0 hαi hμi hu huβ hs⟩

/-! ## Continuity in time -/

lemma continuous_gu (β u : ℝ) : Continuous fun y : ℝ => gu β u y := by
  have h1 : Continuous fun y : ℝ => exp ((u : ℂ) * y) := by fun_prop
  have h2 : Continuous fun y : ℝ => 1 + exp ((β : ℂ) * y) := by fun_prop
  refine h1.div h2 fun y => ?_
  have := one_add_exp_real_ne (β * y)
  push_cast at this; exact this

/-- `|g_u| ≤ 1` on the real axis. -/
lemma norm_gu_real {β u : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) (y : ℝ) : ‖gu β u y‖ ≤ 1 := by
  have e : gu β u y = ((Real.exp (u * y) / (1 + Real.exp (β * y)) : ℝ) : ℂ) := by
    unfold gu; push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_le_one (by positivity)]
  rcases le_total 0 y with h | h
  · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right huβ h)
    linarith [Real.exp_pos (β * y)]
  · have := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu h)
    linarith [Real.exp_pos (β * y)]

lemma norm_exp_sub_le (x s s' : ℝ) :
    ‖exp (-I * x * s) - exp (-I * x * s')‖ ≤ |x| * |s - s'| := by
  have e : exp (-I * x * s) - exp (-I * x * s') =
      exp (-I * (x * s' : ℝ)) * (exp (I * ((-(x * (s - s')) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← exp_add]; congr 2 <;> push_cast <;> ring
  rw [e, norm_mul, norm_phase, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_neg, abs_mul]

lemma norm_exp_sub_le_two (x s s' : ℝ) : ‖exp (-I * x * s) - exp (-I * x * s')‖ ≤ 2 := by
  have h : ∀ r : ℝ, ‖exp (-I * x * r)‖ = 1 := fun r => by
    rw [show -I * (x : ℂ) * r = -I * (x * r : ℝ) by push_cast; ring, norm_phase]
  linarith [norm_sub_le (exp (-I * x * s)) (exp (-I * x * s')), h s, h s']

/-- **Modulus of continuity in time.** For a continuous factor `g` with `|g| ≤ 1` on the axis,
    splitting at `|x| = R`. -/
theorem osc_sub_le (hi : Integrable fun x : ℝ => Γ x) {g : ℝ → ℂ} (hg : Continuous g)
    (hg1 : ∀ x, ‖g x‖ ≤ 1) (s s' : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ‖(∫ x : ℝ, (g x * exp (-I * x * s)) • Γ x) - ∫ x : ℝ, (g x * exp (-I * x * s')) • Γ x‖ ≤
      R * |s - s'| * (∫ x : ℝ, ‖Γ x‖) + 2 * ∫ x in {x : ℝ | R < |x|}, ‖Γ x‖ := by
  have hb : ∀ s x : ℝ, ‖g x * exp (-I * x * s)‖ ≤ 1 := fun s x => by
    rw [norm_mul, show -I * (x : ℂ) * s = -I * (x * s : ℝ) by push_cast; ring, norm_phase, mul_one]
    exact hg1 x
  have hI : ∀ s : ℝ, Integrable fun x : ℝ => (g x * exp (-I * x * s)) • Γ x := fun s =>
    hi.bdd_smul 1 ((hg.mul (by fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (hb s))
  set A := {x : ℝ | R < |x|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_abs.measurable
  have hbound : Integrable fun x : ℝ => R * |s - s'| * ‖Γ x‖ + 2 * A.indicator (fun x => ‖Γ x‖) x :=
    (hi.norm.const_mul _).add ((hi.norm.indicator hA).const_mul 2)
  rw [← integral_sub (hI s) (hI s')]
  refine (norm_integral_le_of_norm_le hbound (Filter.Eventually.of_forall fun x => ?_)).trans
    (le_of_eq ?_)
  · rw [← sub_smul, norm_smul, ← mul_sub, norm_mul]
    have h1 := hg1 x
    have h0 := norm_nonneg (Γ x)
    have h2 := abs_nonneg (s - s')
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have := norm_exp_sub_le_two x s s'
      calc _ ≤ 1 * 2 * ‖Γ x‖ := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hR h2) h0]
    · rw [indicator_of_notMem hx]
      have hxR : |x| ≤ R := not_lt.mp hx
      have := (norm_exp_sub_le x s s').trans (mul_le_mul_of_nonneg_right hxR h2)
      calc _ ≤ 1 * (R * |s - s'|) * ‖Γ x‖ := by gcongr
        _ = _ := by ring
  · rw [integral_add (hi.norm.const_mul _) ((hi.norm.indicator hA).const_mul 2), integral_const_mul,
      integral_const_mul, integral_indicator hA]

/-- **Modulus of continuity of the family** `J(s, u)`. -/
theorem fam_sub_le (hi : Integrable fun x : ℝ => Γ x) {β u : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β)
    (s s' : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ‖(∫ x : ℝ, (gu β u x * exp (-I * x * s)) • Γ x) - ∫ x : ℝ, (gu β u x * exp (-I * x * s')) • Γ x‖
      ≤ R * |s - s'| * (∫ x : ℝ, ‖Γ x‖) + 2 * ∫ x in {x : ℝ | R < |x|}, ‖Γ x‖ :=
  osc_sub_le hi (continuous_gu β u) (norm_gu_real hu huβ) s s' hR

/-! ## Sectorial densities -/

section Sectorial

variable {S : Finset ℝ} {σ C r a : ℝ}

/-- Sectorial densities are integrable on the axis. -/
lemma integrable_sectorial (G : IsSectorial Γ S σ C r a) : Integrable fun x : ℝ => Γ x := by
  obtain ⟨_, -, hq⟩ := quadrature G
  obtain ⟨_, -, -, -, h⟩ := hq (1 / 4) (by norm_num) (by norm_num)
  simpa using (h (fun _ => 1) ⟨differentiableOn_const _, fun _ _ _ => by simp⟩).1

/-- Far from `S` a sectorial density decays like `|x|^{-1-a}` on the axis. -/
lemma far_bound (G : IsSectorial Γ S σ C r a) : ∃ R₀ K : ℝ, 1 ≤ R₀ ∧ 0 ≤ K ∧
    ∀ y : ℝ, R₀ ≤ |y| → ‖Γ y‖ ≤ K * |y| ^ (-1 - a) := by
  set M := ∑ y ∈ S, |y|
  have hM : ∀ y ∈ S, |y| ≤ M := fun y hy => Finset.single_le_sum (fun z _ => abs_nonneg z) hy
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun z _ => abs_nonneg z
  have hC : 0 ≤ C := C_nonneg' G
  refine ⟨2 * M + 2, C / 2 ^ (-1 - a), by linarith, by positivity, fun y hy => ?_⟩
  have hS : (S : Set ℝ).Nonempty := ⟨0, G.zero_mem⟩
  have hd : |y| / 2 ≤ dS S y := by
    unfold dS
    refine (Metric.le_infDist hS).mpr fun z hz => ?_
    rw [Real.dist_eq]
    have := hM z hz
    have := abs_sub_abs_le_abs_sub y z
    linarith
  have hy0 : 0 < |y| := by linarith
  have hd1 : 1 ≤ dS S y := by linarith
  have hdom : (y : ℂ) ∈ dom S σ := by
    show |(y : ℂ).im| < σ * dS S (y : ℂ).re
    simp only [ofReal_im, abs_zero, ofReal_re]
    exact mul_pos G.σ_pos (by linarith)
  have h1 := G.far _ hdom (by simpa using hd1)
  simp only [ofReal_re] at h1
  calc ‖Γ y‖ ≤ C * dS S y ^ (-1 - a) := h1
    _ ≤ C * (|y| / 2) ^ (-1 - a) := by
        have h2 : (0 : ℝ) < |y| / 2 := by positivity
        have h3 : -1 - a ≤ 0 := by linarith [G.a_pos]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h2 hd h3) hC
    _ = C / 2 ^ (-1 - a) * |y| ^ (-1 - a) := by
        rw [Real.div_rpow hy0.le (by norm_num)]; ring

lemma half_tail {K R a : ℝ} (ha : 0 < a) (hR : 0 < R) {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ x, R < x → f x ≤ K * x ^ (-1 - a)) : ∫ x in Ioi R, f x ≤ K / a * R ^ (-a) := by
  have hint : IntegrableOn (fun x : ℝ => K * x ^ (-1 - a)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hR).const_mul K
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall hf0) hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx => hf x hx))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hR,
    show -1 - a + 1 = -a by ring]
  field_simp

/-- **Tails of a sectorial density** on the axis: `∫_{|x| > R} ‖Γ‖ ≤ C' R^{-a}` for `R ≥ 1`. -/
theorem tail_sectorial (G : IsSectorial Γ S σ C r a) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ R : ℝ, 1 ≤ R →
    ∫ x in {x : ℝ | R < |x|}, ‖Γ x‖ ≤ C' * R ^ (-a) := by
  have ha := G.a_pos
  have hi := integrable_sectorial G
  obtain ⟨R₀, K, hR₀, hK, hb⟩ := far_bound G
  set N := ∫ x : ℝ, ‖Γ x‖
  have hN : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  refine ⟨2 * K / a + N * R₀ ^ a, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRa : 0 < R ^ (-a) := Real.rpow_pos_of_pos hR0 _
  have hNR : 0 ≤ N * R₀ ^ a * R ^ (-a) := by positivity
  rcases le_total R₀ R with h | h
  · have hA : {x : ℝ | R < |x|} = Ioi R ∪ Iio (-R) := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
      constructor <;> rintro (h | h)
      exacts [Or.inl h, Or.inr (by linarith), Or.inl h, Or.inr (by linarith)]
    have hdisj : Disjoint (Ioi R) (Iio (-R)) :=
      Set.disjoint_left.mpr fun x h1 h2 => by simp only [mem_Ioi, mem_Iio] at h1 h2; linarith
    have h1 : ∫ x in Ioi R, ‖Γ x‖ ≤ K / a * R ^ (-a) :=
      half_tail ha hR0 (fun _ => norm_nonneg _) fun x hx => by
        have := hb x (by rw [abs_of_pos (hR0.trans hx)]; linarith)
        rwa [abs_of_pos (hR0.trans hx)] at this
    have e2 : ∫ x in Iio (-R), ‖Γ x‖ = ∫ x in Ioi R, ‖Γ ((-x : ℝ) : ℂ)‖ := by
      rw [← integral_Iic_eq_integral_Iio]
      exact (integral_comp_neg_Ioi R (fun x : ℝ => ‖Γ x‖)).symm
    have h2 : ∫ x in Iio (-R), ‖Γ x‖ ≤ K / a * R ^ (-a) := by
      rw [e2]
      refine half_tail ha hR0 (fun _ => norm_nonneg _) fun x hx => ?_
      have := hb (-x) (by rw [abs_neg, abs_of_pos (hR0.trans hx)]; linarith)
      rwa [abs_neg, abs_of_pos (hR0.trans hx)] at this
    rw [hA, setIntegral_union hdisj measurableSet_Iio hi.norm.integrableOn hi.norm.integrableOn]
    calc _ ≤ K / a * R ^ (-a) + K / a * R ^ (-a) := add_le_add h1 h2
      _ = 2 * K / a * R ^ (-a) := by ring
      _ ≤ _ := by rw [add_mul]; linarith
  · calc _ ≤ N :=
          setIntegral_le_integral hi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ N * (R₀ ^ a * R ^ (-a)) := by
          refine le_mul_of_one_le_right hN ?_
          rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact Real.rpow_le_rpow hR0.le h ha.le
      _ ≤ _ := by
          have : 0 ≤ 2 * K / a * R ^ (-a) := by positivity
          rw [add_mul]; linarith

/-- **Modulus of continuity, sectorial `Γ`.** `‖J(s, u) - J(s', u)‖ ≤ C' (R |s - s'| + R^{-a})` for
    all `R ≥ 1`, all real `s, s'` and `0 ≤ u ≤ β`. -/
theorem fam_sub_le_sectorial (G : IsSectorial Γ S σ C r a) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ β u s s' R : ℝ, 0 ≤ u → u ≤ β → 1 ≤ R →
    ‖(∫ x : ℝ, (gu β u x * exp (-I * x * s)) • Γ x) - ∫ x : ℝ, (gu β u x * exp (-I * x * s')) • Γ x‖
      ≤ C' * (R * |s - s'| + R ^ (-a)) := by
  obtain ⟨C₁, hC₁, ht⟩ := tail_sectorial G
  have hi := integrable_sectorial G
  set N := ∫ x : ℝ, ‖Γ x‖
  have hN : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  refine ⟨N + 2 * C₁, by positivity, fun β u s s' R hu huβ hR => ?_⟩
  refine (fam_sub_le hi hu huβ s s' (by linarith)).trans ?_
  have := ht R hR
  have h1 : 0 ≤ R * |s - s'| := by positivity
  have h2 : 0 ≤ R ^ (-a) := by positivity
  nlinarith

end Sectorial

/-! ## Discretizing the drive -/

lemma prim_sub_sub {α α' : ℝ → ℝ} (hαi : ∀ s, IntervalIntegrable α volume 0 s)
    (hα'i : ∀ s, IntervalIntegrable α' volume 0 s) {t η s s' : ℝ}
    (hη : ∀ v ∈ Icc 0 t, |α v - α' v| ≤ η) (hs' : 0 ≤ s') (hs : s' ≤ s) (hst : s ≤ t) :
    |(prim α s - prim α s') - (prim α' s - prim α' s')| ≤ η * (s - s') := by
  unfold prim
  rw [intervalIntegral.integral_interval_sub_left (hαi s) (hαi s'),
    intervalIntegral.integral_interval_sub_left (hα'i s) (hα'i s'),
    ← intervalIntegral.integral_sub ((hαi s').symm.trans (hαi s)) ((hα'i s').symm.trans (hα'i s))]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s') (b := s) (C := η)
    (f := fun v => α v - α' v) fun v hv => by
      rw [uIoc_of_le hs] at hv
      exact hη v ⟨hs'.trans hv.1.le, hv.2.trans hst⟩
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs)] at this

/-- **Discretizing the band drive.** Replacing `α` by `α̃` with `α̃(0) = α(0)` and `|α - α̃| ≤ η` on
    `[0, t]`, for instance by a piecewise constant `α̃`, changes the driven family by at most
    `R η (s - s') ∫‖Γ‖ + 2 ∫_{|x| > R} ‖Γ‖`, for every `R ≥ 0`. -/
theorem band_discretize (hi : Integrable fun x : ℝ => Γ x) {α α' μ : ℝ → ℝ} (h0 : α' 0 = α 0)
    (hαi : ∀ s, IntervalIntegrable α volume 0 s) (hα'i : ∀ s, IntervalIntegrable α' volume 0 s)
    (hμi : ∀ s, IntervalIntegrable μ volume 0 s) {t η : ℝ} (hη : ∀ v ∈ Icc 0 t, |α v - α' v| ≤ η)
    {β u s s' R : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) (hs' : 0 ≤ s') (hs : s' ≤ s) (hst : s ≤ t)
    (hR : 0 ≤ R) :
    ‖drivenFam Γ β u (band α μ) s s' - drivenFam Γ β u (band α' μ) s s'‖ ≤
      R * (η * (s - s')) * (∫ x : ℝ, ‖Γ x‖) + 2 * ∫ x in {x : ℝ | R < |x|}, ‖Γ x‖ := by
  rw [drivenFam_band (hαi s) (hαi s') (hμi s) (hμi s'),
    drivenFam_band (hα'i s) (hα'i s') (hμi s) (hμi s'), h0, ← smul_sub, norm_smul, norm_phase,
    one_mul]
  have hg : Continuous fun x : ℝ => gu β u (α 0 * x + μ 0) := by
    have := (continuous_gu β u).comp ((continuous_const.mul continuous_id).add continuous_const :
      Continuous fun x : ℝ => α 0 * x + μ 0)
    simpa [Function.comp_def] using this
  refine (osc_sub_le hi hg (fun x => ?_) _ _ hR).trans ?_
  · have := norm_gu_real hu huβ (α 0 * x + μ 0); push_cast at this; exact this
  · have hN : 0 ≤ ∫ x : ℝ, ‖Γ x‖ := integral_nonneg fun _ => norm_nonneg _
    have := prim_sub_sub hαi hα'i hη hs' hs hst
    gcongr

/-- **Discretizing the band drive, sectorial `Γ`.** If `α̃(0) = α(0)` and `|α - α̃| ≤ η` on
    `[0, t]` with `0 < η t ≤ 1`, the driven family changes by at most `C' (η t)^{a/(1+a)}`. -/
theorem band_discretize_sectorial {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (α α' μ : ℝ → ℝ) (t η : ℝ), α' 0 = α 0 →
      (∀ s, IntervalIntegrable α volume 0 s) → (∀ s, IntervalIntegrable α' volume 0 s) →
      (∀ s, IntervalIntegrable μ volume 0 s) → (∀ v ∈ Icc 0 t, |α v - α' v| ≤ η) →
      0 < η * t → η * t ≤ 1 → ∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s' → s' ≤ s → s ≤ t →
      ‖drivenFam Γ β u (band α μ) s s' - drivenFam Γ β u (band α' μ) s s'‖ ≤
        C' * (η * t) ^ (a / (1 + a)) := by
  have ha := G.a_pos
  obtain ⟨C₁, hC₁, ht⟩ := tail_sectorial G
  have hi := integrable_sectorial G
  set N := ∫ x : ℝ, ‖Γ x‖
  have hN : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  refine ⟨N + 2 * C₁, by positivity, fun α α' μ t η h0 hαi hα'i hμi hη hηt hηt1 β u s s' hu huβ
    hs' hs hst => ?_⟩
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0 ⟨le_rfl, hs'.trans (hs.trans hst)⟩)
  set R := (η * t) ^ (-1 / (1 + a)) with hRdef
  have hR1 : 1 ≤ R := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hηt hηt1
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
  have e1 : R * (η * t) = (η * t) ^ (a / (1 + a)) := by
    rw [hRdef, ← Real.rpow_add_one hηt.ne']; congr 1; field_simp; ring
  have e2 : R ^ (-a) = (η * t) ^ (a / (1 + a)) := by
    rw [hRdef, ← Real.rpow_mul hηt.le]; congr 1; field_simp
  refine (band_discretize hi h0 hαi hα'i hμi hη hu huβ hs' hs hst (R := R) (by linarith)).trans ?_
  have h1 : R * (η * (s - s')) ≤ R * (η * t) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hη0) (by linarith)
  have h2 := ht R hR1
  have h3 : 0 ≤ (η * t) ^ (a / (1 + a)) := by positivity
  rw [e1] at h1; rw [e2] at h2
  nlinarith

/-! ## Piecewise constant drives -/

/-- `α` frozen on pieces of length `t / N`: `α̃(v) = α(t k / N)` for
    `t k / N ≤ v < t (k + 1) / N`. -/
noncomputable def steps (α : ℝ → ℝ) (t : ℝ) (N : ℕ) (v : ℝ) : ℝ := α (t / N * ⌊v * N / t⌋₊)

lemma steps_zero (α : ℝ → ℝ) (t : ℝ) (N : ℕ) : steps α t N 0 = α 0 := by simp [steps]

lemma grid_le {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : N ≠ 0) (v : ℝ) :
    0 ≤ t / N * ⌊v * N / t⌋₊ ∧ t / N * ⌊v * N / t⌋₊ ≤ max v 0 ∧
      (0 ≤ v → v - t / N * ⌊v * N / t⌋₊ < t / N) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  refine ⟨by positivity, ?_, fun hv => ?_⟩
  · rcases le_total 0 v with hv | hv
    · have h1 : (⌊v * N / t⌋₊ : ℝ) ≤ v * N / t := Nat.floor_le (by positivity)
      have h2 : t / N * ⌊v * N / t⌋₊ ≤ t / N * (v * N / t) := by gcongr
      rw [show t / N * (v * N / t) = v by field_simp] at h2
      exact h2.trans (le_max_left _ _)
    · rw [Nat.floor_eq_zero.mpr (by
        have : v * N / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) ht.le
        linarith)]
      simp
  · have h1 : v * N / t < ⌊v * N / t⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : t / N * (v * N / t) < t / N * (⌊v * N / t⌋₊ + 1) := by gcongr
    rw [show t / N * (v * N / t) = v by field_simp] at h2
    linarith

lemma steps_close {α : ℝ → ℝ} {ℓ : NNReal} (hα : LipschitzWith ℓ α) {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hN : N ≠ 0) {v : ℝ} (hv : 0 ≤ v) : |α v - steps α t N v| ≤ ℓ * t / N := by
  obtain ⟨-, h1, h2⟩ := grid_le ht hN v
  rw [max_eq_left hv] at h1
  have := hα.dist_le_mul v (t / N * ⌊v * N / t⌋₊)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (show 0 ≤ v - t / N * ⌊v * N / t⌋₊ by linarith)]
    at this
  unfold steps
  calc _ ≤ ℓ * (v - t / N * ⌊v * N / t⌋₊) := this
    _ ≤ ℓ * (t / N) := by gcongr; exact (h2 hv).le
    _ = _ := by ring

lemma steps_int {α : ℝ → ℝ} (hα : Continuous α) {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : N ≠ 0)
    (s : ℝ) : IntervalIntegrable (steps α t N) volume 0 s := by
  have hm : Measurable (steps α t N) := by
    have h1 : Measurable fun v : ℝ => ((⌊v * N / t⌋₊ : ℕ) : ℝ) :=
      (measurable_from_nat (f := (Nat.cast : ℕ → ℝ))).comp
        (Measurable.nat_floor ((measurable_id.mul_const _).div_const _))
    exact hα.measurable.comp (measurable_const.mul h1)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := |s|)).exists_bound_of_continuousOn
    hα.continuousOn
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := B) ?_ hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun v hv => ?_))
  · rw [uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · obtain ⟨h1, h2, -⟩ := grid_le ht hN v
    have hv' : max v 0 ≤ |s| := by
      rw [uIoc] at hv
      refine max_le (hv.2.trans (max_le (abs_nonneg _) (le_abs_self _))) (abs_nonneg _)
    exact hB _ ⟨h1, h2.trans hv'⟩

/-- **Number of pieces.** For `ℓ`-Lipschitz `α`, freezing `α` on `N ≥ ℓ t²` pieces of `[0, t]`
    changes the driven family by at most `C' (ℓ t² / N)^{a/(1+a)}`: `poly(t, ℓ, 1/ε)` pieces give
    error `ε`. -/
theorem steps_sectorial {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (α μ : ℝ → ℝ) (ℓ : NNReal) (t : ℝ) (N : ℕ), LipschitzWith ℓ α →
      (∀ s, IntervalIntegrable μ volume 0 s) → 0 < (ℓ : ℝ) → 0 < t → N ≠ 0 → ℓ * t ^ 2 ≤ N →
      ∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s' → s' ≤ s → s ≤ t →
      ‖drivenFam Γ β u (band α μ) s s' - drivenFam Γ β u (band (steps α t N) μ) s s'‖ ≤
        C' * (ℓ * t ^ 2 / N) ^ (a / (1 + a)) := by
  obtain ⟨C', hC', h⟩ := band_discretize_sectorial G
  refine ⟨C', hC', fun α μ ℓ t N hα hμi hℓ ht hN hN' β u s s' hu huβ hs' hs hst => ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have e : ℓ * t / N * t = ℓ * t ^ 2 / N := by ring
  have := h α (steps α t N) μ t (ℓ * t / N) (steps_zero α t N)
    (fun s => hα.continuous.intervalIntegrable 0 s) (steps_int hα.continuous ht hN) hμi
    (fun v hv => steps_close hα ht hN hv.1) (by rw [e]; positivity)
    (by rw [e, div_le_one hN0]; exact hN') β u s s' hu huβ hs' hs hst
  rwa [e] at this

/-! ## Matrix densities -/

section Matrix

open scoped Matrix.Norms.L2Operator

variable {m : ℕ} {Γm : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- **Kernel identity for rescaled bands**, in terms of the kernel `KΓ` of Theorem 1. -/
theorem drivenFam_KΓ {α μ : ℝ → ℝ} {s s' : ℝ} (hα : IntervalIntegrable α volume 0 s)
    (hα' : IntervalIntegrable α volume 0 s') (hμ : IntervalIntegrable μ volume 0 s)
    (hμ' : IntervalIntegrable μ volume 0 s') (hμ0 : μ 0 = 0) (β u : ℝ) :
    drivenFam Γm β u (band α μ) s s' = exp (-I * (prim μ s - prim μ s' : ℝ)) •
      KΓ Γm (α 0 * β) (prim α s - prim α s') (α 0 * u) :=
  drivenFam_band' hα hα' hμ hμ' hμ0 β u

/-- **Rescaled quadrature from `IsQuad`.** A rule for the undriven kernels of `Γ` at temperature
    `α(0) β` and all times serves the driven family of the rescaled band. -/
theorem band_isQuad {q : List (ℂ × ℂ)} {ε β : ℝ} {α μ : ℝ → ℝ}
    (hq : ∀ T, Folds.IsQuad Γm (α 0 * β) T ε q) (hα : ∀ v, 0 ≤ α v) (hμ0 : μ 0 = 0)
    (hαi : ∀ s, IntervalIntegrable α volume 0 s) (hμi : ∀ s, IntervalIntegrable μ volume 0 s)
    {u s s' : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) (hs : s' ≤ s) :
    ‖drivenFam Γm β u (band α μ) s s' - bandRule q Γm β u α μ s s'‖ ≤ ε := by
  rw [drivenFam_KΓ (hαi s) (hαi s') (hμi s) (hμi s') hμ0, bandRule_eq q hμ0, ← smul_sub,
    norm_smul, norm_phase, one_mul]
  exact hq _ _ _ (prim_sub_nonneg hα hαi hs) le_rfl (mul_nonneg (hα 0) hu)
    (mul_le_mul_of_nonneg_left huβ (hα 0))

end Matrix

end ImpurityComplexity.Rescaled
