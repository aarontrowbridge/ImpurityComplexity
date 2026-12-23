import ImpurityComplexity.RationalDensityKernel

/-!
# Positive rational densities

`rational_density`: a nonnegative scalar sectorial density with compact support on `ℝ` equals
`|q/P|²` up to `ε` in `L¹`, with `O(log² (1/ε))` poles, all in the open lower half plane and in a
fixed disc.

The quadrature rule is applied to the Cauchy kernel with pole at `ω + iη`. This gives the Poisson
integral of `(1 + x²) γ(x)` at height `η`, uniformly in `ω`. The Poisson integral is nonnegative,
so a small constant restores positivity, and its `L¹` distance to the density is `O(η^θ)`.
-/

namespace ImpurityComplexity.Sectorial

open Complex Finset Metric MeasureTheory Filter Topology Polynomial Rational

variable {γ : ℂ → ℂ} {S : Finset ℝ} {σ C r a : ℝ}

/-- A sectorial density is integrable on the axis. -/
lemma integrable_axis (G : IsSectorial γ S σ C r a) : Integrable fun x : ℝ => γ x := by
  obtain ⟨K, _, h⟩ := quadrature G
  obtain ⟨l, _, _, _, h4⟩ := h (1 / 4) (by norm_num) (by norm_num)
  have := (h4 (fun _ => 1) ⟨by fun_prop, fun _ _ _ => by norm_num⟩).1
  simpa using this

lemma wt_integrable (S : Finset ℝ) (M : ℝ) {p : ℝ} (hp : -1 < p) : Integrable (wt S M p) := by
  have h := integrable_finsetSum S fun s _ => abs_rpow_integrable hp s M
  refine h.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Set.Icc (-M) M
  · simp only [wt, Set.indicator_of_mem hx]
  · simp only [wt, Set.indicator_of_notMem hx, Finset.sum_const_zero]

/-- Choice of the exponent of the smoothing scale. -/
lemma exists_scale {θ A : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) : ∃ m : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    A * (ε ^ m) ^ θ ≤ ε / 2 := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * A + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_ge ((1 + j) / θ)
  rw [div_le_iff₀ hθ] at hm
  refine ⟨m, fun ε h0 h1 => ?_⟩
  have h2 : (ε ^ m) ^ θ ≤ ε * (1 / 2) ^ j := by
    calc (ε ^ m) ^ θ = ε ^ (m * θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
      _ ≤ ε ^ (((1 + j : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge h0 (by linarith) (by push_cast; exact hm)
      _ = ε * ε ^ j := by rw [Real.rpow_natCast, pow_add, pow_one]
      _ ≤ _ := by gcongr
  rw [lt_div_iff₀ (by positivity)] at hj
  have h3 : A * (1 / 2) ^ j ≤ 1 / 2 := by
    have : 0 < (1 / 2 : ℝ) ^ j := by positivity
    linarith
  calc A * (ε ^ m) ^ θ ≤ A * (ε * (1 / 2) ^ j) := by gcongr
    _ = ε * (A * (1 / 2) ^ j) := by ring
    _ ≤ ε * (1 / 2) := by gcongr
    _ = ε / 2 := by ring

/-- **Positive rational density.** Let `γ` be a scalar sectorial density that is real and
    nonnegative on `ℝ` and vanishes on `ℝ` outside `[Δ, E]`. Up to `ε` in `L¹(ℝ)` it equals
    `|q/P|²` with `deg q < deg P = O(log² (1/ε))`, and the zeros of `P` lie in the open lower half
    plane and in a disc that does not depend on `ε`. -/
theorem rational_density (G : IsSectorial γ S σ C r a) {Δ E : ℝ}
    (hpos : ∀ x : ℝ, 0 ≤ (γ x).re ∧ (γ x).im = 0)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc Δ E → γ x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q P : ℂ[X],
      P.Monic ∧ q.degree < P.degree ∧ (P.natDegree : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
      (∀ z : ℂ, P.IsRoot z → z.im < 0 ∧ ‖z‖ ≤ K) ∧
      Integrable (fun ω : ℝ => ‖q.eval (ω : ℂ) / P.eval (ω : ℂ)‖ ^ 2 - (γ ω).re) ∧
      ∫ ω : ℝ, |‖q.eval (ω : ℂ) / P.eval (ω : ℂ)‖ ^ 2 - (γ ω).re| ≤ ε := by
  have hσ := G.σ_pos
  set θ := min r 1 / 2 with hθ
  have hmr : 0 < min r 1 := lt_min G.r_pos one_pos
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 2 := by have := min_le_right r 1; linarith
  -- the support and the disc
  set M : ℝ := ∑ s ∈ S, |s| with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hM : ∀ s ∈ S, |s| ≤ M := fun s hs =>
    Finset.single_le_sum (f := fun s => |s|) (fun i _ => abs_nonneg i) hs
  have hv : ∀ x : ℝ, max |Δ| |E| < |x| → γ x = 0 := fun x hx => hsupp x fun h => by
    have := abs_le_max_abs_abs h.1 h.2
    linarith
  -- the density with weight `1 + x²`
  have G0 : IsSectorial γ S σ C (2 * θ) a :=
    G.lower (by positivity) (by have := min_le_left r 1; linarith)
  have G1 := mul_one_add_sq G0 hv hM
  set Γ : ℂ → ℂ := fun z => (1 + z ^ 2) * γ z with hΓ
  set C1 := (1 + 4 * M ^ 2) * C with hC1
  set g : ℝ → ℝ := fun x => (1 + x ^ 2) * (γ x).re with hg
  have hgx : ∀ x : ℝ, Γ x = g x := fun x => by
    have : γ x = ((γ x).re : ℂ) := Complex.ext (by simp) (by simp [(hpos x).2])
    simp only [hΓ, hg]; rw [this]; push_cast; simp
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (by positivity) (hpos x).1
  have hv1 : ∀ x : ℝ, max |Δ| |E| < |x| → Γ x = 0 := fun x hx => by
    simp only [hΓ]; rw [hv x hx, mul_zero]
  have hi := integrable_axis G1
  have hgi : Integrable g := hi.re.congr (Eventually.of_forall fun x => by
    show (Γ x).re = g x
    rw [hgx, ofReal_re])
  -- smoothing
  obtain ⟨A, hA, hsm⟩ := smoothing (θ := θ) (H := 16 * C1 / σ) (g := g)
    (w := wt S (2 * M) (θ - 1)) hθ0 (by linarith)
    (by have := C_nonneg' G1; positivity) S.finite_toSet hgi (wt_integrable S _ (by linarith))
    (wt_nonneg S _ _) (fun u hu v hv' => by
      have := holder G1 hθ1 hM0 hv1 hM (u := u) (v := v) (by exact_mod_cast hu)
        (by exact_mod_cast hv')
      rwa [hgx, hgx, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this)
  obtain ⟨m, hm⟩ := exists_scale hθ0 hA
  obtain ⟨K0, hK0, hquad⟩ := quadrature G1
  refine ⟨K0 * (m + 6 : ℕ) ^ 2 + 4 + (2 * M + 1), by positivity, fun ε h0 h1 => ?_⟩
  set K := K0 * (m + 6 : ℕ) ^ 2 + 4 + (2 * M + 1) with hK
  set η := ε ^ m with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := pow_le_one₀ h0.le (by linarith)
  have hε6 : 10 * ε ^ 6 ≤ ε / 2 := by
    have : ε ^ 5 ≤ (1 / 2) ^ 5 := by gcongr
    calc 10 * ε ^ 6 = 10 * ε * ε ^ 5 := by ring
      _ ≤ 10 * ε * (1 / 2) ^ 5 := by gcongr
      _ ≤ ε / 2 := by linarith
  obtain ⟨l, a1, a2, _, a4⟩ := hquad (ε ^ (m + 6)) (by positivity) (by
    calc ε ^ (m + 6) ≤ ε ^ 1 := pow_le_pow_of_le_one h0.le (by linarith) (by omega)
      _ < 1 / 2 := by rwa [pow_one])
  have hfr := frac_im_sub_le (fun q hq => (a2 q hq).2.1) hη0 hgx hi fun F hF => (a4 F hF).2
  have he : ε ^ (m + 6) / η = ε ^ 6 := by rw [pow_add, hη]; field_simp
  rw [he] at hfr
  set t := poles Γ η l with ht
  have hπ := Real.pi_gt_three
  have hfr2 : ∀ ω : ℝ, |(frac t ω).im / Real.pi - (∫ x, poi η (x - ω) * g x) / Real.pi| ≤
      ε ^ 6 := fun ω => by
    rw [← sub_div, abs_div, abs_of_pos Real.pi_pos]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans (hfr ω)
  have hP0 : ∀ ω : ℝ, 0 ≤ (∫ x, poi η (x - ω) * g x) / Real.pi := fun ω =>
    div_nonneg (integral_nonneg fun x => mul_nonneg (poi_nonneg hη0 _) (hg0 x)) Real.pi_pos.le
  have htn : ∀ p ∈ t, p.1.im < 0 ∧ ‖p.1‖ ≤ K := by
    intro p hp
    obtain ⟨q, hq, hq0, hq1⟩ := mem_poles hp
    obtain ⟨b1, b2, _⟩ := a2 q hq
    constructor
    · rw [hq1]; simp; linarith
    · have h2 : |q.1.re| ≤ M := by
        by_contra h
        exact hq0 (eq_zero_outside G1 hv1 hM b1 (not_le.mp h))
      have h3 := norm_le_of_dom G1 b1
      have h4 : ‖(η : ℂ) * I‖ = η := by simp [abs_of_pos hη0]
      rw [hq1]
      refine (norm_sub_le _ _).trans ?_
      have : 0 ≤ K0 * (m + 6 : ℕ) ^ 2 := by positivity
      rw [h4, hK]; linarith
  obtain ⟨q, hq1, hq2⟩ := rational_square t (fun p hp => (htn p hp).1) (2 * ε ^ 6) fun ω => by
    have := (abs_le.mp (hfr2 ω)).1
    have := hP0 ω
    have : 0 < ε ^ 6 := by positivity
    linarith
  have hPd : (den t * (X + Polynomial.C I)).natDegree = t.length + 1 := by
    rw [natDegree_mul (den_monic t).ne_zero (X_add_C_ne_zero _), den_natDegree, natDegree_X_add_C]
  -- the error
  obtain ⟨b, hb1, hb2, hb3⟩ := hsm η hη0
  have hmaj : ∀ᵐ ω : ℝ,
      ‖‖q.eval (ω : ℂ) / (den t * (X + Polynomial.C I)).eval (ω : ℂ)‖ ^ 2 - (γ ω).re‖ ≤
      3 * ε ^ 6 * (1 + ω ^ 2)⁻¹ + b ω := by
    filter_upwards [hb3] with ω hω
    have h2 : 0 < 1 + ω ^ 2 := by positivity
    have e : (γ ω).re = g ω / (1 + ω ^ 2) := by rw [hg]; field_simp
    rw [hq2, e, ← sub_div, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg h2.le,
      div_le_iff₀ h2, add_mul, mul_assoc (3 * ε ^ 6), inv_mul_cancel₀ h2.ne', mul_one]
    have h3 : b ω ≤ b ω * (1 + ω ^ 2) :=
      le_mul_of_one_le_right ((abs_nonneg _).trans hω) (by nlinarith [sq_nonneg ω])
    have h4 := abs_le.mp (hfr2 ω)
    have h5 := abs_le.mp hω
    have h6 : 0 < ε ^ 6 := by positivity
    rw [abs_le]; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  have hmi : Integrable fun ω : ℝ => 3 * ε ^ 6 * (1 + ω ^ 2)⁻¹ + b ω :=
    (integrable_inv_one_add_sq.const_mul _).add hb1
  have hint : Integrable fun ω : ℝ =>
      ‖q.eval (ω : ℂ) / (den t * (X + Polynomial.C I)).eval (ω : ℂ)‖ ^ 2 - (γ ω).re := by
    refine hmi.mono' (AEStronglyMeasurable.sub ?_ (integrable_axis G).re.aestronglyMeasurable) hmaj
    have h2 : ∀ p : ℂ[X], Measurable fun ω : ℝ => p.eval (ω : ℂ) := fun p =>
      (p.continuous.comp continuous_ofReal).measurable
    exact (((h2 q).div (h2 _)).norm.pow_const 2).aestronglyMeasurable
  refine ⟨q, den t * (X + Polynomial.C I), (den_monic t).mul (monic_X_add_C _),
    ?_, ?_, ?_, hint, ?_⟩
  · exact degree_lt_degree (by rw [hPd]; omega)
  · rw [hPd]
    have hL : 1 ≤ 4 * Real.log (1 / ε) ^ 2 := by
      have h2 : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log two_pos (by
        rw [le_div_iff₀ h0]; linarith)
      nlinarith [Real.log_two_gt_d9]
    have h2 : Real.log (1 / ε ^ (m + 6)) = (m + 6 : ℕ) * Real.log (1 / ε) := by
      rw [← Real.log_pow, one_div_pow]
    rw [h2] at a1
    have h3 : (t.length : ℝ) ≤ l.length := by exact_mod_cast poles_length η l
    have h4 : 0 ≤ (2 * M + 1) * Real.log (1 / ε) ^ 2 := by positivity
    push_cast at a1 ⊢
    calc (t.length : ℝ) + 1 ≤ K0 * (((m : ℝ) + 6) * Real.log (1 / ε)) ^ 2 +
          4 * Real.log (1 / ε) ^ 2 + (2 * M + 1) * Real.log (1 / ε) ^ 2 := by linarith
      _ = _ := by rw [hK]; push_cast; ring
  · intro z hz
    rw [IsRoot.def, eval_mul, mul_eq_zero] at hz
    rcases hz with hz | hz
    · obtain ⟨p, hp, rfl⟩ := den_root hz
      exact htn p hp
    · simp only [eval_add, eval_X, eval_C] at hz
      rw [eq_neg_of_add_eq_zero_left hz]
      refine ⟨by simp, ?_⟩
      have : 0 ≤ K0 * (m + 6 : ℕ) ^ 2 := by positivity
      rw [norm_neg, norm_I, hK]; linarith
  · calc _ ≤ ∫ ω : ℝ, (3 * ε ^ 6 * (1 + ω ^ 2)⁻¹ + b ω) := integral_mono_ae hint.norm hmi hmaj
      _ = 3 * ε ^ 6 * Real.pi + ∫ ω, b ω := by
          rw [integral_add (integrable_inv_one_add_sq.const_mul _) hb1, integral_const_mul,
            integral_univ_inv_one_add_sq]
      _ ≤ 3 * ε ^ 6 * (10 / 3) + ε / 2 := by
          gcongr
          · linarith [Real.pi_lt_d2]
          · exact hb2.trans (hm ε h0 h1)
      _ ≤ ε := by linarith

end ImpurityComplexity.Sectorial
