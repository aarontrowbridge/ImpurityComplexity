import ImpurityComplexity.AxisRule

/-!
# The weights of the quadrature are bounded

`quadrature` bounds `∑ ‖W_m‖` by `K log (1/ε)`, since a panel at any distance from the singular
points has a mass of order one. The density decays as `d^r` towards the singular points and as
`d^{-a}` towards infinity relative to the scale-invariant `1/d`, so the masses of the panels form a
convergent sum: `panel_mass` bounds the mass of a panel by an increment of the bounded function
`Psi`. With this bound the proof of `quadrature` gives `quadrature_mass`: `O(log² (1/ε))` nodes and
`∑ ‖W_m‖ = O(1)`.
-/

namespace ImpurityComplexity.Sectorial

open Complex Finset Metric CircleRule MeasureTheory Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Γ : ℂ → E} {S : Finset ℝ} {σ C r a : ℝ}

/-! ## An increasing bounded function -/

/-- The exponent `min r a`, at most one. -/
noncomputable def pB (r a : ℝ) : ℝ := min (min r a) 1

lemma pB_pos (hr : 0 < r) (ha : 0 < a) : 0 < pB r a := lt_min (lt_min hr ha) one_pos
lemma pB_le (r a : ℝ) : pB r a ≤ 1 := min_le_right _ _

/-- `x^p/(1 + x^p)`. -/
noncomputable def Psi (p x : ℝ) : ℝ := x ^ p / (1 + x ^ p)

/-- The bound of the mass of a half component. -/
noncomputable def mB (C r a : ℝ) : ℝ := 112 * C / pB r a

lemma mB_nonneg (hC : 0 ≤ C) (hp : 0 ≤ pB r a) : 0 ≤ mB C r a := by unfold mB; positivity

variable {p x y : ℝ}

lemma Psi_nonneg (hx : 0 ≤ x) : 0 ≤ Psi p x := by
  have := Real.rpow_nonneg hx p
  unfold Psi; positivity

lemma Psi_le_one (hx : 0 ≤ x) : Psi p x ≤ 1 := by
  have := Real.rpow_nonneg hx p
  rw [Psi, div_le_one (by positivity)]; linarith

lemma Psi_mono (hp : 0 < p) (hx : 0 ≤ x) (hxy : x ≤ y) : Psi p x ≤ Psi p y := by
  have h1 := Real.rpow_nonneg hx p
  have h2 := Real.rpow_le_rpow hx hxy hp.le
  rw [Psi, Psi, div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

/-- An increment of `Psi` over a short interval, relative to its length. -/
lemma Psi_step (hp : 0 < p) (hp1 : p ≤ 1) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2 * x) :
    min (x ^ p) (x ^ (-p)) * ((y - x) / x) ≤ 16 / p * (Psi p y - Psi p x) := by
  obtain ⟨t, ht⟩ : ∃ t, t = (y - x) / x := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) hx.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hx]; linarith
  have hyt : y = x * (1 + t) := by rw [ht]; field_simp; ring
  obtain ⟨u, hu⟩ : ∃ u, u = x ^ p := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos hx p
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + t) ^ p := ⟨_, rfl⟩
  have hyq : y ^ p = u * q := by rw [hyt, Real.mul_rpow hx.le (by linarith), ← hu, ← hq]
  have q1 : 1 + p * (t / 2) ≤ q := by
    have h1 : t / 2 ≤ Real.log (1 + t) := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith))
      have : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
      rw [this]
      exact div_le_div_of_nonneg_left ht0 (by linarith) (by linarith)
    rw [hq, Real.rpow_def_of_pos (by linarith)]
    have h2 := Real.add_one_le_exp (Real.log (1 + t) * p)
    have h3 := mul_le_mul_of_nonneg_left h1 hp.le
    linarith
  have q2 : q ≤ 2 := by
    rw [hq]
    calc (1 + t) ^ p ≤ (1 + t) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
      _ ≤ 2 := by rw [Real.rpow_one]; linarith
  have hq1 : 1 ≤ q := by linarith [mul_nonneg hp.le (by linarith : 0 ≤ t / 2)]
  have huq : 0 ≤ u * q := mul_nonneg hu0.le (by linarith)
  have huq2 : u * q ≤ u * 2 := mul_le_mul_of_nonneg_left q2 hu0.le
  have hmin : min (x ^ p) (x ^ (-p)) * (1 + u) ^ 2 ≤ 4 * u := by
    rw [Real.rpow_neg hx.le, ← hu]
    rcases le_total u 1 with h | h
    · calc min u u⁻¹ * (1 + u) ^ 2 ≤ u * (1 + 1) ^ 2 := by gcongr; exact min_le_left _ _
        _ = _ := by ring
    · calc min u u⁻¹ * (1 + u) ^ 2 ≤ u⁻¹ * (u + u) ^ 2 := by gcongr; exact min_le_right _ _
        _ = _ := by field_simp; norm_num
  have hm0 : 0 ≤ min (x ^ p) (x ^ (-p)) :=
    le_min (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)
  have e : Psi p y - Psi p x = u * (q - 1) / ((1 + u * q) * (1 + u)) := by
    rw [Psi, Psi, hyq, ← hu]
    have : 0 < 1 + u * q := by linarith
    field_simp; ring
  have hden : (1 + u * q) * (1 + u) ≤ 2 * (1 + u) ^ 2 := by nlinarith
  have hpos : 0 < (1 + u * q) * (1 + u) := by
    have : 0 < 1 + u * q := by linarith
    positivity
  rw [← ht, e, div_mul_div_comm, le_div_iff₀ (by positivity)]
  have h5 : min (x ^ p) (x ^ (-p)) * ((1 + u * q) * (1 + u)) ≤ 8 * u := by
    calc _ ≤ min (x ^ p) (x ^ (-p)) * (2 * (1 + u) ^ 2) := by gcongr
      _ ≤ _ := by linarith
  have h6 : p * t ≤ 2 * (q - 1) := by linarith
  calc min (x ^ p) (x ^ (-p)) * t * (p * ((1 + u * q) * (1 + u))) =
        min (x ^ p) (x ^ (-p)) * ((1 + u * q) * (1 + u)) * (p * t) := by ring
    _ ≤ 8 * u * (2 * (q - 1)) := mul_le_mul h5 h6 (by positivity) (by positivity)
    _ = _ := by ring

/-! ## The density on the discs -/

namespace IsSectorial
variable (G : IsSectorial Γ S σ C r a)
include G

/-- Beyond the scale-invariant bound, the density decays towards the singular points and towards
    infinity. -/
lemma norm_mul_le_min {z : ℂ} (h : z ∈ dom S σ) : ‖Γ z‖ * dS S z.re ≤
    C * min (dS S z.re ^ pB r a) (dS S z.re ^ (-pB r a)) := by
  have hd := dS_pos_of_dom G.σ_pos h
  have hC := G.C_nonneg h
  have hr : pB r a ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have ha : pB r a ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have hp := pB_pos G.r_pos G.a_pos
  rcases le_total (dS S z.re) 1 with h1 | h1
  · calc _ ≤ C * dS S z.re ^ (r - 1) * dS S z.re := by gcongr; exact G.near z h h1
      _ = C * dS S z.re ^ r := by
          rw [mul_assoc, ← Real.rpow_add_one hd.ne']; ring_nf
      _ ≤ _ := by
          gcongr
          refine le_min (Real.rpow_le_rpow_of_exponent_ge hd h1 hr) ?_
          exact Real.rpow_le_rpow_of_exponent_ge hd h1 (by linarith)
  · calc _ ≤ C * dS S z.re ^ (-1 - a) * dS S z.re := by gcongr; exact G.far z h h1
      _ = C * dS S z.re ^ (-a) := by
          rw [mul_assoc, ← Real.rpow_add_one hd.ne']; ring_nf
      _ ≤ _ := by
          gcongr
          refine le_min (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) ?_
          exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- The density on a disc of the circle rule at distance `ρ`. -/
lemma norm_ball_le {s e ρ : ℝ} (hρ : 0 < ρ) (hd : dS S (s + e * ρ) = ρ) {z : ℂ}
    (hz : z ∈ closedBall (ray s e σ ρ) (2 * (σ * ρ / 16))) :
    ‖Γ z‖ ≤ 16 / 7 * C * min (ρ ^ pB r a) (ρ ^ (-pB r a)) / ρ := by
  have hσ := G.σ_pos
  have hσ1 := G.σ_le
  obtain ⟨h1, -, h3⟩ := ball_sub hσ hσ1 hρ hd hz
  have hC := G.C_nonneg h1
  have hp := pB_pos G.r_pos G.a_pos
  have hp1 := pB_le r a
  have h4 : dS S z.re ≤ 9 / 8 * ρ := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have h5 := (abs_re_le_norm _).trans hz
    rw [sub_re, ray_re] at h5
    have h6 := dS_lip S z.re (s + e * ρ)
    rw [hd] at h6
    have : σ * ρ ≤ ρ := by nlinarith
    linarith
  have hd0 : 0 < dS S z.re := by linarith
  have h7 := G.norm_mul_le_min h1
  have h8 : min (dS S z.re ^ pB r a) (dS S z.re ^ (-pB r a)) ≤
      2 * min (ρ ^ pB r a) (ρ ^ (-pB r a)) := by
    have b1 : dS S z.re ^ pB r a ≤ 2 * ρ ^ pB r a := by
      calc dS S z.re ^ pB r a ≤ (9 / 8 * ρ) ^ pB r a := Real.rpow_le_rpow hd0.le h4 hp.le
        _ = (9 / 8 : ℝ) ^ pB r a * ρ ^ pB r a := Real.mul_rpow (by norm_num) hρ.le
        _ ≤ (9 / 8 : ℝ) ^ (1 : ℝ) * ρ ^ pB r a := by
            gcongr; norm_num
        _ ≤ _ := by
            rw [Real.rpow_one]
            have := Real.rpow_nonneg hρ.le (pB r a)
            linarith
    have b2 : dS S z.re ^ (-pB r a) ≤ 2 * ρ ^ (-pB r a) := by
      calc dS S z.re ^ (-pB r a) ≤ (7 / 8 * ρ) ^ (-pB r a) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
        _ = (7 / 8 : ℝ) ^ (-pB r a) * ρ ^ (-pB r a) := Real.mul_rpow (by norm_num) hρ.le
        _ ≤ (7 / 8 : ℝ) ^ (-1 : ℝ) * ρ ^ (-pB r a) := by
            have := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 7 / 8 by norm_num)
              (by norm_num) (show -1 ≤ -pB r a by linarith)
            have h9 := Real.rpow_nonneg hρ.le (-pB r a)
            exact mul_le_mul_of_nonneg_right this h9
        _ ≤ _ := by
            rw [Real.rpow_neg_one]
            have := Real.rpow_nonneg hρ.le (-pB r a)
            have : (7 / 8 : ℝ)⁻¹ ≤ 2 := by norm_num
            gcongr
    rw [mul_min_of_nonneg _ _ zero_le_two]
    exact min_le_min b1 b2
  rw [le_div_iff₀ hρ]
  have h9 : ‖Γ z‖ * (7 / 8 * ρ) ≤ C * (2 * min (ρ ^ pB r a) (ρ ^ (-pB r a))) :=
    (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans (h7.trans
      (mul_le_mul_of_nonneg_left h8 hC))
  linarith

end IsSectorial

/-! ## The rule of `quadrature` with the sharper bound -/

variable [CompleteSpace E]

/-- One panel, with its mass. -/
lemma panel_mass (G : IsSectorial Γ S σ C r a) {s e ρ ρ' : ℝ} (he : |e| = 1) (hρ : 0 < ρ)
    (hρρ' : ρ ≤ ρ') (hq : ρ' ≤ (1 + σ / 48) * ρ) (hd : dS S (s + e * ρ) = ρ)
    {N : ℕ} (hN : N ≠ 0) :
    ∃ l : List (ℂ × ℂ), l.length = N ∧ GoodNodes S σ (|s| + 2 * ρ) l ∧
      mass Γ l ≤ mB C r a * (Psi (pB r a) ρ' - Psi (pB r a) ρ) ∧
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
    obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = 16 / 7 * C * min (ρ ^ pB r a) (ρ ^ (-pB r a)) / ρ := ⟨_, rfl⟩
    have hB₁0 : 0 ≤ B₁ := by rw [hB₁]; positivity
    have hΓ' : ∀ i, ‖Γ (node c r' N i)‖ ≤ B₁ := fun i => by
      rw [hB₁]; exact G.norm_ball_le hρ hd (by simpa [hc, hr'] using hnode i)
    calc ∑ i, ‖(g i).2‖ * ‖Γ (g i).1‖
        ≤ ∑ i : Fin N, (∫ x in ρ..ρ', 3 / 2 * ‖ell c r' N i (ray s e σ x)‖) * B₁ := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul (hw i) (hΓ' i) (norm_nonneg _) ((norm_nonneg _).trans (hw i))
      _ = (∫ x in ρ..ρ', ∑ i : Fin N, 3 / 2 * ‖ell c r' N i (ray s e σ x)‖) * B₁ := by
          rw [← Finset.sum_mul, intervalIntegral.integral_finsetSum]
          exact fun i _ => (continuous_const.mul (hell i).norm).intervalIntegrable _ _
      _ ≤ (∫ _x in ρ..ρ', (3 : ℝ)) * B₁ := by
          gcongr
          refine intervalIntegral.integral_mono_on hρρ' ?_ (by simp) fun x hx => ?_
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => ‖ell c r' N i _‖)]
            have := sum_norm_ell_le (c := c) hr0 hN (hnear x hx)
            linarith
      _ = 48 / 7 * C * (min (ρ ^ pB r a) (ρ ^ (-pB r a)) * ((ρ' - ρ) / ρ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hB₁]; ring
      _ ≤ 48 / 7 * C * (16 / pB r a * (Psi (pB r a) ρ' - Psi (pB r a) ρ)) := by
          exact mul_le_mul_of_nonneg_left (Psi_step (pB_pos G.r_pos G.a_pos) (pB_le r a) hρ hρρ'
            (by nlinarith)) (by positivity)
      _ ≤ _ := by
          have h0 := Psi_mono (pB_pos G.r_pos G.a_pos) hρ.le hρρ'
          have h1 := pB_pos G.r_pos G.a_pos
          have h2 : 0 ≤ C * (1 / pB r a * (Psi (pB r a) ρ' - Psi (pB r a) ρ)) := by
            have : 0 ≤ Psi (pB r a) ρ' - Psi (pB r a) ρ := by linarith
            positivity
          have e1 : 48 / 7 * C * (16 / pB r a * (Psi (pB r a) ρ' - Psi (pB r a) ρ)) =
              768 / 7 * (C * (1 / pB r a * (Psi (pB r a) ρ' - Psi (pB r a) ρ))) := by ring
          have e2 : mB C r a * (Psi (pB r a) ρ' - Psi (pB r a) ρ) =
              112 * (C * (1 / pB r a * (Psi (pB r a) ρ' - Psi (pB r a) ρ))) := by rw [mB]; ring
          rw [e1, e2]; nlinarith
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
theorem ray_mass (G : IsSectorial Γ S σ C r a) {s e h ℓ : ℝ} (he : |e| = 1) (hh : 0 < h)
    (hhl : h ≤ ℓ) (hd : ∀ ρ ∈ Set.Icc h ℓ, dS S (s + e * ρ) = ρ) {N : ℕ} (hN : N ≠ 0) (J : ℕ)
    (hJ : ℓ ≤ h * (1 + σ / 48) ^ J) :
    ∃ l : List (ℂ × ℂ), l.length = J * N ∧ GoodNodes S σ (|s| + 2 * ℓ) l ∧ mass Γ l ≤ mB C r a ∧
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
      mass Γ l ≤ mB C r a * (Psi (pB r a) (p j) - Psi (pB r a) (p 0)) ∧ ∀ F, Adm F →
        ‖(∫ x in p 0..p j, dir e σ • (F (ray s e σ x) • Γ (ray s e σ x))) -
          ruleSum l (fun z => F z • Γ z)‖ ≤ j * (C * (1 / 2) ^ N) by
    obtain ⟨l, h1, h2, h3, h4⟩ := H J
    rw [hp0, hpJ] at h3 h4
    refine ⟨l, h1, h2, h3.trans ?_, h4⟩
    have a1 := Psi_le_one (p := pB r a) (hh.trans_le hhl).le
    have a2 := Psi_nonneg (p := pB r a) hh.le
    have hC : 0 ≤ C := G.C_nonneg (ball_sub hσ G.σ_le hh (hd h ⟨le_rfl, hhl⟩)
      (mem_closedBall_self (by positivity))).1
    have a3 : 0 ≤ mB C r a := mB_nonneg hC (pB_pos G.r_pos G.a_pos).le
    nlinarith
  intro j
  induction j with
  | zero => exact ⟨[], by simp, by simp [GoodNodes], by simp [mass], by simp [ruleSum]⟩
  | succ j ih =>
    obtain ⟨l, h1, h2, h3, h4⟩ := ih
    obtain ⟨l', h1', h2', h3', h4'⟩ := panel_mass G (s := s) he (hh.trans_le (hpge j)) (hpmono j)
      (hpq j) (hd _ ⟨hpge j, hple j⟩) hN
    refine ⟨l ++ l', by rw [List.length_append, h1, h1']; ring, h2.append fun q hq => ?_, ?_, ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h2' q hq
      exact ⟨a1, a2, a3.trans (by linarith [hple j])⟩
    · rw [mass_append]
      have e : mB C r a * (Psi (pB r a) (p (j + 1)) - Psi (pB r a) (p 0)) =
          mB C r a * (Psi (pB r a) (p j) - Psi (pB r a) (p 0)) +
            mB C r a * (Psi (pB r a) (p (j + 1)) - Psi (pB r a) (p j)) := by ring
      rw [e]; exact add_le_add h3 h3'
    · intro F hF
      rw [ruleSum_append, ← intervalIntegral.integral_add_adjacent_intervals (hint F hF 0 j)
        (hint F hF j (j + 1))]
      have := norm_add_le_of_le (h4 F hF) (h4' F hF)
      push_cast
      calc _ = _ := by congr 1; abel
        _ ≤ _ := this
        _ = _ := by ring

/-- **Half a component.** The axis from `s` to `s + eℓ` against the ray, up to the vertical edge
    at distance `ℓ`. -/
theorem half_mass (G : IsSectorial Γ S σ C r a) {s e h ℓ : ℝ} (he : e = 1 ∨ e = -1) (hh : 0 < h)
    (h1 : h ≤ 1) (hhl : h ≤ ℓ) (hd : ∀ ρ ∈ Set.Icc 0 ℓ, dS S (s + e * ρ) = ρ) {N : ℕ}
    (hN : N ≠ 0) (J : ℕ) (hJ : ℓ ≤ h * (1 + σ / 48) ^ J) :
    ∃ l : List (ℂ × ℂ), l.length = J * N ∧ GoodNodes S σ (|s| + 2 * ℓ) l ∧ mass Γ l ≤ mB C r a ∧
      ∀ F, Adm F → ∀ (U : Set ℂ) (Φ : ℂ → E), (∀ z ∈ U, HasDerivAt Φ (F z • Γ z) z) →
        (∀ ρ ∈ Set.Ioc 0 ℓ, ∀ y, 0 ≤ y → y ≤ σ / 2 * ρ → (((s + e * ρ : ℝ) : ℂ) - y * I) ∈ U) →
        ‖(∫ ρ in (0 : ℝ)..ℓ, F ((s + e * ρ : ℝ) : ℂ) • Γ ((s + e * ρ : ℝ) : ℂ)) -
          (e : ℂ) • (Φ ((s + e * ℓ : ℝ) : ℂ) - Φ (ray s e σ ℓ)) -
          ruleSum l (fun z => F z • Γ z)‖ ≤
          2 * C / r * h ^ r + σ * C * h ^ r + J * (C * (1 / 2) ^ N) := by
  have hσ := G.σ_pos
  have he1 : |e| = 1 := by rcases he with rfl | rfl <;> simp
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hec : (e : ℂ) * e = 1 := by exact_mod_cast hee
  have hℓ : 0 < ℓ := hh.trans_le hhl
  obtain ⟨l, a1, a2, a3, a4⟩ := ray_mass G (s := s) he1 hh hhl
    (fun ρ hρ => hd ρ ⟨hh.le.trans hρ.1, hρ.2⟩) hN J hJ
  refine ⟨scale e l, by simp [scale, a1], a2.scale _, ?_, ?_⟩
  · rw [mass_scale]; · exact a3
    · rw [Complex.norm_real, Real.norm_eq_abs, he1]
  intro F hF U Φ hΦ hU
  set f : ℂ → E := fun z => F z • Γ z with hf
  have hUr : ∀ ρ ∈ Set.Ioc 0 ℓ, ray s e σ ρ ∈ U := fun ρ hρ => by
    have := hU ρ hρ (σ / 2 * ρ) (by have := hρ.1; positivity) le_rfl
    convert this using 1
    apply Complex.ext <;> simp [ray, dir]
  have hU0 : ∀ ρ ∈ Set.Ioc 0 ℓ, ((s + e * ρ : ℝ) : ℂ) ∈ U := fun ρ hρ => by
    simpa using hU ρ hρ 0 le_rfl (by have := hρ.1; positivity)
  have hsub : Set.uIcc h ℓ ⊆ Set.Ioc 0 ℓ := by
    rw [Set.uIcc_of_le hhl]; exact fun x hx => ⟨hh.trans_le hx.1, hx.2⟩
  have hdr : ∀ ρ ∈ Set.Ioc 0 ℓ, ((s + e * ρ : ℝ) : ℂ) ∈ dom S σ ∧ ray s e σ ρ ∈ dom S σ := by
    intro ρ hρ
    have hdρ := hd ρ ⟨hρ.1.le, hρ.2⟩
    have h0 : 0 ≤ σ / 2 * ρ := by have := hρ.1; positivity
    constructor
    · simpa using vert_mem (y := 0) hσ hρ.1 hdρ le_rfl h0
    · convert vert_mem hσ hρ.1 hdρ h0 le_rfl using 1
      apply Complex.ext <;> simp [ray, dir]
  have hfc := (G.diff_smul hF).continuousOn
  have hC := G.C_nonneg (hdr ℓ ⟨hℓ, le_rfl⟩).1
  have i1 : ∫ ρ in h..ℓ, f ((s + e * ρ : ℝ) : ℂ) =
      (e : ℂ) • (Φ ((s + e * ℓ : ℝ) : ℂ) - Φ ((s + e * h : ℝ) : ℂ)) := by
    have hder : ∀ ρ ∈ Set.uIcc h ℓ, HasDerivAt (fun ρ : ℝ => (e : ℂ) • Φ ((s + e * ρ : ℝ) : ℂ))
        (f ((s + e * ρ : ℝ) : ℂ)) ρ := by
      intro ρ hρ
      have h2 : HasDerivAt (fun ρ : ℝ => ((s + e * ρ : ℝ) : ℂ)) (e : ℂ) ρ := by
        have := (((hasDerivAt_id ρ).const_mul e).const_add s).ofReal_comp
        simpa using this
      refine (((hΦ _ (hU0 ρ (hsub hρ))).scomp ρ h2).const_smul (e : ℂ)).congr_deriv ?_
      rw [smul_smul, hec, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder, smul_sub]
    exact (hfc.comp (by fun_prop) fun x hx => (hdr x (hsub hx)).1).intervalIntegrable
  have i2 : ∫ ρ in h..ℓ, dir e σ • f (ray s e σ ρ) = Φ (ray s e σ ℓ) - Φ (ray s e σ h) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun ρ => Φ (ray s e σ ρ)) (fun ρ hρ => ?_) ?_
    · exact (hΦ _ (hUr ρ (hsub hρ))).scomp ρ (hasDerivAt_ray s e σ ρ)
    · exact (continuousOn_const.smul (hfc.comp (by unfold ray; fun_prop)
        fun x hx => (hdr x (hsub hx)).2)).intervalIntegrable
  have i0 := integrableOn_near G hF hℓ hd
  have i3 := intervalIntegral.integral_add_adjacent_intervals
    (i0.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le hℓ.le]; exact ⟨hh.le, hhl⟩)))
    (i0.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le hℓ.le]; exact ⟨hh.le, hhl⟩)))
  have b1 := norm_integral_near_le G hF hh h1 fun ρ hρ => hd ρ ⟨hρ.1, hρ.2.trans hhl⟩
  have b2 := vertical_edge G hF hΦ hh (hd h ⟨hh.le, hhl⟩) (hU h ⟨hh, hhl⟩)
  have b3 := a4 F hF
  rw [i2] at b3
  have hmaj : σ * h * maj C r a h = σ * C * h ^ r := by
    rw [maj, ite_eq_left h1, show σ * h * (C * h ^ (r - 1)) = σ * C * (h ^ (r - 1) * h) by ring,
      ← Real.rpow_add_one hh.ne', sub_add_cancel]
  rw [hmaj] at b2
  rw [← i3, ruleSum_scale]
  have e3 : ∀ A P Q R T X : E, A + (e : ℂ) • (P - Q) - (e : ℂ) • (P - R) - (e : ℂ) • X =
      A - (e : ℂ) • (Q - T) + (e : ℂ) • ((R - T) - X) := by
    intro A P Q R T X; simp only [smul_sub]; abel
  rw [i1, e3 _ _ _ _ (Φ (ray s e σ h))]
  have hen : ‖(e : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, he1]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 ?_)) ?_)
  · rw [norm_smul, hen, one_mul]; exact b2
  · rw [norm_smul, hen, one_mul]; exact b3

/-- A bounded component. -/
theorem ioc_mass (G : IsSectorial Γ S σ C r a) {x y h : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x < y) (hS : ∀ s ∈ S, s ≤ x ∨ y ≤ s) (hh : 0 < h) (h1 : h ≤ 1) (hhl : h ≤ (y - x) / 2)
    {N : ℕ} (hN : N ≠ 0) (J : ℕ) (hJ : (y - x) / 2 ≤ h * (1 + σ / 48) ^ J) {R : ℝ}
    (hRx : |x| + (y - x) ≤ R) (hRy : |y| + (y - x) ≤ R) :
    Approx Γ S σ (Set.Ioc x y) (2 * (J * N)) (2 * err σ C r h J N) (2 * mB C r a) R := by
  have hσ := G.σ_pos
  have hσ1 := G.σ_le
  set ℓ := (y - x) / 2 with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef]; linarith
  have d1 : ∀ ρ ∈ Set.Icc 0 ℓ, dS S (x + 1 * ρ) = ρ := fun ρ hρ => by
    rw [dS_between hx hy hS (by linarith [hρ.1]) (by linarith [hρ.2]), one_mul,
      add_sub_cancel_left, min_eq_left (by linarith [hρ.2])]
  have d2 : ∀ ρ ∈ Set.Icc 0 ℓ, dS S (y + -1 * ρ) = ρ := fun ρ hρ => by
    rw [dS_between hx hy hS (by linarith [hρ.2]) (by linarith [hρ.1]),
      min_eq_right (by linarith [hρ.2])]; ring
  obtain ⟨l, a1, a2, a3, a4⟩ := half_mass G (Or.inl rfl) hh h1 hhl d1 hN J hJ
  obtain ⟨l', b1, b2, b3, b4⟩ := half_mass G (Or.inr rfl) hh h1 hhl d2 hN J hJ
  refine Approx.mono (R := R) (n := 2 * (J * N)) ⟨l ++ l', ?_, ?_, ?_, fun F hF => ?_⟩
    le_rfl le_rfl le_rfl le_rfl
  · rw [List.length_append, a1, b1]; omega
  · exact GoodNodes.append (fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1, (a2 p hp).2.2.trans
      (by linarith)⟩) (fun p hp => ⟨(b2 p hp).1, (b2 p hp).2.1, (b2 p hp).2.2.trans (by linarith)⟩)
  · rw [mass_append]; linarith
  let U : Set ℂ := hp (-σ) 1 (-σ * x) ∩ hp (-σ) (-1) (-σ * x) ∩ (hp σ 1 (σ * y) ∩ hp σ (-1) (σ * y))
  have hUo : IsOpen U := ((hp_open _ _ _).inter (hp_open _ _ _)).inter
    ((hp_open _ _ _).inter (hp_open _ _ _))
  have hUc : Convex ℝ U := ((hp_convex _ _ _).inter (hp_convex _ _ _)).inter
    ((hp_convex _ _ _).inter (hp_convex _ _ _))
  have hUm : ∀ z : ℂ, z ∈ U ↔ |z.im| < σ * (z.re - x) ∧ |z.im| < σ * (y - z.re) := by
    intro z
    simp only [U, hp, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hUd : U ⊆ dom S σ := by
    intro z hz
    obtain ⟨h1, h2⟩ := (hUm z).mp hz
    have h3 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h1) hσ.le
    have h4 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h2) hσ.le
    show |z.im| < σ * dS S z.re
    rw [dS_between hx hy hS (by linarith) (by linarith)]
    rcases min_choice (z.re - x) (y - z.re) with h5 | h5 <;> rw [h5] <;> assumption
  obtain ⟨Φ, hΦ⟩ := exists_primitive hUc hUo ((G.diff_smul hF).mono hUd)
  have c1 := a4 F hF U Φ hΦ (fun ρ hρ t h1 h2 => by
    have h3 := hρ.1
    have h4 := hρ.2
    have h5 : 0 < σ * ρ := by positivity
    have h6 : σ * ρ ≤ σ * ℓ := by gcongr
    rw [hUm]
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, sub_re, mul_re, mul_one, mul_zero,
      add_zero, zero_sub, sub_zero, abs_neg, abs_of_nonneg h1]
    constructor <;> nlinarith)
  have c2 := b4 F hF U Φ hΦ (fun ρ hρ t h1 h2 => by
    have h3 := hρ.1
    have h4 := hρ.2
    have h5 : 0 < σ * ρ := by positivity
    have h6 : σ * ρ ≤ σ * ℓ := by gcongr
    rw [hUm]
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, sub_re, mul_re, mul_one, mul_zero,
      add_zero, zero_sub, sub_zero, abs_neg, abs_of_nonneg h1]
    constructor <;> nlinarith)
  have i1 := integrableOn_near G hF hℓ d1
  have i2 := integrableOn_near G hF hℓ d2
  set f : ℝ → E := fun t => F (t : ℂ) • Γ t with hf
  have j1 : IntervalIntegrable f volume x (x + ℓ) := by
    have := (i1.comp_sub_left (0 : ℝ)).comp_sub_left 0
    have h2 := i1.comp_add_left (-x)
    simpa [hf, add_comm] using h2
  have j2 : IntervalIntegrable f volume (x + ℓ) y := by
    have h2 := i2.comp_sub_left y
    have h3 : y - ℓ = x + ℓ := by rw [hℓdef]; ring
    have := h2.symm
    simpa [hf, h3] using this
  have k1 : ∫ ρ in (0 : ℝ)..ℓ, F ((x + 1 * ρ : ℝ) : ℂ) • Γ ((x + 1 * ρ : ℝ) : ℂ) =
      ∫ t in x..(x + ℓ), f t := by
    simp only [one_mul]
    rw [intervalIntegral.integral_comp_add_left (fun t => f t) x, add_zero]
  have k2 : ∫ ρ in (0 : ℝ)..ℓ, F ((y + -1 * ρ : ℝ) : ℂ) • Γ ((y + -1 * ρ : ℝ) : ℂ) =
      ∫ t in (x + ℓ)..y, f t := by
    have h3 : y - ℓ = x + ℓ := by rw [hℓdef]; ring
    simp only [neg_one_mul, ← sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_sub_left (fun t => f t) y, sub_zero, h3]
  have j := j1.trans j2
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).mp j, ?_⟩
  rw [← intervalIntegral.integral_of_le hxy.le,
    ← intervalIntegral.integral_add_adjacent_intervals j1 j2, ← k1, ← k2, ruleSum_append]
  have m1 : ((y + -1 * ℓ : ℝ) : ℂ) = ((x + 1 * ℓ : ℝ) : ℂ) := by
    congr 1; rw [hℓdef]; ring
  have m2 : ray y (-1) σ ℓ = ray x 1 σ ℓ := by
    apply Complex.ext
    · rw [ray_re, ray_re, hℓdef]; ring
    · rw [ray_im, ray_im]
  rw [m1, m2] at c2
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le c1 c2).trans_eq (by rw [err]; ring))
  congr 1
  push_cast
  simp only [neg_smul, one_smul]
  abel

/-- An unbounded component, as an integral over the distance to its end. -/
theorem half_line_mass (G : IsSectorial Γ S σ C r a) {s e h R : ℝ} (he : e = 1 ∨ e = -1)
    (hs : s ∈ S)
    (hS : ∀ x ∈ S, e * x ≤ e * s) (hh : 0 < h) (h1 : h ≤ 1) (hR : 1 < R)
    {N : ℕ} (hN : N ≠ 0) (J : ℕ) (hJ : R ≤ h * (1 + σ / 48) ^ J) :
    ∃ l : List (ℂ × ℂ), l.length = J * N ∧ GoodNodes S σ (|s| + 2 * R) l ∧ mass Γ l ≤ mB C r a ∧
      ∀ F, Adm F → IntegrableOn (fun ρ : ℝ => F ((s + e * ρ : ℝ) : ℂ) • Γ ((s + e * ρ : ℝ) : ℂ))
        (Set.Ioi 0) ∧
        ‖(∫ ρ in Set.Ioi (0 : ℝ), F ((s + e * ρ : ℝ) : ℂ) • Γ ((s + e * ρ : ℝ) : ℂ)) -
          ruleSum l (fun z => F z • Γ z)‖ ≤ err σ C r h J N + errTail σ C a R := by
  have hσ := G.σ_pos
  have ha := G.a_pos
  have hR0 : 0 < R := by linarith
  have he1 : |e| = 1 := by rcases he with rfl | rfl <;> simp
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hd : ∀ ρ, 0 ≤ ρ → dS S (s + e * ρ) = ρ := fun ρ hρ => dS_outside he hs hS hρ
  obtain ⟨l, a1, a2, a3, a4⟩ :=
    half_mass G he hh h1 (h1.trans hR.le) (fun ρ hρ => hd ρ hρ.1) hN J hJ
  refine ⟨l, a1, a2, a3, fun F hF => ?_⟩
  let U : Set ℂ := hp (-σ * e) 1 (-σ * e * s) ∩ hp (-σ * e) (-1) (-σ * e * s)
  have hUo : IsOpen U := (hp_open _ _ _).inter (hp_open _ _ _)
  have hUc : Convex ℝ U := (hp_convex _ _ _).inter (hp_convex _ _ _)
  have hUm : ∀ z : ℂ, z ∈ U ↔ |z.im| < σ * (e * (z.re - s)) := by
    intro z
    simp only [U, hp, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hUd : U ⊆ dom S σ := by
    intro z hz
    have h1 := (hUm z).mp hz
    have h3 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h1) hσ.le
    show |z.im| < σ * dS S z.re
    have h4 := hd (e * (z.re - s)) h3.le
    rw [← mul_assoc, hee, one_mul, add_sub_cancel] at h4
    rwa [h4]
  have hUv : ∀ ρ, 0 < ρ → ∀ t, 0 ≤ t → t ≤ σ / 2 * ρ → (((s + e * ρ : ℝ) : ℂ) - t * I) ∈ U := by
    intro ρ hρ t h1 h2
    have h5 : 0 < σ * ρ := by positivity
    rw [hUm]
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, sub_re, mul_re, mul_one, mul_zero,
      add_zero, zero_sub, sub_zero, abs_neg, abs_of_nonneg h1, add_sub_cancel_left]
    have h6 : σ * (e * (e * ρ)) = σ * ρ := by rw [← mul_assoc e, hee, one_mul]
    rw [h6]; linarith
  obtain ⟨Φ, hΦ⟩ := exists_primitive hUc hUo ((G.diff_smul hF).mono hUd)
  have c1 := a4 F hF U Φ hΦ fun ρ hρ => hUv ρ hρ.1
  have c2 := vertical_edge G hF hΦ hR0 (hd R hR0.le) (hUv R hR0)
  have hdom : ∀ ρ, 0 < ρ → ((s + e * ρ : ℝ) : ℂ) ∈ dom S σ := fun ρ hρ => by
    have := hUd (hUv ρ hρ 0 le_rfl (by positivity))
    simpa using this
  have hC := G.C_nonneg (hdom R hR0)
  set f : ℝ → E := fun ρ => F ((s + e * ρ : ℝ) : ℂ) • Γ ((s + e * ρ : ℝ) : ℂ) with hf
  have hmaj : ∀ ρ, R < ρ → ‖f ρ‖ ≤ 2 * C * ρ ^ (-1 - a) := by
    intro ρ hρ
    have h3 := G.norm_smul_le hF (hdom ρ (hR0.trans hρ)) (by simp)
    rw [ofReal_re, hd ρ (hR0.trans hρ).le, maj, ite_eq_right (by linarith)] at h3
    linarith
  have hti : IntegrableOn (fun ρ : ℝ => 2 * C * ρ ^ (-1 - a)) (Set.Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hR0).const_mul _
  have i1 : IntegrableOn f (Set.Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR0.le).mp
      (integrableOn_near G hF hR0 fun ρ hρ => hd ρ hρ.1)
  have i2 : IntegrableOn f (Set.Ioi R) := by
    refine Integrable.mono' hti ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (G.diff_smul hF).continuousOn.comp (by fun_prop) fun ρ hρ => hdom ρ (hR0.trans hρ)
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hmaj)
  have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R := (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm
  rw [hun]
  refine ⟨i1.union i2, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    ← intervalIntegral.integral_of_le hR0.le]
  have c3 : ‖∫ ρ in Set.Ioi R, f ρ‖ ≤ 2 * C / a * R ^ (-a) := by
    refine (norm_integral_le_of_norm_le hti
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hmaj))).trans_eq ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hR0,
      show -1 - a + 1 = -a by ring]
    field_simp
  have c4 : σ * R * maj C r a R = σ * C * R ^ (-a) := by
    rw [maj, ite_eq_right (by linarith), show σ * R * (C * R ^ (-1 - a)) =
      σ * C * (R ^ (-1 - a) * R) by ring, ← Real.rpow_add_one hR0.ne']
    ring_nf
  rw [c4] at c2
  have hen : ‖(e : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, he1]
  have c5 : ‖(e : ℂ) • (Φ ((s + e * R : ℝ) : ℂ) - Φ (ray s e σ R))‖ ≤ σ * C * R ^ (-a) := by
    rw [norm_smul, hen, one_mul]; exact c2
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le c1 (norm_add_le_of_le c5 c3)).trans_eq
    (by rw [err, errTail]))
  congr 1; abel

lemma ioi_mass (G : IsSectorial Γ S σ C r a) {s h R : ℝ} (hs : s ∈ S) (hS : ∀ x ∈ S, x ≤ s)
    (hh : 0 < h) (h1 : h ≤ 1) (hR : 1 < R) (hsR : |s| ≤ R) {N : ℕ} (hN : N ≠ 0) (J : ℕ)
    (hJ : R ≤ h * (1 + σ / 48) ^ J) :
    Approx Γ S σ (Set.Ioi s) (J * N) (err σ C r h J N + errTail σ C a R) (mB C r a) (3 * R) := by
  obtain ⟨l, a1, a2, a3, a4⟩ := half_line_mass G (s := s) (Or.inl rfl) hs
    (fun x hx => by simpa using hS x hx) hh h1 hR hN J hJ
  refine ⟨l, a1.le, fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1, (a2 p hp).2.2.trans (by linarith)⟩, a3,
    fun F hF => ?_⟩
  obtain ⟨b1, b2⟩ := a4 F hF
  have mp := measurePreserving_add_left volume s
  have me := measurableEmbedding_addLeft s
  have hpre : (fun x => s + x) ⁻¹' (Set.Ioi s) = Set.Ioi 0 := by ext x; simp
  have e : (fun ρ : ℝ => F ((s + 1 * ρ : ℝ) : ℂ) • Γ ((s + 1 * ρ : ℝ) : ℂ)) =
      (fun x : ℝ => F x • Γ x) ∘ fun x => s + x := by funext x; simp
  constructor
  · rw [← mp.integrableOn_comp_preimage me, hpre, ← e]; exact b1
  · rw [← mp.setIntegral_preimage_emb me, hpre]
    simpa using b2

lemma iic_mass (G : IsSectorial Γ S σ C r a) {s h R : ℝ} (hs : s ∈ S) (hS : ∀ x ∈ S, s ≤ x)
    (hh : 0 < h) (h1 : h ≤ 1) (hR : 1 < R) (hsR : |s| ≤ R) {N : ℕ} (hN : N ≠ 0) (J : ℕ)
    (hJ : R ≤ h * (1 + σ / 48) ^ J) :
    Approx Γ S σ (Set.Iic s) (J * N) (err σ C r h J N + errTail σ C a R) (mB C r a) (3 * R) := by
  obtain ⟨l, a1, a2, a3, a4⟩ := half_line_mass G (s := s) (Or.inr rfl) hs
    (fun x hx => by simpa using hS x hx) hh h1 hR hN J hJ
  refine ⟨l, a1.le, fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1, (a2 p hp).2.2.trans (by linarith)⟩, a3,
    fun F hF => ?_⟩
  obtain ⟨b1, b2⟩ := a4 F hF
  have mp := Measure.measurePreserving_sub_left volume s
  have me := (MeasurableEquiv.subLeft s).measurableEmbedding
  have hpre : (fun x => s - x) ⁻¹' (Set.Iio s) = Set.Ioi 0 := by ext x; simp
  have e : (fun ρ : ℝ => F ((s + -1 * ρ : ℝ) : ℂ) • Γ ((s + -1 * ρ : ℝ) : ℂ)) =
      (fun x : ℝ => F x • Γ x) ∘ fun x => s - x := by
    funext x; simp only [neg_one_mul, ← sub_eq_add_neg, Function.comp]
  have h2 : ∫ ρ in Set.Ioi (0 : ℝ), F ((s + -1 * ρ : ℝ) : ℂ) • Γ ((s + -1 * ρ : ℝ) : ℂ) =
      ∫ x in Set.Iio s, F (x : ℂ) • Γ x := by
    have := mp.setIntegral_preimage_emb me (fun x : ℝ => F x • Γ x) (Set.Iio s)
    rw [hpre] at this
    rw [← this, e]; rfl
  constructor
  · rw [integrableOn_Iic_iff_integrableOn_Iio, ← mp.integrableOn_comp_preimage me, hpre, ← e]
    exact b1
  · rw [integral_Iic_eq_integral_Iio, ← h2]; exact b2

/-- The whole axis. -/
theorem univ_mass (G : IsSectorial Γ S σ C r a) {h R : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hR : 1 < R) (hSR : ∀ x ∈ S, |x| ≤ R) (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → h ≤ (y - x) / 2)
    {N : ℕ} (hN : N ≠ 0) (J : ℕ) (hJ : R ≤ h * (1 + σ / 48) ^ J) (hC : 0 ≤ C) :
    Approx Γ S σ Set.univ ((#S + 1) * (2 * (J * N))) ((#S + 1 : ℕ) * cerr σ C r a h R J N)
      ((#S + 1 : ℕ) * (2 * mB C r a)) (3 * R) := by
  have hσ := G.σ_pos
  have hr := G.r_pos
  have ha := G.a_pos
  have hmB : 0 ≤ mB C r a := mB_nonneg hC (pB_pos hr ha).le
  have e0 : 0 ≤ err σ C r h J N := by unfold err; positivity
  have e1 : 0 ≤ errTail σ C a R := by unfold errTail; positivity
  have key : ∀ n, ∀ b ∈ S, #(S.filter (· ≤ b)) = n →
      Approx Γ S σ (Set.Iic b) (n * (2 * (J * N))) (n * cerr σ C r a h R J N)
        (n * (2 * mB C r a)) (3 * R) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b hb hn
      by_cases hp : (S.filter (· < b)).Nonempty
      · set c := (S.filter (· < b)).max' hp with hc
        obtain ⟨hcS, hcb⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hp)
        have hnb : ∀ s ∈ S, s ≤ c ∨ b ≤ s := fun s hs => by
          rcases lt_or_ge s b with h2 | h2
          · exact Or.inl (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hs, h2⟩))
          · exact Or.inr h2
        have hlt : #(S.filter (· ≤ c)) < n := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨b, ?_, ?_⟩)
          · intro x hx
            obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨h2, h3.trans hcb.le⟩
          · exact Finset.mem_filter.mpr ⟨hb, le_rfl⟩
          · simp only [Finset.mem_filter, not_and, not_le]; exact fun _ => hcb
        have i1 := ih _ hlt c hcS rfl
        have hbR := abs_le.mp (hSR b hb)
        have hcR := abs_le.mp (hSR c hcS)
        have i2 := ioc_mass G hcS hb hcb hnb hh h1 (hgap c hcS b hb hcb) hN J
          (le_trans (by linarith) hJ) (R := 3 * R)
          (by linarith [hSR c hcS]) (by linarith [hSR b hb])
        have i3 := i1.union i2 (Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_lt.mpr hx))
          measurableSet_Ioc
        rw [Set.Iic_union_Ioc_eq_Iic hcb.le] at i3
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h2 : #(S.filter (· ≤ c)) ≤ m := by omega
        have h2' : (#(S.filter (· ≤ c)) : ℝ) ≤ m := by exact_mod_cast h2
        have h3 : 0 ≤ cerr σ C r a h R J N := by unfold cerr; positivity
        refine i3.mono ?_ ?_ ?_ le_rfl
        · have := Nat.mul_le_mul_right (2 * (J * N)) h2
          rw [add_mul]; omega
        · have := mul_le_mul_of_nonneg_right h2' h3
          push_cast; unfold cerr at this ⊢; linarith
        · have := mul_le_mul_of_nonneg_right h2' (by linarith : 0 ≤ 2 * mB C r a)
          push_cast; linarith
      · have hmin : ∀ x ∈ S, b ≤ x := fun x hx => by
          by_contra h2
          exact hp ⟨x, Finset.mem_filter.mpr ⟨hx, not_le.mp h2⟩⟩
        have hn1 : 1 ≤ n := by
          rw [← hn]; exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, le_rfl⟩⟩
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have h3 : 0 ≤ cerr σ C r a h R J N := by unfold cerr; positivity
        refine (iic_mass G hb hmin hh h1 hR (hSR b hb) hN J hJ).mono ?_ ?_ ?_ le_rfl
        · have := Nat.mul_le_mul_right (2 * (J * N)) hn1; omega
        · have := mul_le_mul_of_nonneg_right hn1' h3
          unfold cerr at this ⊢; linarith
        · have h4 := hmB
          have := mul_le_mul_of_nonneg_right hn1' (by linarith : 0 ≤ 2 * mB C r a)
          linarith
  have hne : S.Nonempty := ⟨0, G.zero_mem⟩
  set b := S.max' hne
  have hbS := S.max'_mem hne
  have hbm : ∀ x ∈ S, x ≤ b := fun x hx => S.le_max' x hx
  have hf : S.filter (· ≤ b) = S := Finset.filter_true_of_mem hbm
  have i1 := key _ b hbS rfl
  rw [hf] at i1
  have i2 := (ioi_mass G hbS hbm hh h1 hR (hSR b hbS) hN J hJ)
  have i3 := i1.union i2 (Set.Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi
  rw [Set.Iic_union_Ioi] at i3
  have h4 := hmB
  refine i3.mono ?_ ?_ ?_ le_rfl
  · rw [add_mul]; omega
  · push_cast; unfold cerr; linarith
  · push_cast; linarith

/-- **Lemma 3, quadrature, with bounded weights.** One rule with at most `K log² (1/ε)` nodes in the
    lower half plane serves every admissible factor, in particular all `g_u(ω) e^{-iωs}`
    (`adm_kernel`), and `∑ ‖W_m‖ = ∑ |w_m| ‖Γ(ω_m)‖ ≤ K` for all `ε`: the sum over the panels is
    bounded by the integral of the majorant of `‖Γ‖` along the contour. `K` depends only on `Γ`. -/
theorem quadrature_mass (G : IsSectorial Γ S σ C r a) : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε →
    ε < 1 / 2 →
    ∃ l : List (ℂ × ℂ), (l.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
      GoodNodes S σ (Real.exp (K * Real.log (1 / ε))) l ∧ mass Γ l ≤ K ∧
      ∀ F, Adm F → Integrable (fun x : ℝ => F x • Γ x) ∧
        ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε := by
  have hσ := G.σ_pos
  have hr := G.r_pos
  have ha := G.a_pos
  have hC := C_nonneg' G
  have hmB : 0 ≤ mB C r a := mB_nonneg hC (pB_pos hr ha).le
  set m : ℝ := ((#S + 1 : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; positivity
  set A := m * (2 * (2 * C / r + σ * C)) with hA
  set B := m * (σ * C + 2 * C / a) with hB
  set D := m * (2 * C) with hD
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨h0, hh0, hh1, hgap, hAh⟩ : ∃ h0 : ℝ, 0 < h0 ∧ h0 ≤ 1 ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → h0 ≤ (y - x) / 2) ∧ A * h0 ^ r ≤ 1 / 4 := by
    have t1 : Tendsto (fun x : ℝ => A * x ^ r) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuous_rpow_const hr.le).tendsto 0).const_mul A
      rw [Real.zero_rpow hr.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have t2 : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ u ∈ S, ∀ v ∈ S, u < v → x ≤ (v - u) / 2 := by
      rw [Filter.eventually_all_finset]; intro u _
      rw [Filter.eventually_all_finset]; intro v _
      by_cases huv : u < v
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < (v - u) / 2 by linarith))]
          with x hx _ using le_of_lt hx
      · exact Filter.Eventually.of_forall fun x h => absurd h huv
    have t3 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    have t4 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    obtain ⟨x, h1, h2, h3, h4⟩ := ((t1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (t2.and (t3.and t4))).exists
    exact ⟨x, h4, h3.le, h2, h1⟩
  obtain ⟨R0, hR1, hRS, hBR⟩ : ∃ R0 : ℝ, 1 < R0 ∧ (∀ x ∈ S, |x| ≤ R0) ∧ B * R0 ^ (-a) ≤ 1 / 4 := by
    have t1 : Tendsto (fun x : ℝ => B * x ^ (-a)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop ha).const_mul B
      rwa [mul_zero] at this
    have t2 : ∀ᶠ x : ℝ in atTop, ∀ u ∈ S, |u| ≤ x := by
      rw [Filter.eventually_all_finset]; exact fun u _ => eventually_ge_atTop _
    obtain ⟨x, h1, h2, h3⟩ := ((t1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (t2.and (eventually_gt_atTop 1))).exists
    exact ⟨x, h3, h2, h1⟩
  have hR00 : 0 < R0 := by linarith
  set lq := Real.log (1 + σ / 48) with hlq
  have hlq0 : 0 < lq := Real.log_pos (by linarith)
  set X0 := Real.log (R0 / h0) with hX0
  have hX00 : 0 ≤ X0 := Real.log_nonneg ((one_le_div hh0).mpr (by linarith))
  set c1 := 2 * (X0 / lq) + (1 / a + 1 / r) / lq + 2 with hc1
  have hc10 : 0 < c1 := by positivity
  set T := 4 * D * c1 with hT
  have hT0 : 0 ≤ T := by positivity
  set c2 := 8 + 4 * T with hc2
  have hl3 : 0 ≤ Real.log (3 * R0) := Real.log_nonneg (by linarith)
  refine ⟨2 * m * c1 * c2 + 2 * m * mB C r a + (1 / a + 2 * Real.log (3 * R0)) + 1, by positivity,
    fun ε hε hε2 => ?_⟩
  set K := 2 * m * c1 * c2 + 2 * m * mB C r a + (1 / a + 2 * Real.log (3 * R0)) + 1 with hK
  set L := Real.log (1 / ε) with hL
  have hL1 : 1 ≤ 2 * L := by
    have h1 : Real.log 2 ≤ L := Real.log_le_log two_pos (by
      rw [le_div_iff₀ hε]; linarith)
    linarith [Real.log_two_gt_d9]
  have hL0 : 0 < L := by linarith
  have hεL : ε = Real.exp (-L) := by
    rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  set h := h0 * Real.exp (-L / r) with hh
  set R := R0 * Real.exp (L / a) with hR
  have hhp : 0 < h := by positivity
  have hhh0 : h ≤ h0 := mul_le_of_le_one_right hh0.le (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le))
  have hRR0 : R0 ≤ R := le_mul_of_one_le_right hR00.le (Real.one_le_exp (by positivity))
  have ehr : h ^ r = h0 ^ r * ε := by
    rw [hh, Real.mul_rpow hh0.le (Real.exp_pos _).le, ← Real.exp_mul, div_mul_cancel₀ _ hr.ne', hεL]
  have eRa : R ^ (-a) = R0 ^ (-a) * ε := by
    rw [hR, Real.mul_rpow hR00.le (Real.exp_pos _).le, ← Real.exp_mul, hεL]
    congr 2; field_simp
  set X := (X0 + L * (1 / a + 1 / r)) / lq with hX
  have hX1 : 0 ≤ X := by positivity
  set J := ⌈X⌉₊ with hJ
  have hJc : (J : ℝ) ≤ c1 * L := by
    have h1 : (J : ℝ) < X + 1 := Nat.ceil_lt_add_one hX1
    have h2 : X0 / lq ≤ X0 / lq * (2 * L) := le_mul_of_one_le_right (by positivity) hL1
    have h3 : X = X0 / lq + L * ((1 / a + 1 / r) / lq) := by rw [hX, add_div, mul_div_assoc]
    rw [hc1]; linarith
  have hJq : R ≤ h * (1 + σ / 48) ^ J := by
    have h1 : X * lq ≤ J * lq := by gcongr; exact Nat.le_ceil X
    rw [hX, div_mul_cancel₀ _ hlq0.ne'] at h1
    have h2 : (1 + σ / 48) ^ J = Real.exp (J * lq) := by
      rw [mul_comm, Real.exp_mul, hlq, Real.exp_log (by linarith), Real.rpow_natCast]
    have h3 : R = h * Real.exp (X0 + L * (1 / a + 1 / r)) := by
      rw [hh, hR, Real.exp_add, hX0, Real.exp_log (by positivity)]
      have : Real.exp (L * (1 / a + 1 / r)) = Real.exp (L / a) * Real.exp (L / r) := by
        rw [← Real.exp_add]; congr 1; ring
      have h5 : Real.exp (-L / r) * Real.exp (L / r) = 1 := by
        rw [← Real.exp_add]; simp [neg_div]
      rw [this]
      calc R0 * Real.exp (L / a) = R0 * Real.exp (L / a) *
            (Real.exp (-L / r) * Real.exp (L / r)) := by rw [h5, mul_one]
        _ = _ := by field_simp
    rw [h2, h3]
    gcongr
  have hl2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  set Y := (2 * L + T) / Real.log 2 with hY
  have hY0 : 0 ≤ Y := by positivity
  set N := ⌈Y⌉₊ + 1 with hN
  have hNc : (N : ℝ) ≤ c2 * L := by
    have h1 : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY0
    have h2 : Y ≤ 2 * (2 * L + T) := by
      rw [hY, div_le_iff₀ hl2']; nlinarith
    have h3 : T ≤ T * (2 * L) := le_mul_of_one_le_right hT0 hL1
    rw [hN, hc2]; push_cast; linarith
  have hNe : (1 / 2 : ℝ) ^ N ≤ ε * ε * Real.exp (-T) := by
    have h1 : Y * Real.log 2 ≤ N * Real.log 2 := by
      gcongr; exact (Nat.le_ceil Y).trans (by rw [hN]; push_cast; linarith)
    rw [hY, div_mul_cancel₀ _ hl2'.ne'] at h1
    have h2 : (1 / 2 : ℝ) ^ N = Real.exp (-(N * Real.log 2)) := by
      rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast, one_div,
        inv_pow]
    rw [h2, hεL, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨l, a1, a2, a3, a4⟩ := univ_mass G hhp (hhh0.trans hh1) (hR1.trans_le hRR0)
    (fun x hx => (hRS x hx).trans hRR0) (fun x hx y hy hxy => hhh0.trans (hgap x hx y hy hxy))
    (N := N) (by omega) J hJq hC
  have hKL : 0 ≤ K * L := by positivity
  refine ⟨l, ?_, fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1, (a2 p hp).2.2.trans ?_⟩, ?_,
    fun F hF => ?_⟩
  · have h1 : (l.length : ℝ) ≤ m * (2 * (J * N)) := by rw [hm]; exact_mod_cast a1
    have h2 : (J : ℝ) * N ≤ c1 * L * (c2 * L) := by gcongr
    calc (l.length : ℝ) ≤ m * (2 * (c1 * L * (c2 * L))) := h1.trans (by gcongr)
      _ = 2 * m * c1 * c2 * L ^ 2 := by ring
      _ ≤ K * L ^ 2 := by
          gcongr; rw [hK]
          have : 0 ≤ 2 * m * mB C r a + (1 / a + 2 * Real.log (3 * R0)) + 1 := by positivity
          linarith
  · have h1 : 3 * R = Real.exp (Real.log (3 * R0) + L / a) := by
      rw [Real.exp_add, Real.exp_log (by positivity), hR]; ring
    rw [h1]
    refine Real.exp_le_exp.mpr ?_
    have h2 : Real.log (3 * R0) ≤ Real.log (3 * R0) * (2 * L) := le_mul_of_one_le_right hl3 hL1
    have h3 : 0 ≤ (2 * m * c1 * c2 + 2 * m * mB C r a + 1) * L := by positivity
    calc _ ≤ (1 / a + 2 * Real.log (3 * R0)) * L := by
          rw [add_mul, one_div_mul_eq_div]; linarith
      _ ≤ K * L := by rw [hK]; linarith
  · refine a3.trans ?_
    rw [← hm]
    have : 0 ≤ 2 * m * c1 * c2 + (1 / a + 2 * Real.log (3 * R0)) + 1 := by positivity
    rw [hK]; linarith
  · obtain ⟨b1, b2⟩ := a4 F hF
    rw [integrableOn_univ] at b1
    rw [setIntegral_univ] at b2
    refine ⟨b1, b2.trans ?_⟩
    rw [← hm]
    have h1 : m * cerr σ C r a h R J N = A * h ^ r + D * J * (1 / 2) ^ N + B * R ^ (-a) := by
      rw [cerr, err, errTail, hA, hB, hD]; ring
    have h2 : D * J * (1 / 2) ^ N ≤ ε / 4 := by
      have h3 : L * ε ≤ 1 := by
        have : L * ε ≤ Real.exp L * ε := by gcongr; linarith [Real.add_one_le_exp L]
        rwa [hεL, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hεL] at this
      have h4 : T * Real.exp (-T) ≤ 1 := by
        have : T * Real.exp (-T) ≤ Real.exp T * Real.exp (-T) := by
          gcongr; linarith [Real.add_one_le_exp T]
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      calc D * J * (1 / 2) ^ N ≤ D * (c1 * L) * (ε * ε * Real.exp (-T)) := by gcongr
        _ = (T * Real.exp (-T)) * (L * ε) * (ε / 4) := by rw [hT]; ring
        _ ≤ 1 * 1 * (ε / 4) := by gcongr
        _ = ε / 4 := by ring
    have h5 : A * h ^ r ≤ ε / 4 := by
      rw [ehr, ← mul_assoc]
      calc _ ≤ 1 / 4 * ε := by gcongr
        _ = _ := by ring
    have h6 : B * R ^ (-a) ≤ ε / 4 := by
      rw [eRa, ← mul_assoc]
      calc _ ≤ 1 / 4 * ε := by gcongr
        _ = _ := by ring
    rw [h1]; linarith

end ImpurityComplexity.Sectorial
