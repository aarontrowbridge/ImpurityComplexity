import ImpurityComplexity.AxisRule
import Mathlib.Analysis.Complex.Schwarz

/-!
# Sectorial densities with compact support on the axis

If a scalar sectorial density vanishes far out on `ℝ`, it vanishes on the outer sectors
(`eq_zero_outside`), it stays sectorial after multiplication by `1 + z²` (`mul_one_add_sq`), and it
satisfies a weighted Hölder bound on `ℝ` (`holder`).
-/

namespace ImpurityComplexity.Sectorial

open Complex Finset Metric MeasureTheory Filter Topology

variable {γ : ℂ → ℂ} {S : Finset ℝ} {σ C r a : ℝ}

/-- The exponent `r` may be decreased. -/
lemma IsSectorial.lower (G : IsSectorial γ S σ C r a) {r' : ℝ} (h0 : 0 < r') (h : r' ≤ r) :
    IsSectorial γ S σ C r' a :=
  { G with
    r_pos := h0
    near := fun z hz h1 => (G.near z hz h1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (dS_pos_of_dom G.σ_pos hz) h1 (by linarith))
      (C_nonneg' G)) }

/-- One outer sector. -/
lemma eq_zero_sector (G : IsSectorial γ S σ C r a) {e s E : ℝ} (he : e = 1 ∨ e = -1) (hs : s ∈ S)
    (hS : ∀ x ∈ S, e * x ≤ e * s) (hv : ∀ x : ℝ, E < |x| → γ x = 0) {z : ℂ} (hz : z ∈ dom S σ)
    (hzs : e * s < e * z.re) : γ z = 0 := by
  have hσ := G.σ_pos
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  let U : Set ℂ := hp (-σ * e) 1 (-σ * e * s) ∩ hp (-σ * e) (-1) (-σ * e * s)
  have hUo : IsOpen U := (hp_open _ _ _).inter (hp_open _ _ _)
  have hUc : Convex ℝ U := (hp_convex _ _ _).inter (hp_convex _ _ _)
  have hUm : ∀ z : ℂ, z ∈ U ↔ |z.im| < σ * (e * (z.re - s)) := by
    intro z
    simp only [U, hp, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hd : ∀ x : ℝ, 0 ≤ e * (x - s) → dS S x = e * (x - s) := fun x hx => by
    have h4 := dS_outside he hs hS hx
    rwa [← mul_assoc, hee, one_mul, add_sub_cancel] at h4
  have hUd : U ⊆ dom S σ := by
    intro z hz
    have h1 := (hUm z).mp hz
    have h3 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h1) hσ.le
    show |z.im| < σ * dS S z.re
    rwa [hd _ h3.le]
  have hzU : z ∈ U := by
    rw [hUm, ← hd _ (by linarith)]; exact hz
  -- a real point far out
  set y : ℝ := |E| + |s| + 1 with hy
  have hes : |e * s| = |s| := by rcases he with rfl | rfl <;> simp
  have hx0 : ((e * y : ℝ) : ℂ) ∈ U := by
    rw [hUm, ofReal_im, ofReal_re, abs_zero]
    have h1 : e * (e * y - s) = y - e * s := by rw [mul_sub, ← mul_assoc, hee, one_mul]
    rw [h1]
    have := le_abs_self (e * s)
    have := abs_nonneg E
    have : 0 < y - e * s := by rw [hy]; linarith
    positivity
  have hfr : ∃ᶠ w in 𝓝[≠] ((e * y : ℝ) : ℂ), γ w = 0 := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (e * y)) (𝓝[≠] ((e * y : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx h
        exact hx (ofReal_injective h)
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] (e * y), γ x = 0 := by
      refine nhdsWithin_le_nhds ?_
      have hopen : IsOpen {x : ℝ | E < |x|} := isOpen_lt continuous_const continuous_abs
      refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun x hx => hv x hx
      show E < |e * y|
      have he1 : |e| = 1 := by rcases he with rfl | rfl <;> simp
      rw [abs_mul, he1, one_mul, abs_of_nonneg (by positivity), hy]
      have := le_abs_self E
      have := abs_nonneg s
      linarith
    exact ht.frequently hev.frequently
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    ((G.diff.mono hUd).analyticOnNhd hUo) hUc.isPreconnected hx0 hfr hzU

/-- A density that vanishes far out on the axis vanishes on the outer sectors. -/
theorem eq_zero_outside (G : IsSectorial γ S σ C r a) {E M : ℝ} (hv : ∀ x : ℝ, E < |x| → γ x = 0)
    (hM : ∀ s ∈ S, |s| ≤ M) {z : ℂ} (hz : z ∈ dom S σ) (h : M < |z.re|) : γ z = 0 := by
  have hne : S.Nonempty := ⟨0, G.zero_mem⟩
  rcases lt_abs.mp h with h1 | h1
  · refine eq_zero_sector G (Or.inl rfl) (S.max'_mem hne)
      (fun x hx => by simpa using S.le_max' x hx) hv hz ?_
    have := le_of_abs_le (hM _ (S.max'_mem hne))
    linarith
  · refine eq_zero_sector G (Or.inr rfl) (S.min'_mem hne)
      (fun x hx => by simpa using S.min'_le x hx) hv hz ?_
    have := neg_le_of_abs_le (hM _ (S.min'_mem hne))
    linarith

lemma norm_le_of_dom (G : IsSectorial γ S σ C r a) {z : ℂ} (hz : z ∈ dom S σ) :
    ‖z‖ ≤ 2 * |z.re| := by
  have := dom_sub G.zero_mem G.σ_pos G.σ_le hz
  linarith [norm_le_abs_re_add_abs_im z]

/-- `(1 + z²) γ(z)` is sectorial. -/
theorem mul_one_add_sq (G : IsSectorial γ S σ C r a) {E M : ℝ}
    (hv : ∀ x : ℝ, E < |x| → γ x = 0) (hM : ∀ s ∈ S, |s| ≤ M) :
    IsSectorial (fun z => (1 + z ^ 2) * γ z) S σ ((1 + 4 * M ^ 2) * C) r a := by
  have key : ∀ z ∈ dom S σ, ‖(1 + z ^ 2) * γ z‖ ≤ (1 + 4 * M ^ 2) * ‖γ z‖ := by
    intro z hz
    rcases le_or_gt |z.re| M with h | h
    · rw [norm_mul]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_pow]
      have h1 : ‖z‖ ≤ 2 * M := (norm_le_of_dom G hz).trans (by linarith)
      have h2 : ‖z‖ ^ 2 ≤ (2 * M) ^ 2 := by gcongr
      linarith
    · rw [eq_zero_outside G hv hM hz h]; simp
  exact { G with
    diff := (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => 1 + z ^ 2) _).mul G.diff
    near := fun z hz h => (key z hz).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (G.near z hz h) (by positivity))
    far := fun z hz h => (key z hz).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (G.far z hz h) (by positivity)) }

/-- The integrable weight in the Hölder bound. -/
noncomputable def wt (S : Finset ℝ) (M p x : ℝ) : ℝ :=
  (Set.Icc (-M) M).indicator (fun x => ∑ s ∈ S, |x - s| ^ p) x

lemma wt_nonneg (S : Finset ℝ) (M p x : ℝ) : 0 ≤ wt S M p x :=
  Set.indicator_nonneg (fun x _ => by positivity) x

lemma rpow_le_wt (hS : S.Nonempty) {M p x : ℝ} (hx : |x| ≤ M) : dS S x ^ p ≤ wt S M p x := by
  rw [wt, Set.indicator_of_mem (abs_le.mp hx)]
  obtain ⟨s, hs, h⟩ := (S.finite_toSet.isCompact).exists_infDist_eq_dist (by exact_mod_cast hS) x
  rw [dS, h, Real.dist_eq]
  exact Finset.single_le_sum (f := fun s => |x - s| ^ p) (fun i _ => by positivity)
    (by exact_mod_cast hs)

lemma real_mem_dom (hσ : 0 < σ) {u : ℝ} (h : 0 < dS S u) : (u : ℂ) ∈ dom S σ := by
  show |(u : ℂ).im| < σ * dS S (u : ℂ).re
  rw [ofReal_im, ofReal_re, abs_zero]; positivity

/-- Bound with one power. -/
lemma norm_le_rpow (G : IsSectorial γ S σ C r a) {z : ℂ} (h : z ∈ dom S σ) :
    ‖γ z‖ ≤ C * dS S z.re ^ (r - 1) := by
  rcases le_total (dS S z.re) 1 with h1 | h1
  · exact G.near z h h1
  · refine (G.far z h h1).trans (mul_le_mul_of_nonneg_left ?_ (C_nonneg' G))
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [G.r_pos, G.a_pos])

/-- Neighbouring points. -/
lemma holder_near {θ : ℝ} (G : IsSectorial γ S σ C (2 * θ) a) (hθ : θ ≤ 1 / 2) {E M : ℝ}
    (hM0 : 0 ≤ M) (hv : ∀ x : ℝ, E < |x| → γ x = 0) (hM : ∀ s ∈ S, |s| ≤ M) {u v : ℝ}
    (hu : 0 < dS S u) (huv : |u - v| < σ / 8 * dS S u) :
    ‖γ v - γ u‖ ≤ 16 * C / σ * |u - v| ^ θ * wt S (2 * M) (θ - 1) u := by
  have hσ := G.σ_pos
  have hσ1 := G.σ_le
  have hC := C_nonneg' G
  have hθ0 : 0 < θ := by linarith [G.r_pos]
  set d := dS S u with hd
  have hud := real_mem_dom (σ := σ) hσ hu
  have hσd : σ * d ≤ d := by nlinarith
  have hW := wt_nonneg S (2 * M) (θ - 1) u
  rcases le_or_gt |u| (2 * M) with hu2 | hu2
  · set ρ := σ * d / 4 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hball : ∀ z ∈ ball (u : ℂ) ρ, z ∈ dom S σ ∧ ‖γ z‖ ≤ 2 * C * d ^ (2 * θ - 1) := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      have h1 := (abs_re_le_norm _).trans hz.le
      have h2 := (abs_im_le_norm _).trans hz.le
      rw [sub_re, ofReal_re] at h1
      rw [sub_im, ofReal_im, sub_zero] at h2
      have h3 := dS_lip S u z.re
      rw [abs_sub_comm] at h3
      have h4 : 3 / 4 * d ≤ dS S z.re := by linarith
      have hz1 : z ∈ dom S σ := by
        show |z.im| < σ * dS S z.re
        have : σ * (3 / 4 * d) ≤ σ * dS S z.re := by gcongr
        have : 0 < σ * d := by positivity
        linarith
      refine ⟨hz1, (norm_le_rpow G hz1).trans ?_⟩
      have h5 : dS S z.re ^ (2 * θ - 1) ≤ (d / 2) ^ (2 * θ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have h6 : (d / 2) ^ (2 * θ - 1) ≤ 2 * d ^ (2 * θ - 1) := by
        rw [Real.div_rpow hu.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm]
        gcongr
        calc (2 : ℝ) ^ (-(2 * θ - 1)) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 2 := Real.rpow_one 2
      calc _ ≤ C * (2 * d ^ (2 * θ - 1)) := by gcongr; exact h5.trans h6
        _ = _ := by ring
    have hS := dist_le_div_mul_dist_of_mapsTo_ball (f := γ) (c := (u : ℂ)) (R₁ := ρ)
      (R₂ := 2 * (2 * C * d ^ (2 * θ - 1))) (z := (v : ℂ))
      (G.diff.mono fun z hz => (hball z hz).1) (fun z hz => by
        rw [mem_closedBall, dist_eq_norm]
        have := (hball z hz).2
        have := (hball u (mem_ball_self hρ0)).2
        linarith [norm_sub_le (γ z) (γ u)]) (by
        rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        have : 0 < σ * d := by positivity
        rw [hρ]; linarith)
    rw [dist_eq_norm, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm] at hS
    refine hS.trans ?_
    have hw : d ^ (θ - 1) ≤ wt S (2 * M) (θ - 1) u := rpow_le_wt ⟨0, G.zero_mem⟩ hu2
    have h7 : |u - v| ≤ |u - v| ^ θ * d ^ (1 - θ) := by
      have h8 : |u - v| = |u - v| ^ θ * |u - v| ^ (1 - θ) := by
        rw [← Real.rpow_add' (abs_nonneg _) (by norm_num)]; simp
      calc |u - v| = |u - v| ^ θ * |u - v| ^ (1 - θ) := h8
        _ ≤ _ := by gcongr; · linarith
                    · linarith
    have h9 : d ^ (2 * θ - 1) * d ^ (1 - θ) = d ^ (θ - 1) * d := by
      rw [← Real.rpow_add hu, ← Real.rpow_add_one hu.ne']; congr 1; ring
    calc 2 * (2 * C * d ^ (2 * θ - 1)) / ρ * |u - v|
        ≤ 2 * (2 * C * d ^ (2 * θ - 1)) / ρ * (|u - v| ^ θ * d ^ (1 - θ)) := by gcongr
      _ = 4 * C / ρ * |u - v| ^ θ * (d ^ (2 * θ - 1) * d ^ (1 - θ)) := by ring
      _ = 16 * C / σ * |u - v| ^ θ * d ^ (θ - 1) := by rw [h9, hρ]; field_simp; ring
      _ ≤ _ := by gcongr
  · have h1 := dS_le_abs G.zero_mem u
    have h2 : |u - v| < |u| / 8 := by nlinarith
    have h3 : |u| - |v| ≤ |u - v| := abs_sub_abs_le_abs_sub u v
    have h4 := dS_lip S u v
    have h5 : 0 < dS S v := by nlinarith
    rw [eq_zero_outside G hv hM hud (by rw [ofReal_re]; linarith),
      eq_zero_outside G hv hM (real_mem_dom hσ h5) (by rw [ofReal_re]; linarith)]
    simp only [sub_zero, norm_zero]
    positivity

/-- Distant points. -/
lemma holder_far {θ : ℝ} (G : IsSectorial γ S σ C (2 * θ) a) (hθ : θ ≤ 1 / 2) {E M : ℝ}
    (hM0 : 0 ≤ M) (hv : ∀ x : ℝ, E < |x| → γ x = 0) (hM : ∀ s ∈ S, |s| ≤ M) {u t : ℝ}
    (hu : 0 < dS S u) (ht : σ / 8 * dS S u ≤ t) :
    ‖γ u‖ ≤ 16 * C / σ * t ^ θ * wt S (2 * M) (θ - 1) u := by
  have hσ := G.σ_pos
  have hσ1 := G.σ_le
  have hC := C_nonneg' G
  have hθ0 : 0 < θ := by linarith [G.r_pos]
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hW := wt_nonneg S (2 * M) (θ - 1) u
  rcases le_or_gt |u| (2 * M) with hu2 | hu2
  · have hw : dS S u ^ (θ - 1) ≤ wt S (2 * M) (θ - 1) u := rpow_le_wt ⟨0, G.zero_mem⟩ hu2
    have h1 := norm_le_rpow G (real_mem_dom (σ := σ) hσ hu)
    rw [ofReal_re] at h1
    have h2 : dS S u ^ (2 * θ - 1) = dS S u ^ θ * dS S u ^ (θ - 1) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    have h3 : dS S u ^ θ ≤ 8 / σ * t ^ θ := by
      have h4 : dS S u ≤ 8 / σ * t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; linarith
      have h5 : 1 ≤ 8 / σ := by rw [one_le_div hσ]; linarith
      calc _ ≤ (8 / σ * t) ^ θ := by gcongr
        _ = (8 / σ) ^ θ * t ^ θ := Real.mul_rpow (by positivity) ht0
        _ ≤ (8 / σ) ^ (1 : ℝ) * t ^ θ := by gcongr; linarith
        _ = _ := by rw [Real.rpow_one]
    calc _ ≤ C * (dS S u ^ θ * dS S u ^ (θ - 1)) := by rw [← h2]; exact h1
      _ ≤ C * ((8 / σ * t ^ θ) * wt S (2 * M) (θ - 1) u) := by gcongr
      _ = 8 * C / σ * t ^ θ * wt S (2 * M) (θ - 1) u := by ring
      _ ≤ _ := by gcongr; norm_num
  · rw [eq_zero_outside G hv hM (real_mem_dom hσ hu) (by rw [ofReal_re]; linarith), norm_zero]
    positivity

/-- **Weighted Hölder bound on the axis.** -/
theorem holder {θ : ℝ} (G : IsSectorial γ S σ C (2 * θ) a) (hθ : θ ≤ 1 / 2) {E M : ℝ}
    (hM0 : 0 ≤ M) (hv : ∀ x : ℝ, E < |x| → γ x = 0) (hM : ∀ s ∈ S, |s| ≤ M) {u v : ℝ}
    (hu : u ∉ S) (hv' : v ∉ S) :
    ‖γ u - γ v‖ ≤ 16 * C / σ * |u - v| ^ θ *
      (wt S (2 * M) (θ - 1) u + wt S (2 * M) (θ - 1) v) := by
  have hσ := G.σ_pos
  have hC := C_nonneg' G
  have hpos : ∀ x ∉ S, 0 < dS S x := fun x hx =>
    (S.finite_toSet.isClosed.notMem_iff_infDist_pos ⟨0, G.zero_mem⟩).mp (by exact_mod_cast hx)
  have hWu := wt_nonneg S (2 * M) (θ - 1) u
  have hWv := wt_nonneg S (2 * M) (θ - 1) v
  have hK : 0 ≤ 16 * C / σ * |u - v| ^ θ := by positivity
  rw [mul_add]
  rcases lt_or_ge |u - v| (σ / 8 * dS S u) with h1 | h1
  · rw [norm_sub_rev]
    exact (holder_near G hθ hM0 hv hM (hpos u hu) h1).trans
      (le_add_of_nonneg_right (mul_nonneg hK hWv))
  rcases lt_or_ge |u - v| (σ / 8 * dS S v) with h2 | h2
  · rw [abs_sub_comm] at h2 ⊢
    refine (holder_near G hθ hM0 hv hM (hpos v hv') h2).trans (le_add_of_nonneg_left ?_)
    rw [abs_sub_comm]; exact mul_nonneg hK hWu
  exact (norm_sub_le _ _).trans (add_le_add (holder_far G hθ hM0 hv hM (hpos u hu) h1)
    (holder_far G hθ hM0 hv hM (hpos v hv') h2))

end ImpurityComplexity.Sectorial
