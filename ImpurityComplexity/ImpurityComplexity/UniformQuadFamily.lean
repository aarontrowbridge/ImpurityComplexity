import ImpurityComplexity.AxisRule
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Liouville

/-!
# All sectorial densities with the same constants as one density

The densities with given `(S, σ, C, r, a)` are the coordinates of one density with values in the
bounded functions on this class. `differentiableOn_lp`: a locally bounded family of holomorphic
functions is holomorphic into `ℓ^∞`. `joint_sectorial`: the joint density is sectorial with the
same constants. `IsSectorial.weighted`: multiplying a density by `(1 + ω²)^{κ/2}`, which has the
size of `(1 + |ω|)^κ` on the sectors, lowers the exponent `a` by `κ`.
-/

namespace ImpurityComplexity.Sectorial

open Complex Finset Metric MeasureTheory Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## Holomorphic families -/

/-- Taylor's formula of first order, with constants that depend only on a bound of the function. -/
lemma norm_taylor_le [CompleteSpace E] {f : ℂ → E} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c (3 * R))) (hM : ∀ z ∈ ball c (3 * R), ‖f z‖ ≤ M) {z : ℂ}
    (hz : z ∈ ball c R) :
    ‖deriv f c‖ ≤ M / R ∧ ‖f z - f c - (z - c) • deriv f c‖ ≤ M / R / R * ‖z - c‖ * ‖z - c‖ := by
  have hd1 : ∀ w ∈ ball c (2 * R), ‖deriv f w‖ ≤ M / R := by
    intro w hw
    have hs : closedBall w R ⊆ ball c (3 * R) := fun x hx => by
      rw [mem_ball] at hw ⊢; rw [mem_closedBall] at hx
      linarith [dist_triangle x w c]
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hR ?_ fun x hx =>
      hM x (hs (sphere_subset_closedBall hx))
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball w hR.ne']
    exact hf.mono hs
  have hf' : DifferentiableOn ℂ (deriv f) (ball c (3 * R)) := hf.deriv isOpen_ball
  have hd2 : ∀ w ∈ ball c R, ‖deriv (deriv f) w‖ ≤ M / R / R := by
    intro w hw
    have hs : closedBall w R ⊆ ball c (2 * R) := fun x hx => by
      rw [mem_ball] at hw ⊢; rw [mem_closedBall] at hx
      linarith [dist_triangle x w c]
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hR ?_ fun x hx =>
      hd1 x (hs (sphere_subset_closedBall hx))
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball w hR.ne']
    exact hf'.mono (hs.trans (ball_subset_ball (by linarith)))
  have hc : c ∈ ball c R := mem_ball_self hR
  have hat : ∀ w ∈ ball c R, DifferentiableAt ℂ f w := fun w hw =>
    hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hw))
  have hat' : ∀ w ∈ ball c R, DifferentiableAt ℂ (deriv f) w := fun w hw =>
    hf'.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hw))
  have hM0 : 0 ≤ M / R / R := (norm_nonneg _).trans (hd2 c hc)
  refine ⟨hd1 c (mem_ball_self (by linarith)), ?_⟩
  have hsub : closedBall c ‖z - c‖ ⊆ ball c R := by
    rw [mem_ball, dist_eq_norm] at hz
    exact closedBall_subset_ball hz
  have hg : ∀ w ∈ closedBall c ‖z - c‖,
      HasDerivAt (fun w => f w - (w - c) • deriv f c) (deriv f w - deriv f c) w := by
    intro w hw
    have h1 := (hat w (hsub hw)).hasDerivAt
    have h2 := ((hasDerivAt_id w).sub_const c).smul_const (deriv f c)
    rw [one_smul] at h2
    exact h1.sub h2
  have h := (convex_closedBall c ‖z - c‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hg w hw).hasDerivWithinAt) (C := M / R / R * ‖z - c‖) (fun w hw => by
      have h1 := (convex_ball c R).norm_image_sub_le_of_norm_deriv_le hat' hd2 hc (hsub hw)
      rw [mem_closedBall, dist_eq_norm] at hw
      exact h1.trans (by gcongr))
    (mem_closedBall_self (norm_nonneg _)) (show z ∈ closedBall c ‖z - c‖ by
      rw [mem_closedBall, dist_eq_norm])
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [sub_self, zero_smul, sub_zero]
  abel

/-- **Families of holomorphic functions.** A function with values in the bounded functions on `ι`,
    locally bounded and with holomorphic coordinates, is holomorphic. -/
theorem differentiableOn_lp [CompleteSpace E] {ι : Type*} {U : Set ℂ} (hU : IsOpen U)
    {g : ℂ → lp (fun _ : ι => E) ∞} (hg : ∀ i, DifferentiableOn ℂ (fun z => g z i) U)
    (hb : ∀ c ∈ U, ∃ M, ∀ᶠ z in 𝓝 c, ‖g z‖ ≤ M) : DifferentiableOn ℂ g U := by
  intro c hc
  obtain ⟨M, hM⟩ := hb c hc
  obtain ⟨ρ, hρ, hρU⟩ := Metric.eventually_nhds_iff_ball.mp (hM.and (hU.mem_nhds hc))
  obtain ⟨R, hR, hRρ⟩ : ∃ R : ℝ, 0 < R ∧ 3 * R = ρ := ⟨ρ / 3, by positivity, by ring⟩
  subst hRρ
  have ht : ∀ i, ∀ z ∈ ball c R, ‖deriv (fun z => g z i) c‖ ≤ M / R ∧
      ‖g z i - g c i - (z - c) • deriv (fun z => g z i) c‖ ≤
        M / R / R * ‖z - c‖ * ‖z - c‖ := fun i z hz =>
    norm_taylor_le hR ((hg i).mono fun w hw => (hρU w hw).2)
      (fun w hw => (lp.norm_apply_le_norm ENNReal.top_ne_zero _ i).trans (hρU w hw).1) hz
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hρU c (mem_ball_self (by linarith))).1
  let D : lp (fun _ : ι => E) ∞ := ⟨fun i => deriv (fun z => g z i) c, memℓp_infty ⟨M / R, by
    rintro - ⟨i, rfl⟩
    exact (ht i c (mem_ball_self hR)).1⟩⟩
  have hD : HasDerivAt g D c := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro η hη
    have h1 : 0 < min R (η / (M / R / R + 1)) := lt_min hR (by positivity)
    filter_upwards [Metric.ball_mem_nhds c h1] with z hz
    rw [mem_ball, lt_min_iff] at hz
    refine lp.norm_le_of_forall_le (by positivity) fun i => ?_
    refine ((ht i z (mem_ball.mpr hz.1)).2).trans ?_
    gcongr
    have h2 := hz.2
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h2
    nlinarith [norm_nonneg (z - c)]
  exact hD.differentiableAt.differentiableWithinAt

/-! ## The joint density -/

/-- The densities with values in `E` and the constants `(S, σ, C, r, a)`. -/
abbrev Dens (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Finset ℝ) (σ C r a : ℝ) :=
  {Γ : ℂ → E // IsSectorial Γ S σ C r a}

variable {S : Finset ℝ} {σ C r a : ℝ}

lemma dens_bound {z : ℂ} (hz : z ∈ dom S σ) :
    BddAbove (Set.range fun Γ : Dens E S σ C r a => ‖Γ.1 z‖) := by
  refine ⟨C / dS S z.re, ?_⟩
  rintro - ⟨Γ, rfl⟩
  exact (le_div_iff₀ (dS_pos_of_dom Γ.2.σ_pos hz)).mpr (Γ.2.norm_mul_le hz)

open Classical in
/-- The value of all densities at a point of the sectors, and zero elsewhere. -/
noncomputable def jointDens (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Finset ℝ)
    (σ C r a : ℝ) (z : ℂ) : lp (fun _ : Dens E S σ C r a => E) ∞ :=
  if h : z ∈ dom S σ then ⟨fun Γ => Γ.1 z, memℓp_infty (dens_bound h)⟩ else 0

lemma joint_apply {z : ℂ} (hz : z ∈ dom S σ) (Γ : Dens E S σ C r a) :
    jointDens E S σ C r a z Γ = Γ.1 z := by
  rw [jointDens, dite_eq_left hz]; rfl

/-- **The joint density is sectorial**, with the constants of the class. -/
theorem joint_sectorial [CompleteSpace E] (h0 : (0 : ℝ) ∈ S) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hr : 0 < r) (ha : 0 < a) : IsSectorial (jointDens E S σ C r a) S σ |C| r a where
  zero_mem := h0
  σ_pos := hσ
  σ_le := hσ1
  r_pos := hr
  a_pos := ha
  near := fun z hz h1 => by
    have hd := dS_pos_of_dom hσ hz
    refine lp.norm_le_of_forall_le (by positivity) fun Γ => ?_
    rw [joint_apply hz]
    refine (Γ.2.near z hz h1).trans ?_
    gcongr; exact le_abs_self C
  far := fun z hz h1 => by
    have hd := dS_pos_of_dom hσ hz
    refine lp.norm_le_of_forall_le (by positivity) fun Γ => ?_
    rw [joint_apply hz]
    refine (Γ.2.far z hz h1).trans ?_
    gcongr; exact le_abs_self C
  diff := by
    refine differentiableOn_lp (dom_open S σ) (fun Γ => ?_) fun c hc => ?_
    · exact Γ.2.diff.congr fun z hz => joint_apply hz Γ
    · have hd := dS_pos_of_dom hσ hc
      refine ⟨|C| / (dS S c.re / 2), ?_⟩
      have hcont : Continuous fun z : ℂ => dS S z.re :=
        (continuous_infDist_pt _).comp continuous_re
      filter_upwards [(dom_open S σ).mem_nhds hc,
        hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self hd))] with z hz hz2
      refine lp.norm_le_of_forall_le (by positivity) fun Γ => ?_
      rw [joint_apply hz, le_div_iff₀ (by positivity)]
      calc ‖Γ.1 z‖ * (dS S c.re / 2) ≤ ‖Γ.1 z‖ * dS S z.re := by gcongr
        _ ≤ C := Γ.2.norm_mul_le hz
        _ ≤ |C| := le_abs_self C

/-! ## The weight -/

/-- The weight `(1 + ω²)^{κ/2}`. -/
noncomputable def sqWt (κ : ℝ) (z : ℂ) : ℂ := (1 + z ^ 2) ^ ((κ / 2 : ℝ) : ℂ)

lemma one_add_sq_re {z : ℂ} (h : |z.im| ≤ |z.re|) : 1 ≤ (1 + z ^ 2).re := by
  have := sq_le_sq.mpr h
  simp only [add_re, one_re, sq, mul_re] at this ⊢
  linarith

lemma sqWt_ne {κ : ℝ} {z : ℂ} (h : |z.im| ≤ |z.re|) : sqWt κ z ≠ 0 := by
  have h1 := one_add_sq_re h
  have h2 : 1 + z ^ 2 ≠ 0 := fun h0 => by rw [h0, zero_re] at h1; linarith
  rw [sqWt, Ne, cpow_eq_zero_iff]
  exact fun h3 => h2 h3.1

lemma sqWt_diff (κ : ℝ) {z : ℂ} (h : |z.im| ≤ |z.re|) : DifferentiableAt ℂ (sqWt κ) z := by
  have h1 := one_add_sq_re h
  unfold sqWt
  exact DifferentiableAt.cpow_const (by fun_prop) (mem_slitPlane_iff.mpr (Or.inl (by linarith)))

/-- The weight has modulus at least one. -/
lemma one_le_norm_sqWt {κ : ℝ} (hκ : 0 ≤ κ) {z : ℂ} (h : |z.im| ≤ |z.re|) : 1 ≤ ‖sqWt κ z‖ := by
  rw [sqWt, norm_cpow_real]
  exact Real.one_le_rpow ((one_add_sq_re h).trans ((le_abs_self _).trans (abs_re_le_norm _)))
    (by positivity)

/-- The weight is at most `(1 + |ω|)^κ`. -/
lemma norm_sqWt_le {κ : ℝ} (hκ : 0 ≤ κ) (z : ℂ) : ‖sqWt κ z‖ ≤ (1 + ‖z‖) ^ κ := by
  have h1 : ‖1 + z ^ 2‖ ≤ (1 + ‖z‖) ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]
    nlinarith [norm_nonneg z]
  rw [sqWt, norm_cpow_real]
  calc ‖1 + z ^ 2‖ ^ (κ / 2) ≤ ((1 + ‖z‖) ^ 2) ^ (κ / 2) :=
        Real.rpow_le_rpow (norm_nonneg _) h1 (by positivity)
    _ = (1 + ‖z‖) ^ κ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring

/-- The weight is at least `(1 + |ω|)^κ / 2` on the sectors. -/
lemma le_norm_sqWt {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {z : ℂ} (h : |z.im| ≤ |z.re|) :
    (1 + ‖z‖) ^ κ ≤ 2 * ‖sqWt κ z‖ := by
  have h1 : (1 + ‖z‖) ^ 2 ≤ 4 * ‖1 + z ^ 2‖ := by
    have h2 : 0 ≤ (z ^ 2).re := by
      have := one_add_sq_re h
      simp only [add_re, one_re] at this
      linarith
    have h3 : 1 + (‖z‖ ^ 2) ^ 2 ≤ ‖1 + z ^ 2‖ ^ 2 := by
      rw [← norm_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
      simp only [add_re, one_re, add_im, one_im, zero_add]
      nlinarith
    have h4 : (1 + ‖z‖ ^ 2) ^ 2 ≤ (2 * ‖1 + z ^ 2‖) ^ 2 := by
      nlinarith [sq_nonneg (1 - ‖z‖ ^ 2)]
    have h5 := (sq_le_sq₀ (by positivity) (by positivity)).mp h4
    nlinarith [sq_nonneg (1 - ‖z‖)]
  rw [sqWt, norm_cpow_real]
  calc (1 + ‖z‖) ^ κ = ((1 + ‖z‖) ^ 2) ^ (κ / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
    _ ≤ (4 * ‖1 + z ^ 2‖) ^ (κ / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = 4 ^ (κ / 2) * ‖1 + z ^ 2‖ ^ (κ / 2) := Real.mul_rpow (by norm_num) (norm_nonneg _)
    _ ≤ 4 ^ (1 / 2 : ℝ) * ‖1 + z ^ 2‖ ^ (κ / 2) := by
        gcongr; norm_num
    _ = 2 * ‖1 + z ^ 2‖ ^ (κ / 2) := by
        congr 1
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        norm_num

/-- Dividing by the weight keeps a factor admissible. -/
lemma Adm.div_sqWt {F : ℂ → ℂ} (hF : Adm F) {κ : ℝ} (hκ : 0 ≤ κ) :
    Adm fun z => F z * (sqWt κ z)⁻¹ where
  diff := hF.diff.mul (DifferentiableOn.inv (fun z hz =>
    (sqWt_diff κ (le_of_lt hz)).differentiableWithinAt) fun _ hz => sqWt_ne (le_of_lt hz))
  bound := fun z hz h0 => by
    rw [norm_mul, norm_inv]
    calc ‖F z‖ * ‖sqWt κ z‖⁻¹ ≤ 2 * 1 := by
          gcongr
          · exact hF.bound z hz h0
          · exact inv_le_one_of_one_le₀ (one_le_norm_sqWt hκ hz)
      _ = 2 := mul_one 2

/-- A bound of `1 + |ω|` by the distance to the singular points. -/
lemma exists_norm_le (h0 : (0 : ℝ) ∈ S) : ∃ b : ℝ, 1 ≤ b ∧ ∀ z : ℂ, |z.im| ≤ |z.re| →
    1 + ‖z‖ ≤ b * max 1 (dS S z.re) := by
  obtain ⟨B, hB⟩ := (S.finite_toSet.image fun x => |x|).bddAbove
  have hB' : ∀ x ∈ S, |x| ≤ B := fun x hx => hB ⟨x, hx, rfl⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' 0 h0)
  refine ⟨3 + 2 * B, by linarith, fun z hz => ?_⟩
  obtain ⟨s, hs, hd⟩ := S.finite_toSet.isCompact.exists_infDist_eq_dist ⟨0, h0⟩ z.re
  have h1 : |z.re| ≤ dS S z.re + B := by
    rw [dS, hd, Real.dist_eq]
    have h2 := abs_add_le (z.re - s) s
    rw [sub_add_cancel] at h2
    linarith [hB' s hs]
  have h2 := norm_le_abs_re_add_abs_im z
  have h3 := le_max_left 1 (dS S z.re)
  have h4 := le_max_right 1 (dS S z.re)
  nlinarith

/-- **A density times the weight** is sectorial with the exponents `(r, a - κ)`. The constant
    depends on `C` and `S` only. -/
theorem IsSectorial.weighted {Γ : ℂ → E} (G : IsSectorial Γ S σ C r a) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hκa : κ < a) :
    ∃ C', IsSectorial (fun z => sqWt κ z • Γ z) S σ C' r (a - κ) := by
  obtain ⟨b, hb1, hb⟩ := exists_norm_le G.zero_mem
  have hC := C_nonneg' G
  have hw : ∀ z ∈ dom S σ, ‖sqWt κ z‖ ≤ b * max 1 (dS S z.re) ^ κ := by
    intro z hz
    have hz' := (dom_sub G.zero_mem G.σ_pos G.σ_le hz).le
    have h1 : 0 ≤ max 1 (dS S z.re) := zero_le_one.trans (le_max_left _ _)
    calc ‖sqWt κ z‖ ≤ (1 + ‖z‖) ^ κ := norm_sqWt_le hκ z
      _ ≤ (b * max 1 (dS S z.re)) ^ κ := Real.rpow_le_rpow (by positivity) (hb z hz') hκ
      _ = b ^ κ * max 1 (dS S z.re) ^ κ := Real.mul_rpow (by linarith) h1
      _ ≤ b ^ (1 : ℝ) * max 1 (dS S z.re) ^ κ := by gcongr
      _ = _ := by rw [Real.rpow_one]
  refine ⟨b * C, G.zero_mem, G.σ_pos, G.σ_le, G.r_pos, by linarith, ?_, fun z hz h1 => ?_,
    fun z hz h1 => ?_⟩
  · exact DifferentiableOn.smul (fun z hz => (sqWt_diff κ
      (dom_sub G.zero_mem G.σ_pos G.σ_le hz).le).differentiableWithinAt) G.diff
  · have h2 := hw z hz
    rw [max_eq_left h1, Real.one_rpow, mul_one] at h2
    rw [norm_smul, mul_assoc]
    exact mul_le_mul h2 (G.near z hz h1) (norm_nonneg _) (by linarith)
  · have h2 := hw z hz
    have hd := dS_pos_of_dom G.σ_pos hz
    rw [max_eq_right h1] at h2
    rw [norm_smul]
    calc ‖sqWt κ z‖ * ‖Γ z‖ ≤ b * dS S z.re ^ κ * (C * dS S z.re ^ (-1 - a)) :=
          mul_le_mul h2 (G.far z hz h1) (norm_nonneg _) (by positivity)
      _ = b * C * (dS S z.re ^ κ * dS S z.re ^ (-1 - a)) := by ring
      _ = b * C * dS S z.re ^ (-1 - (a - κ)) := by
          rw [← Real.rpow_add hd]; ring_nf

end ImpurityComplexity.Sectorial
