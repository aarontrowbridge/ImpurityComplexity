import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Interpolation at equidistant points of a circle

For `f` holomorphic on the closed disc of radius `2r` around `c` and bounded there by `B`,
`f z ≈ ∑_{j<N} ℓ_j(z) f(c + r ζ^j)` for `|z - c| ≤ r/2` with error `6 B 2^{-N}` and
`∑_j |ℓ_j(z)| ≤ 2`. This plays the role of Gauss quadrature on a panel.
-/

namespace ImpurityComplexity.CircleRule

open Complex Finset Metric

/-- The primitive root of unity `e^{2πi/N}`. -/
noncomputable def ζ (N : ℕ) : ℂ := exp (2 * Real.pi * I / N)

/-- The nodes. -/
noncomputable def node (c : ℂ) (r : ℝ) (N : ℕ) (j : ℕ) : ℂ := c + r * ζ N ^ j

/-- The interpolation weights. -/
noncomputable def ell (c : ℂ) (r : ℝ) (N : ℕ) (j : ℕ) (z : ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k ∈ range N, ((z - c) / r) ^ k * (ζ N ^ j)⁻¹ ^ k

lemma norm_ζ (N : ℕ) : ‖ζ N‖ = 1 := by
  have : 2 * (Real.pi : ℂ) * I / N = ((2 * Real.pi / N : ℝ) : ℂ) * I := by push_cast; ring
  rw [ζ, this, norm_exp_ofReal_mul_I]

lemma ζ_ne (N : ℕ) : ζ N ≠ 0 := exp_ne_zero _

lemma prim {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (ζ N) N := isPrimitiveRoot_exp N hN

lemma dist_node (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (N j : ℕ) : dist (node c r N j) c = r := by
  simp [node, norm_ζ, abs_of_nonneg hr]

lemma sum_norm_ell_le {c : ℂ} {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : N ≠ 0) {z : ℂ}
    (hz : ‖z - c‖ ≤ r / 2) : ∑ j ∈ range N, ‖ell c r N j z‖ ≤ 2 := by
  have hq : ‖(z - c) / r‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]; linarith
  have h1 : ∀ j, ‖ell c r N j z‖ ≤ (N : ℝ)⁻¹ * 2 := by
    intro j
    rw [ell, norm_mul, norm_inv, Complex.norm_natCast]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ range N, ‖((z - c) / r) ^ k * (ζ N ^ j)⁻¹ ^ k‖
        ≤ ∑ k ∈ range N, (1 / 2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_pow, norm_pow, norm_inv, norm_pow, norm_ζ]
          simp only [one_pow, inv_one, mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) hq k
      _ ≤ 2 := sum_geometric_two_le N
  calc ∑ j ∈ range N, ‖ell c r N j z‖ ≤ ∑ _j ∈ range N, (N : ℝ)⁻¹ * 2 :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = 2 := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (by exact_mod_cast hN), one_mul]

/-- The rule reproduces monomials of degree below `N`. -/
lemma sum_ell_pow {c : ℂ} {r : ℝ} (hr : 0 < r) {N : ℕ} {z : ℂ} {m : ℕ} (hm : m < N) :
    ∑ j ∈ range N, ell c r N j z * (r * ζ N ^ j) ^ m = (z - c) ^ m := by
  have hN : N ≠ 0 := by omega
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have orth : ∀ k ∈ range N, ∑ j ∈ range N, (ζ N ^ j)⁻¹ ^ k * (ζ N ^ j) ^ m =
      if k = m then (N : ℂ) else 0 := by
    intro k hk
    have hk := mem_range.mp hk
    have e : ∀ j, (ζ N ^ j)⁻¹ ^ k * (ζ N ^ j) ^ m = (ζ N ^ m * (ζ N ^ k)⁻¹) ^ j := by
      intro j
      rw [mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm j k, mul_comm j m, mul_comm]
    simp only [e]
    split_ifs with h
    · subst h
      simp [mul_inv_cancel₀ (pow_ne_zero k (ζ_ne N))]
    · have hne : ζ N ^ m * (ζ N ^ k)⁻¹ ≠ 1 := by
        intro h1
        have h2 : ζ N ^ m = ζ N ^ k := by
          rw [← div_eq_mul_inv, div_eq_one_iff_eq (pow_ne_zero k (ζ_ne N))] at h1; exact h1
        exact h ((prim hN).pow_inj hk hm h2.symm)
      rw [geom_sum_eq hne, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm m, mul_comm k,
        pow_mul, pow_mul, (prim hN).pow_eq_one]
      simp
  have : ∀ j ∈ range N, ell c r N j z * (r * ζ N ^ j) ^ m =
      ∑ k ∈ range N, (N : ℂ)⁻¹ * ((z - c) / r) ^ k * r ^ m *
        ((ζ N ^ j)⁻¹ ^ k * (ζ N ^ j) ^ m) := by
    intro j _
    rw [ell, mul_pow, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun k hk => by rw [orth k hk]]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_range, hm, ite_true]
  rw [div_pow]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Circle rule.** -/
theorem circle_rule {f : ℂ → E} {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall c (2 * r)))
    (hB : ∀ z ∈ closedBall c (2 * r), ‖f z‖ ≤ B) {N : ℕ} (hN : N ≠ 0) {z : ℂ}
    (hz : ‖z - c‖ ≤ r / 2) :
    ‖f z - ∑ j ∈ range N, ell c r N j z • f (node c r N j)‖ ≤ 6 * B * (1 / 2) ^ N := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB c (by simp [hr.le]))
  set R : NNReal := ⟨2 * r, by positivity⟩ with hRdef
  have hR : (R : ℝ) = 2 * r := rfl
  have hRpos : 0 < R := by rw [← NNReal.coe_pos, hR]; positivity
  have hs := (show DifferentiableOn ℂ f (closedBall c R) from hf).hasFPowerSeriesOnBall hRpos
  set p := cauchyPowerSeries f c R with hp
  have hpn : ∀ n, ‖p n‖ ≤ B * (2 * r)⁻¹ ^ n := by
    intro n
    have h := norm_cauchyPowerSeries_le f c R n
    refine h.trans ?_
    rw [hR, abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
    gcongr
    have hi : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c (2 * r) θ)‖ ≤ B * (2 * Real.pi) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
        (f := fun θ => ‖f (circleMap c (2 * r) θ)‖) (C := B) (fun θ _ => by
          rw [norm_norm]
          exact hB _ (circleMap_mem_closedBall _ (by positivity) _))
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at this
      exact (le_abs_self _).trans this
    calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (B * (2 * Real.pi)) := by gcongr
      _ = B := by field_simp
  let q : ℕ → E := fun n => p n fun _ => 1
  have hq : ∀ n (w : ℂ), (p n fun _ => w) = w ^ n • q n := fun n w => by
    have := (p n).map_smul_univ (fun _ => w) (fun _ => 1)
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hqn : ∀ n (w : ℂ), ‖w‖ ≤ r → ‖w ^ n • q n‖ ≤ B * (1 / 2) ^ n := by
    intro n w hw
    rw [← hq]
    refine ((p n).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ‖p n‖ * ‖w‖ ^ n ≤ B * (2 * r)⁻¹ ^ n * r ^ n := by gcongr; exact hpn n
      _ = B * (1 / 2) ^ n := by
          rw [mul_assoc, ← mul_pow]; congr 2; field_simp
  -- Taylor tail
  have tail : ∀ w : ℂ, ‖w‖ ≤ r →
      ‖f (c + w) - ∑ n ∈ range N, w ^ n • q n‖ ≤ 2 * B * (1 / 2) ^ N := by
    intro w hw
    have hw' : w ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.eball_coe, mem_ball_zero_iff, hR]; linarith
    have hsum : HasSum (fun n => w ^ n • q n) (f (c + w)) := by
      simpa only [hq] using hs.hasSum hw'
    have h2 := (hasSum_nat_add_iff' N).mpr hsum
    have h3 : HasSum (fun n : ℕ => B * (1 / 2) ^ N * (1 / 2 : ℝ) ^ n) (B * (1 / 2) ^ N * 2) :=
      hasSum_geometric_two.mul_left _
    have h4 := h2.norm_le_of_bounded h3 fun n => (hqn _ w hw).trans_eq (by rw [pow_add]; ring)
    linarith
  have hz' : ‖z - c‖ ≤ r := by linarith
  have t1 := tail (z - c) hz'
  rw [add_sub_cancel] at t1
  have hnode : ∀ j, ‖(r : ℂ) * ζ N ^ j‖ ≤ r := fun j => by
    simp [norm_ζ, abs_of_pos hr]
  have e1 : ∑ j ∈ range N, ell c r N j z • ∑ n ∈ range N, ((r : ℂ) * ζ N ^ j) ^ n • q n =
      ∑ n ∈ range N, (z - c) ^ n • q n := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.sum_smul, sum_ell_pow hr (mem_range.mp hn)]
  have e2 : f z - ∑ j ∈ range N, ell c r N j z • f (node c r N j) =
      (f z - ∑ n ∈ range N, (z - c) ^ n • q n) - ∑ j ∈ range N, ell c r N j z •
        (f (node c r N j) - ∑ n ∈ range N, ((r : ℂ) * ζ N ^ j) ^ n • q n) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [e1]; abel
  rw [e2]
  have h5 : ‖∑ j ∈ range N, ell c r N j z •
      (f (node c r N j) - ∑ n ∈ range N, ((r : ℂ) * ζ N ^ j) ^ n • q n)‖ ≤
      2 * (2 * B * (1 / 2) ^ N) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ range N, ‖ell c r N j z‖ * (2 * B * (1 / 2) ^ N) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (tail _ (hnode j)) (norm_nonneg _)
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_norm_ell_le hr hN hz) (by positivity)
  refine (norm_sub_le _ _).trans ?_
  linarith

end ImpurityComplexity.CircleRule
