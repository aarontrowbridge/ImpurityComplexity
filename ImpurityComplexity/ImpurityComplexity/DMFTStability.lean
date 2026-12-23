import ImpurityComplexity.ThermalContour
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Self-consistent iteration of the impurity problem

On the Bethe lattice the hybridization function is `Δ = t² G[Δ]`. Two estimates control the iteration.

* `thermal_contour_stability` compares any kernel with the kernel of a real bath. The exact iterates
  have the form of such kernels (`green_is_bath`), the approximate ones need not, and errors grow at
  most by the factor `4 c t² L²` per step (`dmft_error_propagation`).
* Two kernels of norm at most `1/8`, physical or not, are compared by expanding both around the
  impurity without a bath (`ball_stability`). There the map is a contraction once `4 c t² L² ≤ 1/3`
  (`dmft_fixed_point`), and approximate iterates converge to its fixed point (`dmft_converges`).

Kernels lie in a normed space `E` (the double-integral norm), Green's functions in a normed space `F`
(the supremum norm). The last section takes both on a time-sliced contour.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

/-! ### Two small kernels -/

section Ball

variable {ι : Type*} [Fintype ι]

lemma sum_norm_prod_sub_le (K K' : ι → ℂ) {x : ℝ} (hK : ∑ i, ‖K i‖ ≤ x) (hK' : ∑ i, ‖K' i‖ ≤ x)
    (n : ℕ) : ∑ p : Fin n → ι, ‖∏ j, K (p j) - ∏ j, K' (p j)‖ ≤
      n * x ^ (n - 1) * ∑ i, ‖K i - K' i‖ := by
  classical
  have h0 : 0 ≤ ∑ i, ‖K i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hx : 0 ≤ x := h0.trans hK
  have hε : 0 ≤ ∑ i, ‖K i - K' i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h1 : ∀ i (p : Fin n → ι), ‖K i * ∏ j, K (p j) - K' i * ∏ j, K' (p j)‖ ≤
        ‖K i - K' i‖ * ∏ j, ‖K (p j)‖ + ‖K' i‖ * ‖∏ j, K (p j) - ∏ j, K' (p j)‖ := fun i p => by
      rw [← norm_prod, ← norm_mul, ← norm_mul]
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1; ring
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => h1 i p).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Fintype.sum_pow (fun i => ‖K i‖) n]
    have h2 : (∑ i, ‖K i‖) ^ n ≤ x ^ n := pow_le_pow_left₀ h0 hK n
    have h3 : x * (n * x ^ (n - 1)) = n * x ^ n := by
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    calc (∑ i, ‖K i - K' i‖) * (∑ i, ‖K i‖) ^ n +
          (∑ i, ‖K' i‖) * ∑ p : Fin n → ι, ‖∏ j, K (p j) - ∏ j, K' (p j)‖
        ≤ (∑ i, ‖K i - K' i‖) * x ^ n + x * (n * x ^ (n - 1) * ∑ i, ‖K i - K' i‖) := by gcongr
      _ = (∑ i, ‖K i - K' i‖) * x ^ n + x * (n * x ^ (n - 1)) * ∑ i, ‖K i - K' i‖ := by ring
      _ = ((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1) * ∑ i, ‖K i - K' i‖ := by
        rw [h3, Nat.add_sub_cancel]; push_cast; ring

/-- The whole series is bounded by `exp x`, and it is Lipschitz with constant `exp x`. -/
lemma taylor_series_lipschitz {K K' : ι → ℂ} {c : (n : ℕ) → (Fin n → ι) → ℂ}
    (hc : ∀ n p, ‖c n p‖ ≤ 1) {x : ℝ} (hK : ∑ i, ‖K i‖ ≤ x) (hK' : ∑ i, ‖K' i‖ ≤ x) :
    ‖∑' n, taylorTerm K c n - ∑' n, taylorTerm K' c n‖ ≤ Real.exp x * ∑ i, ‖K i - K' i‖ := by
  have hs : ∀ L : ι → ℂ, Summable (taylorTerm L c) := fun L =>
    (summable_nat_add_iff 1).mp (taylor_series_bound L c hc).1
  rw [← (hs K).tsum_sub (hs K')]
  have hb : ∀ n, ‖taylorTerm K c n - taylorTerm K' c n‖ ≤
      n * x ^ (n - 1) / n.factorial * ∑ i, ‖K i - K' i‖ := by
    intro n
    rw [taylorTerm, taylorTerm, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_natCast, div_mul_eq_mul_div, div_eq_inv_mul]
    gcongr
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans
      (sum_norm_prod_sub_le K K' hK hK' n))
    rw [← sub_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hc n p)
  have he : HasSum (fun n : ℕ => (n : ℝ) * x ^ (n - 1) / n.factorial) (Real.exp x) := by
    have h : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial x).hasSum
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    refine h.congr_fun fun n => ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
  exact tsum_of_norm_bounded (he.mul_right _) hb

/-- Quotient step: numerators and denominators near a common point `≈ 1`. -/
lemma ratio_lipschitz {a a' b b' : ℂ} {e ε : ℝ} (he : e ≤ 17 / 15) (hε : 0 ≤ ε)
    (ha : ‖a - a'‖ ≤ e * ε) (hb : ‖b - b'‖ ≤ e * ε) (ha' : ‖a'‖ ≤ e)
    (h1 : ‖b - 1‖ ≤ e - 1) (h1' : ‖b' - 1‖ ≤ e - 1) :
    b ≠ 0 ∧ b' ≠ 0 ∧ ‖a / b - a' / b'‖ ≤ 4 * ε := by
  have low : ∀ y : ℂ, ‖y - 1‖ ≤ e - 1 → 13 / 15 ≤ ‖y‖ := fun y hy => by
    have h := norm_sub_norm_le 1 y
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hb1 := low b h1
  have hb2 := low b' h1'
  have hb0 : b ≠ 0 := norm_pos_iff.mp (by linarith)
  have hb0' : b' ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hb0, hb0', ?_⟩
  have hq : ‖a' / b'‖ ≤ 17 / 13 := by
    rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  have hd : a / b - a' / b' = ((a - a') - a' / b' * (b - b')) / b := by
    field_simp; ring
  rw [hd, norm_div, div_le_iff₀ (by linarith)]
  have h2 : ‖a' / b' * (b - b')‖ ≤ 17 / 13 * (17 / 15 * ε) := by
    rw [norm_mul]
    exact mul_le_mul hq (hb.trans (by gcongr)) (norm_nonneg _) (by norm_num)
  have h3 : ‖a - a'‖ ≤ 17 / 15 * ε := ha.trans (by gcongr)
  have h4 := norm_sub_le (a - a') (a' / b' * (b - b'))
  nlinarith

/-- **Stability near the atomic limit.** Expand numerator and denominator around the impurity without
    a bath, whose correlators are bounded by one. Two kernels of norm at most `1/8`, physical or not,
    then give correlators that differ by at most `4 ‖K - K'‖_ℓ¹`. -/
theorem ball_stability {K K' : ι → ℂ} {cN cD : (n : ℕ) → (Fin n → ι) → ℂ}
    (hcN : ∀ n p, ‖cN n p‖ ≤ 1) (hcD : ∀ n p, ‖cD n p‖ ≤ 1) (hD0 : ∀ p, cD 0 p = 1)
    {Z : ℝ} (hZ : 0 < Z) {N D N' D' : ℂ}
    (hN : N = Z * ∑' n, taylorTerm K cN n) (hD : D = Z * ∑' n, taylorTerm K cD n)
    (hN' : N' = Z * ∑' n, taylorTerm K' cN n) (hD' : D' = Z * ∑' n, taylorTerm K' cD n)
    (hK : ∑ i, ‖K i‖ ≤ 1 / 8) (hK' : ∑ i, ‖K' i‖ ≤ 1 / 8) :
    D ≠ 0 ∧ D' ≠ 0 ∧ ‖N / D - N' / D'‖ ≤ 4 * ∑ i, ‖K i - K' i‖ := by
  have hZ0 : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have he : Real.exp (1 / 8) ≤ 17 / 15 := by
    have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hε : 0 ≤ ∑ i, ‖K i - K' i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hone : ∀ L : ι → ℂ, ∑ i, ‖L i‖ ≤ 1 / 8 →
      ‖∑' n, taylorTerm L cD n - 1‖ ≤ Real.exp (1 / 8) - 1 := by
    intro L hL
    obtain ⟨hs, hb⟩ := taylor_series_bound L cD hcD
    rw [((summable_nat_add_iff 1).mp hs).tsum_eq_zero_add]
    have h0 : taylorTerm L cD 0 = 1 := by simp [taylorTerm, hD0]
    rw [h0, add_sub_cancel_left]
    exact hb.trans (by gcongr)
  have htop : ‖∑' n, taylorTerm K' cN n‖ ≤ Real.exp (1 / 8) := by
    obtain ⟨hs, hb⟩ := taylor_series_bound K' cN hcN
    rw [((summable_nat_add_iff 1).mp hs).tsum_eq_zero_add]
    have h0 := norm_taylorTerm_le K' cN hcN 0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
    have h1 := Real.exp_le_exp.mpr hK'
    linarith [norm_add_le (taylorTerm K' cN 0) (∑' n, taylorTerm K' cN (n + 1))]
  obtain ⟨h1, h2, h3⟩ := ratio_lipschitz he hε (taylor_series_lipschitz hcN hK hK')
    (taylor_series_lipschitz hcD hK hK') htop (hone K hK) (hone K' hK')
  subst hN hD hN' hD'
  refine ⟨mul_ne_zero hZ0 h1, mul_ne_zero hZ0 h2, ?_⟩
  rwa [mul_div_mul_left _ _ hZ0, mul_div_mul_left _ _ hZ0]

end Ball

/-! ### The iteration -/

section Iteration

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The self-consistency map `Δ ↦ t² G[Δ]`; `J` embeds bounded functions into integrable ones. -/
noncomputable def dmftMap (J : F →ₗ[ℝ] E) (t : ℝ) (G : E → F) (Δ : E) : E := t ^ 2 • J (G Δ)

/-- The factor `4 c t² L²`, for a contour of length `L`. -/
noncomputable def dmftRate (c t L : ℝ) : ℝ := 4 * c * t ^ 2 * L ^ 2

/-- Error after `r` steps: `q^r e₀ + t² L² η (1 + q + ⋯ + q^(r-1))`. -/
noncomputable def dmftError (c t L e₀ η : ℝ) (r : ℕ) : ℝ :=
  dmftRate c t L ^ r * e₀ + t ^ 2 * L ^ 2 * η * ∑ j ∈ Finset.range r, dmftRate c t L ^ j

variable {J : F →ₗ[ℝ] E} {t c L : ℝ} {G : E → F} (hJ : ∀ g, ‖J g‖ ≤ L ^ 2 * ‖g‖)

lemma dmftRate_nonneg (hc : 0 ≤ c) : 0 ≤ dmftRate c t L := by unfold dmftRate; positivity

include hJ in
lemma norm_step_le (g g' : F) : ‖t ^ 2 • J g - t ^ 2 • J g'‖ ≤ t ^ 2 * L ^ 2 * ‖g - g'‖ := by
  rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg t), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hJ _) (sq_nonneg t)

include hJ in
/-- Where the impurity correlators are Lipschitz with constant `4 c`, the map is Lipschitz with
    constant `4 c t² L²`. -/
theorem dmft_lipschitz {Δ Δ' : E} (h : ‖G Δ' - G Δ‖ ≤ 4 * c * ‖Δ' - Δ‖) :
    ‖dmftMap J t G Δ' - dmftMap J t G Δ‖ ≤ dmftRate c t L * ‖Δ' - Δ‖ := by
  refine (norm_step_le hJ _ _).trans ?_
  calc t ^ 2 * L ^ 2 * ‖G Δ' - G Δ‖ ≤ t ^ 2 * L ^ 2 * (4 * c * ‖Δ' - Δ‖) := by gcongr
    _ = _ := by rw [dmftRate]; ring

lemma dmftError_succ (e₀ η : ℝ) (r : ℕ) : dmftError c t L e₀ η (r + 1) =
    dmftRate c t L * dmftError c t L e₀ η r + t ^ 2 * L ^ 2 * η := by
  have h : ∑ j ∈ Finset.range (r + 1), dmftRate c t L ^ j =
      dmftRate c t L * ∑ j ∈ Finset.range r, dmftRate c t L ^ j + 1 := by
    rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
    simp only [pow_succ']
  rw [dmftError, dmftError, h, pow_succ']; ring

/-- The error bound is monotone in `r`, in one direction or the other. -/
lemma dmftError_le_max (hc : 0 ≤ c) (e₀ η : ℝ) {r n : ℕ} (hr : r ≤ n) :
    dmftError c t L e₀ η r ≤ max e₀ (dmftError c t L e₀ η n) := by
  have hq : 0 ≤ dmftRate c t L := dmftRate_nonneg hc
  have h0 : dmftError c t L e₀ η 0 = e₀ := by simp [dmftError]
  have hstep : ∀ k, dmftError c t L e₀ η (k + 1) - dmftError c t L e₀ η k =
      dmftRate c t L ^ k * (dmftError c t L e₀ η 1 - e₀) := by
    intro k
    induction k with
    | zero => rw [h0, pow_zero, one_mul]
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← ih]
      linear_combination dmftError_succ (c := c) (t := t) (L := L) e₀ η (k + 1) -
        dmftError_succ (c := c) (t := t) (L := L) e₀ η k
  rcases le_total e₀ (dmftError c t L e₀ η 1) with h | h
  · refine le_max_of_le_right (monotone_nat_of_le_succ (fun k => ?_) hr)
    have := hstep k
    have := mul_nonneg (pow_nonneg hq k) (sub_nonneg.mpr h)
    linarith
  · refine le_max_of_le_left (le_of_le_of_eq
      (antitone_nat_of_succ_le (fun k => ?_) (Nat.zero_le r)) h0)
    have := hstep k
    have := mul_nonneg (pow_nonneg hq k) (sub_nonneg.mpr h)
    linarith

include hJ in
/-- **Finite iterations.** `Phys` singles out the kernels of real baths. The stability bound is
    needed only between such a kernel and an arbitrary one, and only the exact iterates `Δ r` have to
    be physical. The guard bounds the error at the first step and at step `R - 1`. -/
theorem dmft_error_propagation {Phys : E → Prop} (hc : 0 ≤ c)
    (hstab : ∀ Δ, Phys Δ → ∀ Δ', c * ‖Δ' - Δ‖ ≤ 1 / 4 → ‖G Δ' - G Δ‖ ≤ 4 * c * ‖Δ' - Δ‖)
    {Δ Δt : ℕ → E} {Gt : ℕ → F} {R : ℕ} {η : ℝ} (hP : ∀ r ≤ R, Phys (Δ r))
    (hΔ : ∀ r < R, Δ (r + 1) = dmftMap J t G (Δ r))
    (hGt : ∀ r < R, ‖Gt r - G (Δt r)‖ ≤ η) (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • J (Gt r))
    (h0 : c * ‖Δt 0 - Δ 0‖ ≤ 1 / 4)
    (hR : c * dmftError c t L ‖Δt 0 - Δ 0‖ η (R - 1) ≤ 1 / 4) :
    (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ dmftError c t L ‖Δt 0 - Δ 0‖ η r) ∧
      (c * ‖Δt R - Δ R‖ ≤ 1 / 4 → ‖G (Δt R) - G (Δ R)‖ ≤ 4 * c * ‖Δt R - Δ R‖) := by
  refine ⟨fun r => ?_, hstab _ (hP R le_rfl) _⟩
  induction r with
  | zero => intro _; simp [dmftError]
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have hsmall : c * ‖Δt r - Δ r‖ ≤ 1 / 4 := by
      have h := ih.trans (dmftError_le_max (t := t) (L := L) hc ‖Δt 0 - Δ 0‖ η
        (show r ≤ R - 1 by omega))
      refine (mul_le_mul_of_nonneg_left h hc).trans ?_
      rcases max_choice ‖Δt 0 - Δ 0‖ (dmftError c t L ‖Δt 0 - Δ 0‖ η (R - 1)) with h | h <;>
        rw [h] <;> assumption
    have h1 := dmft_lipschitz (t := t) hJ (hstab _ (hP r (by omega)) _ hsmall)
    have h2 : ‖t ^ 2 • J (Gt r) - dmftMap J t G (Δt r)‖ ≤ t ^ 2 * L ^ 2 * η :=
      (norm_step_le hJ _ _).trans (mul_le_mul_of_nonneg_left (hGt r (by omega)) (by positivity))
    rw [hΔt r (by omega), hΔ r (by omega), dmftError_succ]
    have h3 := norm_add_le (t ^ 2 • J (Gt r) - dmftMap J t G (Δt r))
      (dmftMap J t G (Δt r) - dmftMap J t G (Δ r))
    rw [sub_add_sub_cancel] at h3
    have h4 := mul_le_mul_of_nonneg_left ih (dmftRate_nonneg (t := t) (L := L) hc)
    linarith

/-- If the map sends kernels of baths to kernels of baths, all exact iterates are such kernels. -/
lemma dmft_iterates_phys {Phys : E → Prop} (hΦ : ∀ Δ, Phys Δ → Phys (dmftMap J t G Δ))
    {Δ : ℕ → E} (h0 : Phys (Δ 0)) (hΔ : ∀ r, Δ (r + 1) = dmftMap J t G (Δ r)) (r : ℕ) :
    Phys (Δ r) := by
  induction r with
  | zero => exact h0
  | succ r ih => rw [hΔ]; exact hΦ _ ih

/-! ### The fixed point -/

variable (hc : 0 < c)
  (hG : ∀ Δ Δ', c * ‖Δ‖ ≤ 1 / 8 → c * ‖Δ'‖ ≤ 1 / 8 → ‖G Δ - G Δ'‖ ≤ 4 * c * ‖Δ - Δ'‖)
  (hG0 : ‖G 0‖ ≤ 1)

include hJ hc hG hG0 in
/-- One step from the ball `c ‖Δ‖ ≤ 1/8` with solver error `η` stays in the ball if
    `q (3 + 2 η) ≤ 1`. -/
lemma dmft_step_mem {η : ℝ} (hq : dmftRate c t L * (3 + 2 * η) ≤ 1) {Δ : E} (hΔ : c * ‖Δ‖ ≤ 1 / 8)
    {g : F} (hg : ‖g - G Δ‖ ≤ η) : c * ‖t ^ 2 • J g‖ ≤ 1 / 8 := by
  have h1 := hG Δ 0 hΔ (by simp)
  rw [sub_zero] at h1
  have h2 : ‖g‖ ≤ 3 / 2 + η := by
    have h3 := norm_add₃_le (a := g - G Δ) (b := G Δ - G 0) (c := G 0)
    rw [sub_add_sub_cancel, sub_add_cancel] at h3
    linarith
  have h4 := norm_step_le (t := t) hJ g 0
  rw [map_zero, smul_zero, sub_zero, sub_zero] at h4
  calc c * ‖t ^ 2 • J g‖ ≤ c * (t ^ 2 * L ^ 2 * (3 / 2 + η)) := by
        refine mul_le_mul_of_nonneg_left (h4.trans ?_) hc.le
        gcongr
    _ = dmftRate c t L * (3 + 2 * η) / 8 := by rw [dmftRate]; ring
    _ ≤ 1 / 8 := by linarith

include hJ hc hG hG0 in
/-- For `4 c t² L² ≤ 1/3` the map sends the ball `c ‖Δ‖ ≤ 1/8` into itself and is a contraction
    there. -/
theorem dmft_contraction (hq : dmftRate c t L ≤ 1 / 3) :
    (∀ Δ, c * ‖Δ‖ ≤ 1 / 8 → c * ‖dmftMap J t G Δ‖ ≤ 1 / 8) ∧
      ∀ Δ Δ', c * ‖Δ‖ ≤ 1 / 8 → c * ‖Δ'‖ ≤ 1 / 8 →
        ‖dmftMap J t G Δ - dmftMap J t G Δ'‖ ≤ dmftRate c t L * ‖Δ - Δ'‖ :=
  ⟨fun Δ hΔ => dmft_step_mem hJ hc hG hG0 (η := 0) (by linarith) hΔ (by simp),
    fun Δ Δ' h h' => dmft_lipschitz hJ (hG Δ Δ' h h')⟩

include hJ hc hG hG0 in
/-- **The fixed point.** For `4 c t² L² ≤ 1/3` the self-consistency equation has exactly one solution
    in the ball `c ‖Δ‖ ≤ 1/8`. -/
theorem dmft_fixed_point [CompleteSpace E] (hq : dmftRate c t L ≤ 1 / 3) :
    ∃! Δ, c * ‖Δ‖ ≤ 1 / 8 ∧ dmftMap J t G Δ = Δ := by
  obtain ⟨hmem, hlip⟩ := dmft_contraction hJ hc hG hG0 hq
  have hq0 : 0 ≤ dmftRate c t L := dmftRate_nonneg hc.le
  set s : Set E := {Δ | c * ‖Δ‖ ≤ 1 / 8} with hs
  have hsc : IsComplete s :=
    (isClosed_le (continuous_const.mul continuous_norm) continuous_const).isComplete
  have hmaps : Set.MapsTo (dmftMap J t G) s s := fun Δ h => hmem Δ h
  have hcon : ContractingWith (⟨dmftRate c t L, hq0⟩ : NNReal) (hmaps.restrict _ s s) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun Δ Δ' => ?_⟩
    · exact NNReal.coe_lt_coe.mp (show dmftRate c t L < ((1 : NNReal) : ℝ) by
        rw [NNReal.coe_one]; linarith)
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact hlip _ _ Δ.2 Δ'.2
  obtain ⟨Δ, h1, h2, -⟩ := hcon.exists_fixedPoint' hsc hmaps (x := 0) (by simp [hs])
    (edist_ne_top _ _)
  refine ⟨Δ, ⟨h1, h2⟩, fun Δ' ⟨h1', h2'⟩ => ?_⟩
  have h3 := hlip Δ' Δ h1' h1
  rw [h2', show dmftMap J t G Δ = Δ from h2] at h3
  have h4 : ‖Δ' - Δ‖ = 0 := by nlinarith [norm_nonneg (Δ' - Δ)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h4)

include hJ hc hG hG0 in
/-- **Approximate iteration from the atomic limit.** For `q = 4 c t² L² ≤ 1/4` and solver error
    `η ≤ min (1/2) ((1 - q) δ / (8 c t² L²))` all iterates stay in the ball, and after `R` steps the
    Green's function is `q^R/2 + δ/2` close to the one at the fixed point. -/
theorem dmft_approx_fixed_point (hq : dmftRate c t L ≤ 1 / 4) {δ η : ℝ} (hδ : 0 ≤ δ)
    (hη : η ≤ min (1 / 2) ((1 - dmftRate c t L) * δ / (8 * c * t ^ 2 * L ^ 2)))
    {Δs : E} (hs : c * ‖Δs‖ ≤ 1 / 8) (hfix : dmftMap J t G Δs = Δs)
    {Δt : ℕ → E} {Gt : ℕ → F} {R : ℕ} (h0 : Δt 0 = 0)
    (hGt : ∀ r < R, ‖Gt r - G (Δt r)‖ ≤ η) (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • J (Gt r)) :
    (∀ r ≤ R, c * ‖Δt r‖ ≤ 1 / 8) ∧
      ‖G (Δt R) - G Δs‖ ≤ dmftRate c t L ^ R / 2 + δ / 2 := by
  have hq0 : 0 ≤ dmftRate c t L := dmftRate_nonneg hc.le
  have hη1 : η ≤ 1 / 2 := hη.trans (min_le_left _ _)
  -- the solver error costs at most `(1 - q) δ / 8` per step
  have hη2 : c * (t ^ 2 * L ^ 2 * η) ≤ (1 - dmftRate c t L) * δ / 8 := by
    have h := hη.trans (min_le_right _ _)
    rcases (show 0 ≤ 8 * c * t ^ 2 * L ^ 2 by positivity).eq_or_lt with h8 | h8
    · have : c * (t ^ 2 * L ^ 2 * η) = 8 * c * t ^ 2 * L ^ 2 * η / 8 := by ring
      rw [this, ← h8, zero_mul, zero_div]
      have : 0 ≤ 1 - dmftRate c t L := by linarith
      positivity
    · rw [le_div_iff₀ h8] at h
      linarith
  have key : ∀ r ≤ R, c * ‖Δt r‖ ≤ 1 / 8 ∧
      c * ‖Δt r - Δs‖ ≤ dmftRate c t L ^ r / 8 + δ / 8 := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [h0, zero_sub, norm_neg, norm_zero, mul_zero, pow_zero]
      exact ⟨by norm_num, by linarith⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hg := hGt r (by omega)
      rw [hΔt r (by omega)]
      refine ⟨dmft_step_mem hJ hc hG hG0 (by nlinarith) h1 hg, ?_⟩
      have h3 := norm_add_le (t ^ 2 • J (Gt r) - dmftMap J t G (Δt r))
        (dmftMap J t G (Δt r) - dmftMap J t G Δs)
      rw [sub_add_sub_cancel, hfix] at h3
      have h4 := dmft_lipschitz (t := t) hJ (hG _ _ h1 hs)
      rw [hfix] at h4
      have h5 : ‖t ^ 2 • J (Gt r) - dmftMap J t G (Δt r)‖ ≤ t ^ 2 * L ^ 2 * η :=
        (norm_step_le hJ _ _).trans (mul_le_mul_of_nonneg_left hg (by positivity))
      have h6 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add h5 h4)) hc.le
      have h7 := mul_le_mul_of_nonneg_left h2 hq0
      rw [pow_succ' (dmftRate c t L)]
      linarith
  refine ⟨fun r hr => (key r hr).1, ?_⟩
  obtain ⟨h1, h2⟩ := key R le_rfl
  linarith [hG _ _ h1 hs]

/-- The number of steps in the theorem. -/
lemma pow_le_of_log_ratio {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 < δ) {R : ℕ}
    (hR : ⌈Real.log (1 / δ) / Real.log (1 / q)⌉₊ ≤ R) : q ^ R ≤ δ := by
  have hl : 0 < Real.log (1 / q) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hq0, hq1⟩)
  have h := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ) |>.mpr hR)
  rw [div_le_iff₀ hl, one_div, one_div, Real.log_inv, Real.log_inv] at h
  rw [← Real.log_le_log_iff (pow_pos hq0 R) hδ, Real.log_pow]
  linarith

include hJ hc hG hG0 in
/-- **Convergence.** After `R = ⌈log (1/δ) / log (1/q)⌉` steps the error is at most `δ`. -/
theorem dmft_converges (hq0 : 0 < dmftRate c t L) (hq : dmftRate c t L ≤ 1 / 4) {δ η : ℝ}
    (hδ : 0 < δ) (hη : η ≤ min (1 / 2) ((1 - dmftRate c t L) * δ / (8 * c * t ^ 2 * L ^ 2)))
    {Δs : E} (hs : c * ‖Δs‖ ≤ 1 / 8) (hfix : dmftMap J t G Δs = Δs)
    {Δt : ℕ → E} {Gt : ℕ → F} {R : ℕ}
    (hR : ⌈Real.log (1 / δ) / Real.log (1 / dmftRate c t L)⌉₊ ≤ R) (h0 : Δt 0 = 0)
    (hGt : ∀ r < R, ‖Gt r - G (Δt r)‖ ≤ η) (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • J (Gt r)) :
    ‖G (Δt R) - G Δs‖ ≤ δ := by
  have h1 := (dmft_approx_fixed_point hJ hc hG hG0 hq hδ.le hη hs hfix h0 hGt hΔt).2
  have h2 := pow_le_of_log_ratio hq0 (by linarith) hδ hR
  linarith

end Iteration

/-! ### Thermal Green's functions are bath kernels -/

section Lehmann

open Matrix ComplexConjugate
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Fermi function. -/
noncomputable def fermiOcc (β ω : ℝ) : ℝ := (1 + Real.exp (β * ω))⁻¹

lemma heat_spectral {H : Matrix n n ℂ} (hH : H.IsHermitian) : ∃ V : Matrix n n ℂ,
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ ∀ z : ℂ,
      heat H z = V * diagonal (fun i => Complex.exp (-z * hH.eigenvalues i)) * Vᴴ := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hV
  have h2 : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have h1 : Vᴴ * V = 1 := mul_eq_one_comm.mp h2
  refine ⟨V, h1, h2, fun z => ?_⟩
  have hinv : V⁻¹ = Vᴴ := Matrix.inv_eq_right_inv h2
  have hs : H = V * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Vᴴ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have he : z • -H = V * diagonal (fun i => -z * hH.eigenvalues i) * V⁻¹ := by
    have hd : (diagonal fun i => -z * (hH.eigenvalues i : ℂ)) =
        (-z) • diagonal fun i => (hH.eigenvalues i : ℂ) := by
      rw [← diagonal_smul]; rfl
    rw [hinv, hd, Matrix.mul_smul, Matrix.smul_mul, ← hs, smul_neg, neg_smul]
  rw [heat, he, Matrix.exp_conj _ _ ⟨⟨V, Vᴴ, h2, h1⟩, rfl⟩, Matrix.exp_diagonal, hinv]
  congr 3
  funext i
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- **Lehmann representation.** Correlators of two operators in the thermal state are those of free
    levels: for each pair `p` of eigenstates a level of energy `ω p` and weight `w p ≥ 0`. The
    amplitudes `a`, `b` of an operator and its adjoint are conjugate, and evolution in complex time
    multiplies them by exponentials. For a driven impurity the operators `A`, `B` are the Heisenberg
    operators, and the amplitudes are time-dependent couplings of the levels. -/
theorem lehmann [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    ∃ (ω w : n × n → ℝ) (a b : n × n → Matrix n n ℂ → ℂ), (∀ p, 0 ≤ w p) ∧
      (∀ A B, (heat H β * A * B).trace / (heat H β).trace =
        ∑ p, ((w p * (1 - fermiOcc β (ω p)) : ℝ) : ℂ) * (a p A * b p B)) ∧
      (∀ A B, (heat H β * B * A).trace / (heat H β).trace =
        ∑ p, ((w p * fermiOcc β (ω p) : ℝ) : ℂ) * (a p A * b p B)) ∧
      (∀ p A, b p Aᴴ = conj (a p A)) ∧
      (∀ p A (z : ℂ), a p (heat H (-z) * A * heat H z) = Complex.exp (-z * ω p) * a p A) ∧
      ∀ p B (z : ℂ), b p (heat H (-z) * B * heat H z) = Complex.exp (z * ω p) * b p B := by
  obtain ⟨V, h1, h2, hV⟩ := heat_spectral hH
  set E := hH.eigenvalues
  set e : n → ℝ := fun i => Real.exp (-β * E i) with he
  have hepos : ∀ i, 0 < e i := fun i => Real.exp_pos _
  set Z : ℝ := ∑ i, e i with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun i _ => hepos i) Finset.univ_nonempty
  have hZ0 : (Z : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
  have hcast : ∀ i, Complex.exp (-(β : ℂ) * E i) = (e i : ℂ) := fun i => by
    rw [he]; push_cast; rfl
  -- traces in the eigenbasis
  have htr : ∀ A B : Matrix n n ℂ, (heat H β * A * B).trace =
      ∑ i, ∑ j, (e i : ℂ) * ((Vᴴ * A * V) i j * (Vᴴ * B * V) j i) := by
    intro A B
    have h3 : (heat H β * A * B).trace =
        (diagonal (fun i => (e i : ℂ)) * ((Vᴴ * A * V) * (Vᴴ * B * V))).trace := by
      have h4 : (Vᴴ * A * V) * (Vᴴ * B * V) = Vᴴ * A * B * V := by
        rw [Matrix.mul_assoc (Vᴴ * A) V, ← Matrix.mul_assoc V, ← Matrix.mul_assoc V, h2,
          Matrix.one_mul, ← Matrix.mul_assoc]
      rw [h4, hV]
      simp only [hcast]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ V]
      simp only [Matrix.mul_assoc]
    rw [h3, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
  have hZtr : (heat H (β : ℂ)).trace = Z := by
    have := htr 1 1
    rw [Matrix.mul_one, Matrix.mul_one] at this
    rw [this, hZ]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_one, h1]
    simp [Matrix.one_apply]
  have hevol : ∀ (A : Matrix n n ℂ) (z : ℂ), Vᴴ * (heat H (-z) * A * heat H z) * V =
      diagonal (fun i => Complex.exp (z * E i)) * (Vᴴ * A * V) *
        diagonal (fun i => Complex.exp (-z * E i)) := by
    intro A z
    rw [hV, hV, neg_neg]
    calc _ = (Vᴴ * V) * diagonal (fun i => Complex.exp (z * E i)) * (Vᴴ * A * V) *
          diagonal (fun i => Complex.exp (-z * E i)) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  -- the weights
  have hf : ∀ i j, (e i + e j) / Z * fermiOcc β (E j - E i) = e j / Z := by
    intro i j
    have h5 : Real.exp (β * (E j - E i)) = e i / e j := by
      rw [he, ← Real.exp_sub]; congr 1; ring
    have := hepos i
    have := hepos j
    rw [fermiOcc, h5]
    field_simp
    ring
  refine ⟨fun p => E p.2 - E p.1, fun p => (e p.1 + e p.2) / Z, fun p A => (Vᴴ * A * V) p.1 p.2,
    fun p B => (Vᴴ * B * V) p.2 p.1, fun p => ?_, fun A B => ?_, fun A B => ?_, fun p A => ?_,
    fun p A z => ?_, fun p B z => ?_⟩
  · have := hepos p.1
    have := hepos p.2
    positivity
  · rw [htr, hZtr, Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h6 : (e i + e j) / Z * (1 - fermiOcc β (E j - E i)) = e i / Z := by
      rw [mul_sub, mul_one, hf]; ring
    rw [h6]; push_cast; ring
  · rw [htr, hZtr, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hf]
    push_cast; ring
  · have : Vᴴ * Aᴴ * V = (Vᴴ * A * V)ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp only [this, conjTranspose_apply]; rfl
  · simp only [hevol, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  · simp only [hevol, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- **The thermal Green's function of `d` is the hybridization function of a bath** with levels `ω p`
    and couplings of squared modulus `Γ p`: both orderings have the form of the free ones, with the
    Fermi function of the same temperature. The total weight is `⟨d d† + d† d⟩`. Times are complex:
    `d(z) = e^{zH} d e^{-zH}`. -/
theorem green_is_bath [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (d : Matrix n n ℂ) : ∃ ω Γ : n × n → ℝ, (∀ p, 0 ≤ Γ p) ∧
      ((∑ p, Γ p : ℝ) : ℂ) = (heat H β * (d * dᴴ + dᴴ * d)).trace / (heat H β).trace ∧
      ∀ z z' : ℂ,
        (heat H β * (heat H (-z) * d * heat H z) * (heat H (-z') * dᴴ * heat H z')).trace /
            (heat H β).trace =
          ∑ p, (Γ p : ℂ) * Complex.exp (-(z - z') * ω p) * (1 - fermiOcc β (ω p)) ∧
        (heat H β * (heat H (-z') * dᴴ * heat H z') * (heat H (-z) * d * heat H z)).trace /
            (heat H β).trace =
          ∑ p, (Γ p : ℂ) * Complex.exp (-(z - z') * ω p) * fermiOcc β (ω p) := by
  obtain ⟨ω, w, a, b, hw, hg, hl, hab, ha, hb⟩ := lehmann hH β
  have hsq : ∀ p, a p d * b p dᴴ = ((‖a p d‖ ^ 2 : ℝ) : ℂ) := fun p => by
    rw [hab, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hexp : ∀ p (z z' : ℂ), a p (heat H (-z) * d * heat H z) * b p (heat H (-z') * dᴴ * heat H z') =
      Complex.exp (-(z - z') * ω p) * ((‖a p d‖ ^ 2 : ℝ) : ℂ) := fun p z z' => by
    rw [ha, hb, ← hsq, show -(z - z') * (ω p : ℂ) = -z * ω p + z' * ω p by ring, Complex.exp_add]
    ring
  refine ⟨ω, fun p => w p * ‖a p d‖ ^ 2, fun p => mul_nonneg (hw p) (sq_nonneg _), ?_,
    fun z z' => ⟨?_, ?_⟩⟩
  · rw [Matrix.mul_add, trace_add, add_div, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, hl,
      ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsq]; push_cast; ring
  · rw [hg]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hexp]; push_cast; ring
  · rw [hl]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hexp]; push_cast; ring

end Lehmann

/-! ### The iteration on a time-sliced contour -/

section Sliced

open Matrix
open scoped Matrix.Norms.L2Operator

universe u v

/-- An impurity on a time-sliced contour: its Hamiltonian, the contour, the operators `d†`, `d` at
    the slices `a : P`, and the external operators `X (a, b)`, for example `d(a) d†(b)`. With the
    bath included in `H` this is the full system. -/
structure Sliced (n : Type u) (P : Type v) [Fintype n] [DecidableEq n] where
  H : Matrix n n ℂ
  β : ℝ
  l : List (ℝ × Matrix n n ℂ)
  dag : P → Insertion l.length n
  ann : P → Insertion l.length n
  X : P × P → List (Insertion l.length n)
  herm : H.IsHermitian
  contour : IsContour H β l
  dag_le : ∀ a, ‖(dag a).op‖ ≤ 1
  ann_le : ∀ a, ‖(ann a).op‖ ≤ 1
  X_le : ∀ q, ∀ x ∈ X q, ‖x.op‖ ≤ 1

namespace Sliced

variable {n : Type u} [Fintype n] [DecidableEq n] {P : Type v} [Fintype P] (S : Sliced n P)

/-- Trace of `X q` with the retarded interaction `K`. -/
noncomputable def num (K : P × P → ℂ) (q : P × P) : ℂ := perturbed S.H S.l S.dag S.ann K (S.X q)

/-- Partition function with the retarded interaction `K`. -/
noncomputable def den (K : P × P → ℂ) : ℂ := perturbed S.H S.l S.dag S.ann K []

/-- `K` is the kernel of a real bath: a full system `S'` (impurity and bath) with a Hermitian
    Hamiltonian produces the traces of the impurity at `K` and at all kernels around it, up to the
    partition function `z` of the bath. -/
def IsBathKernel (K : P × P → ℂ) : Prop :=
  ∃ (N : Type u) (_ : Fintype N) (_ : DecidableEq N) (_ : Nonempty N) (S' : Sliced N P) (z : ℂ),
    z ≠ 0 ∧ ∀ δK, S.den (K + δK) = z * S'.den δK ∧ ∀ q, S.num (K + δK) q = z * S'.num δK q

/-- No bath. -/
lemma isBathKernel_zero [Nonempty n] : S.IsBathKernel 0 :=
  ⟨n, _, _, ‹_›, S, 1, one_ne_zero, fun δK => by simp⟩

lemma perturbed_zero (Y : List (Insertion S.l.length n)) :
    perturbed S.H S.l S.dag S.ann 0 Y = ordered S.H S.l Y := by
  rw [perturbed, tsum_eq_single 0]
  · simp [taylorTerm, bilinears]
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [taylorTerm]

/-- Around the kernel of a real bath the correlators are Lipschitz with constant `4`. -/
theorem stability_of_bath {K : P × P → ℂ} (hK : S.IsBathKernel K) (K' : P × P → ℂ)
    (h : ∑ q, ‖K' q - K q‖ ≤ 1 / 4) (q : P × P) :
    ‖S.num K' q / S.den K' - S.num K q / S.den K‖ ≤ 4 * ∑ q, ‖K' q - K q‖ := by
  obtain ⟨N, _, _, _, S', z, hz, hS⟩ := hK
  have h1 := (thermal_contour_stability S'.herm S'.contour S'.dag S'.ann S'.dag_le S'.ann_le (S'.X q)
    (S'.X_le q) (K' - K) h).2
  have e1 := hS (K' - K)
  have e0 := hS 0
  rw [add_sub_cancel] at e1
  rw [add_zero] at e0
  rw [e1.1, e1.2, e0.1, e0.2, mul_div_mul_left _ _ hz, mul_div_mul_left _ _ hz, num, num, den, den,
    perturbed_zero, perturbed_zero]
  exact h1

/-- The expansion around the impurity without a bath. -/
lemma atomic [Nonempty n] : ∃ Z : ℝ, 0 < Z ∧ ordered S.H S.l [] = Z ∧
    ∀ Y : List (Insertion S.l.length n), (∀ x ∈ Y, ‖x.op‖ ≤ 1) →
      (∀ k (p : Fin k → P × P), ‖ordered S.H S.l (Y ++ bilinears S.dag S.ann p) / (Z : ℂ)‖ ≤ 1) ∧
      ∀ K, perturbed S.H S.l S.dag S.ann K Y = Z * ∑' k,
        taylorTerm K (fun _ p => ordered S.H S.l (Y ++ bilinears S.dag S.ann p) / (Z : ℂ)) k := by
  have hβ : 0 ≤ S.β := by
    rw [← S.contour.length]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (S.contour.slice p hp).1
  obtain ⟨hZ, hZr⟩ := partition_pos S.herm hβ
  have hZ0 : ((heat S.H (S.β : ℂ)).trace.re : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  refine ⟨_, hZ, by rw [ordered_nil S.contour, ← hZr], fun Y hY => ⟨fun k p => ?_, fun K => ?_⟩⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_one hZ]
    refine norm_ordered_le S.herm S.contour fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact hY x hx
    · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hx
      rcases List.mem_cons.mp hq with rfl | hq
      · exact S.dag_le _
      · rw [List.mem_singleton.mp hq]; exact S.ann_le _
  · rw [perturbed, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [taylorTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    field_simp

/-- Two kernels of norm at most `1/8`, physical or not. -/
theorem stability_of_small [Nonempty n] {K K' : P × P → ℂ} (hK : ∑ q, ‖K q‖ ≤ 1 / 8)
    (hK' : ∑ q, ‖K' q‖ ≤ 1 / 8) : S.den K ≠ 0 ∧ S.den K' ≠ 0 ∧ ∀ q,
      ‖S.num K q / S.den K - S.num K' q / S.den K'‖ ≤ 4 * ∑ q, ‖K q - K' q‖ := by
  obtain ⟨Z, hZ, hnil, hY⟩ := S.atomic
  have hZ0 : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  obtain ⟨hD, eD⟩ := hY [] (by simp)
  have key := fun q => ball_stability (hY (S.X q) (S.X_le q)).1 hD
    (fun p => by simpa [bilinears, hnil] using div_self hZ0) hZ ((hY (S.X q) (S.X_le q)).2 K) (eD K)
    ((hY (S.X q) (S.X_le q)).2 K') (eD K') hK hK'
  have h0 := ball_stability hD hD (fun p => by simpa [bilinears, hnil] using div_self hZ0) hZ (eD K)
    (eD K) (eD K') (eD K') hK hK'
  exact ⟨h0.1, h0.2.1, fun q => (key q).2.2⟩

/-- The Green's function at the hybridization `Δ`, given by its integrals over pairs of cells; `κ`
    collects the couplings and the directions of the contour. -/
noncomputable def green (κ : P × P → ℂ) (Δ : PiLp 1 fun _ : P × P => ℂ) : P × P → ℂ := fun q =>
  S.num (fun q => κ q * Δ q) q / S.den fun q => κ q * Δ q

/-- Integration of a function over pairs of cells of lengths `w`. -/
noncomputable def cells (w : P → ℝ) : (P × P → ℂ) →ₗ[ℝ] PiLp 1 fun _ : P × P => ℂ where
  toFun g := WithLp.toLp 1 fun q => ((w q.1 * w q.2 : ℝ) : ℂ) * g q
  map_add' g g' := by ext q; simp [mul_add]
  map_smul' r g := by ext q; simp; ring

lemma norm_cells_le {w : P → ℝ} (hw : ∀ a, 0 ≤ w a) (g : P × P → ℂ) :
    ‖cells w g‖ ≤ (∑ a, w a) ^ 2 * ‖g‖ := by
  rw [PiLp.norm_eq_of_L1, sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  show ‖((w q.1 * w q.2 : ℝ) : ℂ) * g q‖ ≤ _
  have h := mul_nonneg (hw q.1) (hw q.2)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm g q) h

variable {κ : P × P → ℂ} {c : ℝ} (hκ : ∀ q, ‖κ q‖ ≤ c)
include hκ

lemma norm_kernel_sub_le (Δ Δ' : PiLp 1 fun _ : P × P => ℂ) :
    ∑ q, ‖κ q * Δ q - κ q * Δ' q‖ ≤ c * ‖Δ - Δ'‖ := by
  rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hκ q) (norm_nonneg _)

lemma norm_kernel_le (Δ : PiLp 1 fun _ : P × P => ℂ) : ∑ q, ‖κ q * Δ q‖ ≤ c * ‖Δ‖ := by
  simpa using norm_kernel_sub_le hκ Δ 0

/-- The hypothesis of `dmft_error_propagation` holds. -/
lemma green_phys (hc : 0 ≤ c) (Δ : PiLp 1 fun _ : P × P => ℂ)
    (hΔ : S.IsBathKernel fun q => κ q * Δ q) (Δ' : PiLp 1 fun _ : P × P => ℂ)
    (h : c * ‖Δ' - Δ‖ ≤ 1 / 4) : ‖S.green κ Δ' - S.green κ Δ‖ ≤ 4 * c * ‖Δ' - Δ‖ := by
  have h1 := norm_kernel_sub_le hκ Δ' Δ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q => ?_
  refine (S.stability_of_bath hΔ _ (h1.trans h) q).trans ?_
  rw [mul_assoc]; linarith

/-- The hypotheses of `dmft_fixed_point` hold. -/
lemma green_small [Nonempty n] (hc : 0 ≤ c) (Δ Δ' : PiLp 1 fun _ : P × P => ℂ)
    (h : c * ‖Δ‖ ≤ 1 / 8) (h' : c * ‖Δ'‖ ≤ 1 / 8) :
    ‖S.green κ Δ - S.green κ Δ'‖ ≤ 4 * c * ‖Δ - Δ'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q => ?_
  refine ((S.stability_of_small ((norm_kernel_le hκ Δ).trans h)
    ((norm_kernel_le hκ Δ').trans h')).2.2 q).trans ?_
  have := norm_kernel_sub_le hκ Δ Δ'
  rw [mul_assoc]; linarith

omit hκ in
lemma norm_green_zero_le [Nonempty n] : ‖S.green κ 0‖ ≤ 1 := by
  obtain ⟨Z, hZ, hnil, hY⟩ := S.atomic
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q => ?_
  have h := (hY (S.X q) (S.X_le q)).1 0 Fin.elim0
  have e : (fun q => κ q * (0 : PiLp 1 fun _ : P × P => ℂ) q) = 0 := by ext; simp
  rw [green, e, num, den, perturbed_zero, perturbed_zero, hnil]
  simpa [bilinears] using h

/-- **Finite iterations on a time-sliced contour.** The solver may return any function within `η` of
    the exact correlator. That the exact iterates are kernels of real baths is an assumption here:
    `green_is_bath` gives their form in continuous time, before slicing. -/
theorem dmft_finite (hc : 0 ≤ c) {w : P → ℝ} (hw : ∀ a, 0 ≤ w a) {t η : ℝ} {R : ℕ}
    {Δ Δt : ℕ → PiLp 1 fun _ : P × P => ℂ} {Gt : ℕ → P × P → ℂ}
    (hP : ∀ r ≤ R, S.IsBathKernel fun q => κ q * Δ r q)
    (hΔ : ∀ r < R, Δ (r + 1) = dmftMap (cells w) t (S.green κ) (Δ r))
    (hGt : ∀ r < R, ‖Gt r - S.green κ (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • cells w (Gt r)) (h0 : c * ‖Δt 0 - Δ 0‖ ≤ 1 / 4)
    (hR : c * dmftError c t (∑ a, w a) ‖Δt 0 - Δ 0‖ η (R - 1) ≤ 1 / 4) :
    (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ dmftError c t (∑ a, w a) ‖Δt 0 - Δ 0‖ η r) ∧
      (c * ‖Δt R - Δ R‖ ≤ 1 / 4 →
        ‖S.green κ (Δt R) - S.green κ (Δ R)‖ ≤ 4 * c * ‖Δt R - Δ R‖) :=
  dmft_error_propagation (Phys := fun Δ => S.IsBathKernel fun q => κ q * Δ q) (norm_cells_le hw) hc
    (S.green_phys hκ hc) hP hΔ hGt hΔt h0 hR

/-- **The fixed point on a time-sliced contour**, with no assumption on the functional. -/
theorem dmft_fixed [Nonempty n] (hc : 0 < c) {w : P → ℝ} (hw : ∀ a, 0 ≤ w a) {t : ℝ}
    (hq : dmftRate c t (∑ a, w a) ≤ 1 / 3) :
    ∃! Δ : PiLp 1 fun _ : P × P => ℂ, c * ‖Δ‖ ≤ 1 / 8 ∧ dmftMap (cells w) t (S.green κ) Δ = Δ :=
  dmft_fixed_point (norm_cells_le hw) hc (S.green_small hκ hc.le) S.norm_green_zero_le hq

/-- **Convergence on a time-sliced contour.** Starting without a bath, `R = ⌈log (1/δ) / log (1/q)⌉`
    solver calls of accuracy `η` give the Green's function at the fixed point to error `δ`. -/
theorem dmft_limit [Nonempty n] (hc : 0 < c) {w : P → ℝ} (hw : ∀ a, 0 ≤ w a) {t : ℝ}
    (hq0 : 0 < dmftRate c t (∑ a, w a)) (hq : dmftRate c t (∑ a, w a) ≤ 1 / 4) {δ η : ℝ} (hδ : 0 < δ)
    (hη : η ≤ min (1 / 2)
      ((1 - dmftRate c t (∑ a, w a)) * δ / (8 * c * t ^ 2 * (∑ a, w a) ^ 2)))
    {Δs : PiLp 1 fun _ : P × P => ℂ} (hs : c * ‖Δs‖ ≤ 1 / 8)
    (hfix : dmftMap (cells w) t (S.green κ) Δs = Δs)
    {Δt : ℕ → PiLp 1 fun _ : P × P => ℂ} {Gt : ℕ → P × P → ℂ} {R : ℕ}
    (hR : ⌈Real.log (1 / δ) / Real.log (1 / dmftRate c t (∑ a, w a))⌉₊ ≤ R) (h0 : Δt 0 = 0)
    (hGt : ∀ r < R, ‖Gt r - S.green κ (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • cells w (Gt r)) :
    ‖S.green κ (Δt R) - S.green κ Δs‖ ≤ δ :=
  dmft_converges (norm_cells_le hw) hc (S.green_small hκ hc.le) S.norm_green_zero_le hq0 hq hδ hη hs
    hfix hR h0 hGt hΔt

end Sliced

end Sliced

end ImpurityComplexity
