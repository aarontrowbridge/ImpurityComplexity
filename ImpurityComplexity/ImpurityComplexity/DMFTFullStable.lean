import ImpurityComplexity.DMFTFullSpace

/-!
# Impurity functionals on `L¹(C × C)` and their stability

An `ImpFun` is a pair `N_K[q]`, `Z_K` of functionals of an arbitrary integrable kernel `K` that is
entire around the atomic limit `K = 0`; `ImpFun.green` is the Green's function `N_K / Z_K` as a
map from `L¹(C × C)` to bounded functions. A kernel is `Dominated` if `Z_K > 0` bounds all
coefficients of the expansion around it, as for the kernel of a bath. Around dominated kernels the
Green's function is Lipschitz with constant `4 c` on the ball `c ‖Δ' - Δ‖₁ ≤ 1/4`
(`green_stability`), and the dominated kernels are closed in `L¹(C × C)` (`isClosed_dominated`), so
this covers limits of baths with the same guard. Two kernels in the ball `c ‖Δ‖₁ ≤ 1/8` are compared
with the same constant whether or not they belong to baths (`green_ball`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal

variable {Cl : Closed}

/-- An impurity functional: numerators `N_K[q]` for the two external operators at the pair of points
    `q`, and the partition function `Z_K`, for every integrable kernel `K`. At `K = 0` they are
    bounded by `Z₀ = Z_{K=0}`, and they are Lipschitz in `c ‖K‖₁` with the constants of the
    exponential series. The number `c` is the bound `‖λ‖ ‖λ̄‖` of the couplings. -/
structure ImpFun (Cl : Closed) where
  c : ℝ
  c_pos : 0 < c
  num : (ℝ × ℝ → ℂ) → CT Cl × CT Cl → ℂ
  den : (ℝ × ℝ → ℂ) → ℂ
  Z₀ : ℝ
  Z₀_pos : 0 < Z₀
  den_zero : den 0 = Z₀
  num_zero : ∀ q, ‖num 0 q‖ ≤ Z₀
  num_meas : ∀ K, Measurable K → Integrable K (cm2 Cl) → Measurable (num K)
  num_congr : ∀ K K', K =ᵐ[cm2 Cl] K' → num K = num K'
  den_congr : ∀ K K', K =ᵐ[cm2 Cl] K' → den K = den K'
  num_lip : ∀ K K', Integrable K (cm2 Cl) → Integrable K' (cm2 Cl) → ∀ q,
    ‖num K' q - num K q‖ ≤
      Z₀ * Real.exp (c * knorm (cm Cl) K) * (Real.exp (c * knorm (cm Cl) (K' - K)) - 1)
  den_lip : ∀ K K', Integrable K (cm2 Cl) → Integrable K' (cm2 Cl) →
    ‖den K' - den K‖ ≤
      Z₀ * Real.exp (c * knorm (cm Cl) K) * (Real.exp (c * knorm (cm Cl) (K' - K)) - 1)

namespace ImpFun

variable (F : ImpFun Cl)

lemma knorm_zero : knorm (cm Cl) 0 = 0 := by simp [knorm]

lemma norm_num_le {K : ℝ × ℝ → ℂ} (hK : Integrable K (cm2 Cl)) (q : CT Cl × CT Cl) :
    ‖F.num K q‖ ≤ F.Z₀ * Real.exp (F.c * knorm (cm Cl) K) := by
  have h := F.num_lip 0 K (integrable_zero _ _ _) hK q
  rw [knorm_zero, mul_zero, Real.exp_zero, mul_one, sub_zero] at h
  have h1 := norm_sub_norm_le (F.num K q) (F.num 0 q)
  linarith [F.num_zero q]

/-! ### The Green's function -/

/-- **The Green's function** `G[Δ](z, z') = N_K / Z_K` of the impurity functional, with the
    weighted kernel `K` of `Δ ∈ L¹(C × C)`, as a bounded measurable function on `C × C`. -/
def green (Δ : L1C Cl) : BM (CT Cl) :=
  let g : CT Cl × CT Cl → ℂ := fun q => F.num (ker Cl Δ) q / F.den (ker Cl Δ)
  have hmeas : Measurable g :=
    (F.num_meas _ (measurable_kerL Cl Δ) (integrable_kerL Cl Δ)).div measurable_const
  have hbdd : Memℓp g ∞ := by
    refine memℓp_infty ⟨F.Z₀ * Real.exp (F.c * knorm (cm Cl) (ker Cl Δ)) / ‖F.den (ker Cl Δ)‖, ?_⟩
    rintro _ ⟨q, rfl⟩
    simp only [g, norm_div]
    exact div_le_div_of_nonneg_right (F.norm_num_le (integrable_kerL Cl Δ) q) (norm_nonneg _)
  ⟨⟨g, hbdd⟩, hmeas⟩

lemma green_apply (Δ : L1C Cl) (q : CT Cl × CT Cl) :
    (F.green Δ).1 q = F.num (ker Cl Δ) q / F.den (ker Cl Δ) := rfl

/-! ### Dominated kernels -/

/-- The kernel `K` is dominated: `Z_K > 0`, and `Z_K` bounds the numerators and the coefficients of
    the expansions of `N` and `Z` around `K`. -/
def Dominated (K : ℝ × ℝ → ℂ) : Prop :=
  ∃ Z : ℝ, 0 < Z ∧ F.den K = Z ∧ (∀ q, ‖F.num K q‖ ≤ Z) ∧
    ∀ K', Integrable K' (cm2 Cl) →
      (∀ q, ‖F.num K' q - F.num K q‖ ≤ Z * (Real.exp (F.c * knorm (cm Cl) (K' - K)) - 1)) ∧
      ‖F.den K' - F.den K‖ ≤ Z * (Real.exp (F.c * knorm (cm Cl) (K' - K)) - 1)

lemma cknorm_nonneg (K : ℝ × ℝ → ℂ) : 0 ≤ F.c * knorm (cm Cl) K :=
  mul_nonneg F.c_pos.le (knorm_nonneg _ _)

/-- **Contour stability around a dominated kernel.** -/
lemma Dominated.stability {K K' : ℝ × ℝ → ℂ} (h : F.Dominated K) (hK' : Integrable K' (cm2 Cl))
    (hε : F.c * knorm (cm Cl) (K' - K) ≤ 1 / 4) :
    F.den K' ≠ 0 ∧ ∀ q, ‖F.num K' q / F.den K' - F.num K q / F.den K‖ ≤
      4 * (F.c * knorm (cm Cl) (K' - K)) := by
  obtain ⟨Z, hZ, hden, hnum, hs⟩ := h
  obtain ⟨h1, h2⟩ := hs K' hK'
  have hZn : ‖(Z : ℂ)‖ = Z := by simp [abs_of_pos hZ]
  rw [hden] at h2 ⊢
  have key : ∀ q, F.den K' ≠ 0 ∧ ‖F.num K' q / F.den K' - F.num K q / (Z : ℂ)‖ ≤
      4 * (F.c * knorm (cm Cl) (K' - K)) := fun q =>
    ratio_stability hZ (F.cknorm_nonneg _) hε
      (by rw [norm_div, hZn, div_le_one hZ]; exact hnum q)
      (by rw [div_le_iff₀ hZ, mul_comm]; exact h1 q)
      (by rw [div_le_iff₀ hZ, mul_comm]; exact h2)
  let q₀ : CT Cl := ⟨Cl.a, le_rfl, Cl.hab.le⟩
  exact ⟨(key (q₀, q₀)).1, fun q => (key q).2⟩

/-- The atomic limit is dominated. -/
lemma dominated_zero : F.Dominated 0 := by
  refine ⟨F.Z₀, F.Z₀_pos, F.den_zero, F.num_zero, fun K' hK' => ⟨fun q => ?_, ?_⟩⟩
  · have h := F.num_lip 0 K' (integrable_zero _ _ _) hK' q
    rwa [knorm_zero, mul_zero, Real.exp_zero, mul_one] at h
  · have h := F.den_lip 0 K' (integrable_zero _ _ _) hK'
    rwa [knorm_zero, mul_zero, Real.exp_zero, mul_one] at h

lemma Dominated.congr {K K' : ℝ × ℝ → ℂ} (h : F.Dominated K) (he : K =ᵐ[cm2 Cl] K') :
    F.Dominated K' := by
  obtain ⟨Z, hZ, hden, hnum, hs⟩ := h
  refine ⟨Z, hZ, by rw [← F.den_congr _ _ he, hden], fun q => ?_, fun K'' hK'' => ?_⟩
  · rw [← F.num_congr _ _ he]; exact hnum q
  · have hk : knorm (cm Cl) (K'' - K') = knorm (cm Cl) (K'' - K) := by
      refine integral_congr_ae ?_
      filter_upwards [he] with q hq
      simp [hq]
    rw [hk, ← F.num_congr _ _ he, ← F.den_congr _ _ he]
    exact hs K'' hK''

lemma tendsto_bound (a b : ℝ) {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun j => a * Real.exp b * (Real.exp (F.c * x j) - 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun j => a * Real.exp b * (Real.exp (F.c * x j) - 1)) atTop
      (𝓝 (a * Real.exp b * (Real.exp (F.c * 0) - 1))) :=
    ((Real.continuous_exp.tendsto _).comp (hx.const_mul F.c)).sub_const 1 |>.const_mul _
  simpa using h

lemma tendsto_num {K : ℝ × ℝ → ℂ} {Ks : ℕ → ℝ × ℝ → ℂ} (hK : Integrable K (cm2 Cl))
    (hKs : ∀ j, Integrable (Ks j) (cm2 Cl))
    (h : Tendsto (fun j => knorm (cm Cl) (Ks j - K)) atTop (𝓝 0)) (q : CT Cl × CT Cl) :
    Tendsto (fun j => F.num (Ks j) q) atTop (𝓝 (F.num K q)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun j => F.num_lip K (Ks j) hK (hKs j) q) (F.tendsto_bound _ _ h))

lemma tendsto_den {K : ℝ × ℝ → ℂ} {Ks : ℕ → ℝ × ℝ → ℂ} (hK : Integrable K (cm2 Cl))
    (hKs : ∀ j, Integrable (Ks j) (cm2 Cl))
    (h : Tendsto (fun j => knorm (cm Cl) (Ks j - K)) atTop (𝓝 0)) :
    Tendsto (fun j => F.den (Ks j)) atTop (𝓝 (F.den K)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun j => F.den_lip K (Ks j) hK (hKs j)) (F.tendsto_bound _ _ h))

lemma knorm_sub_comm (K K' : ℝ × ℝ → ℂ) :
    knorm (cm Cl) (K - K') = knorm (cm Cl) (K' - K) := by
  unfold knorm; congr 1; funext q; exact norm_sub_rev _ _

lemma knorm_triangle {K K' K'' : ℝ × ℝ → ℂ} (hK : Integrable K (cm2 Cl))
    (hK' : Integrable K' (cm2 Cl)) (hK'' : Integrable K'' (cm2 Cl)) :
    knorm (cm Cl) (K - K'') ≤ knorm (cm Cl) (K - K') + knorm (cm Cl) (K' - K'') := by
  rw [knorm, knorm, knorm, ← integral_add (hK.sub hK').norm (hK'.sub hK'').norm]
  refine integral_mono (hK.sub hK'').norm ((hK.sub hK').norm.add (hK'.sub hK'').norm) fun q => ?_
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- **Limits of dominated kernels are dominated.** The bound by the partition function passes to
    the limit, and the partition function of the limit is positive because a kernel within `1/4` of
    a dominated one has a nonzero partition function. -/
theorem dominated_of_tendsto {K : ℝ × ℝ → ℂ} {Ks : ℕ → ℝ × ℝ → ℂ} (hK : Integrable K (cm2 Cl))
    (hKs : ∀ j, Integrable (Ks j) (cm2 Cl)) (hd : ∀ j, F.Dominated (Ks j))
    (h : Tendsto (fun j => knorm (cm Cl) (Ks j - K)) atTop (𝓝 0)) : F.Dominated K := by
  choose Z hZ hden hnum hs using hd
  have hD := F.tendsto_den hK hKs h
  have hne : F.den K ≠ 0 := by
    have h4 : 0 < 1 / 4 / F.c := div_pos (by norm_num) F.c_pos
    obtain ⟨j, hj⟩ := (h.eventually (gt_mem_nhds h4)).exists
    refine (Dominated.stability F ⟨Z j, hZ j, hden j, hnum j, hs j⟩ hK ?_).1
    rw [knorm_sub_comm]
    have := (lt_div_iff₀ F.c_pos).mp hj
    linarith
  simp only [hden] at hD
  have hZt : Tendsto Z atTop (𝓝 (F.den K).re) := (Complex.continuous_re.tendsto _).comp hD
  have hre : (F.den K).im = 0 := by
    have h1 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (F.den K).im) :=
      (Complex.continuous_im.tendsto _).comp hD
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hK0 : F.den K = ((F.den K).re : ℂ) := Complex.ext rfl (by simp [hre])
  have hpos : 0 < (F.den K).re := by
    refine lt_of_le_of_ne (ge_of_tendsto' hZt fun j => (hZ j).le) fun h0 => hne ?_
    rw [hK0, ← h0, Complex.ofReal_zero]
  refine ⟨(F.den K).re, hpos, hK0, fun q => ?_, fun K' hK' => ?_⟩
  · exact le_of_tendsto_of_tendsto' (F.tendsto_num hK hKs h q).norm hZt fun j => hnum j q
  · have hk : Tendsto (fun j => knorm (cm Cl) (K' - Ks j)) atTop (𝓝 (knorm (cm Cl) (K' - K))) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun j => ?_) h)
      rw [Real.dist_eq, abs_le]
      have h1 := knorm_triangle hK' (hKs j) hK
      have h2 := knorm_triangle hK' hK (hKs j)
      rw [knorm_sub_comm K (Ks j)] at h2
      constructor <;> linarith
    have hb : Tendsto (fun j => Z j * (Real.exp (F.c * knorm (cm Cl) (K' - Ks j)) - 1)) atTop
        (𝓝 ((F.den K).re * (Real.exp (F.c * knorm (cm Cl) (K' - K)) - 1))) :=
      hZt.mul (((Real.continuous_exp.tendsto _).comp (hk.const_mul F.c)).sub_const 1)
    refine ⟨fun q => ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (F.tendsto_num hK hKs h q)).norm hb
        fun j => (hs j K' hK').1 q
    · exact le_of_tendsto_of_tendsto'
        (tendsto_const_nhds.sub (F.tendsto_den hK hKs h)).norm hb fun j => (hs j K' hK').2

/-- **The dominated elements of `L¹(C × C)` form a closed set.** -/
theorem isClosed_dominated : IsClosed {Δ : L1C Cl | F.Dominated (ker Cl Δ)} := by
  refine IsSeqClosed.isClosed fun Δs Δ hd h => ?_
  refine F.dominated_of_tendsto (integrable_kerL Cl Δ) (fun j => integrable_kerL Cl (Δs j)) hd ?_
  simp only [knorm_ker_sub]
  exact tendsto_iff_norm_sub_tendsto_zero.mp h

/-- **Contour stability in `L¹(C × C)`.** If `Δ` is dominated and `c ‖Δ' - Δ‖₁ ≤ 1/4` then
    `‖G[Δ'] - G[Δ]‖_∞ ≤ 4 c ‖Δ' - Δ‖₁`. -/
theorem green_stability {Δ : L1C Cl} (h : F.Dominated (ker Cl Δ)) (Δ' : L1C Cl)
    (hε : F.c * ‖Δ' - Δ‖ ≤ 1 / 4) :
    ‖F.green Δ' - F.green Δ‖ ≤ 4 * F.c * ‖Δ' - Δ‖ := by
  rw [← knorm_ker_sub] at hε ⊢
  have hst := (Dominated.stability F h (integrable_kerL Cl Δ') hε).2
  refine lp.norm_le_of_forall_le (by
    have := F.cknorm_nonneg (ker Cl Δ' - ker Cl Δ); nlinarith) fun q => ?_
  have h1 := hst q
  rw [← mul_assoc] at h1
  exact h1

/-! ### The ball around the atomic limit -/

lemma exp_sub_one_le_ball {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) :
    Real.exp ε - 1 ≤ 19 / 16 * ε := by
  have h := Real.exp_bound' h0 (by linarith) (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith

lemma exp_eighth_le : Real.exp (1 / 8) ≤ 17 / 15 := by
  have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Quotients whose numerators and denominators lie near those of the atomic limit. -/
lemma ball_ratio {N N' D D' : ℂ} {Z ε : ℝ} (hZ : 0 < Z) (hε : 0 ≤ ε)
    (hN : ‖N - N'‖ ≤ Z * (17 / 15) * (19 / 16 * ε)) (hD : ‖D - D'‖ ≤ Z * (17 / 15) * (19 / 16 * ε))
    (hN' : ‖N'‖ ≤ Z * (17 / 15)) (h1 : ‖D - Z‖ ≤ Z * (2 / 15)) (h1' : ‖D' - Z‖ ≤ Z * (2 / 15)) :
    ‖N / D - N' / D'‖ ≤ 4 * ε := by
  have hZn : ‖(Z : ℂ)‖ = Z := by simp [abs_of_pos hZ]
  have low : ∀ y : ℂ, ‖y - Z‖ ≤ Z * (2 / 15) → Z * (13 / 15) ≤ ‖y‖ := fun y hy => by
    have h := norm_sub_norm_le (Z : ℂ) y
    rw [norm_sub_rev, hZn] at h
    linarith
  have hb1 := low D h1
  have hb2 := low D' h1'
  have hb0 : D ≠ 0 := norm_pos_iff.mp (by linarith)
  have hb0' : D' ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq : ‖N' / D'‖ ≤ 17 / 13 := by
    rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  have hd : N / D - N' / D' = ((N - N') - N' / D' * (D - D')) / D := by
    field_simp; ring
  rw [hd, norm_div, div_le_iff₀ (by linarith)]
  have h2 : ‖N' / D' * (D - D')‖ ≤ 17 / 13 * (Z * (17 / 15) * (19 / 16 * ε)) := by
    rw [norm_mul]
    exact mul_le_mul hq hD (norm_nonneg _) (by norm_num)
  have h4 := norm_sub_le (N - N') (N' / D' * (D - D'))
  have h5 : 0 ≤ Z * ε := mul_nonneg hZ.le hε
  have h6 : 4 * ε * (Z * (13 / 15)) ≤ 4 * ε * ‖D‖ := by gcongr
  nlinarith

/-- **Step 1(ii): two small kernels, physical or not.** If `c ‖Δ‖₁, c ‖Δ'‖₁ ≤ 1/8`, then
    `‖G[Δ] - G[Δ']‖_∞ ≤ 4 c ‖Δ - Δ'‖₁`. Both are expanded around the impurity without a bath. -/
theorem green_ball (Δ Δ' : L1C Cl) (h : F.c * ‖Δ‖ ≤ 1 / 8) (h' : F.c * ‖Δ'‖ ≤ 1 / 8) :
    ‖F.green Δ - F.green Δ'‖ ≤ 4 * F.c * ‖Δ - Δ'‖ := by
  have hi := integrable_kerL Cl Δ
  have hi' := integrable_kerL Cl Δ'
  have hZ := F.Z₀_pos
  have hc := F.c_pos
  set ε := F.c * ‖Δ - Δ'‖ with hεd
  have hε0 : 0 ≤ ε := mul_nonneg hc.le (norm_nonneg _)
  have hε : ε ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (norm_sub_le Δ Δ') hc.le
    linarith
  have e1 := exp_sub_one_le_ball hε0 hε
  have e2 := exp_eighth_le
  have hexp0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp x - 1 := fun x hx => by
    linarith [Real.add_one_le_exp x]
  have hlip : F.Z₀ * Real.exp (F.c * knorm (cm Cl) (ker Cl Δ')) *
      (Real.exp (F.c * knorm (cm Cl) (ker Cl Δ - ker Cl Δ')) - 1) ≤
        F.Z₀ * (17 / 15) * (19 / 16 * ε) := by
    rw [knorm_ker, knorm_ker_sub, ← hεd]
    have h3 : Real.exp (F.c * ‖Δ'‖) ≤ 17 / 15 := (Real.exp_le_exp.mpr h').trans e2
    have h4 := hexp0 ε hε0
    gcongr
  have hone : ∀ Δ'' : L1C Cl, F.c * ‖Δ''‖ ≤ 1 / 8 →
      Real.exp (F.c * knorm (cm Cl) (ker Cl Δ'')) ≤ 17 / 15 := fun Δ'' h'' => by
    rw [knorm_ker]; exact (Real.exp_le_exp.mpr h'').trans e2
  have hden : ∀ Δ'' : L1C Cl, F.c * ‖Δ''‖ ≤ 1 / 8 →
      ‖F.den (ker Cl Δ'') - F.Z₀‖ ≤ F.Z₀ * (2 / 15) := fun Δ'' h'' => by
    have h1 := F.den_lip 0 _ (integrable_zero _ _ _) (integrable_kerL Cl Δ'')
    rw [knorm_zero, mul_zero, Real.exp_zero, mul_one, sub_zero, F.den_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hZ.le)
    linarith [hone Δ'' h'']
  refine lp.norm_le_of_forall_le (by rw [mul_assoc, ← hεd]; positivity) fun q => ?_
  have hr := ball_ratio hZ hε0 ((F.num_lip _ _ hi' hi q).trans hlip)
    ((F.den_lip _ _ hi' hi).trans hlip)
    ((F.norm_num_le hi' q).trans (mul_le_mul_of_nonneg_left (hone Δ' h') hZ.le))
    (hden Δ h) (hden Δ' h')
  rw [mul_assoc, ← hεd]
  exact hr

/-- The Green's function of the atomic limit is bounded by one. -/
theorem norm_green_zero_le : ‖F.green 0‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun q => ?_
  have h0 : ker Cl (0 : L1C Cl) =ᵐ[cm2 Cl] 0 := by
    rw [← ker_zero Cl]
    exact ker_congr Cl (Lp.coeFn_zero ℂ 1 _)
  change ‖F.num (ker Cl (0 : L1C Cl)) q / F.den (ker Cl (0 : L1C Cl))‖ ≤ 1
  rw [F.num_congr _ _ h0, F.den_congr _ _ h0, F.den_zero, norm_div, Complex.norm_real,
    Real.norm_of_nonneg F.Z₀_pos.le, div_le_one F.Z₀_pos]
  exact F.num_zero q

end ImpFun

end

end ImpurityComplexity.Hyb
