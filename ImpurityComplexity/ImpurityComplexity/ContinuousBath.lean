import ImpurityComplexity.AuxModel

/-!
# The correlator of a continuous bath

A positive integrable spectral density is approximated by discrete baths (`exists_discrete`). Their
correlators converge (`exists_limit`); the limit is the correlator of the continuous bath, and the
auxiliary modes reproduce it to error `δ` (`theorem_one`).
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Sectorial MeasureTheory ComplexConjugate
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {m : ℕ}

/-- The smooth factor of the kernel on the real axis. -/
noncomputable def FF (β s u x : ℝ) : ℂ := gu β u x * Complex.exp (-Complex.I * x * s)

lemma one_add_exp_real_ne (y : ℝ) : (1 : ℂ) + Complex.exp y ≠ 0 := by
  have : (0 : ℝ) < 1 + Real.exp y := by positivity
  exact_mod_cast this.ne'

lemma continuous_FF (β : ℝ) : Continuous fun p : (ℝ × ℝ) × ℝ => FF β p.1.1 p.1.2 p.2 := by
  have h1 : Continuous fun p : (ℝ × ℝ) × ℝ => Complex.exp ((p.1.2 : ℂ) * p.2) := by fun_prop
  have h2 : Continuous fun p : (ℝ × ℝ) × ℝ => 1 + Complex.exp ((β : ℂ) * p.2) := by fun_prop
  have h3 : Continuous fun p : (ℝ × ℝ) × ℝ => Complex.exp (-Complex.I * p.2 * p.1.1) := by fun_prop
  refine (h1.div h2 fun p => ?_).mul h3
  have := one_add_exp_real_ne (β * p.2)
  push_cast at this; exact this

lemma continuous_FF' (β s u : ℝ) : Continuous fun x : ℝ => FF β s u x := by
  have h1 : Continuous fun x : ℝ => Complex.exp ((u : ℂ) * x) := by fun_prop
  have h2 : Continuous fun x : ℝ => 1 + Complex.exp ((β : ℂ) * x) := by fun_prop
  have h3 : Continuous fun x : ℝ => Complex.exp (-Complex.I * x * s) := by fun_prop
  refine (h1.div h2 fun x => ?_).mul h3
  have := one_add_exp_real_ne (β * x)
  push_cast at this; exact this

lemma norm_FF_le {β s u : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) (x : ℝ) : ‖FF β s u x‖ ≤ 2 := by
  rw [FF, norm_mul]
  have h1 : ‖gu β u x‖ ≤ 2 := norm_gu_le hu huβ (by simp)
  have h2 : ‖Complex.exp (-Complex.I * x * s)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [h2, mul_one]; exact h1

/-- Uniform continuity of the kernel functions on bounded sets. -/
lemma FF_uniform (β T R : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∃ d > 0, ∀ s ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 β,
    ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R, |x - y| < d → ‖FF β s u x - FF β s u y‖ ≤ κ := by
  have hK : IsCompact ((Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) β) ×ˢ Set.Icc (-R) R) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have h := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (continuous_FF β).continuousOn) κ hκ
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d, hd, fun s hs u hu x hx y hy hxy => ?_⟩
  have := h ((s, u), x) ⟨⟨hs, hu⟩, hx⟩ ((s, u), y) ⟨⟨hs, hu⟩, hy⟩ (by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hd hxy)
  rw [dist_eq_norm] at this
  exact this.le

/-- A positive matrix integral factorizes. -/
lemma integral_factor {Γ : ℝ → Matrix (Fin m) (Fin m) ℂ} {A : Set ℝ} 
    (hi : IntegrableOn Γ A) (hp : ∀ x, (Γ x).PosSemidef) :
    ∃ V : Matrix (Fin m) (Fin m) ℂ, V * Vᴴ = ∫ x in A, Γ x := by
  have hent : ∀ (c : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ), c (∫ x in A, Γ x) = ∫ x in A, c (Γ x) :=
    fun c => (c.integral_comp_comm hi).symm
  have hpos : (∫ x in A, Γ x).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · ext i j
      let c : Fin m → Fin m → Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ := fun i j =>
        LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
      have e1 : (∫ x in A, Γ x) j i = ∫ x in A, Γ x j i := hent (c j i)
      have e2 : (∫ x in A, Γ x) i j = ∫ x in A, Γ x i j := hent (c i j)
      rw [conjTranspose_apply, e1, e2, Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact congrFun (congrFun (hp x).1 i) j
    · let c : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun M => star v ⬝ᵥ M *ᵥ v
          map_add' := fun M N => by rw [add_mulVec, dotProduct_add]
          map_smul' := fun k M => by rw [smul_mulVec, dotProduct_smul]; rfl }
      have e : star v ⬝ᵥ (∫ x in A, Γ x) *ᵥ v = ∫ x in A, star v ⬝ᵥ (Γ x) *ᵥ v := hent c
      rw [e]
      exact integral_nonneg fun x => (hp x).dotProduct_mulVec_nonneg v
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos.nonneg
  exact ⟨Bᴴ, by rw [conjTranspose_conjTranspose, hB]; rfl⟩

lemma integrable_FF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℝ → E}
    (hi : Integrable g) {β s u : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) :
    Integrable fun x => FF β s u x • g x := by
  have hc : Continuous fun x : ℝ => FF β s u x := continuous_FF' β s u
  exact Integrable.bdd_smul hi 2 hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => norm_FF_le hu huβ x)

/-- `m` levels at each energy `p i`, `i < N`, with amplitudes `V i`. -/
noncomputable def cellModel {N : ℕ} (p : ℕ → ℝ) (V : ℕ → Matrix (Fin m) (Fin m) ℂ) :
    DiscreteModel m (N * m) where
  Himp := 0
  ε k := p (finProdFinEquiv.symm k).1
  V α k := V (finProdFinEquiv.symm k).1 α (finProdFinEquiv.symm k).2

lemma cellModel_K {N : ℕ} (p : ℕ → ℝ) (V : ℕ → Matrix (Fin m) (Fin m) ℂ) (β s u : ℝ)
    (α α' : Fin m) : (physFam (cellModel (N := N) p V)).K β α α' s u =
      (∑ i ∈ Finset.range N, FF β s u (p i) • (V i * (V i)ᴴ)) α α' := by
  have h1 : (physFam (cellModel (N := N) p V)).K β α α' s u = ∑ q : Fin N × Fin m,
      V q.1 α q.2 * conj (V q.1 α' q.2) * FF β s u (p q.1) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  rw [h1, Fintype.sum_prod_type, Matrix.sum_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [conjTranspose_apply, Complex.star_def]; ring

/-- **Discrete baths approximate every positive integrable spectral density.** -/
theorem exists_discrete {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) {β T ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (D : DiscreteModel m L), Approximates D Γ β T ε := by
  set g : ℝ → Matrix (Fin m) (Fin m) ℂ := fun x => Γ x with hg
  set I : ℝ := ∫ x, ‖g x‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  -- the tail
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∫ x in (Set.Ioc (-R) R)ᶜ, ‖g x‖ ≤ ε / 4 := by
    have h1 : Filter.Tendsto (fun n : ℕ => ∫ x in Set.Ioc (-(n : ℝ)) n, ‖g x‖) Filter.atTop
        (nhds I) := by
      have := intervalIntegral_tendsto_integral hi.norm
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        (tendsto_natCast_atTop_atTop (R := ℝ))
      refine this.congr fun n => ?_
      rw [intervalIntegral.integral_of_le]; · rfl
      show -(n : ℝ) ≤ n
      linarith [n.cast_nonneg (α := ℝ)]
    have h2 := (Metric.tendsto_atTop.mp h1) (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := h2
    refine ⟨(N + 1 : ℕ), by positivity, ?_⟩
    have h3 := hN (N + 1) (by omega)
    have h4 := integral_add_compl (measurableSet_Ioc (a := -((N + 1 : ℕ) : ℝ)) (b := (N + 1 : ℕ)))
      hi.norm
    rw [Real.dist_eq] at h3
    have h5 := (abs_lt.mp h3).1
    linarith
  obtain ⟨d, hd, hF⟩ := FF_uniform β T R (κ := ε / (4 * (I + 1))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / d)
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; have : 0 < 2 * R / d := by positivity
      simp at hN; linarith
    · exact h
  set w : ℝ := 2 * R / N with hw
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hw0 : 0 < w := by positivity
  have hwd : w < d := by
    rw [hw, div_lt_iff₀ hNR]; rw [div_lt_iff₀ hd] at hN; linarith
  let p : ℕ → ℝ := fun i => -R + i * w
  have hpmono : Monotone p := fun i j h => by
    show -R + i * w ≤ -R + j * w
    gcongr
  have hp0 : p 0 = -R := by simp [p]
  have hpN : p N = R := by show -R + N * (2 * R / N) = R; field_simp; ring
  have hstep : ∀ i, p (i + 1) = p i + w := fun i => by simp only [p]; push_cast; ring
  let A : ℕ → Set ℝ := fun i => Set.Ioc (p i) (p (i + 1))
  have hAm : ∀ i, MeasurableSet (A i) := fun _ => measurableSet_Ioc
  choose V hV using fun i => integral_factor (A := A i) hi.integrableOn hp
  refine ⟨N * m, cellModel p V, fun α α' s u hs hsT hu huβ => ?_⟩
  have hK : (physFam (cellModel (N := N) p V)).K β α α' s u =
      (∑ i ∈ Finset.range N, FF β s u (p i) • ∫ x in A i, g x) α α' := by
    rw [cellModel_K]
    simp only [hV]
  have hFi : Integrable fun x => FF β s u x • g x := integrable_FF hi hu huβ
  have hsplit : ∀ f : ℝ → Matrix (Fin m) (Fin m) ℂ, Integrable f →
      ∫ x in Set.Ioc (-R) R, f x = ∑ i ∈ Finset.range N, ∫ x in A i, f x := by
    intro f hf
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := N) (f := f)
      (μ := volume) (fun k _ => hf.intervalIntegrable)
    rw [hp0, hpN, intervalIntegral.integral_of_le (by linarith)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_of_le (hpmono (Nat.le_succ i))]
  have hsplitn : ∫ x in Set.Ioc (-R) R, ‖g x‖ = ∑ i ∈ Finset.range N, ∫ x in A i, ‖g x‖ := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := N)
      (f := fun x => ‖g x‖) (μ := volume) (fun k _ => hi.norm.intervalIntegrable)
    rw [hp0, hpN, intervalIntegral.integral_of_le (by linarith)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_of_le (hpmono (Nat.le_succ i))]
  have hmain : ‖(∑ i ∈ Finset.range N, FF β s u (p i) • ∫ x in A i, g x) -
      ∫ x in Set.Ioc (-R) R, FF β s u x • g x‖ ≤ ε / 4 := by
    rw [hsplit _ hFi, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hcell : ∀ i ∈ Finset.range N, ‖FF β s u (p i) • (∫ x in A i, g x) -
        ∫ x in A i, FF β s u x • g x‖ ≤ ε / (4 * (I + 1)) * ∫ x in A i, ‖g x‖ := by
      intro i hiN
      have hiN' : i + 1 ≤ N := Finset.mem_range.mp hiN
      rw [← integral_smul, ← integral_sub (hi.integrableOn.fun_smul _) hFi.integrableOn,
        ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hi.norm.integrableOn.const_mul _) ?_
      refine (ae_restrict_iff' (hAm i)).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      rw [← sub_smul, norm_smul]
      have b1 : -R ≤ p i := by rw [← hp0]; exact hpmono (Nat.zero_le i)
      have b2 : p (i + 1) ≤ R := by rw [← hpN]; exact hpmono hiN'
      have b3 := hstep i
      have b4 : p i < x := hx.1
      have b5 : x ≤ p (i + 1) := hx.2
      gcongr
      refine hF s ⟨hs, hsT⟩ u ⟨hu, huβ⟩ _ ⟨b1, by linarith⟩ _ ⟨by linarith, by linarith⟩ ?_
      rw [abs_lt]; constructor <;> linarith
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.mul_sum, ← hsplitn]
    have h1 : ∫ x in Set.Ioc (-R) R, ‖g x‖ ≤ I :=
      setIntegral_le_integral hi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    calc _ ≤ ε / (4 * (I + 1)) * (I + 1) := by gcongr; linarith
      _ = ε / 4 := by field_simp
  have htail : ‖∫ x in (Set.Ioc (-R) R)ᶜ, FF β s u x • g x‖ ≤ ε / 2 := by
    have : ‖∫ x in (Set.Ioc (-R) R)ᶜ, FF β s u x • g x‖ ≤
        ∫ x in (Set.Ioc (-R) R)ᶜ, 2 * ‖g x‖ := by
      refine norm_integral_le_of_norm_le (hi.norm.integrableOn.const_mul _)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_smul]; gcongr; exact norm_FF_le hu huβ x
    rw [integral_const_mul] at this; linarith
  have hfull : KΓ Γ β s u = (∫ x in Set.Ioc (-R) R, FF β s u x • g x) +
      ∫ x in (Set.Ioc (-R) R)ᶜ, FF β s u x • g x :=
    (integral_add_compl measurableSet_Ioc hFi).symm
  rw [hK, ← Matrix.sub_apply]
  refine (norm_apply_le_l2_opNorm _ α α').trans ?_
  rw [hfull, ← sub_sub]
  calc _ ≤ ε / 4 + ε / 2 := norm_sub_le_of_le hmain htail
    _ ≤ ε := by linarith

/-! ## The limit -/

/-- `c` is the correlator of the continuous bath `Γ`: the limit of the correlators of discrete baths
    that approximate `Γ`. -/
def IsCorr (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (β T : ℝ) (h₀ : IOp m) (l : List (Step m))
    (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), Approximates D Γ β T ε →
    ‖corr D β h₀ l - c‖ ≤ κ

lemma Approximates.mono {L : ℕ} {D : DiscreteModel m L} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {β T ε ε' : ℝ} (h : Approximates D Γ β T ε) (hε : ε ≤ ε') : Approximates D Γ β T ε' :=
  fun α α' s u h1 h2 h3 h4 => (h α α' s u h1 h2 h3 h4).trans hε

lemma IsCorr.unique {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) {β T : ℝ} {h₀ : IOp m} {l : List (Step m)} {c c' : ℂ}
    (h : IsCorr Γ β T h₀ l c) (h' : IsCorr Γ β T h₀ l c') : c = c' := by
  refine eq_of_forall_dist_le fun κ hκ => ?_
  obtain ⟨ε, hε, h⟩ := h (κ / 2) (by positivity)
  obtain ⟨ε', hε', h'⟩ := h' (κ / 2) (by positivity)
  obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) (lt_min hε hε')
  rw [dist_eq_norm]
  calc ‖c - c'‖ = ‖(c - corr D β h₀ l) + (corr D β h₀ l - c')‖ := by congr 1; ring
    _ ≤ κ / 2 + κ / 2 := norm_add_le_of_le
        (by rw [norm_sub_rev]; exact h L D (hD.mono (min_le_left _ _)))
        (h' L D (hD.mono (min_le_right _ _)))
    _ = κ := by ring

/-- **Theorem 1 for one fold.** Let the spectral density `Γ` be sectorial and positive on the real
    axis. The correlator of the continuous bath exists, and with at most `K log²(W/δ)` quadrature
    nodes in the lower half plane, `W = 4m(T + β) ≥ 1`, the correlator of the impurity with `2m`
    damped modes per node equals it up to `δ < 1/2`. `K` depends only on `Γ`. -/
theorem theorem_one {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℝ, 0 < K ∧ ∀ β T δ : ℝ, 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (T + β) →
      ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤ K * Real.log (4 * m * (T + β) / δ) ^ 2 ∧
        (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (h₀ : IOp m) (l : List (Step m)), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) → (l.map Step.t).sum ≤ T →
          ∃ c, IsCorr Γ β T h₀ l c ∧ auxVal (ruleFam Γ q) β h₀ [] ≠ 0 ∧
            ‖auxCorr (ruleFam Γ q) β h₀ l - c‖ ≤ δ := by
  have hi : Integrable fun x : ℝ => Γ x := by
    obtain ⟨_, -, hq⟩ := quadrature G
    obtain ⟨_, -, -, -, h⟩ := hq (1 / 4) (by norm_num) (by norm_num)
    have := (h (fun _ => 1) ⟨differentiableOn_const _, fun _ _ _ => by simp⟩).1
    simpa using this
  obtain ⟨K, hK, hmain⟩ := continuous_one_fold G
  refine ⟨K, hK, fun β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := hmain β T δ hβ hT hδ hδ2 hW
  refine ⟨q, h1, h2, fun h₀ l H hh hl hlT => ?_⟩
  have hW0 : (0 : ℝ) < 4 * m * (T + β) := by linarith
  -- approximants of every quality
  have hd : ∀ n : ℕ, ∃ z : ℂ, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), Approximates D Γ β T ε →
      ‖z - corr D β h₀ l‖ ≤ 1 / (n + 3) := by
    intro n
    have hn : (0 : ℝ) < 1 / (n + 3) := by positivity
    have hn2 : (1 : ℝ) / (n + 3) < 1 / 2 := by
      refine one_div_lt_one_div_of_lt (by norm_num) ?_
      linarith [n.cast_nonneg (α := ℝ)]
    obtain ⟨q', -, -, h⟩ := hmain β T _ hβ hT hn hn2 hW
    exact ⟨auxCorr (ruleFam Γ q') β h₀ l, _, by positivity,
      fun L D hD => (h L D h₀ l hD H hh hl hlT).2⟩
  choose z ε hε hz using hd
  have hcauchy : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) ?_ ?_
    · intro n k N hn hk
      obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) (lt_min (hε n) (hε k))
      have a1 := hz n L D (hD.mono (min_le_left _ _))
      have a2 := hz k L D (hD.mono (min_le_right _ _))
      have b : ∀ j : ℕ, N ≤ j → (1 : ℝ) / (j + 3) ≤ 1 / (N + 1) := fun j hj => by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (N : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      rw [dist_eq_norm]
      calc ‖z n - z k‖ = ‖(z n - corr D β h₀ l) - (z k - corr D β h₀ l)‖ := by congr 1; ring
        _ ≤ 1 / (N + 1) + 1 / (N + 1) := norm_sub_le_of_le (a1.trans (b n hn)) (a2.trans (b k hk))
        _ = _ := by ring
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcorr : IsCorr Γ β T h₀ l c := by
    intro κ hκ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) (κ / 2) (by positivity)
    obtain ⟨N', hN'⟩ := exists_nat_one_div_lt (show (0 : ℝ) < κ / 2 by positivity)
    set n := max N N' with hn
    refine ⟨ε n, hε n, fun L D hD => ?_⟩
    have a1 := hz n L D hD
    have a2 := (hN n (le_max_left _ _)).le
    rw [dist_eq_norm] at a2
    have a3 : (1 : ℝ) / (n + 3) ≤ κ / 2 := by
      refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hN'.le
      have : (N' : ℝ) ≤ n := by exact_mod_cast le_max_right N N'
      linarith
    calc ‖corr D β h₀ l - c‖ = ‖(z n - c) - (z n - corr D β h₀ l)‖ := by congr 1; ring
      _ ≤ κ / 2 + κ / 2 := norm_sub_le_of_le a2 (a1.trans a3)
      _ = κ := by ring
  refine ⟨c, hcorr, ?_, ?_⟩
  · obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T)
      (show 0 < δ / (8 * (4 * m * (T + β)) ^ 2) by positivity)
    exact (h3 L D h₀ l hD H hh hl hlT).1
  · refine le_of_forall_pos_le_add fun κ hκ => ?_
    obtain ⟨ε', hε', h⟩ := hcorr κ hκ
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T)
      (lt_min hε' (show 0 < δ / (8 * (4 * m * (T + β)) ^ 2) by positivity))
    have a1 := (h3 L D h₀ l (hD.mono (min_le_right _ _)) H hh hl hlT).2
    have a2 := h L D (hD.mono (min_le_left _ _))
    calc _ = ‖(auxCorr (ruleFam Γ q) β h₀ l - corr D β h₀ l) + (corr D β h₀ l - c)‖ := by
          congr 1; ring
      _ ≤ δ + κ := norm_add_le_of_le a1 a2

end ImpurityComplexity.Exchange
