import ImpurityComplexity.StaticsDiscrete
import ImpurityComplexity.Dqc1Sampling

/-!
# Median amplification for the oracle of Theorem 5

A median is within `ε` of `a` when more than half of the numbers are (`IsMedian.close`); for
complex numbers the medians of the real and imaginary parts are within `√2 ε` (`cmedian_close`).
By Hoeffding, `r` independent repetitions, each good with probability `2/3`, give a bad median
with probability at most `exp (-r/18)` (`median_estimate`); for `r ≥ 18 (|T| log 2 + log (1/η))`
all `2^|T|` medians are good with probability `1 - η` (`median_union`, `theorem_five_median`).
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Real Matrix Majorana Exchange DiscreteModel
open scoped Matrix.Norms.L2Operator

section Median

variable {r : ℕ}

/-- `y` is a median of `x`: at least half of the values are at most `y`, and at least half are at
    least `y`. -/
def IsMedian (x : Fin r → ℝ) (y : ℝ) : Prop :=
  r ≤ 2 * (Finset.univ.filter fun i => x i ≤ y).card ∧
    r ≤ 2 * (Finset.univ.filter fun i => y ≤ x i).card

lemma exists_isMedian (x : Fin r → ℝ) : ∃ y, IsMedian x y := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, by simp [IsMedian]⟩
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  set P : Finset (Fin r) :=
    Finset.univ.filter fun j => r ≤ 2 * (Finset.univ.filter fun i => x i ≤ x j).card with hPdef
  obtain ⟨jm, -, hjm⟩ := Finset.exists_max_image Finset.univ x hne
  have hP : P.Nonempty := ⟨jm, by
    simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.filter_true_of_mem fun i _ => hjm i (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega⟩
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image P x hP
  refine ⟨x j₀, (Finset.mem_filter.mp hj₀).2, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin r => x j₀ ≤ x i)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  set Q := Finset.univ.filter fun i : Fin r => ¬ x j₀ ≤ x i with hQdef
  rcases Q.eq_empty_or_nonempty with hQ | hQ
  · rw [hQ, Finset.card_empty] at hsplit; omega
  obtain ⟨j₁, hj₁, hmax⟩ := Finset.exists_max_image Q x hQ
  have hlt : x j₁ < x j₀ := not_le.mp (Finset.mem_filter.mp hj₁).2
  have hQe : Q = Finset.univ.filter fun i => x i ≤ x j₁ := by
    ext i
    simp only [hQdef, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    constructor
    · intro h; exact hmax i (by simp [hQdef, h])
    · intro h; exact lt_of_le_of_lt h hlt
  have hj₁P : j₁ ∉ P := fun h => absurd (hmin j₁ h) (not_le.mpr hlt)
  simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj₁P
  rw [← hQe] at hj₁P
  omega

/-- A median of `x`. -/
noncomputable def median (x : Fin r → ℝ) : ℝ := (exists_isMedian x).choose

lemma median_isMedian (x : Fin r → ℝ) : IsMedian x (median x) := (exists_isMedian x).choose_spec

lemma card_filter_add_le {p q : Fin r → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ i, p i → ¬ q i) :
    (Finset.univ.filter p).card + (Finset.univ.filter q).card ≤ r := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun i _ => h i)]
  exact (Finset.card_le_univ _).trans (by simp)

/-- **A median is close if more than half of the values are.** -/
lemma IsMedian.close {x : Fin r → ℝ} {y a ε : ℝ} (h : IsMedian x y)
    (hc : r < 2 * (Finset.univ.filter fun i => |x i - a| ≤ ε).card) : |y - a| ≤ ε := by
  by_contra hy
  rw [not_le, lt_abs] at hy
  rcases hy with hy | hy
  · have := card_filter_add_le (p := fun i => |x i - a| ≤ ε) (q := fun i => y ≤ x i)
      fun i hi hq => by have := (abs_le.mp hi).2; linarith
    have := h.2; omega
  · have := card_filter_add_le (p := fun i => |x i - a| ≤ ε) (q := fun i => x i ≤ y)
      fun i hi hq => by have := (abs_le.mp hi).1; linarith
    have := h.1; omega

/-- The median of complex numbers: the medians of the real and of the imaginary parts. -/
noncomputable def cmedian (z : Fin r → ℂ) : ℂ :=
  ⟨median fun i => (z i).re, median fun i => (z i).im⟩

/-- **The complex median is within `√2 ε`** if more than half of the values are within `ε`. -/
lemma cmedian_close {z : Fin r → ℂ} {a : ℂ} {ε : ℝ}
    (hc : r < 2 * (Finset.univ.filter fun i => ‖z i - a‖ ≤ ε).card) :
    ‖cmedian z - a‖ ≤ √2 * ε := by
  have hmono : ∀ f : ℂ → ℝ, (∀ w, |f w| ≤ ‖w‖) → (∀ w w', f (w - w') = f w - f w') →
      r < 2 * (Finset.univ.filter fun i => |f (z i) - f a| ≤ ε).card := by
    intro f hf hsub
    refine hc.trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← hsub]; exact (hf _).trans hi
  have hre := (median_isMedian fun i => (z i).re).close
    (hmono Complex.re Complex.abs_re_le_norm fun w w' => Complex.sub_re w w')
  have him := (median_isMedian fun i => (z i).im).close
    (hmono Complex.im Complex.abs_im_le_norm fun w w' => Complex.sub_im w w')
  refine (Complex.norm_le_sqrt_two_mul_max _).trans ?_
  gcongr
  exact max_le (by simpa [cmedian] using hre) (by simpa [cmedian] using him)

end Median

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Median of repetitions.** Let `X 0, X 1, …` be independent, each within `ε` of `a` with
    probability at least `2/3`. The complex median of the first `r` is farther than `√2 ε` from `a`
    with probability at most `exp (-r/18)`: for that, at least half of them must miss. -/
theorem median_estimate {X : ℕ → Ω → ℂ} (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    {a : ℂ} {ε : ℝ} (hp : ∀ i, 2 / 3 ≤ μ.real {ω | ‖X i ω - a‖ ≤ ε}) (r : ℕ) :
    μ.real {ω | √2 * ε < ‖cmedian (fun i : Fin r => X i ω) - a‖} ≤ exp (-(r / 18)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  set F : ℕ → Set Ω := fun i => {ω | ε < ‖X i ω - a‖} with hFdef
  have hF : ∀ i, MeasurableSet (F i) := fun i =>
    measurableSet_lt measurable_const ((hm i).sub_const a).norm
  set g : ℂ → ℝ := fun z => if ε < ‖z - a‖ then 1 else 0 with hgdef
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
      measurable_const
  set Z : ℕ → Ω → ℝ := fun i => g ∘ X i with hZdef
  have hZF : ∀ i, Z i = (F i).indicator 1 := by
    intro i; funext ω
    simp [hZdef, hgdef, hFdef, Set.indicator_apply]
  have hZm : ∀ i, Measurable (Z i) := fun i => hgm.comp (hm i)
  have hEZ : ∀ i, μ[Z i] ≤ 1 / 3 := by
    intro i
    rw [hZF i, integral_indicator_one (hF i)]
    have h1 := hp i
    have h2 : {ω | ‖X i ω - a‖ ≤ ε} = (F i)ᶜ := by ext; simp [hFdef]
    rw [h2, measureReal_compl (hF i), probReal_univ] at h1
    linarith
  set Y : ℕ → Ω → ℝ := fun i ω => Z i ω - μ[Z i] with hYdef
  have hYind : iIndepFun Y μ := by
    have := hind.comp (fun i z => g z - μ[Z i]) (fun i => hgm.sub_const _)
    convert this using 1
    funext i ω
    rfl
  have hYsub : ∀ i, HasSubgaussianMGF (Y i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := fun i =>
    hasSubgaussianMGF_of_mem_Icc (hZm i).aemeasurable (ae_of_all _ fun ω => by
      simp only [hZdef, hgdef, Function.comp_apply]
      split_ifs <;> simp)
  have htail := sum_tail_le hYind hYsub hr (ε := 1 / 6) (by norm_num)
  refine (measureReal_mono fun ω hω => ?_).trans (htail.trans_eq ?_)
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    have hnot : ¬ r < 2 * (Finset.univ.filter fun i : Fin r => ‖X i ω - a‖ ≤ ε).card :=
      fun h => absurd (cmedian_close h) (not_le.mpr hω)
    have hcnt : r ≤ 2 * (Finset.univ.filter fun i : Fin r => ε < ‖X i ω - a‖).card := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
        (fun i : Fin r => ‖X i ω - a‖ ≤ ε)
      simp only [not_le, Finset.card_univ, Fintype.card_fin] at this
      omega
    have hsum : ∑ i ∈ Finset.range r, Z i ω =
        (Finset.univ.filter fun i : Fin r => ε < ‖X i ω - a‖).card := by
      rw [Finset.sum_range (fun i => Z i ω)]
      simp only [hZdef, hgdef, Function.comp_apply]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsumE : ∑ i ∈ Finset.range r, μ[Z i] ≤ (r : ℝ) * (1 / 3) := by
      calc _ ≤ ∑ i ∈ Finset.range r, (1 / 3 : ℝ) := Finset.sum_le_sum fun i _ => hEZ i
        _ = _ := by simp
    have hc : (r : ℝ) ≤ 2 * ((Finset.univ.filter fun i : Fin r => ε < ‖X i ω - a‖).card : ℝ) := by
      exact_mod_cast hcnt
    simp only [hYdef, Finset.sum_sub_distrib]
    rw [hsum]
    linarith
  · congr 1; ring

/-- **All medians together.** If for each `S ⊆ T` the repetitions `X S i` are independent, each
    within `ε` of `val S` with probability at least `2/3`, then with
    `r ≥ 18 (|T| log 2 + log (1/η))` all `2^|T|` complex medians are within `√2 ε` together with
    probability at least `1 - η`. -/
theorem median_union {κ : Type*} (T : Finset κ) {X : Finset κ → ℕ → Ω → ℂ}
    (hind : ∀ S ∈ T.powerset, iIndepFun (X S) μ)
    (hm : ∀ S ∈ T.powerset, ∀ i, Measurable (X S i)) {val : Finset κ → ℂ} {ε : ℝ}
    (hp : ∀ S ∈ T.powerset, ∀ i, 2 / 3 ≤ μ.real {ω | ‖X S i ω - val S‖ ≤ ε})
    {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 18 * (T.card * log 2 + log (1 / η)) ≤ r) :
    1 - η ≤ μ.real {ω | ∀ S ∈ T.powerset,
      ‖cmedian (fun i : Fin r => X S i ω) - val S‖ ≤ √2 * ε} := by
  refine prob_ge_one_sub (t := ⋃ S ∈ T.powerset,
    {ω | √2 * ε < ‖cmedian (fun i : Fin r => X S i ω) - val S‖}) (fun ω => ?_) ?_
  · by_cases h : ∀ S ∈ T.powerset, ‖cmedian (fun i : Fin r => X S i ω) - val S‖ ≤ √2 * ε
    · exact Or.inl h
    · push Not at h
      obtain ⟨S, hS, h⟩ := h
      exact Or.inr (Set.mem_biUnion hS h)
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun S hS =>
      median_estimate (hind S hS) (hm S hS) (hp S hS) r).trans ?_
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    have hl : log (1 / η) = -log η := by rw [one_div, Real.log_inv]
    rw [hl] at hr
    push_cast
    calc (2 : ℝ) ^ T.card * exp (-(r / 18)) = exp (T.card * log 2 + -(r / 18)) := by
          rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      _ ≤ exp (log η) := Real.exp_le_exp.mpr (by linarith)
      _ = η := Real.exp_log hη

end Prob

/-! ## Theorem 5 with a randomized oracle -/

variable {m L : ℕ}

/-- **Theorem 5 for discrete baths with median amplification.** In the setting of
    `theorem_five_discrete` there are a rotation `u` and a set `T` of at most `2 m (N + 1)` Majorana
    operators with the following property. Let `X S i`, `i = 0, 1, …`, be independent repetitions
    of a randomized algorithm for the thermal expectation value of the monomial `γ_S`, `S ⊆ T`, each
    within `ε` with probability at least `2/3`, with `4^(m (N+1)) √2 ε 6^(N+1) ≤ δ/2`. With
    `r ≥ 18 (2 m (N + 1) log 2 + log (1/η))`, the estimate from the complex medians of the first `r`
    repetitions of each of the at most `4^(m (N+1))` monomials, `r 4^(m (N+1))` calls in all, is
    within `δ` of `C_AB(t)` with probability at least `1 - η`. -/
theorem theorem_five_median (D : DiscreteModel m L) (hev : parity (Fin m) * D.Himp =
    D.Himp * parity (Fin m)) (hh : D.Himp.IsHermitian) {Λi E Λ : ℝ}
    (hHi : ‖D.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : IOp m)‖ ≤ Λi / 2) (hE : ∀ p, |D.ε p| ≤ E)
    (hE0 : 0 ≤ E) (hΛdef : Λ = max (Λi + 4 * D.v) (E + D.v)) (hΛ : 0 < Λ) {β : ℝ} (hβ : 0 ≤ β)
    {A B : IOp m} (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {b ϑ : ℝ} (hb : b = β + 1 / Λ)
    (hϑ : ϑ = Real.pi / (2 * Λ * b)) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : 2 * kappa b ϑ t * Real.log (16 * kappa b ϑ t / δ) ≤ N) :
    ∃ (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))
      (T : Finset ((Fin m ⊕ Fin L) × Fin 2)),
      T.card ≤ 2 * m * (N + 1) ∧ T.powerset.card ≤ 4 ^ (m * (N + 1)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Finset ((Fin m ⊕ Fin L) × Fin 2) → ℕ → Ω → ℂ) {ε η : ℝ} {r : ℕ},
        (∀ S ∈ T.powerset, iIndepFun (X S) μ) → (∀ S ∈ T.powerset, ∀ i, Measurable (X S i)) →
        (∀ S ∈ T.powerset, ∀ i,
          2 / 3 ≤ μ.real {ω | ‖X S i ω - thermalAvg D.Ham β (mono (D.majU u) S)‖ ≤ ε}) →
        4 ^ (m * (N + 1)) * (√2 * ε) * 6 ^ (N + 1) ≤ δ / 2 → 0 < η →
        18 * (2 * m * (N + 1) * log 2 + log (1 / η)) ≤ r →
        1 - η ≤ μ.real {ω | ‖correlator D.Ham β (imp A) (imp B) t -
          ∑ k ∈ Finset.range (N + 1), weight b ϑ t N k * staticEst D.Ham (imp A) (imp B)
            (D.majU u) T (fun S => cmedian fun i : Fin r => X S i ω) k‖ ≤ δ} := by
  obtain ⟨u, T, hcard, key⟩ := theorem_five_discrete D hev hh hHi hE hE0 hΛdef hΛ hβ hA1 hB1 hb hϑ
    t hδ hN
  have hpow : T.powerset.card ≤ 4 ^ (m * (N + 1)) := by
    rw [Finset.card_powerset]
    calc 2 ^ T.card ≤ 2 ^ (2 * m * (N + 1)) := Nat.pow_le_pow_right (by norm_num) hcard
      _ = 4 ^ (m * (N + 1)) := by
        rw [show 2 * m * (N + 1) = 2 * (m * (N + 1)) by ring, pow_mul]; norm_num
  refine ⟨u, T, hcard, hpow, fun {Ω} _ μ _ X {ε η r} hind hm hp hε hη hr => ?_⟩
  have hr' : 18 * (T.card * log 2 + log (1 / η)) ≤ r := by
    have h1 : (T.card : ℝ) * log 2 ≤ 2 * m * (N + 1) * log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by norm_num))
    linarith
  refine (median_union T hind hm hp hη hr').trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let O : StaticsOracle D.Ham β (D.majU u) (√2 * ε) :=
    { query := fun S => if S ∈ T.powerset then cmedian (fun i : Fin r => X S i ω)
        else thermalAvg D.Ham β (mono (D.majU u) S)
      err := fun S => by
        split_ifs with hS
        · exact hω S hS
        · rw [sub_self, norm_zero]
          exact (norm_nonneg _).trans (hω ∅ (Finset.empty_mem_powerset T)) }
  have h := key O hε
  have e : ∀ k, staticEst D.Ham (imp A) (imp B) (D.majU u) T O.query k =
      staticEst D.Ham (imp A) (imp B) (D.majU u) T
        (fun S => cmedian fun i : Fin r => X S i ω) k := fun k =>
    Finset.sum_congr rfl fun S hS => by simp [O, hS]
  simp only [e] at h
  exact h

end ImpurityComplexity
