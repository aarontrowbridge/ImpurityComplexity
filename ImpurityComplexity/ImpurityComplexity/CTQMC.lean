import ImpurityComplexity.CTQMCExpansion
import ImpurityComplexity.ArithmeticCost
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Continuous-time quantum Monte Carlo

Theorem 6.6 of Jiang et al. for `H = A + V`, `V = ∑_b v_b U_b`, `‖U_b‖ ≤ 1`, `W = ∑_b |v_b|`.
`dyson_eq_sum` writes the truncated expansion `G_K` as a sum over configurations `(r, a, τ)` of
integrals over the ordered simplex. A configuration is drawn from `law β v K`; its samples
`X, Y = w Re Tr ((O or 1) 𝒢) / Z_ref` lie in `[-1, 1]` (`abs_sample_le`) and have means
`Re Tr (O G_K) / (C_K Z_ref)` and `Re Tr G_K / (C_K Z_ref)` (`integral_sample`). `ctqmc`:
`M ≥ 128 log (4/δ) / (ε d)²` samples, `d = (15/16) e^{-2βW}`, give `|μ̂ - Tr (O ρ)| ≤ ε` and
`|Ẑ - Z| ≤ ε Z` with probability at least `1 - δ`. `cost_ctqmc` counts the arithmetic.
-/

namespace ImpurityComplexity.CTQMC

open Matrix MeasureTheory ProbabilityTheory Complex NormedSpace Filter Topology Set
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Configurations -/

/-- The ordered simplex `t ≥ τ₁ ≥ ⋯ ≥ τᵣ ≥ 0`. -/
def simplex (r : ℕ) (t : ℝ) : Set (Fin r → ℝ) :=
  {τ | ∀ i, 0 ≤ τ i ∧ τ i ≤ t ∧ ∀ j, i ≤ j → τ j ≤ τ i}

lemma cons_mem_simplex {r : ℕ} {t s : ℝ} {τ : Fin r → ℝ} :
    (Fin.cons s τ : Fin (r + 1) → ℝ) ∈ simplex (r + 1) t ↔ (0 ≤ s ∧ s ≤ t) ∧ τ ∈ simplex r s := by
  simp only [simplex, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.succ_le_succ_iff, Fin.zero_le, forall_const]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4⟩
    exact ⟨⟨h0, h1⟩, fun i => ⟨(h4 i).1, h3 i, (h4 i).2.2.2⟩⟩
  · rintro ⟨⟨h0, h1⟩, h⟩
    refine ⟨⟨h0, h1, le_rfl, fun i => (h i).2.1⟩, fun i => ⟨(h i).1, (h i).2.1.trans h1,
      fun hi => absurd hi (Fin.succ_pos i).not_ge, (h i).2.2⟩⟩

lemma mem_simplex_succ {r : ℕ} {t : ℝ} {τ : Fin (r + 1) → ℝ} :
    τ ∈ simplex (r + 1) t ↔ (0 ≤ τ 0 ∧ τ 0 ≤ t) ∧ Fin.tail τ ∈ simplex r (τ 0) := by
  conv_lhs => rw [← Fin.cons_self_tail τ]
  exact cons_mem_simplex

lemma isClosed_simplex (r : ℕ) (t : ℝ) : IsClosed (simplex r t) := by
  have : simplex r t = ⋂ i, ({τ : Fin r → ℝ | 0 ≤ τ i} ∩ {τ | τ i ≤ t} ∩
      ⋂ j, ⋂ (_ : i ≤ j), {τ | τ j ≤ τ i}) := by
    ext τ; simp [simplex, and_assoc]
  rw [this]
  exact isClosed_iInter fun i => ((isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)).inter
    (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply j) (continuous_apply i))

lemma measurableSet_simplex (r : ℕ) (t : ℝ) : MeasurableSet (simplex r t) :=
  (isClosed_simplex r t).measurableSet

lemma isCompact_simplex (r : ℕ) (t : ℝ) : IsCompact (simplex r t) :=
  (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := t)).of_isClosed_subset
    (isClosed_simplex r t) fun _ h i _ => ⟨(h i).1, (h i).2.1⟩

lemma simplex_zero (t : ℝ) : simplex 0 t = univ := by
  ext τ; simp [simplex]

lemma volume_real_univ_zero : (volume : Measure (Fin 0 → ℝ)).real univ = 1 := by
  rw [volume_pi, Measure.pi_of_empty]; simp

/-- **Splitting off the latest time.** `∫_{Ω_{r+1}(t)} F = ∫₀ᵗ ∫_{Ω_r(s)} F(s, τ) dτ ds`. -/
theorem setIntegral_simplex_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℕ} {t : ℝ} (ht : 0 ≤ t) {F : (Fin (r + 1) → ℝ) → E}
    (hF : IntegrableOn F (simplex (r + 1) t)) :
    ∫ τ in simplex (r + 1) t, F τ = ∫ s in (0 : ℝ)..t, ∫ τ in simplex r s, F (Fin.cons s τ) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0
  have he : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm
  have hsymm : ∀ p : ℝ × (Fin r → ℝ), e.symm p = Fin.cons p.1 p.2 := by
    intro p
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  set G := (simplex (r + 1) t).indicator F
  have hG : Integrable (fun p => G (e.symm p)) (volume.prod volume) :=
    (he.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (hF.integrable_indicator (measurableSet_simplex _ _))
  rw [← integral_indicator (measurableSet_simplex _ _),
    ← he.integral_comp e.symm.measurableEmbedding G, integral_prod _ hG,
    intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  congr 1
  funext s
  simp only [hsymm]
  by_cases hs : s ∈ Icc 0 t
  · rw [indicator_of_mem hs, ← integral_indicator (measurableSet_simplex _ _)]
    congr 1
    funext τ
    simp only [G]
    by_cases hτ : τ ∈ simplex r s
    · rw [indicator_of_mem hτ, indicator_of_mem (cons_mem_simplex.mpr ⟨hs, hτ⟩)]
    · rw [indicator_of_notMem hτ, indicator_of_notMem (fun h => hτ (cons_mem_simplex.mp h).2)]
  · rw [indicator_of_notMem hs]
    simp only [G]
    rw [show (fun τ : Fin r → ℝ => (simplex (r + 1) t).indicator F (Fin.cons s τ)) = fun _ => 0 by
      funext τ; exact indicator_of_notMem (fun h => hs (cons_mem_simplex.mp h).1) _]
    simp

lemma volume_simplex_lt_top (r : ℕ) (t : ℝ) : volume (simplex r t) < ⊤ :=
  (isCompact_simplex r t).measure_lt_top

/-- **Volume of the ordered simplex.** `|Ω_r(t)| = t^r / r!`. -/
theorem volume_simplex (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (simplex r t) = t ^ r / r.factorial := by
  induction r generalizing t with
  | zero => simp [simplex_zero, volume_real_univ_zero]
  | succ r ih =>
    have h1 : IntegrableOn (fun _ => (1 : ℝ)) (simplex (r + 1) t) :=
      integrableOn_const (volume_simplex_lt_top _ _).ne
    have h := setIntegral_simplex_succ ht h1
    simp only [setIntegral_const, smul_eq_mul, mul_one] at h
    rw [h, intervalIntegral.integral_congr (g := fun s : ℝ => s ^ r / r.factorial)
      (fun s hs => ih (by rw [uIcc_of_le ht] at hs; exact hs.1)),
      intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- `e^{-(t-τ₁)A} X₁ e^{-(τ₁-τ₂)A} X₂ ⋯ Xᵣ e^{-τᵣ A}`. -/
noncomputable def chain (A : Matrix n n ℂ) :
    (r : ℕ) → (Fin r → Matrix n n ℂ) → ℝ → (Fin r → ℝ) → Matrix n n ℂ
  | 0, _, t, _ => heat A (t : ℂ)
  | r + 1, X, t, τ => heat A ((t - τ 0 : ℝ) : ℂ) * X 0 * chain A r (Fin.tail X) (τ 0) (Fin.tail τ)

lemma chain_zero (A : Matrix n n ℂ) (X : Fin 0 → Matrix n n ℂ) (t : ℝ) (τ : Fin 0 → ℝ) :
    chain A 0 X t τ = heat A (t : ℂ) := rfl

lemma chain_succ (A : Matrix n n ℂ) (r : ℕ) (X : Fin (r + 1) → Matrix n n ℂ) (t : ℝ)
    (τ : Fin (r + 1) → ℝ) :
    chain A (r + 1) X t τ =
      heat A ((t - τ 0 : ℝ) : ℂ) * X 0 * chain A r (Fin.tail X) (τ 0) (Fin.tail τ) := rfl

lemma continuous_chain (A : Matrix n n ℂ) (r : ℕ) (X : Fin r → Matrix n n ℂ) :
    Continuous fun p : ℝ × (Fin r → ℝ) => chain A r X p.1 p.2 := by
  induction r with
  | zero => exact (continuous_heat A).comp continuous_fst
  | succ r ih =>
    simp only [chain_succ]
    refine (((continuous_heat A).comp (continuous_fst.sub
      ((continuous_apply 0).comp continuous_snd))).mul continuous_const).mul ?_
    exact (ih (Fin.tail X)).comp (((continuous_apply 0).comp continuous_snd).prodMk
      (continuous_pi fun i : Fin r => (continuous_apply i.succ).comp continuous_snd))

lemma continuous_chain_right (A : Matrix n n ℂ) (r : ℕ) (X : Fin r → Matrix n n ℂ) (t : ℝ) :
    Continuous (chain A r X t) :=
  (continuous_chain A r X).comp (continuous_const.prodMk continuous_id)

lemma integrableOn_chain (A : Matrix n n ℂ) (r : ℕ) (X : Fin r → Matrix n n ℂ) (t s : ℝ) :
    IntegrableOn (chain A r X t) (simplex r s) :=
  (continuous_chain_right A r X t).continuousOn.integrableOn_compact (isCompact_simplex r s)

/-- The configurations with insertions `B` integrate to the iterated integrals. -/
theorem integral_chain (A B : Matrix n n ℂ) (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in simplex r t, chain A r (fun _ => B) t τ = dyson A B (fun s => heat A (s : ℂ)) r t := by
  induction r generalizing t with
  | zero => simp [chain_zero, simplex_zero, dyson_zero, volume_real_univ_zero]
  | succ r ih =>
    rw [setIntegral_simplex_succ ht (integrableOn_chain A _ _ t _), dyson_succ]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [chain_succ, Fin.cons_zero, Fin.tail_cons]
    rw [show (Fin.tail fun _ : Fin (r + 1) => B) = fun _ => B from rfl]
    rw [← ih hs.1]
    exact ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)
      (heat A ((t - s : ℝ) : ℂ) * B)).integral_comp_comm (integrableOn_chain A r _ s s))

/-- Expanding `V = ∑_b v_b U_b` in every insertion. -/
theorem chain_sum {R : ℕ} (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ)
    (r : ℕ) (t : ℝ) (τ : Fin r → ℝ) :
    chain A r (fun _ => ∑ b, (v b : ℂ) • U b) t τ =
      ∑ a : Fin r → Fin R, ((∏ j, v (a j) : ℝ) : ℂ) • chain A r (fun j => U (a j)) t τ := by
  induction r generalizing t with
  | zero => simp [chain_zero]
  | succ r ih =>
    rw [chain_succ, show (Fin.tail fun _ : Fin (r + 1) => ∑ b, (v b : ℂ) • U b) =
      fun _ => ∑ b, (v b : ℂ) • U b from rfl, ih]
    rw [← (Fin.consEquiv fun _ => Fin R).sum_comp, Fintype.sum_prod_type]
    have htl : ∀ (b : Fin R) (a : Fin r → Fin R),
        (Fin.tail fun j : Fin (r + 1) => U ((Fin.cons b a : Fin (r + 1) → Fin R) j)) =
          fun j => U (a j) := by
      intro b a; funext j; simp [Fin.tail]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, chain_succ, Fin.cons_zero, Fin.prod_univ_succ,
      Fin.cons_succ, htl]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    push_cast; ring

/-- **Configurations are bounded by `Z_ref`** (Schatten-Hölder): for a word `w`, contractions
    `Xⱼ, C` and `τ` in the simplex, `|Tr (w 𝒢 C)| ≤ Z_A(|w| + t)`. -/
theorem norm_trace_word_chain_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {r : ℕ}
    {X : Fin r → Matrix n n ℂ} (hX : ∀ j, ‖X j‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) {τ : Fin r → ℝ}
    (hτ : τ ∈ simplex r t) {l : List (ℝ × Matrix n n ℂ)} (hl : ∀ p ∈ l, 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1)
    {C : Matrix n n ℂ} (hC : ‖C‖ ≤ 1) :
    ‖(word A l * chain A r X t τ * C).trace‖ ≤
      (heat A (((l.map Prod.fst).sum + t : ℝ) : ℂ)).trace.re := by
  induction r generalizing t l with
  | zero =>
    have h := thermal_correlator_le A hA (l ++ [(t, C)]) (by simp) (slices_append hl ht hC) 1
      norm_one_matrix_le
    rw [word_append, sum_append, Matrix.mul_one] at h
    simpa [chain_zero, Matrix.mul_assoc] using h
  | succ r ih =>
    obtain ⟨⟨h0, h1⟩, h2⟩ := mem_simplex_succ.mp hτ
    have h := ih (X := Fin.tail X) (fun j => hX j.succ) h0 h2
      (slices_append hl (sub_nonneg.mpr h1) (hX 0))
    rw [word_append, sum_append, show (l.map Prod.fst).sum + (t - τ 0) + τ 0 =
      (l.map Prod.fst).sum + t by ring] at h
    rw [chain_succ]
    simpa only [Matrix.mul_assoc] using h

lemma norm_trace_chain_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {r : ℕ}
    {X : Fin r → Matrix n n ℂ} (hX : ∀ j, ‖X j‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) {τ : Fin r → ℝ}
    (hτ : τ ∈ simplex r t) {C : Matrix n n ℂ} (hC : ‖C‖ ≤ 1) :
    ‖(C * chain A r X t τ).trace‖ ≤ (heat A (t : ℂ)).trace.re := by
  have h := norm_trace_word_chain_le hA hX ht hτ (l := [(0, C)])
    (by intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨le_rfl, hC⟩) norm_one_matrix_le
  simpa [word, heat_zero] using h

/-- **The expansion term by term.** `D_r(t) = ∑_a (∏ⱼ v_{aⱼ}) ∫_{Ω_r(t)} 𝒢(a, τ) dτ`. -/
theorem dyson_eq_sum {R : ℕ} (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ)
    (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    dyson A (∑ b, (v b : ℂ) • U b) (fun s => heat A (s : ℂ)) r t =
      ∑ a : Fin r → Fin R, ((∏ j, v (a j) : ℝ) : ℂ) •
        ∫ τ in simplex r t, chain A r (fun j => U (a j)) t τ := by
  rw [← integral_chain A _ r ht]
  simp_rw [chain_sum]
  have hi : ∀ a : Fin r → Fin R, Integrable (fun τ => ((∏ j, v (a j) : ℝ) : ℂ) •
      chain A r (fun j => U (a j)) t τ) (volume.restrict (simplex r t)) := fun a =>
    (integrableOn_chain A r (fun j => U (a j)) t t).smul (((∏ j, v (a j) : ℝ) : ℂ))
  rw [integral_finsetSum Finset.univ fun a _ => hi a]
  exact Finset.sum_congr rfl fun a _ => integral_smul _ _

/-! ## Sampling -/

/-- A configuration: an order `r`, indices `a₁, …, aᵣ` and imaginary times `τ₁, …, τᵣ`. -/
abbrev Cfg (R : ℕ) := Σ r : ℕ, (Fin r → Fin R) × (Fin r → ℝ)

lemma measurable_sigmaMk {R : ℕ} (r : ℕ) :
    Measurable fun p : (Fin r → Fin R) × (Fin r → ℝ) => (⟨r, p⟩ : Cfg R) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.mp hs r

lemma measurable_cfg {R : ℕ} {γ : Type*} [MeasurableSpace γ] {f : Cfg R → γ}
    (h : ∀ r, Measurable fun p : (Fin r → Fin R) × (Fin r → ℝ) => f ⟨r, p⟩) : Measurable f :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun r => h r hs

lemma measurable_mk {R r : ℕ} (a : Fin r → Fin R) :
    Measurable fun τ : Fin r → ℝ => (⟨r, (a, τ)⟩ : Cfg R) :=
  (measurable_sigmaMk r).comp (measurable_const.prodMk measurable_id)

variable {R : ℕ}

/-- `W = ∑_b |v_b|`. -/
def totalWeight (v : Fin R → ℝ) : ℝ := ∑ b, |v b|

/-- `C_K(x) = ∑_{r ≤ K} x^r / r!`. -/
noncomputable def expPartial (K : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (K + 1), x ^ r / r.factorial

/-- The probability of order `r` and indices `a`: `r` is Poisson with mean `βW` conditioned on
    `r ≤ K`, and the `aⱼ` are independent with `Pr[aⱼ = b] = |v_b| / W`. -/
noncomputable def cfgWeight (β : ℝ) (v : Fin R → ℝ) (K r : ℕ) (a : Fin r → Fin R) : ℝ :=
  (β * totalWeight v) ^ r / r.factorial / expPartial K (β * totalWeight v) *
    ∏ j, (|v (a j)| / totalWeight v)

/-- The uniform distribution on the ordered simplex: density `r! / t^r`. -/
noncomputable def unif (r : ℕ) (t : ℝ) : Measure (Fin r → ℝ) :=
  ENNReal.ofReal (r.factorial / t ^ r) • volume.restrict (simplex r t)

/-- The law of one sampled configuration `(r, a, τ)`: given `r` and `a`, the times are uniform
    in the ordered simplex `Ω_r(β)`. -/
noncomputable def law (β : ℝ) (v : Fin R → ℝ) (K : ℕ) : Measure (Cfg R) :=
  ∑ r ∈ Finset.range (K + 1), ∑ a : Fin r → Fin R,
    ENNReal.ofReal (cfgWeight β v K r a) • (unif r β).map fun τ => (⟨r, (a, τ)⟩ : Cfg R)

/-- The sign `w = (-1)^r ∏ⱼ sgn v_{aⱼ}`. -/
noncomputable def sgn (v : Fin R → ℝ) (r : ℕ) (a : Fin r → Fin R) : ℝ :=
  (-1) ^ r * ∏ j, (SignType.sign (v (a j)) : ℝ)

/-- The value `w Re Tr (X 𝒢(a, τ)) / Z_ref` of a configuration: `X = O` gives the numerator
    sample, `X = 1` the denominator sample. -/
noncomputable def sample (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (X : Matrix n n ℂ) (c : Cfg R) : ℝ :=
  sgn v c.1 c.2.1 * (X * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace.re /
    (heat A (β : ℂ)).trace.re

section Law

variable {β : ℝ} {v : Fin R → ℝ} {K : ℕ}

lemma totalWeight_nonneg (v : Fin R → ℝ) : 0 ≤ totalWeight v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [Fintype n] [DecidableEq n] in
lemma mul_div_totalWeight (v : Fin R → ℝ) (b : Fin R) :
    totalWeight v * (|v b| / totalWeight v) = |v b| := by
  rcases eq_or_ne (totalWeight v) 0 with h | h
  · have : |v b| = 0 := le_antisymm ((Finset.single_le_sum (fun c _ => abs_nonneg (v c))
      (Finset.mem_univ b)).trans h.le) (abs_nonneg _)
    rw [h, this]; simp
  · field_simp

lemma norm_sum_smul_le {n : Type*} [Fintype n] [DecidableEq n] (U : Fin R → Matrix n n ℂ)
    (hU : ∀ b, ‖U b‖ ≤ 1) (v : Fin R → ℝ) : ‖∑ b, (v b : ℂ) • U b‖ ≤ totalWeight v := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hU b)

lemma expPartial_pos (K : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < expPartial K x := by
  rw [expPartial, Finset.sum_range_succ']
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun r _ => by positivity) (by simp)

lemma expPartial_le_exp (K : ℕ) {x : ℝ} (hx : 0 ≤ x) : expPartial K x ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx _

lemma cfgWeight_nonneg (hβ : 0 ≤ β) (r : ℕ) (a : Fin r → Fin R) : 0 ≤ cfgWeight β v K r a := by
  have := expPartial_pos K (mul_nonneg hβ (totalWeight_nonneg v))
  have := totalWeight_nonneg v
  unfold cfgWeight
  positivity

lemma sum_cfgWeight (r : ℕ) :
    ∑ a : Fin r → Fin R, cfgWeight β v K r a =
      (β * totalWeight v) ^ r / r.factorial / expPartial K (β * totalWeight v) := by
  simp only [cfgWeight, ← Finset.mul_sum]
  rw [← Fintype.sum_pow (fun b => |v b| / totalWeight v), ← Finset.sum_div,
    show ∑ b, |v b| = totalWeight v from rfl]
  rcases eq_or_ne (totalWeight v) 0 with h | h
  · rw [h]; cases r <;> simp
  · rw [div_self h, one_pow, mul_one]

lemma sum_sum_cfgWeight (hβ : 0 ≤ β) :
    ∑ r ∈ Finset.range (K + 1), ∑ a : Fin r → Fin R, cfgWeight β v K r a = 1 := by
  simp only [sum_cfgWeight]
  rw [← Finset.sum_div, ← expPartial,
    div_self (expPartial_pos K (mul_nonneg hβ (totalWeight_nonneg v))).ne']

lemma isProbabilityMeasure_unif (r : ℕ) {t : ℝ} (ht : 0 < t) : IsProbabilityMeasure (unif r t) := by
  constructor
  rw [unif, _root_.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ← ofReal_measureReal (volume_simplex_lt_top r t).ne, volume_simplex r ht.le, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  have : (r.factorial : ℝ) / t ^ r * (t ^ r / r.factorial) = 1 := by
    have : (t ^ r : ℝ) ≠ 0 := pow_ne_zero _ ht.ne'
    have : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    field_simp
  rw [this, ENNReal.ofReal_one]

lemma integral_unif {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (f : (Fin r → ℝ) → E) :
    ∫ τ, f τ ∂unif r t = ((r.factorial : ℝ) / t ^ r) • ∫ τ in simplex r t, f τ := by
  rw [unif, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

lemma unif_compl (r : ℕ) (t : ℝ) : unif r t (simplex r t)ᶜ = 0 := by
  rw [unif, _root_.smul_apply, Measure.restrict_apply (measurableSet_simplex r t).compl]
  simp

lemma isProbabilityMeasure_law (hβ : 0 < β) : IsProbabilityMeasure (law β v K) := by
  constructor
  have h1 : ∀ r (a : Fin r → Fin R),
      ((unif r β).map fun τ => (⟨r, (a, τ)⟩ : Cfg R)) univ = 1 := by
    intro r a
    have := isProbabilityMeasure_unif r hβ
    rw [Measure.map_apply (measurable_mk a) MeasurableSet.univ, preimage_univ, measure_univ]
  simp only [law, _root_.sum_apply, _root_.smul_apply, h1, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_one, ← sum_sum_cfgWeight (v := v) (K := K) hβ.le,
    ENNReal.ofReal_sum_of_nonneg fun r _ => Finset.sum_nonneg fun a _ =>
      cfgWeight_nonneg hβ.le r a]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => cfgWeight_nonneg hβ.le r a]

/-- Sampled times lie in the simplex. -/
lemma ae_mem_simplex : ∀ᵐ c ∂law β v K, c.2.2 ∈ simplex c.1 β := by
  rw [ae_iff]
  have hS : MeasurableSet {c : Cfg R | ¬ c.2.2 ∈ simplex c.1 β} :=
    MeasurableSpace.measurableSet_iInf.mpr fun r =>
      (measurable_snd (measurableSet_simplex r β)).compl
  simp only [law, _root_.sum_apply, _root_.smul_apply,
    Measure.map_apply (measurable_mk _) hS]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a _ => ?_
  rw [show (fun τ => (⟨r, (a, τ)⟩ : Cfg R)) ⁻¹' {c | ¬ c.2.2 ∈ simplex c.1 β} =
    (simplex r β)ᶜ from rfl, unif_compl, smul_zero]

/-- Expectations under the law: a sum over orders and indices of simplex averages. -/
lemma integral_law (hβ : 0 ≤ β) {f : Cfg R → ℝ} (hf : Measurable f)
    (hi : ∀ r (a : Fin r → Fin R), Integrable (fun τ => f ⟨r, (a, τ)⟩) (unif r β)) :
    ∫ c, f c ∂law β v K = ∑ r ∈ Finset.range (K + 1), ∑ a : Fin r → Fin R,
      cfgWeight β v K r a * ∫ τ, f ⟨r, (a, τ)⟩ ∂unif r β := by
  have hmap : ∀ r (a : Fin r → Fin R),
      Integrable f ((unif r β).map fun τ => (⟨r, (a, τ)⟩ : Cfg R)) := fun r a =>
    (integrable_map_measure hf.aestronglyMeasurable (measurable_mk a).aemeasurable).mpr (hi r a)
  rw [law, integral_finsetSum_measure fun r _ => integrable_finsetSum_measure.mpr fun a _ =>
    (hmap r a).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum_measure fun a _ => (hmap r a).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (cfgWeight_nonneg hβ r a),
    integral_map (measurable_mk a).aemeasurable hf.aestronglyMeasurable, smul_eq_mul]

lemma cfgWeight_mul_sgn (hβ : 0 < β) (r : ℕ) (a : Fin r → Fin R) :
    cfgWeight β v K r a * ((r.factorial : ℝ) / β ^ r) * sgn v r a =
      (-1) ^ r * (∏ j, v (a j)) / expPartial K (β * totalWeight v) := by
  have hb : (β ^ r : ℝ) ≠ 0 := pow_ne_zero _ hβ.ne'
  have hf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h1 : totalWeight v ^ r * ∏ j, (|v (a j)| / totalWeight v) = ∏ j, |v (a j)| := by
    rw [show totalWeight v ^ r = ∏ _j : Fin r, totalWeight v by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => mul_div_totalWeight v (a j)
  have h2 : (∏ j, |v (a j)|) * ∏ j, (SignType.sign (v (a j)) : ℝ) = ∏ j, v (a j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [mul_comm, sign_mul_abs]
  calc cfgWeight β v K r a * ((r.factorial : ℝ) / β ^ r) * sgn v r a
      = (-1) ^ r * ((totalWeight v ^ r * ∏ j, (|v (a j)| / totalWeight v)) *
          ∏ j, (SignType.sign (v (a j)) : ℝ)) / expPartial K (β * totalWeight v) *
          (β ^ r / β ^ r) * ((r.factorial : ℝ) / r.factorial) := by
        unfold cfgWeight sgn; rw [mul_pow]; ring
    _ = _ := by rw [div_self hb, div_self hf, h1, h2]; ring

end Law

section Estimator

variable {A : Matrix n n ℂ} {U : Fin R → Matrix n n ℂ} {v : Fin R → ℝ} {β : ℝ} {K : ℕ}

lemma continuous_sample (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (X : Matrix n n ℂ) (r : ℕ) (a : Fin r → Fin R) :
    Continuous fun τ => sample A U v β X ⟨r, (a, τ)⟩ := by
  have h : Continuous fun τ => (X * chain A r (fun j => U (a j)) β τ).trace :=
    ((traceL X 1).continuous.comp (continuous_chain_right A r (fun j => U (a j)) β)).congr
      fun τ => by simp [traceL_apply]
  simp only [sample]
  exact (continuous_const.mul (Complex.continuous_re.comp h)).div_const _

lemma measurable_sample (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (X : Matrix n n ℂ) : Measurable (sample A U v β X) :=
  measurable_cfg fun r => measurable_from_prod_countable_right fun a =>
    (continuous_sample A U v β X r a).measurable

lemma integrable_sample (X : Matrix n n ℂ) (r : ℕ) (a : Fin r → Fin R) :
    Integrable (fun τ => sample A U v β X ⟨r, (a, τ)⟩) (unif r β) :=
  ((continuous_sample A U v β X r a).continuousOn.integrableOn_compact
    (isCompact_simplex r β)).smul_measure ENNReal.ofReal_ne_top

lemma abs_sgn_le (v : Fin R → ℝ) (r : ℕ) (a : Fin r → Fin R) : |sgn v r a| ≤ 1 := by
  rw [sgn, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => ?_
  rcases SignType.sign (v (a j)) with _ | _ | _ <;> simp

/-- **Samples are bounded by one.** -/
lemma abs_sample_le [Nonempty n] (hA : A.IsHermitian) (hU : ∀ b, ‖U b‖ ≤ 1) (hβ : 0 ≤ β)
    {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) {c : Cfg R} (hc : c.2.2 ∈ simplex c.1 β) :
    |sample A U v β X c| ≤ 1 := by
  obtain ⟨hZ, -⟩ := partition_pos hA hβ
  have h := norm_trace_chain_le hA (fun j => hU (c.2.1 j)) hβ hc hX
  rw [sample, abs_div, abs_of_pos hZ, div_le_one hZ, abs_mul]
  calc |sgn v c.1 c.2.1| * |(X * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace.re|
      ≤ 1 * ‖(X * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace‖ :=
        mul_le_mul (abs_sgn_le v _ _) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact h

lemma ae_sample_mem [Nonempty n] (hA : A.IsHermitian) (hU : ∀ b, ‖U b‖ ≤ 1) (hβ : 0 ≤ β)
    {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) :
    ∀ᵐ c ∂law β v K, sample A U v β X c ∈ Icc (-1 : ℝ) 1 := by
  filter_upwards [ae_mem_simplex] with c hc
  exact abs_le.mp (abs_sample_le hA hU hβ hX hc)

/-- **Unbiasedness.** The mean of `w Re Tr (X 𝒢) / Z_ref` is `Re Tr (X G_K) / (C_K Z_ref)`. -/
theorem integral_sample (hβ : 0 < β) (X : Matrix n n ℂ) :
    ∫ c, sample A U v β X c ∂law β v K =
      (X * expansion A (∑ b, (v b : ℂ) • U b) K β).trace.re /
        (expPartial K (β * totalWeight v) * (heat A (β : ℂ)).trace.re) := by
  set C := expPartial K (β * totalWeight v)
  set Z := (heat A (β : ℂ)).trace.re
  set J : (r : ℕ) → (Fin r → Fin R) → Matrix n n ℂ :=
    fun r a => ∫ τ in simplex r β, chain A r (fun j => U (a j)) β τ
  have hterm : ∀ r (a : Fin r → Fin R), cfgWeight β v K r a *
      ∫ τ, sample A U v β X ⟨r, (a, τ)⟩ ∂unif r β =
        (-1) ^ r * (∏ j, v (a j)) * (X * J r a).trace.re / (C * Z) := by
    intro r a
    have hi := integrableOn_chain A r (fun j => U (a j)) β β
    have e1 : ∫ τ in simplex r β, (X * chain A r (fun j => U (a j)) β τ).trace.re =
        (X * J r a).trace.re := by
      have h1 := (traceL X 1).integral_comp_comm hi
      simp only [traceL_apply, Matrix.mul_one] at h1
      rw [← h1]
      exact (Complex.reCLM.integral_comp_comm ((traceL X 1).integrable_comp hi |>.congr
        (ae_of_all _ fun τ => by simp [traceL_apply]))).trans (by simp)
    rw [integral_unif r hβ.le, smul_eq_mul]
    simp only [sample]
    rw [integral_div, integral_const_mul, e1]
    calc _ = cfgWeight β v K r a * ((r.factorial : ℝ) / β ^ r) * sgn v r a *
          (X * J r a).trace.re / Z := by ring
      _ = _ := by rw [cfgWeight_mul_sgn hβ r a]; ring
  rw [integral_law hβ.le (measurable_sample A U v β X) fun r a => integrable_sample X r a]
  simp only [hterm]
  rw [expansion, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [dyson_eq_sum A U v r hβ.le, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum,
    Matrix.trace_sum, Finset.smul_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_smul, smul_eq_mul,
    show (-1 : ℂ) ^ r * ((∏ j, v (a j) : ℝ) : ℂ) = (((-1) ^ r * ∏ j, v (a j) : ℝ) : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul]

end Estimator

/-! ## Concentration -/

section Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hoeffding's inequality for independent samples in `[-1, 1]`. -/
lemma hoeffding_pm {X : ℕ → Ω → ℝ} {p : ℝ} (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc (-1 : ℝ) 1) (hp : ∀ i, ∫ ω, X i ω ∂P = p) (M : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ |sampleMean X M ω - p|} ≤ 2 * Real.exp (-(M * t ^ 2 / 2)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using measureReal_le_one.trans (by norm_num : (1 : ℝ) ≤ 2)
  have hint : ∀ i, Integrable (X i) P := fun i => Integrable.of_bound (hm i).aestronglyMeasurable 1
    ((hb i).mono fun ω h => by rw [Real.norm_eq_abs]; exact abs_le.mpr h)
  have h := hoeffding_mean (X := fun i ω => (X i ω + 1) / 2) (p := (p + 1) / 2)
    (hind.comp (fun _ x => (x + 1) / 2) fun _ => (measurable_id.add_const 1).div_const 2)
    (fun i => ((hm i).add_const 1).div_const 2)
    (fun i => (hb i).mono fun ω h => ⟨by linarith [h.1], by linarith [h.2]⟩)
    (fun i => by
      show ∫ ω, (X i ω + 1) / 2 ∂P = _
      rw [integral_div, integral_add (hint i) (integrable_const 1), integral_const, hp i]
      simp)
    M (div_nonneg ht zero_le_two)
  have hs : ∀ ω, sampleMean (fun i ω => (X i ω + 1) / 2) M ω - (p + 1) / 2 =
      (sampleMean X M ω - p) / 2 := by
    intro ω
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    simp only [sampleMean]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
    field_simp
    ring
  have he : {ω | t ≤ |sampleMean X M ω - p|} =
      {ω | t / 2 ≤ |sampleMean (fun i ω => (X i ω + 1) / 2) M ω - (p + 1) / 2|} := by
    ext ω
    simp only [mem_ofPred_eq, hs, abs_div, abs_two]
    constructor <;> intro h <;> linarith
  rw [he]
  refine h.trans_eq ?_
  congr 2
  ring

/-- `M ≥ 2 log (4/δ) / t²` makes the two-sided failure probability of two estimates at most
    `δ`. -/
lemma four_exp_le {M : ℕ} {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hM : 2 / t ^ 2 * Real.log (4 / δ) ≤ M) : 2 * Real.exp (-(M * t ^ 2 / 2)) ≤ δ / 2 := by
  have h1 : Real.log (4 / δ) ≤ M * t ^ 2 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hM
    linarith
  have h2 : Real.exp (-(M * t ^ 2 / 2)) ≤ δ / 4 := by
    calc Real.exp (-(M * t ^ 2 / 2)) ≤ Real.exp (-Real.log (4 / δ)) :=
          Real.exp_le_exp.mpr (neg_le_neg h1)
      _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

end Hoeffding

/-- `|a/b - x/y| ≤ (1 + m) t / b` if `|x| ≤ m y` and both `a, b` are `t`-close to `x, y`. -/
lemma abs_div_sub_div_le {a b x y t m : ℝ} (hy : 0 < y) (hb : 0 < b) (hx : |x| ≤ m * y)
    (ha : |a - x| ≤ t) (hby : |b - y| ≤ t) : |a / b - x / y| ≤ (1 + m) * t / b := by
  rw [div_sub_div _ _ hb.ne' hy.ne', abs_div, abs_of_pos (mul_pos hb hy),
    div_le_div_iff₀ (mul_pos hb hy) hb]
  have hm : 0 ≤ m * y := (abs_nonneg x).trans hx
  have h : |a * y - b * x| ≤ (1 + m) * t * y := by
    rw [show a * y - b * x = (a - x) * y + -(x * (b - y)) by ring]
    calc |(a - x) * y + -(x * (b - y))| ≤ |(a - x) * y| + |-(x * (b - y))| := abs_add_le _ _
      _ = |a - x| * y + |x| * |b - y| := by rw [abs_neg, abs_mul, abs_mul, abs_of_pos hy]
      _ ≤ t * y + m * y * t :=
          add_le_add (mul_le_mul_of_nonneg_right ha hy.le)
            (mul_le_mul hx hby (abs_nonneg _) hm)
      _ = (1 + m) * t * y := by ring
  calc |a * y - b * x| * b ≤ (1 + m) * t * y * b := mul_le_mul_of_nonneg_right h hb.le
    _ = (1 + m) * t * (b * y) := by ring

/-! ## The algorithm -/

section Algorithm

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `d = (15/16) e^{-2βW}`, a lower bound on the mean of the denominator samples. -/
noncomputable def gap (β : ℝ) (v : Fin R → ℝ) : ℝ :=
  15 / 16 * Real.exp (-(2 * β * totalWeight v))

/-- The empirical mean `X̄` (for `X = O`) or `Ȳ` (for `X = 1`) over `M` sampled
    configurations `c 0, …, c (M - 1)`. -/
noncomputable def empMean (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (X : Matrix n n ℂ) (c : ℕ → Ω → Cfg R) (M : ℕ) (ω : Ω) : ℝ :=
  sampleMean (fun i ω => sample A U v β X (c i ω)) M ω

/-- The estimate `μ̂` of `Tr (O ρ)`: `X̄ / Ȳ` if `Ȳ > d/2`, and `0` otherwise. -/
noncomputable def muHat (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (O : Matrix n n ℂ) (c : ℕ → Ω → Cfg R) (M : ℕ) (ω : Ω) : ℝ :=
  if gap β v / 2 < empMean A U v β 1 c M ω then
    empMean A U v β O c M ω / empMean A U v β 1 c M ω else 0

/-- The estimate `Ẑ = C_K Z_ref Ȳ` of the partition function. -/
noncomputable def zHat (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (K : ℕ) (c : ℕ → Ω → Cfg R) (M : ℕ) (ω : Ω) : ℝ :=
  expPartial K (β * totalWeight v) * (heat A (β : ℂ)).trace.re * empMean A U v β 1 c M ω

/-- **Theorem 6.6 (continuous-time quantum Monte Carlo).** Let `H = A + V` with `A` Hermitian,
    `V = ∑_b v_b U_b` Hermitian, `‖U_b‖ ≤ 1`, `W = ∑_b |v_b|`, and `O` Hermitian with
    `‖O‖ ≤ 1`. Truncate at `K ≥ 4e βW + log₂ (16/ε)` and draw `M ≥ 128 log (4/δ) / (ε d)²`
    independent configurations from `law β v K`. Then with probability at least `1 - δ`,
    `Ȳ > d/2`, `|μ̂ - Tr (O ρ)| ≤ ε` and `|Ẑ - Z| ≤ ε Z`. -/
theorem ctqmc [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {U : Fin R → Matrix n n ℂ}
    (hU : ∀ b, ‖U b‖ ≤ 1) {v : Fin R → ℝ} (hV : (∑ b, (v b : ℂ) • U b).IsHermitian) {β : ℝ}
    (hβ : 0 < β) {O : Matrix n n ℂ} (hO : O.IsHermitian) (hO1 : ‖O‖ ≤ 1) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) {K : ℕ}
    (hK : 4 * Real.exp 1 * (β * totalWeight v) + Real.logb 2 (16 / ε) ≤ K) {M : ℕ}
    (hM : 128 / (ε * gap β v) ^ 2 * Real.log (4 / δ) ≤ M) {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ → Ω → Cfg R} (hc : ∀ i, Measurable (c i))
    (hind : iIndepFun c P) (hlaw : ∀ i, P.map (c i) = law β v K) :
    1 - δ ≤ P.real {ω | gap β v / 2 < empMean A U v β 1 c M ω ∧
      ‖(muHat A U v β O c M ω : ℂ) - thermalAvg (A + ∑ b, (v b : ℂ) • U b) β O‖ ≤ ε ∧
      |zHat A U v β K c M ω - (heat (A + ∑ b, (v b : ℂ) • U b) (β : ℂ)).trace.re| ≤
        ε * (heat (A + ∑ b, (v b : ℂ) • U b) (β : ℂ)).trace.re} := by
  set V := ∑ b, (v b : ℂ) • U b
  set W := totalWeight v
  set C := expPartial K (β * W)
  set Zr := (heat A (β : ℂ)).trace.re
  set Z := (heat (A + V) (β : ℂ)).trace.re
  set G := expansion A V K β
  have hW0 : 0 ≤ W := totalWeight_nonneg v
  have hVW : ‖V‖ ≤ W := norm_sum_smul_le U hU v
  have hZr : 0 < Zr := (partition_pos hA hβ.le).1
  have hZ : 0 < Z := (partition_pos (hA.add hV) hβ.le).1
  have hC : 0 < C := expPartial_pos K (mul_nonneg hβ.le hW0)
  have hCe : C ≤ Real.exp (β * W) := expPartial_le_exp K (mul_nonneg hβ.le hW0)
  have hZrZ : Zr ≤ Real.exp (β * W) * Z := partition_le (hA.add hV) hVW hβ.le
  obtain ⟨T1, T2, T3, T4⟩ := truncation hA hV hVW hβ.le hO hO1 hε hε1
    (exp_mul_tail_le (mul_nonneg hβ.le hW0) hε hε1 hK)
  have hdd : gap β v = 15 / 16 * Real.exp (-(2 * β * W)) := rfl
  have hd : 0 < gap β v := by rw [hdd]; positivity
  have hE : Real.exp (β * W) * Real.exp (β * W) * Real.exp (-(2 * β * W)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show β * W + β * W + -(2 * β * W) = 0 by ring,
      Real.exp_zero]
  have hCZ : C * Zr * gap β v ≤ 15 / 16 * Z := by
    have h1 : C * Zr ≤ Real.exp (β * W) * (Real.exp (β * W) * Z) :=
      mul_le_mul hCe hZrZ hZr.le (Real.exp_pos _).le
    calc C * Zr * gap β v ≤ Real.exp (β * W) * (Real.exp (β * W) * Z) * gap β v :=
          mul_le_mul_of_nonneg_right h1 hd.le
      _ = 15 / 16 * Z * (Real.exp (β * W) * Real.exp (β * W) * Real.exp (-(2 * β * W))) := by
          rw [hdd]; ring
      _ = 15 / 16 * Z := by rw [hE, mul_one]
  have hG : 0 < G.trace.re := by linarith
  have hCZr : 0 < C * Zr := mul_pos hC hZr
  set x := (O * G).trace.re / (C * Zr)
  set y := G.trace.re / (C * Zr)
  have hy : gap β v ≤ y := by
    rw [le_div_iff₀ hCZr]
    linarith
  have hy0 : 0 < y := hd.trans_le hy
  have hxy : |x| ≤ 6 / 5 * y := by
    rw [show x = (O * G).trace.re / G.trace.re * y by simp only [x, y]; field_simp, abs_mul,
      abs_of_pos hy0]
    exact mul_le_mul_of_nonneg_right T4.le hy0.le
  have hmu : x / y = (O * G).trace.re / G.trace.re := by
    simp only [x, y]; field_simp
  set t := ε * gap β v / 8
  have ht : 0 < t := by positivity
  have hH : ∀ X : Matrix n n ℂ, ‖X‖ ≤ 1 → P.real {ω | t ≤
      |empMean A U v β X c M ω - (X * G).trace.re / (C * Zr)|} ≤
        2 * Real.exp (-(M * t ^ 2 / 2)) := by
    intro X hX
    refine hoeffding_pm (hind.comp (fun _ => sample A U v β X)
      fun _ => measurable_sample A U v β X) (fun i => (measurable_sample A U v β X).comp (hc i))
      (fun i => ?_) (fun i => ?_) M ht.le
    · exact ae_of_ae_map (hc i).aemeasurable (by rw [hlaw i]; exact ae_sample_mem hA hU hβ.le hX)
    · show ∫ ω, sample A U v β X (c i ω) ∂P = _
      rw [← integral_map (hc i).aemeasurable (measurable_sample A U v β X).aestronglyMeasurable,
        hlaw i, integral_sample hβ X]
  have h1 := hH O hO1
  have h2 := hH 1 norm_one_matrix_le
  rw [Matrix.one_mul] at h2
  have hexp := four_exp_le (M := M) ht hδ (by
    convert hM using 2
    simp only [t]; ring)
  refine prob_ge_one_sub (t := {ω | t ≤ |empMean A U v β O c M ω - x|} ∪
    {ω | t ≤ |empMean A U v β 1 c M ω - y|}) (fun ω => ?_)
    ((measureReal_union_le _ _).trans (by linarith))
  by_cases hX : t ≤ |empMean A U v β O c M ω - x|
  · exact Or.inr (Or.inl hX)
  by_cases hY : t ≤ |empMean A U v β 1 c M ω - y|
  · exact Or.inr (Or.inr hY)
  left
  rw [not_le] at hX hY
  set a := empMean A U v β O c M ω
  set b := empMean A U v β 1 c M ω
  have hb : 7 / 8 * gap β v ≤ b := by
    have := (abs_lt.mp hY).1
    have : t ≤ gap β v / 8 := by
      simp only [t]
      have := mul_le_mul_of_nonneg_right hε1 hd.le
      linarith
    linarith
  have hb0 : 0 < b := by linarith
  have hgood : gap β v / 2 < b := by linarith
  refine ⟨hgood, ?_, ?_⟩
  · have hm : muHat A U v β O c M ω = a / b := by
      unfold muHat
      split_ifs with h
      · rfl
      · exact absurd hgood h
    have hr := abs_div_sub_div_le hy0 hb0 hxy hX.le hY.le
    have hr' : (1 + 6 / 5) * t / b ≤ 11 / 35 * ε := by
      rw [div_le_iff₀ hb0]
      simp only [t]
      nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 11 / 35 * ε)]
    rw [hm]
    calc ‖((a / b : ℝ) : ℂ) - thermalAvg (A + V) β O‖
        ≤ ‖((a / b : ℝ) : ℂ) - ((x / y : ℝ) : ℂ)‖ + ‖((x / y : ℝ) : ℂ) - thermalAvg (A + V) β O‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 11 / 35 * ε + 2 * ε / 15 := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add (hr.trans hr') (by rw [hmu]; exact T3)
      _ ≤ ε := by linarith
  · have hz : zHat A U v β K c M ω = C * Zr * b := rfl
    have hCy : C * Zr * y = G.trace.re := by simp only [y]; field_simp
    rw [hz]
    calc |C * Zr * b - Z| = |C * Zr * (b - y) + (G.trace.re - Z)| := by rw [← hCy]; ring_nf
      _ ≤ |C * Zr * (b - y)| + |G.trace.re - Z| := abs_add_le _ _
      _ ≤ C * Zr * t + ε / 16 * Z := by
          rw [abs_mul, abs_of_pos hCZr]
          exact add_le_add (mul_le_mul_of_nonneg_left hY.le hCZr.le) T2
      _ ≤ ε * Z := by
          have : C * Zr * t = ε / 8 * (C * Zr * gap β v) := by simp only [t]; ring
          rw [this]
          nlinarith [mul_le_mul_of_nonneg_left hCZ (by positivity : (0 : ℝ) ≤ ε / 8)]

/-- **I.i.d. samples exist**: the coordinates of the infinite product of `law β v K`. -/
theorem exists_samples {β : ℝ} (hβ : 0 < β) (v : Fin R → ℝ) (K : ℕ) :
    ∃ P : Measure (ℕ → Cfg R), IsProbabilityMeasure P ∧
      iIndepFun (fun i (ω : ℕ → Cfg R) => ω i) P ∧ ∀ i, P.map (fun ω => ω i) = law β v K := by
  have := isProbabilityMeasure_law (v := v) (K := K) hβ
  refine ⟨Measure.infinitePi fun _ => law β v K, inferInstance, ?_,
    fun i => Measure.infinitePi_map_eval _ i⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i => measurable_pi_apply i]
  simp only [Measure.infinitePi_map_eval]
  exact Measure.map_id

end Algorithm

/-! ## Arithmetic cost -/

section Cost

open ImpurityComplexity.Arith

/-- The configuration value `𝒞_X(r, a, τ) = Tr (X 𝒢(a, τ))`. -/
noncomputable def cfgValue (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (X : Matrix n n ℂ) (c : Cfg R) : ℂ :=
  (X * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace

variable {I : Type*} {S : Set (I → ℂ)}

/-- `C_K(x) = ∑_{r ≤ K} x^r / r!` from `x` in `4K + 1` steps. -/
lemma cost_expPartial {x : I → ℂ} (hx : x ∈ S) (K : ℕ) :
    Computes S {fun ι => ∑ r ∈ Finset.range (K + 1), x ι ^ r / (r.factorial : ℂ)}
      (4 * K + 1) := by
  let T : ℕ → Set (I → ℂ) := fun j => {fun ι => x ι ^ j / (j.factorial : ℂ),
    fun ι => ∑ r ∈ Finset.range (j + 1), x ι ^ r / (r.factorial : ℂ)}
  have e1 : (fun ι => x ι ^ 0 / ((Nat.factorial 0 : ℕ) : ℂ)) = fun _ => ((1 : ℚ) : ℂ) := by
    funext; simp
  have e2 : (fun ι => ∑ r ∈ Finset.range (0 + 1), x ι ^ r / (r.factorial : ℂ)) =
      fun _ => ((1 : ℚ) : ℂ) := by
    funext; simp
  have hstep : ∀ j, ∀ S', S ⊆ S' → T j ⊆ S' → Computes S' (T (j + 1)) 4 := by
    intro j S' hS hT
    have ht : (fun ι => x ι ^ j / (j.factorial : ℂ)) ∈ S' := hT (Set.mem_insert _ _)
    have hs : (fun ι => ∑ r ∈ Finset.range (j + 1), x ι ^ r / (r.factorial : ℂ)) ∈ S' :=
      hT (Set.mem_insert_of_mem _ rfl)
    have e3 : ∀ ι, x ι ^ j / (j.factorial : ℂ) * x ι * ((1 / (j + 1) : ℚ) : ℂ) =
        x ι ^ (j + 1) / ((j + 1).factorial : ℂ) := by
      intro ι
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have e4 : (fun ι => (∑ r ∈ Finset.range (j + 1), x ι ^ r / (r.factorial : ℂ)) +
        x ι ^ (j + 1) / ((j + 1).factorial : ℂ)) =
        fun ι => ∑ r ∈ Finset.range (j + 1 + 1), x ι ^ r / (r.factorial : ℂ) := by
      funext ι
      rw [Finset.sum_range_succ _ (j + 1)]
    refine ((cost_mul ht (hS hx)).bind fun S₁ s1 g1 =>
      (cost_rat (S := S₁) (1 / (j + 1) : ℚ)).bind fun S₂ s2 g2 =>
      (cost_mul (s2 (sub_single.mp g1)) (sub_single.mp g2)).bind fun S₃ s3 g3 =>
      ((cost_add (s3 (s2 (s1 hs))) (sub_single.mp g3)).union
        (Computes.of_subset (sub_single.mpr (sub_single.mp g3)) 0))).mono subset_rfl ?_
      le_rfl
    simp only [e3]
    rw [e4]
    exact Set.insert_subset_iff.mpr ⟨.inr rfl, sub_single.mpr (.inl rfl)⟩
  have h := (cost_rat (S := S) 1).bind fun S' s1 g1 => Computes.loop (T := T) K
    (Set.insert_subset_iff.mpr ⟨by rw [e1]; exact sub_single.mp g1,
      sub_single.mpr (by rw [e2]; exact sub_single.mp g1)⟩)
    fun j _ S'' s2 g2 => hstep j S'' (s1.trans s2) g2
  exact h.mono subset_rfl (sub_single.mpr (Set.mem_insert_of_mem _ rfl)) (by omega)

lemma ofReal_mul_add_star (w : ℝ) (z : ℂ) :
    (w : ℂ) * z + star ((w : ℂ) * z) = ((2 * (w * z.re) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp
  ring

/-- **Cost of the estimates.** On the instances `ω` with `Ȳ > d/2`, a branch-free program
    computes `μ̂` and `Ẑ` in `2M(T + 4) + 4K + 7` steps from the signs `wᵢ` and `βW`, given
    sub-programs of cost `T` for the configuration values `𝒞_O(cᵢ)` and `𝒞_I(cᵢ)`. -/
theorem cost_ctqmc [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian) (U : Fin R → Matrix n n ℂ)
    (v : Fin R → ℝ) {β : ℝ} (hβ : 0 < β) (O : Matrix n n ℂ) (K : ℕ) {Ω : Type*}
    (c : ℕ → Ω → Cfg R) (M T : ℕ)
    {S : Set ({ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℂ)}
    (hw : ∀ i < M, (fun ω => ((sgn v (c i ω.1).1 (c i ω.1).2.1 : ℝ) : ℂ)) ∈ S)
    (hx : (fun _ => ((β * totalWeight v : ℝ) : ℂ)) ∈ S)
    (hO : ∀ i < M, Computes S {fun ω => cfgValue A U β O (c i ω.1)} T)
    (h1 : ∀ i < M, Computes S {fun ω => cfgValue A U β 1 (c i ω.1)} T) :
    Computes S {fun ω => (muHat A U v β O c M ω.1 : ℂ), fun ω => (zHat A U v β K c M ω.1 : ℂ)}
      (2 * M * (T + 4) + 4 * K + 7) := by
  have hZr : 0 < (heat A (β : ℂ)).trace.re := (partition_pos hA hβ.le).1
  have hd : 0 < gap β v := by unfold gap; positivity
  have hM : ∀ ω : {ω // gap β v / 2 < empMean A U v β 1 c M ω}, M ≠ 0 := by
    rintro ⟨ω, hω⟩ rfl
    simp only [empMean, sampleMean, Finset.range_zero, Finset.sum_empty, zero_div] at hω
    linarith
  set f : Matrix n n ℂ → ℕ → {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℂ :=
    fun X i ω => ((sgn v (c i ω.1).1 (c i ω.1).2.1 : ℝ) : ℂ) * cfgValue A U β X (c i ω.1) +
      star (((sgn v (c i ω.1).1 (c i ω.1).2.1 : ℝ) : ℂ) * cfgValue A U β X (c i ω.1))
  have hterm : ∀ X : Matrix n n ℂ,
      (∀ i < M, Computes S {fun ω => cfgValue A U β X (c i ω.1)} T) →
      ∀ i ∈ Finset.range M, Computes S {f X i} (T + 3) := by
    intro X hX i hi
    have hi' := Finset.mem_range.mp hi
    exact (hX i hi').bind fun S₁ s1 g1 =>
      (cost_mul (s1 (hw i hi')) (sub_single.mp g1)).bind fun S₂ s2 g2 =>
      (Computes.op (Op.conj (sub_single.mp g2))).bind fun S₃ s3 g3 =>
      cost_add (s3 (sub_single.mp g2)) (sub_single.mp g3)
  have hsum : ∀ X ω, (∑ i ∈ Finset.range M, f X i ω) =
      ((2 * M * (heat A (β : ℂ)).trace.re * empMean A U v β X c M ω.1 : ℝ) : ℂ) := by
    intro X ω
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM ω)
    have : (2 * M * (heat A (β : ℂ)).trace.re * empMean A U v β X c M ω.1 : ℝ) =
        ∑ i ∈ Finset.range M,
        2 * (sgn v (c i ω.1).1 (c i ω.1).2.1 * (cfgValue A U β X (c i ω.1)).re) := by
      rw [empMean, sampleMean, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sample, cfgValue]
      field_simp [hZr.ne']
    rw [this, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => ofReal_mul_add_star _ _
  have hne : ∀ ω, (∑ i ∈ Finset.range M, f 1 i ω) ≠ 0 := by
    intro ω
    rw [hsum, Complex.ofReal_ne_zero]
    have hY : 0 < empMean A U v β 1 c M ω.1 := by linarith [ω.2]
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hM ω))
    exact (mul_pos (mul_pos (mul_pos two_pos hM0) hZr) hY).ne'
  have hsO := cost_sum (Finset.range M) (hterm O hO)
  have hs1 := cost_sum (Finset.range M) (hterm 1 h1)
  rw [Finset.card_range] at hsO hs1
  refine (hsO.bind fun S₁ s1 g1 => (hs1.mono s1 subset_rfl le_rfl).bind fun S₂ s2 g2 =>
    (Computes.op (Op.div (s2 (sub_single.mp g1)) (sub_single.mp g2) hne)).bind fun S₃ s3 g3 =>
    (cost_expPartial (s3 (s2 (s1 hx))) K).bind fun S₄ s4 g4 =>
    (cost_rat (S := S₄) (1 / (2 * M) : ℚ)).bind fun S₅ s5 g5 =>
    (cost_mul (s5 (s4 (s3 (sub_single.mp g2)))) (sub_single.mp g5)).bind fun S₆ s6 g6 =>
    (cost_mul (s6 (s5 (sub_single.mp g4))) (sub_single.mp g6)).union
      (Computes.of_subset (sub_single.mpr (s6 (s5 (s4 (sub_single.mp g3))))) 0)).mono
    subset_rfl (Set.insert_subset_iff.mpr ⟨.inr ?_, sub_single.mpr (.inl ?_)⟩)
    (le_of_eq (by ring))
  · funext ω
    have hω := ω.2
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hM ω))
    rw [hsum, hsum, ← Complex.ofReal_div]
    congr 1
    unfold muHat
    split_ifs with h
    · exact (mul_div_mul_left _ _ (by positivity)).symm
    · exact absurd hω h
  · funext ω
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM ω)
    have hC : (∑ r ∈ Finset.range (K + 1), ((β * totalWeight v : ℝ) : ℂ) ^ r /
        (r.factorial : ℂ)) = ((expPartial K (β * totalWeight v) : ℝ) : ℂ) := by
      simp [expPartial]
    have hq : (((1 / (2 * M) : ℚ)) : ℂ) = ((1 / (2 * M) : ℝ) : ℂ) := by simp
    rw [hsum, hC, hq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    simp only [zHat]
    field_simp

end Cost

end ImpurityComplexity.CTQMC
