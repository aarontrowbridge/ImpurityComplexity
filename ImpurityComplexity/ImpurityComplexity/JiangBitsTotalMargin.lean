import ImpurityComplexity.JiangCostTotal
import ImpurityComplexity.JiangBitsModel

/-!
# The comparisons of the sampling have a margin

The configurations are drawn by comparisons of uniform random numbers with cumulative weights and
with each other. `Decides ν s y`: the numbers `s` and `y` differ by more than `2 ν`, so
approximations of both to accuracy `ν` compare in the same way. `margin_prob`: all comparisons that
the drawing of the configurations reads have this property, except with a probability proportional
to `ν`. The total weight of the insertions is zero, and then no index is drawn, or bounded below for
models with `B` bits (`Inst.Bits.wt_lower`). `Margins.same`: counting and sorting with the
approximations then gives the same order, indices and positions of the jump times.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open MeasureTheory CTQMC Set BD
open scoped ENNReal

/-- **A comparison with a margin.** `s` and `y` differ by more than `2 ν`; hence any numbers within
    `ν` of them compare in the same way. -/
def Decides (ν s y : ℝ) : Prop :=
  2 * ν < |s - y| ∧ ∀ s' y' : ℝ, |s' - s| ≤ ν → |y' - y| ≤ ν → (s' < y' ↔ s < y)

lemma decides_of_lt {ν s y : ℝ} (h : 2 * ν < |s - y|) : Decides ν s y := by
  refine ⟨h, fun s' y' h1 h2 => ?_⟩
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  rcases lt_abs.mp h with h | h
  · exact ⟨fun h' => by linarith, fun h' => by linarith⟩
  · exact ⟨fun h' => by linarith, fun h' => by linarith⟩

/-! ## Single comparisons -/

lemma unif01_close {Q t : ℝ} (hQ : 0 < Q) (s : ℝ) :
    unif01 {u | |s - u * Q| ≤ t} ≤ ENNReal.ofReal (2 * t / Q) := by
  have hsub : {u : ℝ | |s - u * Q| ≤ t} ⊆ Icc ((s - t) / Q) ((s + t) / Q) := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_le.mp (show |s - u * Q| ≤ t from hu)
    exact ⟨(div_le_iff₀ hQ).mpr (by linarith), (le_div_iff₀ hQ).mpr (by linarith)⟩
  refine (measure_mono hsub).trans ((Measure.restrict_apply_le _ _).trans ?_)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

variable {κ : Type*}

/-- A comparison of one random number, scaled by `Q`, with a fixed number. -/
lemma uni_close {Q t : ℝ} (hQ : 0 < Q) (s : ℝ) (e : RIdx κ) :
    uniLaw κ {u | |s - u e * Q| ≤ t} ≤ ENNReal.ofReal (2 * t / Q) := by
  have hA : MeasurableSet {x : ℝ | |s - x * Q| ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  have h := (measurePreserving_eval_infinitePi (fun _ : RIdx κ => unif01) e).measure_preimage
    hA.nullMeasurableSet
  exact h.le.trans (unif01_close hQ s)

/-- A comparison of two random numbers. -/
lemma uni_tie {t : ℝ} {e e' : RIdx κ} (h : e ≠ e') :
    uniLaw κ {u | |u e - u e'| ≤ t} ≤ ENNReal.ofReal (2 * t) := by
  let E : Fin 2 ↪ RIdx κ := ⟨![e, e'], fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have h1 := map_coords (ι := RIdx κ) E
  have hm : Measurable fun (w : RIdx κ → ℝ) (l : Fin 2) => w (E l) :=
    Measurable.of_eval fun l => measurable_pi_apply (E l)
  have hA : MeasurableSet {x : ℝ × ℝ | |x.1 - x.2| ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  have hB : MeasurableSet {g : Fin 2 → ℝ | |g 0 - g 1| ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  have e1 : uniLaw κ {u | |u e - u e'| ≤ t} =
      (Measure.pi fun _ : Fin 2 => unif01) {g | |g 0 - g 1| ≤ t} := by
    rw [← h1, Measure.map_apply hm hB]; rfl
  have e2 : (Measure.pi fun _ : Fin 2 => unif01) {g | |g 0 - g 1| ≤ t} =
      (unif01.prod unif01) {x | |x.1 - x.2| ≤ t} :=
    (measurePreserving_finTwoArrow unif01).measure_preimage hA.nullMeasurableSet
  rw [e1, e2, Measure.prod_apply hA]
  calc ∫⁻ x, unif01 (Prod.mk x ⁻¹' {x | |x.1 - x.2| ≤ t}) ∂unif01
      ≤ ∫⁻ _x, ENNReal.ofReal (2 * t) ∂unif01 := lintegral_mono fun x => by
        have := unif01_close (t := t) one_pos x
        simpa using this
    _ = _ := by simp

lemma meas_biUnion_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    {A : ι → Set α} {n : ℕ} (hs : s.card ≤ n) {x : ℝ≥0∞} (h : ∀ i ∈ s, μ (A i) ≤ x) :
    μ (⋃ i ∈ s, A i) ≤ n * x := by
  refine (measure_biUnion_finset_le s A).trans ((Finset.sum_le_card_nsmul s _ x h).trans ?_)
  rw [nsmul_eq_mul]
  gcongr

/-! ## All comparisons -/

section Draw
variable {R : ℕ}

/-- The order of a drawn configuration is at most `K`. -/
lemma cfgOf_le (β : ℝ) (v : Fin R → ℝ) (K : ℕ) (w : RCrd → ℝ) : (cfgOf β v K w).1 ≤ K := by
  unfold cfgOf
  split_ifs with h
  · exact h.1
  · exact Nat.zero_le _

/-- Without insertions the order is zero. -/
lemma cfgOf_zero {β : ℝ} {v : Fin R → ℝ} (h : totalWeight v = 0) (K : ℕ) {w : RCrd → ℝ}
    (hw : w none ≤ 1) : (cfgOf β v K w).1 = 0 := by
  have h1 : expPartial K (β * totalWeight v) = 1 := by
    rw [h, mul_zero, expPartial, Finset.sum_range_succ']; simp
  have h2 : ordOf β v K w = 0 := by
    rw [ordOf, pick, h1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have h3 : ∑ j ∈ Finset.range (i + 1), ordWt β v j = 1 := by
      rw [Finset.sum_range_succ']; simp [ordWt, h]
    rw [h3]; linarith
  have h4 : ∀ hlt : (cfgOf β v K w).1 ≤ ordOf β v K w, (cfgOf β v K w).1 = 0 := fun hlt => by omega
  refine h4 ?_
  unfold cfgOf
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- **The comparisons that are read have a margin.** For each of the configurations `j < Ms` of the
    monomials in `F`: the comparisons of the random number for the order with the cumulative weights
    of the orders, those of the random numbers for the indices of its insertions with the cumulative
    weights of the indices, and those among the random numbers for its jump times. -/
def Margins (β : ℝ) (v : Fin R → ℝ) (K : ℕ) (F : Finset (Finset κ)) (Ms : ℕ) (ν : ℝ)
    (u : RIdx κ → ℝ) : Prop :=
  ∀ S ∈ F, ∀ j < Ms,
    (∀ r ≤ K, Decides ν (∑ i ∈ Finset.range (r + 1), ordWt β v i)
      (u ((S, 0), j, none) * expPartial K (β * totalWeight v))) ∧
    (∀ l < (smpOf β v K u (S, 0) j).1, ∀ b < R, Decides ν (∑ i ∈ Finset.range (b + 1), indWt v i)
      (u ((S, 0), j, some (false, l)) * totalWeight v)) ∧
    ∀ l < (smpOf β v K u (S, 0) j).1, ∀ l' < (smpOf β v K u (S, 0) j).1, l ≠ l' →
      Decides ν (u ((S, 0), j, some (true, l))) (u ((S, 0), j, some (true, l')))

/-- **The probability that some comparison has no margin.** -/
theorem margin_prob {β : ℝ} (hβ : 0 < β) {v : Fin R → ℝ} {K Ms Z : ℕ} {F : Finset (Finset κ)}
    (hZ : 1 ≤ Z) (hF : F.card ≤ Z) (hMs : Ms ≤ Z) (hK : K ≤ Z) (hK1 : K + 1 ≤ Z ^ 2)
    (hR : R ≤ Z ^ 2) {ν w : ℝ} (hν : 0 ≤ ν) (hw : 0 < w) (hw1 : w ≤ 1)
    (hv : totalWeight v = 0 ∨ w ≤ totalWeight v) :
    (uniLaw κ).real {u | (∀ e, u e ∈ Icc (0 : ℝ) 1) ∧ ¬ Margins β v K F Ms ν u} ≤
      3 * (Z : ℝ) ^ 5 * (4 * ν / w) := by
  have hW0 := totalWeight_nonneg v
  have hCK : 1 ≤ expPartial K (β * totalWeight v) := by
    rw [expPartial, Finset.sum_range_succ']
    have : 0 ≤ ∑ k ∈ Finset.range K, (β * totalWeight v) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    simpa using this
  set x : ℝ≥0∞ := ENNReal.ofReal (4 * ν / w) with hx
  have hxQ : ∀ {Q : ℝ}, w ≤ Q → ENNReal.ofReal (2 * (2 * ν) / Q) ≤ x := fun hQ =>
    ENNReal.ofReal_le_ofReal (by rw [show 2 * (2 * ν) = 4 * ν by ring]; gcongr)
  have hx1 : ENNReal.ofReal (2 * (2 * ν)) ≤ x := by simpa using hxQ hw1
  let O : Finset κ → ℕ → ℕ → Set (RIdx κ → ℝ) := fun S j r =>
    {u | |∑ i ∈ Finset.range (r + 1), ordWt β v i -
      u ((S, 0), j, none) * expPartial K (β * totalWeight v)| ≤ 2 * ν}
  let J : Finset κ → ℕ → ℕ → ℕ → Set (RIdx κ → ℝ) := fun S j l b =>
    {u | w ≤ totalWeight v ∧ |∑ i ∈ Finset.range (b + 1), indWt v i -
      u ((S, 0), j, some (false, l)) * totalWeight v| ≤ 2 * ν}
  let T : Finset κ → ℕ → ℕ → ℕ → Set (RIdx κ → ℝ) := fun S j l l' =>
    {u | l ≠ l' ∧ |u ((S, 0), j, some (true, l)) - u ((S, 0), j, some (true, l'))| ≤ 2 * ν}
  have hsub : {u : RIdx κ → ℝ | (∀ e, u e ∈ Icc (0 : ℝ) 1) ∧ ¬ Margins β v K F Ms ν u} ⊆
      ⋃ S ∈ F, ⋃ j ∈ Finset.range Ms, ((⋃ r ∈ Finset.range (K + 1), O S j r) ∪
        ((⋃ l ∈ Finset.range K, ⋃ b ∈ Finset.range R, J S j l b) ∪
          ⋃ l ∈ Finset.range K, ⋃ l' ∈ Finset.range K, T S j l l')) := by
    rintro u ⟨hu, hm⟩
    by_contra hc
    refine hm fun S hS j hj => ?_
    simp only [mem_iUnion, not_exists, mem_union, Finset.mem_range, not_or] at hc
    obtain ⟨c1, c2, c3⟩ := hc S hS j hj
    have hle : (smpOf β v K u (S, 0) j).1 ≤ K := cfgOf_le _ _ _ _
    refine ⟨fun r hr => decides_of_lt (not_le.mp (c1 r (by omega))), fun l hl b hb => ?_,
      fun l hl l' hl' hne => ?_⟩
    · rcases hv with hv | hv
      · exact absurd hl (by
          rw [show (smpOf β v K u (S, 0) j).1 = 0 from cfgOf_zero hv K (hu _).2]; omega)
      · exact decides_of_lt (not_le.mp fun h => c2 l (by omega) b hb ⟨hv, h⟩)
    · exact decides_of_lt (not_le.mp fun h => c3 l (by omega) l' (by omega) ⟨hne, h⟩)
  have hO : ∀ S j r, uniLaw κ (O S j r) ≤ x := fun S j r =>
    (uni_close (by linarith) _ _).trans (hxQ (hw1.trans hCK))
  have hJ : ∀ S j l b, uniLaw κ (J S j l b) ≤ x := fun S j l b => by
    by_cases h : w ≤ totalWeight v
    · exact (measure_mono (show J S j l b ⊆ {u | |∑ i ∈ Finset.range (b + 1), indWt v i -
        u ((S, 0), j, some (false, l)) * totalWeight v| ≤ 2 * ν} from fun u hu => hu.2)).trans
        ((uni_close (hw.trans_le h) _ _).trans (hxQ h))
    · rw [show J S j l b = ∅ from eq_empty_of_forall_notMem fun u hu => h hu.1, measure_empty]
      exact zero_le
  have hT : ∀ S j l l', uniLaw κ (T S j l l') ≤ x := fun S j l l' => by
    by_cases h : l = l'
    · rw [show T S j l l' = ∅ from eq_empty_of_forall_notMem fun u hu => hu.1 h, measure_empty]
      exact zero_le
    · exact (measure_mono (show T S j l l' ⊆ {u | |u ((S, 0), j, some (true, l)) -
        u ((S, 0), j, some (true, l'))| ≤ 2 * ν} from fun u hu => hu.2)).trans
        ((uni_tie fun hc => h (by simpa using hc)).trans hx1)
  have hone : ∀ S j, uniLaw κ ((⋃ r ∈ Finset.range (K + 1), O S j r) ∪
        ((⋃ l ∈ Finset.range K, ⋃ b ∈ Finset.range R, J S j l b) ∪
          ⋃ l ∈ Finset.range K, ⋃ l' ∈ Finset.range K, T S j l l')) ≤
      ((Z ^ 2 : ℕ) : ℝ≥0∞) * x + ((Z : ℝ≥0∞) * (((Z ^ 2 : ℕ) : ℝ≥0∞) * x) +
        (Z : ℝ≥0∞) * ((Z : ℝ≥0∞) * x)) := fun S j => by
    refine (measure_union_le _ _).trans (add_le_add ?_ ((measure_union_le _ _).trans
      (add_le_add ?_ ?_)))
    · exact meas_biUnion_le _ _ (by rwa [Finset.card_range]) fun r _ => hO S j r
    · exact meas_biUnion_le _ _ (by rwa [Finset.card_range]) fun l _ =>
        meas_biUnion_le _ _ (by rwa [Finset.card_range]) fun b _ => hJ S j l b
    · exact meas_biUnion_le _ _ (by rwa [Finset.card_range]) fun l _ =>
        meas_biUnion_le _ _ (by rwa [Finset.card_range]) fun l' _ => hT S j l l'
  have hall := (measure_mono hsub).trans (meas_biUnion_le (uniLaw κ) F hF fun S _ =>
    meas_biUnion_le (n := Z) (uniLaw κ) (Finset.range Ms) (by rwa [Finset.card_range])
      fun j _ => hone S j)
  have hfin : (Z : ℝ≥0∞) * ((Z : ℝ≥0∞) * (((Z ^ 2 : ℕ) : ℝ≥0∞) * x +
      ((Z : ℝ≥0∞) * (((Z ^ 2 : ℕ) : ℝ≥0∞) * x) + (Z : ℝ≥0∞) * ((Z : ℝ≥0∞) * x)))) ≤
        ENNReal.ofReal (3 * (Z : ℝ) ^ 5 * (4 * ν / w)) := by
    have e1 : (Z : ℝ≥0∞) * ((Z : ℝ≥0∞) * (((Z ^ 2 : ℕ) : ℝ≥0∞) * x +
        ((Z : ℝ≥0∞) * (((Z ^ 2 : ℕ) : ℝ≥0∞) * x) + (Z : ℝ≥0∞) * ((Z : ℝ≥0∞) * x)))) =
          ((Z * (Z * (Z ^ 2 + (Z * Z ^ 2 + Z * Z))) : ℕ) : ℝ≥0∞) * x := by push_cast; ring
    have h1 : Z * (Z * (Z ^ 2 + (Z * Z ^ 2 + Z * Z))) ≤ 3 * Z ^ 5 := by
      have : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
      calc Z * (Z * (Z ^ 2 + (Z * Z ^ 2 + Z * Z))) = 2 * Z ^ 4 + Z ^ 5 := by ring
        _ ≤ _ := by omega
    rw [e1, ENNReal.ofReal_mul (by positivity), ← hx]
    gcongr
    rw [show 3 * (Z : ℝ) ^ 5 = ((3 * Z ^ 5 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    exact_mod_cast h1
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hall.trans hfin)).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- The random numbers lie in `[0, 1]`. -/
lemma unit_ae [Countable (RIdx κ)] : ∀ᵐ u ∂uniLaw κ, ∀ e, u e ∈ Icc (0 : ℝ) 1 := by
  refine ae_all_iff.mpr fun e => ?_
  have h1 : ∀ᵐ x ∂unif01, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  exact (measurePreserving_eval_infinitePi (fun _ : RIdx κ => unif01)
    e).quasiMeasurePreserving.ae h1

/-- **Rounded comparisons give the same configuration.** Let all comparisons that are read have the
    margin `ν`. If the cumulative weights `a`, `q`, the scaled random numbers `y`, `z l` and the
    random numbers `t l` for the times are known to accuracy `ν`, then counting and sorting with the
    approximations gives the order, the indices of all insertions, and the positions of all jump
    times of the exact configuration. -/
theorem Margins.same {β : ℝ} {v : Fin R → ℝ} {K Ms : ℕ} {F : Finset (Finset κ)} {ν : ℝ}
    {u : RIdx κ → ℝ} (h : Margins β v K F Ms ν u) {S : Finset κ} (hS : S ∈ F) {j : ℕ} (hj : j < Ms)
    {a q z : ℕ → ℝ} {y : ℝ} {t : RCrd → ℝ}
    (ha : ∀ r ≤ K, |a r - ∑ i ∈ Finset.range (r + 1), ordWt β v i| ≤ ν)
    (hy : |y - u ((S, 0), j, none) * expPartial K (β * totalWeight v)| ≤ ν)
    (hq : ∀ b < R, |q b - ∑ i ∈ Finset.range (b + 1), indWt v i| ≤ ν)
    (hz : ∀ l < (smpOf β v K u (S, 0) j).1,
      |z l - u ((S, 0), j, some (false, l)) * totalWeight v| ≤ ν)
    (ht : ∀ l < (smpOf β v K u (S, 0) j).1,
      |t (some (true, l)) - u ((S, 0), j, some (true, l))| ≤ ν) :
    ((Finset.range (K + 1)).filter fun r => a r < y).card =
        ordOf β v K (fun e => u ((S, 0), j, e)) ∧
      (∀ l < (smpOf β v K u (S, 0) j).1, ((Finset.range R).filter fun b => q b < z l).card =
        indOf v (fun e => u ((S, 0), j, e)) l) ∧
      ∀ l, posOf (smpOf β v K u (S, 0) j).1 t l =
        posOf (smpOf β v K u (S, 0) j).1 (fun e => u ((S, 0), j, e)) l := by
  obtain ⟨h1, h2, h3⟩ := h S hS j hj
  refine ⟨?_, fun l hl => ?_, fun l => ?_⟩
  · exact congrArg _ (Finset.filter_congr fun r hr => by
      have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact (h1 r hr').2 _ _ (ha r hr') hy)
  · exact congrArg _ (Finset.filter_congr fun b hb => by
      have hb' := Finset.mem_range.mp hb
      exact (h2 l hl b hb').2 _ _ (hq b hb') (hz l hl))
  · set r := (smpOf β v K u (S, 0) j).1
    have hlt : ∀ a b : Fin r, t (some (true, (a : ℕ))) < t (some (true, (b : ℕ))) ↔
        u ((S, 0), j, some (true, (a : ℕ))) < u ((S, 0), j, some (true, (b : ℕ))) := fun a b => by
      by_cases hab : a = b
      · subst hab; simp
      · exact (h3 a a.2 b b.2 fun hc => hab (Fin.ext hc)).2 _ _ (ht a a.2) (ht b b.2)
    have hle : ∀ a b : Fin r, t (some (true, (a : ℕ))) ≤ t (some (true, (b : ℕ))) ↔
        u ((S, 0), j, some (true, (a : ℕ))) ≤ u ((S, 0), j, some (true, (b : ℕ))) := fun a b => by
      rw [← not_lt, ← not_lt, hlt b a]
    have e : Tuple.sortDesc (fun i : Fin r => t (some (true, (i : ℕ)))) =
        Tuple.sortDesc (fun i : Fin r => u ((S, 0), j, some (true, (i : ℕ)))) := by
      rw [Tuple.eq_sortDesc_iff]
      obtain ⟨b1, b2⟩ := (Tuple.eq_sortDesc_iff
        (f := fun i : Fin r => t (some (true, (i : ℕ))))
        (σ := Tuple.sortDesc fun i : Fin r => t (some (true, (i : ℕ))))).mp rfl
      refine ⟨fun a b hab => (hle _ _).mp (b1 hab), fun a b hab hf => b2 hab ?_⟩
      exact le_antisymm ((hle _ _).mpr hf.le) ((hle _ _).mpr hf.ge)
    unfold posOf
    split_ifs
    · rw [e]
    · rfl

end Draw

/-! ## The total weight -/

/-- **The total weight of the insertions** of a model with `B` bits is zero or not small. -/
lemma Inst.Bits.wt_lower {B m L Z : ℕ} {I : Inst m L} (h : I.Bits B) (hZ : 2 ≤ Z) (hL : L + 1 ≤ Z)
    {τ : DType m L} {ω : ℝ} (hτ : τ.Fits I.D ω) : totalWeight (DType.form hτ).vw = 0 ∨
      ((2 : ℝ) ^ lowE B Z)⁻¹ ≤ totalWeight (DType.form hτ).vw := by
  by_cases h0 : ∀ b, (DType.form hτ).vw b = 0
  · left; simp [totalWeight, h0]
  right
  push Not at h0
  obtain ⟨b, hb⟩ := h0
  have hs : ((DType.form hτ).ix b).1 ∈ (DType.form hτ).shell := by
    by_contra hc; exact hb (by rw [DarkForm.vw, ite_eq_right hc])
  have hv : (DType.form hτ).vw b = (DType.form hτ).rb ((DType.form hτ).ix b).1 := by
    rw [DarkForm.vw, ite_eq_left hs]
  have hz : τ.zr ((DType.form hτ).ix b).1 ≠ true := fun hc => hb (by
    rw [hv]; exact (hτ.zr _).mpr hc)
  have h1 := h.rb_lower hZ hL hτ _ hz
  have h2 : (DType.form hτ).rb ((DType.form hτ).ix b).1 ^ 2 = ∑ k : Fin (L - τ.a),
      ‖bathMat I.D (τ.basis I.D) (lo τ.le ((DType.form hτ).ix b).1) (hi τ.a k)‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← h2] at h1
  have h3 := (DType.form hτ).rb_nonneg ((DType.form hτ).ix b).1
  have h4 : ((2 : ℝ) ^ lowE B Z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h5 : (0 : ℝ) < ((2 : ℝ) ^ lowE B Z)⁻¹ := by positivity
  have h6 : ((2 : ℝ) ^ lowE B Z)⁻¹ ≤ (DType.form hτ).rb ((DType.form hτ).ix b).1 := by
    by_contra hc; nlinarith
  refine h6.trans ?_
  rw [← hv]
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun b => |(DType.form hτ).vw b|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ b))

end ImpurityComplexity.Jiang
