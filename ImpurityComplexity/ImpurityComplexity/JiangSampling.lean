import ImpurityComplexity.JiangTheoremFive
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Drawing the configurations from uniform random numbers

The configurations of the Monte Carlo runs are obtained from independent uniform random numbers in
`[0, 1]` by comparisons (`cfgOf`): the order `r` and the insertion indices by comparing with
cumulative weights, the jump times as `β` times the uniform numbers in decreasing order.
`map_sortDesc`: decreasing rearrangement maps the cube to the uniform law on the ordered simplex.
`map_cfgOf`: the law of `cfgOf` is `law β v K`. `map_smpOf`: one product of uniform measures gives
all runs of all monomials with the law `cfgLaw`.
-/

namespace ImpurityComplexity.CTQMC

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def unif01 : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unif01 := ⟨by simp [unif01]⟩

/-! ## Sorting -/

section Sorting

variable {r : ℕ}

/-- The strictly decreasing points of the unit cube. -/
def strictSimplex (r : ℕ) : Set (Fin r → ℝ) := {u | (∀ i, u i ∈ Icc (0 : ℝ) 1) ∧ StrictAnti u}

lemma measurableSet_strictSimplex : MeasurableSet (strictSimplex r) := by
  have : strictSimplex r = (⋂ i, {u : Fin r → ℝ | u i ∈ Icc (0 : ℝ) 1}) ∩
      ⋂ i, ⋂ j, ⋂ (_ : i < j), {u : Fin r → ℝ | u j < u i} := by
    ext u; simp [strictSimplex, StrictAnti]
  rw [this]
  exact (MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Icc).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))

lemma volume_tie {i j : Fin r} (h : i ≠ j) : volume {u : Fin r → ℝ | u i = u j} = 0 := by
  let s : Submodule ℝ (Fin r → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i - LinearMap.proj j)
  have hs : s ≠ ⊤ := fun ht => by
    have h1 : (Pi.single i 1 : Fin r → ℝ) ∈ s := ht ▸ Submodule.mem_top
    simp [s, Pi.single_eq_of_ne h.symm] at h1
  have e : {u : Fin r → ℝ | u i = u j} = (s : Set (Fin r → ℝ)) := by
    ext u; simp [s, sub_eq_zero]
  rw [e]; exact Measure.addHaar_submodule volume s hs

/-- The ordered simplex and the strictly decreasing points differ by a null set. -/
lemma strictSimplex_ae : (simplex r 1 : Set (Fin r → ℝ)) =ᵐ[volume] strictSimplex r := by
  have h0 : volume (⋃ i : Fin r, ⋃ j : Fin r, ⋃ (_ : i ≠ j), {u : Fin r → ℝ | u i = u j}) = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun h =>
      volume_tie h
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with u hu
  simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hu
  refine ⟨fun h => ⟨fun i => ⟨(h i).1, (h i).2.1⟩, fun i j hij => ?_⟩,
    fun h i => ⟨(h.1 i).1, (h.1 i).2, fun j hij => h.2.antitone hij⟩⟩
  exact lt_of_le_of_ne ((h i).2.2 j hij.le) fun e => hu i j hij.ne e.symm

/-- Permuting the coordinates preserves the volume. -/
lemma volume_comp_perm (σ : Equiv.Perm (Fin r)) {A : Set (Fin r → ℝ)} (hA : MeasurableSet A) :
    volume {u : Fin r → ℝ | u ∘ σ ∈ A} = volume A := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) σ).symm
  have e : {u : Fin r → ℝ | u ∘ σ ∈ A} =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) σ).symm ⁻¹' A := by
    ext u; rfl
  rw [e]; exact h.measure_preimage hA.nullMeasurableSet

lemma comp_sortDesc_eq {u : Fin r → ℝ} {σ : Equiv.Perm (Fin r)} (h : Antitone (u ∘ σ)) :
    u ∘ Tuple.sortDesc u = u ∘ σ :=
  Tuple.unique_antitone (Tuple.antitone_sortDesc u) h

/-- The decreasing rearrangement is measurable. -/
lemma measurable_sortDesc : Measurable fun u : Fin r → ℝ => u ∘ Tuple.sortDesc u := by
  intro A hA
  have hm : ∀ σ : Equiv.Perm (Fin r), Measurable fun u : Fin r → ℝ => u ∘ σ := fun σ =>
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  have e : (fun u : Fin r → ℝ => u ∘ Tuple.sortDesc u) ⁻¹' A =
      ⋃ σ : Equiv.Perm (Fin r), {u | Antitone (u ∘ σ)} ∩ (fun u => u ∘ σ) ⁻¹' A := by
    ext u
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun h => ⟨_, Tuple.antitone_sortDesc u, h⟩, ?_⟩
    rintro ⟨σ, h1, h2⟩
    rwa [comp_sortDesc_eq h1]
  rw [e]
  refine MeasurableSet.iUnion fun σ => MeasurableSet.inter ?_ (hm σ hA)
  have : {u : Fin r → ℝ | Antitone (u ∘ σ)} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {u : Fin r → ℝ | u (σ j) ≤ u (σ i)} := by
    ext u; simp [Antitone]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

/-- The jump times: `β` times the uniform numbers in decreasing order. -/
noncomputable def timesOf (β : ℝ) (u : Fin r → ℝ) : Fin r → ℝ := fun l => β * u (Tuple.sortDesc u l)

lemma measurable_timesOf (β : ℝ) : Measurable (timesOf (r := r) β) :=
  Measurable.of_eval fun l =>
    ((measurable_pi_apply l).comp measurable_sortDesc).const_mul β

/-- **Order statistics.** For independent uniform numbers in `[0, 1]`, `β` times their decreasing
    rearrangement is uniformly distributed on the ordered simplex `Ω_r(β)`. -/
theorem map_sortDesc (r : ℕ) {β : ℝ} (hβ : 0 < β) :
    (Measure.pi fun _ : Fin r => unif01).map (timesOf β) = unif r β := by
  have h1 := isProbabilityMeasure_unif r hβ
  have h2 : IsProbabilityMeasure ((Measure.pi fun _ : Fin r => unif01).map (timesOf β)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_timesOf β).aemeasurable).mpr inferInstance
  refine (Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr fun A hA => ?_)).symm
  rw [Measure.map_apply (measurable_timesOf β) hA]
  set A' : Set (Fin r → ℝ) := (fun u => β • u) ⁻¹' A ∩ strictSimplex r with hA'
  have hsm : Measurable fun u : Fin r → ℝ => β • u := measurable_const_smul β
  have hA'm : MeasurableSet A' := (hsm hA).inter measurableSet_strictSimplex
  -- the left side is `r!` times the volume of `A'`
  have e1 : unif r β A = (r.factorial : ℝ≥0∞) * volume A' := by
    have hs : (fun u : Fin r → ℝ => β • u) ⁻¹' simplex r β = simplex r 1 := by
      ext u
      simp only [simplex, mem_preimage, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
      refine forall_congr' fun i => and_congr (mul_nonneg_iff_of_pos_left hβ)
        (and_congr ?_ (forall₂_congr fun j _ => mul_le_mul_iff_right₀ hβ))
      rw [mul_le_iff_le_one_right hβ]
    have hv := Measure.addHaar_preimage_smul (volume : Measure (Fin r → ℝ)) hβ.ne' (A ∩ simplex r β)
    rw [preimage_inter, hs, Module.finrank_fin_fun, abs_of_pos (by positivity)] at hv
    have hae : volume ((fun u : Fin r → ℝ => β • u) ⁻¹' A ∩ simplex r 1) = volume A' :=
      measure_congr (Filter.EventuallyEqSet.rfl.inter strictSimplex_ae)
    rw [unif, _root_.smul_apply, Measure.restrict_apply hA, smul_eq_mul, ← hae, hv, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
  -- the preimage contains the `r!` disjoint permutations of `A'`
  set B : Equiv.Perm (Fin r) → Set (Fin r → ℝ) := fun σ => {u | u ∘ σ ∈ A'}
  have hBm : ∀ σ, MeasurableSet (B σ) := fun σ =>
    (Measurable.of_eval fun i => measurable_pi_apply (σ i)) hA'm
  have hBc : ∀ σ, B σ ⊆ Set.univ.pi fun _ => Icc (0 : ℝ) 1 := fun σ u hu i _ => by
    have := hu.2.1 (σ.symm i)
    simpa using this
  have hdisj : Pairwise (Function.onFun Disjoint B) := fun σ σ' hne => by
    rw [Function.onFun, Set.disjoint_left]
    intro u hu hu'
    refine hne (Equiv.ext fun i => ?_)
    have h3 : u ∘ σ = u ∘ σ' :=
      (comp_sortDesc_eq hu.2.2.antitone).symm.trans (comp_sortDesc_eq hu'.2.2.antitone)
    have hinj : Function.Injective u := by
      have h4 := hu.2.2.injective
      intro a b hab
      have := @h4 (σ.symm a) (σ.symm b) (by simpa using hab)
      exact σ.symm.injective this
    exact hinj (congrFun h3 i)
  have hB : ∀ σ, (Measure.pi fun _ : Fin r => unif01) (B σ) = volume A' := fun σ => by
    have e : (Measure.pi fun _ : Fin r => unif01) =
        (volume : Measure (Fin r → ℝ)).restrict (Set.univ.pi fun _ => Icc (0 : ℝ) 1) :=
      (Measure.restrict_pi_pi (fun _ => volume) fun _ => Icc (0 : ℝ) 1).symm
    rw [e, Measure.restrict_apply (hBm σ), inter_eq_left.mpr (hBc σ)]
    exact volume_comp_perm σ hA'm
  have hsub : (⋃ σ, B σ) ⊆ timesOf β ⁻¹' A := by
    intro u hu
    obtain ⟨σ, hu⟩ := mem_iUnion.mp hu
    have h3 := comp_sortDesc_eq hu.2.2.antitone
    have h4 : timesOf β u = β • (u ∘ σ) := by
      rw [← h3]; rfl
    rw [mem_preimage, h4]; exact hu.1
  calc unif r β A = (r.factorial : ℝ≥0∞) * volume A' := e1
    _ = ∑ σ : Equiv.Perm (Fin r), (Measure.pi fun _ : Fin r => unif01) (B σ) := by
        simp only [hB, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
    _ = (Measure.pi fun _ : Fin r => unif01) (⋃ σ, B σ) := by
        rw [measure_iUnion hdisj hBm, tsum_fintype]
    _ ≤ _ := measure_mono hsub

end Sorting

/-! ## Comparisons with cumulative weights -/

section Pick

/-- The number of cumulative sums `q_0 + ⋯ + q_i`, `i < n`, below `y`: the least `i` with
    `y ≤ q_0 + ⋯ + q_i`. -/
noncomputable def pick (q : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℕ :=
  ((Finset.range n).filter fun i => ∑ j ∈ Finset.range (i + 1), q j < y).card

lemma measurable_pick (q : ℕ → ℝ) (n : ℕ) : Measurable (pick q n) := by
  have : pick q n = fun y => ∑ i ∈ Finset.range n,
      if ∑ j ∈ Finset.range (i + 1), q j < y then 1 else 0 := by
    funext y; rw [pick, Finset.card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const

lemma pick_eq {q : ℕ → ℝ} (hq : ∀ i, 0 ≤ q i) {n i : ℕ} (hi : i < n) {y : ℝ}
    (h1 : ∑ j ∈ Finset.range i, q j < y) (h2 : y ≤ ∑ j ∈ Finset.range (i + 1), q j) :
    pick q n y = i := by
  have hm : ∀ {a b : ℕ}, a ≤ b → ∑ j ∈ Finset.range a, q j ≤ ∑ j ∈ Finset.range b, q j :=
    fun h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ => hq j
  have e : (Finset.range n).filter (fun k => ∑ j ∈ Finset.range (k + 1), q j < y) =
      Finset.range i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => ?_, fun h => ⟨by omega, (hm h).trans_lt h1⟩⟩
    by_contra hk
    exact absurd (h2.trans (hm (show i + 1 ≤ k + 1 by omega))) (not_le.mpr h.2)
  rw [pick, e, Finset.card_range]

/-- **Inversion of the cumulative weights**: `pick` returns `i` with probability at least
    `q_i / Q`. -/
lemma pick_prob {q : ℕ → ℝ} (hq : ∀ i, 0 ≤ q i) {n i : ℕ} (hi : i < n) {Q : ℝ} (hQ : 0 < Q)
    (hs : ∑ j ∈ Finset.range n, q j ≤ Q) :
    ENNReal.ofReal (q i / Q) ≤ unif01 {u | pick q n (u * Q) = i} := by
  set a := (∑ j ∈ Finset.range i, q j) / Q
  set c := (∑ j ∈ Finset.range (i + 1), q j) / Q
  have ha : 0 ≤ a := div_nonneg (Finset.sum_nonneg fun j _ => hq j) hQ.le
  have hc : c ≤ 1 := by
    rw [div_le_one hQ]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun j _ _ => hq j).trans hs
  have hac : c - a = q i / Q := by
    simp only [a, c]; rw [Finset.sum_range_succ]; ring
  have hsub : Ioc a c ⊆ {u | pick q n (u * Q) = i} := fun u hu =>
    pick_eq hq hi ((div_lt_iff₀ hQ).mp hu.1) ((le_div_iff₀ hQ).mp hu.2)
  calc ENNReal.ofReal (q i / Q) = unif01 (Ioc a c) := by
        rw [unif01, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr, Real.volume_Ioc,
          hac]
        exact fun u hu => ⟨ha.trans hu.1.le, hu.2.trans hc⟩
    _ ≤ _ := measure_mono hsub

end Pick

/-! ## One configuration -/

/-- The random numbers of one configuration: `none` for the order, `(false, j)` for the index and
    `(true, j)` for the time of insertion `j`. -/
abbrev RCrd := Option (Bool × ℕ)

section Config

variable {R : ℕ}

/-- The Poisson weights `(β W)^i / i!` of the orders. -/
noncomputable def ordWt (β : ℝ) (v : Fin R → ℝ) (i : ℕ) : ℝ :=
  (β * totalWeight v) ^ i / i.factorial

/-- The weights `|v_b|` of the insertion indices. -/
noncomputable def indWt (v : Fin R → ℝ) (i : ℕ) : ℝ := if h : i < R then |v ⟨i, h⟩| else 0

/-- **The order**: the least `r` with `u C_K ≤ ∑_{i ≤ r} (β W)^i / i!`. -/
noncomputable def ordOf (β : ℝ) (v : Fin R → ℝ) (K : ℕ) (w : RCrd → ℝ) : ℕ :=
  pick (ordWt β v) (K + 1) (w none * expPartial K (β * totalWeight v))

/-- **The index of insertion `j`**: the least `b` with `u_j W ≤ ∑_{i ≤ b} |v_i|`. -/
noncomputable def indOf (v : Fin R → ℝ) (w : RCrd → ℝ) (j : ℕ) : ℕ :=
  pick (indWt v) R (w (some (false, j)) * totalWeight v)

/-- The jump times of a configuration of order `r`. -/
noncomputable def timOf (β : ℝ) (r : ℕ) (w : RCrd → ℝ) : Fin r → ℝ :=
  timesOf β fun l : Fin r => w (some (true, l))

/-- **The configuration drawn with the uniform random numbers `w`.** (The second case has
    probability zero.) -/
noncomputable def cfgOf (β : ℝ) (v : Fin R → ℝ) (K : ℕ) (w : RCrd → ℝ) : Cfg R :=
  if h : ordOf β v K w ≤ K ∧ ∀ j : Fin (ordOf β v K w), indOf v w j < R then
    ⟨ordOf β v K w, (fun j => ⟨indOf v w j, h.2 j⟩, timOf β (ordOf β v K w) w)⟩
  else ⟨0, (Fin.elim0, Fin.elim0)⟩

/-- The random numbers that give the order `r` and the indices `a`. -/
def cell (β : ℝ) (v : Fin R → ℝ) (K r : ℕ) (a : Fin r → Fin R) : Set (RCrd → ℝ) :=
  {w | ordOf β v K w = r ∧ ∀ j : Fin r, indOf v w j = a j}

variable {β : ℝ} {v : Fin R → ℝ} {K : ℕ}

lemma cfgOf_cell {r : ℕ} (hr : r ≤ K) {a : Fin r → Fin R} {w : RCrd → ℝ}
    (hw : w ∈ cell β v K r a) : cfgOf β v K w = ⟨r, (a, timOf β r w)⟩ := by
  obtain ⟨rfl, h2⟩ := hw
  have h : ordOf β v K w ≤ K ∧ ∀ j : Fin (ordOf β v K w), indOf v w j < R :=
    ⟨hr, fun j => by rw [h2 j]; exact (a j).2⟩
  have e : (fun j => ⟨indOf v w j, h.2 j⟩ : Fin (ordOf β v K w) → Fin R) = a :=
    funext fun j => Fin.ext (h2 j)
  rw [cfgOf, dite_eq_left h, e]

lemma cfgOf_none {w : RCrd → ℝ} (h : ∀ r ≤ K, ∀ a : Fin r → Fin R, w ∉ cell β v K r a) :
    cfgOf β v K w = ⟨0, (Fin.elim0, Fin.elim0)⟩ := by
  rw [cfgOf, dite_eq_right]
  exact fun h' => h _ h'.1 (fun j => ⟨indOf v w j, h'.2 j⟩) ⟨rfl, fun _ => rfl⟩

lemma measurable_ordOf : Measurable (ordOf β v K) :=
  (measurable_pick _ _).comp ((measurable_pi_apply none).mul_const _)

lemma measurable_indOf (j : ℕ) : Measurable fun w => indOf v w j :=
  (measurable_pick _ _).comp ((measurable_pi_apply (some (false, j))).mul_const _)

lemma measurable_timOf (r : ℕ) : Measurable (timOf β r) :=
  (measurable_timesOf β).comp
    (Measurable.of_eval fun l => measurable_pi_apply (some (true, (l : ℕ))))

lemma measurableSet_cell (r : ℕ) (a : Fin r → Fin R) : MeasurableSet (cell β v K r a) := by
  have : cell β v K r a =
      ordOf β v K ⁻¹' {r} ∩ ⋂ j : Fin r, (fun w => indOf v w j) ⁻¹' {(a j : ℕ)} := by
    ext w; simp [cell]
  rw [this]
  exact (measurable_ordOf (measurableSet_singleton r)).inter
    (MeasurableSet.iInter fun j => measurable_indOf j (measurableSet_singleton _))

/-- The random numbers that give the order `r`, the indices `a` and a configuration in `B`. -/
noncomputable def cellIn (β : ℝ) (v : Fin R → ℝ) (K r : ℕ) (a : Fin r → Fin R) (B : Set (Cfg R)) :
    Set (RCrd → ℝ) :=
  cell β v K r a ∩ timOf β r ⁻¹' ((fun t => (⟨r, (a, t)⟩ : Cfg R)) ⁻¹' B)

lemma measurableSet_cellIn (r : ℕ) (a : Fin r → Fin R) {B : Set (Cfg R)} (hB : MeasurableSet B) :
    MeasurableSet (cellIn β v K r a B) :=
  (measurableSet_cell r a).inter (measurable_timOf r (measurable_mk a hB))

lemma measurable_cfgOf : Measurable (cfgOf β v K) := by
  intro B hB
  have e : cfgOf β v K ⁻¹' B = (⋃ r : ℕ, ⋃ (_ : r ≤ K), ⋃ a : Fin r → Fin R, cellIn β v K r a B) ∪
      ((⋃ r : ℕ, ⋃ (_ : r ≤ K), ⋃ a : Fin r → Fin R, cell β v K r a)ᶜ ∩
        {_w | (⟨0, (Fin.elim0, Fin.elim0)⟩ : Cfg R) ∈ B}) := by
    ext w
    by_cases h : ∃ r, ∃ _ : r ≤ K, ∃ a : Fin r → Fin R, w ∈ cell β v K r a
    · obtain ⟨r, hr, a, hw⟩ := h
      have h1 : w ∉ (⋃ r : ℕ, ⋃ (_ : r ≤ K), ⋃ a : Fin r → Fin R, cell β v K r a)ᶜ := fun h =>
        h (mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hr, mem_iUnion.mpr ⟨a, hw⟩⟩⟩)
      rw [mem_preimage, cfgOf_cell hr hw, mem_union, mem_inter_iff]
      refine ⟨fun hb => .inl (mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hr, mem_iUnion.mpr
        ⟨a, hw, hb⟩⟩⟩), ?_⟩
      rintro (hb | hb)
      · simp only [mem_iUnion] at hb
        obtain ⟨r', hr', a', hw', hb⟩ := hb
        have h2 := (cfgOf_cell hr hw).symm.trans (cfgOf_cell hr' hw')
        rw [h2]; exact hb
      · exact absurd hb.1 h1
    · push Not at h
      rw [mem_preimage, cfgOf_none h, mem_union, mem_inter_iff]
      refine ⟨fun hb => .inr ⟨?_, hb⟩, ?_⟩
      · simp only [mem_compl_iff, mem_iUnion, not_exists]; exact h
      · rintro (hb | hb)
        · simp only [mem_iUnion] at hb
          obtain ⟨r', hr', a', hw', -⟩ := hb
          exact absurd hw' (h r' hr' a')
        · exact hb.2
  rw [e]
  refine (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun a =>
    measurableSet_cellIn r a hB).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  exact (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun a =>
    measurableSet_cell r a).compl

/-- Finitely many coordinates of independent uniform numbers are independent and uniform. -/
lemma map_coords {ι : Type*} {r : ℕ} (e : Fin r ↪ ι) :
    (Measure.infinitePi fun _ : ι => unif01).map (fun w l => w (e l)) =
      Measure.pi fun _ : Fin r => unif01 := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun (w : ι → ℝ) (l : Fin r) => w (e l) :=
    Measurable.of_eval fun l => measurable_pi_apply (e l)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  set t : ι → Set ℝ := Function.extend e s fun _ => univ
  have ht : ∀ l, t (e l) = s l := fun l => e.injective.extend_apply _ _ l
  have h1 : (fun (w : ι → ℝ) (l : Fin r) => w (e l)) ⁻¹' univ.pi s =
      Set.pi ((Finset.univ.map e : Finset ι) : Set ι) t := by
    ext w; simp [Set.mem_pi, ht]
  rw [h1, Measure.infinitePi_pi _ fun i hi => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp hi
    rw [ht]; exact hs l, Finset.prod_map]
  exact Finset.prod_congr rfl fun l _ => by rw [ht]

/-- The probability of one cell, with the times in a set `C`. -/
lemma cell_prob (hβ : 0 < β) {r : ℕ} (hr : r ≤ K) (a : Fin r → Fin R) {C : Set (Fin r → ℝ)}
    (hC : MeasurableSet C) : ENNReal.ofReal (cfgWeight β v K r a) * unif r β C ≤
      (Measure.infinitePi fun _ : RCrd => unif01) (cell β v K r a ∩ timOf β r ⁻¹' C) := by
  classical
  set P := Measure.infinitePi fun _ : RCrd => unif01
  by_cases h0 : cfgWeight β v K r a = 0
  · rw [h0, ENNReal.ofReal_zero, zero_mul]; exact zero_le
  have hW0 := totalWeight_nonneg v
  have hQ : 0 < expPartial K (β * totalWeight v) := expPartial_pos K (mul_nonneg hβ.le hW0)
  have hW : ∀ _ : Fin r, 0 < totalWeight v := fun j => lt_of_le_of_ne hW0 fun h => h0 (by
    rw [cfgWeight, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [← h, div_zero]), mul_zero])
  -- the coordinates of the order and the indices, and those of the times
  let ef : Fin r ↪ RCrd := ⟨fun l => some (false, (l : ℕ)), fun a b h => by
    simpa [Fin.ext_iff] using h⟩
  let et : Fin r ↪ RCrd := ⟨fun l => some (true, (l : ℕ)), fun a b h => by
    simpa [Fin.ext_iff] using h⟩
  let F : Finset RCrd := insert none (Finset.univ.map ef)
  let G : Finset RCrd := Finset.univ.map et
  have hFG : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp hx'
    rcases Finset.mem_insert.mp hx with h | h
    · exact absurd h (Option.some_ne_none _)
    · obtain ⟨k, -, h⟩ := Finset.mem_map.mp h
      have h' : (false, (k : ℕ)) = (true, (l : ℕ)) := Option.some_injective _ h
      exact absurd (congrArg Prod.fst h') Bool.false_ne_true
  have hind : iIndepFun (fun (e : RCrd) (w : RCrd → ℝ) => w e) P := Jiang.iIndepFun_eval unif01
  have hI := hind.indepFun_finset F G hFG fun e => measurable_pi_apply e
  let s : Set (F → ℝ) := {g | pick (ordWt β v) (K + 1)
      (g ⟨none, by simp [F]⟩ * expPartial K (β * totalWeight v)) = r ∧ ∀ j : Fin r,
        pick (indWt v) R (g ⟨ef j, by simp [F]⟩ * totalWeight v) = a j}
  let s' : Set (G → ℝ) := {g | timesOf β (fun l : Fin r => g ⟨et l, by simp [G]⟩) ∈ C}
  have hs : MeasurableSet s := by
    have : s = (fun g : F → ℝ => pick (ordWt β v) (K + 1)
        (g ⟨none, by simp [F]⟩ * expPartial K (β * totalWeight v))) ⁻¹' {r} ∩ ⋂ j : Fin r,
          (fun g : F → ℝ => pick (indWt v) R (g ⟨ef j, by simp [F]⟩ * totalWeight v)) ⁻¹'
            {(a j : ℕ)} := by
      ext g; simp [s]
    rw [this]
    exact (((measurable_pick _ _).comp ((measurable_pi_apply _).mul_const _))
      (measurableSet_singleton r)).inter (MeasurableSet.iInter fun j =>
        ((measurable_pick _ _).comp ((measurable_pi_apply _).mul_const _))
          (measurableSet_singleton _))
  have hs' : MeasurableSet s' :=
    ((measurable_timesOf β).comp (Measurable.of_eval fun l => measurable_pi_apply _)) hC
  have hprod := hI.measure_inter_preimage_eq_mul s s' hs hs'
  have e1 : (fun (w : RCrd → ℝ) (i : F) => w i) ⁻¹' s = cell β v K r a := rfl
  have e2 : (fun (w : RCrd → ℝ) (i : G) => w i) ⁻¹' s' = timOf β r ⁻¹' C := rfl
  rw [e1, e2] at hprod
  rw [hprod]
  -- the times
  have h2 : P (timOf β r ⁻¹' C) = unif r β C := by
    have hm : Measurable fun (w : RCrd → ℝ) (l : Fin r) => w (et l) :=
      Measurable.of_eval fun l => measurable_pi_apply (et l)
    rw [← map_sortDesc r hβ, ← map_coords et, Measure.map_map (measurable_timesOf β) hm,
      Measure.map_apply ((measurable_timesOf β).comp hm) hC]
    rfl
  rw [h2]
  refine mul_le_mul_left ?_ _
  -- the order and the indices
  let t : RCrd → Set ℝ := fun e => match e with
    | none => {u | pick (ordWt β v) (K + 1) (u * expPartial K (β * totalWeight v)) = r}
    | some (_, j) => if h : j < r then {u | pick (indWt v) R (u * totalWeight v) = a ⟨j, h⟩}
        else univ
  have ht : ∀ l : Fin r, t (ef l) = {u | pick (indWt v) R (u * totalWeight v) = a l} := fun l => by
    show (if h : (l : ℕ) < r then {u | pick (indWt v) R (u * totalWeight v) = a ⟨l, h⟩}
      else univ) = _
    rw [dite_eq_left l.2]
  have hcell : cell β v K r a = Set.pi (F : Set RCrd) t := by
    ext w
    simp only [Set.mem_pi, Finset.mem_coe, F, Finset.mem_insert, Finset.mem_map, Finset.mem_univ,
      true_and, forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff, ht]
    rfl
  have hpm : ∀ (q : ℕ → ℝ) (n : ℕ) (c : ℝ) (i : ℕ), MeasurableSet {u : ℝ | pick q n (u * c) = i} :=
    fun q n c i => ((measurable_pick q n).comp (measurable_id.mul_const c))
      (measurableSet_singleton i)
  have hne : (none : RCrd) ∉ Finset.univ.map ef := by simp [ef]
  rw [hcell, Measure.infinitePi_pi _ fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hpm _ _ _ _
    · obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp hi
      rw [ht]; exact hpm _ _ _ _, Finset.prod_insert hne, Finset.prod_map]
  have hc : cfgWeight β v K r a = ordWt β v r / expPartial K (β * totalWeight v) *
      ∏ j, (indWt v (a j) / totalWeight v) := by
    simp [cfgWeight, ordWt, indWt]
  have hq1 : ∀ i, 0 ≤ ordWt β v i := fun i =>
    div_nonneg (pow_nonneg (mul_nonneg hβ.le hW0) i) (Nat.cast_nonneg _)
  have hq2 : ∀ i, 0 ≤ indWt v i := fun i => by unfold indWt; split_ifs <;> positivity
  rw [hc, ENNReal.ofReal_mul (div_nonneg (hq1 r) hQ.le),
    ENNReal.ofReal_prod_of_nonneg fun j _ => div_nonneg (hq2 _) hW0]
  refine mul_le_mul' (pick_prob hq1 (Nat.lt_succ_of_le hr) hQ le_rfl)
    (Finset.prod_le_prod fun j _ => ?_)
  rw [ht]
  refine pick_prob hq2 (a j).2 (hW j) (le_of_eq ?_)
  rw [Finset.sum_range, totalWeight]
  exact Finset.sum_congr rfl fun b _ => by simp [indWt]

/-- **The configurations drawn from uniform random numbers have the law `law β v K`.** -/
theorem map_cfgOf (hβ : 0 < β) :
    (Measure.infinitePi fun _ : RCrd => unif01).map (cfgOf β v K) = law β v K := by
  classical
  set P := Measure.infinitePi fun _ : RCrd => unif01
  have h1 := isProbabilityMeasure_law (v := v) (K := K) hβ
  have h2 : IsProbabilityMeasure (P.map (cfgOf β v K)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_cfgOf.aemeasurable).mpr inferInstance
  refine (Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr fun B hB => ?_)).symm
  rw [Measure.map_apply measurable_cfgOf hB]
  set T : Finset (Σ r : ℕ, Fin r → Fin R) := (Finset.range (K + 1)).sigma fun _ => Finset.univ
  have hT : ∀ p ∈ T, p.1 ≤ K := fun p hp =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1)
  have hdisj : (T : Set (Σ r : ℕ, Fin r → Fin R)).PairwiseDisjoint
      fun p => cellIn β v K p.1 p.2 B :=
    fun p hp q hq hne => by
      rw [Function.onFun, Set.disjoint_left]
      intro w hw hw'
      have h3 := (cfgOf_cell (hT p hp) hw.1).symm.trans (cfgOf_cell (hT q hq) hw'.1)
      refine hne ?_
      obtain ⟨r, a⟩ := p
      obtain ⟨r', a'⟩ := q
      obtain rfl : r = r' := congrArg Sigma.fst h3
      have h4 := eq_of_heq (Sigma.mk.inj h3).2
      have h5 : a = a' := congrArg Prod.fst h4
      rw [h5]
  calc law β v K B = ∑ p ∈ T, ENNReal.ofReal (cfgWeight β v K p.1 p.2) *
        unif p.1 β ((fun t => (⟨p.1, (p.2, t)⟩ : Cfg R)) ⁻¹' B) := by
        simp only [law, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, T, Finset.sum_sigma,
          Measure.map_apply (measurable_mk _) hB]
    _ ≤ ∑ p ∈ T, P (cellIn β v K p.1 p.2 B) := Finset.sum_le_sum fun p hp =>
        cell_prob hβ (hT p hp) p.2 (measurable_mk p.2 hB)
    _ = P (⋃ p ∈ T, cellIn β v K p.1 p.2 B) :=
        (measure_biUnion_finset hdisj fun p _ => measurableSet_cellIn p.1 p.2 hB).symm
    _ ≤ P (cfgOf β v K ⁻¹' B) := by
        refine measure_mono fun w hw => ?_
        obtain ⟨p, hp, hw⟩ := mem_iUnion₂.mp hw
        rw [mem_preimage, cfgOf_cell (hT p hp) hw.1]
        exact hw.2

end Config

end ImpurityComplexity.CTQMC

namespace ImpurityComplexity.Jiang

open MeasureTheory CTQMC

/-! ## All runs -/

/-- The labels of the random numbers: the monomial and the repetition, the configuration, and the
    number within the configuration. -/
abbrev RIdx (κ : Type*) := (Finset κ × ℕ) × ℕ × RCrd

/-- **The random numbers**: independent and uniform in `[0, 1]`. -/
noncomputable def uniLaw (κ : Type*) : Measure (RIdx κ → ℝ) := Measure.infinitePi fun _ => unif01

instance {κ : Type*} : IsProbabilityMeasure (uniLaw κ) := by unfold uniLaw; infer_instance

/-- **The sampled configurations** of all runs, drawn with the random numbers `u`. -/
noncomputable def smpOf {κ : Type*} {R : ℕ} (β : ℝ) (v : Fin R → ℝ) (K : ℕ) (u : RIdx κ → ℝ) :
    cfgSpace κ R := fun q j => cfgOf β v K fun e => u (q, j, e)

lemma measurable_smpOf {κ : Type*} {R : ℕ} {β : ℝ} {v : Fin R → ℝ} {K : ℕ} :
    Measurable (smpOf (κ := κ) β v K) :=
  Measurable.of_eval fun q => Measurable.of_eval fun j =>
    measurable_cfgOf.comp (Measurable.of_eval fun e => measurable_pi_apply (q, j, e))

/-- **The law of the sample.** Drawing the configurations of all runs from independent uniform
    random numbers gives the product law `cfgLaw`. -/
theorem map_smpOf {κ : Type*} {R : ℕ} {β : ℝ} (hβ : 0 < β) (v : Fin R → ℝ) (K : ℕ) :
    (uniLaw κ).map (smpOf β v K) = cfgLaw κ β v K := by
  have h1 : (uniLaw κ).map (MeasurableEquiv.curry (Finset κ × ℕ) (ℕ × RCrd) ℝ) =
      Measure.infinitePi fun _ => Measure.infinitePi fun _ => unif01 :=
    Measure.infinitePi_map_curry (μ := fun _ _ => unif01)
  have h2 : (Measure.infinitePi fun _ : ℕ × RCrd => unif01).map (MeasurableEquiv.curry ℕ RCrd ℝ) =
      Measure.infinitePi fun _ => Measure.infinitePi fun _ => unif01 :=
    Measure.infinitePi_map_curry (μ := fun _ _ => unif01)
  have hg : Measurable fun (y : ℕ → RCrd → ℝ) (j : ℕ) => cfgOf β v K (y j) :=
    Measurable.of_eval fun j => measurable_cfgOf.comp (measurable_pi_apply j)
  have hf : Measurable fun y : ℕ × RCrd → ℝ =>
      (fun j => cfgOf β v K (MeasurableEquiv.curry ℕ RCrd ℝ y j)) :=
    hg.comp (MeasurableEquiv.measurable _)
  have h3 : (Measure.infinitePi fun _ : ℕ × RCrd => unif01).map
      (fun y : ℕ × RCrd → ℝ => fun j => cfgOf β v K (MeasurableEquiv.curry ℕ RCrd ℝ y j)) =
        Measure.infinitePi fun _ => law β v K := by
    have := Measure.map_map hg (MeasurableEquiv.curry ℕ RCrd ℝ).measurable
      (μ := Measure.infinitePi fun _ : ℕ × RCrd => unif01)
    rw [h2, Measure.infinitePi_map_pi _ fun _ => measurable_cfgOf] at this
    simp only [map_cfgOf hβ] at this
    exact this.symm
  have hF : Measurable fun (y : Finset κ × ℕ → ℕ × RCrd → ℝ) (q : Finset κ × ℕ) =>
      (fun j => cfgOf β v K (MeasurableEquiv.curry ℕ RCrd ℝ (y q) j)) :=
    Measurable.of_eval fun q => hf.comp (measurable_pi_apply q)
  have h4 := Measure.map_map hF (MeasurableEquiv.curry (Finset κ × ℕ) (ℕ × RCrd) ℝ).measurable
    (μ := uniLaw κ)
  rw [h1, Measure.infinitePi_map_pi _ fun _ => hf] at h4
  simp only [h3] at h4
  exact h4.symm

end ImpurityComplexity.Jiang
