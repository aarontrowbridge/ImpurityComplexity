import ImpurityComplexity.JiangSampling
import ImpurityComplexity.JiangWeights
import ImpurityComplexity.JiangFamilyHam
import ImpurityComplexity.JiangRunCost

/-!
# Operation count of the sampling

The numbers with which the uniform random numbers are compared in `cfgOf` are computed from the
entries of the model: the weights `v_b` of the insertions with one square root each, their
cumulative sums, the total weight `W`, and the partial sums of `∑ (β W)^i / i!`
(`cost_cumulative`). A jump time is `β` times one of the uniform numbers (`cfgTime_cfgOf`).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Arith BD CTQMC Quench Exchange

/-! ## The jump times -/

/-- The position of the `l`-th largest among the first `r` uniform numbers for the times. -/
noncomputable def posOf (r : ℕ) (w : RCrd → ℝ) (l : ℕ) : ℕ :=
  if h : l < r then (Tuple.sortDesc (fun i : Fin r => w (some (true, (i : ℕ)))) ⟨l, h⟩ : ℕ) else 0

lemma posOf_lt {r : ℕ} (w : RCrd → ℝ) {l : ℕ} (h : l < r) : posOf r w l < r := by
  rw [posOf, dite_eq_left h]; exact Fin.is_lt _

/-- **A jump time is `β` times one of the uniform numbers.** -/
lemma cfgTime_cfgOf {R : ℕ} (β : ℝ) (v : Fin R → ℝ) (K : ℕ) (w : RCrd → ℝ) {l : ℕ}
    (hl : l < (cfgOf β v K w).1) : cfgTime (cfgOf β v K w) l =
      β * w (some (true, posOf (cfgOf β v K w).1 w l)) := by
  unfold cfgOf at hl ⊢
  split_ifs at hl ⊢ with h
  · simp only at hl ⊢
    rw [cfgTime, dite_eq_left hl, posOf, dite_eq_left hl]; rfl
  · exact absurd hl (Nat.not_lt_zero l)

/-! ## The outcomes of the comparisons -/

/-- `pick` depends on the results of the comparisons only. -/
lemma pick_congr {q q' : ℕ → ℝ} {n : ℕ} {y y' : ℝ} (h : ∀ i < n,
    (∑ j ∈ Finset.range (i + 1), q j < y ↔ ∑ j ∈ Finset.range (i + 1), q' j < y')) :
    pick q n y = pick q' n y' := by
  rw [pick, pick]
  exact congrArg _ (Finset.filter_congr fun i hi => h i (Finset.mem_range.mp hi))

lemma ordOf_congr {R K : ℕ} {β β' : ℝ} {v v' : Fin R → ℝ} {w w' : RCrd → ℝ}
    (h : ∀ r ≤ K, ∑ i ∈ Finset.range (r + 1), ordWt β v i <
        w none * expPartial K (β * totalWeight v) ↔
      ∑ i ∈ Finset.range (r + 1), ordWt β' v' i <
        w' none * expPartial K (β' * totalWeight v')) : ordOf β v K w = ordOf β' v' K w' :=
  pick_congr fun r hr => h r (Nat.lt_succ_iff.mp hr)

lemma indOf_congr {R l : ℕ} {v v' : Fin R → ℝ} {w w' : RCrd → ℝ}
    (h : ∀ b < R, ∑ i ∈ Finset.range (b + 1), indWt v i <
        w (some (false, l)) * totalWeight v ↔
      ∑ i ∈ Finset.range (b + 1), indWt v' i < w' (some (false, l)) * totalWeight v') :
    indOf v w l = indOf v' w' l :=
  pick_congr h

/-- The order of the jump times depends on the comparisons of the uniform numbers only. -/
lemma posOf_congr {r : ℕ} {w w' : RCrd → ℝ}
    (h : ∀ a b : ℕ, w (some (true, a)) < w (some (true, b)) ↔
      w' (some (true, a)) < w' (some (true, b))) (l : ℕ) : posOf r w l = posOf r w' l := by
  have hle : ∀ a b : ℕ, w (some (true, a)) ≤ w (some (true, b)) ↔
      w' (some (true, a)) ≤ w' (some (true, b)) := fun a b => by
    rw [← not_lt, ← not_lt, h b a]
  have e : Tuple.sortDesc (fun i : Fin r => w (some (true, (i : ℕ)))) =
      Tuple.sortDesc (fun i : Fin r => w' (some (true, (i : ℕ)))) := by
    rw [Tuple.eq_sortDesc_iff]
    obtain ⟨h1, h2⟩ := (Tuple.eq_sortDesc_iff (f := fun i : Fin r => w (some (true, (i : ℕ))))
      (σ := Tuple.sortDesc fun i : Fin r => w (some (true, (i : ℕ))))).mp rfl
    refine ⟨fun a b hab => (hle _ _).mp (h1 hab), fun a b hab hf => h2 hab ?_⟩
    exact le_antisymm ((hle _ _).mpr hf.le) ((hle _ _).mpr hf.ge)
  unfold posOf
  split_ifs
  · rw [e]
  · rfl

/-- The insertion indices of a configuration depend on the order and the indices only. -/
lemma shape_congr {R K : ℕ} {β β' : ℝ} {v v' : Fin R → ℝ} {w w' : RCrd → ℝ}
    (h1 : ordOf β v K w = ordOf β' v' K w')
    (h2 : ∀ j < ordOf β v K w, indOf v w j = indOf v' w' j) :
    List.ofFn (cfgOf β v K w).2.1 = List.ofFn (cfgOf β' v' K w').2.1 := by
  have key : ∀ (β : ℝ) (v : Fin R → ℝ) (w : RCrd → ℝ),
      (List.ofFn (cfgOf β v K w).2.1).map Fin.val =
        if ordOf β v K w ≤ K ∧ ∀ j < ordOf β v K w, indOf v w j < R then
          (List.range (ordOf β v K w)).map (indOf v w) else [] := fun β v w => by
    unfold cfgOf
    by_cases h : ordOf β v K w ≤ K ∧ ∀ j : Fin (ordOf β v K w), indOf v w j < R
    · rw [dite_eq_left h, ite_eq_left ⟨h.1, fun j hj => h.2 ⟨j, hj⟩⟩]
      simp only [List.map_ofFn]
      refine List.ext_getElem (by simp) fun i _ _ => by simp
    · rw [dite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, fun j => h'.2 j j.2⟩]
      simp
  refine (List.map_injective_iff.mpr Fin.val_injective) ?_
  rw [key, key, ← h1]
  have hc : (∀ j < ordOf β v K w, indOf v w j < R) ↔ ∀ j < ordOf β v K w, indOf v' w' j < R :=
    forall₂_congr fun j hj => by rw [h2 j hj]
  exact if_congr (and_congr Iff.rfl hc)
    (List.map_congr_left fun j hj => h2 j (List.mem_range.mp hj)) rfl

/-! ## The cumulative weights -/

lemma DarkForm.abs_vw_of_mem {m L : ℕ} {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)
    {b : Fin (T.a * 2)} (h : (T.ix b).1 ∈ T.shell) : |T.vw b| = T.rb (T.ix b).1 := by
  rw [vw, ite_eq_left h, abs_of_nonneg (T.rb_nonneg _)]

lemma DarkForm.abs_vw_of_notMem {m L : ℕ} {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)
    {b : Fin (T.a * 2)} (h : (T.ix b).1 ∉ T.shell) : |T.vw b| = 0 := by
  rw [vw, ite_eq_right h, abs_zero]

section Family

variable {m L : ℕ} {Ω : Type*} {S : Set (Ω → ℂ)} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m)
  (fr : Ω → ℝ) (τ : DType m L) (hτ : ∀ ω, τ.Fits (D ω) (fr ω)) (β : Ω → ℝ) (K : ℕ)

/-- **Cost of the strengths** `r_j` of the dark couplings, with one square root each. -/
lemma cost_rb (hM : maIn D τ ⊆ S) :
    ComputesRt S (Set.range fun (j : Fin τ.a) ω => (((τ.form (hτ ω)).rb j : ℝ) : ℂ))
      (L * (3 * L + 2)) := by
  have hb : ∀ j k, (fun ω => bathMat (D ω) (τ.basis (D ω)) j k) ∈ S :=
    fun j k => hM (.inl ⟨j, k, rfl⟩)
  have haL : τ.a ≤ L := τ.le
  have := ComputesRt.range (S := S) (k := 3 * L + 2)
    (f := fun (j : Fin τ.a) ω => (((τ.form (hτ ω)).rb j : ℝ) : ℂ)) fun j => by
      set x : Ω → ℝ := fun ω => ∑ k : Fin (L - τ.a),
        ‖bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)‖ ^ 2
      have e : (fun ω => (x ω : ℂ)) = fun ω => ∑ k : Fin (L - τ.a),
          star (bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) *
            bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k) := by
        funext ω
        simp only [x, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      have h1 := cost_sum (S := S) (k := 2) Finset.univ (f := fun (k : Fin (L - τ.a)) ω =>
        star (bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) *
            bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) fun k _ =>
          ((comp_mem (hb (lo τ.le j) (hi τ.a k))).star.mul
            (comp_mem (hb (lo τ.le j) (hi τ.a k)))).le (by omega)
      rw [← e, Finset.card_univ, Fintype.card_fin] at h1
      exact (h1.toRt.bind fun S' _ g => cost_sqrt (sub_single.mp g) fun ω =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).le (by omega)
  rw [Fintype.card_fin] at this
  exact this.le (Nat.mul_le_mul_right _ haL)

/-- The weights of the insertions of the computed dark form. -/
noncomputable def famW (ω : Ω) : Fin (τ.a * 2) → ℝ := (τ.form (hτ ω)).vw

/-- The total weight, the normalization `C_K`, and the cumulative weights of the orders and of the
    indices: the numbers with which the uniform random numbers are compared. -/
noncomputable def cumIn : Set (Ω → ℂ) :=
  {fun ω => ((totalWeight (famW D fr τ hτ ω) : ℝ) : ℂ)} ∪
    {fun ω => ((expPartial K (β ω * totalWeight (famW D fr τ hτ ω)) : ℝ) : ℂ)} ∪
    {z | ∃ r ≤ K, z = fun ω =>
      ((∑ i ∈ Finset.range (r + 1), ordWt (β ω) (famW D fr τ hτ ω) i : ℝ) : ℂ)} ∪
    {z | ∃ b < τ.a * 2, z = fun ω =>
      ((∑ i ∈ Finset.range (b + 1), indWt (famW D fr τ hτ ω) i : ℝ) : ℂ)}

/-- The operation count of the cumulative weights. -/
def cumCost (m L K : ℕ) : ℕ :=
  baCost L + ((L * L * (4 * L + 1) + m * L * (3 * L + 1)) + (L * (3 * L + 2) + (2 * L +
    ((2 * L + 1) + (2 * L * (2 * L + 1) + (1 + ((1 + K) + ((K + 1) * 2 +
      (K + 1) * (K + 2)))))))))

include hτ in
/-- **Operation count of the cumulative weights** from the entries of the model and `β`. -/
theorem cost_cumulative (hS : modelIn D A B ⊆ S) (hβ : (fun ω => (β ω : ℂ)) ∈ S) :
    ComputesRt S (cumIn D fr τ hτ β K) (cumCost m L K) := by
  have haL : τ.a * 2 ≤ 2 * L := by have : τ.a ≤ L := τ.le; omega
  unfold cumCost
  refine (cost_basis D A B fr τ hτ hS).bind fun S₁ s1 g1 => ?_
  refine (cost_mats D A B τ (hS.trans s1) g1).toRt.bind fun S₂ s2 g2 => ?_
  refine (cost_rb D fr τ hτ g2).bindA fun S₃ s3 g3 => ?_
  have hβ3 := s3 (s2 (s1 hβ))
  have hw0 : ∀ ω i, 0 ≤ indWt (famW D fr τ hτ ω) i := fun ω i => by
    unfold indWt; split_ifs <;> positivity
  -- the weights
  have c4 : Computes S₃ {z | ∃ i < τ.a * 2, z = fun ω => ((indWt (famW D fr τ hτ ω) i : ℝ) : ℂ)}
      (2 * L) := by
    have h1 := Computes.range (S := S₃) (k := 1)
      (f := fun (b : Fin (τ.a * 2)) ω => ((|famW D fr τ hτ ω b| : ℝ) : ℂ)) fun b => by
        by_cases hb : (finProdFinEquiv.symm b).1 ∈ τ.sh
        · have e : (fun ω => ((|famW D fr τ hτ ω b| : ℝ) : ℂ)) =
              fun ω => (((τ.form (hτ ω)).rb (finProdFinEquiv.symm b).1 : ℝ) : ℂ) := by
            funext ω
            exact congrArg _ ((τ.form (hτ ω)).abs_vw_of_mem (b := b) hb)
          rw [e]
          exact .of_subset (sub_single.mpr (g3 ⟨_, rfl⟩)) 1
        · have e : (fun ω => ((|famW D fr τ hτ ω b| : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
            funext ω
            exact (congrArg _ ((τ.form (hτ ω)).abs_vw_of_notMem (b := b) hb)).trans
              Complex.ofReal_zero
          rw [e]
          exact cost_zero
    rw [Fintype.card_fin, mul_one] at h1
    refine h1.mono subset_rfl ?_ haL
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, by simp [indWt, hi]⟩
  refine c4.bind fun S₄ s4 g4 => ?_
  have hsum : ∀ n ≤ τ.a * 2, Computes S₄ {fun ω =>
      ((∑ i ∈ Finset.range n, indWt (famW D fr τ hτ ω) i : ℝ) : ℂ)} (2 * L + 1) := fun n hn => by
    have h1 := cost_sum (S := S₄) (k := 0) (Finset.range n)
      (f := fun i ω => ((indWt (famW D fr τ hτ ω) i : ℝ) : ℂ)) fun i hi =>
        comp_mem (g4 ⟨i, (Finset.mem_range.mp hi).trans_le hn, rfl⟩)
    rw [Finset.card_range] at h1
    simp only [Complex.ofReal_sum]
    exact h1.le (by omega)
  have hW : ∀ ω, totalWeight (famW D fr τ hτ ω) =
      ∑ i ∈ Finset.range (τ.a * 2), indWt (famW D fr τ hτ ω) i := fun ω => by
    rw [Finset.sum_range, totalWeight]
    exact Finset.sum_congr rfl fun b _ => by simp [indWt]
  have c5 : Computes S₄ {fun ω => ((totalWeight (famW D fr τ hτ ω) : ℝ) : ℂ)} (2 * L + 1) := by
    simp only [hW]; exact hsum _ le_rfl
  refine c5.bind fun S₅ s5 g5 => ?_
  have c6 : Computes S₅ {z | ∃ b < τ.a * 2, z = fun ω =>
      ((∑ i ∈ Finset.range (b + 1), indWt (famW D fr τ hτ ω) i : ℝ) : ℂ)}
        (2 * L * (2 * L + 1)) := by
    have h1 := Computes.biUnion (S := S₅) (k := 2 * L + 1) (Finset.range (τ.a * 2))
      (T := fun b => {fun ω => ((∑ i ∈ Finset.range (b + 1), indWt (famW D fr τ hτ ω) i : ℝ) : ℂ)})
      fun b hb => (hsum (b + 1) (Finset.mem_range.mp hb)).mono s5 subset_rfl le_rfl
    rw [Finset.card_range] at h1
    refine h1.mono subset_rfl ?_ (Nat.mul_le_mul_right _ haL)
    rintro _ ⟨b, hb, rfl⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hb)) rfl
  refine c6.bind fun S₆ s6 g6 => ?_
  -- the orders
  have c7 := cost_mul (s6 (s5 (s4 hβ3))) (s6 (sub_single.mp g5))
  refine c7.bind fun S₇ s7 g7 => ?_
  refine (cost_powers (sub_single.mp g7) K).bind fun S₈ s8 g8 => ?_
  have c9 := Computes.biUnion (S := S₈) (k := 2) (Finset.range (K + 1))
    (T := fun i => {fun ω => ((ordWt (β ω) (famW D fr τ hτ ω) i : ℝ) : ℂ)}) fun i hi => by
      have e : (fun ω => ((ordWt (β ω) (famW D fr τ hτ ω) i : ℝ) : ℂ)) = fun ω =>
          ((β ω : ℂ) * ((totalWeight (famW D fr τ hτ ω) : ℝ) : ℂ)) ^ i *
            ((1 / (i.factorial : ℚ) : ℚ) : ℂ) := by
        funext ω; rw [ordWt]; push_cast; ring
      rw [e]
      exact ((comp_mem (g8 ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), rfl⟩)).mul
        (cost_rat (1 / (i.factorial : ℚ)))).le (by omega)
  rw [Finset.card_range] at c9
  refine c9.bind fun S₉ s9 g9 => ?_
  have c10 := Computes.biUnion (S := S₉) (k := K + 2) (Finset.range (K + 1))
    (T := fun r => {fun ω =>
      ((∑ i ∈ Finset.range (r + 1), ordWt (β ω) (famW D fr τ hτ ω) i : ℝ) : ℂ)}) fun r hr => by
      have h1 := cost_sum (S := S₉) (k := 0) (Finset.range (r + 1))
        (f := fun i ω => ((ordWt (β ω) (famW D fr τ hτ ω) i : ℝ) : ℂ)) fun i hi =>
          comp_mem (g9 (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr
            ((Finset.mem_range.mp hi).trans_le (Finset.mem_range.mp hr)))) rfl))
      rw [Finset.card_range] at h1
      simp only [Complex.ofReal_sum]
      exact h1.le (by have := Finset.mem_range.mp hr; omega)
  rw [Finset.card_range] at c10
  refine (c10.bind (k' := 0) fun S₁₀ s10 g10 => .of_subset ?_ 0).le (by omega)
  have hord : ∀ r ≤ K, (fun ω => ((∑ i ∈ Finset.range (r + 1),
      ordWt (β ω) (famW D fr τ hτ ω) i : ℝ) : ℂ)) ∈ S₁₀ := fun r hr =>
    g10 (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))) rfl)
  have s610 : S₆ ⊆ S₁₀ := s7.trans (s8.trans (s9.trans s10))
  rintro z (((hz | hz) | ⟨r, hr, rfl⟩) | hz)
  · rw [Set.mem_singleton_iff.mp hz]; exact s610 (s6 (sub_single.mp g5))
  · rw [Set.mem_singleton_iff.mp hz]; exact hord K le_rfl
  · exact hord r hr
  · exact s610 (g6 hz)

end Family

end ImpurityComplexity.Jiang
