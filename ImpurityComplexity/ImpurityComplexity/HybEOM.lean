import ImpurityComplexity.HybDuhamel

/-!
# Equation of motion of a bath mode on a closed contour

Let `c` be odd with `[H, c] = -(ε c + D)`, graded-commuting with the insertions of an even list
`L`, and anticommuting with `A`. Then `σ ↦ ⟨T_C L A(τ) c(σ)⟩` solves a first-order equation on the
pieces of the contour, is continuous across insertion points, and is antiperiodic. Solving it
(`eom`) expresses the equal-time insertion `(A c)(τ)` through `D`:
`⟨T_C L (A c)(τ)⟩ = -i ∫ ż(σ) e^{-iε(z(τ) - z(σ))} (θ(τ - σ) - n_F(ε)) ⟨T_C L A(τ) D(σ)⟩ dσ`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### One insertion into the ordered list -/

lemma tsort_insert (M : List (Ins n)) (x : Ins n) (hx : ∀ y ∈ M, y.t ≠ x.t) :
    tsort (M ++ [x]) = (tsort M).take (split x.t (tsort M)) ++
      x :: (tsort M).drop (split x.t (tsort M)) := by
  rw [tsort_perm (List.perm_append_comm (l₁ := M) (l₂ := [x])), List.singleton_append, tsort,
    List.insertionSort_cons]
  exact orderedInsert_split x _ fun y hy => hx y (mem_tsort.1 hy)

lemma inv_insert (M : List (Ins n)) (x : Ins n) (hx : ∀ y ∈ M, y.t ≠ x.t) :
    inv (M ++ [x]) = inv M + if x.odd then nodd ((tsort M).drop (split x.t (tsort M))) else 0 := by
  set s := tsort M
  have hs : ∀ y ∈ s, y.t ≠ x.t := fun y hy => hx y (mem_tsort.1 hy)
  rw [inv_append_one]
  congr 1
  rw [← (List.perm_insertionSort Ins.le M).countP_eq]
  change s.countP _ = _
  conv_lhs => rw [← List.take_append_drop (split x.t s) s, List.countP_append]
  have h1 : (s.take (split x.t s)).countP (fun y => y.odd && x.odd && !decide (y.le x)) = 0 := by
    rw [List.countP_eq_zero]
    intro y hy
    have : y.le x := Or.inl (lt_of_mem_take_split hy)
    simp [this]
  have h2 : (s.drop (split x.t s)).countP (fun y => y.odd && x.odd && !decide (y.le x)) =
      (s.drop (split x.t s)).countP (fun y => y.odd && x.odd) := by
    refine List.countP_congr fun y hy => ?_
    have hlt : y.t < x.t := lt_of_le_of_ne (le_of_mem_drop_split (sorted_tsort M) hy)
      (hs y (List.mem_of_mem_drop hy))
    have : ¬ y.le x := by
      rintro (h | ⟨h, -⟩)
      · exact lt_asymm h hlt
      · exact hlt.ne' h
    simp [this]
  rw [h1, h2, zero_add]
  cases x.odd <;> simp [nodd]

lemma nodd_cons (y : Ins n) (l : List (Ins n)) :
    nodd (y :: l) = nodd l + if y.odd then 1 else 0 := by
  cases h : y.odd <;> simp [nodd, h]

lemma nodd_append (l l' : List (Ins n)) : nodd (l ++ l') = nodd l + nodd l' := by
  simp [nodd, List.countP_append]

lemma nodd_tsort (l : List (Ins n)) : nodd (tsort l) = nodd l :=
  (List.perm_insertionSort Ins.le l).countP_eq _

/-! ### Calculus of the Heisenberg picture -/

lemma heis_add (H : Matrix n n ℂ) (w : ℂ) (A A' : Matrix n n ℂ) :
    heis H w (A + A') = heis H w A + heis H w A' := by
  simp [heis, mul_add, add_mul]

lemma heis_smul (H : Matrix n n ℂ) (w r : ℂ) (A : Matrix n n ℂ) :
    heis H w (r • A) = r • heis H w A := by
  simp [heis]

lemma heis_neg (H : Matrix n n ℂ) (w : ℂ) (A : Matrix n n ℂ) : heis H w (-A) = -heis H w A := by
  simp [heis]

lemma heis_alg (X Y H A : Matrix n n ℂ) (c : ℂ) (hY : Y * H = H * Y) :
    (-c) • (X * -H) * A * Y + X * A * (c • (Y * -H)) = c • (X * (H * A - A * H) * Y) := by
  rw [mul_neg, smul_neg, neg_smul, neg_neg, mul_neg, smul_neg, hY, mul_neg]
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, smul_sub]
  abel

variable (Cl : Closed) (H : Matrix n n ℂ)

lemma hasDerivAt_heis (A : Matrix n n ℂ) {σ : ℝ} (hσ : HasDerivAt Cl.z (Cl.dz σ) σ) :
    HasDerivAt (fun σ => heis H (Cl.z σ) A) ((I * Cl.dz σ) • heis H (Cl.z σ) (H * A - A * H))
      σ := by
  have e : ∀ σ, -(I * Cl.z σ) = (-I) * Cl.z σ := fun σ => by ring
  have h1 := hasDerivAt_heat_mul H (-I) hσ
  have h2 := hasDerivAt_heat_mul H I hσ
  have hm := (h1.mul_const A).mul h2
  simp only [heis, e]
  convert hm using 1
  rw [show -I * Cl.dz σ = -(I * Cl.dz σ) by ring]
  exact (heis_alg _ _ _ _ _ (heat_comm _ _)).symm

/-! ### The branches -/

/-- The value of `⟨T_C M c(σ)⟩` on the `j`-th piece. -/
def br (c : Matrix n n ℂ) (M : List (Ins n)) (j : ℕ) (σ : ℝ) : ℂ :=
  (-1) ^ (inv M + nodd ((tsort M).drop j)) * (heat H Cl.β *
    prodH Cl.toContour H ((tsort M).take j) * heis H (Cl.z σ) c *
    prodH Cl.toContour H ((tsort M).drop j)).trace

lemma br_eq_ctr (c : Matrix n n ℂ) (M : List (Ins n)) {σ : ℝ} (hσ : ∀ y ∈ M, y.t ≠ σ) :
    br Cl H c M (split σ (tsort M)) σ = ctr Cl.toContour H (M ++ [⟨σ, c, true⟩]) := by
  rw [ctr_insert _ _ _ _ hσ]
  simp [br]

lemma continuous_br (c : Matrix n n ℂ) (M : List (Ins n)) (j : ℕ) :
    Continuous (br Cl H c M j) := by
  have h : Continuous fun σ => heis H (Cl.z σ) c := (continuous_heis H c).comp Cl.cont
  exact continuous_const.mul ((continuous_trace (n := n)).comp
    ((continuous_const.mul h).mul continuous_const))

lemma hasDerivAt_br (c D : Matrix n n ℂ) (ε : ℝ) (hc : H * c - c * H = -((ε : ℂ) • c + D))
    (M : List (Ins n)) (j : ℕ) {σ : ℝ} (hσ : HasDerivAt Cl.z (Cl.dz σ) σ) :
    HasDerivAt (br Cl H c M j)
      (-I * Cl.dz σ * (ε * br Cl H c M j σ + br Cl H D M j σ)) σ := by
  have h := (hasDerivAt_trace_mid (heat H Cl.β * prodH Cl.toContour H ((tsort M).take j))
    (prodH Cl.toContour H ((tsort M).drop j)) (hasDerivAt_heis Cl H c hσ)).const_mul
    ((-1 : ℂ) ^ (inv M + nodd ((tsort M).drop j)))
  unfold br
  convert h using 1
  rw [hc, heis_neg, heis_add, heis_smul]
  simp only [mul_smul_comm, smul_mul_assoc, smul_neg, smul_add, mul_neg, neg_mul, mul_add,
    add_mul, trace_neg, trace_add, trace_smul, smul_eq_mul]
  ring

lemma br_glue (c : Matrix n n ℂ) (M : List (Ins n))
    (hgr : ∀ y ∈ M, c * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * c)) {j : ℕ}
    (hj : j < (tsort M).length) :
    br Cl H c M j ((tsort M)[j].t) = br Cl H c M (j + 1) ((tsort M)[j].t) := by
  set x := (tsort M)[j] with hx_def
  have hx : x ∈ M := mem_tsort.1 (List.getElem_mem hj)
  have hcx := hgr x hx
  unfold br
  rw [List.take_succ_eq_append_getElem hj, List.drop_eq_getElem_cons hj, prodH_append,
    prodH_cons, prodH_cons, prodH_nil, mul_one, nodd_cons, ← hx_def]
  set P := prodH Cl.toContour H (List.take j (tsort M))
  set R := prodH Cl.toContour H (List.drop (j + 1) (tsort M))
  have e : heis H (Cl.z x.t) c * heis H (Cl.z x.t) x.op =
      (if x.odd then -1 else 1 : ℂ) • (heis H (Cl.z x.t) x.op * heis H (Cl.z x.t) c) := by
    rw [heis_mul_heis, heis_mul_heis, hcx, heis_smul]
  have e2 : heat H Cl.β * P * heis H (Cl.z x.t) c * (heis H (Cl.z x.t) x.op * R) =
      (if x.odd then -1 else 1 : ℂ) •
        (heat H Cl.β * (P * heis H (Cl.z x.t) x.op) * heis H (Cl.z x.t) c * R) := by
    rw [← mul_assoc, mul_assoc (heat H Cl.β * P), e]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [e2, trace_smul, smul_eq_mul]
  cases x.odd <;> simp [pow_add]

lemma br_b (c : Matrix n n ℂ) (M : List (Ins n)) :
    br Cl H c M 0 Cl.b = (-1) ^ nodd M * br Cl H c M (tsort M).length Cl.a := by
  have e1 : I * Cl.z Cl.b = (Cl.β : ℂ) := by
    rw [Cl.zb]; ring_nf; rw [I_sq]; ring
  unfold br
  rw [List.take_zero, List.drop_zero, List.take_length, List.drop_length, prodH_nil]
  have hn : nodd ([] : List (Ins n)) = 0 := rfl
  have ha : heis H (Cl.z Cl.a) c = c := by rw [Cl.za]; simp [heis, heat_zero]
  have hb : heat H Cl.β * 1 * heis H (Cl.z Cl.b) c = c * heat H Cl.β := by
    rw [mul_one, heis, e1, ← mul_assoc, ← mul_assoc, ← heat_add, add_neg_cancel, heat_zero,
      one_mul]
  rw [hb, ha, hn, add_zero, mul_one, nodd_tsort, mul_assoc c, trace_mul_comm c, pow_add]
  ring

lemma tsort_getElem_insert (L : List (Ins n)) (x : Ins n) (hx : ∀ y ∈ L, y.t ≠ x.t) :
    ∃ h : split x.t (tsort L) < (tsort (L ++ [x])).length,
      (tsort (L ++ [x]))[split x.t (tsort L)] = x := by
  have hl : ((tsort L).take (split x.t (tsort L))).length = split x.t (tsort L) :=
    List.length_take_of_le (split_le _ _)
  have e := tsort_insert L x hx
  refine ⟨by rw [e]; simp [hl], ?_⟩
  simp only [e]
  rw [List.getElem_append_right (by omega)]
  simp [hl]

/-- **Merging.** The branch just after an odd insertion `A(τ)` is the equal-time product. -/
lemma br_merge (c A : Matrix n n ℂ) (L : List (Ins n)) {τ : ℝ} (hτ : ∀ y ∈ L, y.t ≠ τ) :
    br Cl H c (L ++ [⟨τ, A, true⟩]) (split τ (tsort L) + 1) τ =
      ctr Cl.toContour H (L ++ [⟨τ, A * c, false⟩]) := by
  rw [ctr_insert _ _ _ _ hτ]
  have hx : ∀ y ∈ L, y.t ≠ (⟨τ, A, true⟩ : Ins n).t := hτ
  unfold br
  rw [tsort_insert L _ hx, inv_insert L _ hx]
  set j := split τ (tsort L)
  have hl : ((tsort L).take j ++ [(⟨τ, A, true⟩ : Ins n)]).length = j + 1 := by
    simp [List.length_take_of_le (split_le _ _), j]
  have e : (tsort L).take j ++ (⟨τ, A, true⟩ : Ins n) :: (tsort L).drop j =
      ((tsort L).take j ++ [⟨τ, A, true⟩]) ++ (tsort L).drop j := by simp
  rw [e, List.take_left' hl, List.drop_left' hl, prodH_append, prodH_cons, prodH_nil, mul_one]
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]
  have hm : heat H Cl.β * (prodH Cl.toContour H ((tsort L).take j) * heis H (Cl.z τ) A) *
      heis H (Cl.z τ) c = heat H Cl.β * prodH Cl.toContour H ((tsort L).take j) *
        heis H (Cl.z τ) (A * c) := by
    rw [← heis_mul_heis]; simp only [mul_assoc]
  rw [hm, add_assoc, ← two_mul, pow_add, pow_mul]
  simp

lemma measurable_br (c : Matrix n n ℂ) (M : List (Ins n)) :
    Measurable fun σ => br Cl H c M (split σ (tsort M)) σ := by
  set F : ℝ × ℕ → ℂ := fun p => br Cl H c M p.2 p.1 with hF
  have h : Measurable F := by
    refine measurable_from_prod_countable_left fun j => ?_
    have e : (fun x => F (x, j)) = br Cl H c M j := rfl
    rw [e]
    exact (continuous_br Cl H c M j).measurable
  have hfun : (fun σ => br Cl H c M (split σ (tsort M)) σ) =
      F ∘ fun σ => (σ, split σ (tsort M)) := rfl
  rw [hfun]
  exact h.comp (measurable_id.prodMk (measurable_split _))

lemma br_bound (c : Matrix n n ℂ) (M : List (Ins n)) :
    ∃ C, ∀ σ ∈ Set.Icc Cl.a Cl.b, ‖br Cl H c M (split σ (tsort M)) σ‖ ≤ C := by
  choose C hC using fun j => isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc Cl.a Cl.b) (continuous_br Cl H c M j).continuousOn
  refine ⟨∑ j ∈ Finset.range ((tsort M).length + 1), |C j|, fun σ hσ => ?_⟩
  refine (hC _ σ hσ).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (split_le _ _)))

/-! ### Solving the equation of motion -/

lemma intervalIntegrable_of_bdd {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ σ ∈ Set.Icc Cl.a Cl.b, ‖f σ‖ ≤ C) {x y : ℝ} (hx : x ∈ Set.Icc Cl.a Cl.b)
    (hy : y ∈ Set.Icc Cl.a Cl.b) : IntervalIntegrable f volume x y := by
  have hab : Set.uIcc x y ⊆ Set.Icc Cl.a Cl.b := Set.uIcc_subset_Icc hx hy
  refine IntegrableOn.intervalIntegrable (Measure.integrableOn_of_bounded (M := C)
    measure_Icc_lt_top.ne hf.aestronglyMeasurable ?_)
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun σ hσ => ?_)
  exact hC σ (hab hσ)

lemma integral_ind {f : ℝ → ℂ} {a b τ : ℝ} (hab : a ≤ b) (haτ : a ≤ τ) (hτ : τ ≤ b) :
    ∫ σ in a..b, (if σ < τ then (1 : ℂ) else 0) * f σ = ∫ σ in a..τ, f σ := by
  have e : (fun σ => (if σ < τ then (1 : ℂ) else 0) * f σ) = (Set.Iio τ).indicator f := by
    funext σ
    by_cases h : σ < τ <;> simp [h, Set.indicator]
  rw [e, intervalIntegral.integral_of_le hab, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, intervalIntegral.integral_of_le haτ,
    integral_Ioc_eq_integral_Ioo]
  congr 2
  ext σ
  simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩

/-- **Equation of motion of a bath mode.** If `[H, c] = -(ε c + D)`, `c` graded-commutes with the
    insertions of an even list `L` and anticommutes with `A`, then the equal-time insertion
    `(A c)(τ)` is a convolution of `A(τ) D(σ)` with the free propagator of `c`. -/
theorem eom (c A D : Matrix n n ℂ) (ε : ℝ) (hc : H * c - c * H = -((ε : ℂ) • c + D))
    (L : List (Ins n)) (hL : ∀ x ∈ L, x.t ∈ Set.Icc Cl.a Cl.b) {τ : ℝ}
    (hτI : τ ∈ Set.Icc Cl.a Cl.b) (hτ : ∀ y ∈ L, y.t ≠ τ)
    (hgr : ∀ y ∈ L, c * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * c))
    (hA : c * A = -(A * c)) (hpar : Even (nodd L)) :
    ctr Cl.toContour H (L ++ [⟨τ, A * c, false⟩]) =
      ∫ σ in Cl.a..Cl.b, -I * Cl.dz σ * exp (-I * ε * (Cl.z τ - Cl.z σ)) *
        ((if σ < τ then 1 else 0 : ℂ) - (fermiOcc Cl.β ε : ℂ)) *
        ctr Cl.toContour H (L ++ [⟨τ, A, true⟩] ++ [⟨σ, D, true⟩]) := by
  set x0 : Ins n := ⟨τ, A, true⟩ with hx0
  set M := L ++ [x0] with hM_def
  set s := tsort M with hs_def
  have hM : ∀ x ∈ M, x.t ∈ Set.Icc Cl.a Cl.b := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hL x h
    · rw [List.mem_singleton.1 h]; exact hτI
  have hgrM : ∀ y ∈ M, c * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * c) := by
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · exact hgr y h
    · rw [List.mem_singleton.1 h]; simp [x0, hA]
  have hodd : (-1 : ℂ) ^ nodd M = -1 := by
    obtain ⟨k, hk⟩ := hpar
    have h1 : nodd [x0] = 1 := rfl
    rw [hM_def, nodd_append, hk, h1, pow_succ, ← two_mul, pow_mul]
    simp
  have hsorted : Sorted s := sorted_tsort M
  have hin : ∀ y ∈ s, Cl.a ≤ y.t ∧ y.t ≤ Cl.b := fun y hy => hM y (mem_tsort.1 hy)
  have hm := brk_mem Cl hM
  set e : ℝ → ℂ := fun σ => exp (I * ε * Cl.z σ) with he
  have hec : Continuous e := Complex.continuous_exp.comp (continuous_const.mul Cl.cont)
  obtain ⟨E, hE⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc Cl.a Cl.b)
    hec.continuousOn
  obtain ⟨CD, hCD⟩ := br_bound Cl H D M
  set g : ℝ → ℂ := fun σ => -I * Cl.dz σ * e σ * br Cl H D M (split σ s) σ with hg
  have hgm : Measurable g :=
    ((measurable_const.mul Cl.dz_meas).mul hec.measurable).mul (measurable_br Cl H D M)
  have hgb : ∀ σ ∈ Set.Icc Cl.a Cl.b, ‖g σ‖ ≤ Cl.M * E * CD := by
    intro σ hσ
    have h0 : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le σ)
    simp only [g, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact mul_le_mul (mul_le_mul (Cl.dz_le σ) (hE σ hσ) (norm_nonneg _) h0) (hCD σ hσ)
      (norm_nonneg _) (mul_nonneg h0 ((norm_nonneg _).trans (hE σ hσ)))
  have hgi : ∀ {x y : ℝ}, x ∈ Set.Icc Cl.a Cl.b → y ∈ Set.Icc Cl.a Cl.b →
      IntervalIntegrable g volume x y := fun hx hy => intervalIntegrable_of_bdd Cl hgm hgb hx hy
  set φ : ℕ → ℝ → ℂ := fun j σ => e σ * br Cl H c M j σ with hφ
  have tel : ∀ k ≤ s.length, ∫ σ in brk Cl.a Cl.b s (k + 1)..brk Cl.a Cl.b s 0, g σ =
      φ 0 (brk Cl.a Cl.b s 0) - φ k (brk Cl.a Cl.b s (k + 1)) := fun k hk =>
    (telescope (g := g) (F := φ) (t := brk Cl.a Cl.b s) Cl.hS k
      (fun j hj => brk_anti Cl.hab.le hsorted hin (by omega))
      (fun j _ => (hec.mul (continuous_br Cl H c M j)).continuousOn)
      (fun j hj σ hσ => by
        have h1 := (hm (j + 1)).1.trans_lt hσ.1.1
        have h2 := hσ.1.2.trans_le (hm j).2
        have hz := Cl.hdz σ ⟨⟨h1, h2⟩, hσ.2⟩
        have hd := ((hz.const_mul (I * ε)).cexp).mul (hasDerivAt_br Cl H c D ε hc M j hz)
        have hsp : split σ s = j := split_eq hsorted (by omega) hσ.1.1 hσ.1.2
        convert hd using 1
        simp only [g, e, hsp]
        ring)
      (fun j _ => hgi (hm (j + 1)) (hm j))
      (fun j hj => by
        simp only [φ]
        rw [brk_succ (by omega), br_glue Cl H c M hgrM (show j < s.length by omega)])).1
  have hτ' : ∀ y ∈ L, y.t ≠ x0.t := hτ
  have hlen : s.length = (tsort L).length + 1 := by
    rw [hs_def, tsort, tsort, (List.perm_insertionSort Ins.le M).length_eq,
      (List.perm_insertionSort Ins.le L).length_eq, hM_def, List.length_append,
      List.length_singleton]
  set j0 := split τ (tsort L) with hj0
  have hj0le : j0 ≤ (tsort L).length := split_le _ _
  obtain ⟨hj0s, hx⟩ := tsort_getElem_insert L x0 hτ'
  have hbτ : brk Cl.a Cl.b s (j0 + 1) = τ := by
    rw [brk_succ hj0s]
    exact congrArg Ins.t hx
  have hfull := tel s.length le_rfl
  have hpart := tel j0 (by omega)
  have hb0 : brk Cl.a Cl.b s 0 = Cl.b := rfl
  rw [brk_length, hb0] at hfull
  rw [hbτ, hb0] at hpart
  have hglue : br Cl H c M j0 τ = br Cl H c M (j0 + 1) τ := by
    have h := br_glue Cl H c M hgrM hj0s
    rwa [show (tsort M)[j0].t = τ from congrArg Ins.t hx] at h
  have hmerge := br_merge Cl H c A L hτ
  have hbd := br_b Cl H c M
  rw [hodd] at hbd
  have heb : e Cl.b = (Real.exp (ε * Cl.β) : ℂ) := by
    have h : I * ε * Cl.z Cl.b = ((ε * Cl.β : ℝ) : ℂ) := by
      rw [Cl.zb]; push_cast; ring_nf; rw [I_sq]; ring
    simp only [e]
    rw [h, Complex.ofReal_exp]
  have hea : e Cl.a = 1 := by simp [e, Cl.za]
  have hgab : IntervalIntegrable g volume Cl.a Cl.b :=
    hgi ⟨le_rfl, Cl.hab.le⟩ ⟨Cl.hab.le, le_rfl⟩
  have h1 : IntervalIntegrable (fun σ => (if σ < τ then 1 else 0 : ℂ) * g σ) volume Cl.a Cl.b := by
    have e1 : (fun σ => (if σ < τ then 1 else 0 : ℂ) * g σ) = (Set.Iio τ).indicator g := by
      funext σ; by_cases h : σ < τ <;> simp [h, Set.indicator]
    rw [e1, intervalIntegrable_iff_integrableOn_Ioc_of_le Cl.hab.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Cl.hab.le).1 hgab).indicator
      measurableSet_Iio
  have hint : ∫ σ in Cl.a..Cl.b, -I * Cl.dz σ * exp (-I * ε * (Cl.z τ - Cl.z σ)) *
      ((if σ < τ then 1 else 0 : ℂ) - (fermiOcc Cl.β ε : ℂ)) *
      ctr Cl.toContour H (L ++ [⟨τ, A, true⟩] ++ [⟨σ, D, true⟩]) =
      ∫ σ in Cl.a..Cl.b, exp (-I * ε * Cl.z τ) *
        ((if σ < τ then 1 else 0 : ℂ) * g σ - (fermiOcc Cl.β ε : ℂ) * g σ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_not_time M] with σ hσ _
    rw [show L ++ [(⟨τ, A, true⟩ : Ins n)] = M from rfl, ← br_eq_ctr Cl H D M hσ]
    simp only [g, e]
    rw [show -I * ε * (Cl.z τ - Cl.z σ) = -I * ε * Cl.z τ + I * ε * Cl.z σ by ring,
      Complex.exp_add]
    ring
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hgi ⟨le_rfl, Cl.hab.le⟩ hτI)
    (hgi hτI ⟨Cl.hab.le, le_rfl⟩)
  rw [hint, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1
    (hgab.const_mul _), intervalIntegral.integral_const_mul, integral_ind Cl.hab.le hτI.1 hτI.2,
    ← hmerge]
  have hGa : ∫ σ in Cl.a..τ, g σ = (∫ σ in Cl.a..Cl.b, g σ) - ∫ σ in τ..Cl.b, g σ := by
    rw [← hadj]; ring
  rw [hGa, hfull, hpart]
  simp only [φ]
  rw [heb, hea, hbd, hglue]
  have hnF : (fermiOcc Cl.β ε : ℂ) * ((Real.exp (ε * Cl.β) : ℂ) + 1) = 1 := by
    have hp : (0 : ℝ) < 1 + Real.exp (Cl.β * ε) := by positivity
    have hp' : (1 : ℂ) + cexp (Cl.β * ε) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [fermiOcc]
    push_cast
    rw [mul_comm (ε : ℂ) Cl.β, add_comm _ (1 : ℂ)]
    field_simp
  have hee : exp (-I * ε * Cl.z τ) * e τ = 1 := by
    simp only [e]
    rw [← Complex.exp_add]
    ring_nf
    simp
  linear_combination (-(br Cl H c M (j0 + 1) τ)) * hee +
    (-(exp (-I * ε * Cl.z τ) * br Cl H c M s.length Cl.a)) * hnF

end

end ImpurityComplexity.Hyb
