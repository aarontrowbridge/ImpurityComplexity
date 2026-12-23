import ImpurityComplexity.HybPieces

/-!
# Duhamel's formula on a closed contour

`H(u) = H₀ + u B`. Switching the Hamiltonian from `H(u)` to `H(v)` at a point `τ` that moves along
the contour interpolates between the two contour-ordered traces (`ctr_sub`):
`⟨T_C L⟩_{H(v)} - ⟨T_C L⟩_{H(u)} = i (u - v) ∫ ż(τ) ⟨T_C L B(τ)⟩_{switched} dτ`. Hence the
derivative in the coupling inserts `-i ∫ ż(τ) B(τ) dτ` (`hasDerivAt_ctr`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Calculus of `heat` -/

lemma continuous_mexp : Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous

lemma heat_cancel (H : Matrix n n ℂ) (w : ℂ) (R : Matrix n n ℂ) :
    heat H w * (heat H (-w) * R) = R := by
  rw [← mul_assoc, ← heat_add, add_neg_cancel, heat_zero, one_mul]

lemma heat_cancel' (H : Matrix n n ℂ) (w : ℂ) (R : Matrix n n ℂ) :
    heat H (-w) * (heat H w * R) = R := by
  rw [← mul_assoc, ← heat_add, neg_add_cancel, heat_zero, one_mul]

lemma heat_comm (H : Matrix n n ℂ) (w : ℂ) : heat H w * H = H * heat H w :=
  (Commute.exp_left ((Commute.refl H).neg_left.smul_left w)).eq

lemma hasDerivAt_heat_mul (H : Matrix n n ℂ) (c : ℂ) {f : ℝ → ℂ} {f' : ℂ} {τ : ℝ}
    (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun τ => heat H (c * f τ)) ((c * f') • (heat H (c * f τ) * -H)) τ := by
  have h1 : HasDerivAt (heat H) (heat H (c * f τ) * -H) (c * f τ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) (-H) (c * f τ)
  exact h1.scomp τ (hf.const_mul c)

/-- The trace as a continuous real-linear map. -/
def trL : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap ((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ)

lemma hasDerivAt_trace_mid (C₁ C₂ : Matrix n n ℂ) {m : ℝ → Matrix n n ℂ} {m' : Matrix n n ℂ}
    {τ : ℝ} (hm : HasDerivAt m m' τ) :
    HasDerivAt (fun τ => (C₁ * m τ * C₂).trace) (C₁ * m' * C₂).trace τ := by
  have h := (trL (n := n)).hasFDerivAt.comp_hasDerivAt τ ((hm.const_mul C₁).mul_const C₂)
  exact h

/-! ### The switched traces -/

variable (Cl : Closed) (H₀ B : Matrix n n ℂ)

/-- The Hamiltonian `H₀ + u B`. -/
def Hl (u : ℝ) : Matrix n n ℂ := H₀ + (u : ℂ) • B

lemma continuous_heat₂ {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    Continuous fun p : ℝ × ℝ => heat (Hl H₀ B p.1) (f p) := by
  have h : Continuous fun p : ℝ × ℝ => f p • -(H₀ + (p.1 : ℂ) • B) := by fun_prop
  exact continuous_mexp.comp h

lemma continuous_heatl (w : ℂ) : Continuous fun u : ℝ => heat (Hl H₀ B u) w := by
  have h : Continuous fun u : ℝ => w • -(H₀ + (u : ℂ) • B) := by fun_prop
  exact continuous_mexp.comp h

lemma continuous_prodH (C : Contour) (l : List (Ins n)) :
    Continuous fun u : ℝ => prodH C (Hl H₀ B u) l := by
  induction l with
  | nil => simp only [prodH, List.map_nil, List.prod_nil]; exact continuous_const
  | cons y l ih =>
    simp only [prodH_cons]
    exact (((continuous_heatl H₀ B _).mul continuous_const).mul (continuous_heatl H₀ B _)).mul ih

/-- The switched trace on the `j`-th piece: `H(u)` later than `τ`, `H(v)` earlier. -/
def swb (u v : ℝ) (L : List (Ins n)) (j : ℕ) (τ : ℝ) : ℂ :=
  (-1) ^ inv L * (heat (Hl H₀ B u) Cl.β * prodH Cl.toContour (Hl H₀ B u) ((tsort L).take j) *
    (heat (Hl H₀ B u) (-(I * Cl.z τ)) * heat (Hl H₀ B v) (I * Cl.z τ)) *
    prodH Cl.toContour (Hl H₀ B v) ((tsort L).drop j)).trace

/-- The switched trace with `B` inserted at the switch point. -/
def swd (u v : ℝ) (L : List (Ins n)) (j : ℕ) (τ : ℝ) : ℂ :=
  (-1) ^ inv L * (heat (Hl H₀ B u) Cl.β * prodH Cl.toContour (Hl H₀ B u) ((tsort L).take j) *
    (heat (Hl H₀ B u) (-(I * Cl.z τ)) * B * heat (Hl H₀ B v) (I * Cl.z τ)) *
    prodH Cl.toContour (Hl H₀ B v) ((tsort L).drop j)).trace

lemma continuous_swb (u v : ℝ) (L : List (Ins n)) (j : ℕ) : Continuous (swb Cl H₀ B u v L j) := by
  have hz := Cl.cont
  have h1 : Continuous fun τ => heat (Hl H₀ B u) (-(I * Cl.z τ)) :=
    (differentiable_heat (Hl H₀ B u)).continuous.comp (continuous_const.mul hz).neg
  have h2 : Continuous fun τ => heat (Hl H₀ B v) (I * Cl.z τ) :=
    (differentiable_heat (Hl H₀ B v)).continuous.comp (continuous_const.mul hz)
  exact continuous_const.mul ((continuous_trace (n := n)).comp
    ((continuous_const.mul (h1.mul h2)).mul continuous_const))

lemma continuous_swd₂ (u : ℝ) (L : List (Ins n)) (j : ℕ) :
    Continuous fun p : ℝ × ℝ => swd Cl H₀ B u p.1 L j p.2 := by
  have hz : Continuous fun p : ℝ × ℝ => Cl.z p.2 := Cl.cont.comp continuous_snd
  have h1 : Continuous fun p : ℝ × ℝ => heat (Hl H₀ B u) (-(I * Cl.z p.2)) :=
    (differentiable_heat (Hl H₀ B u)).continuous.comp (continuous_const.mul hz).neg
  have h2 : Continuous fun p : ℝ × ℝ => heat (Hl H₀ B p.1) (I * Cl.z p.2) :=
    continuous_heat₂ H₀ B (continuous_const.mul hz)
  have h3 : Continuous fun p : ℝ × ℝ => prodH Cl.toContour (Hl H₀ B p.1) ((tsort L).drop j) :=
    (continuous_prodH H₀ B _ _).comp continuous_fst
  exact continuous_const.mul ((continuous_trace (n := n)).comp
    ((continuous_const.mul ((h1.mul continuous_const).mul h2)).mul h3))

lemma mid_algebra (X Y Hu Hv B : Matrix n n ℂ) (c d : ℂ) (hY : Y * Hv = Hv * Y)
    (hH : Hu - Hv = d • B) :
    ((-c) • (X * -Hu)) * Y + X * (c • (Y * -Hv)) = (c * d) • (X * B * Y) := by
  have h1 : X * Hu * Y - X * Hv * Y = d • (X * B * Y) := by
    rw [← sub_mul, ← mul_sub, hH, mul_smul_comm, smul_mul_assoc]
  have h2 : ((-c) • (X * -Hu)) * Y + X * (c • (Y * -Hv)) = c • (X * Hu * Y - X * Hv * Y) := by
    rw [mul_neg, smul_neg, neg_smul, neg_neg, mul_neg, smul_neg, mul_neg, hY, smul_sub,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc, sub_eq_add_neg]
  rw [h2, h1, smul_smul]

lemma hasDerivAt_swb (u v : ℝ) (L : List (Ins n)) (j : ℕ) {τ : ℝ}
    (hτ : HasDerivAt Cl.z (Cl.dz τ) τ) :
    HasDerivAt (swb Cl H₀ B u v L j) (I * Cl.dz τ * ((u - v : ℝ) : ℂ) * swd Cl H₀ B u v L j τ)
      τ := by
  have e : ∀ σ, -(I * Cl.z σ) = (-I) * Cl.z σ := fun σ => by ring
  have h1 := hasDerivAt_heat_mul (Hl H₀ B u) (-I) hτ
  have h2 := hasDerivAt_heat_mul (Hl H₀ B v) I hτ
  have hm := h1.mul h2
  rw [neg_mul I, mid_algebra _ _ _ _ B (I * Cl.dz τ) ((u - v : ℝ) : ℂ) (heat_comm _ _)
    (by simp only [Hl]; push_cast; rw [sub_smul]; abel)] at hm
  · have h := (hasDerivAt_trace_mid (heat (Hl H₀ B u) Cl.β *
      prodH Cl.toContour (Hl H₀ B u) ((tsort L).take j))
      (prodH Cl.toContour (Hl H₀ B v) ((tsort L).drop j)) hm).const_mul ((-1 : ℂ) ^ inv L)
    unfold swb swd
    simp only [e]
    convert h using 1
    rw [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    ring

/-! ### Gluing the pieces -/

lemma prodH_nil (C : Contour) (H : Matrix n n ℂ) : prodH C H ([] : List (Ins n)) = 1 := rfl

lemma glue (Hu Hv A : Matrix n n ℂ) (w : ℂ) :
    heat Hu (-(I * w)) * heat Hv (I * w) * heis Hv w A =
      heis Hu w A * (heat Hu (-(I * w)) * heat Hv (I * w)) := by
  simp only [heis, mul_assoc]
  rw [heat_cancel, heat_cancel]

lemma swb_glue (u v : ℝ) (L : List (Ins n)) {j : ℕ} (hj : j < (tsort L).length) :
    swb Cl H₀ B u v L j ((tsort L)[j].t) = swb Cl H₀ B u v L (j + 1) ((tsort L)[j].t) := by
  set x := (tsort L)[j]
  have hm : ∀ (P Q R : Matrix n n ℂ), P * Q * (heat (Hl H₀ B u) (-(I * Cl.z x.t)) *
      heat (Hl H₀ B v) (I * Cl.z x.t)) * (heis (Hl H₀ B v) (Cl.z x.t) x.op * R) =
      P * (Q * (heis (Hl H₀ B u) (Cl.z x.t) x.op * 1)) * (heat (Hl H₀ B u) (-(I * Cl.z x.t)) *
      heat (Hl H₀ B v) (I * Cl.z x.t)) * R := by
    intro P Q R
    rw [mul_one, ← mul_assoc, mul_assoc (P * Q), glue]
    simp only [mul_assoc]
  unfold swb
  rw [List.take_succ_eq_append_getElem hj, List.drop_eq_getElem_cons hj, prodH_append,
    prodH_cons, prodH_cons, prodH_nil, hm]

lemma swb_b (u v : ℝ) (L : List (Ins n)) :
    swb Cl H₀ B u v L 0 Cl.b = ctr Cl.toContour (Hl H₀ B v) L := by
  have e1 : I * Cl.z Cl.b = (Cl.β : ℂ) := by
    rw [Cl.zb]; ring_nf; rw [I_sq]; ring
  unfold swb
  rw [e1, List.take_zero, List.drop_zero, prodH_nil, mul_one,
    ← mul_assoc, ← heat_add, add_neg_cancel, heat_zero, one_mul, ctr]
  rfl

lemma swb_a (u v : ℝ) (L : List (Ins n)) :
    swb Cl H₀ B u v L (tsort L).length Cl.a = ctr Cl.toContour (Hl H₀ B u) L := by
  unfold swb
  rw [Cl.za, mul_zero, neg_zero, heat_zero, heat_zero, mul_one, List.take_length,
    List.drop_length, prodH_nil, mul_one, mul_one, ctr]
  rfl

/-! ### Bounds and measurability -/

lemma swd_bound (u v₁ v₂ : ℝ) (L : List (Ins n)) (m : ℕ) : ∃ C, ∀ v ∈ Set.Icc v₁ v₂,
    ∀ τ ∈ Set.Icc Cl.a Cl.b, ∀ j ≤ m, ‖swd Cl H₀ B u v L j τ‖ ≤ C := by
  choose C hC using fun j => (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc v₁ v₂ ×ˢ Set.Icc Cl.a Cl.b) (continuous_swd₂ Cl H₀ B u L j).continuousOn
  refine ⟨∑ j ∈ Finset.range (m + 1), |C j|, fun v hv τ hτ j hj => ?_⟩
  refine (hC j (v, τ) ⟨hv, hτ⟩).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

lemma continuous_swd (u v : ℝ) (L : List (Ins n)) (j : ℕ) :
    Continuous (swd Cl H₀ B u v L j) := by
  have hz := Cl.cont
  have h1 : Continuous fun τ => heat (Hl H₀ B u) (-(I * Cl.z τ)) :=
    (differentiable_heat (Hl H₀ B u)).continuous.comp (continuous_const.mul hz).neg
  have h2 : Continuous fun τ => heat (Hl H₀ B v) (I * Cl.z τ) :=
    (differentiable_heat (Hl H₀ B v)).continuous.comp (continuous_const.mul hz)
  exact continuous_const.mul ((continuous_trace (n := n)).comp
    ((continuous_const.mul ((h1.mul continuous_const).mul h2)).mul continuous_const))

lemma measurable_swd (u v : ℝ) (L : List (Ins n)) :
    Measurable fun τ => swd Cl H₀ B u v L (split τ (tsort L)) τ := by
  set F : ℝ × ℕ → ℂ := fun p => swd Cl H₀ B u v L p.2 p.1 with hF
  have h : Measurable F := by
    refine measurable_from_prod_countable_left fun j => ?_
    have e : (fun x => F (x, j)) = swd Cl H₀ B u v L j := rfl
    rw [e]
    exact (continuous_swd Cl H₀ B u v L j).measurable
  have hfun : (fun τ => swd Cl H₀ B u v L (split τ (tsort L)) τ) =
      F ∘ fun τ => (τ, split τ (tsort L)) := rfl
  rw [hfun]
  exact h.comp (measurable_id.prodMk (measurable_split _))

lemma integrable_swd (u v₁ v₂ : ℝ) (L : List (Ins n)) : ∃ C, ∀ v ∈ Set.Icc v₁ v₂,
    ∀ τ ∈ Set.Icc Cl.a Cl.b, ‖Cl.dz τ * swd Cl H₀ B u v L (split τ (tsort L)) τ‖ ≤ C := by
  obtain ⟨C, hC⟩ := swd_bound Cl H₀ B u v₁ v₂ L (tsort L).length
  refine ⟨Cl.M * C, fun v hv τ hτ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (Cl.dz_le τ) (hC v hv τ hτ _ (split_le _ _)) (norm_nonneg _)
    ((norm_nonneg _).trans (Cl.dz_le τ))

lemma intervalIntegrable_swd (u v : ℝ) (L : List (Ins n)) {x y : ℝ}
    (hx : x ∈ Set.Icc Cl.a Cl.b) (hy : y ∈ Set.Icc Cl.a Cl.b) :
    IntervalIntegrable (fun τ => Cl.dz τ * swd Cl H₀ B u v L (split τ (tsort L)) τ) volume x y := by
  obtain ⟨C, hC⟩ := integrable_swd Cl H₀ B u v v L
  have hab : Set.uIcc x y ⊆ Set.Icc Cl.a Cl.b := Set.uIcc_subset_Icc hx hy
  refine IntegrableOn.intervalIntegrable (Measure.integrableOn_of_bounded (M := C)
    measure_Icc_lt_top.ne ((Cl.dz_meas.mul (measurable_swd Cl H₀ B u v L)).aestronglyMeasurable)
    ?_)
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun τ hτ => ?_)
  exact hC v ⟨le_rfl, le_rfl⟩ τ (hab hτ)

/-! ### Duhamel's formula -/

lemma brk_mem {L : List (Ins n)} (hL : ∀ x ∈ L, x.t ∈ Set.Icc Cl.a Cl.b) (j : ℕ) :
    brk Cl.a Cl.b (tsort L) j ∈ Set.Icc Cl.a Cl.b := by
  rcases j with _ | j
  · exact ⟨Cl.hab.le, le_rfl⟩
  · rcases Nat.lt_or_ge j (tsort L).length with h | h
    · rw [brk_succ h]
      exact hL _ (mem_tsort.1 (List.getElem_mem h))
    · simp only [brk, List.getElem?_eq_none h, Option.map_none, Option.getD_none]
      exact ⟨le_rfl, Cl.hab.le⟩

/-- **Switching the Hamiltonian.** -/
theorem ctr_sub (u v : ℝ) (L : List (Ins n)) (hL : ∀ x ∈ L, x.t ∈ Set.Icc Cl.a Cl.b) :
    ctr Cl.toContour (Hl H₀ B v) L - ctr Cl.toContour (Hl H₀ B u) L =
      ∫ τ in Cl.a..Cl.b, I * ((u - v : ℝ) : ℂ) *
        (Cl.dz τ * swd Cl H₀ B u v L (split τ (tsort L)) τ) := by
  set s := tsort L with hs_def
  have hs : Sorted s := sorted_tsort L
  have hin : ∀ y ∈ s, Cl.a ≤ y.t ∧ y.t ≤ Cl.b := fun y hy => hL y (mem_tsort.1 hy)
  have hm := brk_mem Cl hL
  obtain ⟨h, -⟩ := telescope (g := fun τ => I * ((u - v : ℝ) : ℂ) *
      (Cl.dz τ * swd Cl H₀ B u v L (split τ s) τ)) (F := swb Cl H₀ B u v L)
    (t := brk Cl.a Cl.b s) Cl.hS s.length
    (fun j hj => brk_anti Cl.hab.le hs hin hj)
    (fun j _ => (continuous_swb Cl H₀ B u v L j).continuousOn)
    (fun j hj σ hσ => by
      have h1 := (hm (j + 1)).1.trans_lt hσ.1.1
      have h2 := hσ.1.2.trans_le (hm j).2
      have hd := hasDerivAt_swb Cl H₀ B u v L j (Cl.hdz σ ⟨⟨h1, h2⟩, hσ.2⟩)
      rw [split_eq hs hj hσ.1.1 hσ.1.2]
      convert hd using 1
      ring)
    (fun j _ => ((intervalIntegrable_swd Cl H₀ B u v L (hm (j + 1)) (hm j)).const_mul _))
    (fun j hj => by
      rw [brk_succ hj]
      exact swb_glue Cl H₀ B u v L hj)
  have hb0 : brk Cl.a Cl.b s 0 = Cl.b := rfl
  rw [brk_length, hb0] at h
  rw [h, swb_b, swb_a]

/-- **Duhamel's formula on the contour.** The derivative in the coupling, as an integral of
    switched traces. -/
theorem hasDerivAt_ctr_swd (u : ℝ) (L : List (Ins n)) (hL : ∀ x ∈ L, x.t ∈ Set.Icc Cl.a Cl.b) :
    HasDerivAt (fun u => ctr Cl.toContour (Hl H₀ B u) L)
      (-I * ∫ τ in Cl.a..Cl.b, Cl.dz τ * swd Cl H₀ B u u L (split τ (tsort L)) τ) u := by
  set Φ := fun v => ∫ τ in Cl.a..Cl.b, Cl.dz τ * swd Cl H₀ B u v L (split τ (tsort L)) τ
  have hΦ : ContinuousAt Φ u := by
    obtain ⟨C, hC⟩ := integrable_swd Cl H₀ B u (u - 1) (u + 1) L
    have hnhds : Set.Icc (u - 1) (u + 1) ∈ nhds u := Icc_mem_nhds (by linarith) (by linarith)
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C)
      (Filter.Eventually.of_forall fun v =>
        (Cl.dz_meas.mul (measurable_swd Cl H₀ B u v L)).aestronglyMeasurable)
      (Filter.eventually_of_mem hnhds fun v hv => Filter.Eventually.of_forall fun τ hτ => ?_)
      intervalIntegrable_const (Filter.Eventually.of_forall fun τ _ => ?_)
    · rw [Set.uIoc_of_le Cl.hab.le] at hτ
      exact hC v hv τ ⟨hτ.1.le, hτ.2⟩
    · exact continuousAt_const.mul
        ((continuous_swd₂ Cl H₀ B u L _).comp (continuous_id.prodMk continuous_const)).continuousAt
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Filter.Tendsto (fun v => -I * Φ v) (nhdsWithin u {u}ᶜ) (nhds (-I * Φ u)) :=
    ((continuousAt_const.mul hΦ).tendsto).mono_left nhdsWithin_le_nhds
  refine ht.congr' (eventually_nhdsWithin_of_forall fun v hv => ?_)
  rw [slope_def_module, ctr_sub Cl H₀ B u v L hL, intervalIntegral.integral_const_mul]
  have hv' : ((v : ℂ) - u) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast Set.mem_compl_singleton_iff.1 hv
  simp only [Φ, Complex.real_smul]
  push_cast
  field_simp
  ring

lemma swd_eq_ctr (u : ℝ) (L : List (Ins n)) {τ : ℝ} (hτ : ∀ y ∈ L, y.t ≠ τ) :
    swd Cl H₀ B u u L (split τ (tsort L)) τ =
      ctr Cl.toContour (Hl H₀ B u) (L ++ [⟨τ, B, false⟩]) := by
  rw [ctr_insert _ _ _ _ hτ]
  simp only [swd, heis, Bool.false_eq_true, ite_false, add_zero]

lemma ae_not_time (L : List (Ins n)) : ∀ᵐ τ : ℝ, ∀ y ∈ L, y.t ≠ τ := by
  have h : ((L.map Ins.t).toFinset : Set ℝ).Finite := Finset.finite_toSet _
  filter_upwards [h.countable.ae_notMem volume] with τ hτ y hy e
  exact hτ (by simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]; exact ⟨y, hy, e⟩)

/-- **Duhamel's formula on the contour.** The derivative of a contour-ordered trace in the
    coupling `u` of `H₀ + u B` inserts `-i ∫ ż(τ) B(τ) dτ`. -/
theorem hasDerivAt_ctr (u : ℝ) (L : List (Ins n)) (hL : ∀ x ∈ L, x.t ∈ Set.Icc Cl.a Cl.b) :
    HasDerivAt (fun u => ctr Cl.toContour (Hl H₀ B u) L)
      (-I * ∫ τ in Cl.a..Cl.b, Cl.dz τ * ctr Cl.toContour (Hl H₀ B u) (L ++ [⟨τ, B, false⟩]))
      u := by
  convert hasDerivAt_ctr_swd Cl H₀ B u L hL using 2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_not_time L] with τ hτ _
  rw [swd_eq_ctr Cl H₀ B u L hτ]

end

end ImpurityComplexity.Hyb
