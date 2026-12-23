import ImpurityComplexity.DMFTFullStable
import Batteries.Tactic.OpenPrivate

/-!
# The impurity in continuous time as a functional on `L¹(C × C)`

`hybFun I` is the hybridization functional of an impurity `I` with a time-independent Hamiltonian,
as an `ImpFun` with `c = 1`. The kernels of discrete baths are dominated (`dominated_bath`): the
functional at such a kernel is the thermal trace of impurity and bath divided by the partition
function of the bath. `bathL1 Cl W` is the set of hybridization functions of discrete baths of total
weight `W` in `L¹(C × C)`; the self-consistency map sends every discrete bath to one of total weight
`t²` (`dmft_step_bath`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator ENNReal

open private ae_pairwise_ne_pairs coupledFullH_herm coupledBathH_herm trace_heat_pos_re
  norm_kron_one_le greenIns_norm greenIns_pairwise greenIns_even greenIns_P hyb_congr_ae
  kerOf_eq_ae_bathK from ImpurityComplexity.DMFTUnconditional

open private hyb_zero_kernel integrable_bathK from ImpurityComplexity.BathIntegration

variable {n : Type*} [Fintype n] [DecidableEq n] {Cl : Closed}

/-! ### Admissible insertions -/

/-- External insertions: contractions at distinct points of the contour, even in total and graded by
    the fermion parity of the impurity. -/
structure Adm (Cl : Closed) (I : ImpurityData n) (X : List (Ins n)) : Prop where
  norm : ∀ x ∈ X, ‖x.op‖ ≤ 1
  mem : ∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b
  ne : X.Pairwise fun x y => x.t ≠ y.t
  even : Even (nodd X)
  parity : ∀ y ∈ X, I.P * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * I.P)

variable (I : ImpurityData n)

lemma adm_nil : Adm Cl I [] := ⟨by simp, by simp, by simp, ⟨0, by simp [nodd]⟩, by simp⟩

lemma adm_green (q : CT Cl × CT Cl) : Adm Cl I (greenIns I.d q.1.1 q.2.1) where
  norm := greenIns_norm I _ _
  mem x hx := by
    unfold greenIns at hx; split_ifs at hx
    · simp only [List.mem_singleton] at hx; subst hx; exact q.1.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> [exact q.1.2; exact q.2.2]
  ne := greenIns_pairwise I.d _ _
  even := greenIns_even I.d _ _
  parity := greenIns_P I _ _

lemma ImpurityData.hP_dH : I.P * I.dᴴ = -(I.dᴴ * I.P) := by
  have h := congrArg conjTranspose I.hP_d
  simp only [conjTranspose_mul, I.hP_herm.eq, conjTranspose_neg] at h
  have h' := congrArg Neg.neg h
  simpa using h'.symm

lemma even_nodd_pairs (d : Matrix n n ℂ) {m : ℕ} (u : Fin m → ℝ × ℝ) : Even (nodd (pairs d u)) := by
  have hlen : ∀ l : List (ℝ × ℝ), Even (nodd (l.flatMap (pblock d))) := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp [nodd]⟩
    | cons _ l ih =>
      rcases ih with ⟨r, hr⟩
      refine ⟨r + 1, ?_⟩
      simp only [List.flatMap_cons, pblock, nodd, List.countP_append, List.countP_cons,
        List.countP_nil, ↓reduceIte] at hr ⊢
      rw [hr]; ring
  exact hlen (List.ofFn u)

/-- Adding pairs `d†d` at almost every choice of points keeps a list admissible. -/
lemma Adm.pairs {X : List (Ins n)} (h : Adm Cl I X) (a : ℕ) :
    ∀ᵐ u ∂pm (cm Cl) a, Adm Cl I (X ++ pairs I.d u) := by
  filter_upwards [ae_pairwise_ne_pairs Cl I.d X h.ne a, ae_times Cl h.mem I.d a] with u h1 h2
  refine ⟨norm_op_le_of_mem I.hd_norm h.norm u, h2, h1, ?_, fun y hy => ?_⟩
  · rw [show nodd (X ++ Hyb.pairs I.d u) = nodd X + nodd (Hyb.pairs I.d u) by
      simp [nodd, List.countP_append]]
    exact h.even.add (even_nodd_pairs I.d u)
  · rcases List.mem_append.mp hy with hyX | hyp
    · exact h.parity y hyX
    · simp only [Hyb.pairs, pblock, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at hyp
      rcases hyp with ⟨_, -, rfl | rfl⟩
      · simpa using I.hP_dH
      · simpa using I.hP_d

/-! ### The functional -/

/-- The value of the functional is measurable in external times that depend measurably on a
    parameter. -/
lemma measurable_hyb_param {Ω : Type*} [MeasurableSpace Ω] (C : Contour) (μ : Measure ℝ)
    [IsFiniteMeasure μ] {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {K : ℝ × ℝ → ℂ} (hKm : Measurable K) (hK : Integrable K (μ.prod μ))
    (T : List ((Ω → ℝ) × Matrix n n ℂ × Bool)) (hT : ∀ e ∈ T, Measurable e.1)
    (hTn : ∀ e ∈ T, ‖e.2.1‖ ≤ 1) :
    Measurable fun ω => hyb C μ H d K (T.map fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n)) := by
  have hterm : ∀ m : ℕ, Measurable fun ω =>
      term C μ H d K (T.map fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n)) m := by
    intro m
    let T' : List ((Ω × (Fin m → ℝ × ℝ) → ℝ) × Matrix n n ℂ × Bool) :=
      T.map (fun e => (fun p => e.1 p.1, e.2.1, e.2.2)) ++
      (List.finRange m).flatMap fun j =>
        [(fun p => (p.2 j).1, dᴴ, true), (fun p => (p.2 j).2, d, true)]
    have hT' : ∀ e ∈ T', Measurable e.1 := by
      intro e he
      simp only [T', List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨x, hx, rfl⟩ | ⟨j, rfl | rfl⟩
      · exact (hT x hx).comp measurable_fst
      · exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
      · exact measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)
    have hctr : Measurable fun p : Ω × (Fin m → ℝ × ℝ) =>
        ctr C H ((T.map fun e => (⟨e.1 p.1, e.2.1, e.2.2⟩ : Ins n)) ++ pairs d p.2) := by
      have h := measurable_ctr C H T' hT'
      have heq : (fun p : Ω × (Fin m → ℝ × ℝ) =>
          ctr C H (T'.map fun e => (⟨e.1 p, e.2.1, e.2.2⟩ : Ins n))) =
          fun p => ctr C H ((T.map fun e => (⟨e.1 p.1, e.2.1, e.2.2⟩ : Ins n)) ++ pairs d p.2) := by
        funext p; congr 1
        simp [T', pairs, pblock, List.ofFn_eq_map, List.flatMap_map, List.map_flatMap,
          Function.comp_def]
      rwa [← heq]
    have hprod : Measurable fun p : Ω × (Fin m → ℝ × ℝ) => ∏ j : Fin m, K (p.2 j) :=
      Finset.measurable_prod Finset.univ fun j _ =>
        hKm.comp ((measurable_pi_apply j).comp measurable_snd)
    exact measurable_const.mul
      (hprod.mul hctr).stronglyMeasurable.integral_prod_right'.measurable
  refine measurable_of_tendsto_metrizable
    (fun N => Finset.measurable_sum (Finset.range N) fun m _ => hterm m)
    (tendsto_pi_nhds.mpr fun ω => ?_)
  have hX : ∀ x ∈ T.map fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n), ‖x.op‖ ≤ 1 := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hTn e he
  exact (summable_term C μ hH hd hK hX).hasSum.tendsto_sum_nat

lemma measurable_hyb_green (Cl : Closed) {K : ℝ × ℝ → ℂ} (hKm : Measurable K)
    (hK : Integrable K (cm2 Cl)) :
    Measurable fun q : CT Cl × CT Cl =>
      hyb Cl.toContour (cm Cl) I.Himp I.d K (greenIns I.d q.1.1 q.2.1) := by
  have hf : Measurable fun q : CT Cl × CT Cl => (q.1.1 : ℝ) :=
    measurable_subtypeVal.comp measurable_fst
  have hs : Measurable fun q : CT Cl × CT Cl => (q.2.1 : ℝ) :=
    measurable_subtypeVal.comp measurable_snd
  have hdH : ‖I.dᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact I.hd_norm
  have hdd : ‖I.d * I.dᴴ‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul I.hd_norm hdH (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have h1 := measurable_hyb_param Cl.toContour (cm Cl) I.hHimp I.hd_norm hKm hK
    [(fun q : CT Cl × CT Cl => (q.1.1 : ℝ), I.d * I.dᴴ, false)]
    (fun e he => by rw [List.mem_singleton] at he; subst he; exact hf)
    (fun e he => by rw [List.mem_singleton] at he; subst he; exact hdd)
  have h2 := measurable_hyb_param Cl.toContour (cm Cl) I.hHimp I.hd_norm hKm hK
    [(fun q : CT Cl × CT Cl => (q.1.1 : ℝ), I.d, true),
      (fun q : CT Cl × CT Cl => (q.2.1 : ℝ), I.dᴴ, true)]
    (fun e he => by
      rw [List.mem_cons, List.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption)
    (fun e he => by
      rw [List.mem_cons, List.mem_singleton] at he
      rcases he with rfl | rfl
      · exact I.hd_norm
      · exact hdH)
  have h : Measurable fun q : CT Cl × CT Cl => if (q.1.1 : ℝ) = q.2.1 then
      hyb Cl.toContour (cm Cl) I.Himp I.d K [⟨q.1.1, I.d * I.dᴴ, false⟩]
    else hyb Cl.toContour (cm Cl) I.Himp I.d K [⟨q.1.1, I.d, true⟩, ⟨q.2.1, I.dᴴ, true⟩] :=
    Measurable.ite (measurableSet_eq_fun hf hs) h1 h2
  refine (congrArg Measurable (funext fun q => ?_)).mpr h
  unfold greenIns
  split_ifs <;> rfl

/-- **The impurity functional in continuous time**: `N_K[d(z) d†(z')]` and `Z_K` for the impurity
    `I` on the contour `Cl`. The couplings are absorbed into the kernel, so `c = 1`. -/
def hybFun [Nonempty n] (Cl : Closed) (I : ImpurityData n) : ImpFun Cl where
  c := 1
  c_pos := one_pos
  num K q := hyb Cl.toContour (cm Cl) I.Himp I.d K (greenIns I.d q.1.1 q.2.1)
  den K := hyb Cl.toContour (cm Cl) I.Himp I.d K []
  Z₀ := (heat I.Himp Cl.β).trace.re
  Z₀_pos := (trace_heat_pos_re I.hHimp Cl.β).1
  den_zero := by
    have h := hyb_zero_kernel Cl.toContour (cm Cl) I.Himp I.d []
    change hyb Cl.toContour (cm Cl) I.Himp I.d (fun _ => 0) [] = _
    rw [h, ctr]
    simp only [inv, tsort, List.insertionSort_nil, List.map_nil, List.prod_nil, Matrix.mul_one,
      pow_zero, one_mul]
    exact Complex.ext rfl (trace_heat_pos_re I.hHimp Cl.β).2
  num_zero q := by
    change ‖hyb Cl.toContour (cm Cl) I.Himp I.d (fun _ => 0) _‖ ≤ _
    rw [hyb_zero_kernel]
    exact norm_ctr_le Cl.toContour I.hHimp _ (greenIns_norm I _ _)
  num_meas K hKm hK := measurable_hyb_green I Cl hKm hK
  num_congr K K' h := funext fun q => hyb_congr_ae h _
  den_congr K K' h := hyb_congr_ae h _
  num_lip K K' hK hK' q := by
    simpa only [one_mul] using norm_hyb_sub_le Cl.toContour (cm Cl) I.hHimp I.hd_norm
      (greenIns_norm I q.1.1 q.2.1) hK hK' I.hd_sq
  den_lip K K' hK hK' := by
    simpa only [one_mul] using norm_hyb_sub_le Cl.toContour (cm Cl) I.hHimp I.hd_norm
      (X := []) (by simp) hK hK' I.hd_sq

/-! ### Kernels of baths -/

/-- The functional at `K` is bounded by its partition function for all admissible insertions. -/
def HybDom (Cl : Closed) (I : ImpurityData n) (K : ℝ × ℝ → ℂ) : Prop :=
  ∃ Z : ℝ, 0 < Z ∧ hyb Cl.toContour (cm Cl) I.Himp I.d K [] = Z ∧
    ∀ X, Adm Cl I X → ‖hyb Cl.toContour (cm Cl) I.Himp I.d K X‖ ≤ Z

lemma HybDom.dominated [Nonempty n] {K : ℝ × ℝ → ℂ} (h : HybDom Cl I K)
    (hK : Integrable K (cm2 Cl)) : (hybFun Cl I).Dominated K := by
  obtain ⟨Z, hZ, hden, hX⟩ := h
  refine ⟨Z, hZ, hden, fun q => hX _ (adm_green I q), fun K' hK' => ⟨fun q => ?_, ?_⟩⟩
  · have h := norm_hyb_add_sub_le_ae Cl.toContour (cm Cl) I.hHimp I.hd_norm
      (greenIns_norm I q.1.1 q.2.1) hK (hK'.sub hK) I.hd_sq
      (fun a => ((adm_green I q).pairs I a).mono fun u hu => hX _ hu)
    rw [add_sub_cancel] at h
    simpa only [hybFun, one_mul] using h
  · have h := norm_hyb_add_sub_le_ae Cl.toContour (cm Cl) I.hHimp I.hd_norm
      (X := []) (by simp) hK (hK'.sub hK) I.hd_sq
      (fun a => ((adm_nil I).pairs I a).mono fun u hu => hX _ hu)
    rw [add_sub_cancel] at h
    simpa only [hybFun, one_mul] using h

/-- **The kernel of a discrete bath is dominated.** By `hyb_bath_eq` the functional is a thermal
    trace of impurity and bath over the partition function of the bath. -/
theorem hybDom_bath [Nonempty n] {k : ℕ} (ω Γ : Fin k → ℝ) :
    HybDom Cl I (bathK Cl ω fun p => (Real.sqrt (Γ p) : ℂ)) := by
  have hf := trace_heat_pos_re (coupledFullH_herm I ω Γ) Cl.β
  have hb := trace_heat_pos_re (coupledBathH_herm ω) Cl.β
  have ef : (heat (coupledFullH I ω Γ) Cl.β).trace =
      ((heat (coupledFullH I ω Γ) Cl.β).trace.re : ℂ) := Complex.ext rfl hf.2
  have eb : (heat (coupledBathH ω) Cl.β).trace = ((heat (coupledBathH ω) Cl.β).trace.re : ℂ) :=
    Complex.ext rfl hb.2
  refine ⟨_, div_pos hf.1 hb.1, ?_, fun X hX => ?_⟩
  · have h := adm_nil (Cl := Cl) I
    rw [hyb_bath_eq Cl I ω Γ [] h.norm h.mem h.ne h.even h.parity]
    simp only [liftIns, List.map_nil, ctr, inv, tsort, List.insertionSort_nil,
      List.prod_nil, Matrix.mul_one, pow_zero, one_mul]
    rw [ef, eb, Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re]
  · rw [hyb_bath_eq Cl I ω Γ X hX.norm hX.mem hX.ne hX.even hX.parity, norm_div, eb,
      Complex.norm_real, Real.norm_of_nonneg hb.1.le, Complex.ofReal_re]
    refine div_le_div_of_nonneg_right (norm_ctr_le Cl.toContour (coupledFullH_herm I ω Γ) _
      fun x hx => ?_) hb.1.le
    simp only [liftIns, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact (norm_kron_one_le y.op).trans (hX.norm y hy)

/-- The hybridization functions of discrete baths of total weight `W`, as elements of
    `L¹(C × C)`. -/
def bathL1 (Cl : Closed) (W : ℝ) : Set (L1C Cl) :=
  {Δ | ∃ f : BM (CT Cl), Δ = inc Cl f ∧
    IsBath Cl.β W (fun s : CT Cl => Cl.z s.1) (bmEv (CT Cl) f)}

/-- **Hybridization functions of discrete baths are dominated.** -/
theorem dominated_bath [Nonempty n] {W : ℝ} {Δ : L1C Cl} (h : Δ ∈ bathL1 Cl W) :
    (hybFun Cl I).Dominated (ker Cl Δ) := by
  obtain ⟨f, rfl, k, ω, Γ, hΓ, -, hf⟩ := h
  exact ImpFun.Dominated.congr _ ((hybDom_bath I ω Γ).dominated I (integrable_bathK Cl ω _))
    ((ker_inc Cl f).trans (kerOf_eq_ae_bathK Cl ω Γ hΓ f hf)).symm

/-- On bounded functions the Green's function is `hybSolver`. -/
theorem green_inc [Nonempty n] (f : BM (CT Cl)) :
    (hybFun Cl I).green (inc Cl f) = hybSolver Cl I f := by
  apply Subtype.ext
  refine lp.ext (funext fun q => ?_)
  change hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl (inc Cl f)) (greenIns I.d q.1.1 q.2.1) /
      hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl (inc Cl f)) [] =
    hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl f) (greenIns I.d q.1.1 q.2.1) /
      hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl f) []
  rw [hyb_congr_ae (ker_inc Cl f), hyb_congr_ae (ker_inc Cl f)]

/-- **Step 2: the exact map sends baths to baths.** At the hybridization function of a discrete bath
    `t² G` is the hybridization function of a discrete bath of total weight `t²`. -/
theorem dmft_step_bath [Nonempty n] (t : ℝ) {W : ℝ} {Δ : L1C Cl} (h : Δ ∈ bathL1 Cl W) :
    dmftMap (inc Cl) t (hybFun Cl I).green Δ ∈ bathL1 Cl (t ^ 2) := by
  obtain ⟨f, rfl, hf⟩ := h
  obtain ⟨N, _, _, _, H, op, hH, hcar, hev⟩ := integratesOut_hyb Cl I f ⟨W, hf⟩
  obtain ⟨k, ω, Γ, hΓ, hW, hbath⟩ := iterate_isBath (T := CT Cl) hH Cl.β hcar t
  refine ⟨t ^ 2 • hybSolver Cl I f, by rw [dmftMap, green_inc, map_smul], k, ω, Γ, hΓ, hW, ?_⟩
  rw [map_smul, hev]
  funext s s'
  have h1 := congrFun (congrFun (hbath (fun u : CT Cl => Cl.z u.1)) s) s'
  simpa [Complex.real_smul] using h1

end

end ImpurityComplexity.Hyb
