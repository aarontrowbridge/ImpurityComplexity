import ImpurityComplexity.JiangTheoremFive

/-!
# One Monte Carlo run per monomial

Theorem 5 without medians. `ctqmc` fails with probability `δ` for `M ≥ 128 log (4/δ) / (ε d)²`
samples, so with `log (4 · 2^|T| / η)` in place of `log 12` a single run per monomial succeeds for
all `2^|T|` monomials together (`goodRuns_prob`). On this event the orders are at most
`K`, all times are ordered, every denominator exceeds `d/2`, and every estimate is within `ε`.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix MeasureTheory ProbabilityTheory DepthModel CTQMC DiscreteModel Majorana Real Exchange
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

namespace Split

variable {n p ι : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype ι]
  [DecidableEq ι] [LinearOrder ι] (S : Split n p ι)

/-- `split_ctqmc` with the bound `Ȳ > d/2` on the denominator kept in the event. -/
theorem split_ctqmc_gap [Nonempty n] [Nonempty p] {R : ℕ} {U : Fin R → Matrix (n × p) (n × p) ℂ}
    {v : Fin R → ℝ} (hU : ∀ b, ‖U b‖ ≤ 1) (hV : S.Vr = ∑ b, (v b : ℂ) • U b)
    {β τ δc Θ T : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (hδc0 : 0 < δc) (hδc1 : δc < 1)
    (hΘ : (Fintype.card ι : ℝ) ^ 2 * S.M.J ≤ Θ)
    (hT : 4 * Real.log (2 / (δc / (4 * (1 + β * Θ))) ^ 4) + 2 * Real.log (Real.exp (8 * S.M.κ) *
      (1 + 4 * S.M.η (hcap τ) β * Real.exp (S.M.η (hcap τ) β) / (Real.exp 1 * β * S.M.ω))) ≤ T)
    (hn : (Fintype.card ι : ℝ) * Real.exp (-(8 * τ)) ≤ 1)
    {O : Matrix (n × p) (n × p) ℂ} (hO : O.IsHermitian) (hO1 : ‖O‖ ≤ 1) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδc : δc ≤ ε / 2) (hδ : 0 < δ) {K : ℕ}
    (hK : 4 * Real.exp 1 * (β * totalWeight v) + Real.logb 2 (16 / (ε / 2)) ≤ K) {M : ℕ}
    (hM : 128 / (ε / 2 * gap β v) ^ 2 * Real.log (4 / δ) ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℕ → Ω → Cfg R} (hc : ∀ i, Measurable (c i))
    (hind : iIndepFun c P) (hlaw : ∀ i, P.map (c i) = law β v K) :
    1 - δ ≤ P.real {ω | gap β v / 2 < empMean (S.Aref τ T)
        (fun b => (U b).submatrix (S.inc τ T) (S.inc τ T)) v β 1 c M ω ∧
      ‖(muHat (S.Aref τ T) (fun b => (U b).submatrix (S.inc τ T) (S.inc τ T))
        v β (O.submatrix (S.inc τ T) (S.inc τ T)) c M ω : ℂ) - thermalAvg S.H β O‖ ≤ ε} := by
  obtain ⟨-, hne, -, hcomp⟩ := S.split_compression (χ := (Fintype.card ι : ℝ) + S.Φ.c + 1) hβ hτ
    hδc0 hδc1 hΘ hT hn (by have := (Nat.cast_nonneg (α := ℝ) S.Φ.c); linarith)
    (by
      have := Finset.card_le_univ (Finset.univ.filter (S.M.depth · = 1))
      have h : ((Finset.univ.filter (S.M.depth · = 1)).card : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast this
      linarith)
    (fun d => by
      have := Finset.card_le_univ (Finset.univ.filter (S.M.depth · = d))
      have h : ((Finset.univ.filter (S.M.depth · = d)).card : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast this
      have := (Nat.cast_nonneg (α := ℝ) S.Φ.c)
      linarith)
  have := hne
  have hsum : S.Aref τ T + ∑ b, (v b : ℂ) • (U b).submatrix (S.inc τ T) (S.inc τ T) = S.Hc τ T := by
    rw [Hc_eq, Aref, hV]
    congr 1
    ext z w
    simp [Matrix.sum_apply]
  have hVh : (∑ b, (v b : ℂ) • (U b).submatrix (S.inc τ T) (S.inc τ T)).IsHermitian := by
    have : ∑ b, (v b : ℂ) • (U b).submatrix (S.inc τ T) (S.inc τ T) =
        S.Vr.submatrix (S.inc τ T) (S.inc τ T) := by
      rw [hV]; ext z w; simp [Matrix.sum_apply]
    rw [this]; exact S.Vr_herm.submatrix (S.inc τ T)
  have hq := ctqmc (S.Aref_herm τ T)
    (fun b => (norm_submatrix_le (U b) (S.inc_injective τ T)).trans (hU b)) hVh hβ
    (hO.submatrix (S.inc τ T)) ((norm_submatrix_le O (S.inc_injective τ T)).trans hO1)
    (half_pos hε) (by linarith) hδ hK hM hc hind hlaw
  refine hq.trans (measureReal_mono fun ω hω => ?_)
  obtain ⟨h1, h2, -⟩ := hω
  rw [hsum] at h2
  refine ⟨h1, ?_⟩
  have h3 := hcomp O
  calc _ ≤ ‖(muHat (S.Aref τ T) (fun b => (U b).submatrix (S.inc τ T) (S.inc τ T)) v β
        (O.submatrix (S.inc τ T) (S.inc τ T)) c M ω : ℂ) -
        thermalAvg (S.Hc τ T) β (O.submatrix (S.inc τ T) (S.inc τ T))‖ +
        ‖thermalAvg S.H β O - thermalAvg (S.Hc τ T) β (O.submatrix (S.inc τ T) (S.inc τ T))‖ := by
          rw [norm_sub_rev (thermalAvg S.H β O)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + δc * 1 := add_le_add h2 (h3.trans (mul_le_mul_of_nonneg_left hO1 hδc0.le))
    _ ≤ ε := by linarith

end Split

namespace DarkForm

variable {m L : ℕ} {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω) (hω : 0 < ω) {J : ℝ}
  (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J) (hH : D.Himp.IsHermitian)
  (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))

/-- Sampled orders are at most `K`. -/
lemma ae_order_le {R : ℕ} {β : ℝ} {v : Fin R → ℝ} {K : ℕ} : ∀ᵐ c ∂law β v K, c.1 ≤ K := by
  rw [ae_iff]
  have h1 : Measurable fun c : Cfg R => c.1 := measurable_cfg fun r => measurable_const
  have hS : MeasurableSet {c : Cfg R | ¬ c.1 ≤ K} := (measurableSet_le h1 measurable_const).compl
  simp only [law, _root_.sum_apply, _root_.smul_apply, Measure.map_apply (measurable_mk _) hS]
  refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun a _ => ?_
  have hr' : r ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [show (fun τ => (⟨r, (a, τ)⟩ : Cfg R)) ⁻¹' {c | ¬ c.1 ≤ K} = ∅ by
    ext τ; simp [hr'], measure_empty, smul_zero]

/-- The empirical denominator `Ȳ` of the estimate `est`. -/
noncomputable def den (τ Tc β : ℝ) {Ω : Type*} (c : ℕ → Ω → Cfg (T.a * 2)) (M : ℕ) (x : Ω) : ℝ :=
  empMean ((T.split hω hJ0 hJ hH hpar).Aref τ Tc) (fun b => (T.vB b ⊗ₖ T.vD b).submatrix
    ((T.split hω hJ0 hJ hH hpar).inc τ Tc) ((T.split hω hJ0 hJ hH hpar).inc τ Tc)) T.vw β 1 c M x

/-- `jiang_statics` with the bound `Ȳ > d/2` on the denominator kept in the event. -/
theorem jiang_statics_gap {β τ δc Θ Tc : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (hδc0 : 0 < δc)
    (hδc1 : δc < 1) (hΘ : (Fintype.card T.K.Res : ℝ) ^ 2 * J ≤ Θ)
    (hT : 4 * Real.log (2 / (δc / (4 * (1 + β * Θ))) ^ 4) +
      2 * Real.log (Real.exp (8 * (T.depthModel hω hJ0 hJ hH hpar).κ) *
        (1 + 4 * (T.depthModel hω hJ0 hJ hH hpar).η (hcap τ) β *
          Real.exp ((T.depthModel hω hJ0 hJ hH hpar).η (hcap τ) β) /
            (Real.exp 1 * β * ω))) ≤ Tc)
    (hn : (Fintype.card T.K.Res : ℝ) * Real.exp (-(8 * τ)) ≤ 1)
    {O : Op m L} (hO : O.IsHermitian) (hO1 : ‖O‖ ≤ 1) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδc : δc ≤ ε / 2) (hδ : 0 < δ) {K : ℕ}
    (hK : 4 * Real.exp 1 * (β * totalWeight T.vw) + Real.logb 2 (16 / (ε / 2)) ≤ K) {M : ℕ}
    (hM : 128 / (ε / 2 * gap β T.vw) ^ 2 * Real.log (4 / δ) ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℕ → Ω → Cfg (T.a * 2)}
    (hc : ∀ i, Measurable (c i)) (hind : iIndepFun c P) (hlaw : ∀ i, P.map (c i) = law β T.vw K) :
    1 - δ ≤ P.real {x | gap β T.vw / 2 < T.den hω hJ0 hJ hH hpar τ Tc β c M x ∧
      ‖(T.est hω hJ0 hJ hH hpar τ Tc β O c M x : ℂ) - thermalAvg D.Ham β O‖ ≤ ε} := by
  obtain ⟨hV, hU, -, -⟩ := T.vres_split hω
  have h := (T.split hω hJ0 hJ hH hpar).split_ctqmc_gap hU hV hβ hτ hδc0 hδc1 hΘ hT hn
    (isHermitian_conjTranspose_mul_mul T.Uf hO) ((norm_conj_le T.Uf_left O).trans hO1) hε hε1 hδc
    hδ hK hM hc hind hlaw
  rw [T.split_H hω hJ0 hJ hH hpar, thermalAvg_conj T.Uf_left T.Uf_right]
  exact h

lemma measurable_den (τ Tc β : ℝ) {Ω : Type*} [MeasurableSpace Ω] {c : ℕ → Ω → Cfg (T.a * 2)}
    (hc : ∀ i, Measurable (c i)) (M : ℕ) :
    Measurable (T.den hω hJ0 hJ hH hpar τ Tc β c M) := by
  unfold den empMean sampleMean
  exact (Finset.measurable_sum _ fun i _ => (measurable_sample _ _ _ β _).comp (hc i)).div_const _

/-- **The good runs.** For the monomial `S` the first run of `Ms` configurations has orders at most
    `K` and ordered times in `[0, β]`, its denominator exceeds `d/2`, and its estimate is within
    `ε`. -/
def GoodRun {κ : Type*} [Fintype κ] [DecidableEq κ] (γ : κ → Op m L) (τ Tc β ε : ℝ) (K Ms : ℕ)
    (S : Finset κ) (x : cfgSpace κ (T.a * 2)) : Prop :=
  (∀ j, (x (S, 0) j).1 ≤ K ∧ (x (S, 0) j).2.2 ∈ simplex (x (S, 0) j).1 β) ∧
  gap β T.vw / 2 < T.den hω hJ0 hJ hH hpar τ Tc β (fun j y => y j) Ms (x (S, 0)) ∧
  ‖T.monoEst hω hJ0 hJ hH hpar γ τ Tc β Ms S 0 x - thermalAvg D.Ham β (mono γ S)‖ ≤ ε

/-- **All runs are good together** with probability at least `1 - η`, for one run of
    `Ms ≥ 128 log (4 · 2^|F| / η) / (ε d / 2)²` configurations per monomial `γ_S`, `S ⊆ F`. -/
theorem goodRuns_prob {κ : Type*} [Fintype κ] [DecidableEq κ] {γ : κ → Op m L} (hγ : IsMajorana γ)
    (F : Finset κ) {β τ δc Θ Tc : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (hδc0 : 0 < δc)
    (hδc1 : δc < 1) (hΘ : (Fintype.card T.K.Res : ℝ) ^ 2 * J ≤ Θ)
    (hT : 4 * Real.log (2 / (δc / (4 * (1 + β * Θ))) ^ 4) +
      2 * Real.log (Real.exp (8 * (T.depthModel hω hJ0 hJ hH hpar).κ) *
        (1 + 4 * (T.depthModel hω hJ0 hJ hH hpar).η (hcap τ) β *
          Real.exp ((T.depthModel hω hJ0 hJ hH hpar).η (hcap τ) β) /
            (Real.exp 1 * β * ω))) ≤ Tc)
    (hn : (Fintype.card T.K.Res : ℝ) * Real.exp (-(8 * τ)) ≤ 1) {ε η : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδc : δc ≤ ε / 2) (hη : 0 < η) {K : ℕ}
    (hK : 4 * Real.exp 1 * (β * totalWeight T.vw) + Real.logb 2 (16 / (ε / 2)) ≤ K) {Ms : ℕ}
    (hM : 128 / (ε / 2 * gap β T.vw) ^ 2 * Real.log (4 * 2 ^ F.card / η) ≤ Ms) :
    1 - η ≤ (cfgLaw κ β T.vw K).real {x | ∀ S ∈ F.powerset,
      T.GoodRun hω hJ0 hJ hH hpar γ τ Tc β ε K Ms S x} := by
  have : Fact (0 < β) := ⟨hβ⟩
  have hlaw := isProbabilityMeasure_law (v := T.vw) (K := K) hβ
  set Q : Measure (ℕ → Cfg (T.a * 2)) := Measure.infinitePi fun _ => law β T.vw K
  have hQ : IsProbabilityMeasure Q := by infer_instance
  set μ := cfgLaw κ β T.vw K
  set η' : ℝ := η / 2 ^ F.card
  have hη' : 0 < η' := by positivity
  set E : Finset κ → Set (ℕ → Cfg (T.a * 2)) := fun S =>
    {y | gap β T.vw / 2 < T.den hω hJ0 hJ hH hpar τ Tc β (fun j y => y j) Ms y ∧
      ‖(T.est hω hJ0 hJ hH hpar τ Tc β (hmono γ S) (fun j y => y j) Ms y : ℂ) -
        thermalAvg D.Ham β (hmono γ S)‖ ≤ ε}
  have hEm : ∀ S, MeasurableSet (E S) := fun S =>
    (measurableSet_lt measurable_const (T.measurable_den hω hJ0 hJ hH hpar τ Tc β
      (fun j => measurable_pi_apply j) Ms)).inter
      (measurableSet_le ((Complex.measurable_ofReal.comp (measurable_muHat _ _ _ _ _
        (fun j => measurable_pi_apply j) Ms)).sub_const _).norm measurable_const)
  have hEp : ∀ S, Q.real (E S)ᶜ ≤ η' := fun S => by
    have h := T.jiang_statics_gap hω hJ0 hJ hH hpar hβ hτ hδc0 hδc1 hΘ hT hn
      ((hγ.hmono_isHermitian S)) (norm_isometry_le (hγ.hmono_unitary S)) hε hε1 hδc
      hη' hK (by
        rw [show 4 / η' = 4 * 2 ^ F.card / η by simp only [η']; field_simp]; exact hM)
      (P := Q) (fun j => measurable_pi_apply j) (iIndepFun_eval _)
      (fun j => Measure.infinitePi_map_eval _ j)
    rw [measureReal_compl (hEm S), probReal_univ]
    have : 1 - η' ≤ Q.real (E S) := h
    linarith
  have hmap : ∀ S : Finset κ, μ.map (fun x : cfgSpace κ (T.a * 2) => x (S, 0)) = Q := fun S =>
    Measure.infinitePi_map_eval _ _
  set Z : Set (cfgSpace κ (T.a * 2)) :=
    {x | ¬ ∀ S j, (x (S, 0) j).1 ≤ K ∧ (x (S, 0) j).2.2 ∈ simplex (x (S, 0) j).1 β}
  have hZ : μ.real Z = 0 := by
    have h : ∀ᵐ x ∂μ, ∀ S j, (x (S, 0) j).1 ≤ K ∧
        (x (S, 0) j).2.2 ∈ simplex (x (S, 0) j).1 β := by
      rw [ae_all_iff]; intro S
      rw [ae_all_iff]; intro j
      have h1 : ∀ᵐ y ∂Q, (y j).1 ≤ K ∧ (y j).2.2 ∈ simplex (y j).1 β := by
        have h2 : ∀ᵐ c ∂Q.map (fun y => y j), c.1 ≤ K ∧ c.2.2 ∈ simplex c.1 β := by
          rw [Measure.infinitePi_map_eval]; exact ae_order_le.and ae_mem_simplex
        exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h2
      rw [← hmap S] at h1
      exact ae_of_ae_map (measurable_pi_apply (S, 0)).aemeasurable h1
    rw [measureReal_def, show μ Z = 0 from ae_iff.mp h, ENNReal.toReal_zero]
  refine prob_ge_one_sub (t := Z ∪ ⋃ S ∈ F.powerset,
    (fun x : cfgSpace κ (T.a * 2) => x (S, 0)) ⁻¹' (E S)ᶜ) (fun x => ?_) ?_
  · by_cases hx : x ∈ Z
    · exact Or.inr (Or.inl hx)
    by_cases h : ∀ S ∈ F.powerset, x (S, 0) ∈ E S
    · refine Or.inl fun S hS => ?_
      simp only [Z, Set.mem_ofPred_eq, not_not] at hx
      refine ⟨hx S, (h S hS).1, ?_⟩
      rw [mono_eq_hmono, thermalAvg_smul, DarkForm.monoEst, ← mul_sub, norm_mul]
      have h1 : ‖star (hph S)‖ = 1 := by
        unfold hph; split_ifs <;> simp
      rw [h1, one_mul]
      exact (h S hS).2
    · push Not at h
      obtain ⟨S, hS, h⟩ := h
      exact Or.inr (Or.inr (Set.mem_biUnion hS h))
  · refine (measureReal_union_le _ _).trans ?_
    rw [hZ, zero_add]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hS : ∀ S ∈ F.powerset,
        μ.real ((fun x : cfgSpace κ (T.a * 2) => x (S, 0)) ⁻¹' (E S)ᶜ) ≤ η' := fun S _ => by
      rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply (S, 0)) (hEm S).compl, hmap S,
        ← measureReal_def]
      exact hEp S
    refine (Finset.sum_le_sum hS).trans ?_
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    simp only [η']
    push_cast
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))

end DarkForm

end ImpurityComplexity.Jiang
