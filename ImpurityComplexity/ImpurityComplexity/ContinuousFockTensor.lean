import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Square-integrable functions of several quanta

`Tup μ n` is the space `L²(Xⁿ)` for a finite measure `μ` on the space `X` of one quantum. `tens f ψ`
puts a new quantum in the state `f` in front of the `n` quanta `ψ`, `perm σ` permutes the quanta,
`mulTup w` multiplies by `∑ i, w (x i)`. `tup_ext`: the functions `tens f ψ` span a dense space.
-/

namespace ImpurityComplexity.ContFock

set_option linter.unusedSectionVars false

open MeasureTheory ComplexConjugate Equiv
open scoped InnerProductSpace ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The `L²` functions of `n` quanta. -/
noncomputable abbrev Tup (μ : Measure X) (n : ℕ) := Lp ℂ 2 (Measure.pi fun _ : Fin n => μ)

section general
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- Multiplication by a bounded measurable function. -/
lemma memLp_mul {w : Y → ℂ} (hw : Measurable w) {C : ℝ} (hC : ∀ y, ‖w y‖ ≤ C) {f : Y → ℂ}
    (hf : MemLp f 2 ν) : MemLp (fun y => w y * f y) 2 ν :=
  hf.of_le_mul (c := C) (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun y => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))

/-- Multiplication by a bounded measurable function, as an operator. -/
noncomputable def mulOp (w : Y → ℂ) (hw : Measurable w) (C : ℝ) (hC : ∀ y, ‖w y‖ ≤ C) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul hw hC (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine (MemLp.toLp_eq_toLp_iff _ _).mpr ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy]; simp [mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine (MemLp.toLp_eq_toLp_iff _ _).mpr ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy]; simp [mul_left_comm] } C fun f =>
    Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [MemLp.coeFn_toLp (memLp_mul hw hC (Lp.memLp f))] with y hy
      refine (congrArg norm hy).trans_le ?_
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))

lemma coe_mulOp {w : Y → ℂ} (hw : Measurable w) {C : ℝ} (hC : ∀ y, ‖w y‖ ≤ C) (f : Lp ℂ 2 ν) :
    mulOp w hw C hC f =ᵐ[ν] fun y => w y * f y :=
  MemLp.coeFn_toLp (memLp_mul hw hC (Lp.memLp f))

lemma mulOp_toLp {w : Y → ℂ} (hw : Measurable w) {C : ℝ} (hC : ∀ y, ‖w y‖ ≤ C) {f : Y → ℂ}
    (hf : MemLp f 2 ν) : mulOp w hw C hC (hf.toLp f) = (memLp_mul hw hC hf).toLp _ :=
  (MemLp.toLp_eq_toLp_iff (memLp_mul hw hC (Lp.memLp _)) _).mpr (by
    filter_upwards [hf.coeFn_toLp] with y hy
    rw [hy])

/-- Products of functions of two variables. -/
lemma memLp_prod {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [SFinite ν] [SFinite ρ]
    {f : Y → ℂ} {g : Z → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ρ) :
    MemLp (fun p : Y × Z => f p.1 * g p.2) 2 (ν.prod ρ) := by
  have hm : AEStronglyMeasurable (fun p : Y × Z => f p.1 * g p.2) (ν.prod ρ) :=
    hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).mul_prod
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  simpa only [norm_mul, mul_pow] using h

/-- The indicator of one mode. -/
lemma memLp_ite {n : ℕ} (β : Fin n) :
    MemLp (fun b : Fin n => if b = β then (1 : ℂ) else 0) 2 Measure.count := MemLp.of_discrete

/-- Square integrability on finitely many copies of a measure space. -/
lemma memLp_count_prod {n : ℕ} {f : Fin n × Y → ℂ} [SFinite ν]
    (h : ∀ β, MemLp (fun x => f (β, x)) 2 ν) : MemLp f 2 (Measure.count.prod ν) := by
  have e : (fun q : Fin n × Y => ∑ β, (if q.1 = β then (1 : ℂ) else 0) * f (β, q.2)) = f := by
    funext ⟨β, y⟩; simp
  have h1 : MemLp (fun q : Fin n × Y => ∑ β, (if q.1 = β then (1 : ℂ) else 0) * f (β, q.2)) 2
      (Measure.count.prod ν) := by
    refine memLp_finsetSum _ fun β _ => ?_
    have h2 := memLp_prod (memLp_ite β) (h β)
    exact h2
  rwa [e] at h1

/-- A square-integrable function on a product of two finite measure spaces that is orthogonal to
    all products is zero. -/
lemma prod_ext {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] {F : Y × Z → ℂ} (hF : MemLp F 2 (ν.prod ρ))
    (h : ∀ f : Y → ℂ, ∀ g : Z → ℂ, MemLp f 2 ν → MemLp g 2 ρ →
      ∫ p, conj (f p.1 * g p.2) * F p ∂ν.prod ρ = 0) : F =ᵐ[ν.prod ρ] 0 := by
  have hFi : Integrable F (ν.prod ρ) := hF.integrable (by norm_num)
  have hrect : ∀ (s : Set Y) (t : Set Z), MeasurableSet s → MeasurableSet t →
      ∫ p in s ×ˢ t, F p ∂ν.prod ρ = 0 := by
    intro s t hs ht
    have h1 := h (s.indicator fun _ => 1) (t.indicator fun _ => 1)
      ((memLp_const 1).indicator hs.nullMeasurableSet)
      ((memLp_const 1).indicator ht.nullMeasurableSet)
    rw [← integral_indicator (hs.prod ht), ← h1]
    refine integral_congr_ae (.of_forall fun p => ?_)
    dsimp only [Set.indicator]
    by_cases a : p.1 ∈ s <;> by_cases b : p.2 ∈ t <;> simp [a, b]
  have hall : ∀ s : Set (Y × Z), MeasurableSet s → ∫ p in s, F p ∂ν.prod ρ = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
      with
    | empty => simp
    | basic s hs =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hs
      exact hrect a b ha hb
    | compl s hs ih =>
      have h1 := integral_add_compl hs hFi
      have h2 := hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
      rw [Set.univ_prod_univ, Measure.restrict_univ] at h2
      rwa [ih, zero_add, h2] at h1
    | iUnion f hd hf ih =>
      rw [integral_iUnion hf hd hFi.integrableOn]
      simp [ih]
  exact hFi.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => hall s hs

end general

variable {μ : Measure X} [IsFiniteMeasure μ] {n : ℕ}

/-- The first quantum and the others. -/
def split (n : ℕ) (x : Fin (n + 1) → X) : X × (Fin n → X) := (x 0, fun j => x j.succ)

lemma mp_split : MeasurePreserving (split (X := X) n) (Measure.pi fun _ => μ)
    (μ.prod (Measure.pi fun _ => μ)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  exact h

lemma mp_perm (σ : Perm (Fin n)) : MeasurePreserving (fun x : Fin n → X => x ∘ σ)
    (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin n => X) (fun _ => μ) σ.symm
  convert h using 1
  ext x i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']

lemma memLp_tens {f : X → ℂ} {ψ : (Fin n → X) → ℂ} (hf : MemLp f 2 μ)
    (hψ : MemLp ψ 2 (Measure.pi fun _ => μ)) :
    MemLp (fun x : Fin (n + 1) → X => f (x 0) * ψ fun j => x j.succ) 2 (Measure.pi fun _ => μ) :=
  (memLp_prod hf hψ).comp_measurePreserving mp_split

/-- A new quantum in the state `f` in front of the quanta `ψ`. -/
noncomputable def tens₀ (f : Lp ℂ 2 μ) (ψ : Tup μ n) : Tup μ (n + 1) :=
  (memLp_tens (Lp.memLp f) (Lp.memLp ψ)).toLp _

lemma tens_toLp {f : X → ℂ} {ψ : (Fin n → X) → ℂ} (hf : MemLp f 2 μ)
    (hψ : MemLp ψ 2 (Measure.pi fun _ => μ)) :
    tens₀ (hf.toLp f) (hψ.toLp ψ) = (memLp_tens hf hψ).toLp _ := by
  refine (MemLp.toLp_eq_toLp_iff _ _).mpr ?_
  have h1 := (Measure.quasiMeasurePreserving_fst.comp
    (mp_split (μ := μ) (n := n)).quasiMeasurePreserving).ae_eq_comp hf.coeFn_toLp
  have h2 := (Measure.quasiMeasurePreserving_snd.comp
    (mp_split (μ := μ) (n := n)).quasiMeasurePreserving).ae_eq_comp hψ.coeFn_toLp
  filter_upwards [h1, h2] with x h3 h4
  exact congrArg₂ (· * ·) h3 h4

/-- Every element is the class of a function. -/
lemma exists_rep {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (f : Lp ℂ 2 ν) :
    ∃ (g : Y → ℂ) (hg : MemLp g 2 ν), hg.toLp g = f :=
  ⟨f, Lp.memLp f, Lp.toLp_coeFn f _⟩

lemma inner_toLp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f g : Y → ℂ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ y, conj (f y) * g y ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

lemma inner_tens₀ (f g : Lp ℂ 2 μ) (ψ φ : Tup μ n) :
    ⟪tens₀ f ψ, tens₀ g φ⟫_ℂ = ⟪f, g⟫_ℂ * ⟪ψ, φ⟫_ℂ := by
  obtain ⟨f, hf, rfl⟩ := exists_rep f
  obtain ⟨g, hg, rfl⟩ := exists_rep g
  obtain ⟨ψ, hψ, rfl⟩ := exists_rep ψ
  obtain ⟨φ, hφ, rfl⟩ := exists_rep φ
  rw [tens_toLp, tens_toLp, inner_toLp, inner_toLp, inner_toLp,
    ← integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n => μ),
    ← (mp_split (μ := μ) (n := n)).map_eq, integral_map]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [split, map_mul]; ring
  · exact (mp_split (μ := μ)).measurable.aemeasurable
  · rw [mp_split.map_eq]
    exact ((Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      hg.aestronglyMeasurable).comp_fst.mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable hψ.aestronglyMeasurable).mul
        hφ.aestronglyMeasurable).comp_snd

lemma norm_tens₀ (f : Lp ℂ 2 μ) (ψ : Tup μ n) : ‖tens₀ f ψ‖ = ‖f‖ * ‖ψ‖ := by
  have h := inner_tens₀ f f ψ ψ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖tens₀ f ψ‖ ^ 2 = (‖f‖ * ‖ψ‖) ^ 2 := by
    rw [mul_pow]; exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h2

/-- `tens₀` as a bounded bilinear map. -/
noncomputable def tens : Lp ℂ 2 μ →L[ℂ] Tup μ n →L[ℂ] Tup μ (n + 1) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ tens₀
    (fun f g ψ => by
      obtain ⟨f, hf, rfl⟩ := exists_rep f
      obtain ⟨g, hg, rfl⟩ := exists_rep g
      obtain ⟨ψ, hψ, rfl⟩ := exists_rep ψ
      rw [← MemLp.toLp_add, tens_toLp, tens_toLp, tens_toLp, ← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp [add_mul]))
    (fun c f ψ => by
      obtain ⟨f, hf, rfl⟩ := exists_rep f
      obtain ⟨ψ, hψ, rfl⟩ := exists_rep ψ
      rw [← MemLp.toLp_const_smul, tens_toLp, tens_toLp, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp [mul_assoc]))
    (fun f ψ φ => by
      obtain ⟨f, hf, rfl⟩ := exists_rep f
      obtain ⟨φ, hφ, rfl⟩ := exists_rep φ
      obtain ⟨ψ, hψ, rfl⟩ := exists_rep ψ
      rw [← MemLp.toLp_add, tens_toLp, tens_toLp, tens_toLp, ← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp [mul_add]))
    (fun c f ψ => by
      obtain ⟨f, hf, rfl⟩ := exists_rep f
      obtain ⟨ψ, hψ, rfl⟩ := exists_rep ψ
      rw [← MemLp.toLp_const_smul, tens_toLp, tens_toLp, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp [mul_left_comm]))) 1
    fun f ψ => by rw [one_mul]; exact (norm_tens₀ f ψ).le

lemma tens_apply (f : Lp ℂ 2 μ) (ψ : Tup μ n) : tens f ψ = tens₀ f ψ := rfl

lemma inner_tens (f g : Lp ℂ 2 μ) (ψ φ : Tup μ n) :
    ⟪tens f ψ, tens g φ⟫_ℂ = ⟪f, g⟫_ℂ * ⟪ψ, φ⟫_ℂ := inner_tens₀ f g ψ φ

/-- A function of `n + 1` quanta that is orthogonal to all `tens f ψ` is zero. -/
theorem tup_ext {Φ : Tup μ (n + 1)} (h : ∀ f ψ, ⟪tens f ψ, Φ⟫_ℂ = 0) : Φ = 0 := by
  obtain ⟨F, hF, rfl⟩ := exists_rep Φ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
  have he : MeasurePreserving e (Measure.pi fun _ => μ) (μ.prod (Measure.pi fun _ => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  have hes : ∀ x, e x = split n x := fun x => rfl
  have h1 : F ∘ e.symm =ᵐ[μ.prod (Measure.pi fun _ => μ)] 0 := by
    refine prod_ext (hF.comp_measurePreserving he.symm) fun f g hf hg => ?_
    have h2 := h (hf.toLp f) (hg.toLp g)
    rw [tens_apply, tens_toLp, inner_toLp] at h2
    rw [← he.integral_comp', ← h2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show _ * F (e.symm (e x)) = _
    rw [e.symm_apply_apply]; rfl
  have h3 : F =ᵐ[Measure.pi fun _ => μ] 0 := by
    filter_upwards [he.quasiMeasurePreserving.ae_eq_comp h1] with x hx
    simpa using hx
  exact (MemLp.toLp_eq_toLp_iff hF MemLp.zero).mpr h3

/-- Operators that agree on all `tens f ψ` are equal. -/
theorem tup_hom_ext {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {S T : Tup μ (n + 1) →L[ℂ] F} (h : ∀ f ψ, S (tens f ψ) = T (tens f ψ)) : S = T := by
  ext1 Φ
  refine ext_inner_left ℂ fun y => ?_
  have h0 : ContinuousLinearMap.adjoint S y - ContinuousLinearMap.adjoint T y = 0 :=
    tup_ext fun f ψ => by
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, h, sub_self]
  rw [← ContinuousLinearMap.adjoint_inner_left, sub_eq_zero.mp h0,
    ContinuousLinearMap.adjoint_inner_left]

/-! ## Permutations -/

/-- Permutation of the quanta. -/
noncomputable def perm (σ : Perm (Fin n)) : Tup μ n →L[ℂ] Tup μ n :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (mp_perm σ)).toContinuousLinearMap

lemma perm_toLp (σ : Perm (Fin n)) {ψ : (Fin n → X) → ℂ} (hψ : MemLp ψ 2 (Measure.pi fun _ => μ)) :
    perm σ (hψ.toLp ψ) = (hψ.comp_measurePreserving (mp_perm σ)).toLp _ := rfl

lemma perm_mul (σ τ : Perm (Fin n)) (ψ : Tup μ n) : perm σ (perm τ ψ) = perm (σ * τ) ψ := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_rep ψ
  rw [perm_toLp, perm_toLp, perm_toLp]
  exact MemLp.toLp_congr _ _ (.of_forall fun x => rfl)

lemma perm_one (ψ : Tup μ n) : perm 1 ψ = ψ := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_rep ψ
  rw [perm_toLp]
  exact MemLp.toLp_congr _ _ (.of_forall fun x => rfl)

lemma inner_perm (σ : Perm (Fin n)) (ψ φ : Tup μ n) : ⟪perm σ ψ, φ⟫_ℂ = ⟪ψ, perm σ⁻¹ φ⟫_ℂ := by
  have h : φ = perm σ (perm σ⁻¹ φ) := by rw [perm_mul, mul_inv_cancel, perm_one]
  conv_lhs => rw [h]
  exact (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) _ (mp_perm (μ := μ) σ)).inner_map_map _ _

/-- The permutation `0 ↦ k`, `j + 1 ↦ k.succAbove j`. -/
def cyc (k : Fin (n + 1)) : Perm (Fin (n + 1)) := k.cycleRange.symm

/-- A permutation of the last `n` of `n + 1` quanta. -/
def tail (σ : Perm (Fin n)) : Perm (Fin (n + 1)) := Perm.decomposeFin.symm (0, σ)

lemma cyc_zero (k : Fin (n + 1)) : cyc k 0 = k := Fin.cycleRange_symm_zero k

lemma cyc_succ (k : Fin (n + 1)) (j : Fin n) : cyc k j.succ = k.succAbove j :=
  Fin.cycleRange_symm_succ k j

lemma sign_cyc (k : Fin (n + 1)) : Perm.sign (cyc k) = (-1) ^ (k : ℕ) := by
  rw [cyc, Perm.sign_symm, Fin.sign_cycleRange]

lemma tail_zero (σ : Perm (Fin n)) : tail σ 0 = 0 := Perm.decomposeFin_symm_apply_zero 0 σ

lemma tail_succ (σ : Perm (Fin n)) (j : Fin n) : tail σ j.succ = (σ j).succ := by
  rw [tail, Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]; rfl

lemma sign_tail (σ : Perm (Fin n)) : Perm.sign (tail σ) = Perm.sign σ := by
  rw [tail, Perm.decomposeFin.symm_sign]; simp

/-- Every permutation of `n + 1` quanta is a `cyc` times a `tail`. -/
lemma exists_tail (ρ : Perm (Fin (n + 1))) : ∃ σ, ρ = cyc (ρ 0) * tail σ := by
  obtain ⟨⟨p, σ⟩, h⟩ := Perm.decomposeFin.symm.surjective ((cyc (ρ 0))⁻¹ * ρ)
  have h0 : ((cyc (ρ 0))⁻¹ * ρ) 0 = 0 := by
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq, cyc_zero]
  have hp : p = 0 := by rw [← h0, ← h, Perm.decomposeFin_symm_apply_zero]
  refine ⟨σ, ?_⟩
  subst hp
  rw [tail, h, mul_inv_cancel_left]

lemma perm_tail_tens (σ : Perm (Fin n)) (f : Lp ℂ 2 μ) (ψ : Tup μ n) :
    perm (tail σ) (tens f ψ) = tens f (perm σ ψ) := by
  obtain ⟨f, hf, rfl⟩ := exists_rep f
  obtain ⟨ψ, hψ, rfl⟩ := exists_rep ψ
  rw [tens_apply, tens_apply, perm_toLp, tens_toLp, tens_toLp, perm_toLp]
  refine MemLp.toLp_congr _ _ (.of_forall fun x => ?_)
  simp only [Function.comp_apply, tail_zero, tail_succ]
  rfl

lemma perm_cyc_succ (j : Fin (n + 1)) (g h : Lp ℂ 2 μ) (φ : Tup μ n) :
    perm (cyc j.succ) (tens g (tens h φ)) = tens h (perm (cyc j) (tens g φ)) := by
  obtain ⟨g, hg, rfl⟩ := exists_rep g
  obtain ⟨h, hh, rfl⟩ := exists_rep h
  obtain ⟨φ, hφ, rfl⟩ := exists_rep φ
  rw [tens_apply, tens_apply, tens_apply, tens_apply, tens_toLp, tens_toLp, tens_toLp, perm_toLp,
    perm_toLp, tens_toLp]
  refine MemLp.toLp_congr _ _ (.of_forall fun x => ?_)
  have h0 : cyc j.succ (0 : Fin (n + 1)).succ = 0 := by
    rw [cyc_succ, Fin.succAbove_of_castSucc_lt _ _ (by simp), Fin.castSucc_zero]
  have h1 : ∀ i : Fin n, cyc j.succ i.succ.succ = (cyc j i.succ).succ := fun i => by
    rw [cyc_succ, cyc_succ, Fin.succ_succAbove_succ]
  simp only [Function.comp_apply, h0, h1, cyc_zero]
  ring

lemma perm_swap (g h : Lp ℂ 2 μ) (φ : Tup μ n) :
    perm (cyc 1) (tens g (tens h φ)) = tens h (tens g φ) := by
  have h1 := perm_cyc_succ 0 g h φ
  have h2 : cyc (0 : Fin (n + 1)) = 1 := by rw [cyc, Fin.cycleRange_zero]; rfl
  rwa [h2, perm_one] at h1

/-! ## Weights -/

variable {w : X → ℝ} {C : ℝ}

/-- A weight adds up over the quanta. -/
def wsum (w : X → ℝ) (n : ℕ) (x : Fin n → X) : ℝ := ∑ i, w (x i)

lemma measurable_wsum (hw : Measurable w) :
    Measurable fun x : Fin n → X => ((wsum w n x : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp
    (Finset.measurable_sum _ fun i _ => hw.comp (measurable_pi_apply i))

lemma wsum_le (hC : ∀ x, |w x| ≤ C) (x : Fin n → X) : ‖((wsum w n x : ℝ) : ℂ)‖ ≤ n * C := by
  rw [Complex.norm_real, Real.norm_eq_abs, wsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hC (x i)).trans ?_)
  simp

/-- Multiplication by `∑ i, w (x i)`. -/
noncomputable def mulTup (w : X → ℝ) (hw : Measurable w) (C : ℝ) (hC : ∀ x, |w x| ≤ C) (n : ℕ) :
    Tup μ n →L[ℂ] Tup μ n := mulOp _ (measurable_wsum hw) (n * C) (wsum_le hC)

variable (hw : Measurable w) (hC : ∀ x, |w x| ≤ C)

lemma ofReal_le (hC : ∀ x, |w x| ≤ C) (x : X) : ‖((w x : ℝ) : ℂ)‖ ≤ C := by
  rw [Complex.norm_real]; exact hC x

/-- Multiplication by the weight of one quantum. -/
noncomputable def mulOne (w : X → ℝ) (hw : Measurable w) (C : ℝ) (hC : ∀ x, |w x| ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mulOp (fun x => (w x : ℂ)) (Complex.measurable_ofReal.comp hw) C (ofReal_le hC)

lemma mulTup_tens (f : Lp ℂ 2 μ) (ψ : Tup μ n) : mulTup w hw C hC (n + 1) (tens f ψ) =
    tens (mulOne w hw C hC f) ψ + tens f (mulTup w hw C hC n ψ) := by
  obtain ⟨f, hf, rfl⟩ := exists_rep f
  obtain ⟨ψ, hψ, rfl⟩ := exists_rep ψ
  rw [tens_apply, tens_apply, tens_apply, mulTup, mulTup, mulOne, mulOp_toLp, mulOp_toLp, tens_toLp,
    tens_toLp, tens_toLp, mulOp_toLp, ← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (.of_forall fun x => ?_)
  simp only [wsum, Fin.sum_univ_succ, Pi.add_apply]
  push_cast; ring

lemma mulTup_perm (σ : Perm (Fin n)) (ψ : Tup μ n) :
    mulTup w hw C hC n (perm σ ψ) = perm σ (mulTup w hw C hC n ψ) := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_rep ψ
  rw [perm_toLp, mulTup, mulOp_toLp, mulOp_toLp, perm_toLp]
  refine MemLp.toLp_congr _ _ (.of_forall fun x => ?_)
  have h : wsum w n (x ∘ σ) = wsum w n x := Equiv.sum_comp σ fun i => w (x i)
  simp only [Function.comp_apply]
  rw [show wsum w n (x ∘ ⇑σ) = wsum w n x from h]

lemma mulTup_symm (ψ φ : Tup μ n) :
    ⟪mulTup w hw C hC n ψ, φ⟫_ℂ = ⟪ψ, mulTup w hw C hC n φ⟫_ℂ := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_rep ψ
  obtain ⟨φ, hφ, rfl⟩ := exists_rep φ
  rw [mulTup, mulOp_toLp, mulOp_toLp, inner_toLp, inner_toLp]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal]; ring

end ImpurityComplexity.ContFock
