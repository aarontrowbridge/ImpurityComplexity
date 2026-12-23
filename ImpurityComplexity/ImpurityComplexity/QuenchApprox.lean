import ImpurityComplexity.QuenchModel
import ImpurityComplexity.ContinuousBath

/-!
# Discrete baths close to a gapped spectral density

`exists_approx`: a positive density `Γ` in the band `Δ ≤ |ω| ≤ E` is the limit of discrete baths with
levels in the band. The axis is cut into cells of width `w`; the levels of a cell carry the weight
`∫_cell Γ` and sit at a point of the band. `Approx.scale` passes from the test functions of `Approx`
to functions with any bound and Lipschitz constant.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange ComplexConjugate DiscreteModel MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {m L : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {Δ E ε : ℝ}

section approx
variable {D : DiscreteModel m L}

lemma Approx.mono {ε' : ℝ} (h : Approx D Γ Δ E ε) (hε : ε ≤ ε') : Approx D Γ Δ E ε' :=
  ⟨h.1, fun F hF α α' => (h.2 F hF α α').trans hε⟩

lemma Test.one : Test Δ E fun _ => 1 := ⟨fun _ _ => by simp, fun _ _ _ _ => by simp⟩

/-- A function with bound and Lipschitz constant `M` on the band has error `M ε`. -/
lemma Approx.scale (h : Approx D Γ Δ E ε) {F : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x, Band Δ E x → ‖F x‖ ≤ M)
    (hF' : ∀ x y, Band Δ E x → Band Δ E y → ‖F x - F y‖ ≤ M * |x - y|) (α α' : Fin m) :
    ‖∑ p, D.V α p * conj (D.V α' p) * F (D.ε p) - (∫ x : ℝ, F x • Γ x) α α'‖ ≤ M * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h.2 _ Test.one α α')
  have key : ∀ N : ℝ, 0 < N → M ≤ N →
      ‖∑ p, D.V α p * conj (D.V α' p) * F (D.ε p) - (∫ x : ℝ, F x • Γ x) α α'‖ ≤ N * ε := by
    intro N hN hMN
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hn : ‖(N : ℂ)⁻¹‖ = N⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le]
    have t : Test Δ E fun x => (N : ℂ)⁻¹ * F x := by
      constructor
      · intro x hx
        rw [norm_mul, hn, inv_mul_le_iff₀ hN, mul_one]
        exact (hF x hx).trans hMN
      · intro x y hx hy
        rw [← mul_sub, norm_mul, hn, inv_mul_le_iff₀ hN]
        exact (hF' x y hx hy).trans (by gcongr)
    have h1 := h.2 _ t α α'
    have e1 : ∑ p, D.V α p * conj (D.V α' p) * ((N : ℂ)⁻¹ * F (D.ε p)) =
        (N : ℂ)⁻¹ * ∑ p, D.V α p * conj (D.V α' p) * F (D.ε p) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : (∫ x : ℝ, ((N : ℂ)⁻¹ * F x) • Γ x) = (N : ℂ)⁻¹ • ∫ x : ℝ, F x • Γ x := by
      rw [← integral_smul]; simp only [mul_smul]
    rw [e1, e2, Matrix.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, hn, inv_mul_le_iff₀ hN] at h1
    exact h1
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1 : η / (ε + 1) * ε ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h2 : 0 < η / (ε + 1) := by positivity
  calc _ ≤ (M + η / (ε + 1)) * ε := key _ (by positivity) (by linarith)
    _ ≤ M * ε + η := by rw [add_mul]; linarith

/-- The coupling strength of a discrete bath close to `Γ`. -/
lemma approx_v_le (h : Approx D Γ Δ E ε) : D.v ≤ ∑ α, √(((∫ x : ℝ, Γ x) α α).re + ε) := by
  refine Finset.sum_le_sum fun α _ => Real.sqrt_le_sqrt ?_
  have h1 := h.2 _ Test.one α α
  simp only [mul_one, one_smul] at h1
  have e : ∑ p, D.V α p * conj (D.V α p) = (D.vsq α : ℂ) := by
    rw [vsq]; push_cast
    exact Finset.sum_congr rfl fun p _ => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [e] at h1
  have h2 := (Complex.re_le_norm _).trans h1
  rw [Complex.sub_re, Complex.ofReal_re] at h2
  linarith

end approx

lemma isClosed_band (Δ E : ℝ) : IsClosed {x : ℝ | Band Δ E x} :=
  (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)

/-- A test function times a density in the band is integrable. -/
lemma integrable_test {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {g : ℝ → Y}
    (hi : Integrable g) (h0 : ∀ x : ℝ, ¬ Band Δ E x → g x = 0) {F : ℝ → ℂ} (hF : Test Δ E F) :
    Integrable fun x : ℝ => F x • g x := by
  have hc : ContinuousOn F {x : ℝ | Band Δ E x} := by
    have : LipschitzOnWith 1 F {x : ℝ | Band Δ E x} := LipschitzOnWith.of_dist_le_mul
      fun x hx y hy => by rw [dist_eq_norm, Real.dist_eq]; simpa using hF.lip x y hx hy
    exact this.continuousOn
  have hm : MeasurableSet {x : ℝ | Band Δ E x} := (isClosed_band Δ E).measurableSet
  have hin : ∀ x, Band Δ E x → {x : ℝ | Band Δ E x}.indicator F x = F x := fun x hx =>
    Set.indicator_of_mem (s := {x : ℝ | Band Δ E x}) hx F
  have hout : ∀ x, ¬ Band Δ E x → {x : ℝ | Band Δ E x}.indicator F x = 0 := fun x hx =>
    Set.indicator_of_notMem (s := {x : ℝ | Band Δ E x}) hx F
  have h1 : AEStronglyMeasurable ({x : ℝ | Band Δ E x}.indicator F) volume :=
    (aestronglyMeasurable_indicator_iff hm).mpr (hc.aestronglyMeasurable hm)
  generalize {x : ℝ | Band Δ E x}.indicator F = f at hin hout h1
  have h2 : (fun x : ℝ => F x • g x) = fun x => f x • g x := by
    funext x
    by_cases hx : Band Δ E x
    · rw [hin x hx]
    · rw [h0 x hx, smul_zero, smul_zero]
  rw [h2]
  refine Integrable.bdd_smul hi 1 h1 (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : Band Δ E x
  · rw [hin x hx]; exact hF.bound x hx
  · rw [hout x hx, norm_zero]; exact zero_le_one

lemma cellModel_sum {N : ℕ} (p : ℕ → ℝ) (V : ℕ → Matrix (Fin m) (Fin m) ℂ) (F : ℝ → ℂ)
    (α α' : Fin m) :
    ∑ k, (cellModel (N := N) p V).V α k * conj ((cellModel (N := N) p V).V α' k) *
      F ((cellModel (N := N) p V).ε k) =
      (∑ i ∈ Finset.range N, F (p i) • (V i * (V i)ᴴ)) α α' := by
  have h1 : ∑ k, (cellModel (N := N) p V).V α k * conj ((cellModel (N := N) p V).V α' k) *
      F ((cellModel (N := N) p V).ε k) = ∑ q : Fin N × Fin m,
      V q.1 α q.2 * conj (V q.1 α' q.2) * F (p q.1) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  rw [h1, Fintype.sum_prod_type, Matrix.sum_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [conjTranspose_apply, Complex.star_def]; ring

/-- **Discrete baths approximate every positive density in the band**, with levels in the band. -/
theorem exists_approx (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ) (hE : Δ ≤ E) (hε : 0 < ε) (h : IOp m) :
    ∃ (L : ℕ) (D : DiscreteModel m L), D.Himp = h ∧ Approx D Γ Δ E ε := by
  set g : ℝ → Matrix (Fin m) (Fin m) ℂ := fun x => Γ x with hg
  set I : ℝ := ∫ x, ‖g x‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  set R : ℝ := E + 1 with hR
  have hR0 : 0 < R := by linarith
  -- the cells
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R * (I + 1) / ε)
  have hNR : (0 : ℝ) < N := lt_trans (by positivity) hN
  set w : ℝ := 2 * R / N with hw
  have hw0 : 0 < w := by positivity
  have hwI : w * I ≤ ε := by
    rw [div_lt_iff₀ hε] at hN
    rw [hw, div_mul_eq_mul_div, div_le_iff₀ hNR]; nlinarith
  let p : ℕ → ℝ := fun i => -R + i * w
  have hpmono : Monotone p := fun i j h => by
    show -R + i * w ≤ -R + j * w
    gcongr
  have hp0 : p 0 = -R := by simp [p]
  have hpN : p N = R := by show -R + N * (2 * R / N) = R; field_simp; ring
  have hstep : ∀ i, p (i + 1) = p i + w := fun i => by simp only [p]; push_cast; ring
  let A : ℕ → Set ℝ := fun i => Set.Ioc (p i) (p (i + 1))
  have hAm : ∀ i, MeasurableSet (A i) := fun _ => measurableSet_Ioc
  -- a point of the band for each cell
  have hlev : ∀ i, ∃ e, Band Δ E e ∧ ∀ x ∈ A i, Band Δ E x → |e - x| ≤ w := by
    intro i
    by_cases hc : ∃ e ∈ A i, Band Δ E e
    · obtain ⟨e, he, hb⟩ := hc
      refine ⟨e, hb, fun x hx _ => ?_⟩
      have := hstep i
      obtain ⟨a1, a2⟩ := he
      obtain ⟨a3, a4⟩ := hx
      rw [abs_le]; constructor <;> linarith
    · exact ⟨Δ, ⟨le_abs_self Δ, by rwa [abs_of_pos hΔ]⟩, fun x hx hb => absurd ⟨x, hx, hb⟩ hc⟩
  choose e heb hed using hlev
  choose V hV using fun i => integral_factor (A := A i) hi.integrableOn hp
  let D : DiscreteModel m (N * m) := { cellModel e V with Himp := h }
  refine ⟨N * m, D, rfl, fun k => heb _, fun F hF α α' => ?_⟩
  have hK : ∑ k, D.V α k * conj (D.V α' k) * F (D.ε k) =
      (∑ i ∈ Finset.range N, F (e i) • ∫ x in A i, g x) α α' := by
    have := cellModel_sum (N := N) e V F α α'
    simp only [hV] at this
    exact this
  have hFi : Integrable fun x => F x • g x := integrable_test hi h0 hF
  have hsplit : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : ℝ → Y), Integrable f →
      (∀ x, ¬ Band Δ E x → f x = 0) → ∫ x, f x = ∑ i ∈ Finset.range N, ∫ x in A i, f x := by
    intro Y _ _ f hf hf0
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := N) (f := f)
      (μ := volume) (fun k _ => hf.intervalIntegrable)
    rw [hp0, hpN, intervalIntegral.integral_of_le (by linarith)] at h1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R), ← h1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_of_le (hpmono (Nat.le_succ i))]
    · intro x hx
      refine hf0 x fun hb => hx ?_
      have := abs_le.mp hb.2
      constructor <;> linarith [this.1, this.2]
  have hcell : ∀ i ∈ Finset.range N, ‖F (e i) • (∫ x in A i, g x) - ∫ x in A i, F x • g x‖ ≤
      w * ∫ x in A i, ‖g x‖ := by
    intro i _
    rw [← integral_smul, ← integral_sub (hi.integrableOn.fun_smul _) hFi.integrableOn,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.norm.integrableOn.const_mul _) ?_
    refine (ae_restrict_iff' (hAm i)).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    by_cases hb : Band Δ E x
    · rw [← sub_smul, norm_smul]
      gcongr
      exact (hF.lip _ _ (heb i) hb).trans (hed i x hx hb)
    · have : g x = 0 := h0 x hb
      simp [this]
  rw [hK, ← Matrix.sub_apply]
  refine (norm_apply_le_l2_opNorm _ α α').trans ?_
  rw [hsplit _ hFi (fun x hx => by rw [show g x = 0 from h0 x hx, smul_zero]),
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
  rw [← Finset.mul_sum, ← hsplit _ hi.norm (fun x hx => by rw [show g x = 0 from h0 x hx, norm_zero])]
  exact hwI

end ImpurityComplexity.Quench
