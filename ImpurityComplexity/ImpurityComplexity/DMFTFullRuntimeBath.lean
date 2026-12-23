import ImpurityComplexity.DMFTModesDef
import ImpurityComplexity.DMFTFullDriven
import ImpurityComplexity.UniformQuad

/-!
# The bath with a given density and its quadrature on the contour

`densF` is the hybridization function of the bath with density `Γ` on pairs of points of the
contour, `∫ dω/π Γ(ω) e^{-iω(z - z')} (θ(z, z') - n(ω))`, and `bathL` its class in `L¹(C × C)`.
`level_eq` writes the integrand as `± g_u(ω) e^{-iωs}` or its conjugate. `modeF_sub_densF_le`: modes
that reproduce `∫ g_u(ω) e^{-iωs} Γ(ω) dω` for all `s ≥ 0`, `0 ≤ u ≤ β` up to `ε` reproduce the
hybridization function up to `ε` on the whole contour, the imaginary leg included.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate Sectorial
open scoped ENNReal

variable {M : ℕ} {T β : ℝ}

/-! ### The points of a pair -/

lemma pS_nonneg (T β : ℝ) (q : ℝ × ℝ) : 0 ≤ pS T β q := abs_nonneg _

lemma im_kz_mem (hβ : 0 ≤ β) (s : ℝ) : -β ≤ (kz T β s).im ∧ (kz T β s).im ≤ 0 := by
  rw [kz_im]
  have h1 : min β (max 0 (s - 2 * T)) ≤ β := min_le_left _ _
  have h2 : 0 ≤ min β (max 0 (s - 2 * T)) := le_min hβ (le_max_left _ _)
  constructor <;> linarith

lemma re_kz_mem (hT : 0 ≤ T) (s : ℝ) : 0 ≤ (kz T β s).re ∧ (kz T β s).re ≤ T := by
  rw [kz_re]
  refine ⟨le_max_left _ _, max_le hT ?_⟩
  rcases le_total s T with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

lemma im_kz_anti {s s' : ℝ} (h : s ≤ s') : (kz T β s').im ≤ (kz T β s).im := by
  simp only [kz_im]
  exact neg_le_neg (min_le_min_left _ (max_le_max_left _ (by linarith)))

lemma pU_mem_Icc (hβ : 0 ≤ β) (q : ℝ × ℝ) : pU T β q ∈ Set.Icc 0 β := by
  have h1 := im_kz_mem (T := T) hβ q.1
  have h2 := im_kz_mem (T := T) hβ q.2
  unfold pU
  split_ifs with h
  · have h3 := im_kz_anti (T := T) (β := β) h
    constructor <;> linarith
  · have h3 := im_kz_anti (T := T) (β := β) (le_of_not_ge h)
    constructor <;> linarith

lemma norm_pσ_eq (q : ℝ × ℝ) : ‖pσ q‖ = 1 := by unfold pσ; split_ifs <;> simp

/-! ### One real energy -/

lemma gu_real_conj (β u ω : ℝ) : conj (gu β u ω) = gu β u ω := by
  have h1 : ∀ x : ℝ, conj (exp (x : ℂ)) = exp (x : ℂ) := fun x => by
    rw [← Complex.exp_conj, conj_ofReal]
  rw [gu, map_div₀, map_add, map_one, ← ofReal_mul, ← ofReal_mul, h1, h1]

open Classical in
/-- **The hybridization function of one level** is `± g_u(ω) e^{-iωs}` if the first point is later
    in physical time, and `±` its conjugate otherwise. -/
lemma level_eq (q : ℝ × ℝ) (ω : ℝ) :
    exp (-I * ω * (kz T β q.1 - kz T β q.2)) *
        ((if q.2 ≤ q.1 then 1 else 0) - (fermiOcc β ω : ℂ)) =
      pσ q * if Later T β q then gu β (pU T β q) ω * exp (-I * ω * pS T β q) else
        conj (gu β (pU T β q) ω * exp (-I * ω * pS T β q)) := by
  set x := (kz T β q.1).re - (kz T β q.2).re with hx
  set y := (kz T β q.1).im - (kz T β q.2).im with hy
  have hz : kz T β q.1 - kz T β q.2 = x + y * I := by
    apply Complex.ext <;> simp [hx, hy]
  have e0 : exp (-I * ω * (x + y * I)) = exp (-I * ω * x) * exp ((ω * y : ℝ) : ℂ) := by
    rw [← Complex.exp_add]; congr 1
    push_cast
    linear_combination (-(ω : ℂ) * y) * I_mul_I
  have hE : (1 + exp ((β * ω : ℝ) : ℂ)) ≠ 0 := by
    rw [← ofReal_exp, ← ofReal_one, ← ofReal_add, ofReal_ne_zero]; positivity
  have e1 : exp ((ω * y : ℝ) : ℂ) * ((if q.2 ≤ q.1 then 1 else 0) - (fermiOcc β ω : ℂ)) =
      pσ q * gu β (pU T β q) ω := by
    have hf : (fermiOcc β ω : ℂ) = (1 + exp ((β * ω : ℝ) : ℂ))⁻¹ := by
      rw [fermiOcc]; push_cast; rfl
    have hinv : (1 : ℂ) - (1 + exp ((β * ω : ℝ) : ℂ))⁻¹ =
        exp ((β * ω : ℝ) : ℂ) * (1 + exp ((β * ω : ℝ) : ℂ))⁻¹ := by
      field_simp; ring
    rw [hf, pσ, gu, pU, ← ofReal_mul, ← ofReal_mul, ← hy, div_eq_mul_inv]
    split_ifs with h
    · rw [show (β + y) * ω = ω * y + β * ω by ring, ofReal_add, Complex.exp_add, hinv]
      ring
    · rw [show (0 + y) * ω = ω * y by ring]
      ring
  have e2 : exp (-I * ω * x) = if Later T β q then exp (-I * ω * pS T β q) else
      conj (exp (-I * ω * pS T β q)) := by
    split_ifs with h
    · have : 0 ≤ x := by rcases h with h | h <;> [linarith; linarith [h.1]]
      rw [pS, ← hx, abs_of_nonneg this]
    · have : x ≤ 0 := by
        by_contra h1
        exact h (Or.inl (by linarith))
      rw [pS, ← hx, abs_of_nonpos this, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, conj_I, conj_ofReal]
      push_cast; ring
  rw [hz, e0, mul_assoc, e1, e2]
  split_ifs
  · ring
  · rw [map_mul, gu_real_conj]; ring

/-! ### The bath with a density -/

/-- **The hybridization function of the bath with density `Γ`** at a pair of points of the contour,
    `∫ dω/π Γ(ω) e^{-iω(z - z')} (θ(z, z') - n(ω))`. -/
def densF (T β : ℝ) (Γ : ℂ → ℂ) (q : ℝ × ℝ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ ω : ℝ, exp (-I * ω * (kz T β q.1 - kz T β q.2)) *
    ((if q.2 ≤ q.1 then 1 else 0) - (fermiOcc β ω : ℂ)) * Γ ω

/-- A density that is real and nonnegative on the axis. -/
def Pos (Γ : ℂ → ℂ) : Prop := ∀ x : ℝ, 0 ≤ (Γ x).re ∧ (Γ x).im = 0

/-- The weights `w` at the nodes `z` reproduce `∫ g_u(ω) e^{-iωs} Γ(ω) dω` up to `ε`, for all
    `s ≥ 0` and `u ∈ [0, β]`. -/
def Reproduces (β ε : ℝ) (z w : Fin M → ℂ) (Γ : ℂ → ℂ) : Prop :=
  ∀ s u : ℝ, 0 ≤ s → u ∈ Set.Icc 0 β →
    ‖(∫ x : ℝ, gu β u x * exp (-I * x * s) * Γ x) -
      ∑ k, w k * (gu β u (z k) * exp (-I * z k * s))‖ ≤ ε

/-- **Modes on the contour.** Weights that reproduce the integrals `∫ g_u(ω) e^{-iωs} Γ(ω) dω` up to
    `ε` give, divided by `π`, the hybridization function of the bath up to `ε` at all pairs of
    points of the contour. -/
theorem modeF_sub_densF_le (hβ : 0 ≤ β) {ε : ℝ} {z w : Fin M → ℂ} {Γ : ℂ → ℂ} (hΓ : Pos Γ)
    (h : Reproduces β ε z w Γ) (q : ℝ × ℝ) :
    ‖modeF T β z (fun k => (Real.pi : ℂ)⁻¹ * w k) q - densF T β Γ q‖ ≤ ε := by
  classical
  have h2 := h _ _ (pS_nonneg T β q) (pU_mem_Icc (T := T) hβ q)
  set s := pS T β q
  set u := pU T β q
  set X := ∫ x : ℝ, gu β u x * exp (-I * x * s) * Γ x with hX
  have hreal : ∀ x : ℝ, conj (Γ x) = Γ x := fun x => conj_eq_iff_im.mpr (hΓ x).2
  have e1 : ∫ ω : ℝ, exp (-I * ω * (kz T β q.1 - kz T β q.2)) *
      ((if q.2 ≤ q.1 then 1 else 0) - (fermiOcc β ω : ℂ)) * Γ ω =
        pσ q * if Later T β q then X else conj X := by
    simp only [level_eq]
    split_ifs with hL
    · rw [hX, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [s, u]; ring
    · have e2 : ∀ x : ℝ, pσ q * conj (gu β u x * exp (-I * x * s)) * Γ x =
          pσ q * conj (gu β u x * exp (-I * x * s) * Γ x) := fun x => by
        rw [map_mul (starRingEnd ℂ) _ (Γ x), hreal]; ring
      rw [integral_congr_ae (Eventually.of_forall e2), integral_const_mul, integral_conj]
  have e3 : modeJ z (fun k => (Real.pi : ℂ)⁻¹ * w k) β s u = (Real.pi : ℂ)⁻¹ *
      ∑ k, w k * (gu β u (z k) * exp (-I * z k * s)) := by
    simp only [modeJ, Finset.mul_sum, mul_assoc]
  have hpi : ‖(Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have h3 : ‖(Real.pi : ℂ)⁻¹ * (∑ k, w k * (gu β u (z k) * exp (-I * z k * s))) -
      (Real.pi : ℂ)⁻¹ * X‖ ≤ ε := by
    rw [← mul_sub, norm_mul, norm_sub_rev]
    calc _ ≤ 1 * ε := mul_le_mul hpi h2 (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  rw [densF, e1, modeF, e3]
  split_ifs with hL
  · refine le_trans (le_of_eq ?_) h3
    rw [show (Real.pi : ℂ)⁻¹ * (pσ q * X) = pσ q * ((Real.pi : ℂ)⁻¹ * X) by ring, ← mul_sub,
      norm_mul, norm_pσ_eq, one_mul]
  · refine le_trans (le_of_eq ?_) h3
    have e4 : (Real.pi : ℂ)⁻¹ * (pσ q * conj X) = pσ q * conj ((Real.pi : ℂ)⁻¹ * X) := by
      rw [map_mul, map_inv₀, conj_ofReal]; ring
    rw [e4, ← mul_sub, norm_mul, norm_pσ_eq, one_mul, ← map_sub, norm_conj]

/-! ### The bath in `L¹(C × C)` -/

/-- The spectral measure `Γ(ω) dω/π`. -/
def bathMeas (Γ : ℂ → ℂ) : Measure ℝ :=
  volume.withDensity fun x : ℝ => ENNReal.ofReal ((Γ x).re / Real.pi)

open Classical in
/-- **The bath with density `Γ` in `L¹(C × C)`**: the class of its hybridization function, for a
    density with a finite integral, and `0` otherwise. -/
def bathL (hT : 0 < T) (hβ : 0 ≤ β) (Γ : ℂ → ℂ) : L1C (kel hT hβ) :=
  if _h : IsFiniteMeasure (bathMeas Γ) then specL1 (kel hT hβ) (bathMeas Γ) else 0

section bath
variable (hT : 0 < T) (hβ : 0 ≤ β) {Γ : ℂ → ℂ} (hΓ : Pos Γ) (hi : Integrable fun x : ℝ => Γ x)
include hΓ hi

lemma bathMeas_finite : IsFiniteMeasure (bathMeas Γ) :=
  isFiniteMeasure_withDensity_ofReal (hi.re.div_const Real.pi).2

/-- The bath with density `Γ` is a continuous bath in the sense of `specL1`, and its class is that
    of a bounded function with the values `densF` on the contour. -/
theorem bathL_eq : ∃ f : BM (CT (kel hT hβ)), bathL hT hβ Γ = inc (kel hT hβ) f ∧
    ∀ q, f.1 q = densF T β Γ (q.1.1, q.2.1) := by
  have hfin := bathMeas_finite hΓ hi
  refine ⟨specBM (kel hT hβ) (bathMeas Γ), by rw [bathL, dite_eq_left hfin]; rfl, fun q => ?_⟩
  have hre : AEMeasurable (fun x : ℝ => ENNReal.ofReal ((Γ x).re / Real.pi)) volume :=
    (hi.re.div_const Real.pi).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hint : ∀ g : ℝ → ℂ, ∫ x, g x ∂bathMeas Γ = (Real.pi : ℂ)⁻¹ * ∫ x : ℝ, g x * Γ x := by
    intro g
    rw [bathMeas, integral_withDensity_eq_integral_toReal_smul₀ hre
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : 0 ≤ (Γ x).re / Real.pi := div_nonneg (hΓ x).1 Real.pi_pos.le
    have h2 : Γ x = ((Γ x).re : ℂ) := Complex.ext (by simp) (by simp [(hΓ x).2])
    simp only [ENNReal.toReal_ofReal h1, Complex.real_smul]
    conv_rhs => rw [h2]
    push_cast
    ring
  exact hint fun ω => exp (-I * ω * (kz T β q.1.1 - kz T β q.2.1)) *
    ((if q.2.1 ≤ q.1.1 then 1 else 0) - (fermiOcc β ω : ℂ))

/-- The bath belongs to `Drive.baths`. -/
theorem bathL_mem_baths (m : ℕ) : bathL hT hβ Γ ∈ Drive.baths hT hβ m := by
  have hfin := bathMeas_finite hΓ hi
  rw [bathL, dite_eq_left hfin]
  exact spec_mem_baths (bathMeas Γ)

/-- The bath is a limit of discrete baths. -/
theorem bathL_mem_closure : ∃ W, bathL hT hβ Γ ∈ closure (bathL1 (kel hT hβ) W) := by
  have hfin := bathMeas_finite hΓ hi
  rw [bathL, dite_eq_left hfin]
  exact ⟨_, spec_mem_closure (kel hT hβ) (bathMeas Γ)⟩

end bath

/-- **The DMFT map on densities.** If `t² G` agrees with the hybridization function of the bath with
    density `Γ'` at all pairs of points, the classes agree. -/
theorem bathL_of_values (hT : 0 < T) (hβ : 0 ≤ β) {Γ : ℂ → ℂ} (hΓ : Pos Γ)
    (hi : Integrable fun x : ℝ => Γ x) {t : ℝ} {g : BM (CT (kel hT hβ))}
    (h : ∀ q, densF T β Γ (q.1.1, q.2.1) = (t : ℂ) ^ 2 * g.1 q) :
    bathL hT hβ Γ = t ^ 2 • inc (kel hT hβ) g := by
  obtain ⟨f, h1, h2⟩ := bathL_eq hT hβ hΓ hi
  have e : f = t ^ 2 • g := by
    refine Subtype.ext (lp.ext (funext fun q => ?_))
    rw [h2, h]
    change _ = (t ^ 2) • g.1 q
    rw [Complex.real_smul]; push_cast; rfl
  rw [h1, e, map_smul]

/-- A bound of the distance in `L¹(C × C)` by the distance on the contour. -/
theorem norm_sub_bathL_le (hT : 0 < T) (hβ : 0 ≤ β) {Γ : ℂ → ℂ} (hΓ : Pos Γ)
    (hi : Integrable fun x : ℝ => Γ x) {Δ : L1C (kel hT hβ)} {F : ℝ × ℝ → ℂ} {ε : ℝ}
    (hΔ : ker (kel hT hβ) Δ =ᵐ[cm2 (kel hT hβ)] fun q =>
      -((kel hT hβ).dz q.1 * (kel hT hβ).dz q.2) * F q)
    (hF : ∀ q, ‖F q - densF T β Γ q‖ ≤ ε) :
    ‖Δ - bathL hT hβ Γ‖ ≤ (2 * T + β) ^ 2 * ε := by
  obtain ⟨f, h1, h2⟩ := bathL_eq hT hβ hΓ hi
  have hd : ∀ s, ‖(kel hT hβ).dz s‖ = 1 := norm_kdz T
  rw [← knorm_ker_sub, knorm]
  have hb : ∀ᵐ q ∂cm2 (kel hT hβ),
      ‖(ker (kel hT hβ) Δ - ker (kel hT hβ) (bathL hT hβ Γ)) q‖ ≤ ε := by
    filter_upwards [hΔ, ker_congr _ (coe_inc (kel hT hβ) f), ae_mem_Icc (kel hT hβ)] with q a1 a2 a3
    rw [h1, Pi.sub_apply, a1, a2, ker,
      extB_of_mem (kel hT hβ) f ⟨q.1, a3.1⟩ ⟨q.2, a3.2⟩, h2, ← mul_sub, norm_mul, norm_neg,
      norm_mul, hd, hd, one_mul, one_mul]
    exact hF q
  have h3 := norm_integral_le_of_norm_le_const (μ := cm2 (kel hT hβ))
    (f := fun q => ‖(ker (kel hT hβ) Δ - ker (kel hT hβ) (bathL hT hβ Γ)) q‖) (C := ε)
    (by simpa only [norm_norm] using hb)
  have h4 : (cm2 (kel hT hβ)).real Set.univ = (2 * T + β) ^ 2 := by
    have h5 : (cm (kel hT hβ)).real Set.univ = 2 * T + β := by
      rw [Measure.real, cm, Measure.restrict_apply_univ, Real.volume_Ioc]
      change (ENNReal.ofReal (2 * T + β - 0)).toReal = _
      rw [sub_zero, ENNReal.toReal_ofReal (by linarith)]
    rw [cm2, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, sq]
    exact congrArg₂ (· * ·) h5 h5
  rw [h4, mul_comm] at h3
  exact (le_abs_self _).trans h3

end

end ImpurityComplexity.Hyb
