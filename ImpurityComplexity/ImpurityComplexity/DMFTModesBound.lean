import ImpurityComplexity.DMFTModesFold

/-!
# The auxiliary model of modes that are close to a bath in `L¹`

`folds_L1`: if the kernel of auxiliary modes differs from that of a discrete bath by `f(s, u)` in
every channel and `m NJ(f) ≤ 1/4`, the auxiliary correlator with operators at any points of the
contour is within `4 m NJ(f)` of the correlator of impurity and bath. `NJ` is the norm in
`L¹(C × C)`, so the bound is that of the stability of the exact correlator. No bound on the kernel
in the supremum norm is needed, and nothing is assumed about the modes.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory Arith Set Hyb
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L : ℕ} {β : ℝ} (D : DiscreteModel m L)
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

lemma NJ_nonneg {T : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β) (f : ℝ → ℝ → ℂ) : 0 ≤ NJ T β f := by
  refine add_nonneg (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hT fun x hx =>
    add_nonneg (intervalIntegral.integral_nonneg hx.1 fun _ _ => ?_)
      (intervalIntegral.integral_nonneg hβ fun _ _ => norm_nonneg _)))
    (intervalIntegral.integral_nonneg hβ fun y hy => intervalIntegral.integral_nonneg hy.1
      fun _ _ => ?_) <;> positivity

/-- **Stability of the auxiliary model in `L¹`.** Let the kernel of the modes `G'` differ from that
    of the bath by `f(s, u)` in every channel, and `m NJ(f) ≤ 1/4`. Then the denominator is at least
    `e^{-β‖h₀‖}/2`, the numerator at most twice the denominator, and the auxiliary correlator equals
    the contour-ordered one up to `4 m NJ(f)`. -/
theorem folds_L1 {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 ≤ β)
    (I : List (ILeg m)) (hI : (I.map fun i => i.t).sum = β) (hA : ∀ i ∈ I, ‖i.A‖ ≤ 1)
    (l : List (FStep m 0)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T : ℝ}
    (hT : (l.map fun s => s.t).sum ≤ T) {f : ℝ → ℝ → ℂ} (hf : DiffK D G' β f)
    (hfc : Continuous fun p : ℝ × ℝ => f p.1 p.2) (hsmall : m * NJ T β f ≤ 1 / 4) :
    (Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF G' β h₀ ([] : List (FStep m 0))‖ ∧
      ‖auxValI G' β h₀ I l‖ ≤ 2 * ‖auxValF G' β h₀ ([] : List (FStep m 0))‖) ∧
        ‖sgnF l * (auxValI G' β h₀ I l / auxValF G' β h₀ ([] : List (FStep m 0))) -
          corrI D β h₀ I l‖ ≤ 4 * (m * NJ T β f) := by
  set W : ℝ := m * NJ T β f with hW
  set p : ℝ := (heat (HW D h₀ fun _ => 1) β).trace.re with hp
  set Z : ℝ := (Zb D β)⁻¹ * p with hZ
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh _) hβ
  have hZpos : 0 < Z := mul_pos (inv_pos.mpr hb) hPpos
  have hs0 : ∀ l' : List (FStep m 0), 0 ≤ (l'.map fun s => s.t).sum := fun l' =>
    List.sum_nonneg (by intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  have hW0 : 0 ≤ W := mul_nonneg (Nat.cast_nonneg m)
    (NJ_nonneg ((hs0 l).trans hT) hβ f)
  have hexp : Real.exp (W) - 1 ≤ 1 / 3 := by
    have := exp_sub_one_le_four_thirds hW0 hsmall
    linarith
  have main : ∀ (I' : List (ILeg m)) (l' : List (FStep m 0)), (I'.map fun i => i.t).sum = β →
      (∀ i ∈ I', ‖i.A‖ ≤ 1) → (∀ s ∈ l', s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
      (l'.map fun s => s.t).sum ≤ T →
      ‖auxValI G' β h₀ I' l' - sgnF l' * (Cw D l' * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I')).trace‖ ≤
        Z * (Real.exp (W) - 1) ∧
      ‖sgnF l' * (Cw D l' * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I')).trace‖ ≤ Z := by
    intro I' l' hI' hA' hl' hT'
    have h1 := exchange_Q (contourI (β := β) D G' I' l' h₀ H)
      ((wcontourI (β := β) D G' I' l' h₀ H).map WSeg.toSeg) hZpos.le
      (trimOf_wcontourI D G' I' l' h₀ H) (sys_boundI D G' H hh I' hI' hA' l' hl')
      (Q_contour D G' hf hfc H hβ I' hI' l' hT')
    rw [contourI_value D G' h₀ H I' hI', small_eq_auxI] at h1
    constructor
    · exact h1
    · rw [← contourI_value D G' h₀ H I' hI' l']
      exact sys_boundI D G' H hh I' hI' hA' l' hl' _ (bare_sysWord _)
  have e : ∀ (I' : List (ILeg m)) (l' : List (FStep m 0)),
      (Cw D l' * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I')).trace =
      ((Zb D β : ℂ))⁻¹ * (Cw D l' * Wleg D h₀ I').trace := by
    intro I' l'; rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hC0 : Cw D ([] : List (FStep m 0)) = 1 := Cw_nil D
  have e0 : (Cw D ([] : List (FStep m 0)) *
      (((Zb D β : ℂ))⁻¹ • Wleg D h₀ [ILeg.idle m hβ])).trace = (Z : ℂ) := by
    rw [e, hC0, Matrix.one_mul, Wleg_idle, him, hZ]; push_cast; rfl
  have hcorr : corrI D β h₀ I l =
      (Cw D l * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I)).trace / (Z : ℂ) := by
    rw [← e0, e, e, corrI, hC0, Matrix.one_mul, Wleg_idle, mul_div_mul_left]
    exact inv_ne_zero (by exact_mod_cast hb.ne')
  obtain ⟨a1, hle⟩ := main I l hI hA hl hT
  have b1 : ‖auxValF G' β h₀ ([] : List (FStep m 0)) - (Z : ℂ)‖ ≤
      Z * (Real.exp (W) - 1) := by
    have h1 := (main [ILeg.idle m hβ] [] (by simp [ILeg.idle]) (by
      intro i hi
      rw [List.mem_singleton.mp hi]
      exact norm_one_matrix_le) (by simp) (by simpa using (hs0 l).trans hT)).1
    rw [e0] at h1
    have h2 : sgnF ([] : List (FStep m 0)) = 1 := rfl
    rwa [h2, one_mul] at h1
  constructor
  · have hZn : ‖(Z : ℂ)‖ = Z := by rw [Complex.norm_real, Real.norm_of_nonneg hZpos.le]
    have hz3 : Z * (Real.exp (W) - 1) ≤ Z * (1 / 3) :=
      mul_le_mul_of_nonneg_left hexp hZpos.le
    have c1 : 2 / 3 * Z ≤ ‖auxValF G' β h₀ ([] : List (FStep m 0))‖ := by
      have := norm_le_norm_add_norm_sub' (Z : ℂ) (auxValF G' β h₀ ([] : List (FStep m 0)))
      rw [hZn, norm_sub_rev] at this
      linarith
    have c2 : ‖auxValI G' β h₀ I l‖ ≤ 4 / 3 * Z := by
      have := norm_le_norm_add_norm_sub' (auxValI G' β h₀ I l)
        (sgnF l * (Cw D l * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I)).trace)
      linarith
    have c3 := partition_lower D hβ hh
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨-, k2⟩ := ratio_stability
      (N := sgnF l * (Cw D l * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I)).trace)
      (N_tilde := auxValI G' β h₀ I l) (Z_tilde := auxValF G' β h₀ ([] : List (FStep m 0))) hZpos
      hW0 hsmall
      (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
        exact (div_le_one hZpos).mpr hle)
      (by rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]; exact a1)
      (by rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]; exact b1)
    have e1 : sgnF l * (auxValI G' β h₀ I l / auxValF G' β h₀ ([] : List (FStep m 0))) -
        corrI D β h₀ I l = sgnF l * (auxValI G' β h₀ I l /
        auxValF G' β h₀ ([] : List (FStep m 0)) -
          sgnF l * (Cw D l * (((Zb D β : ℂ))⁻¹ • Wleg D h₀ I)).trace / (Z : ℂ)) := by
      rw [hcorr]
      exact sign_out (sgnF_sq l) _ _ _
    rw [e1, norm_mul, norm_sgnF, one_mul]
    exact k2

end ImpurityComplexity.Folds
