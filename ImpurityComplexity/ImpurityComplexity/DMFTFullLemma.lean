import ImpurityComplexity.DMFTFullSpectral

/-!
# Contour stability in continuous time for limits of baths and any insertions

`stability_continuum` is Lemma "contour stability" in continuous time around the kernel of a
continuous bath, or of any limit in `L¹(C × C)` of discrete baths, for a correlator with any number
of admissible insertions on any closed contour, hence with any number of folds: no dominance
hypothesis is left. `stability_spec` is the case of a bath with a finite spectral measure.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

open private trace_heat_pos_re hyb_congr_ae kerOf_eq_ae_bathK from
  ImpurityComplexity.DMFTUnconditional

open private integrable_bathK from ImpurityComplexity.BathIntegration

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {Cl : Closed} (I : ImpurityData n)

/-- The functional `N_K[X]`, `Z_K` with the fixed insertions `X`. -/
def insFun (X : List (Ins n)) (hX : Adm Cl I X) : ImpFun Cl where
  c := 1
  c_pos := one_pos
  num K _ := hyb Cl.toContour (cm Cl) I.Himp I.d K X
  den K := hyb Cl.toContour (cm Cl) I.Himp I.d K []
  Z₀ := (heat I.Himp Cl.β).trace.re
  Z₀_pos := (trace_heat_pos_re I.hHimp Cl.β).1
  den_zero := (hybFun Cl I).den_zero
  num_zero _ := by
    have h := norm_hyb_le Cl.toContour (cm Cl) I.hHimp I.hd_norm
      (integrable_zero (ℝ × ℝ) ℂ (cm2 Cl)) hX.norm
    rwa [ImpFun.knorm_zero, Real.exp_zero, mul_one] at h
  num_meas _ _ _ := measurable_const
  num_congr K K' h := funext fun _ => hyb_congr_ae h _
  den_congr K K' h := hyb_congr_ae h _
  num_lip K K' hK hK' _ := by
    simpa only [one_mul] using norm_hyb_sub_le Cl.toContour (cm Cl) I.hHimp I.hd_norm
      hX.norm hK hK' I.hd_sq
  den_lip K K' hK hK' := by
    simpa only [one_mul] using norm_hyb_sub_le Cl.toContour (cm Cl) I.hHimp I.hd_norm
      (X := []) (by simp) hK hK' I.hd_sq

lemma insFun_dominated {X : List (Ins n)} (hX : Adm Cl I X) {W : ℝ} {Δ : L1C Cl}
    (h : Δ ∈ bathL1 Cl W) : (insFun I X hX).Dominated (ker Cl Δ) := by
  obtain ⟨f, rfl, k, ω, Γ, hΓ, -, hf⟩ := h
  refine ImpFun.Dominated.congr _ (K := bathK Cl ω fun p => (Real.sqrt (Γ p) : ℂ)) ?_
    ((ker_inc Cl f).trans (kerOf_eq_ae_bathK Cl ω Γ hΓ f hf)).symm
  have hK := integrable_bathK Cl ω fun p => (Real.sqrt (Γ p) : ℂ)
  obtain ⟨Z, hZ, hden, hb⟩ := hybDom_bath (Cl := Cl) I ω Γ
  refine ⟨Z, hZ, hden, fun _ => hb X hX, fun K' hK' => ⟨fun _ => ?_, ?_⟩⟩
  · have h := norm_hyb_add_sub_le_ae Cl.toContour (cm Cl) I.hHimp I.hd_norm
      hX.norm hK (hK'.sub hK) I.hd_sq (fun a => (hX.pairs I a).mono fun u hu => hb _ hu)
    rw [add_sub_cancel] at h
    simpa only [insFun, one_mul] using h
  · have h := norm_hyb_add_sub_le_ae Cl.toContour (cm Cl) I.hHimp I.hd_norm
      (X := []) (by simp) hK (hK'.sub hK) I.hd_sq
      (fun a => ((adm_nil I).pairs I a).mono fun u hu => hb _ hu)
    rw [add_sub_cancel] at h
    simpa only [insFun, one_mul] using h

/-- **Contour stability in continuous time.** Let `Δ` be a limit in `L¹(C × C)` of hybridization
    functions of discrete baths, such as the hybridization function of a continuous bath, and `Δ'`
    any element of `L¹(C × C)` with `‖Δ' - Δ‖₁ ≤ 1/4`. For all insertions `X` of contractions at
    distinct points of the contour, even in total, `Z_{Δ'} ≠ 0`, the correlator at `Δ` is bounded by
    one, and `|C_{Δ'}[X] - C_Δ[X]| ≤ 4 ‖Δ' - Δ‖₁`. The constant does not depend on the contour (its
    length, its temperature and its number of folds), the impurity, or the number of insertions. -/
theorem stability_continuum {Δ : L1C Cl} (hΔ : Δ ∈ closure (⋃ W, bathL1 Cl W)) (Δ' : L1C Cl)
    (hε : ‖Δ' - Δ‖ ≤ 1 / 4) {X : List (Ins n)} (hX : Adm Cl I X) :
    hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ') [] ≠ 0 ∧
      ‖hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ) X /
        hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ) []‖ ≤ 1 ∧
      ‖hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ') X /
          hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ') [] -
        hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ) X /
          hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ) []‖ ≤ 4 * ‖Δ' - Δ‖ := by
  have hd : (insFun I X hX).Dominated (ker Cl Δ) :=
    closure_minimal (fun Δ h => by
      obtain ⟨W, hW⟩ := Set.mem_iUnion.mp h
      exact insFun_dominated I hX hW) (insFun I X hX).isClosed_dominated hΔ
  have hs := hd.stability _ (integrable_kerL Cl Δ')
    (by rw [knorm_ker_sub]; exact (one_mul _).trans_le hε)
  let q₀ : CT Cl := ⟨Cl.a, le_rfl, Cl.hab.le⟩
  refine ⟨hs.1, ?_, ?_⟩
  · obtain ⟨Z, hZ, hden, hnum, -⟩ := hd
    have h1 := hnum (q₀, q₀)
    change hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ) [] = Z at hden
    rw [hden, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_one hZ]
    exact h1
  · have h := hs.2 (q₀, q₀)
    rw [knorm_ker_sub] at h
    exact h.trans_eq (by rw [show (insFun I X hX).c = 1 from rfl, one_mul])

/-- **Contour stability around a continuous bath** with a finite spectral measure `γ` on
    energies. -/
theorem stability_spec (γ : Measure ℝ) [IsFiniteMeasure γ] (Δ' : L1C Cl)
    (hε : ‖Δ' - specL1 Cl γ‖ ≤ 1 / 4) {X : List (Ins n)} (hX : Adm Cl I X) :
    hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ') [] ≠ 0 ∧
      ‖hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl (specL1 Cl γ)) X /
        hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl (specL1 Cl γ)) []‖ ≤ 1 ∧
      ‖hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ') X /
          hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl Δ') [] -
        hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl (specL1 Cl γ)) X /
          hyb Cl.toContour (cm Cl) I.Himp I.d (ker Cl (specL1 Cl γ)) []‖ ≤
        4 * ‖Δ' - specL1 Cl γ‖ :=
  stability_continuum I (closure_mono (Set.subset_iUnion _ _) (spec_mem_closure Cl γ)) Δ' hε hX

end

end ImpurityComplexity.Hyb
