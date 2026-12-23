import ImpurityComplexity.TheoremOneCost
import ImpurityComplexity.FoldsDrive

/-!
# Theorem 1 at infinite temperature: error bounds for every `β ≥ 0`

The proofs of `folds`, `quad_driven` and `theorem_one_full` use `β > 0` in one place, the bound of a
word by the partition function (`ReSt.trace_le`). At `β = 0` every imaginary time in the word is
zero and the bound still holds (`ReSt.trace_le_of_nonneg`). This file repeats the chain for `β ≥ 0`:
`aux_near_of_nonneg`, `folds_of_nonneg`, `auxValF_bounds_of_nonneg`, the limit
`exists_corrD_of_nonneg` that defines the correlator of a continuous bath, and the error bound
`quad_driven_of_nonneg` for any quadrature rule. `corrD_zero`: at `β = 0` the contour has no
imaginary leg, and the state is the normalized trace, whatever `h₀` is.
-/

namespace ImpurityComplexity.Exchange

open Matrix DiscreteModel
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ} {D : DiscreteModel m L} {β : ℝ} {H₀ : Matrix (Occ m L) (Occ m L) ℂ}

/-- `ReSt.trace_le` for `β ≥ 0`. -/
lemma ReSt.trace_le_of_nonneg (hH : H₀.IsHermitian) {Y : Matrix (Occ m L) (Occ m L) ℂ}
    (h : ReSt D H₀ β Y) : ‖Y.trace‖ ≤ (Zb D β)⁻¹ * (heat H₀ β).trace.re := by
  obtain ⟨A, A', l, hA, hA', hl, hs, rfl⟩ := h
  obtain ⟨l', hne, hl', hs', hw⟩ : ∃ l' : List (ℝ × Matrix (Occ m L) (Occ m L) ℂ), l' ≠ [] ∧
      (∀ p ∈ l', 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1) ∧ (l'.map Prod.fst).sum = β ∧ word H₀ l = word H₀ l' := by
    rcases eq_or_ne l [] with rfl | h
    · refine ⟨[(0, 1)], by simp, fun p hp => ?_, by simpa using hs, by simp [word, heat]⟩
      rw [List.mem_singleton.mp hp]
      exact ⟨le_rfl, norm_one_matrix_le⟩
    · exact ⟨l, h, hl, hs, rfl⟩
  rw [hw, trace_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Zb_pos D β).le,
    Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Zb_pos D β).le)
  have := thermal_correlator_le H₀ hH l' hne hl' (A' * A) (mul_contr hA' hA)
  rwa [hs'] at this

end ImpurityComplexity.Exchange

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} {β : ℝ}

/-! ## The bound by the partition function -/

section bound
variable {H₀ : Matrix (Occ m L) (Occ m L) ℂ} {D : DiscreteModel m L}

lemma RF.trace_le_of_nonneg (hH : H₀.IsHermitian) {Ψ : (Fin (P + 1) → Occ m L × Occ m L) → ℂ}
    (h : RF D H₀ β Ψ) : ‖rr (Occ m L) (P + 1) ⬝ᵥ Ψ‖ ≤ (Zb D β)⁻¹ * (heat H₀ β).trace.re := by
  obtain ⟨z, Y, R, hz, hY, hR, rfl⟩ := h
  rw [dotProduct_smul, norm_smul, rr_gg]
  have h1 := (hY.sandwich (norm_oP R hR) norm_one_matrix_le).trace_le_of_nonneg hH
  rw [Matrix.mul_one] at h1
  exact (mul_le_mul hz h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le

variable {J : Type*} [Fintype J] [LinearOrder J] (D) (G' : Fam J m)

/-- `sys_boundF` for `β ≥ 0`: every word of the system is bounded by the partition function. -/
theorem sys_boundF_of_nonneg {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    (hβ : 0 ≤ β) (l : List (FStep m P)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) :
    ∀ Y, SysWord ((contourF D G' l h₀ H hβ).map segA) Y →
      ‖(MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ Y‖ ≤
        (Zb D β)⁻¹ * (heat (HW D h₀ fun _ => 1) β).trace.re := by
  have key : ∀ Y, SysWord ((contourF D G' l h₀ H hβ).map segA) Y → ∃ V, Y = ext _ V ∧
      RF D (HW D h₀ fun _ => 1) β (V *ᵥ (setupF D β P).c) := by
    induction l with
    | nil =>
      intro Y hY
      cases hY with
      | @cons _ _ U Y' hU hY' =>
        cases hY'
        obtain ⟨V, rfl, Z, h1, h2⟩ := piece_imagF D G' h₀ H hβ hU
        refine ⟨dr (SQ m L) false (0 : Fin (P + 1)) (Eop L (1 : IOp m) true false) * V,
          ext_m1 _ _, ?_⟩
        rw [dr_one_imp, Matrix.one_mul, h1]
        exact ⟨1, Z, fun _ => 1, by simp, h2.done, fun _ => norm_one_matrix_le, (one_smul _ _).symm⟩
    | cons s l ih =>
      intro Y hY
      cases hY with
      | @cons _ _ U Y' hU hY' =>
        obtain ⟨V', rfl, h2⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) Y' hY'
        obtain ⟨V, rfl, h3⟩ := piece_realF D G' (H₀ := HW D h₀ fun _ => 1)
          (hl s List.mem_cons_self).1 hU
        refine ⟨dr (SQ m L) s.o s.fold (Eop L s.A s.left s.o) * V * V', ?_, ?_⟩
        · show ext _ _ * _ * _ = _
          rw [← ext_mul, ← ext_mul]; rfl
        · rw [← mulVec_mulVec, ← mulVec_mulVec]
          exact (h3 _ h2).op (hl s List.mem_cons_self).2 _ _ _ _
  intro Y hY
  obtain ⟨V, rfl, h1⟩ := key Y hY
  have e : (MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ (ext _ V) =
      rr (Occ m L) (P + 1) ⬝ᵥ (V *ᵥ (setupF D β P).c) := by
    refine (fn_vac_ext _ _ _).trans ?_
    rw [fn_apply]; rfl
  rw [e]
  exact h1.trace_le_of_nonneg (herm_HW D hh _)

end bound

/-! ## Discrete baths -/

section discrete
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m) (D : DiscreteModel m L)

/-- **The auxiliary value is close to the contour value**, relative to the partition function `Z` of
    impurity and bath over that of the bath, which is positive and bounds every contour value. -/
theorem aux_near_of_nonneg {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    (hβ : 0 ≤ β) {T η : ℝ} (hη : 0 ≤ η) (hc : Fam.Close (physFam D) G' β T η) :
    ∃ Z : ℝ, 0 < Z ∧ Real.exp (-β * ‖h₀‖) ≤ Z ∧
      (Cw D ([] : List (FStep m P)) * thermal D β h₀).trace = (Z : ℂ) ∧
      (∀ l : List (FStep m P), corrF D β h₀ l = (Cw D l * thermal D β h₀).trace / (Z : ℂ)) ∧
      ∀ l : List (FStep m P), (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
        (l.map fun s => s.t).sum ≤ T →
        ‖auxValF G' β h₀ l - sgnF l * (Cw D l * thermal D β h₀).trace‖ ≤
            Z * (Real.exp (η * (4 * m * (P + 1) * (T + β)) ^ 2) - 1) ∧
          ‖sgnF l * (Cw D l * thermal D β h₀).trace‖ ≤ Z := by
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh _) hβ
  set p : ℝ := (heat (HW D h₀ fun _ => 1) β).trace.re with hp
  have hZpos : 0 < (Zb D β)⁻¹ * p := mul_pos (inv_pos.mpr hb) hPpos
  have e : ∀ l' : List (FStep m P), (Cw D l' * thermal D β h₀).trace =
      ((Zb D β : ℂ))⁻¹ * (Cw D l' * heat (HW D h₀ fun _ => 1) β).trace := by
    intro l'; rw [thermal, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have e0 : (Cw D ([] : List (FStep m P)) * thermal D β h₀).trace =
      (((Zb D β)⁻¹ * p : ℝ) : ℂ) := by
    rw [e, Cw_nil, Matrix.one_mul, him]; push_cast; rfl
  refine ⟨(Zb D β)⁻¹ * p, hZpos, partition_lower D hβ hh, e0, fun l => ?_, fun l hl hT => ⟨?_, ?_⟩⟩
  · rw [← e0, e, e, corrF, Cw_nil, Matrix.one_mul, mul_div_mul_left]
    exact inv_ne_zero (by exact_mod_cast hb.ne')
  · have h0 : 0 ≤ (l.map fun s => s.t).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
    have h1 := exchange (contourF D G' l h₀ H hβ) hZpos.le hη
      (sys_boundF_of_nonneg D G' H hh hβ l hl) (kb_contourF D G' hc hη hβ H l hT)
    rw [contourF_value, small_eq_auxF] at h1
    refine h1.trans ?_
    rw [Wt_contourF]
    have : (4 * m * (P + 1) * ((l.map fun s => s.t).sum + β)) ^ 2 ≤
        (4 * m * (P + 1) * (T + β)) ^ 2 := by gcongr
    gcongr
  · rw [← contourF_value D G' h₀ H hβ l]
    exact sys_boundF_of_nonneg D G' H hh hβ l hl _ (bare_sysWord _)

variable {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 ≤ β)
  (l : List (FStep m P)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T η : ℝ}
  (hT : (l.map fun s => s.t).sum ≤ T) (hη : 0 ≤ η) (hc : Fam.Close (physFam D) G' β T η)
  (hsmall : η * (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4)
include H hh hβ hl hT hη hc hsmall

/-- **`folds` for `β ≥ 0`**: if the damped modes `G'` reproduce the bath kernels up to `η`, the
    auxiliary correlator on `P + 1` folds equals the contour-ordered one up to `4 η W²`,
    `W = 4 m (P + 1) (T + β)`. -/
theorem folds_of_nonneg : auxValF G' β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrF G' β h₀ l - corrF D β h₀ l‖ ≤ 4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) := by
  have hs0 : 0 ≤ (l.map fun s => s.t).sum := List.sum_nonneg (by
    intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  obtain ⟨Z, hZ, -, e0, hcorr, main⟩ := aux_near_of_nonneg (P := P) G' D H hh hβ hη hc
  obtain ⟨a1, a2⟩ := main l hl hT
  obtain ⟨b1, -⟩ := main [] (by simp) (by simpa using hs0.trans hT)
  obtain ⟨k1, k2⟩ := ratio_stability (N := sgnF l * (Cw D l * thermal D β h₀).trace)
    (N_tilde := auxValF G' β h₀ l) (Z_tilde := auxValF G' β h₀ ([] : List (FStep m P))) hZ
    (by positivity : 0 ≤ η * (4 * m * (P + 1) * (T + β)) ^ 2) hsmall
    (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
      exact (div_le_one hZ).mpr a2)
    (by rw [div_le_iff₀ hZ, mul_comm (Real.exp _ - 1)]; exact a1)
    (by
      have h2 : sgnF ([] : List (FStep m P)) = 1 := rfl
      rw [e0, h2, one_mul] at b1
      rw [div_le_iff₀ hZ, mul_comm (Real.exp _ - 1)]
      exact b1)
  refine ⟨k1, ?_⟩
  have e1 : auxCorrF G' β h₀ l - corrF D β h₀ l = sgnF l * (auxValF G' β h₀ l /
      auxValF G' β h₀ ([] : List (FStep m P)) -
        sgnF l * (Cw D l * thermal D β h₀).trace / (Z : ℂ)) := by
    rw [auxCorrF, hcorr]
    exact sign_out (sgnF_sq l) _ _ _
  rw [e1, norm_mul, norm_sgnF, one_mul]
  exact k2

/-- `auxValF_bounds` for `β ≥ 0`: the denominator of the auxiliary correlator is not small, the
    numerator at most twice as large. -/
theorem auxValF_bounds_of_nonneg :
    Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValF G' β h₀ l‖ ≤ 2 * ‖auxValF G' β h₀ ([] : List (FStep m P))‖ := by
  have hs0 : 0 ≤ (l.map fun s => s.t).sum := List.sum_nonneg (by
    intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  obtain ⟨Z, hZ, c3, e0, -, main⟩ := aux_near_of_nonneg (P := P) G' D H hh hβ hη hc
  obtain ⟨a1, a2⟩ := main l hl hT
  obtain ⟨b1, -⟩ := main [] (by simp) (by simpa using hs0.trans hT)
  have hexp : Real.exp (η * (4 * m * (P + 1) * (T + β)) ^ 2) - 1 ≤ 1 / 3 := by
    have := exp_sub_one_le_four_thirds
      (by positivity : 0 ≤ η * (4 * m * (P + 1) * (T + β)) ^ 2) hsmall
    linarith
  have h3 := mul_le_mul_of_nonneg_left hexp hZ.le
  have h2 : sgnF ([] : List (FStep m P)) = 1 := rfl
  rw [e0, h2, one_mul] at b1
  have hZn : ‖(Z : ℂ)‖ = Z := by rw [Complex.norm_real, Real.norm_of_nonneg hZ.le]
  have c1 := norm_le_norm_add_norm_sub' (Z : ℂ) (auxValF G' β h₀ ([] : List (FStep m P)))
  rw [hZn, norm_sub_rev] at c1
  have c2 := norm_le_norm_add_norm_sub' (auxValF G' β h₀ l)
    (sgnF l * (Cw D l * thermal D β h₀).trace)
  exact ⟨by linarith, by linarith⟩

end discrete

/-! ## Continuous baths -/

section continuous
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {T ε ε' δ : ℝ} {q : List (ℂ × ℂ)} {h₀ : IOp m}

/-- `quad_discrete` for `β ≥ 0`. -/
lemma quad_discrete_of_nonneg {D : DiscreteModel m L} (hq : IsQuad Γ β T ε q)
    (hD : Approximates D Γ β T ε') (hβ : 0 ≤ β) (hε : 0 ≤ ε + ε')
    (h1 : 4 * ((ε + ε') * (4 * m * (P + 1) * (T + β)) ^ 2) ≤ 1) (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) {l : List (FStep m P)} (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1)
    (hT : (l.map fun s => s.t).sum ≤ T) :
    auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrF (ruleFam Γ q) β h₀ l - corrF D β h₀ l‖ ≤
        4 * ((ε + ε') * (4 * m * (P + 1) * (T + β)) ^ 2) :=
  folds_of_nonneg (ruleFam Γ q) D H hh hβ l hl hT hε (hq.close hD) (by linarith)

/-- `corrF_cauchy` for `β ≥ 0`: correlators of discrete baths that approximate `Γ` are close to each
    other. -/
lemma corrF_cauchy_of_nonneg (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hβ : 0 ≤ β) (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) {l : List (FStep m P)}
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) (hT : (l.map fun s => s.t).sum ≤ T) :
    ∀ κ > 0, ∃ z : ℂ, ∃ e > 0, ∀ (L : ℕ) (D : DiscreteModel m L), Approximates D Γ β T e →
      ‖corrF D β h₀ l - z‖ ≤ κ := by
  intro κ hκ
  obtain ⟨e, he, h⟩ := exists_err (4 * m * (P + 1) * (T + β)) (show 0 < min κ 1 / 2 by positivity)
  obtain ⟨L₀, D₀, hD₀⟩ := exists_discrete hi hp (β := β) (T := T) he
  refine ⟨auxCorrF (physFam D₀) β h₀ l, e, he, fun L D hD => ?_⟩
  have hc : Fam.Close (physFam D) (physFam D₀) β T (2 * e) := by
    intro α α' s u hs hsT hu huβ
    have a1 := hD α α' s u hs hsT hu huβ
    have a2 := hD₀ α α' s u hs hsT hu huβ
    calc _ = ‖((physFam D₀).K β α α' s u - KΓ Γ β s u α α') -
          ((physFam D).K β α α' s u - KΓ Γ β s u α α')‖ := by congr 1; ring
      _ ≤ e + e := norm_sub_le_of_le a2 a1
      _ = _ := by ring
  have h1 := min_le_left κ 1
  have h2 := min_le_right κ 1
  have := (folds_of_nonneg (physFam D₀) D H hh hβ l hl hT (by positivity) hc (by linarith)).2
  rw [norm_sub_rev] at this
  linarith

/-- **The correlator of the continuous bath exists**, for every positive integrable density and
    `β ≥ 0`, for constant steps. -/
theorem exists_corrF_of_nonneg (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hβ : 0 ≤ β) (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) {l : List (FStep m P)} (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1)
    (hT : (l.map fun s => s.t).sum ≤ T) : ∃ c, IsCorrF Γ β T h₀ l c := by
  obtain ⟨c, hc⟩ := exists_limit hi hp (β := β) (T := T) (fun L D x => x = corrF D β h₀ l)
    (fun L D => ⟨_, rfl⟩) (fun κ hκ => by
      obtain ⟨z, e, he, h⟩ := corrF_cauchy_of_nonneg hi hp hβ H hh hl hT κ hκ
      exact ⟨z, e, he, by rintro L D hD _ rfl; exact h L D hD⟩)
  exact ⟨c, fun κ hκ => by
    obtain ⟨e, he, h⟩ := hc κ hκ; exact ⟨e, he, fun L D hD => h L D hD _ rfl⟩⟩

variable {ℓ : ℝ} {l : List (FLeg m P)}

/-- **The driven correlator of the continuous bath exists** for every positive integrable density
    and `β ≥ 0`. -/
theorem exists_corrD_of_nonneg (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hβ : 0 ≤ β) (hT : 0 ≤ T) (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) : ∃ c, IsDrivenCorrF Γ β T h₀ l c := by
  obtain ⟨c, hc⟩ := exists_limit hi hp (β := β) (T := T)
    (fun L D x => ∃ U, Props D l U ∧ x = corrD D β h₀ l U)
    (fun L D => by obtain ⟨U, hU⟩ := exists_props D hℓ hl; exact ⟨_, U, hU, rfl⟩) (fun κ hκ => by
      have hb := bΓ_nonneg Γ
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2) / (κ / 2))
      have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
      have hNne : N ≠ 0 := by rintro rfl; simp at hN0
      obtain ⟨r1, r2⟩ := refine_okF hNne l hl
      obtain ⟨z, e, he, h⟩ := corrF_cauchy_of_nonneg hi hp hβ H hh r1 (r2.trans_le hlT) (κ / 2)
        (by positivity)
      refine ⟨z, min 1 e, lt_min one_pos he, ?_⟩
      rintro L D hD _ ⟨U, hU, rfl⟩
      have a1 := corrD_sub_le D hβ hℓ (v_le_bΓ hi hβ hT hD (min_le_left _ _)) hNne hh hl hlT hU
      have a2 := h L D (hD.mono (min_le_right _ _))
      have a3 : 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) ≤ κ / 2 := by
        rw [div_lt_iff₀ (by positivity)] at hN
        rw [mul_div_assoc', div_le_iff₀ hN0]; linarith
      linarith [norm_sub_le_norm_sub_add_norm_sub (corrD D β h₀ l U)
        (corrF D β h₀ (l.flatMap (FLeg.refine N))) z])
  exact ⟨c, fun κ hκ => by
    obtain ⟨e, he, h⟩ := hc κ hκ
    exact ⟨e, he, fun L D hD U hU => h L D hD _ ⟨U, hU, rfl⟩⟩⟩

/-- **Error bound for any quadrature rule, with drives, `β ≥ 0`.** If the rule reproduces the
    kernels of a positive integrable density up to `ε`, the auxiliary correlator with `N` constant
    steps for each leg equals the one of the continuous bath up to
    `4 ε W² + 4 (P + 1) ℓ (1 + b) T²/N`, `W = 4 m (P + 1) (T + β)`, `b = bΓ Γ`. -/
theorem quad_driven_of_nonneg (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hβ : 0 ≤ β) (hT : 0 ≤ T) (hq : IsQuad Γ β T ε q)
    (hε : 0 ≤ ε) (h1 : 4 * (ε * (4 * m * (P + 1) * (T + β)) ^ 2) < 1) (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) {c : ℂ} (hc : IsDrivenCorrF Γ β T h₀ l c) :
    auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧ ∀ N : ℕ, N ≠ 0 →
      ‖auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤
        4 * (ε * (4 * m * (P + 1) * (T + β)) ^ 2) +
          4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) := by
  have key : ∀ (N : ℕ), N ≠ 0 → ∀ κ > 0,
      auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤
        4 * (ε * (4 * m * (P + 1) * (T + β)) ^ 2) +
          4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) + κ := by
    intro N hN κ hκ
    set W : ℝ := 4 * m * (P + 1) * (T + β)
    obtain ⟨r1, r2⟩ := refine_okF hN l hl
    obtain ⟨e, he, h⟩ := exists_err W (show 0 < min (κ / 2) (1 - 4 * (ε * W ^ 2)) from
      lt_min (by positivity) (by linarith))
    obtain ⟨e', he', h'⟩ := hc (κ / 2) (by positivity)
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T)
      (lt_min he (lt_min he' one_pos))
    obtain ⟨U, hU⟩ := exists_props D hℓ hl
    have b1 := h.trans (min_le_left _ _)
    have b2 := h.trans (min_le_right _ _)
    have hD' := hD.mono (min_le_right _ _)
    obtain ⟨a1, a2⟩ := quad_discrete_of_nonneg (P := P) hq (hD.mono (min_le_left _ _)) hβ
      (by positivity) (by linarith) H hh r1 (r2.trans_le hlT)
    have a3 := h' L D (hD'.mono (min_le_left _ _)) U hU
    have a4 := corrD_sub_le D hβ hℓ (v_le_bΓ hi hβ hT hD' (min_le_right _ _)) hN hh hl hlT hU
    rw [norm_sub_rev] at a4
    refine ⟨a1, ?_⟩
    have t1 := norm_sub_le_norm_sub_add_norm_sub
      (auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)))
      (corrF D β h₀ (l.flatMap (FLeg.refine N))) c
    have t2 := norm_sub_le_norm_sub_add_norm_sub (corrF D β h₀ (l.flatMap (FLeg.refine N)))
      (corrD D β h₀ l U) c
    linarith
  exact ⟨(key 1 one_ne_zero 1 one_pos).1, fun N hN =>
    le_of_forall_pos_le_add fun κ hκ => (key N hN κ hκ).2⟩

/-- `driven_of_rule` for `β ≥ 0`: the correlator from a rule with error `δ/(16 W²)`. -/
lemma driven_of_rule_of_nonneg {K : ℝ} (hK : 8 * (1 + bΓ Γ) ≤ K)
    (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hβ : 0 ≤ β) (hT : 0 ≤ T)
    (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hW : 1 ≤ 4 * m * (P + 1) * (T + β))
    (hq : IsQuad Γ β T (δ / (16 * (4 * m * (P + 1) * (T + β)) ^ 2)) q)
    (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) :
    ∃ c, IsDrivenCorrF Γ β T h₀ l c ∧ auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ∀ N : ℕ, N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
        ‖auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤ δ := by
  obtain ⟨e1, -, e2⟩ := eps_ok hW hδ hδ2
  obtain ⟨c, hc⟩ := exists_corrD_of_nonneg hi hp hβ hT H hh hℓ hl hlT
  obtain ⟨a1, a2⟩ := quad_driven_of_nonneg hi hp hβ hT hq e1.le (e2.trans_lt (by linarith)) H hh hℓ
    hl hlT hc
  refine ⟨c, hc, a1, fun N hN hNK => (a2 N hN).trans ?_⟩
  have hN0 : (0 : ℝ) < N := by positivity
  have h1 : 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) ≤ δ / 2 := by
    rw [div_le_iff₀ hδ] at hNK
    rw [mul_div_assoc', div_le_iff₀ hN0]
    have h2 : 8 * (1 + bΓ Γ) * ((P + 1) * ℓ * T ^ 2) ≤ K * ((P + 1) * ℓ * T ^ 2) := by gcongr
    linarith
  rw [e2]; linarith

/-- What the cost theorems need from a rule with error `δ/(16 W²)`, for `β ≥ 0`: the correlator
    exists, the auxiliary one is within `δ` of it, and its denominator is not small. -/
lemma corr_of_rule_of_nonneg (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hW : 1 ≤ 4 * m * (P + 1) * (T + β))
    (hq : IsQuad Γ β T (δ / (16 * (4 * m * (P + 1) * (T + β)) ^ 2)) q)
    (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) {l : List (FStep m P)}
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) (hlT : (l.map fun s => s.t).sum ≤ T) :
    ∃ c, IsCorrF Γ β T h₀ l c ∧ ‖auxCorrF (ruleFam Γ q) β h₀ l - c‖ ≤ δ ∧
      Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValF (ruleFam Γ q) β h₀ l‖ ≤
        2 * ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P))‖ := by
  obtain ⟨e1, -, e2⟩ := eps_ok hW hδ hδ2
  set W : ℝ := 4 * m * (P + 1) * (T + β)
  set ε := δ / (16 * W ^ 2)
  obtain ⟨c, hc⟩ := exists_corrF_of_nonneg hi hp hβ H hh hl hlT
  refine ⟨c, hc, le_of_forall_pos_le_add fun κ hκ => ?_, ?_⟩
  · obtain ⟨e, he, h⟩ := hc κ hκ
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) (lt_min he e1)
    have hs : 4 * ((ε + ε) * W ^ 2) = δ / 2 := by linarith
    have a1 := (quad_discrete_of_nonneg (P := P) hq (hD.mono (min_le_right _ _)) hβ (by positivity)
      (by rw [hs]; linarith) H hh hl hlT).2
    rw [hs] at a1
    have a2 := h L D (hD.mono (min_le_left _ _))
    linarith [norm_sub_le_norm_sub_add_norm_sub (auxCorrF (ruleFam Γ q) β h₀ l) (corrF D β h₀ l) c]
  · obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) e1
    exact auxValF_bounds_of_nonneg (ruleFam Γ q) D H hh hβ l hl hlT (by positivity) (hq.close hD)
      (by linarith)

end continuous

/-! ## Infinite temperature -/

section zero
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {T : ℝ} {l : List (FLeg m P)}

/-- **At `β = 0` the contour has no imaginary leg and the state is the normalized trace**: the
    driven correlator of a discrete bath is the trace of the contour word over the dimension. -/
theorem corrD_zero (D : DiscreteModel m L) (h₀ : IOp m)
    (U : FLeg m P → Matrix (Occ m L) (Occ m L) ℂ) :
    corrD D 0 h₀ l U = (CwD U l).trace / Fintype.card (Occ m L) := by
  rw [corrD, Complex.ofReal_zero, heat_zero, Matrix.mul_one, trace_one]

/-- At `β = 0` the correlator of the continuous bath does not depend on `h₀`. -/
lemma IsDrivenCorrF.zero_congr {h₀ : IOp m} {c : ℂ} (h : IsDrivenCorrF Γ 0 T h₀ l c)
    (h₁ : IOp m) : IsDrivenCorrF Γ 0 T h₁ l c := by
  intro κ hκ
  obtain ⟨e, he, h⟩ := h κ hκ
  refine ⟨e, he, fun L D hD U hU => ?_⟩
  rw [corrD_zero, ← corrD_zero D h₀]
  exact h L D hD U hU

/-- The correlator does not depend on the time horizon `T` of the approximation. -/
lemma IsDrivenCorrF.mono {β T' : ℝ} {h₀ : IOp m} {c : ℂ} (h : IsDrivenCorrF Γ β T h₀ l c)
    (hT : T ≤ T') : IsDrivenCorrF Γ β T' h₀ l c := by
  intro κ hκ
  obtain ⟨e, he, h⟩ := h κ hκ
  exact ⟨e, he, fun L D hD => h L D fun α α' s u hs hsT => hD α α' s u hs (hsT.trans hT)⟩

end zero

end ImpurityComplexity.Folds
