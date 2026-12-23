import ImpurityComplexity.BathValue
import ImpurityComplexity.ContourStability

/-!
# A discrete bath can be replaced by a few damped modes

`one_fold`: if a family `G'` of modes with complex frequencies reproduces the bath kernels up to
`η`, the correlator of impurity and bath equals the correlator of the impurity with these modes up
to `4 η W²`, where `W = 4 m (T + β)`. The second correlator lives on a space of dimension
`4^m · 4^|J|`, whatever the number of bath levels.
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords DiscreteModel Thermofield
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

lemma bare_sysWord {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {κ : Type*}
    [Fintype κ] [DecidableEq κ] {M : Modes R κ} : ∀ l : List (Seg M), SysWord l (bareC l)
  | [] => .nil
  | s :: r => .cons (by have := ModeWords.Piece.prop (s := s) s.t_nonneg .nil; simpa using this)
      (bare_sysWord r)

variable {m L : ℕ} (D : DiscreteModel m L) {β : ℝ}
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- **The correlator of impurity and bath**: prepare the thermal state of `H(h₀)`, run the steps `l`
    (latest first), take the trace. -/
noncomputable def corr (β : ℝ) (h₀ : IOp m) (l : List (Step m)) : ℂ :=
  (state D l (heat (HW D h₀ fun _ => 1) β)).trace / (heat (HW D h₀ fun _ => 1) β).trace

/-- Unnormalized correlator of the impurity with the modes `G'`. -/
noncomputable def small (β : ℝ) (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) (hβ : 0 ≤ β)
    (l : List (Step m)) : ℂ :=
  (MS (setup D β) (Lex (J ⊕ J))).φ (full ((contour D G' l h₀ H hβ).map segS))

lemma act_smul (s : Step m) (k : ℂ) (Y : Matrix (Occ m L) (Occ m L) ℂ) :
    act s (k • Y) = k • act s Y := by
  unfold act; split_ifs <;> simp

lemma state_smul (l : List (Step m)) (k : ℂ) (Y : Matrix (Occ m L) (Occ m L) ℂ) :
    state D l (k • Y) = k • state D l Y := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have e : ∀ Y, state D (s :: l) Y = act s (exp ((-(Complex.I * s.t)) • HW D s.h s.lam) * state D l Y *
      exp ((Complex.I * s.t) • HW D s.h s.lam)) := fun _ => rfl
    rw [e, e, ih, Matrix.mul_smul, Matrix.smul_mul, act_smul]

theorem one_fold {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 < β)
    (l : List (Step m)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T η : ℝ}
    (hT : (l.map Step.t).sum ≤ T) (hη : 0 ≤ η) (hc : Fam.Close (physFam D) G' β T η)
    (hsmall : η * (4 * m * (T + β)) ^ 2 ≤ 1 / 4) :
    small D G' β h₀ H hβ.le [] ≠ 0 ∧
      ‖small D G' β h₀ H hβ.le l / small D G' β h₀ H hβ.le [] - corr D β h₀ l‖ ≤
        4 * (η * (4 * m * (T + β)) ^ 2) := by
  set W : ℝ := 4 * m * (T + β) with hW
  set P : ℝ := (heat (HW D h₀ fun _ => 1) β).trace.re with hP
  set Z : ℝ := (Zb D β)⁻¹ * P with hZ
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh _) hβ.le
  have hZpos : 0 < Z := mul_pos (inv_pos.mpr hb) hPpos
  have hT0 : 0 ≤ (l.map Step.t).sum := List.sum_nonneg (by
    intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  have main : ∀ l' : List (Step m), (∀ s ∈ l', s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
      (l'.map Step.t).sum ≤ T → 0 ≤ (l'.map Step.t).sum →
      ‖small D G' β h₀ H hβ.le l' - (state D l' (thermal D β h₀)).trace‖ ≤
        Z * (Real.exp (η * W ^ 2) - 1) := by
    intro l' hl' hT' h0
    have h1 := exchange (contour D G' l' h₀ H hβ.le) hZpos.le hη
      (sys_bound D G' H hh hβ l' hl') (kb_contour D G' hc hη hβ.le H l' hT')
    rw [contour_value] at h1
    refine h1.trans ?_
    rw [Wt_contour]
    have : (4 * m * ((l'.map Step.t).sum + β)) ^ 2 ≤ W ^ 2 := by
      rw [hW]; gcongr
    gcongr
  have e : ∀ l', (state D l' (thermal D β h₀)).trace =
      ((Zb D β : ℂ))⁻¹ * (state D l' (heat (HW D h₀ fun _ => 1) β)).trace := by
    intro l'; rw [thermal, state_smul, trace_smul, smul_eq_mul]
  have e0 : (state D [] (thermal D β h₀)).trace = (Z : ℂ) := by
    rw [e]; show _ * (heat (HW D h₀ fun _ => 1) β).trace = _
    rw [him, hZ]; push_cast; rfl
  have hcorr : corr D β h₀ l = (state D l (thermal D β h₀)).trace / (Z : ℂ) := by
    rw [← e0, e, e, corr]
    show _ = _ / (_ * (heat (HW D h₀ fun _ => 1) β).trace)
    rw [mul_div_mul_left]
    exact inv_ne_zero (by exact_mod_cast hb.ne')
  have hle : ‖(state D l (thermal D β h₀)).trace‖ ≤ Z := by
    rw [← contour_value D G' h₀ H hβ.le l]
    exact sys_bound D G' H hh hβ l hl _ (bare_sysWord _)
  rw [hcorr]
  refine ratio_stability hZpos (by positivity) hsmall ?_ ?_ ?_
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
    exact (div_le_one hZpos).mpr hle
  · rw [div_le_iff₀ hZpos, mul_comm]; exact main l hl hT hT0
  · rw [← e0, div_le_iff₀ hZpos, mul_comm]
    exact main [] (by simp) (by simpa using hT0.trans hT) (by simp)

end ImpurityComplexity.Exchange
