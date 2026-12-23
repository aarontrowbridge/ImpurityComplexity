import ImpurityComplexity.DMFTFullRuntimeFit
import ImpurityComplexity.DMFTLoopIter
import ImpurityComplexity.DMFTRuntime

/-!
# The iteration with fitted modes

`loop_ok`: the exact iterates are hybridization functions of baths with densities `Γ r`, and in each
step the weights of the modes are fitted to values of `t² G` that are known up to
`τ + t² (τ + 4 m e)`, `e` the present error in `L¹(C × C)`. Then the weights stay admissible, so
that the solver may be called in every step, the errors stay below `2 s`, and after `R` steps the
Green's function of the exact iterate is within `3 δ/8` of that of the fixed point.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology Sectorial Ridge Exchange
open scoped Matrix.Norms.L2Operator

variable {M m : ℕ} {T β : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Admissible weights**: `∑ |w_k| (1 + |z_k|)^κ ≤ Q`, and the modes are in the ball
    `m ‖Δ‖₁ ≤ 1/4` of `L¹(C × C)` in which the solver works. -/
def AdmW (m : ℕ) (T β κ Q : ℝ) (z w : Fin M → ℂ) : Prop :=
  ∑ k, ‖w k‖ * nodeP κ z k ≤ Q ∧ m * NJ T β (modeJ z w β) ≤ 1 / 4

lemma norm_modeF_le (hβ : 0 ≤ β) {z : Fin M → ℂ} (hz : Low z) (w : Fin M → ℂ) (q : ℝ × ℝ) :
    ‖modeF T β z w q‖ ≤ 2 * ∑ k, ‖w k‖ := by
  have h1 := pU_mem_Icc (T := T) hβ q
  rw [norm_modeF_eq, modeJ, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((adm_kernel h1.1 h1.2 (pS_nonneg T β q)).bound _ (hz k).1
    (hz k).2) (norm_nonneg _)

/-- **The iteration with fitted modes.** Let `q = 4 m t² L_C² ≤ 1/4`, let `Γ 0, …, Γ R` be densities
    whose hybridization functions are the exact iterates, and let the grid, the regularization `mu`
    and the tolerance `τ` make the errors of a step at most `s`, `64 m s ≤ δ`. Then all weights
    `W r` are admissible, the modes are within `2 s` of the exact iterates in `L¹(C × C)`, and the
    Green's function of the last exact iterate is within `3 δ/8` of that of the fixed point. -/
theorem loop_ok {hT : 0 < T} {hβ : 0 ≤ β} {h₁ : IOp m} (hh₁ : h₁.IsHermitian)
    (hp₁ : parity (Fin m) * h₁ = h₁ * parity (Fin m)) (α₀ : Fin m) {z : Fin M → ℂ}
    {Λ : (Fin M → ℂ) → L1C (kel hT hβ)} (hΛ : ModeClass hT hβ z Λ) (hz : Low z) {κ h : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hh : 0 ≤ h) {p : ι → ℝ × ℝ} {v : ι → ℝ}
    (hp : ∀ j, Later T β (p j)) (hv : ∀ j, 0 ≤ v j) (hv1 : ∑ j, v j ≤ 1)
    (hg : GridBound T β h κ p v) {ε C mu τ t δ s Q : ℝ} (hε : 0 ≤ ε) (hm : 0 < mu) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1 / 4) (ht : t ^ 2 ≤ 1) (hq : 4 * m * t ^ 2 * (2 * T + β) ^ 2 ≤ 1 / 4)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : Real.sqrt M * ((ε + 1) / Real.sqrt mu + C) + τ * ∑ k, nodeP κ z k ≤ Q)
    (hQ0 : C + τ * ∑ k, nodeP κ z k ≤ Q)
    (hs : (2 * T + β) ^ 2 *
      (2 * τ + 2 * ε + Real.sqrt mu * C + 2 * M * τ + 8 * (Q + C) * h ^ κ) ≤ s)
    (hsδ : 64 * m * s ≤ δ) {R : ℕ} (hR1 : 1 ≤ R)
    (hR : ⌈Real.log (1 / (δ / 8)) / Real.log (1 / (4 * m * t ^ 2 * (2 * T + β) ^ 2))⌉₊ ≤ R)
    {Γ : ℕ → ℂ → ℂ} (hΓ : ∀ r ≤ R, Pos (Γ r)) (hi : ∀ r ≤ R, Integrable fun x : ℝ => Γ r x)
    (hrep : ∀ r ≤ R, ∃ w₀, Reproduces β ε z w₀ (Γ r) ∧ ∑ k, ‖w₀ k‖ * nodeP κ z k ≤ C)
    (hΓ0 : m * ‖bathL hT hβ (Γ 0)‖ ≤ 1 / 8)
    (hΓs : ∀ r < R, ∀ q, densF T β (Γ (r + 1)) (q.1.1, q.2.1) =
      (t : ℂ) ^ 2 * (eqG hT hβ h₁ hh₁ hp₁ α₀ (bathL hT hβ (Γ r))).1 q)
    {w₀ : Fin M → ℂ} (hw₀ : Reproduces β ε z w₀ (Γ 0)) (hw₀C : ∑ k, ‖w₀ k‖ * nodeP κ z k ≤ C)
    {W : ℕ → Fin M → ℂ} {Y : ℕ → ι → ℂ} (hW0 : ∀ k, ‖W 0 k - (Real.pi : ℂ)⁻¹ * w₀ k‖ ≤ τ)
    (hY : ∀ r < R, AdmW m T β κ Q z (W r) → m * ‖Λ (W r) - bathL hT hβ (Γ r)‖ ≤ 1 / 8 →
      ∀ j, ‖Y r j - densF T β (Γ (r + 1)) (p j)‖ ≤
        τ + t ^ 2 * (τ + 4 * m * ‖Λ (W r) - bathL hT hβ (Γ r)‖))
    (hW : ∀ r < R, ∀ k, ‖W (r + 1) k - fit (gridA T β z p) v (nodeP κ z) mu (Y r) k‖ ≤ τ)
    {Δs : L1C (kel hT hβ)} (hball : m * ‖Δs‖ ≤ 1 / 8)
    (hfix : t ^ 2 • inc (kel hT hβ) (eqG hT hβ h₁ hh₁ hp₁ α₀ Δs) = Δs) :
    (∀ r ≤ R, AdmW m T β κ Q z (W r) ∧ ‖Λ (W r) - bathL hT hβ (Γ r)‖ ≤ 2 * s) ∧
      ‖eqG hT hβ h₁ hh₁ hp₁ α₀ (bathL hT hβ (Γ R)) - eqG hT hβ h₁ hh₁ hp₁ α₀ Δs‖ ≤ 3 * δ / 8 := by
  have hm0 : 0 < m := Fin.pos α₀
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hP0 : ∀ k, 0 < nodeP κ z k := nodeP_pos κ z
  have hPs : 0 ≤ ∑ k, nodeP κ z k := Finset.sum_nonneg fun k _ => (hP0 k).le
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun k _ =>
    mul_nonneg (norm_nonneg _) (hP0 k).le).trans hw₀C
  have hτP : 0 ≤ τ * ∑ k, nodeP κ z k := by positivity
  have hQn : 0 ≤ Q := by linarith
  have hhκ : 0 ≤ h ^ κ := by positivity
  have hsm : 0 ≤ Real.sqrt mu * C := by positivity
  set L := 2 * T + β with hL
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hms : 64 * (m * s) ≤ 1 := by linarith
  let S₀ : Imp hT hβ m := fockSys (kel hT hβ) h₁ hh₁ hp₁
  let hs' : S₀.Nil := fockSys_nil (kel hT hβ) h₁ hh₁ hp₁
  set G := eqG hT hβ h₁ hh₁ hp₁ α₀ with hGd
  set D : ℕ → L1C (kel hT hβ) := fun r => bathL hT hβ (Γ r) with hDd
  have hDs : ∀ r < R, D (r + 1) = t ^ 2 • inc (kel hT hβ) (G (D r)) := fun r hr =>
    bathL_of_values hT hβ (hΓ _ hr) (hi _ hr) (hΓs r hr)
  -- the exact iterates stay in the ball
  have hmem := (dmft_driven_fixed (Drive.static S₀) hs' α₀ (t := t) (hq.trans (by norm_num))).1
  have hDb : ∀ r ≤ R, m * ‖D r‖ ≤ 1 / 8 := by
    intro r
    induction r with
    | zero => intro _; exact hΓ0
    | succ r ih => intro hr; rw [hDs r (by omega)]; exact hmem _ (ih (by omega))
  -- one step
  have hstep : ∀ r < R, AdmW m T β κ Q z (W r) → ‖Λ (W r) - D r‖ ≤ 2 * s →
      ∑ k, ‖W (r + 1) k‖ * nodeP κ z k ≤ Q ∧
        ‖Λ (W (r + 1)) - D (r + 1)‖ ≤ 4 * m * t ^ 2 * L ^ 2 * ‖Λ (W r) - D r‖ + s := by
    intro r hr hA he
    set e := ‖Λ (W r) - D r‖ with hed
    have he0 : 0 ≤ e := norm_nonneg _
    have hme : m * e ≤ 2 * (m * s) := by nlinarith
    have hE1 : τ + t ^ 2 * (τ + 4 * m * e) ≤ 1 := by
      have h1 : 0 ≤ τ + 4 * m * e := by positivity
      have h2 : t ^ 2 * (τ + 4 * m * e) ≤ τ + 4 * m * e := mul_le_of_le_one_left h1 ht
      linarith
    obtain ⟨w₁, hr1, hr2⟩ := hrep (r + 1) hr
    have h1 := fit_step hΛ hz hκ hκ1 hp hv hv1 hg hε (E := τ + t ^ 2 * (τ + 4 * m * e))
      (by positivity) hm hτ (hΓ _ hr) (hi _ hr) hr1 hr2 (hY r hr hA (by linarith)) (hW r hr)
    have h2 : Real.sqrt M * ((ε + (τ + t ^ 2 * (τ + 4 * m * e))) / Real.sqrt mu + C) +
        τ * ∑ k, nodeP κ z k ≤ Q := le_trans (by gcongr) hQ
    refine ⟨h1.1.trans h2, h1.2.trans ?_⟩
    calc _ ≤ L ^ 2 * (τ + t ^ 2 * (τ + 4 * m * e) + 2 * ε + Real.sqrt mu * C + 2 * M * τ +
          8 * (Q + C) * h ^ κ) := by gcongr
      _ = 4 * m * t ^ 2 * L ^ 2 * e + L ^ 2 * (τ + t ^ 2 * τ + 2 * ε + Real.sqrt mu * C +
          2 * M * τ + 8 * (Q + C) * h ^ κ) := by ring
      _ ≤ 4 * m * t ^ 2 * L ^ 2 * e + L ^ 2 * (2 * τ + 2 * ε + Real.sqrt mu * C +
          2 * M * τ + 8 * (Q + C) * h ^ κ) := by
          have : t ^ 2 * τ ≤ τ := mul_le_of_le_one_left hτ ht
          gcongr
          linarith
      _ ≤ _ := by linarith
  -- in the ball
  have hin : ∀ r ≤ R, ‖Λ (W r) - D r‖ ≤ 2 * s → m * NJ T β (modeJ z (W r) β) ≤ 1 / 4 := by
    intro r hr he
    rw [← hΛ.norm_eq]
    have h2 := norm_add_le (Λ (W r) - D r) (D r)
    rw [sub_add_cancel] at h2
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left he _)) hm'.le
    have h4 := hDb r hr
    nlinarith
  -- the start
  have he0 : ‖Λ (W 0) - D 0‖ ≤ s := by
    refine (norm_sub_bathL_le hT hβ (hΓ 0 (by omega)) (hi 0 (by omega)) (hΛ.ker_eq (W 0))
      (ε := 2 * M * τ + ε) fun q => ?_).trans (le_trans ?_ hs)
    · set w : Fin M → ℂ := fun k => (Real.pi : ℂ)⁻¹ * w₀ k with hw
      have h1 := modeF_add T β z (W 0 - w) w q
      rw [sub_add_cancel] at h1
      rw [h1, add_sub_assoc]
      refine (norm_add_le _ _).trans (add_le_add ?_ (modeF_sub_densF_le hβ (hΓ 0 (by omega)) hw₀ q))
      refine (norm_modeF_le hβ hz _ q).trans ?_
      have h2 : ∑ k, ‖(W 0 - w) k‖ ≤ ∑ _k : Fin M, τ := Finset.sum_le_sum fun k _ => hW0 k
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      linarith
    · have h1 : 0 ≤ 8 * (Q + C) * h ^ κ := by positivity
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
      linarith
  have hmass0 : ∑ k, ‖W 0 k‖ * nodeP κ z k ≤ Q := by
    refine le_trans ?_ hQ0
    have hpi : ‖(Real.pi : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have h1 : ∀ k, ‖W 0 k‖ * nodeP κ z k ≤ ‖w₀ k‖ * nodeP κ z k + τ * nodeP κ z k := fun k => by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hP0 k).le
      have h2 := norm_le_norm_add_norm_sub' (W 0 k) ((Real.pi : ℂ)⁻¹ * w₀ k)
      have h3 : ‖(Real.pi : ℂ)⁻¹ * w₀ k‖ ≤ ‖w₀ k‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hpi
      linarith [hW0 k]
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  -- all steps
  have hall : ∀ r ≤ R, AdmW m T β κ Q z (W r) ∧ ‖Λ (W r) - D r‖ ≤ 2 * s := by
    intro r
    induction r with
    | zero =>
      intro hr
      have h1 : ‖Λ (W 0) - D 0‖ ≤ 2 * s := by linarith
      exact ⟨⟨hmass0, hin 0 hr h1⟩, h1⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := hstep r (by omega) h1 h2
      have h5 : ‖Λ (W (r + 1)) - D (r + 1)‖ ≤ 2 * s := by
        have := mul_le_mul_of_nonneg_right hq (norm_nonneg (Λ (W r) - D r))
        linarith
      exact ⟨⟨h3, hin _ hr h5⟩, h5⟩
  refine ⟨hall, ?_⟩
  have hfin := full_iteration_driven (Drive.static S₀) hs' α₀ (t := t) (δ := δ / 2) (η := 0)
    (s := s) (s' := s) hq (by linarith) (by linarith) hball hfix hR1
    (by rw [show δ / 2 / 4 = δ / 8 by ring]; exact hR) (Δ := D) (Δt := fun r => Λ (W r))
    (bathL_mem_baths hT hβ (hΓ 0 (by omega)) (hi 0 (by omega)) m) hΓ0 hDs (by simp) (by linarith)
    he0 fun r hr _ _ _ => by
      obtain ⟨h1, h2⟩ := hall r hr.le
      refine (hstep r hr h1 h2).2.trans ?_
      have h3 : 0 ≤ 4 * m * t ^ 2 * L ^ 2 * ‖Λ (W r) - D r‖ := by positivity
      rw [zero_add, show 2 * L ^ 2 * t ^ 2 * (4 * m * ‖Λ (W r) - D r‖) =
        2 * (4 * m * t ^ 2 * L ^ 2 * ‖Λ (W r) - D r‖) by ring]
      linarith
  have h1 := (hfin.1 R le_rfl).2.2.2.2
  have h2 := hfin.2
  have h3 := norm_sub_le_norm_sub_add_norm_sub (G (D R)) (G (Λ (W R))) (G Δs)
  rw [norm_sub_rev (G (D R)) (G (Λ (W R)))] at h3
  have h1' : ‖G (Λ (W R)) - G (D R)‖ ≤ 8 * m * s := h1
  have h2' : ‖G (Λ (W R)) - G Δs‖ ≤ δ / 2 / 2 := h2
  linarith

end

end ImpurityComplexity.Hyb
