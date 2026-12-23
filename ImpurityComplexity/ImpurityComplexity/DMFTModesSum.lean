import ImpurityComplexity.DMFTModesDef

/-!
# The kernel sum over slices as an integral

`word_stability` bounds the effect of auxiliary modes by the sum `Q` of the kernel over pairs of
slices. `cw_steps_eq` and `Q_steps_le` write this sum as Riemann sums, and `riemann_le` compares
Riemann sums with integrals. `mode_stability_Q`: any limiting bound on `Q` bounds the effect of the
modes.
-/

namespace ImpurityComplexity.ModeWords

set_option linter.unusedSectionVars false

open NormedSpace Filter Topology MeasureTheory

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Modes R κ}

/-- Absorption of the vector `x` by all couplings of a segment. -/
noncomputable def gS (s : Seg M) (x : κ → ℂ) : ℝ := ∑ c, ‖pair x (s.β c)‖

lemma gS_nonneg (s : Seg M) (x : κ → ℂ) : 0 ≤ gS s x := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma gS_list (s : Seg M) (x : κ → ℂ) :
    gS s x = ((List.finRange s.C).map fun c => ‖pair x (s.β c)‖).sum := by
  rw [gS, Fin.sum_univ_def]

lemma cw_siteD_eq (s : Seg M) {τ : ℝ} (hτ : 0 ≤ τ) (cs : List (Fin s.C))
    (w : List (Site M × Stat)) (x : κ → ℂ) :
    cw x (allLive (cs.map (siteD s τ)) ++ w) =
      τ * (cs.map fun c => ‖pair x (s.β c)‖).sum + cw x w := by
  induction cs with
  | nil => simp [allLive]
  | cons c cs ih =>
    have h1 : thr (siteD s τ c) x = x := by funext m; simp [thr, siteD]
    have h2 : ‖pair x (siteD s τ c).β‖ = τ * ‖pair x (s.β c)‖ := by
      have : pair x (siteD s τ c).β = τ * pair x (s.β c) := by
        have := pair_smul 1 (τ : ℂ) x (s.β c); simpa [siteD] using this
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ]
    have e : allLive ((c :: cs).map (siteD s τ)) ++ w =
        (siteD s τ c, .live) :: (allLive (cs.map (siteD s τ)) ++ w) := rfl
    rw [e, cw]
    simp only [ite_true, h1, h2, ih, List.map_cons, List.sum_cons]
    ring

/-- The sum over the slices of a segment. -/
lemma cw_steps_eq (s : Seg M) {τ : ℝ} (hτ : 0 ≤ τ) (w : List (Site M × Stat)) (k : ℕ) :
    ∀ x : κ → ℂ, cw x (allLive (steps s τ k) ++ w) =
      ∑ j ∈ Finset.range k, τ * gS s (flow s x ((j + 1) * τ)) + cw (flow s x (k * τ)) w := by
  induction k with
  | zero => intro x; simp [steps, allLive, flow_zero]
  | succ k ih =>
    intro x
    have h1 : thr (siteE s τ) x = flow s x τ := rfl
    have h2 : pair (flow s x τ) (siteE s τ).β = 0 := pair_zero _
    rw [steps, allLive_append, allLive_step, List.append_assoc, List.cons_append, cw]
    simp only [ite_true, h1, h2, norm_zero, zero_add]
    rw [cw_siteD_eq s hτ, ih, ← gS_list, Finset.sum_range_succ', flow_add]
    have e1 : ∀ j : ℕ, flow s (flow s x τ) (((j : ℝ) + 1) * τ) =
        flow s x ((((j + 1 : ℕ) : ℝ) + 1) * τ) := fun j => by
      rw [flow_add]; congr 1; push_cast; ring
    have e2 : τ + (k : ℝ) * τ = ((k + 1 : ℕ) : ℝ) * τ := by push_cast; ring
    simp only [e1, e2]
    rw [Nat.cast_zero, zero_add, one_mul]
    ring

/-- The sum over pairs of slices of a segment and of the rest. -/
lemma Q_steps_le (s : Seg M) {τ : ℝ} (hτ : 0 ≤ τ) (w : List (Site M × Stat)) {B : ℝ}
    (hB : ∀ c, gS s (s.α c) ≤ B) (k : ℕ) : Q (allLive (steps s τ k) ++ w) ≤
      ∑ i ∈ Finset.range k, τ * ∑ c, cw (s.α c) (allLive (steps s τ i) ++ w) +
        k * (τ * (τ * (s.C * B))) + Q w := by
  induction k with
  | zero => simp [steps, allLive]
  | succ k ih =>
    set T := allLive (steps s τ k) ++ w with hT
    have key : ∀ cs : List (Fin s.C), cs.Nodup → Q (allLive (cs.map (siteD s τ)) ++ T) ≤
        τ * (cs.map fun c => cw (s.α c) T).sum + cs.length * (τ * (τ * B)) + Q T := by
      intro cs
      induction cs with
      | nil => intro _; simp [allLive]
      | cons c cs ih2 =>
        intro hnd
        rw [List.nodup_cons] at hnd
        have e : allLive ((c :: cs).map (siteD s τ)) ++ T =
            (siteD s τ c, .live) :: (allLive (cs.map (siteD s τ)) ++ T) := rfl
        rw [e, Q]
        simp only [ite_true]
        have h1 : cw (siteD s τ c).α (allLive (cs.map (siteD s τ)) ++ T) ≤
            τ * (τ * B + cw (s.α c) T) := by
          show cw (((τ : ℝ) : ℂ) • s.α c) _ ≤ _
          rw [cw_smul, Complex.norm_real, Real.norm_of_nonneg hτ, cw_siteD_eq s hτ]
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hτ) le_rfl) hτ
          refine le_trans ?_ (hB c)
          rw [gS]
          rw [← List.sum_toFinset _ hnd.2]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _
        have h2 := ih2 hnd.2
        rw [List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith
    have e : allLive (steps s τ (k + 1)) ++ w = (siteE s τ, .live) ::
        (allLive ((List.finRange s.C).map (siteD s τ)) ++ T) := by
      rw [steps, allLive_append, allLive_step, List.append_assoc, List.cons_append]
    have h0 : cw (siteE s τ).α (allLive ((List.finRange s.C).map (siteD s τ)) ++ T) = 0 :=
      cw_zero _
    rw [e, Q]
    simp only [ite_true, h0, zero_add]
    have h3 := key _ (List.nodup_finRange s.C)
    rw [List.length_finRange, ← Fin.sum_univ_def] at h3
    rw [Finset.sum_range_succ]
    push_cast
    linarith

/-- Riemann sums with any points of the cells. -/
lemma riemann_le {f : ℝ → ℝ} (hf : Continuous f) {ε τ p : ℝ} (hτ : 0 ≤ τ) (x : ℕ → ℝ)
    (k : ℕ) (hx : ∀ j < k, ∀ y ∈ Set.Icc (p + j * τ) (p + (j + 1) * τ), f (x j) ≤ f y + ε) :
    ∑ j ∈ Finset.range k, τ * f (x j) ≤ (∫ y in p..p + k * τ, f y) + ε * (k * τ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih fun j hj => hx j (by omega)
    have hi := fun a b : ℝ => hf.intervalIntegrable (μ := volume) a b
    have h2 : p + (k : ℝ) * τ ≤ p + ((k + 1 : ℕ) : ℝ) * τ := by push_cast; linarith
    have h3 : τ * f (x k) ≤ (∫ y in p + k * τ..p + (k + 1 : ℕ) * τ, f y) + ε * τ := by
      have h4 : (∫ _y in p + k * τ..p + (k + 1 : ℕ) * τ, (f (x k) - ε)) ≤
          ∫ y in p + k * τ..p + (k + 1 : ℕ) * τ, f y := by
        refine intervalIntegral.integral_mono_on h2 intervalIntegrable_const (hi _ _) fun y hy => ?_
        have := hx k (Nat.lt_succ_self k) y (by push_cast at hy; exact hy)
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at h4
      have e : p + ((k + 1 : ℕ) : ℝ) * τ - (p + k * τ) = τ := by push_cast; ring
      rw [e] at h4
      linarith
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (hi p (p + k * τ))
      (hi _ _)]
    push_cast at h3 ⊢
    linarith

variable [NormOneClass R]

/-- **Stability under auxiliary modes in terms of the kernel sum.** If the sum of the kernel over
    pairs of slices is eventually at most `I + e` for every `e > 0`, the modes change `φ` by at most
    `Z (exp I - 1)`. -/
theorem mode_stability_Q (hφ : Continuous M.φ) (l : List (Seg M)) {Z I : ℝ} (hZ : 0 ≤ Z)
    (hsys : ∀ Y, SysWord l Y → ‖M.φ Y‖ ≤ Z)
    (hQ : ∀ e > 0, ∀ᶠ n : ℕ in atTop, Q (allLive (sites n l)) ≤ I + e) :
    ‖M.φ (full l) - M.φ (bareC l)‖ ≤ Z * (Real.exp I - 1) := by
  have key : ∀ e > 0, ‖M.φ (full l) - M.φ (bareC l)‖ ≤ Z * (Real.exp (I + e) - 1) := by
    intro e he
    have h1 := ((hφ.tendsto _).comp (tendsto_sites l)).sub_const (M.φ (bareC l))
    refine le_of_tendsto h1.norm ?_
    filter_upwards [eventually_ne_atTop 0, hQ e he] with n hn hQn
    have h2 := word_stability hZ (sites n l) (fun w hw hd => by
      rcases dead_sites hn l w hw hd with h0 | ⟨Y, z, h3, h4⟩
      · rw [h0, map_zero, norm_zero]; exact hZ
      · rw [h4, phi_mul_free hφ]; exact hsys Y h3) _ (allLive (sites n l))
      (by simp [allLive, Function.comp_def]) rfl
    obtain ⟨z, hz⟩ := wprod_kill_sites hn l
    rw [hz, phi_mul_free hφ] at h2
    refine h2.trans ?_
    gcongr
  have hc : Tendsto (fun e : ℝ => Z * (Real.exp (I + e) - 1)) (𝓝[>] 0)
      (𝓝 (Z * (Real.exp (I + 0) - 1))) := by
    have : Continuous fun e : ℝ => Z * (Real.exp (I + e) - 1) := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hc
  exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun e he => key e he)

end ImpurityComplexity.ModeWords
