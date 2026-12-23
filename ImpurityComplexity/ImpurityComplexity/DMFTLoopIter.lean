import ImpurityComplexity.DMFTFullDriven

/-!
# The DMFT iteration with a refitted bath in every step

`error_recursion`: if the error of a step is at most `2 q` times the old error plus `s`, with
`q ≤ 1/4`, all errors stay below `2 s`. `full_iteration` is the iteration in which the kernel of the
next step is known only through such a bound, because it is fitted to computed values of the Green's
function, for a functional on a normed space; `full_iteration_driven` is the case of a driven
impurity with `m` spin-orbitals, in the form of `dmft_driven_converges`. The iteration starts at the
kernel of any bath in the ball `m ‖Δ‖₁ ≤ 1/8`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

/-- **The error recursion.** `e_{r+1} ≤ 2 q e_r + s` with `q ≤ 1/4` and `e_0 ≤ s` give `e_r ≤ 2 s`.
    The bound of a step may use that the bound `2 s` holds before it. -/
theorem error_recursion {e : ℕ → ℝ} {q s : ℝ} {R : ℕ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) (hs : 0 ≤ s)
    (h0 : e 0 ≤ s) (h : ∀ r < R, e r ≤ 2 * s → e (r + 1) ≤ 2 * q * e r + s) :
    ∀ r ≤ R, e r ≤ 2 * s := by
  intro r
  induction r with
  | zero => intro _; linarith
  | succ r ih =>
    intro hr
    have h1 := ih (by omega)
    have h2 := h r (by omega) h1
    have h3 : 2 * q * e r ≤ 2 * q * (2 * s) := mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith

section Iteration

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {J : F →ₗ[ℝ] E} {t c L : ℝ} {G : E → F}

/-- **The iteration with a fit in every step.** `G` is Lipschitz with constant `4 c` on the ball
    `c ‖Δ‖ ≤ 1/8` and `‖G 0‖ ≤ 1`; `‖J g‖ ≤ L² ‖g‖`; `q = 4 c t² L² ≤ 1/4`; `Δs` is a fixed point of
    `Δ ↦ t² J (G Δ)` in the ball. The exact iterates `D r` start anywhere in the ball, and `G` is
    stable around each of them: this is the bound for kernels of baths. The approximate iterates
    `Dt r` start within `s` of `D 0`, and a step from an iterate with error at most `2 s` has the
    error `2 L² t² (η + 4 c ‖Dt r - D r‖) + s'`: the first term is twice the error of the computed
    values of `t² G` in the norm of `E`, which is what a least-squares fit can lose. If
    `2 L² t² η + s' ≤ s` and `32 c s ≤ δ ≤ 1`, then after `R ≥ log (4/δ) / log (1/q)` steps,
    `R ≥ 1`, `G (Dt R)` is within `δ/2` of `G Δs`. -/
theorem full_iteration (hJ : ∀ g, ‖J g‖ ≤ L ^ 2 * ‖g‖) (hc : 0 < c)
    (hG : ∀ Δ Δ', c * ‖Δ‖ ≤ 1 / 8 → c * ‖Δ'‖ ≤ 1 / 8 → ‖G Δ - G Δ'‖ ≤ 4 * c * ‖Δ - Δ'‖)
    (hG0 : ‖G 0‖ ≤ 1) (hq : 4 * c * t ^ 2 * L ^ 2 ≤ 1 / 4) {δ η s s' : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {Δs : E} (hball : c * ‖Δs‖ ≤ 1 / 8) (hfix : t ^ 2 • J (G Δs) = Δs) {R : ℕ} (hR1 : 1 ≤ R)
    (hR : ⌈Real.log (1 / (δ / 4)) / Real.log (1 / (4 * c * t ^ 2 * L ^ 2))⌉₊ ≤ R)
    {D Dt : ℕ → E} (hD0 : c * ‖D 0‖ ≤ 1 / 8) (hD : ∀ r < R, D (r + 1) = t ^ 2 • J (G (D r)))
    (hstab : ∀ r ≤ R, ∀ Δ', c * ‖Δ' - D r‖ ≤ 1 / 4 → ‖G Δ' - G (D r)‖ ≤ 4 * c * ‖Δ' - D r‖)
    (hs : 2 * L ^ 2 * t ^ 2 * η + s' ≤ s) (hsδ : 32 * c * s ≤ δ) (h0 : ‖Dt 0 - D 0‖ ≤ s)
    (hstep : ∀ r < R, c * ‖Dt r‖ ≤ 1 / 4 → ‖Dt r - D r‖ ≤ 2 * s → ‖G (Dt r) - G (D r)‖ ≤
      4 * c * ‖Dt r - D r‖ → ‖Dt (r + 1) - D (r + 1)‖ ≤
        2 * L ^ 2 * t ^ 2 * (η + 4 * c * ‖Dt r - D r‖) + s') :
    (∀ r ≤ R, c * ‖D r‖ ≤ 1 / 8 ∧ ‖Dt r - D r‖ ≤ 2 * s ∧ c * ‖Dt r‖ ≤ 1 / 4 ∧
      ‖G (Dt r) - G (D r)‖ ≤ 8 * c * s) ∧ ‖G (Dt R) - G Δs‖ ≤ δ / 2 := by
  have hrate : dmftRate c t L = 4 * c * t ^ 2 * L ^ 2 := rfl
  set q := 4 * c * t ^ 2 * L ^ 2 with hqd
  have hq0 : 0 ≤ q := by positivity
  have hs0 : 0 ≤ s := (norm_nonneg _).trans h0
  have hq3 : dmftRate c t L ≤ 1 / 3 := by rw [hrate]; linarith
  obtain ⟨hmem, hlip⟩ := dmft_contraction hJ hc hG hG0 hq3
  -- the exact iteration
  have hex : ∀ r ≤ R, c * ‖D r‖ ≤ 1 / 8 ∧ ‖D r - Δs‖ ≤ q ^ r * ‖D 0 - Δs‖ := by
    intro r
    induction r with
    | zero => intro _; exact ⟨hD0, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [hD r (by omega)]
      refine ⟨hmem _ h1, ?_⟩
      have h3 := hlip _ _ h1 hball
      rw [show dmftMap J t G Δs = Δs from hfix, hrate] at h3
      calc _ ≤ q * ‖D r - Δs‖ := h3
        _ ≤ q * (q ^ r * ‖D 0 - Δs‖) := mul_le_mul_of_nonneg_left h2 hq0
        _ = _ := by rw [pow_succ']; ring
  have hsmall : ∀ r ≤ R, ‖Dt r - D r‖ ≤ 2 * s → c * ‖Dt r - D r‖ ≤ 1 / 16 := fun r _ h => by
    have := mul_le_mul_of_nonneg_left h hc.le
    nlinarith
  have hst : ∀ r ≤ R, ‖Dt r - D r‖ ≤ 2 * s → c * ‖Dt r‖ ≤ 1 / 4 ∧
      ‖G (Dt r) - G (D r)‖ ≤ 4 * c * ‖Dt r - D r‖ := fun r hr h => by
    have h1 := hsmall r hr h
    refine ⟨?_, hstab r hr _ (by linarith)⟩
    have h2 := norm_add_le (Dt r - D r) (D r)
    rw [sub_add_cancel] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    have h4 := (hex r hr).1
    rw [mul_add] at h3
    linarith
  -- the error stays below `2 s`
  have herr : ∀ r ≤ R, ‖Dt r - D r‖ ≤ 2 * s := by
    refine error_recursion hq0 hq hs0 h0 fun r hr h => ?_
    obtain ⟨h1, h2⟩ := hst r hr.le h
    refine (hstep r hr h1 h h2).trans ?_
    have : 2 * L ^ 2 * t ^ 2 * (η + 4 * c * ‖Dt r - D r‖) =
        2 * L ^ 2 * t ^ 2 * η + 2 * q * ‖Dt r - D r‖ := by rw [hqd]; ring
    linarith
  have hGr : ∀ r ≤ R, ‖G (Dt r) - G (D r)‖ ≤ 8 * c * s := fun r hr => by
    have h1 := (hst r hr (herr r hr)).2
    have h2 := mul_le_mul_of_nonneg_left (herr r hr) (show 0 ≤ 4 * c by linarith)
    linarith
  refine ⟨fun r hr => ⟨(hex r hr).1, herr r hr, (hst r hr (herr r hr)).1, hGr r hr⟩, ?_⟩
  have hqR : q ^ R ≤ δ / 4 := by
    rcases hq0.eq_or_lt with h | h
    · rw [← h, zero_pow (by omega)]; linarith
    · exact pow_le_of_log_ratio h (by linarith) (by linarith) hR
  obtain ⟨h1, h2⟩ := hex R le_rfl
  have h3 := hG _ _ h1 hball
  have h4 : c * ‖D 0 - Δs‖ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left (norm_sub_le (D 0) Δs) hc.le
    rw [mul_add] at this
    linarith
  have h5 : 4 * c * ‖D R - Δs‖ ≤ q ^ R := by
    have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * c by linarith)
    have h7 := mul_le_mul_of_nonneg_left h4 (pow_nonneg hq0 R)
    calc _ ≤ 4 * c * (q ^ R * ‖D 0 - Δs‖) := h6
      _ = 4 * (q ^ R * (c * ‖D 0 - Δs‖)) := by ring
      _ ≤ _ := by linarith
  have h8 := norm_sub_le_norm_sub_add_norm_sub (G (Dt R)) (G (D R)) (G Δs)
  have h9 := hGr R le_rfl
  linarith

end Iteration

variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β} {m : ℕ} {S : Imp hT hβ m}

/-- **Theorem 6(b) with a fitted bath in every step, for a driven impurity.** Let
    `q = 4 m t² (2T + β)² ≤ 1/4` and let `Δs` be the fixed point in the ball `m ‖Δ‖₁ ≤ 1/8`. The
    exact iterates `D (r + 1) = t² G[D r]` start at the hybridization function of a bath in the
    ball. The approximate iterates `Dt` start within `s` of it, and a step from an iterate with
    error at most `2 s` has an error of at most `2 (2T + β)² t² (η + 4 m ‖Dt r - D r‖₁) + s'`. If
    `2 (2T + β)² t² η + s' ≤ s` and `32 m s ≤ δ ≤ 1`, the exact iterates are kernels of baths in the
    ball, all errors are at most `2 s`, and after `R ≥ max (1, log (4/δ) / log (1/q))` steps
    `‖G[Dt R] - G[Δs]‖_∞ ≤ δ/2`. -/
theorem full_iteration_driven (D : Drive S) (hs : S.Nil) (α₀ : Fin m) {t δ η s s' : ℝ}
    (hq : 4 * m * t ^ 2 * (2 * T + β) ^ 2 ≤ 1 / 4) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {Δs : L1C (kel hT hβ)} (hball : m * ‖Δs‖ ≤ 1 / 8)
    (hfix : t ^ 2 • inc (kel hT hβ) ((D.drvFun hs α₀).green Δs) = Δs) {R : ℕ} (hR1 : 1 ≤ R)
    (hR : ⌈Real.log (1 / (δ / 4)) / Real.log (1 / (4 * m * t ^ 2 * (2 * T + β) ^ 2))⌉₊ ≤ R)
    {Δ Δt : ℕ → L1C (kel hT hβ)} (hΔ0 : Δ 0 ∈ Drive.baths hT hβ m) (hΔ1 : m * ‖Δ 0‖ ≤ 1 / 8)
    (hΔ : ∀ r < R, Δ (r + 1) = t ^ 2 • inc (kel hT hβ) ((D.drvFun hs α₀).green (Δ r)))
    (hss : 2 * (2 * T + β) ^ 2 * t ^ 2 * η + s' ≤ s) (hsδ : 32 * m * s ≤ δ)
    (h0 : ‖Δt 0 - Δ 0‖ ≤ s)
    (hstep : ∀ r < R, m * ‖Δt r‖ ≤ 1 / 4 → ‖Δt r - Δ r‖ ≤ 2 * s →
      ‖(D.drvFun hs α₀).green (Δt r) - (D.drvFun hs α₀).green (Δ r)‖ ≤ 4 * m * ‖Δt r - Δ r‖ →
      ‖Δt (r + 1) - Δ (r + 1)‖ ≤
        2 * (2 * T + β) ^ 2 * t ^ 2 * (η + 4 * m * ‖Δt r - Δ r‖) + s') :
    (∀ r ≤ R, Δ r ∈ Drive.baths hT hβ m ∧ m * ‖Δ r‖ ≤ 1 / 8 ∧ ‖Δt r - Δ r‖ ≤ 2 * s ∧
      m * ‖Δt r‖ ≤ 1 / 4 ∧
      ‖(D.drvFun hs α₀).green (Δt r) - (D.drvFun hs α₀).green (Δ r)‖ ≤ 8 * m * s) ∧
      ‖(D.drvFun hs α₀).green (Δt R) - (D.drvFun hs α₀).green Δs‖ ≤ δ / 2 := by
  have hc : (D.drvFun hs α₀).c = m := rfl
  have hB : ∀ r ≤ R, Δ r ∈ Drive.baths hT hβ m := by
    intro r
    induction r with
    | zero => intro _; exact hΔ0
    | succ r ih =>
      intro hr
      rw [hΔ r (by omega)]
      exact D.drv_step hs α₀ t (ih (by omega))
  have h := full_iteration (J := inc (kel hT hβ)) (L := 2 * T + β) (c := (m : ℝ))
    (G := (D.drvFun hs α₀).green) (D := Δ) (Dt := Δt)
    (fun g => by have := norm_inc_le (kel hT hβ) g; rwa [arcLen_kel] at this)
    (D.drvFun hs α₀).c_pos (D.drvFun hs α₀).green_ball' (D.drvFun hs α₀).norm_green_zero_le hq hδ
    hδ1 hball hfix hR1 hR hΔ1 hΔ
    (fun r hr Δ' h => (D.drvFun hs α₀).green_stability (D.drv_dominated hs α₀ (hB r hr)) Δ' h)
    hss hsδ h0 hstep
  exact ⟨fun r hr => ⟨hB r hr, h.1 r hr⟩, h.2⟩

end ImpurityComplexity.Hyb
