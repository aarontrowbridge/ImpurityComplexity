import ImpurityComplexity.DMFTFullSpectral
import ImpurityComplexity.DMFTFullKeldysh

/-!
# Theorem 6: self-consistent iteration in `L¹(C × C)`

The self-consistency map `Δ ↦ t² G[Δ]` acts on `L¹(C × C)` with the double-integral norm, and `G` is
the impurity functional in continuous time. `ImpFun.finite_iterations` and `ImpFun.fixed_point`,
`ImpFun.converges` are parts (a) and (b) for an impurity functional with coupling constant `c`.
`dmft_iterations` is part (a) for an impurity with a constant Hamiltonian: the exact iteration
starts at any limit of discrete baths, in particular at a continuous bath
(`dmft_iterations_spec`), and the approximate one at any element of `L¹(C × C)`. `dmft_fixed_L1` and
`dmft_converges_L1` are part (b).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology

variable {Cl : Closed}

namespace ImpFun

variable (F : ImpFun Cl)

/-- **Part (a) for an impurity functional.** `B` is a set of dominated kernels, such as the kernels
    of discrete baths, that the self-consistency map sends into itself. If the exact iteration
    starts at a limit of `B`, all its iterates are limits of `B`, and under the guard the errors in
    the contour norm obey the bound of the theorem. -/
theorem finite_iterations {B : Set (L1C Cl)} (hB : ∀ Δ ∈ B, F.Dominated (ker Cl Δ)) {t η : ℝ}
    (hstep : ∀ Δ ∈ B, dmftMap (inc Cl) t F.green Δ ∈ B) {R : ℕ}
    {Δ Δt : ℕ → L1C Cl} {Gt : ℕ → BM (CT Cl)} (h0 : Δ 0 ∈ closure B)
    (hΔ : ∀ r < R, Δ (r + 1) = t ^ 2 • inc Cl (F.green (Δ r)))
    (hGt : ∀ r < R, ‖Gt r - F.green (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • inc Cl (Gt r))
    (hguard : F.c * max ‖Δt 0 - Δ 0‖
      (dmftError F.c t (arcLen Cl) ‖Δt 0 - Δ 0‖ η (R - 1)) ≤ 1 / 4) :
    (∀ r ≤ R, Δ r ∈ closure B) ∧
      (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ dmftError F.c t (arcLen Cl) ‖Δt 0 - Δ 0‖ η r) ∧
      (F.c * ‖Δt R - Δ R‖ ≤ 1 / 4 →
        ‖F.green (Δt R) - F.green (Δ R)‖ ≤ 4 * F.c * ‖Δt R - Δ R‖) := by
  have hc := F.c_pos
  have hcl : ∀ Δ ∈ closure B, F.Dominated (ker Cl Δ) := fun Δ h =>
    closure_minimal (fun Δ h => hB Δ h) F.isClosed_dominated h
  have hP : ∀ r ≤ R, Δ r ∈ closure B := by
    intro r
    induction r with
    | zero => intro _; exact h0
    | succ r ih =>
      intro hr
      rw [hΔ r (by omega)]
      exact dmftMap_closure (norm_inc_le Cl) hc.le (g := 1 / 4) (by norm_num)
        (fun Δ h Δ' hε => F.green_stability (hB Δ h) Δ' hε) hstep _ (ih (by omega))
  refine ⟨hP, ?_⟩
  refine dmft_error_propagation_guard (norm_inc_le Cl) hc.le (g := 1 / 4) (Phys := (· ∈ closure B))
    (fun Δ h Δ' hε => F.green_stability (hcl Δ h) Δ' hε) hP hΔ hGt hΔt ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le).trans hguard
  · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le).trans hguard

lemma green_ball' (Δ Δ' : L1C Cl) (h : F.c * ‖Δ‖ ≤ 1 / 8) (h' : F.c * ‖Δ'‖ ≤ 1 / 8) :
    ‖F.green Δ - F.green Δ'‖ ≤ 4 * F.c * ‖Δ - Δ'‖ := F.green_ball Δ Δ' h h'

/-- **Part (b), fixed point, for an impurity functional.** If `q = 4 c t² L_C² ≤ 1/3`, the map
    `Δ ↦ t² G[Δ]` sends the closed ball `c ‖Δ‖₁ ≤ 1/8` of `L¹(C × C)` into itself, is a
    `q`-contraction there, and has exactly one fixed point in it. -/
theorem fixed_point {t : ℝ} (hq : 4 * F.c * t ^ 2 * arcLen Cl ^ 2 ≤ 1 / 3) :
    (∀ Δ : L1C Cl, F.c * ‖Δ‖ ≤ 1 / 8 → F.c * ‖t ^ 2 • inc Cl (F.green Δ)‖ ≤ 1 / 8) ∧
      (∀ Δ Δ' : L1C Cl, F.c * ‖Δ‖ ≤ 1 / 8 → F.c * ‖Δ'‖ ≤ 1 / 8 →
        ‖t ^ 2 • inc Cl (F.green Δ) - t ^ 2 • inc Cl (F.green Δ')‖ ≤
          4 * F.c * t ^ 2 * arcLen Cl ^ 2 * ‖Δ - Δ'‖) ∧
      ∃! Δ : L1C Cl, F.c * ‖Δ‖ ≤ 1 / 8 ∧ t ^ 2 • inc Cl (F.green Δ) = Δ := by
  obtain ⟨h1, h2⟩ := dmft_contraction (norm_inc_le Cl) F.c_pos F.green_ball' F.norm_green_zero_le hq
  exact ⟨h1, h2, dmft_fixed_point (norm_inc_le Cl) F.c_pos F.green_ball' F.norm_green_zero_le hq⟩

/-- **Part (b), approximate iteration, for an impurity functional.** Let `q = 4 c t² L_C² ≤ 1/4`,
    and iterate from `0` with a solver of error `η ≤ min (1/2) ((1 - q) δ / (8 c t² L_C²))`. All
    iterates stay in the ball, and after `R = ⌈log (1/δ) / log (1/q)⌉` steps the Green's function is
    within `δ` of the one at the fixed point. -/
theorem converges {t δ η : ℝ} (hq : 4 * F.c * t ^ 2 * arcLen Cl ^ 2 ≤ 1 / 4) (hδ : 0 < δ)
    (hη : η ≤ 1 / 2)
    (hη' : 8 * F.c * t ^ 2 * arcLen Cl ^ 2 * η ≤ (1 - 4 * F.c * t ^ 2 * arcLen Cl ^ 2) * δ)
    {Δs : L1C Cl} (hs : F.c * ‖Δs‖ ≤ 1 / 8) (hfix : t ^ 2 • inc Cl (F.green Δs) = Δs) {R : ℕ}
    (hR : R = ⌈Real.log (1 / δ) / Real.log (1 / (4 * F.c * t ^ 2 * arcLen Cl ^ 2))⌉₊)
    {Δt : ℕ → L1C Cl} {Gt : ℕ → BM (CT Cl)} (h0 : Δt 0 = 0)
    (hGt : ∀ r < R, ‖Gt r - F.green (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • inc Cl (Gt r)) :
    (∀ r ≤ R, F.c * ‖Δt r‖ ≤ 1 / 8) ∧ ‖F.green (Δt R) - F.green Δs‖ ≤ δ := by
  have hc := F.c_pos
  have hq0 : 0 ≤ 4 * F.c * t ^ 2 * arcLen Cl ^ 2 := by positivity
  rcases hq0.eq_or_lt with h | h
  · -- a vanishing hopping or a contour of length zero: the map is zero
    have htL : t ^ 2 * arcLen Cl ^ 2 = 0 := by
      have h' : 4 * F.c * (t ^ 2 * arcLen Cl ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left (by positivity)
    have hz : ∀ f : BM (CT Cl), t ^ 2 • inc Cl f = 0 := fun f => by
      refine norm_le_zero_iff.mp ?_
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
      calc t ^ 2 * ‖inc Cl f‖ ≤ t ^ 2 * (arcLen Cl ^ 2 * ‖f‖) :=
            mul_le_mul_of_nonneg_left (norm_inc_le Cl f) (sq_nonneg t)
        _ = 0 := by rw [← mul_assoc, htL, zero_mul]
    have hall : ∀ r ≤ R, Δt r = 0 := by
      rintro (_ | r) hr
      · exact h0
      · rw [hΔt r (by omega), hz]
    refine ⟨fun r hr => by rw [hall r hr]; simp, ?_⟩
    rw [hall R le_rfl, ← hfix, hz, sub_self, norm_zero]
    exact hδ.le
  · have h8 : 0 < 8 * F.c * t ^ 2 * arcLen Cl ^ 2 := by linarith
    have hη2 : η ≤ min (1 / 2) ((1 - dmftRate F.c t (arcLen Cl)) * δ /
        (8 * F.c * t ^ 2 * arcLen Cl ^ 2)) := by
      refine le_min hη ?_
      rw [le_div_iff₀ h8, mul_comm]
      exact hη'
    exact ⟨(dmft_approx_fixed_point (norm_inc_le Cl) hc F.green_ball' F.norm_green_zero_le hq hδ.le
      hη2 hs hfix h0 hGt hΔt).1, dmft_converges (norm_inc_le Cl) hc F.green_ball'
      F.norm_green_zero_le h hq hδ hη2 hs hfix hR.ge h0 hGt hΔt⟩

end ImpFun

/-! ### The impurity with a constant Hamiltonian -/

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Theorem 6(a) in continuous time.** `Cl` is a closed contour of length `L_C = arcLen Cl`, `I`
    an impurity with a constant Hamiltonian, `G = (hybFun Cl I).green` its Green's function as a
    functional of any `Δ ∈ L¹(C × C)`, `‖·‖` on `L1C Cl` the double contour integral and on
    `BM (CT Cl)` the supremum over all pairs of contour points. The exact iteration
    `Δ (r + 1) = t² G[Δ r]` starts at a limit in `L¹(C × C)` of hybridization functions of discrete
    baths, `Δt 0` is arbitrary, and `Δt (r + 1) = t² Gt r` with a solver error at most `η`. With
    `q = 4 t² L_C²`, if `max e₀ (q^(R-1) e₀ + t² L_C² η ∑_{j<R-1} q^j) ≤ 1/4` then
    `e_r ≤ q^r e₀ + t² L_C² η ∑_{j<r} q^j` for `r ≤ R`, and the Green's functions after `R` steps
    differ by at most `4 e_R` if `e_R ≤ 1/4`. Every exact iterate after the first step is a limit of
    baths of total weight `t²`. -/
theorem dmft_iterations (Cl : Closed) (I : ImpurityData n) {t η : ℝ} {R : ℕ}
    {Δ Δt : ℕ → L1C Cl} {Gt : ℕ → BM (CT Cl)} (h0 : Δ 0 ∈ closure (⋃ W, bathL1 Cl W))
    (hΔ : ∀ r < R, Δ (r + 1) = t ^ 2 • inc Cl ((hybFun Cl I).green (Δ r)))
    (hGt : ∀ r < R, ‖Gt r - (hybFun Cl I).green (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • inc Cl (Gt r))
    (hguard : max ‖Δt 0 - Δ 0‖ ((4 * t ^ 2 * arcLen Cl ^ 2) ^ (R - 1) * ‖Δt 0 - Δ 0‖ +
      t ^ 2 * arcLen Cl ^ 2 * η * ∑ j ∈ Finset.range (R - 1), (4 * t ^ 2 * arcLen Cl ^ 2) ^ j) ≤
        1 / 4) :
    (∀ r < R, Δ (r + 1) ∈ closure (bathL1 Cl (t ^ 2))) ∧
      (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ (4 * t ^ 2 * arcLen Cl ^ 2) ^ r * ‖Δt 0 - Δ 0‖ +
        t ^ 2 * arcLen Cl ^ 2 * η * ∑ j ∈ Finset.range r, (4 * t ^ 2 * arcLen Cl ^ 2) ^ j) ∧
      (‖Δt R - Δ R‖ ≤ 1 / 4 →
        ‖(hybFun Cl I).green (Δt R) - (hybFun Cl I).green (Δ R)‖ ≤ 4 * ‖Δt R - Δ R‖) := by
  have hB : ∀ Δ ∈ ⋃ W, bathL1 Cl W, (hybFun Cl I).Dominated (ker Cl Δ) := fun Δ h => by
    obtain ⟨W, hW⟩ := Set.mem_iUnion.mp h
    exact dominated_bath I hW
  have hstep : ∀ Δ ∈ ⋃ W, bathL1 Cl W,
      dmftMap (inc Cl) t (hybFun Cl I).green Δ ∈ bathL1 Cl (t ^ 2) := fun Δ h => by
    obtain ⟨W, hW⟩ := Set.mem_iUnion.mp h
    exact dmft_step_bath I t hW
  have hc : (hybFun Cl I).c = 1 := rfl
  have he : ∀ e₀ r, dmftError (hybFun Cl I).c t (arcLen Cl) e₀ η r =
      (4 * t ^ 2 * arcLen Cl ^ 2) ^ r * e₀ +
        t ^ 2 * arcLen Cl ^ 2 * η * ∑ j ∈ Finset.range r, (4 * t ^ 2 * arcLen Cl ^ 2) ^ j := by
    intro e₀ r
    simp only [dmftError, dmftRate, hc, mul_one]
  have h := (hybFun Cl I).finite_iterations hB
    (fun Δ h => Set.mem_iUnion.mpr ⟨_, hstep Δ h⟩) h0 hΔ hGt hΔt
    (by rw [he, hc, one_mul]; exact hguard)
  simp only [he] at h
  simp only [hc, one_mul, mul_one] at h
  refine ⟨fun r hr => ?_, h.2⟩
  rw [hΔ r hr]
  -- the image of a limit of baths is a limit of baths of weight `t²`
  have hc0 : (0 : ℝ) ≤ (hybFun Cl I).c := zero_le_one
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hq : 0 ≤ dmftRate (hybFun Cl I).c t (arcLen Cl) := dmftRate_nonneg hc0
  obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.mp (h.1 r hr.le) (min (1 / 4)
    (ε / (dmftRate (hybFun Cl I).c t (arcLen Cl) + 1)))
    (lt_min (by norm_num) (div_pos hε (by linarith)))
  refine ⟨_, hstep b hb, ?_⟩
  rw [dist_eq_norm] at hd ⊢
  have h1 : (hybFun Cl I).c * ‖Δ r - b‖ ≤ 1 / 4 := by
    rw [hc, one_mul]; exact hd.le.trans (min_le_left _ _)
  calc _ ≤ dmftRate (hybFun Cl I).c t (arcLen Cl) * ‖Δ r - b‖ :=
        dmft_lipschitz (norm_inc_le Cl) ((hybFun Cl I).green_stability (hB b hb) _ h1)
    _ ≤ dmftRate (hybFun Cl I).c t (arcLen Cl) *
          (ε / (dmftRate (hybFun Cl I).c t (arcLen Cl) + 1)) :=
        mul_le_mul_of_nonneg_left (hd.le.trans (min_le_right _ _)) hq
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

/-- **Theorem 6(a) from a continuous bath.** `dmft_iterations` for the exact iteration that starts
    at the hybridization function of a bath with any finite spectral measure `γ` on energies,
    discrete, continuous or mixed. -/
theorem dmft_iterations_spec (Cl : Closed) (I : ImpurityData n) (γ : Measure ℝ) [IsFiniteMeasure γ]
    {t η : ℝ} {R : ℕ} {Δ Δt : ℕ → L1C Cl} {Gt : ℕ → BM (CT Cl)} (h0 : Δ 0 = specL1 Cl γ)
    (hΔ : ∀ r < R, Δ (r + 1) = t ^ 2 • inc Cl ((hybFun Cl I).green (Δ r)))
    (hGt : ∀ r < R, ‖Gt r - (hybFun Cl I).green (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • inc Cl (Gt r))
    (hguard : max ‖Δt 0 - Δ 0‖ ((4 * t ^ 2 * arcLen Cl ^ 2) ^ (R - 1) * ‖Δt 0 - Δ 0‖ +
      t ^ 2 * arcLen Cl ^ 2 * η * ∑ j ∈ Finset.range (R - 1), (4 * t ^ 2 * arcLen Cl ^ 2) ^ j) ≤
        1 / 4) :
    (∀ r < R, Δ (r + 1) ∈ closure (bathL1 Cl (t ^ 2))) ∧
      (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ (4 * t ^ 2 * arcLen Cl ^ 2) ^ r * ‖Δt 0 - Δ 0‖ +
        t ^ 2 * arcLen Cl ^ 2 * η * ∑ j ∈ Finset.range r, (4 * t ^ 2 * arcLen Cl ^ 2) ^ j) ∧
      (‖Δt R - Δ R‖ ≤ 1 / 4 →
        ‖(hybFun Cl I).green (Δt R) - (hybFun Cl I).green (Δ R)‖ ≤ 4 * ‖Δt R - Δ R‖) := by
  refine dmft_iterations Cl I ?_ hΔ hGt hΔt hguard
  rw [h0]
  exact closure_mono (Set.subset_iUnion _ _) (spec_mem_closure Cl γ)

/-- **Theorem 6(b), the fixed point.** If `q = 4 t² L_C² ≤ 1/3`, the map `Δ ↦ t² G[Δ]` sends the
    closed ball `‖Δ‖₁ ≤ 1/8` of `L¹(C × C)` into itself, is a `q`-contraction on it, and has exactly
    one fixed point in it. The elements of the ball need not belong to baths. -/
theorem dmft_fixed_L1 (Cl : Closed) (I : ImpurityData n) {t : ℝ}
    (hq : 4 * t ^ 2 * arcLen Cl ^ 2 ≤ 1 / 3) :
    (∀ Δ : L1C Cl, ‖Δ‖ ≤ 1 / 8 → ‖t ^ 2 • inc Cl ((hybFun Cl I).green Δ)‖ ≤ 1 / 8) ∧
      (∀ Δ Δ' : L1C Cl, ‖Δ‖ ≤ 1 / 8 → ‖Δ'‖ ≤ 1 / 8 →
        ‖t ^ 2 • inc Cl ((hybFun Cl I).green Δ) - t ^ 2 • inc Cl ((hybFun Cl I).green Δ')‖ ≤
          4 * t ^ 2 * arcLen Cl ^ 2 * ‖Δ - Δ'‖) ∧
      ∃! Δ : L1C Cl, ‖Δ‖ ≤ 1 / 8 ∧ t ^ 2 • inc Cl ((hybFun Cl I).green Δ) = Δ := by
  have hc : (hybFun Cl I).c = 1 := rfl
  have h := (hybFun Cl I).fixed_point (t := t) (by rw [hc, mul_one]; exact hq)
  simpa only [hc, one_mul, mul_one] using h

/-- **Theorem 6(b), convergence.** Let `q = 4 t² L_C² ≤ 1/4` and let `Δs` be the fixed point in the
    ball. Iterate from the atomic limit `Δt 0 = 0` with a solver whose error is at most `1/2` and at
    most `(1 - q) δ / (8 t² L_C²)`, for `R = ⌈log (1/δ) / log (1/q)⌉` steps. Then all iterates stay
    in the ball and `‖G[Δt R] - G[Δs]‖_∞ ≤ δ`. -/
theorem dmft_converges_L1 (Cl : Closed) (I : ImpurityData n) {t δ η : ℝ}
    (hq : 4 * t ^ 2 * arcLen Cl ^ 2 ≤ 1 / 4) (hδ : 0 < δ) (hη : η ≤ 1 / 2)
    (hη' : 8 * t ^ 2 * arcLen Cl ^ 2 * η ≤ (1 - 4 * t ^ 2 * arcLen Cl ^ 2) * δ)
    {Δs : L1C Cl} (hs : ‖Δs‖ ≤ 1 / 8) (hfix : t ^ 2 • inc Cl ((hybFun Cl I).green Δs) = Δs)
    {R : ℕ} (hR : R = ⌈Real.log (1 / δ) / Real.log (1 / (4 * t ^ 2 * arcLen Cl ^ 2))⌉₊)
    {Δt : ℕ → L1C Cl} {Gt : ℕ → BM (CT Cl)} (h0 : Δt 0 = 0)
    (hGt : ∀ r < R, ‖Gt r - (hybFun Cl I).green (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • inc Cl (Gt r)) :
    (∀ r ≤ R, ‖Δt r‖ ≤ 1 / 8) ∧
      ‖(hybFun Cl I).green (Δt R) - (hybFun Cl I).green Δs‖ ≤ δ := by
  have hc : (hybFun Cl I).c = 1 := rfl
  have h := (hybFun Cl I).converges (t := t) (δ := δ) (η := η) (Δs := Δs) (R := R) (Δt := Δt)
    (Gt := Gt) (by simpa only [hc, mul_one] using hq) hδ hη
    (by simpa only [hc, mul_one] using hη') (by rw [hc, one_mul]; exact hs) hfix
    (by simpa only [hc, mul_one] using hR) h0 hGt hΔt
  simpa only [hc, one_mul] using h

end

end ImpurityComplexity.Hyb
