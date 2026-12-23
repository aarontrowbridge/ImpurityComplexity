import ImpurityComplexity.GroundClusterGap

/-!
# Theorem 2 for a gapped continuous model

`theorem_two_gap`: Theorem 2 with `HasGap`, a condition on `Γ` and the impurity alone
(`hasGap_iff`). The ground-state correlator exists, is unique, and is the limit over all discrete
baths. `hasGap_of_weak_coupling`: the condition holds for an impurity with a simple ground state
whose coupling to the bath is small against its gap and `Δ`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open ContinuousLinearMap Exchange DiscreteModel GappedHam Sectorial MeasureTheory ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {m : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- **The ground-state correlator of a continuous model with gap `g`**, as the limit over all
    discrete baths: for every `g' < min(g, Δ)` and every precision `κ` there is a width `w` such
    that every discrete bath close enough to `Γ` has a cluster `P₀` with gap `g'` and width `w`,
    and for each such cluster the correlator in the state `P₀ / tr P₀` is within `κ` of `c`. -/
def IsGroundLimit (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (Δ E : ℝ) (h : IOp m) (g : ℝ) (A B : IOp m)
    (t : ℝ) (c : ℂ) : Prop :=
  ∀ g', 0 < g' → g' < g → g' < Δ → ∀ κ > 0, ∃ w > 0, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L),
    D.Himp = h → Approx D Γ Δ E ε →
      (∃ (P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)) (e₀ : ℝ),
        IsCluster (op D.Ham) P₀ e₀ w g' ∧ P₀ ≠ 0) ∧
      ∀ (P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)) (e₀ : ℝ),
        IsCluster (op D.Ham) P₀ e₀ w g' → P₀ ≠ 0 →
          ‖corr D.Ham (imp A) (imp B) P₀ t - c‖ ≤ κ

/-- The ground-state correlator is unique. -/
theorem IsGroundLimit.unique (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ) (hE : Δ ≤ E) {h : IOp m} {g : ℝ}
    (hg : 0 < g) {A B : IOp m} {t : ℝ} {c c' : ℂ} (hc : IsGroundLimit Γ Δ E h g A B t c)
    (hc' : IsGroundLimit Γ Δ E h g A B t c') : c = c' := by
  have h3 : 0 < min g Δ := lt_min hg hΔ
  have h4 := min_le_left g Δ
  have h5 := min_le_right g Δ
  refine eq_of_forall_dist_le fun κ hκ => ?_
  obtain ⟨w, hw, ε, hε, H⟩ := hc (min g Δ / 2) (by linarith) (by linarith) (by linarith) (κ / 2)
    (by linarith)
  obtain ⟨w', hw', ε', hε', H'⟩ := hc' (min g Δ / 2) (by linarith) (by linarith) (by linarith)
    (κ / 2) (by linarith)
  obtain ⟨L, D, hD, hA⟩ := exists_approx hi hp h0 hΔ hE (lt_min hε hε') h
  have H1 := H L D hD (hA.mono (min_le_left _ _))
  have H2 := H' L D hD (hA.mono (min_le_right _ _))
  -- the narrower of the two clusters
  obtain ⟨P₀, e₀, hC, hC', hP⟩ : ∃ P₀ e₀, IsCluster (op D.Ham) P₀ e₀ w (min g Δ / 2) ∧
      IsCluster (op D.Ham) P₀ e₀ w' (min g Δ / 2) ∧ P₀ ≠ 0 := by
    rcases le_total w w' with h6 | h6
    · obtain ⟨P₀, e₀, hC, hP⟩ := H1.1
      exact ⟨P₀, e₀, hC, hC.mono h6 le_rfl, hP⟩
    · obtain ⟨P₀, e₀, hC, hP⟩ := H2.1
      exact ⟨P₀, e₀, hC.mono h6 le_rfl, hC, hP⟩
  rw [dist_eq_norm]
  calc ‖c - c'‖ = ‖(corr D.Ham (imp A) (imp B) P₀ t - c') -
        (corr D.Ham (imp A) (imp B) P₀ t - c)‖ := by congr 1; ring
    _ ≤ κ / 2 + κ / 2 := norm_sub_le_of_le (H2.2 P₀ e₀ hC' hP) (H1.2 P₀ e₀ hC hP)
    _ = κ := by ring

/-- With `g/2` in place of `g` the sizes grow by a constant factor in the exponents. -/
lemma half_gap_sizes {T g δ K : ℝ} (hd : Dom T g δ) (hK : 0 < K) :
    K * Real.log ((2 + T + 1 / (g / 2)) / δ) ≤ 4 * K * Real.log ((2 + T + 1 / g) / δ) ∧
      K * Real.log ((2 + T + 1 / (g / 2)) / δ) ^ 2 ≤
        4 * K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
      ((2 + T + 1 / (g / 2)) / δ) ^ K ≤ ((2 + T + 1 / g) / δ) ^ (4 * K) := by
  obtain ⟨hT, hg, hδ, hδ2⟩ := hd
  set X := (2 + T + 1 / g) / δ with hX
  set X' := (2 + T + 1 / (g / 2)) / δ with hX'
  have hX4 : 4 ≤ X := Dom.four_le (T := T) (g := g) ⟨hT, hg, hδ, hδ2⟩
  have hX'4 : 4 ≤ X' := Dom.four_le (T := T) (g := g / 2) ⟨hT, by positivity, hδ, hδ2⟩
  have hXX : X' ≤ X ^ (2 : ℝ) := by
    have h3 : X' ≤ 2 * X := by
      rw [hX', hX, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hδ.le
      have : 1 / (g / 2) = 2 * (1 / g) := by field_simp
      rw [this]; linarith
    rw [Real.rpow_two, sq]
    exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hl' : 0 ≤ Real.log X' := Real.log_nonneg (by linarith)
  have hlog : Real.log X' ≤ 2 * Real.log X := by
    have := Real.log_le_log (by linarith) hXX
    rwa [Real.log_rpow (by linarith)] at this
  refine ⟨by nlinarith, ?_, ?_⟩
  · have : Real.log X' ^ 2 ≤ (2 * Real.log X) ^ 2 := pow_le_pow_left₀ hl' hlog 2
    nlinarith
  · calc X' ^ K ≤ (X ^ (2 : ℝ)) ^ K := Real.rpow_le_rpow (by linarith) hXX hK.le
      _ = X ^ (2 * K) := by rw [← Real.rpow_mul (by linarith)]
      _ ≤ X ^ (4 * K) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- **Theorem 2 for a gapped continuous model.** Let `Γ ≥ 0` be sectorial and zero outside the
    band `Δ ≤ |ω| ≤ E`, `Δ > 0`. There is a constant `K` such that for all `T ≥ 0`, `g > 0`, `δ <
    1/2` and even impurity Hamiltonians `0 ≤ h ≤ Λ` for which the continuous model has a gap `g`
    (`HasGap`), with `X = (2 + T + 1/g)/δ`: there is one auxiliary model with the sizes of
    `theorem_two` that gives the ground-state correlators of the continuous model
    (`IsGroundLimit`, which exist and are unique) to error `δ`, for all `‖A‖, ‖B‖ ≤ 1` and `|t| ≤
    T`. The ground space may be degenerate, and its degeneracy may be lifted by every discrete
    bath. -/
theorem theorem_two_gap {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∀ (h : IOp m) (hh : HasPar (parity (Fin m)) h false), h.PosSemidef →
        ((Λ : ℂ) • 1 - h).PosSemidef → HasGap Γ Δ E h g →
        ∃ (n₀ M k : ℕ) (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (u : ℝ) (hu : 0 < u)
          (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (q : List (ℂ × ℂ))
          (σ : Matrix (Kept m M k) (Kept m M k) ℂ),
          (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
          (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
          (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
          u ≤ ((2 + T + 1 / g) / δ) ^ K ∧
          (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
            ((2 + T + 1 / g) / δ) ^ K ∧
          σ.PosSemidef ∧ σ.trace = 1 ∧
          ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ t : ℝ, |t| ≤ T →
            ∃ c : ℂ, IsGroundLimit Γ Δ E h g A B t c ∧
              (∀ c', IsGroundLimit Γ Δ E h g A B t c' → c' = c) ∧
              ‖c - auxGroundR Γ q E k U hu hU h hh (fill k σ) A B t‖ ≤ δ := by
  have hi := integrable_sectorial G
  obtain ⟨K, hK, H⟩ := theorem_two_cluster_limit G hp h0 hΔ hE hΛ
  refine ⟨4 * K, by positivity, fun T g δ hT hg hδ hδ2 h hh h1 h2 hgap => ?_⟩
  obtain ⟨n₀, M, k, U, u, hu, hU, q, σ, s1, s2, s3, s4, s5, s6, s7, s8, hc⟩ :=
    H T (g / 2) δ hT (by positivity) hδ hδ2 h hh h1 h2
  obtain ⟨hl1, hl2, hpow⟩ := half_gap_sizes ⟨hT, hg, hδ, hδ2⟩ hK
  refine ⟨n₀, M, k, U, u, hu, hU, q, σ, s1.trans hl1, s2, s3.trans hl1, s4.trans hl2, s5.trans hpow,
    s6.trans hpow, s7, s8, fun A B hA hB t ht => ?_⟩
  -- the correlator
  obtain ⟨c, hc1, hc2⟩ := hc A B hA hB t ht
  have hlim : IsGroundLimit Γ Δ E h g A B t c := by
    intro g' hg'0 hg' hg'Δ κ hκ
    set g₁ := min g' (g / 2) with hg₁
    have hg₁0 : 0 < g₁ := lt_min hg'0 (by positivity)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc'⟩ :=
      H T g₁ (1 / 4) hT hg₁0 (by norm_num) (by norm_num) h hh h1 h2
    obtain ⟨c', hc'1, -⟩ := hc' A B hA hB t ht
    obtain rfl : c' = c := IsClusterCorr.unique hgap (by linarith : g / 2 < g)
      (hc'1.mono (min_le_right _ _)) hc1
    obtain ⟨ε₁, hε₁, H₁⟩ := hc'1.mono (min_le_left _ _ : g₁ ≤ g') κ hκ
    obtain ⟨ε₂, hε₂, H₂⟩ := hgap.persists hi hp h0 hΔ hE hh h1 hg hg' hg'Δ hε₁
    exact ⟨ε₁, hε₁, min ε₁ ε₂, lt_min hε₁ hε₂, fun L D hD hA' =>
      ⟨H₂ L D hD (hA'.mono (min_le_right _ _)), fun P₀ e₀ hC hP =>
        H₁ _ ⟨L, D, P₀, e₀, hD, hA'.mono (min_le_left _ _), hC, hP, rfl⟩⟩⟩
  exact ⟨c, hlim, fun c' hc' => hc'.unique hi hp h0 hΔ hE hg hlim, hc2⟩

/-! ## Weak coupling -/

section weak
variable {L : ℕ} {D : DiscreteModel m L}

/-- The part of a state with the bath configuration `T`. -/
noncomputable def slice (x : EuclideanSpace ℂ (Occ m L)) (T : Finset (Fin L)) :
    EuclideanSpace ℂ (Finset (Fin m)) := WithLp.toLp 2 fun S => x (S, T)

lemma norm_sq_slice (x : EuclideanSpace ℂ (Occ m L)) : ‖x‖ ^ 2 = ∑ T, ‖slice x T‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun T _ => by rw [EuclideanSpace.norm_sq_eq]; rfl

lemma form_slice (X : IOp m) (x : EuclideanSpace ℂ (Occ m L)) :
    ⟪x, op (imp X) x⟫_ℂ = ∑ T, ⟪slice x T, op X (slice x T)⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun S _ => by rw [op_imp_apply]; rfl

/-- A simple ground state `χ₀` of the impurity bounds its energies from below. -/
lemma energy_ge_simple {h : IOp m} (hs : h.IsHermitian) {χ₀ : EuclideanSpace ℂ (Finset (Fin m))}
    (h1 : ‖χ₀‖ = 1) {l γ : ℝ} (hγ0 : 0 ≤ γ) (he : op h χ₀ = (l : ℂ) • χ₀)
    (hγ : ∀ χ, ⟪χ₀, χ⟫_ℂ = 0 → (l + γ) * ‖χ‖ ^ 2 ≤ (⟪χ, op h χ⟫_ℂ).re)
    (χ : EuclideanSpace ℂ (Finset (Fin m))) : l * ‖χ‖ ^ 2 ≤ (⟪χ, op h χ⟫_ℂ).re := by
  have hh : star (op h) = op h := by rw [op_star, hs.eq]
  set c := ⟪χ₀, χ⟫_ℂ with hc
  set y := χ - c • χ₀ with hy
  have h2 : ⟪χ₀, y⟫_ℂ = 0 := by
    rw [hy, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp [hc]
  have h2' : ⟪y, χ₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h2, map_zero]
  have h3 : ⟪χ₀, op h y⟫_ℂ = 0 := by rw [← proj_inner hh, he, inner_smul_left, h2, mul_zero]
  have e : χ = c • χ₀ + y := by rw [hy]; abel
  have h4 : ‖χ‖ ^ 2 = ‖c‖ ^ 2 + ‖y‖ ^ 2 := by
    have h5 := norm_add_sq (𝕜 := ℂ) (c • χ₀) y
    rw [inner_smul_left, h2, ← e, norm_smul, h1] at h5
    rw [h5]; simp
  have h6 : (⟪χ, op h χ⟫_ℂ).re = l * ‖c‖ ^ 2 + (⟪y, op h y⟫_ℂ).re := by
    rw [e, map_add, map_smul, he, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, h3, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, h2', inner_self_eq_norm_sq_to_K, h1]
    have h7 : (conj c * (c * ((l : ℂ) * ((1 : ℝ) : ℂ) ^ 2))).re = l * ‖c‖ ^ 2 := by
      have : conj c * (c * ((l : ℂ) * ((1 : ℝ) : ℂ) ^ 2)) = ((l * ‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [← mul_assoc, mul_comm (conj c), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [this, Complex.ofReal_re]
    simpa using h7
  rw [h6, h4]
  have h8 := hγ y h2
  nlinarith [sq_nonneg ‖y‖]

/-- **A gap for weak coupling.** Let the impurity `h ≥ 0` have a simple ground state `χ₀` with
    energy `l` and gap `γ ≤ Δ`. If `g + 2 ∑ α, √(∫ Γ_αα) ≤ γ`, the continuous model has the gap
    `g`. -/
theorem hasGap_of_weak_coupling (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {h : IOp m} (hs : h.PosSemidef) {χ₀ : EuclideanSpace ℂ (Finset (Fin m))}
    (h1 : ‖χ₀‖ = 1) {l γ g : ℝ} (he : op h χ₀ = (l : ℂ) • χ₀)
    (hγ : ∀ χ, ⟪χ₀, χ⟫_ℂ = 0 → (l + γ) * ‖χ‖ ^ 2 ≤ (⟪χ, op h χ⟫_ℂ).re) (hγΔ : γ ≤ Δ) (hg : 0 < g)
    (hv : g + 2 * ∑ α, √((∫ x : ℝ, Γ x) α α).re ≤ γ) : HasGap Γ Δ E h g := by
  intro g₀ hg₀ ε hε
  obtain ⟨g', hg', hgg'⟩ := exists_between (max_lt hg₀ hg)
  replace hg := (le_max_right g₀ 0).trans_lt hg'
  replace hv : 2 * ∑ α, √((∫ x : ℝ, Γ x) α α).re < γ - g' := by linarith
  suffices H : ∃ (L : ℕ) (D : DiscreteModel m L)
      (P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)) (e₀ : ℝ),
      D.Himp = h ∧ Approx D Γ Δ E ε ∧ IsCluster (op D.Ham) P₀ e₀ ε g' ∧ P₀ ≠ 0 by
    obtain ⟨L, D, P₀, e₀, k1, k2, k3, k4⟩ := H
    exact ⟨L, D, P₀, e₀, k1, k2,
      k3.mono le_rfl ((le_max_left _ _).trans hg'.le), k4⟩
  clear hg₀ hg' hgg'
  generalize g' = g at hg hv ⊢
  -- a close bath with a small coupling
  obtain ⟨ε₁, hε₁, hv₁⟩ : ∃ ε₁ > 0,
      2 * ∑ α, √(((∫ x : ℝ, Γ x) α α).re + ε₁) < γ - g := by
    have hc : Continuous fun y : ℝ => 2 * ∑ α, √(((∫ x : ℝ, Γ x) α α).re + y) := by fun_prop
    have h3 := (hc.tendsto 0).eventually_lt_const (u := γ - g) (by simpa using hv)
    obtain ⟨d, hd, h4⟩ := Metric.eventually_nhds_iff.mp h3
    exact ⟨d / 2, by positivity, h4 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)⟩
  obtain ⟨Λ, hΛ0, h2⟩ := exists_upper hs
  obtain ⟨L, D, hD, hA⟩ := exists_approx hi hp h0 hΔ hE (lt_min (lt_min hε hε₁) one_pos) h
  have hB : D.Bounds Δ E Λ (vΓ Γ) := bounds_of hA (min_le_right _ _) hΔ hE
    (by rw [hD]; exact hs) (by rw [hD]; exact h2)
  set v := D.v with hvdef
  have hv2 : 2 * v < γ - g := by
    have h3 := approx_v_le (hA.mono ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have hv0 : 0 ≤ v := (norm_nonneg _).trans D.norm_Hhyb_le
  have hγ0 : 0 ≤ γ := by linarith
  -- the Hamiltonian without the hybridization
  have hsplit : ∀ x, |(⟪x, op (HQ D) x⟫_ℂ).re - ((⟪x, op (imp D.Himp) x⟫_ℂ).re +
      (⟪x, op D.Eb x⟫_ℂ).re)| ≤ v * ‖x‖ ^ 2 := fun x => by
    have e : op (HQ D) x = op (imp D.Himp) x + op D.Eb x + op D.Hhyb x := by
      have : HQ D = imp D.Himp + D.Eb + D.Hhyb := by rw [HQ, Ham_eq, Vr_add, add_sub_cancel_right]
      rw [this, op_add_apply, op_add_apply]
    rw [e, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re, add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h3 := ((op D.Hhyb).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right D.norm_Hhyb_le (norm_nonneg x))
    nlinarith [norm_nonneg x]
  have hEb : ∀ x, (⟪x, op D.Eb x⟫_ℂ).re = ∑ T, D.en T * ‖slice x T‖ ^ 2 := fun x => by
    rw [Eb, form_diag, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]; rfl
  have hfree : ∀ x, ⟪χ₀, slice x ∅⟫_ℂ = 0 → (l + γ) * ‖x‖ ^ 2 ≤
      (⟪x, op (imp D.Himp) x⟫_ℂ).re + (⟪x, op D.Eb x⟫_ℂ).re := fun x hx => by
    rw [hEb, form_slice, Complex.re_sum, ← Finset.sum_add_distrib, norm_sq_slice, Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    rw [hD]
    rcases T.eq_empty_or_nonempty with rfl | hT
    · have : D.en ∅ = 0 := by simp [en]
      rw [this, zero_mul, add_zero]; exact hγ _ hx
    · have h3 := energy_ge_simple hs.1 h1 hγ0 he hγ (slice x T)
      have h4 : Δ ≤ D.en T := by
        obtain ⟨p, hp⟩ := hT
        exact (hB.gap p).trans (Finset.single_le_sum (f := fun p => |D.ε p|)
          (fun _ _ => abs_nonneg _) hp)
      have h5 : γ * ‖slice x T‖ ^ 2 ≤ D.en T * ‖slice x T‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hγΔ.trans h4) (sq_nonneg _)
      linarith
  -- a state of low energy
  set φ := withVac L χ₀ with hφ
  have hφs : ∀ T, slice φ T = if T = ∅ then χ₀ else 0 := fun T => by
    ext S
    show withVac L χ₀ (S, T) = _
    by_cases hT : T = ∅
    · simp [withVac, hT]
    · simp [withVac, hT]
  have hφ1 : ‖φ‖ = 1 := by rw [hφ, norm_withVac, h1]
  have hφe : (⟪φ, op (HQ D) φ⟫_ℂ).re ≤ l + v := by
    have h3 := (abs_le.mp (hsplit φ)).2
    have h4 : (⟪φ, op (imp D.Himp) φ⟫_ℂ).re = l := by
      rw [form_slice, Finset.sum_eq_single ∅]
      · rw [hφs, ite_eq_left rfl, hD, he, re_inner_smul_self, h1]; ring
      · intro T _ hT; rw [hφs, ite_eq_right hT, map_zero, inner_zero_right]
      · simp
    have h5 : (⟪φ, op D.Eb φ⟫_ℂ).re = 0 := by
      rw [hEb]
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [hφs]; split_ifs with hT
      · subst hT; simp [en]
      · simp
    rw [h4, h5, hφ1] at h3; linarith
  -- the energies of the full Hamiltonian
  have hH : star (op (HQ D)) = op (HQ D) := by rw [op_star, (HQ_herm hB).eq]
  obtain ⟨b, e, hb⟩ := exists_eigenbasis hH
  have hne : Nonempty (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Occ m L)))) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := norm_sq_eq b φ
    rw [hφ1, Finset.univ_eq_empty, Finset.sum_empty] at this
    norm_num at this
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min e
  have hlow : e i₀ ≤ l + v := by
    refine le_trans ?_ hφe
    rw [form_eq b hH hb]
    calc e i₀ = e i₀ * ‖φ‖ ^ 2 := by rw [hφ1]; ring
      _ = ∑ i, e i₀ * ‖⟪b i, φ⟫_ℂ‖ ^ 2 := by rw [norm_sq_eq b, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi₀ i) (sq_nonneg _)
  have hup : ∀ i, i ≠ i₀ → l + γ - v ≤ e i := by
    intro i hi
    -- a combination of the two eigenvectors orthogonal to `φ`
    obtain ⟨c₁, c₂, hc, hort⟩ : ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        c₁ * ⟪χ₀, slice (b i₀) ∅⟫_ℂ + c₂ * ⟪χ₀, slice (b i) ∅⟫_ℂ = 0 := by
      by_cases h3 : ⟪χ₀, slice (b i₀) ∅⟫_ℂ = 0
      · exact ⟨1, 0, .inl one_ne_zero, by rw [h3]; ring⟩
      · exact ⟨⟪χ₀, slice (b i) ∅⟫_ℂ, -⟪χ₀, slice (b i₀) ∅⟫_ℂ, .inr (neg_ne_zero.mpr h3), by ring⟩
    set x := c₁ • b i₀ + c₂ • b i with hx
    have hxs : slice x ∅ = c₁ • slice (b i₀) ∅ + c₂ • slice (b i) ∅ := by ext S; simp [slice, hx]
    have h3 := hfree x (by
      rw [hxs, inner_add_right, inner_smul_right, inner_smul_right]; exact hort)
    have h4 := (abs_le.mp (hsplit x)).1
    have hin : ∀ j, ⟪b j, x⟫_ℂ = (if j = i₀ then c₁ else 0) + if j = i then c₂ else 0 := fun j => by
      rw [hx, inner_add_right, inner_smul_right, inner_smul_right]
      simp only [orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero]
    have h5 : (⟪x, op (HQ D) x⟫_ℂ).re ≤ e i * ‖x‖ ^ 2 := by
      rw [form_eq b hH hb, norm_sq_eq b x, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = i₀
      · subst hj; exact mul_le_mul_of_nonneg_right (hi₀ i) (sq_nonneg _)
      · by_cases hj' : j = i
        · rw [hj']
        · rw [hin, ite_eq_right hj, ite_eq_right hj']; simp
    have hx0 : 0 < ‖x‖ := by
      rw [norm_pos_iff]
      intro h6
      have h7 := hin i₀
      have h8 := hin i
      rw [h6, inner_zero_right] at h7 h8
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hi), add_zero] at h7
      rw [ite_eq_right hi, ite_eq_left rfl, zero_add] at h8
      rcases hc with hc | hc
      · exact hc h7.symm
      · exact hc h8.symm
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ‖x‖ ^ 2)
    linarith
  -- the projection onto the ground state
  obtain ⟨P, hP⟩ := exists_isSpectralBelow hH (l + γ - v)
  have hPb : ∀ i ψ, i ≠ i₀ → ⟪b i, P ψ⟫_ℂ = 0 := by
    intro i ψ hi
    have hzero : P (b i) = 0 := by
      by_contra h0
      have k1 : op (HQ D) (P (b i)) = (e i : ℂ) • P (b i) := by
        rw [app_mul hP.comm (b i), show (P * op (HQ D)) (b i) = P (op (HQ D) (b i)) from rfl, hb,
          map_smul]
      have k2 := hP.below (P (b i)) (app_mul hP.idem _) h0
      rw [k1, re_inner_smul_self] at k2
      have k3 : 0 < ‖P (b i)‖ ^ 2 := by have := norm_pos_iff.mpr h0; positivity
      linarith [lt_of_mul_lt_mul_right k2 k3.le, hup i hi]
    rw [← proj_inner hP.sa, hzero, inner_zero_left]
  have hG : IsGround (op (HQ D)) P (e i₀) g := by
    refine ⟨hP.sa, hP.idem, fun ψ => b.repr.injective ?_, fun ψ hψ => ?_⟩
    · ext i
      rw [b.repr_apply_apply, b.repr_apply_apply, coord_H b hH hb, inner_smul_right]
      by_cases hi : i = i₀
      · rw [hi]
      · rw [hPb i ψ hi]; simp
    · exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hP.above ψ hψ)
  refine ⟨L, D, P, e i₀ + D.eb, hD, hA.mono ((min_le_left _ _).trans (min_le_left _ _)), ?_, ?_⟩
  · rw [op_ham]
    exact ((hG.isCluster hH).mono hε.le le_rfl).unshift
  · rintro rfl
    have k1 := hP.above (b i₀) rfl
    rw [hb, re_inner_smul_self] at k1
    have := le_of_mul_le_mul_right k1 (by rw [b.orthonormal.1 i₀]; norm_num)
    linarith

end weak

end ImpurityComplexity.Quench
