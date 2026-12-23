import ImpurityComplexity.GroundClusterRitz

/-!
# One model for all discrete baths close to the density, for clusters

`static_data`: a discrete bath close to `Γ` has orthonormal rows close to those of `Γ`, and its
static matrix is close to the one built from `Γ`. `cluster_close`: the computed model of
`ground_close_approx` gives the correlator in the state `P₀ / tr P₀` for every discrete bath close
enough to `Γ` and every cluster `P₀` with gap `g` whose width `w` satisfies `Narrow`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace ContinuousLinearMap Exchange DiscreteModel GappedHam ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

variable {m L M n₀ K : ℕ} {Δ E Λ Λ₀ : ℝ} {h : IOp m}

/-- **A discrete bath close to `Γ`.** For rows `U`, orthonormal for the overlaps of `Γ`, there are
    rows `U₁`, orthonormal in the discrete bath, close to `U`, and the static matrix of `U₁` in the
    discrete bath is within `ζ₀` of the static matrix of `U` for `Γ`. -/
lemma static_data {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hi : MeasureTheory.Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {s b : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hb : 1 ≤ b) (hO : OrbData (gramΓ Γ E n₀) U (s ^ 2) b) {ζ₀ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ka : 16 * (Nch m n₀ : ℝ) ^ 8 * b ^ 4 * gamC E (vΓ Γ) n₀ ^ 2 * (c0C Δ E n₀ * ε) ≤ s ^ 2)
    (kb : (Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c0C Δ E n₀ * ε ≤ b)
    (kc : (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
      ((2 * b) ^ 2 * gamC E (vΓ Γ) n₀ * ((Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c0C Δ E n₀ * ε +
        c0C Δ E n₀ * ε)) ≤ ζ₀)
    (D : DiscreteModel m L) (hD : Approx D Γ Δ E ε) :
    ∃ U₁ : Matrix (Fin M) (Fin (Nch m n₀)) ℂ, U₁ * gram D E n₀ * U₁ᴴ = 1 ∧
      (∀ a c, ‖U₁ a c - U a c‖ ≤ (Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c0C Δ E n₀ * ε) ∧
      (∀ a c, ‖U₁ a c‖ ≤ 2 * b) ∧
      (∀ c, ‖orbV D E n₀ c - ∑ a, ⟪corb D E U₁ a, orbV D E n₀ c⟫_ℂ • corb D E U₁ a‖ ≤
        √(2 * s ^ 2)) ∧
      ∀ (h : IOp m) (K : ℕ), ‖keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)) -
        keep K (statH h U₁ (gram D E n₀) (emom D E n₀))‖ ≤ ζ₀ := by
  have hE0 : 0 < E := hΔ.trans_le hE
  set v := vΓ Γ with hvdef
  have hv1 : 1 ≤ v := one_le_vΓ
  have hN0 : (0 : ℝ) ≤ Nch m n₀ := Nat.cast_nonneg _
  have hE1 : 1 ≤ 1 + 2 / E := by have : 0 ≤ 2 / E := by positivity
                                 linarith
  have hE2 : 1 ≤ (1 + 2 / E) ^ (2 * n₀) := one_le_pow₀ hE1
  set γ := gamC E v n₀ with hγ
  have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv1
  have hγ1 : 1 ≤ γ := by
    rw [hγ, gamC]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_mul_of_one_le_of_one_le hE2 hv2)
  have hgr : (1 + 2 / E) ^ (2 * n₀) * v ^ 2 ≤ γ := by
    rw [hγ, gamC]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hem : E * (1 + 2 / E) ^ (2 * n₀) * v ^ 2 ≤ γ := by
    rw [hγ, gamC, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  set c₀ := c0C Δ E n₀ with hc₀
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀, c0C]; positivity
  have hb0 : 0 < b := by linarith
  obtain ⟨cb, hcb⟩ : ∃ cb : ℝ, cb = (Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c₀ := ⟨_, rfl⟩
  have hcb0 : 0 ≤ cb := by rw [hcb]; positivity
  have hgd : ∀ c c', ‖gram D E n₀ c c' - gramΓ Γ E n₀ c c'‖ ≤ c₀ * ε := fun c c' => by
    refine (gram_close hD hΔ hE0 c c').trans (mul_le_mul_of_nonneg_right ?_ hε0.le)
    rw [hc₀]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ 1 + E + 5 * E / Δ := by positivity
    linarith
  have hed : ∀ c c', ‖emom D E n₀ c c' - emomΓ Γ E n₀ c c'‖ ≤ c₀ * ε := fun c c' => by
    refine (emom_close hD hΔ hE0 c c').trans (mul_le_mul_of_nonneg_right ?_ hε0.le)
    rw [hc₀]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ 1 + 5 / Δ := by positivity
    linarith
  have hκa : 16 * (Nch m n₀ : ℝ) ^ 8 * b ^ 4 * γ ^ 2 * (c₀ * ε) ≤ min (s ^ 2) 1 := by
    rw [min_eq_left (pow_le_one₀ hs.le hs1)]; exact ka
  obtain ⟨U₁, horth, hdU, hrest⟩ := hO.perturb (G' := gram D E n₀) gram_herm hgd
    (fun c c' => (norm_gramΓ_le hi hp h0 hΔ hE c c').trans hgr) hb hγ1 hκa
  have hdU' : ∀ a c, ‖U₁ a c - U a c‖ ≤ cb * ε := fun a c => by
    have h3 := hdU a c; rw [hcb]; linarith
  have kb' : cb * ε ≤ b := by rw [hcb]; exact kb
  have hUe : ∀ a c, ‖U a c‖ ≤ 2 * b := fun a c => by
    have := hO.bound a c; linarith
  have hU₁e : ∀ a c, ‖U₁ a c‖ ≤ 2 * b := fun a c => by
    have h3 := hO.bound a c
    have h4 := norm_sub_norm_le (U₁ a c) (U a c)
    linarith [hdU' a c, kb']
  refine ⟨U₁, horth, fun a c => by rw [← hcb]; exact hdU' a c, hU₁e, fun c => ?_, fun h K => ?_⟩
  · calc _ = √(‖orbV D E n₀ c - ∑ a, ⟪corb D E U₁ a, orbV D E n₀ c⟫_ℂ • corb D E U₁ a‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [rest_corb horth c]; exact hrest c)
  · have e : keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)) -
        keep K (statH h U₁ (gram D E n₀) (emom D E n₀)) =
        keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀) - statH h U₁ (gram D E n₀) (emom D E n₀)) :=
      by ext i j; simp [keep]
    rw [e]
    refine (norm_keep_le K _).trans ?_
    refine (statH_sub_le h (u := 2 * b) (γ := γ) (κ := cb * ε + c₀ * ε) (by linarith) hγ1 hUe
      hU₁e (fun c c' => (norm_gram_le hD hε1 hΔ hE0 c c').trans hgr)
      (fun c c' => (norm_emomΓ_le hi hp h0 hΔ hE c c').trans hem)
      (fun c c' => (norm_emom_le hD hε1 hΔ hE0 c c').trans hem) (by positivity)
      (fun a c => by rw [norm_sub_rev]; linarith [hdU' a c, mul_nonneg hc₀0 hε0.le])
      (fun c c' => by rw [norm_sub_rev]; linarith [hgd c c', mul_nonneg hcb0 hε0.le])
      (fun c c' => by rw [norm_sub_rev]; linarith [hed c c', mul_nonneg hcb0 hε0.le])).trans ?_
    calc _ = (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
          ((2 * b) ^ 2 * γ * ((Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c₀ * ε + c₀ * ε)) := by rw [hcb]
      _ ≤ _ := kc

/-- The width `w` of a cluster is small for the gap `g`, the error `δ` and a truncated Hamiltonian
    of norm at most `a`. -/
structure Narrow (Δ Λ₀ v a g δ w : ℝ) : Prop where
  half : w ≤ 1 / 2
  band : w ≤ Δ / 2
  gap : ((g + a) * wC Δ Λ₀ v + 1) * w ≤ g * δ / 128

/-- `cluster_close` for one discrete bath with closeness `ε`. -/
lemma cluster_close_one {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hi : MeasureTheory.Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {T g δ : ℝ} (hΛ₀ : 0 ≤ Λ₀) (hΛ : Λ₀ + (Λ₀ + 1) * (E / Δ) ≤ Λ) (hT : 0 ≤ T)
    (hg : 0 < g) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {s b : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hb : 1 ≤ b) (hO : OrbData (gramΓ Γ E n₀) U (s ^ 2) b) {u : ℝ} (hu : 0 < u)
    (hu2 : 2 * Nch m n₀ * b ≤ u) {U' : Matrix (Fin M) (Fin (Nch m n₀)) ℂ}
    (hU' : ∀ c, ∑ a, ‖U' a c‖ ≤ u) {εU : ℝ} (hεU0 : 0 ≤ εU) (hUU : ∀ a c, ‖U' a c - U a c‖ ≤ εU)
    {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hK : cutoffConst Δ E Λ (vΓ Γ) * (ℓ / Real.log ℓ) ≤ K) (hK0 : 0 < K)
    (hW : ((1 + vΓ Γ * T) + (Λ + E * K + vΓ Γ) / g) *
      (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) ≤ δ / 64)
    (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef)
    (h2 : ((Λ₀ : ℂ) • 1 - h).PosSemidef) {Tm : Matrix (Kept m M K) (Kept m M K) ℂ} {ζT : ℝ}
    (hTm : ‖Tm - keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))‖ ≤ ζT) (hζT : ζT ≤ g / 24)
    {l : ℝ} {Ph : Matrix (Kept m M K) (Kept m M K) ℂ} (hl : IsLowest (op Tm) l)
    (hP : IsSpectralBelow (op Tm) (op Ph) (l + g / 2))
    {σ' : Matrix (Kept m M K) (Kept m M K) ℂ} (hσ'0 : σ'.PosSemidef) (hσ'1 : σ'.trace = 1)
    {ηs : ℝ} (hηs : 0 ≤ ηs)
    (hσ' : (∀ ψ, op Ph ψ = ψ → (⟪ψ, op Tm ψ⟫_ℂ).re ≤ (l + 7 * ((Λ + E * K + vΓ Γ) *
        (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) + (g * δ / 64 + ζT))) * ‖ψ‖ ^ 2) →
      ∀ X, ‖((σ' - Ph.trace⁻¹ • Ph) * X).trace‖ ≤ ηs * ‖X‖)
    {q : List (ℂ × ℂ)} {εq : ℝ} (hεq0 : 0 ≤ εq)
    (hεq : ((1 + 2 / E) ^ n₀) ^ 2 * εq * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 ≤ δ / 128)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ka : 16 * (Nch m n₀ : ℝ) ^ 8 * b ^ 4 * gamC E (vΓ Γ) n₀ ^ 2 * (c0C Δ E n₀ * ε) ≤ s ^ 2)
    (kb : (Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c0C Δ E n₀ * ε ≤ b)
    (kc : (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
      ((2 * b) ^ 2 * gamC E (vΓ Γ) n₀ * ((Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c0C Δ E n₀ * ε +
        c0C Δ E n₀ * ε)) ≤ g * δ / 128)
    (kd : Real.pi * Nch m n₀ * M * ((Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c0C Δ E n₀) *
      ((1 + 2 / E) ^ n₀ * vΓ Γ) * ε ≤ δ / 32)
    (ke : Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T *
      (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 * ε ≤ δ / 128)
    {L : ℕ} (D : DiscreteModel m L) (hDh : D.Himp = h) (hD : Approx D Γ Δ E ε)
    (hc : Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T
        (((1 + 2 / E) ^ n₀) ^ 2 * εq + Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T * ε))
    {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)} {e₀ w : ℝ}
    (hG : IsCluster (op D.Ham) P₀ e₀ w g) (hw : Narrow Δ Λ₀ (vΓ Γ) (Λ + E * K + vΓ Γ) g δ w)
    (hP₀ : P₀ ≠ 0) {A B : IOp m} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    ‖corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E K U' hu hU' h hh (fill K σ') A B ht‖ ≤
      δ + 16 * ζT / g + 8 * Real.pi * (Nch m n₀ * M) * ((1 + 2 / E) ^ n₀ * vΓ Γ) * εU + ηs := by
  have hE0 : 0 < E := hΔ.trans_le hE
  have hΛ0 : 0 ≤ Λ := by
    have : 0 ≤ (Λ₀ + 1) * (E / Δ) := by positivity
    linarith
  obtain ⟨U₁, horth, hdU', hU₁e, hζ', hTm0⟩ := static_data hi hp h0 hΔ hE hs hs1 hb hO hε0 hε1 ka kb
    kc D hD
  set v := vΓ Γ with hvdef
  have hv1 : 1 ≤ v := one_le_vΓ
  have hN0 : (0 : ℝ) ≤ Nch m n₀ := Nat.cast_nonneg _
  have hMN : (M : ℝ) ≤ Nch m n₀ := by exact_mod_cast hO.le
  obtain ⟨Bm, hBm⟩ : ∃ Bm : ℝ, Bm = (1 + 2 / E) ^ n₀ := ⟨_, rfl⟩
  have hB0 : 0 ≤ Bm := by rw [hBm]; positivity
  set c₀ := c0C Δ E n₀ with hc₀
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀, c0C]; positivity
  have hb0 : 0 < b := by linarith
  obtain ⟨cb, hcb⟩ : ∃ cb : ℝ, cb = (Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c₀ := ⟨_, rfl⟩
  have hcb0 : 0 ≤ cb := by rw [hcb]; positivity
  rw [← hcb] at hdU'
  have hB' : D.Bounds Δ E Λ₀ v :=
    bounds_of hD hε1 hΔ hE (by rw [hDh]; exact h1) (by rw [hDh]; exact h2)
  have hDv : D.v ≤ v := v_le_vΓ hD hε1
  have hU₁ : ∀ c, ∑ a, ‖U₁ a c‖ ≤ u := fun c => by
    calc ∑ a, ‖U₁ a c‖ ≤ ∑ _a : Fin M, 2 * b := Finset.sum_le_sum fun a _ => hU₁e a c
      _ = 2 * M * b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * Nch m n₀ * b := by gcongr
      _ ≤ u := hu2
  have hθ0 : 0 ≤ thErr m n₀ Δ E v s := by rw [thErr]; positivity
  have hTm' : ‖Tm - keep K (statH h U₁ (gram D E n₀) (emom D E n₀))‖ ≤ g * δ / 128 + ζT := by
    have e : Tm - keep K (statH h U₁ (gram D E n₀) (emom D E n₀)) =
        (Tm - keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))) +
        (keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)) -
          keep K (statH h U₁ (gram D E n₀) (emom D E n₀))) := by abel
    rw [e]; exact (norm_add_le _ _).trans (by linarith [hTm0 h K])
  -- the swap steps
  set κ := 2 * u⁻¹ * (Nch m n₀ * (M * ((εU + cb * ε) * (Bm * v)))) with hκdef
  have hsw : ∀ o', ‖HS (fun p => |D.ε p|) (gamp D E n₀)
      (swapStep U' hu hU' (part B o') o' (part_par B o')) - HS (fun p => |D.ε p|) (gamp D E n₀)
      (swapStep U₁ hu hU₁ (part B o') o' (part_par B o'))‖ ≤ κ := by
    intro o'
    refine (norm_swap_sub_le _ _ hu hU' hU₁ _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h3 : ∀ c a, ‖U' a c - U₁ a c‖ * √(∑ p, ‖gamp D E n₀ c p‖ ^ 2) ≤
        (εU + cb * ε) * (Bm * v) := by
      intro c a
      have h4 : ‖U' a c - U₁ a c‖ ≤ εU + cb * ε := by
        have e : U' a c - U₁ a c = (U' a c - U a c) - (U₁ a c - U a c) := by ring
        rw [e]; exact (_root_.norm_sub_le _ _).trans (add_le_add (hUU a c) (hdU' a c))
      refine mul_le_mul h4 ?_ (Real.sqrt_nonneg _) (by positivity)
      refine (sqrt_gamp_le hD.1 hΔ hE0 c).trans ?_
      rw [hBm]; exact mul_le_mul_of_nonneg_left hDv (by positivity)
    refine (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => h3 c a).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the rule
  rw [← hBm] at hc
  have hη0 : 0 ≤ Bm ^ 2 * εq + Cq Bm (2 * Bm / Δ) Δ T * ε := by
    have : 0 ≤ Cq Bm (2 * Bm / Δ) Δ T := by rw [Cq]; have := hu.le; positivity
    positivity
  have hηZ : (Bm ^ 2 * εq + Cq Bm (2 * Bm / Δ) Δ T * ε) *
      (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 ≤ δ / 64 := by
    have h3 : Cq Bm (2 * Bm / Δ) Δ T * ε * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 =
        Cq Bm (2 * Bm / Δ) Δ T * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 * ε := by ring
    rw [hBm] at h3 ⊢
    rw [add_mul, h3]
    linarith [hεq, ke]
  have hκ1 : 2 * u⁻¹ * (Nch m n₀ * (M * (cb * ε * (Bm * v)))) * (Real.pi / 2 * u) ≤ δ / 32 := by
    have hu' : u⁻¹ * u = 1 := inv_mul_cancel₀ hu.ne'
    calc _ = Real.pi * Nch m n₀ * M * ((Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c₀) * (Bm * v) * ε := by
          rw [hcb]
          linear_combination (Real.pi * Nch m n₀ * M * ((Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c₀) *
            (Bm * v) * ε) * hu'
      _ ≤ _ := by rw [hBm]; exact kd
  have hκ2 : κ * (Real.pi / 2 * u) = 2 * u⁻¹ * (Nch m n₀ * (M * (cb * ε * (Bm * v)))) *
      (Real.pi / 2 * u) + Real.pi * (Nch m n₀ * M) * (Bm * v) * εU := by
    have hu' : u⁻¹ * u = 1 := inv_mul_cancel₀ hu.ne'
    rw [hκdef]
    linear_combination (Real.pi * (Nch m n₀ * M) * (Bm * v) * εU) * hu'
  obtain ⟨-, -, htot⟩ := budget (a := Λ + E * K + v) (ζ := g * δ / 64) hδ hδ2 hg
    (by linarith) ht htT hθ0 (by positivity) hW le_rfl hη0 (sq_nonneg _) hηZ hκ1
  -- the width of the cluster
  have hw0 := hG.w_nonneg
  have hwC : 0 ≤ wC Δ Λ₀ v := wC_nonneg hΔ (by linarith)
  set a := Λ + E * K + v with ha
  have ha0 : 0 ≤ a := by positivity
  set τ := Real.exp (-ℓ) with hτ
  have he : 0 < τ := Real.exp_pos (-ℓ)
  set θ := thErr m n₀ Δ E v s with hθ
  have hw1 : (g + a) * wC Δ Λ₀ v * w + w ≤ g * δ / 128 := by linarith [hw.gap]
  have hw2 : 0 ≤ g * (wC Δ Λ₀ v * w) := by positivity
  have hw3 : 0 ≤ a * (wC Δ Λ₀ v * w) := by positivity
  have hw4 : g * (wC Δ Λ₀ v * w) + a * (wC Δ Λ₀ v * w) + w ≤ g * δ / 128 := by linarith
  have hvT : 0 ≤ v * T := by positivity
  have hag : 0 ≤ a / g := by positivity
  have hτθ1 : τ + θ ≤ δ / 64 := by
    have h3 : 0 ≤ v * T * (τ + θ) := by positivity
    have h4 : 0 ≤ a / g * (τ + θ) := by positivity
    have h5 := hW
    rw [add_mul, add_mul] at h5; linarith
  have haτ : a * (τ + θ) ≤ g * δ / 64 := by
    have h3 : a / g * (τ + θ) ≤ δ / 64 := by
      have : 0 ≤ (1 + v * T) * (τ + θ) := by positivity
      have h4 := hW
      rw [add_mul] at h4
      linarith
    have e : a * (τ + θ) = g * (a / g * (τ + θ)) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hg.ne']
    rw [e]
    have := mul_le_mul_of_nonneg_left h3 hg.le
    linarith
  have hgδ : g * δ ≤ g * (1 / 2) := mul_le_mul_of_nonneg_left hδ2.le hg.le
  have hwθ : wC Δ Λ₀ v * w ≤ δ / 128 := by
    refine le_of_mul_le_mul_left ?_ hg
    linarith
  have hsum : a * (τ + (θ + wC Δ Λ₀ v * w)) = a * (τ + θ) + a * (wC Δ Λ₀ v * w) := by ring
  have hsmall : 12 * (a * (τ + (θ + wC Δ Λ₀ v * w)) + (g * δ / 128 + ζT) + w) ≤ g := by
    rw [hsum]; linarith
  have hζT0 : 0 ≤ ζT := (norm_nonneg _).trans hTm
  have hmain := cluster_error hB' hDh hh hG hg hw.half hw.band hP₀ hA hB ht htT hΛ
    hℓ hK hK0 hu hU' hU₁ horth (Real.sqrt_nonneg _) hζ' (θ := θ + wC Δ Λ₀ v * w)
    (by rw [hθ, thErr]) hTm' hl hP (by linarith) hsmall hη0 hc hsw
    hσ'0 hσ'1 hηs (fun hq => hσ' fun ψ hψ => (hq ψ hψ).trans (mul_le_mul_of_nonneg_right (by
      rw [← ha, hsum]; linarith) (sq_nonneg _)))
  refine hmain.trans ?_
  rw [← ha, hsum]
  have e1 : (a * (τ + θ) + a * (wC Δ Λ₀ v * w) + (g * δ / 128 + ζT) + w) / g +
      wC Δ Λ₀ v * w ≤ (a * (τ + θ) + g * δ / 64) / g + ζT / g := by
    have e2 : wC Δ Λ₀ v * w = g * (wC Δ Λ₀ v * w) / g := by field_simp
    rw [e2, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hg.le
    rw [← e2]; linarith
  rw [hκ2, ← hBm]
  have e2 : 16 * ζT / g = 16 * (ζT / g) := by ring
  rw [e2]
  linarith

/-- **One model for all discrete baths close to `Γ` and all narrow clusters.** The hypotheses of
    `ground_close_approx` without the zero mode of `h`, for a cutoff made for `Λ ≥ Λ₀ + (Λ₀ + 1)
    E/Δ`, where `0 ≤ h ≤ Λ₀`. For every discrete bath close enough to `Γ` and every cluster `P₀`
    with gap `g` and a width `w` that is `Narrow`, the correlator in the state `P₀ / tr P₀` is
    within `δ + 16 ζT/g + 8π N M (1+2/E)^n₀ v εU + ηs` of the model. -/
theorem cluster_close {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hi : MeasureTheory.Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {T g δ : ℝ} (hΛ₀ : 0 ≤ Λ₀) (hΛ : Λ₀ + (Λ₀ + 1) * (E / Δ) ≤ Λ) (hT : 0 ≤ T)
    (hg : 0 < g) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {s b : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hb : 1 ≤ b) (hO : OrbData (gramΓ Γ E n₀) U (s ^ 2) b) {u : ℝ} (hu : 0 < u)
    (hu2 : 2 * Nch m n₀ * b ≤ u) {U' : Matrix (Fin M) (Fin (Nch m n₀)) ℂ}
    (hU' : ∀ c, ∑ a, ‖U' a c‖ ≤ u) {εU : ℝ} (hεU0 : 0 ≤ εU) (hUU : ∀ a c, ‖U' a c - U a c‖ ≤ εU)
    {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hK : cutoffConst Δ E Λ (vΓ Γ) * (ℓ / Real.log ℓ) ≤ K) (hK0 : 0 < K)
    (hW : ((1 + vΓ Γ * T) + (Λ + E * K + vΓ Γ) / g) *
      (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) ≤ δ / 64)
    (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef)
    (h2 : ((Λ₀ : ℂ) • 1 - h).PosSemidef) {Tm : Matrix (Kept m M K) (Kept m M K) ℂ} {ζT : ℝ}
    (hTm : ‖Tm - keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))‖ ≤ ζT) (hζT : ζT ≤ g / 24)
    {l : ℝ} {Ph : Matrix (Kept m M K) (Kept m M K) ℂ} (hl : IsLowest (op Tm) l)
    (hP : IsSpectralBelow (op Tm) (op Ph) (l + g / 2))
    {σ' : Matrix (Kept m M K) (Kept m M K) ℂ} (hσ'0 : σ'.PosSemidef) (hσ'1 : σ'.trace = 1)
    {ηs : ℝ} (hηs : 0 ≤ ηs)
    (hσ' : (∀ ψ, op Ph ψ = ψ → (⟪ψ, op Tm ψ⟫_ℂ).re ≤ (l + 7 * ((Λ + E * K + vΓ Γ) *
        (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) + (g * δ / 64 + ζT))) * ‖ψ‖ ^ 2) →
      ∀ X, ‖((σ' - Ph.trace⁻¹ • Ph) * X).trace‖ ≤ ηs * ‖X‖)
    {q : List (ℂ × ℂ)} {εq : ℝ} (hεq0 : 0 ≤ εq)
    (hq : ∀ (L : ℕ) (D : DiscreteModel m L) (ε' : ℝ), Approx D Γ Δ E ε' →
      Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T
        (((1 + 2 / E) ^ n₀) ^ 2 * εq + Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T * ε'))
    (hεq : ((1 + 2 / E) ^ n₀) ^ 2 * εq * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 ≤ δ / 128) :
    ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h → Approx D Γ Δ E ε →
      ∀ P₀ e₀ w, IsCluster (op D.Ham) P₀ e₀ w g →
      Narrow Δ Λ₀ (vΓ Γ) (Λ + E * K + vΓ Γ) g δ w → P₀ ≠ 0 →
      ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ (t : ℝ) (ht : 0 ≤ t), t ≤ T →
        ‖corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E K U' hu hU' h hh (fill K σ') A B ht‖ ≤
          δ + 16 * ζT / g + 8 * Real.pi * (Nch m n₀ * M) * ((1 + 2 / E) ^ n₀ * vΓ Γ) * εU +
            ηs := by
  have hE0 : 0 < E := hΔ.trans_le hE
  set v := vΓ Γ with hvdef
  have hN0 : (0 : ℝ) ≤ Nch m n₀ := Nat.cast_nonneg _
  have hγ0 : 0 ≤ gamC E v n₀ := by rw [gamC]; positivity
  have hc₀0 : 0 ≤ c0C Δ E n₀ := by rw [c0C]; positivity
  set Bm := (1 + 2 / E) ^ n₀ with hBm
  have hB0 : 0 ≤ Bm := by positivity
  set ζ₀ := g * δ / 128 with hζ₀def
  have hζ₀ : 0 < ζ₀ := by positivity
  set ca := 16 * (Nch m n₀ : ℝ) ^ 8 * b ^ 4 * gamC E v n₀ ^ 2 * c0C Δ E n₀ with hca
  set cb := (Nch m n₀ : ℝ) ^ 5 * b ^ 3 * c0C Δ E n₀ with hcb
  set cc := (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
      ((2 * b) ^ 2 * gamC E v n₀ * (cb + c0C Δ E n₀)) with hcc
  set cd := Real.pi * Nch m n₀ * M * cb * (Bm * v) with hcd
  set ce := Cq Bm (2 * Bm / Δ) Δ T * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 with hce
  have hv0 : 0 ≤ v := zero_le_one.trans one_le_vΓ
  have hca0 : 0 ≤ ca := by positivity
  have hcb0 : 0 ≤ cb := by positivity
  have hcc0 : 0 ≤ cc := by positivity
  have hcd0 : 0 ≤ cd := by positivity
  have hce0 : 0 ≤ ce := by rw [hce, Cq]; have := hu.le; positivity
  set S := ca / s ^ 2 + cb / b + cc / ζ₀ + cd / (δ / 32) + ce / (δ / 128) with hS
  have p1 : 0 ≤ ca / s ^ 2 := by positivity
  have p2 : 0 ≤ cb / b := by positivity
  have p3 : 0 ≤ cc / ζ₀ := by positivity
  have p4 : 0 ≤ cd / (δ / 32) := by positivity
  have p5 : 0 ≤ ce / (δ / 128) := by positivity
  have hS0 : 0 ≤ S := by linarith
  set ε := 1 / (1 + S) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have ka : ca * ε ≤ s ^ 2 := eps_le (by positivity) hS0 (by linarith)
  have kb : cb * ε ≤ b := eps_le (by positivity) hS0 (by linarith)
  have kc : cc * ε ≤ ζ₀ := eps_le (by positivity) hS0 (by linarith)
  have kd : cd * ε ≤ δ / 32 := eps_le (by positivity) hS0 (by linarith)
  have ke : ce * ε ≤ δ / 128 := eps_le (by positivity) hS0 (by linarith)
  refine ⟨ε, hε0, fun L D hDh hD P₀ e₀ w hG hw hP₀ A B hA hB t ht htT => ?_⟩
  refine cluster_close_one hi hp h0 hΔ hE hΛ₀ hΛ hT hg hδ hδ2 hs hs1 hb hO hu hu2 hU' hεU0 hUU hℓ
    hK hK0 hW hh h1 h2 hTm hζT hl hP hσ'0 hσ'1 hηs hσ' hεq0 hεq hε0 hε1 ?_ kb ?_ ?_ ?_ D hDh
    hD (hq L D ε hD) hG hw hP₀ hA hB ht htT
  · calc _ = ca * ε := by rw [hca]; ring
      _ ≤ _ := ka
  · calc _ = cc * ε := by rw [hcc, hcb]; ring
      _ ≤ _ := kc
  · calc _ = cd * ε := by rw [hcd, hcb]
      _ ≤ _ := kd
  · calc _ = ce * ε := by rw [hce]
      _ ≤ _ := ke

end ImpurityComplexity.Quench
