import ImpurityComplexity.GroundError
import ImpurityComplexity.GramLimit
import ImpurityComplexity.OrbData
import ImpurityComplexity.GroundSize

/-!
# One model for all discrete baths close to the density

`ground_close`: the rows `U` (orthonormal for the overlaps `gramΓ` of the density, up to dropped
orbitals of size `s`), the static matrix built from `U`, `gramΓ` and `emomΓ`, and a rule `q` give the
ground-state correlator of every discrete bath close enough to `Γ` to error `δ`, once the errors of
`small_params` are small. The closeness `ε` of the bath is chosen last.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange DiscreteModel GappedHam ComplexConjugate MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

variable {m L M n₀ : ℕ} {Δ E : ℝ}

/-- The low-energy projection of a Hermitian matrix is not zero. -/
lemma spectral_trace_ne_zero {a : Type*} [Fintype a] [DecidableEq a] {Tm Ph : Matrix a a ℂ}
    {l g : ℝ} (hg : 0 < g) (hl : IsLowest (op Tm) l)
    (hP : IsSpectralBelow (op Tm) (op Ph) (l + g / 2)) : Ph.trace ≠ 0 := by
  rw [← tr_op, tr_proj hP.idem]
  obtain ⟨ψ, h1, h2⟩ := hl.attained
  intro h
  have h4 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp h))
  have h5 : op Ph ψ = 0 := by simpa using LinearMap.congr_fun h4 ψ
  have h6 := hP.above ψ h5
  rw [h1, h2] at h6
  linarith

lemma norm_amp_one_le (D : DiscreteModel m L) {n : ℕ} (ch : Fin n → Bool × Fin m) (c : Fin n)
    (p : Fin L) : ‖amp D ch (fun _ _ => 1) c p‖ ≤ ‖D.V (ch c).2 p‖ := by
  simp only [amp]; split_ifs <;> simp

/-- The amplitudes of the `2m` channels without multipliers. -/
lemma sum_amp1_le (D : DiscreteModel m L) : ∑ c, √(∑ p, ‖amp1 D c p‖ ^ 2) ≤ 2 * D.v := by
  have h1 : ∀ c, √(∑ p, ‖amp1 D c p‖ ^ 2) ≤ √(D.vsq (chan m c).2) := fun c =>
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_amp_one_le D (chan m) c p) 2)
  refine (Finset.sum_le_sum fun c _ => h1 c).trans (le_of_eq ?_)
  rw [Fin.sum_univ_add]
  simp only [chan, Fin.addCases_left, Fin.addCases_right]
  rw [DiscreteModel.v]; ring

/-- The amplitudes of the channels with multipliers. -/
lemma sqrt_gamp_le {D : DiscreteModel m L} (hb : ∀ p, Band Δ E (D.ε p)) (hΔ : 0 < Δ) (hE : 0 < E)
    (c : Fin (Nch m n₀)) : √(∑ p, ‖gamp D E n₀ c p‖ ^ 2) ≤ (1 + 2 / E) ^ n₀ * D.v := by
  have hB : 0 ≤ (1 + 2 / E) ^ n₀ := by positivity
  have h1 : ∑ p, ‖gamp D E n₀ c p‖ ^ 2 ≤ ((1 + 2 / E) ^ n₀) ^ 2 * D.vsq (gch c).2 := by
    rw [DiscreteModel.vsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gamp_le hb hΔ hE c p) 2
  have h2 : √(D.vsq (gch c).2) ≤ D.v :=
    Finset.single_le_sum (f := fun α => √(D.vsq α)) (fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_univ _)
  calc √(∑ p, ‖gamp D E n₀ c p‖ ^ 2) ≤ √(((1 + 2 / E) ^ n₀) ^ 2 * D.vsq (gch c).2) :=
        Real.sqrt_le_sqrt h1
    _ = (1 + 2 / E) ^ n₀ * √(D.vsq (gch c).2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hB

/-- The total error of `ground_error` is at most `δ`. -/
lemma budget {δ g v t T a ℓ θ ζ η Z κ w : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hg : 0 < g)
    (hv : 0 ≤ v) (ht : 0 ≤ t) (htT : t ≤ T) (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    (hW : ((1 + v * T) + a / g) * (Real.exp (-ℓ) + θ) ≤ δ / 64) (hζ : ζ ≤ g * δ / 64)
    (hη : 0 ≤ η) (hZ : 0 ≤ Z) (hηZ : η * Z ≤ δ / 64) (hκ : κ * w ≤ δ / 32) :
    Real.exp (-ℓ) + θ ≤ 1 / 2 ∧ 12 * (a * (Real.exp (-ℓ) + θ) + ζ) ≤ g ∧
      16 * ((1 + v * |t|) * Real.exp (-ℓ) + θ + (a * (Real.exp (-ℓ) + θ) + ζ) / g) +
        4 * (Real.exp (η * Z) - 1 + 2 * (κ * w)) ≤ δ := by
  have he := Real.exp_pos (-ℓ)
  set τ := Real.exp (-ℓ) + θ with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hvT : 0 ≤ v * T := mul_nonneg hv (ht.trans htT)
  have hag : 0 ≤ a / g := by positivity
  have h1 : τ ≤ δ / 64 := by nlinarith
  have h2 : a / g * τ ≤ δ / 64 := by nlinarith
  have h3 : a * τ ≤ g * δ / 64 := by
    have e : a * τ = g * (a / g * τ) := by field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left h2 hg.le
    linarith
  have h4 : (1 + v * |t|) * Real.exp (-ℓ) + θ ≤ (1 + v * T) * τ := by
    rw [abs_of_nonneg ht]
    have : v * t ≤ v * T := mul_le_mul_of_nonneg_left htT hv
    nlinarith
  have h5 : (a * τ + ζ) / g ≤ a / g * τ + δ / 64 := by
    rw [add_div]
    have e : a * τ / g = a / g * τ := by ring
    have : ζ / g ≤ δ / 64 := by rw [div_le_iff₀ hg]; linarith
    linarith
  have h6 : Real.exp (η * Z) - 1 ≤ 4 / 3 * (η * Z) :=
    exp_sub_one_le_four_thirds (by positivity) (by linarith)
  refine ⟨by linarith, by nlinarith, ?_⟩
  have h7 : (1 + v * T) * τ + a / g * τ ≤ δ / 64 := by nlinarith
  nlinarith

lemma eps_le {c b S : ℝ} (hb : 0 < b) (hS0 : 0 ≤ S) (hS : c / b ≤ S) :
    c * (1 / (1 + S)) ≤ b := by
  rw [mul_one_div, div_le_iff₀ (by linarith)]
  have := (div_le_iff₀ hb).mp hS
  nlinarith

/-- **One model for all discrete baths close to `Γ`.** Rows `U`, orthonormal for the overlaps
    `gramΓ` up to dropped orbitals of size `s`, the static matrix of `U`, `gramΓ` and `emomΓ`, its
    low-energy projection `Ph` and a rule `q` give the ground-state correlator of every discrete bath
    close enough to `Γ` with error at most `δ`, once the errors of `small_params` are small. -/
theorem ground_close {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ T g δ : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hg : 0 < g) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    {K : ℕ} {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hO : OrbData (gramΓ Γ E n₀) U (s ^ 2) (1 / √(s ^ 2))) {u : ℝ} (hu : 0 < u)
    (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (hu2 : 2 * Nch m n₀ / s ≤ u)
    {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hK : cutoffConst Δ E Λ (vΓ Γ) * (ℓ / Real.log ℓ) ≤ K) (hK0 : 0 < K)
    (hW : ((1 + vΓ Γ * T) + (Λ + E * K + vΓ Γ) / g) *
      (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) ≤ δ / 64)
    {h : IOp m} (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef)
    (h2 : ((Λ : ℂ) • 1 - h).PosSemidef) {χ : EuclideanSpace ℂ (Finset (Fin m))} (hχ : ‖χ‖ = 1)
    (hχ0 : op h χ = 0) {l : ℝ} {Ph : Matrix (Kept m M K) (Kept m M K) ℂ}
    (hl : IsLowest (op (keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)))) l)
    (hP : IsSpectralBelow (op (keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)))) (op Ph)
      (l + g / 2))
    {q : List (ℂ × ℂ)} {εq : ℝ} (hεq0 : 0 ≤ εq)
    (hq : ∀ (L : ℕ) (D : DiscreteModel m L) (ε' : ℝ), Approx D Γ Δ E ε' →
      Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T
        (((1 + 2 / E) ^ n₀) ^ 2 * εq + Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T * ε'))
    (hεq : ((1 + 2 / E) ^ n₀) ^ 2 * εq * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 ≤ δ / 128) :
    ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h → Approx D Γ Δ E ε →
      ∀ P₀ e₀, IsGround (op D.Ham) P₀ e₀ g → P₀ ≠ 0 →
      ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ (t : ℝ) (ht : 0 ≤ t), t ≤ T →
        ‖corr D.Ham (imp A) (imp B) P₀ t -
          auxGround Γ q E K U hu hU h hh (fill K (Ph.trace⁻¹ • Ph)) A B ht‖ ≤ δ := by
  have hE0 : 0 < E := hΔ.trans_le hE
  set v := vΓ Γ with hvdef
  have hv1 : 1 ≤ v := one_le_vΓ
  have hN0 : (0 : ℝ) ≤ Nch m n₀ := Nat.cast_nonneg _
  have hMN : (M : ℝ) ≤ Nch m n₀ := by exact_mod_cast hO.le
  -- the constants
  obtain ⟨Bm, hBm⟩ : ∃ Bm : ℝ, Bm = (1 + 2 / E) ^ n₀ := ⟨_, rfl⟩
  have hB0 : 0 ≤ Bm := by rw [hBm]; positivity
  have hE1 : 1 ≤ 1 + 2 / E := by have : 0 ≤ 2 / E := by positivity
                                 linarith
  have hE2 : 1 ≤ (1 + 2 / E) ^ (2 * n₀) := one_le_pow₀ hE1
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (1 + E) * ((1 + 2 / E) ^ (2 * n₀) * v ^ 2) := ⟨_, rfl⟩
  have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv1
  have hγ1 : 1 ≤ γ := by
    rw [hγ]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_mul_of_one_le_of_one_le hE2 hv2)
  have hgr : (1 + 2 / E) ^ (2 * n₀) * v ^ 2 ≤ γ := by
    rw [hγ]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hem : E * (1 + 2 / E) ^ (2 * n₀) * v ^ 2 ≤ γ := by
    rw [hγ, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (1 + 2 / E) ^ (2 * n₀) * ((1 + 5 / Δ) + (1 + E + 5 * E / Δ)) :=
    ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  obtain ⟨ue, hue⟩ : ∃ ue : ℝ, ue = 1 / s := ⟨_, rfl⟩
  have hss : 1 / √(s ^ 2) = ue := by rw [Real.sqrt_sq hs.le, hue]
  have hue1 : 1 ≤ ue := by rw [hue]; exact one_le_one_div hs hs1
  have hue0 : 0 < ue := by linarith
  obtain ⟨cb, hcb⟩ : ∃ cb : ℝ, cb = (Nch m n₀ : ℝ) ^ 5 * ue ^ 3 * c₀ := ⟨_, rfl⟩
  have hcb0 : 0 ≤ cb := by rw [hcb]; positivity
  obtain ⟨ca, hca⟩ : ∃ ca : ℝ, ca = 16 * (Nch m n₀ : ℝ) ^ 8 * ue ^ 4 * γ ^ 2 * c₀ := ⟨_, rfl⟩
  have hca0 : 0 ≤ ca := by rw [hca]; positivity
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
      ((2 * ue) ^ 2 * γ * (cb + c₀)) := ⟨_, rfl⟩
  have hcc0 : 0 ≤ cc := by rw [hcc]; positivity
  obtain ⟨cd, hcd⟩ : ∃ cd : ℝ, cd = Real.pi * Nch m n₀ * M * cb * (Bm * v) := ⟨_, rfl⟩
  have hcd0 : 0 ≤ cd := by rw [hcd]; positivity
  obtain ⟨ce, hce⟩ : ∃ ce : ℝ,
      ce = Cq Bm (2 * Bm / Δ) Δ T * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 := ⟨_, rfl⟩
  have hce0 : 0 ≤ ce := by rw [hce, Cq]; have := hu.le; positivity
  set S := ca / s ^ 2 + cb / ue + cc / (g * δ / 64) + cd / (δ / 32) + ce / (δ / 128) with hS
  have p1 : 0 ≤ ca / s ^ 2 := by positivity
  have p2 : 0 ≤ cb / ue := by positivity
  have p3 : 0 ≤ cc / (g * δ / 64) := by positivity
  have p4 : 0 ≤ cd / (δ / 32) := by positivity
  have p5 : 0 ≤ ce / (δ / 128) := by positivity
  have hS0 : 0 ≤ S := by linarith
  set ε := 1 / (1 + S) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have ka : ca * ε ≤ s ^ 2 := eps_le (by positivity) hS0 (by linarith)
  have kb : cb * ε ≤ ue := eps_le (by positivity) hS0 (by linarith)
  have kc : cc * ε ≤ g * δ / 64 := eps_le (by positivity) hS0 (by linarith)
  have kd : cd * ε ≤ δ / 32 := eps_le (by positivity) hS0 (by linarith)
  have ke : ce * ε ≤ δ / 128 := eps_le (by positivity) hS0 (by linarith)
  refine ⟨ε, hε0, fun L D hDh hD P₀ e₀ hG hP₀ A B hA hB t ht htT => ?_⟩
  have hB' : D.Bounds Δ E Λ v :=
    bounds_of hD hε1 hΔ hE (by rw [hDh]; exact h1) (by rw [hDh]; exact h2)
  have hDv : D.v ≤ v := v_le_vΓ hD hε1
  -- the overlaps and energies of the bath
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
  -- orthonormal rows for the bath
  have hκa : 16 * (Nch m n₀ : ℝ) ^ 8 * (1 / √(s ^ 2)) ^ 4 * γ ^ 2 * (c₀ * ε) ≤ min (s ^ 2) 1 := by
    rw [hss, min_eq_left (pow_le_one₀ hs.le hs1)]
    calc _ = ca * ε := by rw [hca]; ring
      _ ≤ _ := ka
  obtain ⟨U₁, horth, hdU, hrest⟩ := hO.perturb (G' := gram D E n₀) gram_herm hgd
    (fun c c' => (norm_gramΓ_le hi hp h0 hΔ hE c c').trans hgr) (by rw [hss]; exact hue1) hγ1 hκa
  have hdU' : ∀ a c, ‖U₁ a c - U a c‖ ≤ cb * ε := fun a c => by
    have h3 := hdU a c; rw [hss] at h3; rw [hcb]; linarith
  have hUe : ∀ a c, ‖U a c‖ ≤ 2 * ue := fun a c => by
    have := hO.bound a c; rw [hss] at this; linarith
  have hU₁e : ∀ a c, ‖U₁ a c‖ ≤ 2 * ue := fun a c => by
    have h3 := hO.bound a c; rw [hss] at h3
    have h4 := norm_sub_norm_le (U₁ a c) (U a c)
    linarith [hdU' a c]
  have hU₁ : ∀ c, ∑ a, ‖U₁ a c‖ ≤ u := fun c => by
    calc ∑ a, ‖U₁ a c‖ ≤ ∑ _a : Fin M, 2 * ue := Finset.sum_le_sum fun a _ => hU₁e a c
      _ = 2 * M / s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hue]; ring
      _ ≤ 2 * Nch m n₀ / s := by gcongr
      _ ≤ u := hu2
  -- the error of the orbitals
  have hζ' : ∀ c, ‖orbV D E n₀ c - ∑ a, ⟪corb D E U₁ a, orbV D E n₀ c⟫_ℂ • corb D E U₁ a‖ ≤
      √(2 * s ^ 2) := fun c => by
    calc _ = √(‖orbV D E n₀ c - ∑ a, ⟪corb D E U₁ a, orbV D E n₀ c⟫_ℂ • corb D E U₁ a‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [rest_corb horth c]; exact hrest c)
  have hθ : orbErr (amp1 D) Δ E 0 n₀ + Nch m n₀ * √(2 * s ^ 2) *
      (4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E) ≤ thErr m n₀ Δ E v s := by
    have h3 : orbErr (amp1 D) Δ E 0 n₀ ≤ 2 * v * (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1)) := by
      rw [orbErr, mul_zero, zero_div, add_zero]
      exact mul_le_mul_of_nonneg_right ((sum_amp1_le D).trans (by linarith)) (by positivity)
    rw [thErr]; linarith
  have hθ0 : 0 ≤ thErr m n₀ Δ E v s := by rw [thErr]; positivity
  -- the static matrix
  have hTm : ‖keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)) -
      keep K (statH h U₁ (gram D E n₀) (emom D E n₀))‖ ≤ g * δ / 64 := by
    have e : keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)) -
        keep K (statH h U₁ (gram D E n₀) (emom D E n₀)) =
        keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀) - statH h U₁ (gram D E n₀) (emom D E n₀)) :=
      by ext i j; simp [keep]
    rw [e]
    refine (norm_keep_le K _).trans ?_
    refine (statH_sub_le h (u := 2 * ue) (γ := γ) (κ := cb * ε + c₀ * ε) (by linarith) hγ1 hUe
      hU₁e (fun c c' => (norm_gram_le hD hε1 hΔ hE0 c c').trans hgr)
      (fun c c' => (norm_emomΓ_le hi hp h0 hΔ hE c c').trans hem)
      (fun c c' => (norm_emom_le hD hε1 hΔ hE0 c c').trans hem) (by positivity)
      (fun a c => by rw [norm_sub_rev]; linarith [hdU' a c, mul_nonneg hc₀0 hε0.le])
      (fun c c' => by rw [norm_sub_rev]; linarith [hgd c c', mul_nonneg hcb0 hε0.le])
      (fun c c' => by rw [norm_sub_rev]; linarith [hed c c', mul_nonneg hcb0 hε0.le])).trans ?_
    calc _ = cc * ε := by rw [hcc]; ring
      _ ≤ _ := kc
  -- the swap steps
  have hsw : ∀ o', ‖HS (fun p => |D.ε p|) (gamp D E n₀)
      (swapStep U hu hU (part B o') o' (part_par B o')) - HS (fun p => |D.ε p|) (gamp D E n₀)
      (swapStep U₁ hu hU₁ (part B o') o' (part_par B o'))‖ ≤
        2 * u⁻¹ * (Nch m n₀ * (M * (cb * ε * (Bm * v)))) := by
    intro o'
    refine (norm_swap_sub_le _ _ hu hU hU₁ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h3 : ∀ c a, ‖U a c - U₁ a c‖ * √(∑ p, ‖gamp D E n₀ c p‖ ^ 2) ≤ cb * ε * (Bm * v) := by
      intro c a
      refine mul_le_mul (by rw [norm_sub_rev]; exact hdU' a c) ?_ (Real.sqrt_nonneg _) (by positivity)
      refine (sqrt_gamp_le hD.1 hΔ hE0 c).trans ?_
      rw [hBm]; exact mul_le_mul_of_nonneg_left hDv (by positivity)
    refine (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => h3 c a).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the rule
  have hc := hq L D ε hD
  rw [← hBm] at hc
  have hη0 : 0 ≤ Bm ^ 2 * εq + Cq Bm (2 * Bm / Δ) Δ T * ε := by
    have : 0 ≤ Cq Bm (2 * Bm / Δ) Δ T := by rw [Cq]; have := hu.le; positivity
    positivity
  have hηZ : (Bm ^ 2 * εq + Cq Bm (2 * Bm / Δ) Δ T * ε) * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 ≤
      δ / 64 := by
    have h3 : Cq Bm (2 * Bm / Δ) Δ T * ε * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 = ce * ε := by
      rw [hce]; ring
    rw [hBm] at h3 ⊢
    linarith [hεq, ke]
  have hκw : 2 * u⁻¹ * (Nch m n₀ * (M * (cb * ε * (Bm * v)))) * (Real.pi / 2 * u) ≤ δ / 32 := by
    calc _ = cd * ε := by rw [hcd]; field_simp
      _ ≤ _ := kd
  obtain ⟨hτθ, hsmall, htot⟩ := budget (a := Λ + E * K + v) (ζ := g * δ / 64) hδ hδ2 hg
    (by linarith) ht htT hθ0 (by positivity) hW le_rfl hη0 (sq_nonneg _) hηZ hκw
  obtain ⟨-, hbound⟩ := ground_error hB' hDh hh hχ (by rw [hDh]; exact hχ0) hG hg hP₀ hA hB ht htT
    hℓ hK hK0 hu hU hU₁ horth (Real.sqrt_nonneg _) hζ' hθ hTm hl hP hτθ hsmall hη0 hc hsw
  exact hbound.trans htot

end ImpurityComplexity.Quench
