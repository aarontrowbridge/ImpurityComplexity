import ImpurityComplexity.GroundClusterTheorem
import ImpurityComplexity.BitGroundWeights

/-!
# The cost of Theorem 2 for clusters

`theorem_two_cluster_bits`, `theorem_two_cluster_cost`: the programs of `theorem_two_bits'` and
`theorem_two_cost` give the ground-state correlators of all discrete baths close enough to `Γ`
whose ground space is a cluster with gap `g` and a width of at most `c min(1, g) δ / (X log X)`,
`X = (2 + T + 1/g)/δ`. The instances are all even impurity Hamiltonians `0 ≤ h ≤ Λ`, contractions
`A`, `B` and times in `[0, T]`; the inputs are the data of the bath at the nodes, `E`, `π`, the
entries of `h`, `A`, `B` and the times. `cluster_power_close` bounds the error of the power
method.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Thermofield Exchange DiscreteModel Arith ComplexConjugate Power GappedHam Sectorial
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

universe u
variable {m M n₀ : ℕ}

section close
variable {Δ E Λ Λ₀ : ℝ} {K : ℕ} {h : IOp m}

/-- **The computed static matrix and the power method, for clusters.** The hypotheses of
    `cluster_close` for rows `U'`, overlaps `G'` and Hermitian energies `W'` within `ε₁` of
    the exact ones, and a shift `c ≥ 2‖T‖ + g` for the computed static matrix `T`. The state of the
    power method with `r` steps gives the correlator up to
    `2δ + 8π N M (1+2/E)^n₀ v ε₁ + 2 r g δ/c + 3 d e^{-r g/(3c)}`. -/
theorem cluster_power_close {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hi : MeasureTheory.Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {T g δ : ℝ} (hΛ₀ : 0 ≤ Λ₀) (hΛ : Λ₀ + (Λ₀ + 1) * (E / Δ) ≤ Λ) (hT : 0 ≤ T)
    (hg : 0 < g) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {s b : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hb : 1 ≤ b) (hO : OrbData (gramΓ Γ E n₀) U (s ^ 2) b) {u : ℝ} (hu : 0 < u)
    (hu2 : 2 * Nch m n₀ * b ≤ u) {U' : Matrix (Fin M) (Fin (Nch m n₀)) ℂ}
    (hU' : ∀ c, ∑ a, ‖U' a c‖ ≤ u) {G' W' : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ}
    (hWh : W'.IsHermitian) {ε₁ : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hUU : ∀ a c, ‖U' a c - U a c‖ ≤ ε₁) (hGG : ∀ c c', ‖G' c c' - gramΓ Γ E n₀ c c'‖ ≤ ε₁)
    (hWW : ∀ c c', ‖W' c c' - emomΓ Γ E n₀ c c'‖ ≤ ε₁)
    (hsT : statC m M n₀ E (vΓ Γ) b * ε₁ ≤ g * δ / 64)
    {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hK : cutoffConst Δ E Λ (vΓ Γ) * (ℓ / Real.log ℓ) ≤ K) (hK0 : 0 < K)
    (hW : ((1 + vΓ Γ * T) + (Λ + E * K + vΓ Γ) / g) *
      (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) ≤ δ / 64)
    (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef)
    (h2 : ((Λ₀ : ℂ) • 1 - h).PosSemidef) {q : List (ℂ × ℂ)} {εq : ℝ} (hεq0 : 0 ≤ εq)
    (hq : ∀ (L : ℕ) (D : DiscreteModel m L) (ε' : ℝ), Approx D Γ Δ E ε' →
      Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T
        (((1 + 2 / E) ^ n₀) ^ 2 * εq + Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T * ε'))
    (hεq : ((1 + 2 / E) ^ n₀) ^ 2 * εq * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 ≤ δ / 128)
    {c : ℝ} (hc : 2 * ‖keep K (statH h U' G' W')‖ + g ≤ c) (r : ℕ) :
    ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h → Approx D Γ Δ E ε →
      ∀ P₀ e₀ w, IsCluster (op D.Ham) P₀ e₀ w g →
      Narrow Δ Λ₀ (vΓ Γ) (Λ + E * K + vΓ Γ) g δ w → P₀ ≠ 0 →
      ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ (t : ℝ) (ht : 0 ≤ t), t ≤ T →
        ‖corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E K U' hu hU' h hh
          (fill K (powState c (keep K (statH h U' G' W')) r)) A B ht‖ ≤
          2 * δ + 8 * Real.pi * (Nch m n₀ * M) * ((1 + 2 / E) ^ n₀ * vΓ Γ) * ε₁ +
            (2 * r * g * δ / c +
              3 * Fintype.card (Kept m M K) * Real.exp (-(r * g / (3 * c)))) := by
  set ζ₀ := g * δ / 64 with hζ₀def
  have hζ₀ : 0 < ζ₀ := by positivity
  set Tm := keep K (statH h U' G' W') with hTmdef
  set ζT := statC m M n₀ E (vΓ Γ) b * ε₁ with hζT
  set ρ := (Λ + E * K + vΓ Γ) * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) + (ζ₀ + ζT) with hρ
  have hTh : Tm.IsHermitian := (statH_herm h1.1 G' hWh).submatrix _
  have : Nonempty (Kept m M K) := ⟨⟨(∅, ∅), by simpa using hK0⟩⟩
  obtain ⟨l, Ph, hl, hP⟩ := exists_spectral_matrix hTh g
  have hTm : ‖Tm - keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))‖ ≤ ζT :=
    static_sub_le hi hp h0 hΔ hE hb hO.bound hε₁0 hε₁1 hUU hGG hWW K
  have hn := norm_nonneg Tm
  have hl1 := abs_le.mp (abs_lowest_le hl)
  have hc0 : 0 < c := by linarith
  have hcT : ‖Tm‖ ≤ c := by linarith
  have hcl : c / 2 ≤ c - l := by linarith
  have hcl' : c - l ≤ 3 * c / 2 := by linarith
  have hcl0 : 0 < c - l := by linarith
  -- the energies are small
  have hv1 : 1 ≤ vΓ Γ := one_le_vΓ
  have hE0 : 0 < E := hΔ.trans_le hE
  have hΛ0 : 0 ≤ Λ := by
    have : 0 ≤ (Λ₀ + 1) * (E / Δ) := by positivity
    linarith
  have hθ0 : 0 ≤ thErr m n₀ Δ E (vΓ Γ) s := by rw [thErr]; positivity
  have ha0 : 0 ≤ (Λ + E * K + vΓ Γ) * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) := by
    have := Real.exp_pos (-ℓ); positivity
  have haτ : (Λ + E * K + vΓ Γ) * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) ≤ g * δ / 64 := by
    have h3 : (Λ + E * K + vΓ Γ) / g * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) ≤ δ / 64 := by
      have : 0 ≤ (1 + vΓ Γ * T) * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) := by
        have := Real.exp_pos (-ℓ); positivity
      have h4 := hW
      rw [add_mul] at h4
      linarith
    have e : (Λ + E * K + vΓ Γ) * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) =
        g * ((Λ + E * K + vΓ Γ) / g * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s)) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hg.ne']
    rw [e]
    have := mul_le_mul_of_nonneg_left h3 hg.le
    linarith
  have hζT0 : 0 ≤ ζT := (norm_nonneg _).trans hTm
  have hρ0 : 0 ≤ ρ := by positivity
  have hρg : 7 * ρ ≤ g := by
    have : g * δ ≤ g * (1 / 2) := mul_le_mul_of_nonneg_left hδ2.le hg.le
    linarith
  -- the power method
  have htr := trace_pow_ge hTh hl hcT r
  have htr0 : ((((c : ℂ) • 1 - Tm) ^ r).trace) ≠ 0 := by
    rw [htr.2]
    have : 0 < (c - l) ^ r := pow_pos hcl0 r
    exact_mod_cast (this.trans_le htr.1).ne'
  obtain ⟨hσ0, hσ1⟩ := powState_density (sub_psd hTh hcT) r htr0
  set ηs := 28 * r * ρ / c + 3 * Fintype.card (Kept m M K) * Real.exp (-(r * g / (3 * c)))
    with hηs
  have hηs0 : 0 ≤ ηs := by positivity
  have hσ' : (∀ ψ, op Ph ψ = ψ → (⟪ψ, op Tm ψ⟫_ℂ).re ≤ (l + 7 * ρ) * ‖ψ‖ ^ 2) →
      ∀ X, ‖((powState c Tm r - Ph.trace⁻¹ • Ph) * X).trace‖ ≤ ηs * ‖X‖ := by
    intro hw X
    refine (power_close' hTh hl hP hcT hw (by linarith) (by linarith)
      (by linarith) r X).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
    have k1 : 2 * r * (7 * ρ) / (c - l) ≤ 28 * r * ρ / c := by
      rw [div_le_div_iff₀ hcl0 hc0]
      have : 0 ≤ (r : ℝ) * ρ := by positivity
      nlinarith
    have k2 : Real.exp (-(r * (l + g / 2 - l) / (c - l))) ≤ Real.exp (-(r * g / (3 * c))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [div_le_div_iff₀ (by positivity) hcl0]
      have : 0 ≤ (r : ℝ) * g := by positivity
      nlinarith
    have k3 := mul_le_mul_of_nonneg_left k2
      (by positivity : (0 : ℝ) ≤ 3 * Fintype.card (Kept m M K))
    linarith
  have hsT' : ζT ≤ g / 24 := by
    have : g * δ ≤ g * (1 / 2) := mul_le_mul_of_nonneg_left hδ2.le hg.le
    linarith
  obtain ⟨ε, hε, H⟩ := cluster_close hi hp h0 hΔ hE hΛ₀ hΛ hT hg hδ hδ2 hs hs1 hb hO hu hu2 hU'
    hε₁0 hUU hℓ hK hK0 hW hh h1 h2 hTm hsT' hl hP hσ0 hσ1 hηs0 hσ' hεq0 hq hεq
  refine ⟨ε, hε, fun L D hD hA P₀ e₀ w hG hw hP0 A B hA1 hB1 t ht htT =>
    (H L D hD hA P₀ e₀ w hG hw hP0 A B hA1 hB1 t ht htT).trans ?_⟩
  have k1 : 16 * ζT / g ≤ δ / 4 := by rw [div_le_iff₀ hg]; linarith
  have k2 : 28 * r * ρ / c ≤ 2 * r * g * δ / c := by
    refine div_le_div_of_nonneg_right ?_ hc0.le
    have : ρ ≤ 3 * (g * δ / 64) := by linarith
    have : 0 ≤ (r : ℝ) * g * δ := by positivity
    calc 28 * r * ρ ≤ 28 * r * (3 * (g * δ / 64)) := by gcongr
      _ = 84 / 64 * (r * g * δ) := by ring
      _ ≤ 2 * r * g * δ := by linarith
  clear_value ζT ρ ηs ζ₀
  linarith

end close

variable {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- The instances: `h` even with `0 ≤ h ≤ Λ`, contractions `A`, `B` and times in `[0, T]`. A time
    `t < 0` is the instance `h`, `B†`, `A†`, `-t` with a complex conjugation of the result
    (`corr_neg`). -/
structure ClusterFam {Ω : Type*} (Λ T : ℝ) (h A B : Ω → IOp m) (t : Ω → ℝ) : Prop where
  even : ∀ ω, HasPar (parity (Fin m)) (h ω) false
  pos : ∀ ω, (h ω).PosSemidef
  le : ∀ ω, ((Λ : ℂ) • 1 - h ω).PosSemidef
  A_le : ∀ ω, ‖A ω‖ ≤ 1
  B_le : ∀ ω, ‖B ω‖ ≤ 1
  t_nonneg : ∀ ω, 0 ≤ t ω
  t_le : ∀ ω, t ω ≤ T

set_option maxHeartbeats 4000000 in
/-- `theorem_two_cluster_bits` for `g ≤ 1`. -/
theorem cluster_bits_weights {S : Finset ℝ} {σ Cs r a : ℝ} (G : IsSectorial Γ S σ Cs r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → g ≤ 1 → 0 < δ → δ < 1 / 2 →
      ∃ (n₀ M k : ℕ) (q : List (ℂ × ℂ)),
        (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
        (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
        (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
        GoodNodes S σ (((2 + T + 1 / g) / δ) ^ K) q ∧
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
          ((2 + T + 1 / g) / δ) ^ K ∧
        (∀ p ∈ q, ‖p.2‖ ≤ ((2 + T + 1 / g) / δ) ^ K ∧
          ∀ α α', ‖Γ p.1 α α'‖ ≤ ((2 + T + 1 / g) / δ) ^ K) ∧
        ∀ (Ω : Type u) (h A B : Ω → IOp m) (t : Ω → ℝ), ClusterFam Λ T h A B t →
          ∃ (z : Ω → ℂ) (n b : ℕ), BitComputes (groundIn Γ q E h A B t) {z} n b δ ∧
            (n : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K ∧
            (b : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K * (1 + K * Real.log ((2 + T + 1 / g) / δ)) ∧
            (∀ x ∈ groundIn Γ q E h A B t, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            ∀ ω, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h ω → Approx D Γ Δ E ε →
              ∀ P₀ e₀ w, IsCluster (op D.Ham) P₀ e₀ w g →
                w ≤ c * g * δ / ((2 + T + 1 / g) / δ * Real.log ((2 + T + 1 / g) / δ)) → P₀ ≠ 0 →
                ‖corr D.Ham (imp (A ω)) (imp (B ω)) P₀ (t ω) - z ω‖ ≤ 2 * δ := by
  have hi := integrable_sectorial G
  have hE0 : 0 < E := hΔ.trans_le hE
  have hv1 : 1 ≤ vΓ Γ := one_le_vΓ
  have hv0 : 0 ≤ vΓ Γ := zero_le_one.trans hv1
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ', Λ + (Λ + 1) * (E / Δ) = Λ' := ⟨_, rfl⟩
  have hΛ'0 : 0 ≤ Λ' := by rw [← hΛ']; positivity
  have hΛΛ' : Λ ≤ Λ' := by
    have : 0 ≤ (Λ + 1) * (E / Δ) := by positivity
    linarith
  obtain ⟨Kq, hKq, hrule⟩ := quadrature_bits G
  obtain ⟨a₀, ha₀⟩ := Quench.logX_N (m := m) hΔ hE hΛ'0 hv0
  obtain ⟨c₀, hc₀1, hc₀⟩ := exists_c₀ (A := 96 * (23 + (m : ℝ)) + 32 + 192 * |a₀| + 96)
    (B := 96 * |a₀|) (by positivity) (by positivity)
  let C : GConst := ⟨m, Δ, E, Λ', vΓ Γ, Kq, c₀, hΔ, hE, hΛ'0, hv1, hKq, hc₀1⟩
  have hpow : ∀ T g δ, Dom T g δ → 96 * C.Lp T g δ + 32 ≤ C.c₀ * gX T g δ := fun T g δ hd => by
    refine (C.Lp_le hd ha₀).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [hd.four_le])
  obtain ⟨c₁, hc₁⟩ := C.logX_n0
  obtain ⟨c₂, hc₂⟩ := C.logX_k
  obtain ⟨c₃, hc₃⟩ := C.logX_lq
  obtain ⟨K₇, hK₇0, hK₇⟩ := C.sec_count
  obtain ⟨dF, hdF⟩ := C.powX_bitF K₇
  set K₀ := |dF| + 1 with hK₀
  have hK₀1 : 1 ≤ K₀ := by rw [hK₀]; linarith [abs_nonneg dF]
  obtain ⟨kc, hkc⟩ := gcount_poly (m := m) (K := K₀)
  have hKq' : 0 ≤ Kq * c₃ ^ 2 := by positivity
  refine ⟨|c₁| + |c₂| + Kq * c₃ ^ 2 + kc + 20 * K₀ + 12, widthC Δ E Λ Λ' (vΓ Γ) |c₂| / c₀,
    by positivity, div_pos (widthC_pos hΔ hE0.le hΛ'0 hv0 (abs_nonneg _)) (by linarith),
    fun T g δ hT hg hg1 hδ hδ2 => ?_⟩
  have hd : Dom T g δ := ⟨hT, hg, hδ, hδ2⟩
  have hX4 := hd.four_le
  have hx1 := hd.one_le
  have pw : ∀ {K' c y : ℝ}, c ≤ K' → y ≤ Real.exp (c * lxg T g δ) → y ≤ gX T g δ ^ K' := by
    intro K' c y hc hy
    refine hy.trans ?_
    have e : gX T g δ ^ K' = Real.exp (K' * lxg T g δ) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]; rfl
    rw [e]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by linarith))
  set X := gX T g δ with hXdef
  have hX0 : 0 < X := by linarith
  set Xk := X ^ K₀ with hXk
  have hXXk : X ≤ Xk := by
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ X ^ K₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) hK₀1
  have hXk4 : 4 ≤ Xk := hX4.trans hXXk
  have hXk1 : 1 ≤ Xk := by linarith
  have hFX : C.bitF K₇ T g δ ≤ Xk := pw ((le_abs_self dF).trans (by linarith)) (hdF T g δ hd)
  unfold GConst.bitF at hFX
  have hB1 : 1 ≤ C.B T g δ := C.B_one
  have hb1 := C.b_one hd
  have hgam := C.gam_one (T := T) (g := g) (δ := δ)
  have hsB := C.sB_nonneg hd
  have hlq0 := C.lq_nonneg hd
  have hE1 : (0 : ℝ) ≤ 2 / E := by positivity
  have hgG0 : 0 ≤ C.gG T g δ := by
    have := C.B_one (T := T) (g := g) (δ := δ); have := C.hKq; have := C.hΛ
    unfold GConst.gG; positivity
  have hTu0 : 0 ≤ T + Real.pi / 2 * C.u T g δ := by positivity
  have n1 : (0 : ℝ) ≤ (C.N T g δ : ℝ) + 1 := by positivity
  have n2 : (0 : ℝ) ≤ 2 ^ C.N T g δ := by positivity
  have n3 : 0 ≤ C.Kq * C.lq T g δ ^ 2 := by have := C.hKq; positivity
  have n4 : (0 : ℝ) ≤ C.n0 T g δ := Nat.cast_nonneg _
  have n5 : (0 : ℝ) ≤ C.kN T g δ := Nat.cast_nonneg _
  have n6 : (0 : ℝ) ≤ C.kp T g δ := Nat.cast_nonneg _
  have n7 := (Real.exp_pos (K₇ * lxg T g δ)).le
  have n10 : 0 ≤ 4 * (1 / δ) := by positivity
  have n11 := (Real.exp_pos (C.Kq * C.lq T g δ)).le
  have n15 : (0 : ℝ) ≤ C.u T g δ := Nat.cast_nonneg _
  have n16 : (0 : ℝ) ≤ C.rN T g δ := Nat.cast_nonneg _
  have n17 : (0 : ℝ) ≤ C.R T g δ := Nat.cast_nonneg _
  have n19 : (0 : ℝ) ≤ 3 ^ C.kN T g δ := by positivity
  have n20 : 0 ≤ 1 / g := by positivity
  have n22 : 0 ≤ C.E + (1 + 2 / C.E) + (C.Λ + 1) + 2 ^ C.m + (C.m + C.m + 1) := by
    have := C.hΛ; show 0 ≤ E + (1 + 2 / E) + (Λ' + 1) + 2 ^ m + (m + m + 1); positivity
  have bN : (C.N T g δ : ℝ) + 1 ≤ Xk := by linarith
  have b2N : (2 : ℝ) ^ C.N T g δ ≤ Xk := by linarith
  have bL0 : C.Kq * C.lq T g δ ^ 2 ≤ Xk := by linarith
  have bn0 : (C.n0 T g δ : ℝ) ≤ Xk := by linarith
  have bkN : (C.kN T g δ : ℝ) ≤ Xk := by linarith
  have bkp : (C.kp T g δ : ℝ) ≤ Xk := by linarith
  have bNs0 : Real.exp (K₇ * lxg T g δ) ≤ Xk := by linarith
  have bgG : C.gG T g δ ≤ Xk := by linarith
  have bTu : T + Real.pi / 2 * C.u T g δ ≤ Xk := by linarith
  have bδ : 4 * (1 / δ) ≤ Xk := by linarith
  have bRn : Real.exp (C.Kq * C.lq T g δ) ≤ Xk := by linarith
  have bB : C.B T g δ ≤ Xk := by linarith
  have bgam : C.gam T g δ ≤ Xk := by linarith
  have bb : C.b T g δ + 1 ≤ Xk := by linarith
  have bu : (C.u T g δ : ℝ) ≤ Xk := by linarith
  have brN : (C.rN T g δ : ℝ) ≤ Xk := by linarith
  have bR : (C.R T g δ : ℝ) ≤ Xk := by linarith
  have bsB : 2 * C.sB T g δ + 2 ≤ Xk := by linarith
  have b3 : (3 : ℝ) ^ C.kN T g δ ≤ Xk := by linarith
  have bg : 1 / g ≤ Xk := by linarith
  have bC : E + (1 + 2 / E) + (Λ' + 1) + 2 ^ m + (m + m + 1) ≤ Xk := by
    show C.E + (1 + 2 / C.E) + (C.Λ + 1) + 2 ^ C.m + (C.m + C.m + 1) ≤ Xk; linarith
  have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
  have hm2 : (0 : ℝ) ≤ m + m + 1 := by positivity
  have bE : E ≤ Xk := by linarith only [bC, hE1, hΛ'0, h2m, hm2]
  have bE1 : 1 + 2 / E ≤ Xk := by linarith only [bC, hE0, hΛ'0, h2m, hm2]
  have bΛ : Λ' + 1 ≤ Xk := by linarith only [bC, hE0, hE1, h2m, hm2]
  have b2m : (2 : ℝ) ^ m ≤ Xk := by linarith only [bC, hE0, hE1, hΛ'0, hm2]
  have bm : (m : ℝ) + m + 1 ≤ Xk := by linarith only [bC, hE0, hE1, hΛ'0, h2m]
  clear n1 n2 n3 n4 n5 n6 n7 n10 n11 n15 n16 n17 n19 n20 n22 hFX bC
  obtain ⟨hℓ4, hs0, hs1, -, -, hW, -⟩ := small_params (m := m) hΔ hE hΛ'0 hv0 (C.dom_dr hd)
  have hk0 : 0 < C.k T g δ := by
    have := one_le_cutoffConst hΔ hE hΛ'0 hv0
    have := one_le_div_log hℓ4
    exact Nat.ceil_pos.mpr (by positivity)
  set n₀ := C.n0 T g δ with hn₀
  set N := C.N T g δ with hN
  obtain ⟨heq0, heq1, heqG, heqG', heqW, heqZ⟩ := C.eq_bounds hd
  obtain ⟨q, hql, hgood, hmass, hwb, hq4⟩ := hrule (C.eq T g δ) heq0 heq1
  have hql' : (q.length : ℝ) ≤ C.Kq * C.lq T g δ ^ 2 := hql
  have hrq : ∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤
      C.eq T g δ := fun F hF => (hq4 F hF).2
  have he1 := C.e1_pos hd
  obtain ⟨he11, hsc, hpi⟩ := C.e1_bounds hd
  obtain ⟨M, p, hMN, -, horb⟩ := orb_compute
    (gramΓ_posSemidef hi hp h0 hΔ hE (n₀ := n₀)) (ϑ := C.s T g δ ^ 2)
    (pow_pos (C.s_pos hd) 2) (pow_le_one₀ (C.s_pos hd).le (C.s_le hd))
  have hGG : ∀ c c', ‖ruleGram Γ q E n₀ c c' - gramΓ Γ E n₀ c c'‖ ≤
      C.B T g δ ^ 2 * C.eq T g δ := fun c c' => by
    have := ruleGram_close hi hp h0 hΔ hE hrq c c'
    rwa [show (1 + 2 / E) ^ (2 * n₀) = C.B T g δ ^ 2 from C.B_sq] at this
  have hγ : ∀ c c', ‖gramΓ Γ E n₀ c c'‖ ≤ C.B T g δ ^ 2 * C.v ^ 2 := fun c c' => by
    have := norm_gramΓ_le hi hp h0 hΔ hE (n₀ := n₀) c c'
    rwa [show (1 + 2 / E) ^ (2 * n₀) = C.B T g δ ^ 2 from C.B_sq] at this
  obtain ⟨U, hO, hUU⟩ := horb (ruleGram Γ q E n₀) _ _ (C.e1 T g δ) (C.rN T g δ)
    (C.kN T g δ) hγ hGG he1 (by linarith) heqG C.rN_sq (C.kN_spec hd)
  have hOb : ∀ a c, ‖U a c‖ ≤ C.b T g δ := hO.bound
  set G' := ruleGram Γ q E n₀ with hG'
  set W' := herm (ruleEmom Γ q E n₀ (C.R T g δ)) with hW'
  set U' := nsRows p (C.rN T g δ) (C.kN T g δ) G' with hU'
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hWW : ∀ c c', ‖W' c c' - emomΓ Γ E n₀ c c'‖ ≤ C.e1 T g δ := by
    refine herm_sub_le (emomΓ_isHermitian hi hp h0 hΔ hE) fun c c' => ?_
    have := ruleEmom_close hi hp h0 hΔ hE hrq (n₀ := n₀) (C.R_one (T := T) (g := g) (δ := δ)) c c'
    rw [show (1 + 2 / E) ^ (2 * n₀) = C.B T g δ ^ 2 from C.B_sq] at this
    exact this.trans heqW
  have hU'b : ∀ a c, ‖U' a c‖ ≤ C.b T g δ + 1 := fun a c => by
    have := norm_sub_norm_le (U' a c) (U a c)
    linarith [hOb a c, hUU a c]
  have egam : C.gam T g δ = (1 + C.E) * (C.B T g δ ^ 2 * C.v ^ 2) + 1 := by
    rw [GConst.gam, gamC, C.B_sq]
  have hBv : 0 ≤ C.B T g δ ^ 2 * C.v ^ 2 := by positivity
  have hG'e : ∀ c c', ‖G' c c'‖ ≤ C.B T g δ ^ 2 * C.v ^ 2 + 1 := fun c c' => by
    have := norm_sub_norm_le (G' c c') (gramΓ Γ E n₀ c c')
    linarith [hGG c c', hγ c c', heqG']
  have hG'b : ∀ c c', ‖G' c c'‖ ≤ C.gam T g δ := fun c c' => by
    have : 0 ≤ C.E * (C.B T g δ ^ 2 * C.v ^ 2) := by have := hE0; positivity
    linarith [hG'e c c']
  have hEmb : ∀ c c', ‖ruleEmom Γ q E n₀ (C.R T g δ) c c'‖ ≤ C.gam T g δ := fun c c' => by
    have h1 := ruleEmom_close hi hp h0 hΔ hE hrq (n₀ := n₀) (C.R_one (T := T) (g := g) (δ := δ))
      c c'
    rw [show (1 + 2 / E) ^ (2 * n₀) = C.B T g δ ^ 2 from C.B_sq] at h1
    have h2 := norm_emomΓ_le hi hp h0 hΔ hE (n₀ := n₀) c c'
    rw [show (1 + 2 / E) ^ (2 * n₀) = C.B T g δ ^ 2 from C.B_sq] at h2
    have := norm_sub_norm_le (ruleEmom Γ q E n₀ (C.R T g δ) c c') (emomΓ Γ E n₀ c c')
    have : E * C.B T g δ ^ 2 * vΓ Γ ^ 2 = C.E * (C.B T g δ ^ 2 * C.v ^ 2) := by
      show E * C.B T g δ ^ 2 * vΓ Γ ^ 2 = E * (C.B T g δ ^ 2 * vΓ Γ ^ 2); ring
    linarith [h1.trans heqW]
  have hW'b : ∀ c c', ‖W' c c'‖ ≤ C.gam T g δ := norm_herm_entry_le hEmb
  have hAh : ‖herm (G'.submatrix p p)‖ ≤ (C.rN T g δ : ℝ) ^ 2 := by
    refine (norm_herm_le _).trans ((norm_le_entries (x := C.B T g δ ^ 2 * C.v ^ 2 + 1)
      fun i j => hG'e (p i) (p j)).trans ?_)
    rw [Fintype.card_fin]
    have h1 : (M : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hMN']) 2
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (C.rN_sq (T := T) (g := g) (δ := δ))
  have hu := C.u_ge (T := T) (g := g) (δ := δ)
  have hu0 : 0 < (C.u T g δ : ℝ) := by
    have : 0 < 2 * ((N : ℝ) + 1) * (C.b T g δ + 1) := by positivity
    linarith
  have hu2 : 2 * (N : ℝ) * C.b T g δ ≤ C.u T g δ := by
    have : 2 * (N : ℝ) * C.b T g δ ≤ 2 * ((N : ℝ) + 1) * (C.b T g δ + 1) := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    linarith
  have hUs : ∀ c, ∑ a, ‖U' a c‖ ≤ (C.u T g δ : ℝ) := fun c => by
    calc ∑ a, ‖U' a c‖ ≤ ∑ _a : Fin M, (C.b T g δ + 1) := Finset.sum_le_sum fun a _ => hU'b a c
      _ = M * (C.b T g δ + 1) := by simp; ring
      _ ≤ N * (C.b T g δ + 1) := mul_le_mul_of_nonneg_right hMN' (by linarith)
      _ ≤ 2 * ((N : ℝ) + 1) * (C.b T g δ + 1) := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ N + 2) (by linarith : 0 ≤ C.b T g δ + 1)
        linarith
      _ ≤ _ := hu
  have hS0 := G.zero_mem; have hσ0 := G.σ_pos; have hσ1 := G.σ_le
  have hlx : 0 ≤ lxg T g δ := by linarith
  have hlxe : Real.log ((2 + T + 1 / g) / δ) = lxg T g δ := rfl
  have hmass0 : 0 ≤ mass Γ q := List.sum_nonneg fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; positivity
  have hgen : ∀ {h : IOp m}, ‖h‖ ≤ Λ' →
      genB Λ' q.length m (Nch m n₀) (Real.exp (Kq * C.lq T g δ)) ((1 + 2 / E) ^ n₀) (mass Γ q) ≤
        C.gG T g δ := fun _ => C.gG_le hd hql' hmass0 hmass
  have hNs : (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) (C.k T g δ)) : ℝ)
      ≤ Real.exp (K₇ * lxg T g δ) := by
    have h1 := card_sec_le (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) (C.k T g δ)
    have hO' : Fintype.card (Occ m M) = 2 ^ m * 2 ^ M := by
      simp only [Occ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    have hL : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
      rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hO', hL] at h1
    exact (Nat.cast_le.mpr h1).trans (hK₇ T g δ hd M q.length hMN hql')
  have hkc0 : (0 : ℝ) ≤ kc := Nat.cast_nonneg _
  have hXK : ∀ a : ℝ, a ≤ |c₁| + |c₂| + Kq * c₃ ^ 2 + kc + 20 * K₀ + 12 →
      X ^ a ≤ X ^ (|c₁| + |c₂| + Kq * c₃ ^ 2 + kc + 20 * K₀ + 12) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) ha
  have hK0X : Xk ≤ X ^ (|c₁| + |c₂| + Kq * c₃ ^ 2 + kc + 20 * K₀ + 12) :=
    hXK K₀ (by linarith [abs_nonneg c₁, abs_nonneg c₂])
  have hW1 : 1 ≤ Xk := hXk1
  have hWq : ∀ p ∈ q, ‖p.2‖ ≤ Xk ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ Xk := fun p hp =>
    ⟨(hwb p hp).1.trans bRn, fun α α' =>
      (norm_apply_le_l2_opNorm _ α α').trans ((hwb p hp).2.2.trans bRn)⟩
  set W : ℝ := Xk with hWdef
  refine ⟨n₀, M, C.k T g δ, q, ?_, hMN, ?_, ?_, fun p hp => ⟨(hgood p hp).1, (hgood p hp).2.1,
    (hgood p hp).2.2.trans (bRn.trans hK0X)⟩, (hNs.trans bNs0).trans hK0X,
    fun p hp => ⟨(hWq p hp).1.trans hK0X, fun α α' => ((hWq p hp).2 α α').trans hK0X⟩,
    fun Ω h A B t hF => ?_⟩
  · rw [hlxe]
    refine (hc₁ T g δ hd).trans (mul_le_mul_of_nonneg_right ?_ hlx)
    linarith [le_abs_self c₁, abs_nonneg c₂]
  · rw [hlxe]
    refine (hc₂ T g δ hd).trans (mul_le_mul_of_nonneg_right ?_ hlx)
    linarith [le_abs_self c₂, abs_nonneg c₁]
  · rw [hlxe]
    have h1 : C.lq T g δ ≤ c₃ * lxg T g δ := hc₃ T g δ hd
    have h2 : C.lq T g δ ^ 2 ≤ (c₃ * lxg T g δ) ^ 2 := pow_le_pow_left₀ hlq0 h1 2
    calc (q.length : ℝ) ≤ Kq * C.lq T g δ ^ 2 := hql'
      _ ≤ Kq * (c₃ * lxg T g δ) ^ 2 := mul_le_mul_of_nonneg_left h2 hKq.le
      _ = Kq * c₃ ^ 2 * lxg T g δ ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        linarith [abs_nonneg c₁, abs_nonneg c₂]
  obtain ⟨heven, hpos, hle, hA, hB, ht, htT⟩ := hF
  have hhΛ : ∀ ω, ‖h ω‖ ≤ Λ' := fun ω => (norm_of_psd (hpos ω) (hle ω)).trans hΛΛ'
  have hne : Nonempty (Kept m M (C.k T g δ)) := ⟨⟨(∅, ∅), by simpa using hk0⟩⟩
  set cq : ℚ := (C.c T g δ : ℚ) with hcq
  have hcR : ((cq : ℚ) : ℝ) = (C.c T g δ : ℝ) := by rw [hcq]; exact Rat.cast_natCast _
  have hcge := C.c_ge (T := T) (g := g) (δ := δ)
  have hkeep : ∀ ω, ‖keep (C.k T g δ) (statH (h ω) U' G' W')‖ ≤ C.sB T g δ := fun ω =>
    C.keep_le hd hMN (hhΛ ω) hU'b hG'b hW'b _
  have hTc : ∀ ω, 2 * ‖keep (C.k T g δ) (statH (h ω) U' G' W')‖ + g ≤ ((cq : ℚ) : ℝ) :=
    fun ω => by rw [hcR]; linarith only [hkeep ω, hcge]
  have hc' : ∀ ω, ‖keep (C.k T g δ) (statH (h ω) U' G' W')‖ + g ≤ ((cq : ℚ) : ℝ) :=
    fun ω => by linarith only [hTc ω, norm_nonneg (keep (C.k T g δ) (statH (h ω) U' G' W'))]
  have hTh : ∀ ω, (keep (C.k T g δ) (statH (h ω) U' G' W')).IsHermitian := fun ω =>
    (statH_herm (hpos ω).1 G' (herm_isHermitian _)).submatrix _
  have hps : ∀ ω, _ := fun ω => pow_state (hTh ω) (c := ((cq : ℚ) : ℝ))
    (by rw [hcR]; linarith only [hkeep ω, hcge, hsB, hg]) (2 ^ C.kp T g δ)
  have hgs := (norm_gens_le hS0 hσ0 hσ1 hgood hΔ hE0 (h := (0 : IOp m)) (by simpa using hΛ'0)
    (C.k T g δ) hu0 hUs).2.trans (hgen (h := 0) (by simpa using hΛ'0))
  have bc : ((cq : ℚ) : ℝ) ≤ Xk := by
    rw [hcR]
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * C.sB T g δ + g by positivity)
    have h2 : (C.c T g δ : ℝ) = (⌈2 * C.sB T g δ + g⌉₊ : ℝ) := rfl
    linarith only [h1, h2, bsB, hg1]
  have hc0 : (0 : ℝ) ≤ ((cq : ℚ) : ℝ) := by rw [hcR]; positivity
  have hdK1 : (1 : ℝ) ≤ Fintype.card (Kept m M (C.k T g δ)) := by exact_mod_cast Fintype.card_pos
  have b2M : (2 : ℝ) ^ M ≤ Xk := (pow_le_pow_right₀ (by norm_num) hMN).trans b2N
  have hdKX : (Fintype.card (Kept m M (C.k T g δ)) : ℝ) ≤ Xk * Xk := by
    have h1 : (Fintype.card (Kept m M (C.k T g δ)) : ℝ) ≤ 2 ^ m * 2 ^ M := by
      exact_mod_cast card_kept_le' m M (C.k T g δ)
    exact h1.trans (mul_le_mul b2m b2M (by positivity) (by positivity))
  set μ : ℝ := min (E / 2) g / (Fintype.card (Kept m M (C.k T g δ)) : ℝ) with hμdef
  have hmin0 : 0 < min (E / 2) g := lt_min (by positivity) hg
  have hμ0 : 0 < μ := div_pos hmin0 (by linarith only [hdK1])
  have hμle : μ ≤ min (E / 2) g := div_le_self hmin0.le hdK1
  have hμE : μ ≤ E / 2 := hμle.trans (min_le_left _ _)
  have hμg : μ ≤ g := hμle.trans (min_le_right _ _)
  have hμK : μ * (Fintype.card (Kept m M (C.k T g δ)) : ℝ) ≤ 1 := by
    rw [hμdef, div_mul_cancel₀ _ (ne_of_gt (by linarith only [hdK1]))]
    linarith only [min_le_right (E / 2) g, hg1]
  have hμ1 : μ ≤ 1 := by linarith only [hμg, hg1]
  have hXk0 : (0 : ℝ) < Xk := by linarith only [hXk1]
  have hmin : 1 / Xk ≤ min (E / 2) g := by
    refine le_min ?_ ?_
    · have h2 : 2 / E ≤ Xk := by linarith only [bE1]
      have := one_div_le_one_div_of_le (by positivity : 0 < 2 / E) h2
      rwa [one_div_div] at this
    · have := one_div_le_one_div_of_le (by positivity : 0 < 1 / g) bg
      rwa [one_div_one_div] at this
  have hμinv : 1 / μ ≤ Xk ^ 3 := by
    rw [hμdef, one_div_div, div_le_iff₀ hmin0]
    calc (Fintype.card (Kept m M (C.k T g δ)) : ℝ) ≤ Xk * Xk := hdKX
      _ = Xk ^ 3 * (1 / Xk) := by rw [mul_one_div, eq_div_iff hXk0.ne']; ring
      _ ≤ Xk ^ 3 * min (E / 2) g := mul_le_mul_of_nonneg_left hmin (by positivity)
  set Y : ℝ := C.gG T g δ * (T + Real.pi / 2 * C.u T g δ) + 3 * (3 : ℝ) ^ C.kN T g δ with hYdef
  have hY0 : 0 ≤ Y := by
    rw [hYdef]; exact add_nonneg (mul_nonneg hgG0 hTu0) (by positivity)
  have hYX : Y ≤ 4 * Xk ^ 2 := by
    have h1 : C.gG T g δ * (T + Real.pi / 2 * C.u T g δ) ≤ Xk * Xk :=
      mul_le_mul bgG bTu hTu0 hXk0.le
    have h2 : Xk ≤ Xk * Xk := le_mul_of_one_le_left hXk0.le hXk1
    have e : Xk ^ 2 = Xk * Xk := sq Xk
    linarith only [h1, h2, b3, e, hYdef]
  set Rp : ℝ := 2048 * Xk ^ 8 * (W * W) * Real.exp Y with hRp
  have hB1' : (1 + 2 / E) ^ (n₀ + 1) ≤ Xk * Xk := by
    rw [pow_succ]
    exact mul_le_mul bB bE1 (by positivity) hXk0.le
  have hβ0 : 0 ≤ C.b T g δ + 1 := by linarith only [hb1]
  have hgam0 : 0 ≤ C.gam T g δ := by linarith only [hgam]
  have bβ : C.b T g δ + 1 ≤ Xk := bb
  have bL : (q.length : ℝ) ≤ Xk := hql'.trans bL0
  have bNs : (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) (C.k T g δ)) : ℝ)
      ≤ Xk := hNs.trans bNs0
  obtain ⟨r1, r2, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := ground_reqs (B := (1 + 2 / E) ^ n₀)
    (Rn := Real.exp (Kq * C.lq T g δ)) hXk1 hW1 hΛ'0 (Real.exp_pos _).le (by positivity) hgam0 hβ0
    hc0 hgG0 hTu0 (by positivity) bE bΛ b2m bm bN hMN b2M bL bNs bR brN bu bRn bB hB1'
    (by positivity) bgam bβ bc bgG bTu hdKX le_rfl hRp
  have hSR : ∀ x ∈ groundIn Γ q E h A B t, ∀ ω, ‖x ω‖ ≤ Rp := by
    have hpu : 0 ≤ Real.pi / 2 * C.u T g δ := by positivity
    rintro x (hx | hx | hx | hx | hx | hx | hx) ω
    · rw [Set.mem_singleton_iff.mp hx]
      show ‖((t ω : ℝ) : ℂ)‖ ≤ Rp
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht ω)]
      linarith only [htT ω, bTu, hpu, r1]
    · rw [Set.mem_singleton_iff.mp hx]
      show ‖((E : ℝ) : ℂ)‖ ≤ Rp
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE0]
      linarith only [bE, r1]
    · rw [Set.mem_singleton_iff.mp hx]
      show ‖((Real.pi : ℝ) : ℂ)‖ ≤ Rp
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      linarith only [Real.pi_le_four, hXk4, r1]
    · obtain ⟨⟨i, j⟩, rfl⟩ := hx
      exact (entry_le (hhΛ ω) i j).trans (by linarith only [bΛ, r1])
    · obtain ⟨⟨i, j⟩, rfl⟩ := hx
      exact (entry_le (hA ω) i j).trans (by linarith only [hXk1, r1])
    · obtain ⟨⟨i, j⟩, rfl⟩ := hx
      exact (entry_le (hB ω) i j).trans (by linarith only [hXk1, r1])
    · obtain ⟨p, hp, hx | hx | ⟨α, α', hx⟩⟩ := hx <;> rw [hx]
      · exact (hgood p hp).2.2.trans (bRn.trans r1)
      · exact (hWq p hp).1.trans r2
      · exact ((hWq p hp).2 α α').trans r2
  have hc₀1 : 1 ≤ Real.exp (Kq * C.lq T g δ) + (W * W + 1) * (1 + 2 / E) ^ n₀ + Λ' + 1 := by
    have h1 := (Real.exp_pos (Kq * C.lq T g δ)).le
    have h2 : 0 ≤ (W * W + 1) * (1 + 2 / E) ^ n₀ := by positivity
    linarith only [h1, h2, hΛ'0]
  have hR1 : 1 ≤ C.R T g δ := by exact_mod_cast C.R_one (T := T) (g := g) (δ := δ)
  have hr1 : 1 ≤ C.rN T g δ := by exact_mod_cast C.rN_one (T := T) (g := g) (δ := δ)
  obtain ⟨z, n, hz, hn, hzerr⟩ := bcost_ground (Ω := Ω) (Γ := Γ) (q := q) (E := E)
    (k := C.k T g δ) (μ := μ) (Rb := Rp) n₀ (C.R T g δ) hMN (C.rN T g δ) (C.kN T g δ) hu0 hUs
    heven hA hB ht htT cq (C.kp T g δ) (gp := g) hg hTh hc' hc0 (fun ω => (hps ω).2)
    (g := C.gG T g δ) (δ := δ / 4) hgG0 hT (by positivity) (by linarith only [hδ2])
    (fun ω => ((norm_gens_le hS0 hσ0 hσ1 hgood hΔ hE0 (hhΛ ω) (C.k T g δ) hu0 hUs).1).trans
      (hgen (hhΛ ω))) hgs hE0 hS0 hσ0 hσ1 hgood (Real.exp_pos _).le hWq (by linarith only [hW1])
    hΛ'0 hhΛ hR1 hr1 hgam0 hβ0 hG'b hEmb hAh hU'b hc₀1 (lt_add_one _).le hμE hμK hμg hSR q1 q2 q3
    q4 q5 q6 q7 q8 q9
  obtain ⟨θ, eX, eN, eM, eL, en₀, ekN, ekp, ek, eNs, egG, eT', eδc⟩ : ∃ θ : GCount m K₀,
      θ.X = X ∧ θ.N = Nch m n₀ ∧ θ.M = M ∧ θ.L = q.length ∧ θ.n₀ = n₀ ∧ θ.kN = C.kN T g δ ∧
      θ.kp = C.kp T g δ ∧ θ.k = C.k T g δ ∧
      θ.Ns = Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) (C.k T g δ)) ∧
      θ.gG = C.gG T g δ ∧ θ.T' = T + Real.pi / 2 * C.u T g δ ∧ θ.δc = δ / 4 :=
    ⟨{ X := X, N := N, M := M, L := q.length, n₀ := n₀, kN := C.kN T g δ, kp := C.kp T g δ,
        k := C.k T g δ,
        Ns := Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) (C.k T g δ)),
        gG := C.gG T g δ, T' := T + Real.pi / 2 * C.u T g δ, δc := δ / 4,
        X_ge := hX4,
        M_le := hMN,
        N_le := by show (N : ℝ) ≤ Xk; linarith only [bN],
        pM_le := b2M,
        L_le := bL,
        n₀_le := bn0,
        kN_le := bkN,
        kp_le := bkp,
        Ns_le := bNs,
        gG_nonneg := hgG0,
        gG_le := bgG,
        T'_nonneg := hTu0,
        T'_le := bTu,
        δc_pos := by positivity,
        δc_le := by linarith only [hδ2],
        δc_inv := by
          show 1 / (δ / 4) ≤ Xk
          rw [one_div_div]; linarith only [bδ, show 4 / δ = 4 * (1 / δ) by ring] },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hF : θ.F ≤ X ^ kc := by rw [← eX]; exact hkc θ
  have hn' : (n : ℝ) ≤ θ.F + (C.kp T g δ : ℝ) *
      ((Fintype.card (Kept m M (C.k T g δ)) : ℝ) * (Fintype.card (Kept m M (C.k T g δ)) : ℝ) +
        (Fintype.card (Kept m M (C.k T g δ)) : ℝ) + 1) := by
    unfold GCount.F
    rw [eN, eM, eL, en₀, ekN, ekp, ek, eNs, egG, eT', eδc]
    rw [bpowCost_eq] at hn
    push_cast at hn ⊢
    linarith only [hn]
  have hP1 : (1 : ℝ) ≤ X ^ kc := one_le_pow₀ (by linarith only [hX4])
  have hcount := ground_count hX4 hXk1 hP1 hn' hF bkp (by positivity) hdKX
  have hR4 : 1 ≤ 4 * Rp := by linarith only [r1, hXk1]
  have cz := hz.mono subset_rfl subset_rfl (Nat.le_succ n) le_rfl
  have hBit := cz.bitComputes (ε := δ)
    (fun x hx ω => (hSR x hx ω).trans (by linarith only [r1, hXk1]))
    hR4 hμ0 hμ1 hδ (by linarith only [hδ2])
  obtain ⟨-, hp2⟩ := bits_spec (n + 1) hR4 hμ0 hμ1 hδ (by linarith only [hδ2])
  have hbits := bits_ground (n := n) hX4 hXk1 hW1 hμ0 hμ1 hδ (by linarith only [hδ2]) hμinv bδ hY0
    hYX hcount hRp
  have hKK : ∀ a j : ℕ, (a : ℝ) + kc + K₀ * j ≤ |c₁| + |c₂| + Kq * c₃ ^ 2 + kc + 20 * K₀ + 12 →
      X ^ a * X ^ kc * Xk ^ j ≤ X ^ (|c₁| + |c₂| + Kq * c₃ ^ 2 + kc + 20 * K₀ + 12) :=
    fun a j h => rpow_combine (by linarith only [hX4]) a kc j h
  have hab := abs_nonneg c₁
  have hab' := abs_nonneg c₂
  refine ⟨z, n + 1, _, hBit, ?_, ?_, fun x hx ω => (hSR x hx ω).trans
    ((by linarith only [r1, hXk1] : Rp ≤ 4 * Rp).trans (hp2 (Nat.succ_ne_zero n))), fun ω => ?_⟩
  · have := hKK 2 5 (by push_cast; linarith only [hK₀1, hab, hab', hKq'])
    push_cast
    exact hcount.trans this
  · have e : X ^ 9 * (X ^ 2 * X ^ kc * Xk ^ 5) * Xk ^ 14 * (1 + Real.log W) =
        X ^ 11 * X ^ kc * Xk ^ 19 * (1 + Real.log W) := by ring
    have hKpow := hKK 11 19 (by push_cast; linarith only [hK₀1, hab, hab', hKq'])
    have hlogW : Real.log W ≤ (|c₁| + |c₂| + Kq * c₃ ^ 2 + kc + 20 * K₀ + 12) * Real.log X := by
      rw [hXk, Real.log_rpow hX0]
      exact mul_le_mul_of_nonneg_right (by linarith only [hK₀1, hab, hab', hKq', hkc0])
        (Real.log_nonneg (by linarith only [hX4]))
    have hlog0 : 0 ≤ 1 + Real.log W := by linarith only [Real.log_nonneg hW1]
    refine hbits.trans (e.le.trans (mul_le_mul hKpow ?_ hlog0 (by positivity)))
    show 1 + Real.log W ≤ 1 + (|c₁| + |c₂| + Kq * c₃ ^ 2 + ↑kc + 20 * K₀ + 12) * Real.log X
    linarith only [hlogW]
  have hdr2 : C.dr T g δ < 1 / 2 := by linarith [C.dr_le hd]
  have hGG1 : ∀ c c', ‖G' c c' - gramΓ Γ E n₀ c c'‖ ≤ C.e1 T g δ := fun c c' =>
    (hGG c c').trans heqG'
  have hq : ∀ (L : ℕ) (D : DiscreteModel m L) (ε' : ℝ), Approx D Γ Δ E ε' →
      Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T
        (((1 + 2 / E) ^ n₀) ^ 2 * C.eq T g δ +
          Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T * ε') :=
    fun L D ε' hD => quench_close hrq hD hΔ (by positivity) (by positivity)
      (fun c => mult_gφ hΔ hE0 c) T
  have hK : cutoffConst Δ E Λ' (vΓ Γ) * (C.ell T g δ / Real.log (C.ell T g δ)) ≤
      (C.k T g δ : ℝ) := Nat.le_ceil _
  obtain ⟨ε, hε, hεD⟩ := cluster_power_close hi hp h0 hΔ hE hΛ hΛ'.le hT hg (C.dr_pos hd) hdr2
    (C.s_pos hd) (C.s_le hd) hb1 hO hu0 hu2 hUs (herm_isHermitian _) he1.le (by linarith) hUU
    hGG1 hWW (C.statC_le hd hMN) hℓ4 hK (by exact_mod_cast hk0) hW (heven ω) (hpos ω) (hle ω)
    heq0.le hq heqZ (hTc ω) (2 ^ C.kp T g δ)
  refine ⟨ε, hε, fun L D hD hA' P₀ e₀ w hG hw hP => ?_⟩
  have hdr1 : C.dr T g δ ≤ 1 := by linarith
  have hw' : w ≤ widthC Δ E Λ Λ' (vΓ Γ) |c₂| * min 1 g * C.dr T g δ / lxg T g δ := by
    refine hw.trans (le_of_eq ?_)
    have e : C.dr T g δ = δ / (c₀ * X) := rfl
    rw [min_eq_right hg1, hlxe, e]
    change _ / (X * lxg T g δ) = _
    have : lxg T g δ ≠ 0 := by linarith only [hx1]
    field_simp
  have hk2 : (C.k T g δ : ℝ) ≤ |c₂| * lxg T g δ :=
    (hc₂ T g δ hd).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlx)
  have e1 := hεD L D hD hA' P₀ e₀ w hG (narrow_of hΔ hE0.le hΛ'0 hv0 (abs_nonneg _) hg
    (C.dr_pos hd) hdr1 hx1 hk2 hG.w_nonneg hw') hP (A ω) (B ω) (hA ω) (hB ω) (t ω) (ht ω) (htT ω)
  have e3 := C.power_err hd (hpow T g δ hd) hMN (k := C.k T g δ)
  have e2 := hzerr ω
  rw [norm_sub_rev] at e2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ (z ω)).trans
    ((add_le_add (e1.trans e3) e2).trans ?_)
  linarith

/-- **Theorem 2 with rounding, for clusters.** There are `K, c > 0` such that for `g, δ > 0` and
`T ≥ 0` there are `n₀, k ≤ K log X` and a rule `q` with `K log² X` nodes, `X = (2 + T + 1/g)/δ`,
with weights and values of `Γ` at the nodes at most `X^K`, for which one program with at most `X^K
(1 + K log X)` bits after the point computes in `X^K` steps, for all instances `ClusterFam Λ T`,
the correlators in the states `P₀ / tr P₀` of every discrete bath close enough to `Γ` and every
cluster `P₀` with gap `g` and width at most `c min(1, g) δ / (X log X)`, up to `2δ`, and up to
`3δ` with rounding. -/
theorem theorem_two_cluster_bits {S : Finset ℝ} {σ Cs r a : ℝ} (G : IsSectorial Γ S σ Cs r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∃ (n₀ M k : ℕ) (q : List (ℂ × ℂ)),
        (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
        (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
        (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
        GoodNodes S σ (((2 + T + 1 / g) / δ) ^ K) q ∧
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
          ((2 + T + 1 / g) / δ) ^ K ∧
        (∀ p ∈ q, ‖p.2‖ ≤ ((2 + T + 1 / g) / δ) ^ K ∧
          ∀ α α', ‖Γ p.1 α α'‖ ≤ ((2 + T + 1 / g) / δ) ^ K) ∧
        ∀ (Ω : Type u) (h A B : Ω → IOp m) (t : Ω → ℝ), ClusterFam Λ T h A B t →
          ∃ (z : Ω → ℂ) (n b : ℕ), BitComputes (groundIn Γ q E h A B t) {z} n b δ ∧
            (n : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K ∧
            (b : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K * (1 + K * Real.log ((2 + T + 1 / g) / δ)) ∧
            (∀ x ∈ groundIn Γ q E h A B t, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            ∀ ω, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h ω → Approx D Γ Δ E ε →
              ∀ P₀ e₀ w, IsCluster (op D.Ham) P₀ e₀ w g →
                w ≤ c * min 1 g * δ /
                  ((2 + T + 1 / g) / δ * Real.log ((2 + T + 1 / g) / δ)) → P₀ ≠ 0 →
                ‖corr D.Ham (imp (A ω)) (imp (B ω)) P₀ (t ω) - z ω‖ ≤ 2 * δ := by
  obtain ⟨K, c, hK, hc, H⟩ := cluster_bits_weights (m := m) G hp h0 hΔ hE hΛ
  refine ⟨4 * K, c / 4, by positivity, by positivity, fun T g δ hT hg hδ hδ2 => ?_⟩
  have hg'0 : 0 < min g 1 := lt_min hg one_pos
  obtain ⟨n₀, M, k, q, c1, c2, c3, c4, c5, c6, cW, c7⟩ :=
    H T (min g 1) δ hT hg'0 (min_le_right _ _) hδ hδ2
  set X := (2 + T + 1 / g) / δ with hX
  set X' := (2 + T + 1 / min g 1) / δ with hX'
  have hi : 1 / min g 1 ≤ 1 / g + 1 := by
    rcases min_cases g 1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · linarith
    · have : 0 < 1 / g := by positivity
      linarith
  have hδ4 : 4 ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hgi : 0 < 1 / g := by positivity
  have hX4 : 4 ≤ X := by
    rw [hX]
    have : 2 / δ ≤ (2 + T + 1 / g) / δ := by gcongr; linarith
    linarith
  have hX'1 : 1 ≤ X' := by
    rw [hX']
    have : 2 / δ ≤ (2 + T + 1 / min g 1) / δ := by
      gcongr
      have : 0 < 1 / min g 1 := by positivity
      linarith
    linarith
  have hXX : X' ≤ X ^ (2 : ℝ) := by
    have h1 : X' ≤ 2 * X := by
      rw [hX', hX, ← mul_div_assoc]
      gcongr
      linarith
    have h2 : 2 * X ≤ X ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlX' : 0 ≤ Real.log X' := Real.log_nonneg hX'1
  have hlog : Real.log X' ≤ 2 * Real.log X := by
    have := Real.log_le_log (by linarith) hXX
    rwa [Real.log_rpow (by linarith)] at this
  have hpow : X' ^ K ≤ X ^ (4 * K) := by
    calc X' ^ K ≤ (X ^ (2 : ℝ)) ^ K := Real.rpow_le_rpow (by linarith) hXX hK.le
      _ = X ^ (2 * K) := by rw [← Real.rpow_mul (by linarith)]
      _ ≤ X ^ (4 * K) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hl1 : K * Real.log X' ≤ 4 * K * Real.log X := by nlinarith
  refine ⟨n₀, M, k, q, c1.trans hl1, c2, c3.trans hl1, ?_,
    fun p hp => ⟨(c5 p hp).1, (c5 p hp).2.1, (c5 p hp).2.2.trans hpow⟩, c6.trans hpow,
    fun p hp => ⟨(cW p hp).1.trans hpow, fun α α' => ((cW p hp).2 α α').trans hpow⟩,
    fun Ω h A B t hF => ?_⟩
  · refine c4.trans ?_
    have : Real.log X' ^ 2 ≤ (2 * Real.log X) ^ 2 := pow_le_pow_left₀ hlX' hlog 2
    nlinarith
  obtain ⟨z, n, b, hz, hn, hb, hin, hcorr⟩ := c7 Ω h A B t hF
  refine ⟨z, n, b, hz, hn.trans hpow,
    hb.trans (mul_le_mul hpow (by nlinarith) (by positivity) (by positivity)), hin,
    fun ω => ?_⟩
  obtain ⟨ε, hε, H'⟩ := hcorr ω
  refine ⟨ε, hε, fun L D hD hA P₀ e₀ w hG hw hP =>
    H' L D hD hA P₀ e₀ w (hG.mono le_rfl (min_le_left _ _)) (hw.trans ?_) hP⟩
  have h2X : X' ≤ 2 * X := by
    rw [hX', hX, ← mul_div_assoc]
    gcongr
    linarith
  have hlX1 : 0 < Real.log X := Real.log_pos (by linarith)
  have hlX'1 : 0 < Real.log X' := by
    refine Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4) ?_)
    rw [hX']
    have : 2 / δ ≤ (2 + T + 1 / min g 1) / δ := by
      gcongr
      have : 0 < 1 / min g 1 := by positivity
      linarith
    linarith
  have h4 : X' * Real.log X' ≤ 4 * (X * Real.log X) := by
    calc X' * Real.log X' ≤ (2 * X) * (2 * Real.log X) := by gcongr
      _ = _ := by ring
  rw [min_comm 1 g, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : 0 ≤ c / 4 * min g 1 * δ := by positivity
  calc c / 4 * min g 1 * δ * (X' * Real.log X') ≤ c / 4 * min g 1 * δ * (4 * (X * Real.log X)) :=
        mul_le_mul_of_nonneg_left h4 h5
    _ = _ := by ring

/-- **The cost of Theorem 2 for clusters.** There are `K, c > 0` such that for all `T ≥ 0`, `g >
0` and `δ < 1/2` one rule `q`, `n₀` powers and the cutoff `k` give one program for all instances
`ClusterFam Λ T`: from the data of the bath at the nodes, `E`, `π`, the entries of `h`, `A`, `B`
and the times it computes in at most `X^K` operations, `X = (2 + T + 1/g)/δ`, numbers that are
within `2δ` of the correlators in the states `P₀ / tr P₀` of every discrete bath close enough to
`Γ` and every cluster `P₀` with gap `g` and width at most `c min(1, g) δ / (X log X)`. -/
theorem theorem_two_cluster_cost {S : Finset ℝ} {σ Cs r a : ℝ} (G : IsSectorial Γ S σ Cs r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∃ (n₀ M k : ℕ) (q : List (ℂ × ℂ)),
        (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
        (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
        (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
          ((2 + T + 1 / g) / δ) ^ K ∧
        ∀ (Ω : Type u) (h A B : Ω → IOp m) (t : Ω → ℝ), ClusterFam Λ T h A B t →
          ∃ (z : Ω → ℂ) (n : ℕ), Computes (groundIn Γ q E h A B t) {z} n ∧
            (n : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K ∧
            ∀ ω, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h ω → Approx D Γ Δ E ε →
              ∀ P₀ e₀ w, IsCluster (op D.Ham) P₀ e₀ w g →
                w ≤ c * min 1 g * δ /
                  ((2 + T + 1 / g) / δ * Real.log ((2 + T + 1 / g) / δ)) → P₀ ≠ 0 →
                ‖corr D.Ham (imp (A ω)) (imp (B ω)) P₀ (t ω) - z ω‖ ≤ 2 * δ := by
  obtain ⟨K, c, hK, hc, H⟩ := theorem_two_cluster_bits (m := m) G hp h0 hΔ hE hΛ
  refine ⟨K, c, hK, hc, fun T g δ hT hg hδ hδ2 => ?_⟩
  obtain ⟨n₀, M, k, q, c1, c2, c3, c4, -, c6, -, c7⟩ := H T g δ hT hg hδ hδ2
  refine ⟨n₀, M, k, q, c1, c2, c3, c4, c6, fun Ω h A B t hF => ?_⟩
  obtain ⟨z, n, b, ⟨μ, hμ, l, hl, hr, hs, -, -⟩, hn, -, -, hcorr⟩ := c7 Ω h A B t hF
  exact ⟨z, n, ⟨l, hl, hr.runs hμ, hs⟩, hn, hcorr⟩

end ImpurityComplexity.Quench
