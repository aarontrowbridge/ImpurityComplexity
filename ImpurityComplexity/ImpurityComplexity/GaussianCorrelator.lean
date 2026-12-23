import ImpurityComplexity.GaussianCorrelatorRule
import ImpurityComplexity.ThermalZeroBetaProgram

/-!
# Correlators of a Gaussian bath at infinite temperature

`gaussian_full`: for `Γ(ω) = Γ₀ e^{-ω²/w²} 1` and `β = 0` the driven correlators on `P + 1` folds
are those of the impurity with the damped modes of the shifted trapezoidal rule, up to `δ`, with
`M ≤ (3/π) log(1/ε) + 3` nodes, `1/ε = O((W/δ)²)`, `W = 4m(P + 1)T`, and an auxiliary model of
dimension polynomial in `W/δ`. `gaussTol` is the choice of `ε`. `gauss_sizes` bounds the nodes, the
weights and the generator by powers of `W/δ`. The weights are of size `ε^{-1/8}`, not `O(1)`,
because the nodes lie at the depth `α ~ √log(1/ε)` below the axis.
-/

namespace ImpurityComplexity.GaussianBath

open Matrix MeasureTheory DiscreteModel Exchange Sectorial Folds GaussianPoisson
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m P : ℕ} {Γ₀ w T δ : ℝ}

/-! ## The tolerance -/

/-- `5 Γ₀ w/(2√π) + 1`. -/
noncomputable def gaussA (Γ₀ w : ℝ) : ℝ := 5 * (Γ₀ * w / (2 * Real.sqrt Real.pi)) + 1

/-- **The tolerance `ε` of the rule** for the error `δ` at times up to `T`, with `W = 4m(P + 1)T`:
    `ε = δ/(16 W² (5 Γ₀ w/(2√π) + 1))`. -/
noncomputable def gaussTol (m P : ℕ) (Γ₀ w T δ : ℝ) : ℝ :=
  δ / (16 * (4 * m * (P + 1) * T) ^ 2 * gaussA Γ₀ w)

lemma gaussA_ge (hΓ : 0 ≤ Γ₀) (hw : 0 ≤ w) : 1 ≤ gaussA Γ₀ w := by
  have : 0 ≤ Γ₀ * w / (2 * Real.sqrt Real.pi) := by positivity
  unfold gaussA; linarith

section tol
variable (hΓ : 0 ≤ Γ₀) (hw : 0 < w) (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
  (hW : 1 ≤ 4 * m * (P + 1) * T)
include hΓ hw hδ hδ1 hW

lemma gaussTol_spec : 0 < gaussTol m P Γ₀ w T δ ∧ gaussTol m P Γ₀ w T δ ≤ 1 / 4 ∧
    Γ₀ * w / (2 * Real.sqrt Real.pi) * (5 * gaussTol m P Γ₀ w T δ) ≤
      δ / (16 * (4 * m * (P + 1) * T) ^ 2) ∧
    1 / gaussTol m P Γ₀ w T δ ≤ 16 * gaussA Γ₀ w * (4 * m * (P + 1) * T / δ) ^ 2 := by
  have hA := gaussA_ge hΓ hw.le
  have hA0 : 0 < gaussA Γ₀ w := by linarith
  unfold gaussTol
  set W := 4 * m * (P + 1) * T
  have hW0 : 0 < W := by linarith
  have hW2 : 1 ≤ W ^ 2 := one_le_pow₀ hW
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul hW2 hA zero_le_one (by positivity)]
  · have h1 : Γ₀ * w / (2 * Real.sqrt Real.pi) * 5 ≤ gaussA Γ₀ w := by unfold gaussA; linarith
    calc _ = Γ₀ * w / (2 * Real.sqrt Real.pi) * 5 * (δ / (16 * W ^ 2 * gaussA Γ₀ w)) := by ring
      _ ≤ gaussA Γ₀ w * (δ / (16 * W ^ 2 * gaussA Γ₀ w)) := by gcongr
      _ = _ := by field_simp
  · have h1 : 1 / δ ≤ (1 / δ) ^ 2 := by
      have : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
      nlinarith
    calc _ = 16 * gaussA Γ₀ w * W ^ 2 * (1 / δ) := by rw [one_div_div]; ring
      _ ≤ 16 * gaussA Γ₀ w * W ^ 2 * (1 / δ) ^ 2 := by gcongr
      _ = _ := by ring

/-- The rule with this tolerance has the error that the correlator theorems ask for. -/
lemma isQuad_gaussTol (T' : ℝ) : IsQuad (gaussΓ m Γ₀ w) 0 T'
    (δ / (16 * (4 * m * (P + 1) * (T + 0)) ^ 2)) (gaussRule w (gaussTol m P Γ₀ w T δ)) := by
  obtain ⟨h1, h2, h3, -⟩ := gaussTol_spec hΓ hw hδ hδ1 hW
  intro s u hs hsT hu hu0
  rw [add_zero]
  exact (isQuad_gauss m hΓ hw h1 h2 T' s u hs hsT hu hu0).trans h3

end tol

/-! ## The auxiliary model -/

/-- `4^n ≤ (1/ε)^{2k}` for `n ≤ k log(1/ε)`. -/
lemma four_pow_le {ε : ℝ} (hε : 0 < ε) {n k : ℕ} (h : (n : ℝ) ≤ k * gaussL ε) :
    (4 : ℝ) ^ n ≤ (1 / ε) ^ (2 * k) := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by gcongr <;> linarith
      _ = _ := by rw [← Real.exp_add]; norm_num
  have e : 1 / ε = Real.exp (gaussL ε) := (Real.exp_log (by positivity)).symm
  calc (4 : ℝ) ^ n ≤ Real.exp 2 ^ n := by gcongr
    _ = Real.exp (2 * n) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (2 * (k * gaussL ε)) := by gcongr
    _ = _ := by rw [e, ← Real.exp_natCast_mul]; push_cast; ring_nf

/-- A constant times a power is a power. -/
lemma const_mul_pow_le {c : ℝ} (j : ℕ) {Y : ℝ} (hY : 2 ≤ Y) : c * Y ^ j ≤ Y ^ (⌈c⌉₊ + j) := by
  rw [pow_add]
  have h1 : ((⌈c⌉₊ : ℕ) : ℝ) ≤ 2 ^ ⌈c⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  refine mul_le_mul_of_nonneg_right ((Nat.le_ceil c).trans (h1.trans ?_)) (by positivity)
  exact pow_le_pow_left₀ (by norm_num) hY _

/-- **Proposition (Gaussian baths at `β = 0`), error bound.** Let `Γ(ω) = Γ₀ e^{-ω²/w²} 1`,
    `Γ₀, w > 0`, and `W = 4m(P + 1)T ≥ 1`, `δ < 1/2`. For `P + 1` folds and Lipschitz drives of the
    impurity and of the couplings the correlator of the continuous bath in the normalized trace
    exists; it does not depend on `h₀`. The rule `gaussRule w ε` with `1/ε ≤ K (W/δ)²` and
    `M ≤ (3/π) log(1/ε) + 3` nodes in the lower half plane and `N ≥ K ℓ T²/δ` constant steps for
    each leg give it up to `δ`, in an auxiliary model of dimension at most `(W/δ)^K`. `K` depends
    only on `m`, `P`, `Γ₀` and `w`. -/
theorem gaussian_full (m P : ℕ) (hΓ : 0 < Γ₀) (hw : 0 < w) : ∃ K : ℕ, ∀ T δ : ℝ, 0 ≤ T → 0 < δ →
    δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * T → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      1 / ε ≤ K * (4 * m * (P + 1) * T / δ) ^ 2 ∧
      ((gaussRule w ε).length : ℝ) ≤ 3 / Real.pi * Real.log (1 / ε) + 3 ∧
      (∀ p ∈ gaussRule w ε, p.1.im < 0) ∧
      (Fintype.card (AuxIxF m P (Lex (Fin (gaussRule w ε).length × Fin m))) : ℝ) ≤
        (4 * m * (P + 1) * T / δ) ^ K ∧
      ∀ (l : List (FLeg m P)) (ℓ : ℝ), 0 ≤ ℓ → (∀ g ∈ l, g.toLeg.Good ℓ) →
        (l.map fun g => g.t).sum ≤ T →
        ∃ c, (∀ h₀ : IOp m, IsDrivenCorrF (gaussΓ m Γ₀ w) 0 T h₀ l c) ∧
          auxValF (ruleFam (gaussΓ m Γ₀ w) (gaussRule w ε)) 0 0 ([] : List (FStep m P)) ≠ 0 ∧
          ∀ N : ℕ, N ≠ 0 → K * ℓ * T ^ 2 / δ ≤ N →
            ‖auxCorrF (ruleFam (gaussΓ m Γ₀ w) (gaussRule w ε)) 0 0
              (l.flatMap (FLeg.refine N)) - c‖ ≤ δ := by
  have hA := gaussA_ge hΓ.le hw.le
  have hb := bΓ_nonneg (gaussΓ m Γ₀ w)
  set k := 2 * ((P + 1) * m * 5) with hk
  set K₁ := ⌈(16 * gaussA Γ₀ w) ^ k⌉₊ + 2 * k with hK₁
  set K₂ := ⌈8 * (1 + bΓ (gaussΓ m Γ₀ w)) * (P + 1)⌉₊ with hK₂
  set K := max (max ⌈16 * gaussA Γ₀ w⌉₊ K₁) K₂ with hK
  have hKa : 16 * gaussA Γ₀ w ≤ K := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _))
  have hKb : K₁ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKc : 8 * (1 + bΓ (gaussΓ m Γ₀ w)) * (P + 1) ≤ K := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨K, fun T δ hT hδ hδ1 hW => ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := gaussTol_spec hΓ.le hw hδ hδ1 hW
  set ε := gaussTol m P Γ₀ w T δ with hε
  have hY : 2 ≤ 4 * m * (P + 1) * T / δ := by rw [le_div_iff₀ hδ]; linarith
  refine ⟨ε, h1, h2, h4.trans (by gcongr), length_gaussRule_le w h1 h2, fun p hp => ?_, ?_,
    fun l ℓ hℓ hl hlT => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_gaussRule.mp hp
    obtain ⟨-, -, a3, -, -⟩ := gauss_params h1 h2
    have h5 := (norm_gaussNode_le h1 h2 hj).2.2.2
    show ((w : ℂ) * gaussNode ε j).im < 0
    rw [Complex.im_ofReal_mul, h5]
    nlinarith
  · rw [card_auxF]
    have hL := gaussL_ge h1 h2
    have h5 := length_le_four_L h1 h2 w
    have h6 : (((P + 1) * m * ((gaussRule w ε).length + 1) : ℕ) : ℝ) ≤
        ((P + 1) * m * 5 : ℕ) * gaussL ε := by
      push_cast
      calc _ ≤ ((P : ℝ) + 1) * m * (5 * gaussL ε) := by gcongr; linarith
        _ = _ := by ring
    push_cast
    calc _ ≤ (1 / ε) ^ k := four_pow_le h1 h6
      _ ≤ (16 * gaussA Γ₀ w * (4 * m * (P + 1) * T / δ) ^ 2) ^ k := by gcongr
      _ = (16 * gaussA Γ₀ w) ^ k * (4 * m * (P + 1) * T / δ) ^ (2 * k) := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (4 * m * (P + 1) * T / δ) ^ K₁ := const_mul_pow_le _ hY
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hKb
  · obtain ⟨c, c1, c2, c3⟩ := driven_of_rule_of_nonneg (K := 8 * (1 + bΓ (gaussΓ m Γ₀ w))) le_rfl
      (gaussΓ_integrable hw) (gaussΓ_posSemidef hΓ.le) le_rfl hT hδ hδ1
      (by rwa [add_zero]) (isQuad_gaussTol hΓ.le hw hδ hδ1 hW T) (h₀ := 0) (by simp)
      isHermitian_zero hℓ hl hlT
    refine ⟨c, fun h₀ => c1.zero_congr h₀, c2, fun N hN hNK => c3 N hN (le_trans ?_ hNK)⟩
    have : 0 ≤ ℓ * T ^ 2 / δ := by positivity
    calc _ = 8 * (1 + bΓ (gaussΓ m Γ₀ w)) * (P + 1) * (ℓ * T ^ 2 / δ) := by ring
      _ ≤ K * (ℓ * T ^ 2 / δ) := by gcongr
      _ = _ := by ring

/-! ## Sizes for the program -/

/-- **Sizes of the rule in powers of `Y = W/δ`**: the number of nodes, the nodes, and the bound for
    the generator per auxiliary mode. -/
lemma gauss_sizes (m P : ℕ) (hΓ : 0 < Γ₀) (hw : 0 < w) : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ T δ : ℝ, 0 < δ →
    δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * T →
      ((gaussRule w (gaussTol m P Γ₀ w T δ)).length : ℝ) ≤
        K₀ * Real.log (4 * m * (P + 1) * T / δ) ^ 2 ∧
      (∀ p ∈ gaussRule w (gaussTol m P Γ₀ w T δ), ‖p.1‖ ≤ 7 * w * (1 / gaussTol m P Γ₀ w T δ)) ∧
      7 * w * (1 / gaussTol m P Γ₀ w T δ) + ((P + 1) * (4 * m) : ℕ) *
          (1 + 2 * (16 * Γ₀ * w * (1 / gaussTol m P Γ₀ w T δ) ^ 2)) ≤
        Real.exp (K₀ * Real.log (4 * m * (P + 1) * T / δ)) := by
  have hA := gaussA_ge hΓ.le hw.le
  set A := gaussA Γ₀ w with hAdef
  set C : ℝ := (((P + 1) * (4 * m) : ℕ) : ℝ) with hC
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hlA : 0 ≤ Real.log (16 * A) := Real.log_nonneg (by linarith)
  set c := (7 * w + C * (1 + 32 * Γ₀ * w)) * (16 * A) ^ 2 with hc
  refine ⟨max (16 * Real.log (16 * A) + 16) ((⌈c⌉₊ + 4 : ℕ) : ℝ), lt_max_of_lt_left (by linarith),
    fun T δ hδ hδ1 hW => ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := gaussTol_spec hΓ.le hw hδ hδ1 hW
  set ε := gaussTol m P Γ₀ w T δ with hε
  rw [← hAdef] at h4
  have hL1 := log_ge hW hδ hδ1
  have hY : 2 ≤ 4 * m * (P + 1) * T / δ := by rw [le_div_iff₀ hδ]; linarith
  set Y := 4 * m * (P + 1) * T / δ with hYdef
  have hY0 : 0 < Y := by linarith
  have hD : 1 ≤ 1 / ε := by rw [le_div_iff₀ h1]; linarith
  have hLL : gaussL ε ≤ Real.log (16 * A) + 2 * Real.log Y := by
    have := Real.log_le_log (by positivity) h4
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at this
  refine ⟨?_, fun p hp => ?_, ?_⟩
  · refine (length_le_four_L h1 h2 w).trans ?_
    calc 4 * gaussL ε ≤ (16 * Real.log (16 * A) + 16) * Real.log Y ^ 2 := by
          have e1 : 1 ≤ 4 * Real.log Y ^ 2 := by nlinarith
          have e2 : Real.log Y ≤ 2 * Real.log Y ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left e1 hlA]
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · obtain ⟨j, hj, rfl⟩ := mem_gaussRule.mp hp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le]
    calc _ ≤ w * (7 * gaussL ε) := by gcongr; exact (norm_gaussNode_le h1 h2 hj).1
      _ ≤ w * (7 * (1 / ε)) := by gcongr; exact gaussL_le h1 h2
      _ = _ := by ring
  · have e1 : 1 / ε ≤ (1 / ε) ^ 2 := by nlinarith
    calc _ ≤ 7 * w * (1 / ε) ^ 2 + C * ((1 / ε) ^ 2 + 2 * (16 * Γ₀ * w * (1 / ε) ^ 2)) := by
          gcongr; linarith
      _ = (7 * w + C * (1 + 32 * Γ₀ * w)) * (1 / ε) ^ 2 := by ring
      _ ≤ (7 * w + C * (1 + 32 * Γ₀ * w)) * (16 * A * Y ^ 2) ^ 2 := by gcongr
      _ = c * Y ^ 4 := by rw [hc]; ring
      _ ≤ Y ^ (⌈c⌉₊ + 4) := const_mul_pow_le _ hY
      _ = Real.exp ((⌈c⌉₊ + 4 : ℕ) * Real.log Y) := by
          rw [Real.exp_natCast_mul, Real.exp_log hY0]
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The generator from bounds `Rn` for the nodes and `μ` for the mass of the weights. -/
lemma gen_of_bounds {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {K₀ β : ℝ} (hK₀ : 0 < K₀) (θ : Par m K₀)
    {q : List (ℂ × ℂ)} (hβ : 0 ≤ β) (hM : q.length = θ.M)
    (hreg : ∀ p ∈ q, |p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2) {Rn μ : ℝ}
    (hnode : ∀ p ∈ q, ‖p.1‖ ≤ Rn) (hmass : mass Γ q ≤ μ)
    (hr : Rn + ((θ.P + 1) * (4 * m) : ℕ) * (1 + 2 * μ) ≤ Real.exp (K₀ * Real.log θ.Y))
    (re : Bool) (h : IOp m) (lam : Fin m → ℂ) (hh : ‖h‖ ≤ θ.B) (hlam : ∀ α, ‖lam α‖ ≤ 1) :
    ‖auxGenF (ruleFam Γ q) θ.P β re h lam‖ ≤ θ.g := by
  refine (norm_gen_le _ β re h hlam (norm_fz_le hnode re) norm_ampX_le
    (norm_ampY_reg hmass hβ hreg re) (card_mode m θ.P _) rfl).trans ?_
  rw [hM, Par.g]
  refine add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  set κ : ℝ := (((θ.P + 1) * (2 * (θ.M * m)) : ℕ) : ℝ)
  have hκ : 0 ≤ κ := Nat.cast_nonneg _
  have h1 : 0 ≤ (((θ.P + 1) * (4 * m) : ℕ) : ℝ) * κ * (1 + 2 * (K₀ * Real.log θ.Y)) := by
    have := θ.log_nonneg
    positivity
  calc _ = κ * (Rn + ((θ.P + 1) * (4 * m) : ℕ) * (1 + 2 * μ)) := by ring
    _ ≤ κ * Real.exp (K₀ * Real.log θ.Y) := by gcongr
    _ ≤ _ := by linarith

end ImpurityComplexity.GaussianBath
