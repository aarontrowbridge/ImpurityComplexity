import ImpurityComplexity.GaussianCorrelatorInputs

/-!
# Gaussian baths at infinite temperature: polynomial cost

`gaussian_correlator_bits` and `gaussian_correlator_cost`: for `Γ(ω) = Γ₀ e^{-ω²/w²} 1` and `β = 0`
every driven correlator on `P + 1` folds is computed up to `δ` in at most
`((2 + T)/δ)^K ((n + 1)(1 + B)(1 + ℓ))^K` operations, with as many bits, where `K` depends only on
the number of spin-orbitals, `P`, `Γ₀` and `w`. The inputs are four real numbers that describe the
quadrature rule (`gaussData`) and the samples of the drives; the nodes and weights are computed by
the program. One program serves all impurities, drives and operators.
-/

namespace ImpurityComplexity.GaussianBath

open Matrix MeasureTheory DiscreteModel Exchange Sectorial Folds GaussianPoisson Arith
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

variable {m P : ℕ} {Γ₀ w T δ : ℝ}

lemma PolyLe.pow {Θ : Type*} {X f : Θ → ℝ} (hX : ∀ θ, 2 ≤ X θ) (hf : PolyLe X f) : ∀ n : ℕ,
    PolyLe X fun θ => f θ ^ n
  | 0 => by simpa using PolyLe.const hX zero_le_one
  | n + 1 => by simpa only [pow_succ] using (PolyLe.pow hX hf n).mul hX hf

/-- A program is a program without the bounds. -/
lemma computes_of_bits {Ω : Type*} {S T : Set (Ω → ℂ)}
    {k b : ℕ} {ε : ℝ} (h : BitComputes S T k b ε) : Computes S T k := by
  obtain ⟨μ, hμ, l, h1, h2, h3, -⟩ := h
  exact ⟨l, h1, h2.runs hμ, h3⟩

/-- Number of constant steps for each leg. -/
noncomputable def gaussSteps (m P : ℕ) (Γ₀ w T δ ℓ : ℝ) : ℕ :=
  ⌈4 * (1 + bΓ (gaussΓ m Γ₀ w)) * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1

/-! ## The program -/

/-- The parameters of the program in terms of `Y = 4m(P + 1)T/δ`: powers of `Y` bound the cost of
    the rule (`k₂`), the numerical factor of the count (`j`) and that of the bits (`j'`). -/
lemma gauss_growth (m P : ℕ) (hΓ : 0 < Γ₀) (hw : 0 < w) : ∃ k₂ : ℕ, ∀ k k₁ : ℕ, ∃ j : ℕ,
    ∀ T δ : ℝ, 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * T →
      ∀ M : ℕ, M = (gaussRule w (gaussTol m P Γ₀ w T δ)).length →
      (M : ℝ) * (M ^ 2 + 11) + 1 ≤ (4 * m * (P + 1) * T / δ) ^ k₂ ∧
      ((4 : ℝ) ^ ((P + 1) * m * (M + 1))) ^ 3 * ((4 * (1 + bΓ (gaussΓ m Γ₀ w)) + 3) * (P + 1) *
        (4 * m * (P + 1) * T / δ) ^ 3) ^ k ≤ (4 * m * (P + 1) * T / δ) ^ j ∧
      ((4 : ℝ) ^ ((P + 1) * m * (M + 1))) ^ 3 * ((4 * (1 + bΓ (gaussΓ m Γ₀ w)) + 3) * (P + 1) *
        (4 * m * (P + 1) * T / δ) ^ 3) ^ k₁ *
        (1 + (1 + 4 * w + Γ₀ * (1 / gaussTol m P Γ₀ w T δ)) * M) ≤
          (4 * m * (P + 1) * T / δ) ^ j := by
  have hA := gaussA_ge hΓ.le hw.le
  have hb := bΓ_nonneg (gaussΓ m Γ₀ w)
  let Θ := {x : ℝ × ℝ // 0 < x.2 ∧ x.2 < 1 / 2 ∧ 1 ≤ 4 * m * (P + 1) * x.1}
  let Y : Θ → ℝ := fun θ => 4 * m * (P + 1) * θ.1.1 / θ.1.2
  let D : Θ → ℝ := fun θ => 1 / gaussTol m P Γ₀ w θ.1.1 θ.1.2
  let M : Θ → ℕ := fun θ => (gaussRule w (gaussTol m P Γ₀ w θ.1.1 θ.1.2)).length
  have hY : ∀ θ, 2 ≤ Y θ := fun θ => by
    obtain ⟨h1, h2, h3⟩ := θ.2
    show 2 ≤ _ / _
    rw [le_div_iff₀ h1]; linarith
  have c : ∀ {c : ℝ}, 0 ≤ c → PolyLe Y fun _ => c := .const hY
  have pY : PolyLe Y Y := .of_le fun θ => ⟨by linarith [hY θ], le_rfl⟩
  have spec := fun θ : Θ => gaussTol_spec (m := m) (P := P) hΓ.le hw θ.2.1 θ.2.2.1 θ.2.2.2
  have pD : PolyLe Y D := ((c (by positivity : 0 ≤ 16 * gaussA Γ₀ w)).mul hY
    (PolyLe.pow hY pY 2)).mono fun θ => ⟨one_div_nonneg.mpr (spec θ).1.le, (spec θ).2.2.2⟩
  have hMD : ∀ θ, (M θ : ℝ) ≤ 4 * gaussL (gaussTol m P Γ₀ w θ.1.1 θ.1.2) := fun θ =>
    length_le_four_L (spec θ).1 (spec θ).2.1 w
  have pM : PolyLe Y fun θ => (M θ : ℝ) := ((c (by norm_num : (0 : ℝ) ≤ 4)).mul hY pD).mono
    fun θ => ⟨Nat.cast_nonneg _, (hMD θ).trans (mul_le_mul_of_nonneg_left
      (gaussL_le (spec θ).1 (spec θ).2.1) (by norm_num))⟩
  have pN : PolyLe Y fun θ => ((4 : ℝ) ^ ((P + 1) * m * (M θ + 1))) ^ 3 := by
    refine (PolyLe.pow hY pD (2 * (3 * ((P + 1) * m * 5)))).mono fun θ => ⟨by positivity, ?_⟩
    rw [← pow_mul]
    refine four_pow_le (spec θ).1 ?_
    have h1 := hMD θ
    have h2 := gaussL_ge (spec θ).1 (spec θ).2.1
    push_cast
    calc ((P : ℝ) + 1) * m * (M θ + 1) * 3 ≤ (P + 1) * m *
          (5 * gaussL (gaussTol m P Γ₀ w θ.1.1 θ.1.2)) * 3 := by gcongr; linarith
      _ = _ := by ring
  have pG : PolyLe Y fun θ => (4 * (1 + bΓ (gaussΓ m Γ₀ w)) + 3) * (P + 1) * Y θ ^ 3 :=
    ((c (by positivity)).mul hY (c (by positivity))).mul hY (PolyLe.pow hY pY 3)
  have pW : PolyLe Y fun θ => 1 + (1 + 4 * w + Γ₀ * D θ) * M θ :=
    (c zero_le_one).add hY (((c (by positivity : 0 ≤ 1 + 4 * w)).add hY
      ((c hΓ.le).mul hY pD)).mul hY pM)
  obtain ⟨k₂, hk₂⟩ := (pM.mul hY ((PolyLe.pow hY pM 2).add hY
    (c (by norm_num : (0 : ℝ) ≤ 11)))).add hY (c zero_le_one)
  refine ⟨k₂, fun k k₁ => ?_⟩
  obtain ⟨j₁, hj₁⟩ := pN.mul hY (PolyLe.pow hY pG k)
  obtain ⟨j₂, hj₂⟩ := (pN.mul hY (PolyLe.pow hY pG k₁)).mul hY pW
  refine ⟨max j₁ j₂, fun T δ hδ hδ1 hW M' hM' => ?_⟩
  subst hM'
  let θ : Θ := ⟨(T, δ), hδ, hδ1, hW⟩
  have h1 : 1 ≤ 4 * m * (P + 1) * T / δ := by linarith [show 2 ≤ 4 * m * (P + 1) * T / δ from hY θ]
  exact ⟨(hk₂ θ).2, (hj₁ θ).2.trans (pow_le_pow_right₀ h1 (le_max_left _ _)),
    (hj₂ θ).2.trans (pow_le_pow_right₀ h1 (le_max_right _ _))⟩

/-- Steps of the rule and of the main program together. -/
lemma add_steps_le {Nd X r k : ℝ} {k₀ k₂ : ℕ} (hN : 1 ≤ Nd) (hX : 2 ≤ X)
    (h1 : k ≤ Nd * X ^ k₀) (h2 : r + 1 ≤ X ^ k₂) : r + k + 1 ≤ Nd * X ^ (k₀ + k₂ + 1) := by
  have t3 : 1 ≤ X ^ k₀ := one_le_pow₀ (by linarith)
  have t4 : 1 ≤ X ^ k₂ := one_le_pow₀ (by linarith)
  have t5 : k ≤ Nd * (X ^ k₀ * X ^ k₂) := h1.trans (by
    gcongr; exact le_mul_of_one_le_right (by positivity) t4)
  have t6 : X ^ k₂ ≤ Nd * (X ^ k₀ * X ^ k₂) :=
    (le_mul_of_one_le_left (by positivity) t3).trans (le_mul_of_one_le_left (by positivity) hN)
  have t7 : 0 ≤ Nd * (X ^ k₀ * X ^ k₂) := by positivity
  rw [pow_succ, pow_add]
  nlinarith

/-- From a bound in `X ≤ G Xn` to a product of powers. -/
lemma split_pow_le {Nd X G Xn Y V : ℝ} {i j K : ℕ} (hN : 0 ≤ Nd) (hV : 0 ≤ V) (hX : 0 ≤ X)
    (h : X ≤ G * Xn) (hXn : 1 ≤ Xn) (hY : 1 ≤ Y) (hG : Nd * G ^ i * V ≤ Y ^ j) (hi : i ≤ K)
    (hj : j ≤ K) : Nd * X ^ i * V ≤ Y ^ K * Xn ^ K := by
  calc Nd * X ^ i * V ≤ Nd * (G * Xn) ^ i * V := by gcongr
    _ = Nd * G ^ i * V * Xn ^ i := by rw [mul_pow]; ring
    _ ≤ Y ^ j * Xn ^ i := by gcongr
    _ ≤ Y ^ K * Xn ^ K := by gcongr

set_option maxHeartbeats 400000 in
/-- **The program for a Gaussian bath at `β = 0`**, in terms of `Y = 4m(P + 1)T/δ ≥ 2`: at most
    `Y^K ((n + 1)(1 + B)(1 + ℓ))^K` steps and bits for the error `3δ`, and `δ` from rounding. -/
theorem gauss_program (hm : 0 < m) (P : ℕ) (hΓ : 0 < Γ₀) (hw : 0 < w) : ∃ K : ℕ, ∀ T δ : ℝ,
    0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * T →
    ∀ (Ω : Type u) (B ℓ : ℝ) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
      DriveAdmissible T B ℓ (fun _ => 0) l → ∃ (z : Ω → ℂ) (k b : ℕ),
        BitComputes (gaussData Ω Γ₀ w (gaussTol m P Γ₀ w T δ) ∪
          driveSamples l (gaussSteps m P Γ₀ w T δ ℓ)) {z} k b δ ∧
        (k : ℝ) ≤ (4 * m * (P + 1) * T / δ) ^ K * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
        (b : ℝ) ≤ (4 * m * (P + 1) * T / δ) ^ K * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
        (∀ x ∈ gaussData Ω Γ₀ w (gaussTol m P Γ₀ w T δ) ∪
          driveSamples l (gaussSteps m P Γ₀ w T δ ℓ), ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
        ∀ ω, ∃ c, IsDrivenCorrF (gaussΓ m Γ₀ w) 0 T 0 (l.map fun g => g ω) c ∧
          ‖z ω - c‖ ≤ 3 * δ := by
  obtain ⟨K₀, hK₀, hs⟩ := gauss_sizes m P hΓ hw
  obtain ⟨k₀, hk₀⟩ := Par.F_poly (m := m) hK₀
  obtain ⟨k₂, hg⟩ := gauss_growth m P hΓ hw
  set k' := k₀ + k₂ + 1 with hk'
  obtain ⟨k₁, hk₁⟩ := Par.Bb_poly (m := m) hK₀ k'
  obtain ⟨j, hj⟩ := hg k' k₁
  refine ⟨max j (max k' k₁), fun T δ hT hδ hδ1 hW Ω B ℓ l hB hℓ H => ?_⟩
  obtain ⟨e1, e2, -, -⟩ := gaussTol_spec hΓ.le hw hδ hδ1 hW
  obtain ⟨a1, a2, a3⟩ := hs T δ hδ hδ1 hW
  obtain ⟨g1, g2, g3⟩ := hj T δ hδ hδ1 hW _ rfl
  have hquad := isQuad_gaussTol (m := m) (P := P) hΓ.le hw hδ hδ1 hW T
  set ε := gaussTol m P Γ₀ w T δ with hε
  set q := gaussRule w ε with hq
  set Γ := gaussΓ m Γ₀ w with hΓdef
  have hb := bΓ_nonneg Γ
  set N := gaussSteps m P Γ₀ w T δ ℓ with hN
  have hN0 : N ≠ 0 := by rw [hN, gaussSteps]; omega
  have hNK : 4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ ≤ N :=
    (Nat.le_ceil _).trans (by rw [hN, gaussSteps]; push_cast; linarith)
  have hW' : 1 ≤ 4 * m * (P + 1) * (T + 0) := by rwa [add_zero]
  have hi : Integrable fun x : ℝ => Γ x := gaussΓ_integrable hw
  have hp : ∀ x : ℝ, (Γ x).PosSemidef := gaussΓ_posSemidef hΓ.le
  -- the parameters
  set θ : Par m K₀ := parOf (B := B) (l.flatMap (famRefine N)).length P q.length le_rfl hT hδ hδ1
    hW' hB (by rw [add_zero]; exact a1) with hθ
  have hY : θ.Y = 4 * m * (P + 1) * T / δ := by
    rw [hθ, parOf_Y, add_zero]
  have hX : θ.X = ((l.flatMap (famRefine N)).length + 1) * (P + 1) * (1 + B) *
      (4 * m * (P + 1) * T / δ) := by rw [hθ, parOf_X, add_zero]
  have hY2 := θ.Y_ge
  rw [hY] at hY2
  have hX2 : 2 ≤ θ.X := θ.X_ge
  set Y := 4 * m * (P + 1) * T / δ with hYdef
  set M := q.length with hM
  have hM1 : (1 : ℝ) ≤ M := by
    rw [hM, hq, length_gaussRule]; push_cast
    linarith [(Nat.cast_nonneg (gaussM0 ε) : (0 : ℝ) ≤ gaussM0 ε)]
  have hMM : (gaussM0 ε : ℝ) ≤ M := by
    rw [hM, hq, length_gaussRule]; push_cast
    linarith [(Nat.cast_nonneg (gaussM0 ε) : (0 : ℝ) ≤ gaussM0 ε)]
  -- bounds for weights and values
  have hD : 0 < 1 / ε := by positivity
  set W := 1 + 4 * w + Γ₀ * (1 / ε) with hWdef
  have hW1 : 1 ≤ W := by have := mul_pos hΓ hD; rw [hWdef]; linarith
  have hreg : ∀ p ∈ q, |p.1.im| ≤ |p.1.re| ∨ (0 : ℝ) * |p.1.im| ≤ Real.pi / 2 := fun p _ =>
    .inr (by rw [zero_mul]; positivity)
  have hWq : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := mem_gaussRule.mp hp
    obtain ⟨p1, p2, -⟩ := gauss_params e1 e2
    have := mul_pos hΓ hD
    refine ⟨?_, fun α α' => (norm_apply_le_l2_opNorm _ α α').trans
      ((norm_gaussΓ_node_le e1 e2 hΓ.le hw i).trans (by rw [hWdef]; linarith))⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hWdef]
    nlinarith
  have hexp : 7 * w * (1 / ε) ≤ Real.exp (K₀ * Real.log θ.Y) := by
    rw [hY]
    refine le_trans (le_add_of_nonneg_right ?_) a3
    have : 0 ≤ 16 * Γ₀ * w * (1 / ε) ^ 2 := by positivity
    positivity
  obtain ⟨z, k, R, r1, b1, b2, b3, b4, b5⟩ := bprog_of_par (Γ := Γ) hK₀ θ le_rfl (parOf_beta ..) hT
    (parOf_time ..) rfl hW1 hWq hreg (fun p hp => (a2 p hp).trans hexp)
    (gen_of_bounds hK₀ θ le_rfl rfl hreg a2 (mass_gauss_le e1 e2 m hΓ.le hw) (by rw [hY]; exact a3))
    (fun h₀ l H hh hl hlT => corr_of_rule_of_nonneg hi hp le_rfl hδ hδ1 hW' hquad H hh hl hlT)
    (Ω := Ω) (h₀ := fun _ => 0) (l := l.flatMap (famRefine N)) rfl (H.refine hN0)
  -- the program for the rule, with a larger bound on the values
  set μ := Real.exp (-θ.β * θ.B) / 4 with hμdef
  have hμ : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 := by
    have : Real.exp (-θ.β * θ.B) ≤ 1 := Real.exp_le_one_iff.mpr (by
      nlinarith [θ.β_pos, θ.B_nonneg])
    rw [hμdef]; linarith
  have hRM : R ≤ R * M := le_mul_of_one_le_right (by linarith) hM1
  have hR1 : 1 ≤ R * M := r1.trans hRM
  have hrule : ∀ x ∈ ruleIn Ω Γ q 0, ∀ ω, ‖x ω‖ ≤ R := fun x hx => b3 x (.inr (.inl hx))
  have h0q : ((w : ℂ) * gaussNode ε 0, ((w * gaussH ε : ℝ) : ℂ)) ∈ q :=
    mem_gaussRule.mpr ⟨0, by simp, rfl⟩
  have hdata : ∀ x ∈ gaussData Ω Γ₀ w ε, ∀ ω, ‖x ω‖ ≤ R := by
    obtain ⟨p1, -, p3, -, -⟩ := gauss_params e1 e2
    rintro x (rfl | rfl | rfl | rfl) ω
    · exact hrule _ ⟨_, h0q, .inr (.inl rfl)⟩ ω
    · refine le_trans (le_of_eq ?_) (hrule _ ⟨_, h0q, .inl rfl⟩ ω)
      have : (w : ℂ) * gaussNode ε 0 = -Complex.I * ((w * gaussAlpha ε : ℝ) : ℂ) := by
        rw [gaussNode]; push_cast; ring
      show _ = ‖(w : ℂ) * gaussNode ε 0‖
      rw [this, norm_mul, norm_neg, Complex.norm_I, one_mul]
    · refine le_trans (le_of_eq ?_)
        (hrule _ ⟨_, h0q, .inr (.inr (.inr (.inr ⟨⟨0, hm⟩, ⟨0, hm⟩, rfl⟩)))⟩ ω)
      show _ = ‖gaussΓ m Γ₀ w ((w : ℂ) * gaussNode ε 0) ⟨0, hm⟩ ⟨0, hm⟩‖
      rw [gaussΓ_node e1 e2 m Γ₀ hw, Matrix.smul_apply, Matrix.one_apply_eq]
      simp
    · refine le_trans ?_ r1
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hdrive := driveSamples_le hN0 r1 b3
  set In := gaussData Ω Γ₀ w ε ∪ driveSamples l N with hIn
  have hInR : ∀ x ∈ In, ∀ ω, ‖x ω‖ ≤ R * M := fun x hx ω =>
    (hx.elim (fun h => hdata x h ω) fun h => hdrive x h ω).trans hRM
  have h0 : (fun _ => (0 : ℂ)) ∈ driveSamples l N := .inl (.inl rfl)
  have c1 : BComputes (R * M) μ In (ruleIn Ω Γ q 0) (M * (gaussM0 ε ^ 2 + 11)) :=
    bcost_ruleIn e1 e2 hw hR1 Set.subset_union_left
      (hMM.trans (le_mul_of_one_le_left (by linarith) r1))
      (fun p hp ω => (hrule _ ⟨p, hp, .inl rfl⟩ ω).trans hRM)
      (fun ω => (hdata _ (.inr (.inr (.inl rfl))) ω).trans hRM)
  have hprog : BComputes (R * M) μ In {z} (M * (gaussM0 ε ^ 2 + 11) + k) := by
    refine c1.bind fun S' s1 s2 => (b1.mono (S' := S') ?_ subset_rfl le_rfl hRM)
    refine (inputs_sub Γ q 0 _ l hN0).trans ?_
    rintro x (hx | hx | ⟨⟨i, i'⟩, rfl⟩ | hx)
    · rw [Set.mem_singleton_iff.mp hx, Complex.ofReal_zero]; exact s1 (.inr h0)
    · exact s2 hx
    · exact s1 (.inr h0)
    · exact s1 (.inr hx)
  -- the count
  set n := M * (gaussM0 ε ^ 2 + 11) + k with hn
  set c := 4 * (1 + bΓ Γ) with hc
  have hc0 : 0 ≤ c := by positivity
  set Xn := ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) with hXn
  have hXn1 : 1 ≤ Xn := by
    have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Xn := by rw [hXn]; gcongr <;> linarith
  have hP : (0 : ℝ) ≤ P := P.cast_nonneg
  have hXG : θ.X ≤ (c + 3) * (P + 1) * Y ^ 3 * Xn := by
    have s1 := smooth_steps_le_of_nonneg (n := l.length) hW' le_rfl hT hδ hδ1 hℓ hc0
    rw [add_zero, ← hYdef] at s1
    have s2 : ((l.flatMap (famRefine N)).length : ℝ) + 1 ≤
        (c + 3) * Y ^ 2 * ((l.length + 1) * (1 + ℓ)) := by
      rw [length_famRefine_flatMap]; exact s1
    rw [hX]
    calc _ ≤ (c + 3) * Y ^ 2 * ((l.length + 1) * (1 + ℓ)) * (P + 1) * (1 + B) * Y := by gcongr
      _ = _ := by rw [hXn]; ring
  have eN : ((4 ^ ((θ.P + 1) * m * (θ.M + 1)) : ℕ) : ℝ) = 4 ^ ((P + 1) * m * (M + 1)) := by
    push_cast; rfl
  rw [eN] at b2 b4
  set Nd : ℝ := (4 ^ ((P + 1) * m * (M + 1))) ^ 3 with hNd
  have hNd1 : 1 ≤ Nd := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hYX : Y ≤ θ.X := by rw [← hY]; exact θ.Y_le_X
  have hn1 : ((n + 1 : ℕ) : ℝ) ≤ Nd * θ.X ^ k' := by
    have t1 : (k : ℝ) ≤ Nd * θ.X ^ k₀ :=
      b2.trans (mul_le_mul_of_nonneg_left (hk₀ θ) (by linarith))
    have t2 : ((M * (gaussM0 ε ^ 2 + 11) : ℕ) : ℝ) + 1 ≤ θ.X ^ k₂ := by
      have t3 : (M : ℝ) * ((gaussM0 ε : ℝ) ^ 2 + 11) ≤ (M : ℝ) * ((M : ℝ) ^ 2 + 11) := by gcongr
      push_cast
      exact ((add_le_add_left t3 1).trans g1).trans (pow_le_pow_left₀ (by linarith) hYX _)
    have t4 := add_steps_le hNd1 hX2 t1 t2
    rw [hn]
    push_cast at t4 ⊢
    exact t4
  have hW2 : 1 ≤ W * M := one_le_mul_of_one_le_of_one_le hW1 hM1
  have hRb : 5 * (R * M) ≤ ((4 ^ ((θ.P + 1) * m * (θ.M + 1)) : ℕ) : ℝ) ^ 3 * θ.Q *
      (W * M * (W * M)) * Real.exp (θ.g * (θ.T + θ.β)) := by
    rw [eN]
    calc 5 * (R * M) = 5 * R * M := by ring
      _ ≤ Nd * θ.Q * (W * W) * Real.exp (θ.g * (θ.T + θ.β)) * M := by gcongr
      _ ≤ Nd * θ.Q * (W * W) * Real.exp (θ.g * (θ.T + θ.β)) * (M * M) := by
          refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hM1) ?_
          linarith
      _ = _ := by ring
  have hBit := (hprog.le (Nat.le_succ n)).bitComputes (ε := δ) hInR hR1 hμ hμ1 hδ (by linarith)
  obtain ⟨-, hpow⟩ := bits_spec (n + 1) hR1 hμ hμ1 hδ (by linarith)
  have hbits := Par.bits_bound θ hK₀ (n := n + 1) (k := k') hW2 (by rw [eN]; exact hn1) hRb hR1
  rw [eN] at hbits
  have hNd0 : 0 ≤ Nd := by linarith
  have hX0 : 0 ≤ θ.X := by linarith
  have hY1 : 1 ≤ Y := by linarith
  refine ⟨z, n + 1, _, hBit, ?_, ?_, fun x hx ω => (hInR x hx ω).trans (hpow (by omega)),
    fun ω => ?_⟩
  · have h1 := split_pow_le (V := 1) (i := k') hNd0 zero_le_one hX0 hXG hXn1 hY1
      (by rw [mul_one]; exact g2) ((le_max_left _ _).trans (le_max_right j _))
      (le_max_left j (max k' k₁))
    rw [mul_one] at h1
    exact hn1.trans h1
  · have hl : 1 + Real.log (W * M) ≤ 1 + W * M := by
      have := Real.log_le_sub_one_of_pos (show 0 < W * M by linarith)
      linarith
    have hl0 : 0 ≤ Real.log (W * M) := Real.log_nonneg hW2
    have hWM : 0 ≤ 1 + W * M := by linarith
    have hlW : 0 ≤ 1 + Real.log (W * M) := by linarith
    have h1 : Nd * θ.Bb k' * (1 + Real.log (W * M)) ≤ Nd * θ.X ^ k₁ * (1 + W * M) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hk₁ θ) hNd0) hl hlW
        (mul_nonneg hNd0 (pow_nonneg hX0 _))
    exact (hbits.trans h1).trans (split_pow_le hNd0 hWM hX0 hXG hXn1 hY1 g3
      ((le_max_right _ _).trans (le_max_right j _)) (le_max_left j (max k' k₁)))
  · obtain ⟨c₁, d1, d2⟩ := b5 ω
    have d1' : IsCorrF Γ 0 T 0 ((l.map fun g => g ω).flatMap (FLeg.refine N)) c₁ := by
      rw [← famRefine_flatMap]; exact d1
    obtain ⟨c', d3, d4⟩ := stepped_near_of_nonneg hi hp le_rfl hT hδ (by simp) isHermitian_zero hℓ
      (H.good ω) (H.time' ω) hN0 hNK d1'
    refine ⟨c', d3, ?_⟩
    have d5 : ‖z ω - c₁‖ ≤ 2 * δ := d2
    linarith [norm_sub_le_norm_sub_add_norm_sub (z ω) c₁ c']

/-! ## The proposition -/

/-- **The inputs of the program**: the four numbers `gaussData` that describe the quadrature rule
    for the tolerance `ε = gaussTol m P Γ₀ w (T + 1) (δ/4)`, and the samples of the drives at
    `gaussSteps` equidistant points of each leg, with the entries of the operators and the times. -/
noncomputable def gaussInputs {Ω : Type*} (Γ₀ w T δ ℓ : ℝ) (l : List (Ω → FLeg m P)) :
    Set (Ω → ℂ) :=
  gaussData Ω Γ₀ w (gaussTol m P Γ₀ w (T + 1) (δ / 4)) ∪
    driveSamples l (gaussSteps m P Γ₀ w (T + 1) (δ / 4) ℓ)

lemma window_ge (hm : 0 < m) (P : ℕ) (hT : 0 ≤ T) : 1 ≤ 4 * (m : ℝ) * (P + 1) * (T + 1) := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (0 : ℝ) ≤ P := P.cast_nonneg
  calc (1 : ℝ) ≤ 4 * 1 * (0 + 1) * (0 + 1) := by norm_num
    _ ≤ _ := by gcongr

/-- `4m(P + 1)(T + 1)/(δ/4)` is at most a power of `(2 + T)/δ`. -/
lemma window_le (m P : ℕ) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    2 ≤ (2 + T) / δ ∧ 0 ≤ 4 * m * (P + 1) * (T + 1) / (δ / 4) ∧
      4 * m * (P + 1) * (T + 1) / (δ / 4) ≤ ((2 + T) / δ) ^ (⌈16 * (m : ℝ) * (P + 1)⌉₊ + 1) := by
  have h1 : 2 ≤ (2 + T) / δ := by rw [le_div_iff₀ hδ]; linarith
  refine ⟨h1, by positivity, le_trans ?_ (const_mul_pow_le 1 h1)⟩
  rw [pow_one]
  calc _ = 16 * (m : ℝ) * (P + 1) * ((T + 1) / δ) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith) hδ.le) (by positivity)

/-- **Size of the inputs.** The tolerance satisfies `0 < ε ≤ 1/4`, `1/ε ≤ ((2 + T)/δ)^K`; the rule
    has at most `(3/π) log(1/ε) + 3` nodes; each leg is sampled at at most `((2 + T)/δ)^K (1 + ℓ)`
    points. -/
theorem gaussInputs_size (hm : 0 < m) (P : ℕ) (hΓ : 0 < Γ₀) (hw : 0 < w) : ∃ K : ℕ, ∀ T δ : ℝ,
    0 ≤ T → 0 < δ → δ < 1 / 2 → 0 < gaussTol m P Γ₀ w (T + 1) (δ / 4) ∧
      gaussTol m P Γ₀ w (T + 1) (δ / 4) ≤ 1 / 4 ∧
      1 / gaussTol m P Γ₀ w (T + 1) (δ / 4) ≤ ((2 + T) / δ) ^ K ∧
      ((gaussRule w (gaussTol m P Γ₀ w (T + 1) (δ / 4))).length : ℝ) ≤
        3 / Real.pi * Real.log (1 / gaussTol m P Γ₀ w (T + 1) (δ / 4)) + 3 ∧
      ∀ ℓ : ℝ, 0 ≤ ℓ → (gaussSteps m P Γ₀ w (T + 1) (δ / 4) ℓ : ℝ) ≤
        ((2 + T) / δ) ^ K * (1 + ℓ) := by
  have hA := gaussA_ge hΓ.le hw.le
  have hb := bΓ_nonneg (gaussΓ m Γ₀ w)
  set a := ⌈16 * (m : ℝ) * (P + 1)⌉₊ + 1 with ha
  set c := 16 * (1 + bΓ (gaussΓ m Γ₀ w)) * (P + 1) + 2 with hc
  set K₁ := ⌈16 * gaussA Γ₀ w⌉₊ + a * 2 with hK₁
  set K₂ := ⌈c⌉₊ + 3 with hK₂
  refine ⟨max K₁ K₂, fun T δ hT hδ hδ1 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := window_le m P hT hδ hδ1
  obtain ⟨e1, e2, -, e4⟩ := gaussTol_spec (m := m) (P := P) hΓ.le hw
    (by positivity : 0 < δ / 4) (by linarith) (window_ge hm P hT)
  set X := (2 + T) / δ with hX
  have hX1 : 1 ≤ X := by linarith
  refine ⟨e1, e2, ?_, length_gaussRule_le w e1 e2, fun ℓ hℓ => ?_⟩
  · calc _ ≤ 16 * gaussA Γ₀ w * (4 * m * (P + 1) * (T + 1) / (δ / 4)) ^ 2 := e4
      _ ≤ 16 * gaussA Γ₀ w * (X ^ a) ^ 2 := by gcongr
      _ = 16 * gaussA Γ₀ w * X ^ (a * 2) := by rw [← pow_mul]
      _ ≤ X ^ K₁ := const_mul_pow_le _ h1
      _ ≤ _ := pow_le_pow_right₀ hX1 (le_max_left _ _)
  · have t0 : 0 ≤ 4 * (1 + bΓ (gaussΓ m Γ₀ w)) * (P + 1) * ℓ * (T + 1) ^ 2 / (δ / 4) := by
      positivity
    have t1 : (T + 1) ^ 2 / δ ≤ X ^ 3 := by
      have t2 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
      calc (T + 1) ^ 2 / δ = (T + 1) ^ 2 * (1 / δ) := by ring
        _ ≤ (2 + T) ^ 3 * (1 / δ) ^ 3 := by
            gcongr
            · calc (T + 1) ^ 2 ≤ (2 + T) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
                _ ≤ (2 + T) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
            · exact le_self_pow₀ t2 (by norm_num)
        _ = X ^ 3 := by rw [hX]; ring
    have t3 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
    rw [gaussSteps]
    push_cast
    calc _ ≤ 4 * (1 + bΓ (gaussΓ m Γ₀ w)) * (P + 1) * ℓ * (T + 1) ^ 2 / (δ / 4) + 1 + 1 := by
          linarith [(Nat.ceil_lt_add_one t0).le]
      _ = 16 * (1 + bΓ (gaussΓ m Γ₀ w)) * (P + 1) * ((T + 1) ^ 2 / δ) * ℓ + 2 := by
          field_simp; ring
      _ ≤ 16 * (1 + bΓ (gaussΓ m Γ₀ w)) * (P + 1) * X ^ 3 * ℓ + 2 * X ^ 3 := by gcongr; linarith
      _ ≤ c * X ^ 3 * (1 + ℓ) := by
          have t4 : 0 ≤ 16 * (1 + bΓ (gaussΓ m Γ₀ w)) * (P + 1) * X ^ 3 := by positivity
          have t5 : 0 ≤ X ^ 3 * ℓ := by positivity
          rw [hc]; nlinarith
      _ ≤ X ^ K₂ * (1 + ℓ) := by gcongr; exact const_mul_pow_le _ h1
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Proposition (Gaussian baths at `β = 0`) with rounding.** Let `Γ(ω) = Γ₀ e^{-ω²/w²} 1` with
    `Γ₀, w > 0`. There is a constant `K`, which depends only on the number `m` of spin-orbitals, on
    `P`, `Γ₀` and `w`, such that for all `T ≥ 0` and `δ < 1/2` and for every family `Ω` of instances
    with `n` driven legs on `P + 1` folds, total time at most `T`, parity-even impurity Hamiltonians
    of norm at most `B` and drives with Lipschitz constant `ℓ` (`DriveAdmissible`), one program
    without branches computes the correlators of the continuous bath in the normalized trace. It has
    at most `((2 + T)/δ)^K ((n + 1)(1 + B)(1 + ℓ))^K` steps. Run with every input and every step
    rounded to `2^{-b}`, `b` at most the same bound, it gives them up to `δ`: at most `δ/4` from
    rounding and `3δ/4` from the program. The inputs `gaussInputs` are four real numbers for the
    quadrature rule and the samples of the drives; the program computes the nodes and weights. All
    values and inputs have modulus at most `2^b`. -/
theorem gaussian_correlator_bits (hm : 0 < m) (P : ℕ) (hΓ : 0 < Γ₀) (hw : 0 < w) :
    ∃ K : ℕ, ∀ T δ : ℝ, 0 ≤ T → 0 < δ → δ < 1 / 2 →
      ∀ (Ω : Type u) (B ℓ : ℝ) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
        DriveAdmissible T B ℓ (fun _ => 0) l → ∃ (z : Ω → ℂ) (k b : ℕ),
          BitComputes (gaussInputs Γ₀ w T δ ℓ l) {z} k b (δ / 4) ∧
          (k : ℝ) ≤ ((2 + T) / δ) ^ K * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
          (b : ℝ) ≤ ((2 + T) / δ) ^ K * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
          (∀ x ∈ gaussInputs Γ₀ w T δ ℓ l, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          ∀ ω, ∃ c, (∀ h₀ : IOp m, IsDrivenCorrF (gaussΓ m Γ₀ w) 0 T h₀ (l.map fun g => g ω) c) ∧
            ‖z ω - c‖ ≤ 3 / 4 * δ := by
  obtain ⟨K, h⟩ := gauss_program.{u} hm P hΓ hw
  set a := ⌈16 * (m : ℝ) * (P + 1)⌉₊ + 1 with ha
  refine ⟨a * K, fun T δ hT hδ hδ1 Ω B ℓ l hB hℓ H => ?_⟩
  have H' : DriveAdmissible (T + 1) B ℓ (fun _ => 0) l :=
    { H with time := fun ω => (H.time ω).trans (by linarith) }
  obtain ⟨z, k, b, c1, c2, c3, c4, c5⟩ := h (T + 1) (δ / 4) (by linarith) (by positivity)
    (by linarith) (window_ge hm P hT) Ω B ℓ l hB hℓ H'
  obtain ⟨h1, h2, h3⟩ := window_le m P hT hδ hδ1
  have hX1 : 1 ≤ ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) := by
    have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> linarith
  have key : (4 * m * (P + 1) * (T + 1) / (δ / 4)) ^ K *
      ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ≤
        ((2 + T) / δ) ^ (a * K) * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ (a * K) := by
    rw [pow_mul ((2 + T) / δ)]
    gcongr
    exact Nat.le_mul_of_pos_left K (by omega)
  refine ⟨z, k, b, c1, c2.trans key, c3.trans key, c4, fun ω => ?_⟩
  obtain ⟨c, d1, d2⟩ := c5 ω
  obtain ⟨c', d3⟩ := exists_corrD_of_nonneg (gaussΓ_integrable (Γ₀ := Γ₀) (m := m) hw)
    (gaussΓ_posSemidef hΓ.le) le_rfl hT (h₀ := 0) (by simp) isHermitian_zero hℓ (H.good ω)
    (H.time' ω)
  obtain rfl : c' = c := (d3.mono (by linarith : T ≤ T + 1)).unique (gaussΓ_integrable hw)
    (gaussΓ_posSemidef hΓ.le) hℓ (H.good ω) d1
  exact ⟨c', fun h₀ => d3.zero_congr h₀, d2.trans_eq (by ring)⟩

/-- **Proposition (Gaussian baths at `β = 0`) as a statement about cost.**
    `gaussian_correlator_bits` in exact arithmetic: with a constant `K` that depends only on `m`,
    `P`, `Γ₀` and `w`, for all `T ≥ 0` and `δ < 1/2` one program computes every driven correlator on
    `P + 1` folds in the normalized trace up to `δ` in at most
    `((2 + T)/δ)^K ((n + 1)(1 + B)(1 + ℓ))^K` operations. -/
theorem gaussian_correlator_cost (hm : 0 < m) (P : ℕ) (hΓ : 0 < Γ₀) (hw : 0 < w) :
    ∃ K : ℕ, ∀ T δ : ℝ, 0 ≤ T → 0 < δ → δ < 1 / 2 →
      ∀ (Ω : Type u) (B ℓ : ℝ) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
        DriveAdmissible T B ℓ (fun _ => 0) l → ∃ (z : Ω → ℂ) (k : ℕ),
          Computes (gaussInputs Γ₀ w T δ ℓ l) {z} k ∧
          (k : ℝ) ≤ ((2 + T) / δ) ^ K * ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
          ∀ ω, ∃ c, (∀ h₀ : IOp m, IsDrivenCorrF (gaussΓ m Γ₀ w) 0 T h₀ (l.map fun g => g ω) c) ∧
            ‖z ω - c‖ ≤ δ := by
  obtain ⟨K, h⟩ := gaussian_correlator_bits.{u} hm P hΓ hw
  refine ⟨K, fun T δ hT hδ hδ1 Ω B ℓ l hB hℓ H => ?_⟩
  obtain ⟨z, k, b, c1, c2, -, -, c5⟩ := h T δ hT hδ hδ1 Ω B ℓ l hB hℓ H
  exact ⟨z, k, computes_of_bits c1, c2, fun ω => by
    obtain ⟨c, d1, d2⟩ := c5 ω; exact ⟨c, d1, d2.trans (by linarith)⟩⟩

end ImpurityComplexity.GaussianBath
