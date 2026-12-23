import ImpurityComplexity.DrivenCostContinuum

/-! # Proposition 3(c) in the form of Theorem 1, against the continuum correlator

`floquet_cost_continuum_exp` chooses the parameters of `floquet_cost_continuum`: with
`Y = 4 m (P + 1)(T + β)/δ`, one rule with `K (1 + D) log² Y` nodes and one program compute every
correlator of the continuous bath with the driven band on `P + 1` folds up to `δ`, in at most
`exp (K (P + 1) m (1 + D) log² Y) ((J + 1)(1 + B)(1 + E))³` operations, `J` the number of steps.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Thermofield Exchange Sectorial ComplexConjugate Arith
open MeasureTheory
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

/-- The error budget of `floquet_cost_continuum_exp`. -/
lemma floq_budget {K₀ K L Y W δ T ℓv ℓ b p N : ℝ} (hK₀ : 0 ≤ K₀) (hK : 2304 * K₀ + 18 ≤ K)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hW : 0 < W) (hY : 1 ≤ Y) (hW2 : W ^ 2 ≤ Y ^ 2 * δ)
    (hT : 0 ≤ T) (hTW : T ≤ W) (hL : L ≤ 6 * Y) (hℓv : 0 ≤ ℓv) (hℓ : 0 ≤ ℓ)
    (hb : 0 ≤ b) (hp : 1 ≤ p) (hN : 0 < N) (hNK : K * p * (ℓ * (1 + b) + ℓv) * Y ^ 5 ≤ N) :
    2 * (ℓv * T ^ 2 / N) ≤ 1 ∧
      δ / (16 * W ^ 2) + 24 * K₀ * L * (ℓv * T ^ 2 / N) ≤ δ / (8 * W ^ 2) ∧
      4 * p * (ℓ * (1 + b) * T ^ 2 / N) ≤ δ / 4 := by
  have hY0 : 0 < Y := by linarith
  have hY5 : 0 ≤ Y ^ 5 := by positivity
  have hY25 : Y ^ 2 ≤ Y ^ 5 := pow_le_pow_right₀ hY (by norm_num)
  have hTW2 : T ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hT hTW 2
  have hT2 : T ^ 2 ≤ Y ^ 5 * δ :=
    hTW2.trans (hW2.trans (mul_le_mul_of_nonneg_right hY25 hδ.le))
  have hT5 : T ^ 2 ≤ Y ^ 5 := hT2.trans (mul_le_of_le_one_right hY5 hδ1)
  have hu : 0 ≤ ℓ * (1 + b) := mul_nonneg hℓ (by linarith)
  set u := ℓ * (1 + b) with hud
  have hp0 : 0 ≤ p := by linarith
  set Q := p * (u + ℓv) with hQd
  have hQv : ℓv ≤ Q := by
    rw [hQd]; nlinarith [mul_nonneg hp0 hu, mul_nonneg (sub_nonneg.mpr hp) hℓv]
  have hQu : p * u ≤ Q := by rw [hQd]; nlinarith [mul_nonneg hp0 hℓv]
  have hQ0 : 0 ≤ Q := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hNK' : K * Q * Y ^ 5 ≤ N :=
    calc K * Q * Y ^ 5 = K * p * (u + ℓv) * Y ^ 5 := by rw [hQd]; ring
      _ ≤ N := hNK
  have hKQ : 0 ≤ K * Q := mul_nonneg hK0 hQ0
  have hKQ' := mul_nonneg (sub_nonneg.mpr hK) hQ0
  have hK₀Q := mul_nonneg hK₀ hQ0
  refine ⟨?_, ?_, ?_⟩
  · have a2 : 2 * ℓv ≤ K * Q := by nlinarith
    have h : 2 * (ℓv * T ^ 2) ≤ N :=
      calc 2 * (ℓv * T ^ 2) = 2 * ℓv * T ^ 2 := by ring
        _ ≤ K * Q * Y ^ 5 := mul_le_mul a2 hT5 (sq_nonneg _) hKQ
        _ ≤ N := hNK'
    calc 2 * (ℓv * T ^ 2 / N) = 2 * (ℓv * T ^ 2) / N := by ring
      _ ≤ 1 := (div_le_one hN).mpr h
  · have h2 : T ^ 2 * W ^ 2 ≤ Y ^ 4 * δ := by
      have h4 : W ^ 2 * W ^ 2 ≤ (Y ^ 2 * δ) * (Y ^ 2 * δ) :=
        mul_le_mul hW2 hW2 (by positivity) (by positivity)
      have h3 : (Y ^ 2 * δ) * (Y ^ 2 * δ) ≤ Y ^ 4 * δ := by
        have : Y ^ 4 * δ ^ 2 ≤ Y ^ 4 * δ := by gcongr; nlinarith
        nlinarith
      calc T ^ 2 * W ^ 2 ≤ W ^ 2 * W ^ 2 := by gcongr
        _ ≤ _ := h4.trans h3
    have a3 : 2304 * K₀ * ℓv ≤ K * Q := by
      nlinarith [mul_nonneg hK₀ (sub_nonneg.mpr hQv)]
    have key : 24 * K₀ * L * (ℓv * T ^ 2 / N) ≤ δ / (16 * W ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have e : 24 * K₀ * L * (ℓv * T ^ 2 / N) * (16 * W ^ 2) =
          384 * K₀ * L * ℓv * (T ^ 2 * W ^ 2) / N := by field_simp; ring
      rw [e, div_le_iff₀ hN]
      have hc0 : 0 ≤ 384 * K₀ * ℓv := by positivity
      calc 384 * K₀ * L * ℓv * (T ^ 2 * W ^ 2) = 384 * K₀ * ℓv * L * (T ^ 2 * W ^ 2) := by
            ring
        _ ≤ 384 * K₀ * ℓv * (6 * Y) * (Y ^ 4 * δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL hc0) h2 (by positivity) (by positivity)
        _ = δ * (2304 * K₀ * ℓv * Y ^ 5) := by ring
        _ ≤ δ * (K * Q * Y ^ 5) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a3 hY5) hδ.le
        _ ≤ δ * N := mul_le_mul_of_nonneg_left hNK' hδ.le
    have e2 : δ / (8 * W ^ 2) = δ / (16 * W ^ 2) + δ / (16 * W ^ 2) := by field_simp; ring
    rw [e2]; linarith
  · rw [show 4 * p * (u * T ^ 2 / N) = 4 * p * u * T ^ 2 / N by ring, div_le_iff₀ hN]
    have a4 : 16 * (p * u) ≤ K * Q := by nlinarith [mul_nonneg hp0 hu]
    calc 4 * p * u * T ^ 2 ≤ 4 * p * u * (Y ^ 5 * δ) :=
          mul_le_mul_of_nonneg_left hT2 (by positivity)
      _ = δ / 4 * (16 * (p * u) * Y ^ 5) := by ring
      _ ≤ δ / 4 * (K * Q * Y ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a4 hY5) (by linarith)
      _ ≤ δ / 4 * N := mul_le_mul_of_nonneg_left hNK' (by linarith)

lemma expo_floq_le {K₀ L lY p₁ p₂ p₃ c K : ℝ} (hK₀ : 0 ≤ K₀) (hL0 : 0 ≤ L) (hL : L ≤ 6 * lY)
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃) (hc : 0 ≤ c)
    (hK : 36 * (50 + 13 * K₀) + c ≤ K) :
    (50 + 13 * K₀) * p₁ * p₂ * p₃ * L ^ 2 + c * lY ^ 2 ≤ K * p₁ * p₂ * p₃ * lY ^ 2 :=
  calc (50 + 13 * K₀) * p₁ * p₂ * p₃ * L ^ 2 + c * lY ^ 2 =
        (50 + 13 * K₀) * p₁ * (p₂ * p₃) * L ^ 2 + c * lY ^ 2 := by ring
    _ ≤ K * p₁ * (p₂ * p₃) * lY ^ 2 :=
        expo_band_le hK₀ hL0 hL hp₁ (one_le_mul_of_one_le_of_one_le hp₂ hp₃) hc hK
    _ = K * p₁ * p₂ * p₃ * lY ^ 2 := by ring

/-- The number of operations of `floquet_cost_continuum` in the form of Theorem 1. -/
lemma count_floq_le {J B E T' βB lδ Z x y z : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hT' : 0 ≤ T') (hZ1 : 1 ≤ Z) (hTZ : T' ≤ Z) (hβB0 : 0 ≤ βB) (hβB : βB ≤ Z * B)
    (hlδ0 : 0 ≤ lδ) (hlδ : lδ ≤ Z) (hZ : 120 * Z ^ 4 ≤ Real.exp y) (hxy : x + y ≤ z) :
    Real.exp x * ((J + 2) * ((1 + B + E) * T' + 2) *
      (J + 2 * ((1 + B + E) * T') + βB + lδ + 13)) ≤
      Real.exp z * ((J + 1) * (1 + B) * (1 + E)) ^ 3 := by
  have hEZ : 1 + E ≤ (1 + E) * Z := by nlinarith
  have hp := poly_band hJ hB hE hT' hZ1 hE hEZ hTZ hβB0 hβB hlδ0 hlδ
  have hX : 0 ≤ (1 + B + E) * T' := mul_nonneg (by linarith) hT'
  have h0 : 0 ≤ (J + 2) * ((1 + B + E) * T' + 2) := mul_nonneg (by linarith) (by linarith)
  have h13 : (J + 2) * ((1 + B + E) * T' + 2) * (J + 2 * ((1 + B + E) * T') + βB + lδ + 13) ≤
      (J + 2) * ((1 + B + E) * T' + 2) * (J + 2 * ((1 + B + E) * T') + βB + lδ + 15) :=
    mul_le_mul_of_nonneg_left (by linarith) h0
  set A := (J + 1) * (1 + B) * (1 + E) with hAd
  have hA0 : 0 ≤ A ^ 3 := pow_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (by linarith)) 3
  have hx0 := (Real.exp_pos x).le
  calc _ ≤ Real.exp x * (120 * Z ^ 4 * A ^ 3) := mul_le_mul_of_nonneg_left (h13.trans hp) hx0
    _ = Real.exp x * (120 * Z ^ 4) * A ^ 3 := by ring
    _ ≤ Real.exp x * Real.exp y * A ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ hx0) hA0
    _ = Real.exp (x + y) * A ^ 3 := by rw [Real.exp_add]
    _ ≤ Real.exp z * A ^ 3 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxy) hA0

/-- **Proposition 3(c) in the form of Theorem 1, against the continuous bath.** For a driven band
    as in `floquet_cost_continuum`, with `Y = 4 m (P + 1)(T + β)/δ ≥ 1/δ`: one rule with
    `K (1 + D) log² Y` nodes, and with `N ≥ K (P + 1)(ℓ (1 + b) + ℓ_v) Y⁵` steps per leg one
    program computes, for every instance, every correlator `c` of the continuous bath with the
    driven band on `P + 1` folds (`IsDrivenCorrCF`) up to `δ`, in at most
    `exp (K (P + 1) m (1 + D) log² Y) ((J + 1)(1 + B)(1 + E))³` operations, `J = n (N + 1)` steps
    for `n` legs. `K` depends only on the class of the band, not on `D`. The correlator exists. -/
theorem floquet_cost_continuum_exp {m : ℕ} (hm : 0 < m) {S : Finset ℝ} (hπ : Real.pi ∈ S)
    (hπ' : -Real.pi ∈ S) (hS : ∀ x ∈ S, |x| ≤ Real.pi) {σ C r a : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hC : 0 ≤ C) (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (εc : ℝ → ℂ → ℂ) (εbar : ℂ → ℂ)
      (ψ : ℝ → ℂ → ℂ) (t D E ℓx ℓv : ℝ), 0 ≤ D → 0 ≤ E → 0 ≤ ℓv →
      Floquet.Band S σ C r a Γ (εc 0) εbar ψ t D →
      Integrable (fun x : ℝ => Γ x) → (∀ x : ℝ, (Γ x).PosSemidef) →
      (∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → Γ x = 0) →
      (∀ (z : ℂ) (s s' : ℝ),
        ∫ v in s'..s, εc v z = Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z) →
      (∀ v x : ℝ, (εc v x).im = 0) →
      (∀ x y : ℝ, ∀ v ∈ Set.Icc 0 t, |(εc v x).re - (εc v y).re| ≤ ℓx * |x - y|) →
      (∀ z : ℂ, (z ∈ Floquet.band S σ ∨ z.im = 0) → ∀ v v',
        ‖εc v z - εc v' z‖ ≤ ℓv * |v - v'|) →
      (∀ v, ∀ z ∈ Floquet.band S σ, ‖εc v z‖ ≤ E) →
      ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → T ≤ t → 0 < δ → δ < 1 / 2 →
        1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * (1 + D) * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)) (N : ℕ),
          0 ≤ B → 0 ≤ ℓ → DriveAdmissible T B ℓ h₀ l → N ≠ 0 →
          K * (P + 1) * (ℓ * (1 + bΓ Γ) + ℓv) * (4 * m * (P + 1) * (T + β) / δ) ^ 5 ≤ N →
          ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputsQ Γ (εc 0) q β h₀
              (fun _ v i => εc v (knode q i)) (l.flatMap (famRefine N))) {z} k ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * m * (1 + D) *
                Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) *
              ((l.length * (N + 1) + 1) * (1 + B) * (1 + E)) ^ 3 ∧
            ∀ ω, (∃ c, IsDrivenCorrCF Γ (lev εc) β T (h₀ ω) (l.map (· ω)) c) ∧
              ∀ c, IsDrivenCorrCF Γ (lev εc) β T (h₀ ω) (l.map (· ω)) c → ‖z ω - c‖ ≤ δ := by
  obtain ⟨K₀, hK₀, hc⟩ := floquet_cost_continuum.{u} hm hπ hπ' hS hσ hσ1 hC hr ha
  obtain ⟨K, hK0, hKa, hKb⟩ : ∃ K : ℝ, 0 < K ∧ 36 * (50 + 13 * K₀) + 36 ≤ K ∧
      2304 * K₀ + 18 ≤ K :=
    ⟨36 * (50 + 13 * K₀) + 36 + (2304 * K₀ + 18), by linarith, by linarith, by linarith⟩
  refine ⟨K, hK0, fun Γ εc εbar ψ t D E ℓx ℓv hD hE hℓv Bd hi hp hsupp hint hreal hx hlip hEb
    P β T δ hβ hT hTt hδ hδ2 hW => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hP1 : (1 : ℝ) ≤ P + 1 := by linarith [(P.cast_nonneg : (0 : ℝ) ≤ P)]
  have hD1 : (1 : ℝ) ≤ 1 + D := by linarith
  have hmP : 1 ≤ 4 * (m : ℝ) * (P + 1) := by nlinarith
  obtain ⟨W, hWd⟩ : ∃ W : ℝ, W = 4 * m * (P + 1) * (T + β) := ⟨_, rfl⟩
  rw [← hWd] at hW ⊢
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = W / δ := ⟨_, rfl⟩
  rw [← hYd]
  have hδ1 : δ ≤ 1 := by linarith
  have hW0 : 0 < W := by linarith
  have hWeq : W = Y * δ := by rw [hYd]; field_simp
  have hY2 : 2 ≤ Y := by rw [hYd, le_div_iff₀ hδ]; linarith
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hWY : W ≤ Y := by rw [hWeq]; nlinarith
  have hδY : 1 / δ ≤ Y := by rw [hYd]; gcongr
  have hTβ : T + β ≤ W := by rw [hWd]; nlinarith
  have hW2 : W ^ 2 ≤ Y ^ 2 * δ := by
    rw [hWeq]
    have : δ ^ 2 ≤ δ := by nlinarith
    calc (Y * δ) ^ 2 = Y ^ 2 * δ ^ 2 := by ring
      _ ≤ Y ^ 2 * δ := by gcongr
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = δ / (16 * W ^ 2) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; positivity
  have hε2 : ε < 1 / 2 := by
    rw [hεd, div_lt_iff₀ (by positivity)]; nlinarith
  have hLε : Real.log (1 / ε) ≤ 6 * Real.log Y := by
    have e : 1 / ε = 16 * W * Y := by rw [hεd, hYd]; field_simp
    have h1 : 1 / ε ≤ Y ^ 6 := by
      rw [e]
      have h16 : (16 : ℝ) ≤ Y ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ Y ^ 4 := pow_le_pow_left₀ (by norm_num) hY2 4
      calc 16 * W * Y ≤ Y ^ 4 * Y * Y := by gcongr
        _ = Y ^ 6 := by ring
    calc Real.log (1 / ε) ≤ Real.log (Y ^ 6) := Real.log_le_log (by positivity) h1
      _ = 6 * Real.log Y := by rw [Real.log_pow]; push_cast; ring
  have hL0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hLY : Real.log (1 / ε) ≤ 6 * Y := by
    have := Real.log_le_sub_one_of_pos hY0
    linarith
  obtain ⟨q, hq1, hrest⟩ :=
    hc Γ εc εbar ψ t D E ℓx ℓv hD hE hℓv Bd hi hp hsupp hint hreal hx hlip hEb ε hε hε2
  refine ⟨q, ?_, fun Ω B ℓ h₀ l N hB hℓ H hN hNK => ?_⟩
  · have hL2 : Real.log (1 / ε) ^ 2 ≤ 36 * Real.log Y ^ 2 := by nlinarith
    calc (q.length : ℝ) ≤ K₀ * (1 + D) * Real.log (1 / ε) ^ 2 := hq1
      _ ≤ K₀ * (1 + D) * (36 * Real.log Y ^ 2) :=
          mul_le_mul_of_nonneg_left hL2 (mul_nonneg hK₀.le (by linarith))
      _ = 36 * K₀ * (1 + D) * Real.log Y ^ 2 := by ring
      _ ≤ K * (1 + D) * Real.log Y ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (sq_nonneg _)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  obtain ⟨b1, b2, b3⟩ := floq_budget hK₀.le hKb hδ hδ1 hW0 hY1 hW2 hT (by linarith) hLY
    hℓv hℓ (bΓ_nonneg Γ) hP1 hN0 hNK
  rw [← hεd] at b2
  have hηW : δ / (8 * W ^ 2) * W ^ 2 = δ / 8 := by field_simp
  have hs : δ / (8 * W ^ 2) * W ^ 2 < 1 / 4 := by rw [hηW]; linarith
  rw [hWd] at hs b2
  obtain ⟨z, k, c1, c2, c3⟩ := hrest Ω P β T (δ / 4) B ℓ _ h₀ l N hβ hT hTt (by linarith)
    (by linarith) hB hℓ H hN b1 b2 hs
  rw [← hWd] at c3
  refine ⟨z, k, c1, c2.trans ?_, fun ω => ⟨(c3 ω).1, fun c hc => ((c3 ω).2 c hc).trans ?_⟩⟩
  · have hY3 : Y ≤ Y ^ 3 := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ 3 := pow_le_pow_right₀ hY1 (by norm_num)
    refine count_floq_le (Z := Y ^ 3) (by positivity) hB hE (by linarith) (one_le_pow₀ hY1)
      (by linarith) (mul_nonneg hβ.le hB) (mul_le_mul_of_nonneg_right (by linarith) hB)
      (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith))
      (log_le_pow hδ hδY hY2 le_rfl) (exp_120 hY2 3) ?_
    push_cast
    exact expo_floq_le hK₀.le hL0 hLε hP1 hm1 hD1 (by norm_num) (by linarith)
  · have : 4 * (δ / (8 * W ^ 2) * W ^ 2) = δ / 2 := by rw [hηW]; ring
    linarith

end ImpurityComplexity.Folds
