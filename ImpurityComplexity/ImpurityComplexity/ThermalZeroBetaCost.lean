import ImpurityComplexity.ThermalZeroBetaProgram

/-!
# The cost of Theorem 1 for every `β ≥ 0`

The theorems of `TheoremOneCost`, `SmoothCost`, `AnalyticCost` and `BitWeights` with `0 ≤ β` in
place of `0 < β`, so that infinite temperature is included, with the same inputs and the same form
of the bounds. Sectorial densities: `theorem_one_cost_exp_of_nonneg`,
`theorem_one_cost_smooth_exp_of_nonneg` (Lipschitz drives) and `theorem_one_bits_of_nonneg`
(rounding). Analytic sectorial densities: `theorem_one_cost_analytic_exp_of_nonneg` and
`theorem_one_cost_analytic_smooth_exp_of_nonneg`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory Arith
open AnalyticSectorial (IsAnalyticSectorial)
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

variable {m : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ}

/-! ## Sectorial densities -/

section sectorial
variable {σ C r a : ℝ}

/-- Rules for sectorial densities with the sizes that enter the cost: nodes, weights and values of
    `Γ` at most `(W/δ)^K`, total mass at most `K log(W/δ)`. -/
theorem sectorial_rules_sized (G : IsSectorial Γ S σ C r a) : ∃ K : ℝ, 0 < K ∧ ∀ W δ : ℝ,
    1 ≤ W → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤ K * Real.log (W / δ) ^ 2 ∧
      (∀ p ∈ q, |p.1.im| ≤ |p.1.re| ∧ ‖p.1‖ ≤ Real.exp (K * Real.log (W / δ)) ∧
        ‖p.2‖ ≤ Real.exp (K * Real.log (W / δ)) ∧ ‖Γ p.1‖ ≤ Real.exp (K * Real.log (W / δ))) ∧
      mass Γ q ≤ K * Real.log (W / δ) ∧ ∀ β T, IsQuad Γ β T (δ / (16 * W ^ 2)) q := by
  obtain ⟨K, hK, hq⟩ := quadrature_bits G
  refine ⟨36 * K, by positivity, fun W δ hW hδ hδ2 => ?_⟩
  obtain ⟨h1, h2, -⟩ := eps_ok hW hδ hδ2
  obtain ⟨h3, h4⟩ := log_eps_le hW hδ hδ2
  have hL := log_ge hW hδ hδ2
  obtain ⟨q, a1, a2, a3, a4, a5⟩ := hq _ h1 h2
  have h5 : K * Real.log (1 / (δ / (16 * W ^ 2))) ≤ 36 * K * Real.log (W / δ) := by nlinarith
  have h6 := Real.exp_le_exp.mpr h5
  refine ⟨q, a1.trans ?_, fun p hp => ⟨(dom_sub G.zero_mem G.σ_pos G.σ_le (a2 p hp).1).le,
    (a2 p hp).2.2.trans h6, (a4 p hp).1.trans h6, (a4 p hp).2.2.trans h6⟩, a3.trans h5,
    fun β T s u hs _ hu huβ => (a5 _ (adm_kernel hu huβ hs)).2⟩
  calc _ ≤ K * (6 * Real.log (W / δ)) ^ 2 := by gcongr
    _ = _ := by ring

/-- **Theorem 1 as a statement about cost, `β ≥ 0`.** `theorem_one_cost_exp` including infinite
    temperature: let the spectral density `Γ` be sectorial and positive on the real axis. With a
    constant `K` that depends only on `Γ`, one program without branches computes the correlators of
    the continuous bath up to `2δ` in at most `exp(K (P + 1) log²(W/δ)) ((J + 1)(1 + B))^K`
    operations, `W = 4m(P + 1)(T + β) ≥ 1`. The inputs are `β`, the data of the bath at
    `K log²(W/δ)` nodes, and the entries of `h₀` and of the `J` steps. -/
theorem theorem_one_cost_exp_of_nonneg (G : IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 ≤ β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)), 0 ≤ B →
          Admissible T B h₀ l → ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputs Γ q β h₀ l) {z} k ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) *
              ((l.length + 1) * (1 + B)) ^ K ∧
            ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K₀, hK₀, hr⟩ := sectorial_rules_sized G
  obtain ⟨k₀, hk₀⟩ := Par.F_poly (m := m) hK₀
  set K := max ⌈K₀⌉₊ k₀ with hK
  have hKK : K₀ ≤ K := (Nat.le_ceil K₀).trans (by exact_mod_cast le_max_left _ _)
  refine ⟨6 * m * (K + 4) + 6 * K, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2, q3, q4⟩ := hr _ δ hW hδ hδ1
  have q1' : (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 :=
    q1.trans (by gcongr)
  refine ⟨q, q1'.trans (by gcongr; omega), fun Ω B h₀ l hB H => ?_⟩
  obtain ⟨z, k, k1, k2, k3⟩ := cost_of_rule_of_nonneg hK₀ hk₀ (sectorial_int G) hp hβ hT hδ hδ1 hW
    q1 (fun p hp => ⟨.inl (q2 p hp).1, (q2 p hp).2.1⟩) q3 (q4 β T) hB H
  have hY : 2 ≤ 4 * m * (P + 1) * (T + β) / δ := by rw [le_div_iff₀ hδ]; linarith
  have h1 : (1 : ℝ) ≤ (l.length + 1) * (P + 1) * (1 + B) *
      (4 * m * (P + 1) * (T + β) / δ) := by
    have h2 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> linarith
  exact ⟨z, k, k1, (k2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (le_max_right _ _)) (by positivity))).trans (cost_exp hB hY q1'), k3⟩

/-- **Theorem 1 as a statement about cost, Lipschitz drives, `β ≥ 0`.**
    `theorem_one_cost_smooth_exp` including infinite temperature: with
    `N = ⌈4 (1 + b) (P + 1) ℓ T²/δ⌉₊ + 1` constant steps for each of the `n` legs, `b = bΓ Γ`, one
    program computes the driven correlators up to `3δ` from the values of the drives at the points
    `k t/N` in at most `exp(K (P + 1) log²(W/δ)) ((n + 1)(1 + B)(1 + ℓ))^K` operations,
    `W = 4m(P + 1)(T + β) ≥ 1`. -/
theorem theorem_one_cost_smooth_exp_of_nonneg (G : IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 ≤ β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (z : Ω → ℂ) (k : ℕ),
            Computes (smoothInputs Γ q β h₀ l
              (⌈4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1)) {z} k ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) *
              ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧ ‖z ω - c‖ ≤ 3 * δ := by
  obtain ⟨K₁, h⟩ := theorem_one_cost_exp_of_nonneg.{u} G hp
  have hb := bΓ_nonneg Γ
  have hc0 : 0 ≤ 4 * (1 + bΓ Γ) := by positivity
  set K := max K₁ ⌈K₁ * (4 * (4 * (1 + bΓ Γ)) + 13)⌉₊ with hK
  have hK₁ : (K₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
  have hKc : K₁ * (4 * (4 * (1 + bΓ Γ)) + 13) ≤ K :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨K, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2⟩ := h P β T δ hβ hT hδ hδ1 hW
  refine ⟨q, q1.trans (by gcongr), fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  obtain ⟨z, k, k1, k2, k3⟩ := smooth_count_of_nonneg (sectorial_int G) hp hβ hT hδ hδ1 hW
    (Real.exp_pos _).le hB hℓ (fun l => q2 Ω B h₀ l hB) H
  refine ⟨z, k, k1, k2.trans ?_, k3⟩
  set c := 4 * (1 + bΓ Γ) with hc
  set Y := 4 * m * (P + 1) * (T + β) / δ with hY
  set L := Real.log Y with hL
  have hY2 : 2 ≤ Y := by rw [hY, le_div_iff₀ hδ]; linarith
  have hP : (0 : ℝ) ≤ P := P.cast_nonneg
  set X := ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) with hX
  have hX1 : 1 ≤ X := by
    have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ X := by rw [hX]; gcongr <;> linarith
  have s4 : ((c + 3) * Y ^ 2) ^ K₁ ≤ Real.exp (K₁ * (4 * c + 12) * (P + 1) * L ^ 2) := by
    calc _ ≤ Real.exp ((4 * c + 12) * L ^ 2) ^ K₁ := by gcongr; exact smooth_sq_le_exp hc0 hY2
      _ = Real.exp (K₁ * ((4 * c + 12) * L ^ 2)) := by rw [← Real.exp_natCast_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have : 0 ≤ K₁ * ((4 * c + 12) * L ^ 2) * P := by positivity
          nlinarith
  calc _ ≤ Real.exp (K₁ * (P + 1) * L ^ 2) * Real.exp (K₁ * (4 * c + 12) * (P + 1) * L ^ 2) *
          X ^ K := by
        gcongr
        exact le_max_left _ _
    _ = Real.exp (K₁ * (4 * c + 13) * (P + 1) * L ^ 2) * X ^ K := by
          rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (K * (P + 1) * L ^ 2) * X ^ K := by gcongr

/-- **Theorem 1 with rounding, `β ≥ 0`.** `theorem_one_bits'` including infinite temperature: the
    program of `theorem_one_cost_exp_of_nonneg`, run with every input and every step rounded to
    `2^{-b}`, computes the correlators of the continuous bath up to `3δ`, with
    `b ≤ N³ X^K (1 + K log Y)`, `Y = 4m(P + 1)(T + β)/δ`, `X = (J + 1)(P + 1)(1 + B) Y` and
    `N = 4^((P + 1) m (M + 1))`. All its values, and the inputs, have modulus at most `2^b`. -/
theorem theorem_one_bits_of_nonneg (G : IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 ≤ β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        (∀ p ∈ q, ‖p.2‖ ≤ (4 * m * (P + 1) * (T + β) / δ) ^ K ∧
          ∀ α α', ‖Γ p.1 α α'‖ ≤ (4 * m * (P + 1) * (T + β) / δ) ^ K) ∧
        ∀ (Ω : Type u) (B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)), 0 ≤ B →
          Admissible T B h₀ l → ∃ (z : Ω → ℂ) (k b : ℕ),
            BitComputes (inputs Γ q β h₀ l) {z} k b δ ∧
            (k : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
              ((l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K ∧
            (b : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
              ((l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K *
                (1 + K * Real.log (4 * m * (P + 1) * (T + β) / δ)) ∧
            (∀ x ∈ inputs Γ q β h₀ l, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K₀, hK₀, hr⟩ := sectorial_rules_sized G
  obtain ⟨k₀, hk₀⟩ := Par.F_poly (m := m) hK₀
  obtain ⟨k₁, hk₁⟩ := Par.Bb_poly (m := m) hK₀ (k₀ + 1)
  set K := max ⌈K₀⌉₊ (max (k₀ + 1) k₁) with hK
  have hKK : K₀ ≤ K := (Nat.le_ceil K₀).trans (by exact_mod_cast le_max_left _ _)
  have hk₀K : k₀ + 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk₁K : k₁ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2, q3, q4⟩ := hr _ δ hW hδ hδ1
  have hY1 : 1 ≤ 4 * m * (P + 1) * (T + β) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hEW : Real.exp (K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ)) ≤
      (4 * m * (P + 1) * (T + β) / δ) ^ K := by
    have hl := Real.log_nonneg hY1
    conv_rhs => rw [← Real.exp_log (by linarith : (0 : ℝ) < 4 * m * (P + 1) * (T + β) / δ)]
    rw [← Real.exp_natCast_mul]
    gcongr
  have hWq : ∀ p ∈ q, ‖p.2‖ ≤ (4 * m * (P + 1) * (T + β) / δ) ^ K ∧
      ∀ α α', ‖Γ p.1 α α'‖ ≤ (4 * m * (P + 1) * (T + β) / δ) ^ K := fun p hp =>
    ⟨(q2 p hp).2.2.1.trans hEW, fun α α' =>
      (norm_apply_le_l2_opNorm _ α α').trans ((q2 p hp).2.2.2.trans hEW)⟩
  refine ⟨q, q1.trans (by gcongr), hWq, fun Ω B h₀ l hB H => ?_⟩
  set θ := parOf (B := B) l.length P q.length hβ hT hδ hδ1 hW hB q1 with hθ
  have hY : θ.Y = 4 * m * (P + 1) * (T + β) / δ := parOf_Y ..
  have hX : θ.X = (l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ) :=
    parOf_X ..
  have hW1 : 1 ≤ (4 * m * (P + 1) * (T + β) / δ) ^ K := one_le_pow₀ hY1
  obtain ⟨z, k, R, r1, h1, h2, h3, h4, h5⟩ := bprog_of_par (Γ := Γ) hK₀ θ hβ (parOf_beta ..) hT
    (parOf_time ..) rfl hW1 hWq (fun p hp => .inl (q2 p hp).1)
    (fun p hp => by rw [hY]; exact (q2 p hp).2.1)
    (gen_of_mass θ hβ rfl (fun p hp => .inl (q2 p hp).1)
      (fun p hp => by rw [hY]; exact (q2 p hp).2.1) (by rw [hY]; exact q3))
    (fun h₀ l H hh hl hlT => corr_of_rule_of_nonneg (sectorial_int G) hp hβ hδ hδ1 hW (q4 β T) H hh
      hl hlT) (Ω := Ω) (h₀ := h₀) (l := l) rfl H
  have hN1 : (1 : ℝ) ≤ ((4 ^ ((θ.P + 1) * m * (θ.M + 1)) : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast Nat.one_le_pow _ _ (Nat.pow_pos (by norm_num))
  have hX2 : 2 ≤ θ.X := θ.X_ge
  have hkn : ((k + 1 : ℕ) : ℝ) ≤ ((4 ^ ((θ.P + 1) * m * (θ.M + 1)) : ℕ) : ℝ) ^ 3 *
      θ.X ^ (k₀ + 1) := by
    have h6 := h2.trans (mul_le_mul_of_nonneg_left (hk₀ θ) (by positivity))
    have h7 : (1 : ℝ) ≤ ((4 ^ ((θ.P + 1) * m * (θ.M + 1)) : ℕ) : ℝ) ^ 3 * θ.X ^ k₀ :=
      one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ (by linarith))
    rw [pow_succ θ.X, ← mul_assoc]
    push_cast at h6 h7 ⊢
    nlinarith
  have hμ : 0 < Real.exp (-θ.β * θ.B) / 4 := by positivity
  have hμ1 : Real.exp (-θ.β * θ.B) / 4 ≤ 1 := by
    have : Real.exp (-θ.β * θ.B) ≤ 1 := Real.exp_le_one_iff.mpr (by
      nlinarith [θ.β_pos, θ.B_nonneg])
    linarith
  have hBit := (h1.le (Nat.le_succ k)).bitComputes (ε := δ) h3 r1 hμ hμ1 hδ (by linarith)
  obtain ⟨-, hpow⟩ := bits_spec (k + 1) r1 hμ hμ1 hδ (by linarith)
  have hb := Par.bits_bound θ hK₀ (n := k + 1) (k := k₀ + 1) hW1 hkn h4 r1
  have hXK : ∀ j : ℕ, j ≤ K → θ.X ^ j ≤ θ.X ^ K := fun j hj => pow_le_pow_right₀ (by linarith) hj
  have eN : ((4 ^ ((θ.P + 1) * m * (θ.M + 1)) : ℕ) : ℝ) = 4 ^ ((P + 1) * m * (q.length + 1)) := by
    push_cast; rfl
  rw [eN] at hkn hb
  refine ⟨z, k + 1, _, hBit, ?_, ?_, fun x hx ω => (h3 x hx ω).trans (hpow (by omega)), h5⟩
  · rw [← hX]
    exact hkn.trans (mul_le_mul_of_nonneg_left (hXK _ hk₀K) (by positivity))
  · rw [← hX]
    refine hb.trans ?_
    have hBX : θ.Bb (k₀ + 1) ≤ θ.X ^ K := (hk₁ θ).trans (hXK _ hk₁K)
    have hl : 0 ≤ Real.log (4 * m * (P + 1) * (T + β) / δ) := Real.log_nonneg hY1
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBX (by positivity))
      (by positivity)

end sectorial

/-! ## Analytic sectorial densities -/

section analytic
variable {σ h₁ C c₁ : ℝ}

/-- **Theorem 1 as a statement about cost, analytic sectorial densities, `β ≥ 0`.**
    `theorem_one_cost_analytic_exp` including infinite temperature: at most
    `(W/δ)^(K (P + 1) [log(2 + β) + log log(W/δ)]) ((J + 1)(1 + B))^K` operations. -/
theorem theorem_one_cost_analytic_exp_of_nonneg (G : IsAnalyticSectorial Γ S σ h₁ C c₁)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 ≤ β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        ∀ (Ω : Type u) (B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)), 0 ≤ B →
          Admissible T B h₀ l → ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputs Γ q β h₀ l) {z} k ∧
            (k : ℝ) ≤ (4 * m * (P + 1) * (T + β) / δ) ^ ((K : ℝ) * (P + 1) *
                (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ)))) *
              ((l.length + 1) * (1 + B)) ^ K ∧
            ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨Ka, hKa, hr⟩ := analytic_rules_of_nonneg G
  have hK₀ : 0 < 3 * Ka := by positivity
  obtain ⟨k₀, hk₀⟩ := Par.F_poly (m := m) hK₀
  set K := max ⌈Ka⌉₊ k₀ with hK
  have hKK : Ka ≤ K := (Nat.le_ceil Ka).trans (by exact_mod_cast le_max_left _ _)
  refine ⟨6 * m * (K + 8) + 12 * K, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2, q3, q4⟩ := hr β _ δ hβ hW hδ hδ1
  have hX := loglog_ge_of_nonneg hW hδ hδ1 hβ
  have hXL := loglog_le_of_nonneg hβ hT hδ hδ1 hW
  have hL := log_ge hW hδ hδ1
  have hY : 2 ≤ 4 * m * (P + 1) * (T + β) / δ := by rw [le_div_iff₀ hδ]; linarith
  set Y := 4 * m * (P + 1) * (T + β) / δ with hYdef
  set X := Real.log (2 + β) + Real.log (Real.log Y) with hXdef
  have q1' : (q.length : ℝ) ≤ K * X * Real.log Y := q1.trans (by gcongr)
  have hK' : (K : ℝ) ≤ (6 * m * (K + 8) + 12 * K : ℕ) := by exact_mod_cast (by omega)
  refine ⟨q, q1'.trans (by gcongr), fun Ω B h₀ l hB H => ?_⟩
  have r1 : (q.length : ℝ) ≤ 3 * Ka * Real.log Y ^ 2 := by
    calc (q.length : ℝ) ≤ Ka * X * Real.log Y := q1
      _ ≤ Ka * (3 * Real.log Y) * Real.log Y := by gcongr
      _ = _ := by ring
  have r2 : Ka * Real.log Y ≤ 3 * Ka * Real.log Y := by nlinarith
  have r3 : Ka ≤ 3 * Ka * Real.log Y := by nlinarith
  obtain ⟨z, k, k1, k2, k3⟩ := cost_of_rule_of_nonneg hK₀ hk₀ (analytic_int G) hp hβ hT hδ hδ1 hW
    r1 (fun p hp => ⟨(q2 p hp).2.1, ((q2 p hp).2.2.trans r2).trans
      (by linarith [Real.add_one_le_exp (3 * Ka * Real.log Y)])⟩) (q3.trans r3) (q4 T) hB H
  have h1 : (1 : ℝ) ≤ (l.length + 1) * (P + 1) * (1 + B) * Y := by
    have h2 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> linarith
  exact ⟨z, k, k1, (k2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _))
    (by positivity))).trans (cost_pow_analytic hB hY hX q1'), k3⟩

/-- **Theorem 1 as a statement about cost, analytic sectorial densities, Lipschitz drives,
    `β ≥ 0`.** `theorem_one_cost_analytic_smooth_exp` including infinite temperature: at most
    `(W/δ)^(K (P + 1) [log(2 + β) + log log(W/δ)]) ((n + 1)(1 + B)(1 + ℓ))^K` operations. -/
theorem theorem_one_cost_analytic_smooth_exp_of_nonneg (G : IsAnalyticSectorial Γ S σ h₁ C c₁)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 ≤ β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (z : Ω → ℂ) (k : ℕ),
            Computes (smoothInputs Γ q β h₀ l
              (⌈4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1)) {z} k ∧
            (k : ℝ) ≤ (4 * m * (P + 1) * (T + β) / δ) ^ ((K : ℝ) * (P + 1) *
                (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ)))) *
              ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧ ‖z ω - c‖ ≤ 3 * δ := by
  obtain ⟨K₁, h⟩ := theorem_one_cost_analytic_exp_of_nonneg.{u} G hp
  have hb := bΓ_nonneg Γ
  have hc0 : 0 ≤ 4 * (1 + bΓ Γ) := by positivity
  set K := max K₁ ⌈K₁ * (8 * (4 * (1 + bΓ Γ)) + 25)⌉₊ with hK
  have hK₁ : (K₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
  have hKc : K₁ * (8 * (4 * (1 + bΓ Γ)) + 25) ≤ K :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨K, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2⟩ := h P β T δ hβ hT hδ hδ1 hW
  have hX := loglog_ge_of_nonneg hW hδ hδ1 hβ
  have hL := log_ge hW hδ hδ1
  have hY2 : 2 ≤ 4 * m * (P + 1) * (T + β) / δ := by rw [le_div_iff₀ hδ]; linarith
  refine ⟨q, q1.trans (by gcongr), fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  obtain ⟨z, k, k1, k2, k3⟩ := smooth_count_of_nonneg (analytic_int G) hp hβ hT hδ hδ1 hW
    (Real.rpow_nonneg (by linarith) _) hB hℓ (fun l => q2 Ω B h₀ l hB) H
  refine ⟨z, k, k1, k2.trans ?_, k3⟩
  set c := 4 * (1 + bΓ Γ) with hc
  set Y := 4 * m * (P + 1) * (T + β) / δ with hY
  set X := Real.log (2 + β) + Real.log (Real.log Y) with hXdef
  set L := Real.log Y with hLdef
  have hP : (0 : ℝ) ≤ P := P.cast_nonneg
  have hXL0 : 0 ≤ X * L := by nlinarith
  set Xn := ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) with hXn
  have hX1 : 1 ≤ Xn := by
    have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Xn := by rw [hXn]; gcongr <;> linarith
  have s3 : (c + 3) * Y ^ 2 ≤ Real.exp ((8 * c + 24) * ((P + 1) * (X * L))) := by
    refine (sq_le_exp_log hc0 hY2).trans (Real.exp_le_exp.mpr ?_)
    have e1 : L ≤ 4 * (X * L) := by nlinarith
    have e2 : 4 * (X * L) ≤ (P + 1) * (4 * (X * L)) := le_mul_of_one_le_left (by positivity)
      (by linarith)
    have e3 : 0 ≤ 2 * c + 6 := by positivity
    nlinarith
  have s4 : ((c + 3) * Y ^ 2) ^ K₁ ≤ Real.exp (K₁ * (8 * c + 24) * ((P + 1) * (X * L))) := by
    calc _ ≤ Real.exp ((8 * c + 24) * ((P + 1) * (X * L))) ^ K₁ := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith), ← hLdef]
  calc _ ≤ Real.exp (L * (K₁ * (P + 1) * X)) *
          Real.exp (K₁ * (8 * c + 24) * ((P + 1) * (X * L))) * Xn ^ K := by
        gcongr
        exact le_max_left _ _
    _ = Real.exp (K₁ * (8 * c + 25) * ((P + 1) * (X * L))) * Xn ^ K := by
          rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (L * (K * (P + 1) * X)) * Xn ^ K := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
          have : 0 ≤ (P + 1) * (X * L) := by positivity
          nlinarith

end analytic

end ImpurityComplexity.Folds
