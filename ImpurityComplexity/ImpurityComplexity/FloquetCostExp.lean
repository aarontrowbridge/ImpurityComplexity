import ImpurityComplexity.FloquetContinuum
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The form `e^{O(·)}` of the cost of Proposition 3(c)

`cost_exp_le`: with `|q| ≤ K (1 + D) L²`, `μ = K L` and `L ≥ log 2`, the bound of `floq_cost` is at
most `exp ((50 + 13 K) (P + 1) m (1 + D) L²)` times
`(J + 2) (X + 2) (J + 2 X + β B + log (1/δ) + 13)`, `X = (1 + B + E)(T + β)`: the polynomial
factors in `|q|` and `μ` go into the exponent, and the remaining polynomial has degree three,
independently of `D`. `floquet_cost_exp` and `floquet_cost_moving_exp` are `Folds.floquet_cost`
and `Exchange.floquet_cost_moving` in this form, with `L = log (1/ε)`.
-/

namespace ImpurityComplexity.Folds

open Exchange Arith MeasureTheory DiscreteModel

open scoped Matrix.Norms.L2Operator ComplexOrder

universe u

/-- Bound on `gQ` by one factor `8 (P + 1)² m² (1 + M) (1 + 2 μ)`. -/
lemma gQ_le {m P M : ℕ} (hm : 0 < m) {B E μ : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) (hμ : 0 ≤ μ) :
    gQ m P M B E μ ≤ 8 * ((P : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 * (1 + M) * (1 + 2 * μ) * (1 + B + E) := by
  unfold gQ
  push_cast
  set p : ℝ := (P : ℝ) + 1
  set a : ℝ := (m : ℝ)
  set b : ℝ := (M : ℝ)
  have hp : 1 ≤ p := by simp only [p]; linarith [(P.cast_nonneg : (0 : ℝ) ≤ P)]
  have ha : 1 ≤ a := by simp only [a]; exact_mod_cast hm
  have hb : 0 ≤ b := M.cast_nonneg
  have h1 : 1 ≤ p * a := one_le_mul_of_one_le_of_one_le hp ha
  have h2 : 1 ≤ p * a * (p * a) := one_le_mul_of_one_le_of_one_le h1 h1
  set c : ℝ := 8 * p ^ 2 * a ^ 2 * (1 + b) * (1 + 2 * μ)
  have hc1 : 2 * p ≤ c := by
    have : 2 * p ≤ 8 * (p * a * (p * a)) := by nlinarith
    calc 2 * p ≤ 8 * (p * a * (p * a)) * 1 * 1 := by linarith
      _ ≤ 8 * (p * a * (p * a)) * (1 + b) * (1 + 2 * μ) := by gcongr <;> linarith
      _ = c := by simp only [c]; ring
  have hc2 : p * (2 * (b * a)) ≤ c := by
    have hpa0 : 0 ≤ p * a := by positivity
    have e2 : 2 * (p * a) * b ≤ 2 * (p * a) * (1 + b) := by nlinarith
    have e3 : 2 * (p * a) * (1 + b) ≤ 8 * (p * a * (p * a)) * (1 + b) := by
      have : p * a ≤ p * a * (p * a) := le_mul_of_one_le_right hpa0 h1
      nlinarith
    have e4 : 8 * (p * a * (p * a)) * (1 + b) ≤ 8 * (p * a * (p * a)) * (1 + b) * (1 + 2 * μ) := by
      have : (0 : ℝ) ≤ 8 * (p * a * (p * a)) * (1 + b) := by positivity
      nlinarith
    have e5 : 8 * (p * a * (p * a)) * (1 + b) * (1 + 2 * μ) = c := by simp only [c]; ring
    have e1 : p * (2 * (b * a)) = 2 * (p * a) * b := by ring
    linarith
  have hc3 : p * (4 * a) * (p * (2 * (b * a))) * (1 + 2 * μ) ≤ c := by
    have : p * (4 * a) * (p * (2 * (b * a))) ≤ 8 * p ^ 2 * a ^ 2 * (1 + b) := by
      have : 0 ≤ p ^ 2 * a ^ 2 := by positivity
      nlinarith
    simp only [c]; gcongr
  have t1 := mul_le_mul_of_nonneg_right hc1 hB
  have t2 := mul_le_mul_of_nonneg_right hc2 hE
  have : c * (1 + B + E) = c * B + c * E + c := by ring
  linarith

/-- `x ≤ e^x`. -/
lemma le_exp_self (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

/-- The polynomial part: `463 + 32 (g T' + 2)(J + 2 g T' + ...) ≤ 495 A² (X + 2) R`. -/
lemma poly_le {A g T' X J βB lδ : ℝ} (hA1 : 1 ≤ A) (hg0 : 0 ≤ g) (hT' : 0 ≤ T') (hX0 : 0 ≤ X)
    (hY : g * T' ≤ A * X) (hβB : 0 ≤ βB) (hlδ : 0 ≤ lδ) (hJ : 0 ≤ J) :
    463 + 32 * (g * T' + 2) * (J + 2 * (g * T') + (1 + βB) + lδ + 12) ≤
      495 * A ^ 2 * ((X + 2) * (J + 2 * X + βB + lδ + 13)) := by
  set R : ℝ := J + 2 * X + βB + lδ + 13
  have hY0 : 0 ≤ g * T' := mul_nonneg hg0 hT'
  have hR : 13 ≤ R := by simp only [R]; linarith
  have q1 : g * T' + 2 ≤ A * (X + 2) := by
    have : A * (X + 2) = A * X + 2 * A := by ring
    linarith
  have q2 : J + 2 * (g * T') + (1 + βB) + lδ + 12 ≤ A * R := by
    have e : A * R = A * (J + βB + lδ + 13) + 2 * (A * X) := by simp only [R]; ring
    have : J + βB + lδ + 13 ≤ A * (J + βB + lδ + 13) := le_mul_of_one_le_left (by linarith) hA1
    linarith
  have q3 : (g * T' + 2) * (J + 2 * (g * T') + (1 + βB) + lδ + 12) ≤
      A ^ 2 * ((X + 2) * R) := by
    calc _ ≤ (A * (X + 2)) * (A * R) := by gcongr
      _ = _ := by ring
  have hXR : 1 ≤ (X + 2) * R := by
    have := mul_le_mul (show (2 : ℝ) ≤ X + 2 by linarith) hR (by norm_num) (by linarith)
    linarith
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
  have : 1 ≤ A ^ 2 * ((X + 2) * R) := one_le_mul_of_one_le_of_one_le hA2 hXR
  have h32 := mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ 32)
  have e1 : 32 * (g * T' + 2) * (J + 2 * (g * T') + (1 + βB) + lδ + 12) =
    32 * ((g * T' + 2) * (J + 2 * (g * T') + (1 + βB) + lδ + 12)) := by ring
  have e2 : 495 * A ^ 2 * ((X + 2) * R) = 495 * (A ^ 2 * ((X + 2) * R)) := by ring
  linarith

/-- The exponent: `3 log 4 · p a (1 + b) + 11 + 4 p + 4 a + 2 b + 4 μ ≤ (50 + 13 K) p a (1 + D) L²`
    for `b ≤ K (1 + D) L²`, `μ = K L`, `L ≥ log 2`. -/
lemma expo_le {p a b K D L μ : ℝ} (hp1 : 1 ≤ p) (ha1 : 1 ≤ a) (hb0 : 0 ≤ b) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hL : Real.log 2 ≤ L) (hb : b ≤ K * (1 + D) * L ^ 2) (hμ : μ = K * L) :
    3 * Real.log 4 * (p * a * (1 + b)) + (11 + 4 * p + 4 * a + 2 * b + 4 * μ) ≤
      (50 + 13 * K) * (p * a * (1 + D) * L ^ 2) := by
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have hL0 : 0 ≤ L := by linarith
  set Z : ℝ := p * a * (1 + D) * L ^ 2 with hZ
  have hL2 : (12 / 25) ≤ L ^ 2 := by
    have h1 : (0.6931471803 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h2 : ((12 / 25) : ℝ) ≤ 0.6931471803 ^ 2 := by norm_num
    exact h2.trans h1
  have h48 : ∀ y : ℝ, 1 ≤ y → (12 / 25) ≤ y * L ^ 2 := fun y hy =>
    hL2.trans (le_mul_of_one_le_left (by positivity) hy)
  have hpa : 1 ≤ p * a := one_le_mul_of_one_le_of_one_le hp1 ha1
  have hpaD : 1 ≤ p * a * (1 + D) := one_le_mul_of_one_le_of_one_le hpa (by linarith)
  have hZ1 : (12 / 25) ≤ Z := h48 _ hpaD
  have hZp : p * (12 / 25) ≤ Z := by
    have h := h48 _ (one_le_mul_of_one_le_of_one_le ha1 (by linarith : (1 : ℝ) ≤ 1 + D))
    have : Z = p * (a * (1 + D) * L ^ 2) := by simp only [Z]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left h (by positivity)
  have hZa : a * (12 / 25) ≤ Z := by
    have h := h48 _ (one_le_mul_of_one_le_of_one_le hp1 (by linarith : (1 : ℝ) ≤ 1 + D))
    have : Z = a * (p * (1 + D) * L ^ 2) := by simp only [Z]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left h (by positivity)
  have hDL : (1 + D) * L ^ 2 ≤ Z := by
    have : Z = p * a * ((1 + D) * L ^ 2) := by simp only [Z]; ring
    rw [this]; exact le_mul_of_one_le_left (by positivity) hpa
  have hKZ : K * ((1 + D) * L ^ 2) ≤ K * Z := mul_le_mul_of_nonneg_left hDL hK
  have eK : K * (1 + D) * L ^ 2 = K * ((1 + D) * L ^ 2) := by ring
  have hbZ : b ≤ K * Z := by linarith
  have hpab : p * a * (1 + b) ≤ 25 / 12 * Z + K * Z := by
    have e1 : p * a ≤ 25 / 12 * Z := by
      have h := mul_le_mul_of_nonneg_left (h48 (1 + D) (by linarith)) (by positivity : 0 ≤ p * a)
      have : Z = p * a * ((1 + D) * L ^ 2) := by simp only [Z]; ring
      linarith
    have e2 : p * a * b ≤ K * Z := by
      have : p * a * b ≤ p * a * (K * ((1 + D) * L ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc _ ≤ _ := this
        _ = K * Z := by simp only [Z]; ring
    have : p * a * (1 + b) = p * a + p * a * b := by ring
    linarith
  have hμZ : μ ≤ (29 / 20) * (K * Z) := by
    have h1 : L ≤ (29 / 20) * ((1 + D) * L ^ 2) := by
      have h3 : 1 ≤ (29 / 20) * L := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hL0
      have h5 : L ^ 2 ≤ (1 + D) * L ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
      have e : L * ((29 / 20) * L) = (29 / 20) * L ^ 2 := by ring
      linarith
    rw [hμ]
    have := mul_le_mul_of_nonneg_left h1 hK
    have e : K * ((29 / 20) * ((1 + D) * L ^ 2)) = (29 / 20) * (K * ((1 + D) * L ^ 2)) := by ring
    linarith
  have hl4 : Real.log 4 < (13863 / 10000) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hl40 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hKZ0 : 0 ≤ K * Z := by positivity
  have hS : 0 ≤ 25 / 12 * Z + K * Z := by positivity
  have t1 : 3 * Real.log 4 * (p * a * (1 + b)) ≤ 3 * (13863 / 10000) * (25 / 12 * Z + K * Z) := by
    have h1 := mul_le_mul_of_nonneg_left hpab (by positivity : (0 : ℝ) ≤ 3 * Real.log 4)
    have h2 : 3 * Real.log 4 * (25 / 12 * Z + K * Z) ≤
        3 * (13863 / 10000) * (25 / 12 * Z + K * Z) := mul_le_mul_of_nonneg_right (by linarith) hS
    linarith
  have e : (50 + 13 * K) * Z = 50 * Z + 13 * (K * Z) := by ring
  rw [e]
  linarith

/-- The factor: `495 A² ≤ e^{11 + 4 p + 4 a + 2 b + 4 μ}` for `A = 8 p² a² (1 + b)(1 + 2 μ)`. -/
lemma fac_le {p a b μ : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : 0 ≤ μ) :
    495 * (8 * p ^ 2 * a ^ 2 * (1 + b) * (1 + 2 * μ)) ^ 2 ≤
      Real.exp (11 + 4 * p + 4 * a + 2 * b + 4 * μ) := by
  have e11 : (31680 : ℝ) ≤ Real.exp 11 := by
    have := Real.exp_one_gt_d9
    have h : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h]
    calc (31680 : ℝ) ≤ 2.7182818283 ^ 11 := by norm_num
      _ ≤ _ := by gcongr
  have ep : p ^ 4 ≤ Real.exp (4 * p) := by
    rw [show 4 * p = ((4 : ℕ) : ℝ) * p by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hp (le_exp_self p) 4
  have ea : a ^ 4 ≤ Real.exp (4 * a) := by
    rw [show 4 * a = ((4 : ℕ) : ℝ) * a by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ ha (le_exp_self a) 4
  have eb : (1 + b) ^ 2 ≤ Real.exp (2 * b) := by
    rw [show 2 * b = ((2 : ℕ) : ℝ) * b by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp b]) 2
  have eμ : (1 + 2 * μ) ^ 2 ≤ Real.exp (4 * μ) := by
    rw [show 4 * μ = ((2 : ℕ) : ℝ) * (2 * μ) by push_cast; ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * μ)]) 2
  have : 495 * (8 * p ^ 2 * a ^ 2 * (1 + b) * (1 + 2 * μ)) ^ 2 =
      31680 * p ^ 4 * a ^ 4 * (1 + b) ^ 2 * (1 + 2 * μ) ^ 2 := by ring
  rw [this, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  gcongr

/-- **The cost in the form `e^{O(·)}`.** If `|q| = M ≤ K (1 + D) L²`, `μ = K L` and `L ≥ log 2`,
    the bound of `floq_cost` is at most `exp ((50 + 13 K) (P + 1) m (1 + D) L²)` times a
    polynomial of degree three in `J`, `X = (1 + B + E) T'`, `β B` and `log (1/δ)`. -/
theorem cost_exp_le {m P M : ℕ} (hm : 0 < m) {K D L B E T' βB lδ J μ : ℝ} (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hL : Real.log 2 ≤ L) (hM : (M : ℝ) ≤ K * (1 + D) * L ^ 2) (hμ : μ = K * L)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hT' : 0 ≤ T') (hβB : 0 ≤ βB) (hlδ : 0 ≤ lδ) (hJ : 0 ≤ J) :
    ((4 : ℝ) ^ ((P + 1) * (m + M * m))) ^ 3 * ((J + 2) * (463 + 32 * (gQ m P M B E μ * T' + 2) *
      (J + 2 * (gQ m P M B E μ * T') + (1 + βB) + lδ + 12))) ≤
      Real.exp ((50 + 13 * K) * (P + 1) * m * (1 + D) * L ^ 2) *
        ((J + 2) * ((1 + B + E) * T' + 2) * (J + 2 * ((1 + B + E) * T') + βB + lδ + 13)) := by
  have hL0 : 0 ≤ L := by linarith [Real.log_two_gt_d9]
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hp1 : (1 : ℝ) ≤ (P : ℝ) + 1 := by linarith [(P.cast_nonneg : (0 : ℝ) ≤ P)]
  have ha1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hb0 : (0 : ℝ) ≤ (M : ℝ) := M.cast_nonneg
  have hA1 : 1 ≤ 8 * ((P : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 * (1 + M) * (1 + 2 * μ) := by
    have h1 : 1 ≤ ((P : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) (one_le_pow₀ ha1)
    have h2 := one_le_mul_of_one_le_of_one_le h1 (by linarith : (1 : ℝ) ≤ 1 + M)
    have h3 := one_le_mul_of_one_le_of_one_le h2 (by linarith : (1 : ℝ) ≤ 1 + 2 * μ)
    have e : 8 * ((P : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 * (1 + M) * (1 + 2 * μ) =
      8 * (((P : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 * (1 + M) * (1 + 2 * μ)) := by ring
    linarith
  have hg0 := gQ_nonneg (m := m) (P := P) (M := M) hB hE hμ0
  have hgA := gQ_le (P := P) (M := M) hm hB hE hμ0
  have hY : gQ m P M B E μ * T' ≤
      8 * ((P : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 * (1 + M) * (1 + 2 * μ) * ((1 + B + E) * T') := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hgA hT'
  have hpoly := poly_le hA1 hg0 hT' (by positivity) hY hβB hlδ hJ
  have hfac := fac_le (by linarith) (by linarith) hb0 hμ0 (p := (P : ℝ) + 1) (a := (m : ℝ))
  have hexp := expo_le hp1 ha1 hb0 hK hD hL hM hμ
  have e4 : ((4 : ℝ) ^ ((P + 1) * (m + M * m))) ^ 3 =
      Real.exp (3 * Real.log 4 * (((P : ℝ) + 1) * m * (1 + M))) := by
    rw [← pow_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_natCast_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    congr 1; push_cast; ring
  rw [e4]
  set X : ℝ := (1 + B + E) * T'
  set Q : ℝ := (J + 2) * (X + 2) * (J + 2 * X + βB + lδ + 13)
  have hQ : 0 ≤ Q := by positivity
  calc _ ≤ Real.exp (3 * Real.log 4 * (((P : ℝ) + 1) * m * (1 + M))) *
        ((J + 2) * (495 * (8 * ((P : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 * (1 + M) * (1 + 2 * μ)) ^ 2 *
          ((X + 2) * (J + 2 * X + βB + lδ + 13)))) := by gcongr
    _ = Real.exp (3 * Real.log 4 * (((P : ℝ) + 1) * m * (1 + M))) *
        (495 * (8 * ((P : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 * (1 + M) * (1 + 2 * μ)) ^ 2) * Q := by
        simp only [Q]; ring
    _ ≤ Real.exp (3 * Real.log 4 * (((P : ℝ) + 1) * m * (1 + M))) *
        Real.exp (11 + 4 * ((P : ℝ) + 1) + 4 * m + 2 * M + 4 * μ) * Q := by gcongr
    _ ≤ Real.exp ((50 + 13 * K) * (((P : ℝ) + 1) * m * (1 + D) * L ^ 2)) * Q := by
        rw [← Real.exp_add]; gcongr
    _ = _ := by simp only [Q]; ring_nf

lemma log_two_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : Real.log 2 ≤ Real.log (1 / ε) :=
  Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)

lemma log_inv_nonneg {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) : 0 ≤ Real.log (1 / δ) :=
  Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)

/-- **Proposition 3(c), the cost in the form `e^{O(·)}`.** As `floquet_cost`, with the number of
    operations at most `exp ((50 + 13 K) (P + 1) m (1 + D) log² (1/ε))` times
    `(J + 2) (X + 2) (J + 2 X + β B + log (1/δ) + 13)`, `X = (1 + B + E)(T + β)`, `J` the number
    of steps; `K` and the polynomial do not depend on `D`. -/
theorem floquet_cost_exp {m : ℕ} (hm : 0 < m) {S : Finset ℝ} (hπ : Real.pi ∈ S)
    (hπ' : -Real.pi ∈ S) (hS : ∀ x ∈ S, |x| ≤ Real.pi) {σ C r a : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hC : 0 ≤ C) (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (ε0 εbar : ℂ → ℂ) (ψ : ℝ → ℂ → ℂ)
      (t D E : ℝ), 0 ≤ D → 0 ≤ E → Floquet.Band S σ C r a Γ ε0 εbar ψ t D →
      (∀ z ∈ Floquet.band S σ, ‖ε0 z‖ ≤ E) → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤ K * (1 + D) * Real.log (1 / ε) ^ 2 ∧
        (∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s' → s' ≤ s → s ≤ t →
          ‖(∫ k in (-Real.pi)..Real.pi, Floquet.kern Γ ε0 εbar ψ β u s s' k) -
            Matrix.of fun α α' => (floqFam Γ ε0 q).KD β α α' (fun i =>
              Floquet.phase εbar ψ s (knode q i) - Floquet.phase εbar ψ s' (knode q i)) u‖ ≤
            ε) ∧
        ∀ (Ω : Type u) (P : ℕ) (β T δ B η : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P))
          (εs : Ω → ℝ → ℂ → ℂ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 0 ≤ B → 0 ≤ η →
          Admissible T B h₀ l → (∀ ω v, ∀ z ∈ Floquet.band S σ, ‖εs ω v z‖ ≤ E) →
          η * (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4 →
          (∀ ω, ∃ (L : ℕ) (D : DiscreteModel m L) (Ev : ℝ → Fin L → ℝ),
            GClose D β (floqFam Γ ε0 q) η (frzD D (floqFam Γ ε0 q)
              (fun v i => εs ω v (knode q i)) Ev (l.map (· ω)))) →
          ∃ (z : Ω → ℂ) (k : ℕ),
            Computes (inputsQ Γ ε0 q β h₀ (fun ω v i => εs ω v (knode q i)) l) {z} k ∧
            (k : ℝ) ≤ Real.exp ((50 + 13 * K) * (P + 1) * m * (1 + D) * Real.log (1 / ε) ^ 2) *
              ((l.length + 2) * ((1 + B + E) * (T + β) + 2) *
                (l.length + 2 * ((1 + B + E) * (T + β)) + β * B + Real.log (1 / δ) + 13)) ∧
            ∀ ω {L : ℕ} (D : DiscreteModel m L) (Ev : ℝ → Fin L → ℝ),
              GClose D β (floqFam Γ ε0 q) η (frzD D (floqFam Γ ε0 q)
                (fun v i => εs ω v (knode q i)) Ev (l.map (· ω))) →
              ‖z ω - corrG D β (h₀ ω) (frzD D (floqFam Γ ε0 q)
                (fun v i => εs ω v (knode q i)) Ev (l.map (· ω)))‖ ≤
                δ + 4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) := by
  obtain ⟨K, hK, hc⟩ := floquet_cost (m := m) hπ hπ' hS hσ hσ1 hC hr ha
  refine ⟨K, hK, fun Γ ε0 εbar ψ t D E hD hE Bd hE0 ε hε hε2 => ?_⟩
  obtain ⟨q, q1, q2, q3⟩ := hc Γ ε0 εbar ψ t D E hD hE Bd hE0 ε hε hε2
  refine ⟨q, q1, q2, fun Ω P β T δ B η h₀ l εs hβ hT hδ hδ2 hB hη H hw hsm hex => ?_⟩
  obtain ⟨z, k, h1, h2, h3⟩ := q3 Ω P β T δ B η h₀ l εs hβ hT hδ hδ2 hB hη H hw hsm hex
  exact ⟨z, k, h1, h2.trans (cost_exp_le hm hK.le hD (log_two_le hε hε2) q1 rfl hB hE
    (by linarith) (by positivity) (log_inv_nonneg hδ hδ2) (Nat.cast_nonneg _)), h3⟩

/-- **Proposition 3(c) in the continuum, the cost in the form `e^{O(·)}`.** As
    `floquet_cost_moving`, with the number of operations at most
    `exp ((50 + 13 K) (P + 1) m (1 + D) log² (1/ε))` times
    `(J + 2) (X + 2) (J + 2 X + β B + log (1/δ) + 13)`, `X = (1 + B + E)(T + β)`. -/
theorem floquet_cost_moving_exp {m : ℕ} (hm : 0 < m) {S : Finset ℝ} (hπ : Real.pi ∈ S)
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
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * (1 + D) * Real.log (1 / ε) ^ 2 ∧
        ∀ (Ω : Type u) (P : ℕ) (β T τ δ B ηD : ℝ) (h₀ : Ω → IOp m)
          (l : List (Ω → FStep m P)), 0 < β → 0 ≤ T → T ≤ t → 0 ≤ τ → 0 < δ →
          δ < 1 / 2 → 0 ≤ B → 0 < ηD → ηD ≤ 1 → Admissible T B h₀ l →
          (∀ s ∈ l, ∀ ω, (s ω).t ≤ τ) → 2 * (ℓv * τ * T) ≤ 1 →
          floqErr ε ηD (K * Real.log (1 / ε)) (bΓ Γ) ℓv τ T *
            (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4 →
          ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputsQ Γ (εc 0) q β h₀
              (fun _ v i => εc v (knode q i)) l) {z} k ∧
            (k : ℝ) ≤ Real.exp ((50 + 13 * K) * (P + 1) * m * (1 + D) * Real.log (1 / ε) ^ 2) *
              ((l.length + 2) * ((1 + B + E) * (T + β) + 2) *
                (l.length + 2 * ((1 + B + E) * (T + β)) + β * B + Real.log (1 / δ) + 13)) ∧
            ∀ ω, ∃ (L : ℕ) (Dd : DiscreteModel m L) (Ev : ℝ → Fin L → ℝ),
              DApprox Dd Ev Γ (lev εc) β T ηD ∧
              ‖z ω - corrG Dd β (h₀ ω) (frzD Dd (floqFam Γ (εc 0) q)
                (fun v i => εc v (knode q i)) Ev (l.map (· ω)))‖ ≤
                δ + 4 * (floqErr ε ηD (K * Real.log (1 / ε)) (bΓ Γ) ℓv τ T *
                  (4 * m * (P + 1) * (T + β)) ^ 2) := by
  obtain ⟨K, hK, hc⟩ := Exchange.floquet_cost_moving (m := m) hπ hπ' hS hσ hσ1 hC hr ha
  refine ⟨K, hK, fun Γ εc εbar ψ t D E ℓx ℓv hD hE hℓv Bd hi hp hsupp hint hreal hx hlip hEb ε hε
    hε2 => ?_⟩
  obtain ⟨q, q1, q2⟩ :=
    hc Γ εc εbar ψ t D E ℓx ℓv hD hE hℓv Bd hi hp hsupp hint hreal hx hlip hEb ε hε hε2
  refine ⟨q, q1, fun Ω P β T τ δ B ηD h₀ l hβ hT hTt hτ hδ hδ2 hB hηD hηD1 H hτl hsm hsmall =>
    ?_⟩
  obtain ⟨z, k, h1, h2, h3⟩ :=
    q2 Ω P β T τ δ B ηD h₀ l hβ hT hTt hτ hδ hδ2 hB hηD hηD1 H hτl hsm hsmall
  exact ⟨z, k, h1, h2.trans (cost_exp_le hm hK.le hD (log_two_le hε hε2) q1 rfl hB hE
    (by linarith) (by positivity) (log_inv_nonneg hδ hδ2) (Nat.cast_nonneg _)), h3⟩

end ImpurityComplexity.Folds
