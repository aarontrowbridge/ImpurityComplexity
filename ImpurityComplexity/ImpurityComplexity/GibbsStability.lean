import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Stability of the Gibbs state in the hybridization function

`‖ρ₁ - ρ₂‖₁ ≤ √2 β √(‖Γ₁ - Γ₂‖_L¹ / π)` per channel. The Jeffreys identity
`S(ρ₁‖ρ₀) + S(ρ₀‖ρ₁) = β Tr (ρ₀ - ρ₁)(H₁ - H₀)` and Pinsker's inequality enter as hypotheses.
-/

namespace ImpurityComplexity

/-- Jeffreys and Pinsker give `‖ρ₁ - ρ₀‖₁ ≤ β ‖H₁ - H₀‖`. -/
theorem fermionic_gibbs_stability
    {d_tr S10 S01 β normH : ℝ}
    (hd : 0 ≤ d_tr)
    (hβ : 0 ≤ β)
    (hH : 0 ≤ normH)
    (hPinsker1 : (1 : ℝ) / 2 * d_tr ^ 2 ≤ S10)
    (hPinsker2 : (1 : ℝ) / 2 * d_tr ^ 2 ≤ S01)
    (hJeffreys : S10 + S01 ≤ β * d_tr * normH) :
    d_tr ≤ β * normH := by
  have hsq : d_tr ^ 2 ≤ β * d_tr * normH := by linarith
  by_cases h0 : d_tr = 0
  · rw [h0]; exact mul_nonneg hβ hH
  · have hpos : 0 < d_tr := lt_of_le_of_ne hd (Ne.symm h0)
    nlinarith

/-- The hybridization `d†b + b†d` of two fermionic modes is a contraction, so a bath piece of
    density `δ` has `‖H_δ‖ ≤ √(‖δ‖_L¹ / π)`. -/
theorem norm_hybridization_le_one {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (d b : A) (hd : d * d = 0) (hb : b * b = 0)
    (hdd : d * star d + star d * d = 1) (hbb : b * star b + star b * b = 1)
    (hdb : d * b = -(b * d)) (hdb' : d * star b = -(star b * d)) :
    ‖star d * b + star b * d‖ ≤ 1 := by
  set D := star d with hD
  set B := star b with hB
  have hDD : D * D = 0 := by rw [hD, ← star_mul, hd, star_zero]
  have hBB : B * B = 0 := by rw [hB, ← star_mul, hb, star_zero]
  have hbD : b * D = -(D * b) := by
    have h := congrArg star hdb'
    simpa [hD, hB] using h
  have hBD : B * D = -(D * B) := by
    have h := congrArg star hdb
    simpa [hD, hB] using h
  have hdD : d * D = 1 - D * d := eq_sub_of_add_eq hdd
  have hbB : b * B = 1 - B * b := eq_sub_of_add_eq hbb
  -- number operators
  have hn : D * d * (D * d) = D * d := by
    rw [mul_assoc, ← mul_assoc d, hdD, sub_mul, one_mul, mul_assoc D, hd]; simp
  have hm : B * b * (B * b) = B * b := by
    rw [mul_assoc, ← mul_assoc b, hbB, sub_mul, one_mul, mul_assoc B, hb]; simp
  have hdm : d * (B * b) = B * b * d := by
    rw [← mul_assoc, hdb', neg_mul, mul_assoc, hdb, mul_neg, neg_neg, mul_assoc]
  have hDm : D * (B * b) = B * b * D := by
    rw [mul_assoc B, hbD, mul_neg, ← mul_assoc B, hBD, neg_mul, neg_neg, mul_assoc]
  have hc : D * d * (B * b) = B * b * (D * d) := by
    rw [mul_assoc, hdm, ← mul_assoc, hDm, mul_assoc]
  have t1 : D * b * (D * b) = 0 := by
    rw [mul_assoc, ← mul_assoc b, hbD, neg_mul, mul_assoc D b, hb]; simp
  have t4 : B * d * (B * d) = 0 := by
    rw [mul_assoc, ← mul_assoc d, hdb', neg_mul, mul_assoc B d, hd]; simp
  have t2 : D * b * (B * d) = D * d - D * d * (B * b) := by
    rw [mul_assoc, ← mul_assoc b, hbB, sub_mul, one_mul, mul_sub, ← hdm, ← mul_assoc]
  have t3 : B * d * (D * b) = B * b - D * d * (B * b) := by
    have h : B * (D * d * b) = D * d * (B * b) := by
      rw [mul_assoc D, hdb, mul_neg, mul_neg, ← mul_assoc D, ← mul_assoc B, ← mul_assoc B, hBD,
        neg_mul, neg_mul, neg_neg, mul_assoc D B, mul_assoc D, ← hdm, ← mul_assoc]
    rw [mul_assoc, ← mul_assoc d, hdD, sub_mul, one_mul, mul_sub, h]
  set n := D * d with hn'
  set m := B * b with hm'
  set X := D * b + B * d with hX
  have hX2 : X * X = n + m - n * m - n * m := by
    rw [hX, add_mul, mul_add, mul_add, t1, t2, t3, t4]; abel
  have hnm : n * m * (n * m) = n * m := by
    rw [mul_assoc, ← mul_assoc m, ← hc, mul_assoc n m, hm, ← mul_assoc, hn]
  have e1 : n * (n * m) = n * m := by rw [← mul_assoc, hn]
  have e2 : m * (n * m) = n * m := by rw [← mul_assoc, ← hc, mul_assoc, hm]
  have e3 : n * m * n = n * m := by rw [mul_assoc, ← hc, e1]
  have e4 : n * m * m = n * m := by rw [mul_assoc, hm]
  have hX4 : X * X * (X * X) = X * X := by
    rw [hX2]
    simp only [add_mul, sub_mul, mul_add, mul_sub, hn, hm, hnm, e1, e2, e3, e4, ← hc]
    abel
  have hs : star X = X := by
    simp only [hX, star_add, star_mul, hD, hB, star_star]; abel
  have h1 : ‖X * X‖ = ‖X‖ * ‖X‖ := by
    have h := CStarRing.norm_star_mul_self (x := X); rwa [hs] at h
  have h2 : ‖X * X‖ = ‖X * X‖ * ‖X * X‖ := by
    have h := CStarRing.norm_star_mul_self (x := X * X)
    rwa [star_mul, hs, hX4] at h
  by_contra hlt
  push Not at hlt
  have h3 : 1 < ‖X * X‖ := by rw [h1]; nlinarith
  nlinarith

/-- Two densities are compared through their minimum: with `p, m` the weights of the positive and
    negative parts of `Γ₁ - Γ₂`, `β(√p + √m) ≤ √2 β √(p + m)`. -/
theorem gibbs_split_bath {d12 d10 d20 β p m : ℝ} (hβ : 0 ≤ β) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (htri : d12 ≤ d10 + d20) (h1 : d10 ≤ β * Real.sqrt p) (h2 : d20 ≤ β * Real.sqrt m) :
    d12 ≤ Real.sqrt 2 * β * Real.sqrt (p + m) := by
  have hs : Real.sqrt p + Real.sqrt m ≤ Real.sqrt 2 * Real.sqrt (p + m) := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hm, sq_nonneg (Real.sqrt p - Real.sqrt m)]
  nlinarith

end ImpurityComplexity
