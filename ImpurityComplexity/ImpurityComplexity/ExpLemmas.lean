import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Complex.Basic

/-!
# The exponential in complex Banach algebras

Mathlib states these facts over `ℚ`. Here they are for a complex Banach algebra, where the rational
structure is obtained by restricting scalars.
-/

namespace ImpurityComplexity

open NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

lemma exp_add_commute {x y : A} (h : Commute x y) : exp (x + y) = exp x * exp y :=
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  exp_add_of_commute h

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
lemma commute_exp {x y : A} (h : Commute x y) : Commute x (exp y) :=
  h.exp_right

lemma semiconj_exp {x a b : A} (h : SemiconjBy x a b) : SemiconjBy x (exp a) (exp b) :=
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  h.exp_right

lemma exp_neg_mul_exp (x : A) : exp (-x) * exp x = 1 := by
  rw [← exp_add_commute (Commute.refl x).neg_left, neg_add_cancel, exp_zero]

lemma exp_mul_exp_neg (x : A) : exp x * exp (-x) = 1 := by
  rw [← exp_add_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]

lemma exp_unitary [StarRing A] [ContinuousStar A] {x : A} (h : x ∈ skewAdjoint A) :
    exp x ∈ unitary A :=
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  exp_mem_unitary_of_mem_skewAdjoint h

/-- Products of numbers in `[0, 1]`. -/
lemma mul_le_one_real {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

end ImpurityComplexity
