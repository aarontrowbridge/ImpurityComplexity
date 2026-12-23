import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Fermions in the occupation-number basis

`jw p` annihilates the mode `p` on the space with basis `Finset κ`, with Jordan–Wigner signs. The
canonical anticommutation relations are proved from the definition.
-/

namespace ImpurityComplexity

open Matrix

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- The Jordan–Wigner sign: the parity of the occupied modes below `p`. -/
def sgn (p : κ) (S : Finset κ) : ℂ := (-1) ^ (S.filter (· < p)).card

/-- The annihilator of the mode `p`. -/
def jw (p : κ) : Matrix (Finset κ) (Finset κ) ℂ :=
  fun S T => if p ∉ S ∧ T = insert p S then sgn p S else 0

/-- The fermion parity. -/
def parity (κ : Type*) [LinearOrder κ] : Matrix (Finset κ) (Finset κ) ℂ :=
  diagonal fun S => (-1) ^ S.card

omit [Fintype κ] in
lemma sgn_mul_self (p : κ) (S : Finset κ) : sgn p S * sgn p S = 1 := by
  rw [sgn, ← mul_pow]; simp

omit [Fintype κ] in
lemma star_sgn (p : κ) (S : Finset κ) : star (sgn p S) = sgn p S := by simp [sgn]

omit [Fintype κ] in
lemma sgn_insert {p q : κ} {S : Finset κ} (hp : p ∉ S) :
    sgn q (insert p S) = if p < q then -sgn q S else sgn q S := by
  rw [sgn, sgn, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hp]), pow_succ]; ring
  · rfl

omit [Fintype κ] in
lemma sgn_erase {p q : κ} {S : Finset κ} (hp : p ∈ S) :
    sgn q (S.erase p) = if p < q then -sgn q S else sgn q S := by
  have h := sgn_insert (q := q) (Finset.notMem_erase p S)
  rw [Finset.insert_erase hp] at h
  rw [h]; split_ifs <;> simp

lemma jw_mul (p : κ) (X : Matrix (Finset κ) (Finset κ) ℂ) (S T : Finset κ) :
    (jw p * X) S T = if p ∉ S then sgn p S * X (insert p S) T else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (insert p S)]
  · by_cases h : p ∈ S <;> simp [jw, h]
  · intro U _ hU; simp [jw, hU]
  · simp

omit [Fintype κ] in
lemma jw_conj_apply (p : κ) (S T : Finset κ) :
    (jw p)ᴴ S T = if p ∈ S ∧ T = S.erase p then sgn p S else 0 := by
  rw [conjTranspose_apply, jw]
  by_cases h : p ∈ S ∧ T = S.erase p
  · obtain ⟨h1, rfl⟩ := h
    rw [ite_eq_left ⟨Finset.notMem_erase p S, (Finset.insert_erase h1).symm⟩, ite_eq_left ⟨h1, rfl⟩,
      star_sgn, sgn_erase h1]; simp
  · rw [ite_eq_right h, ite_eq_right, star_zero]
    rintro ⟨h1, rfl⟩
    exact h ⟨Finset.mem_insert_self p T, (Finset.erase_insert h1).symm⟩

lemma jw_conj_mul (p : κ) (X : Matrix (Finset κ) (Finset κ) ℂ) (S T : Finset κ) :
    ((jw p)ᴴ * X) S T = if p ∈ S then sgn p S * X (S.erase p) T else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (S.erase p)]
  · by_cases h : p ∈ S <;> simp [jw_conj_apply, -conjTranspose_apply, h]
  · intro U _ hU; simp [jw_conj_apply, -conjTranspose_apply, hU]
  · simp

/-- `b_p b_q = - b_q b_p`. -/
theorem jw_anticomm (p q : κ) : jw p * jw q = -(jw q * jw p) := by
  ext S T
  rw [Matrix.neg_apply, jw_mul, jw_mul]
  simp only [jw, Finset.mem_insert, not_or]
  rcases lt_trichotomy p q with h | rfl | h
  · by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [hp, hq, h.ne, h.ne', sgn_insert, h, h.not_gt, Finset.insert_comm p q]
    split_ifs <;> ring
  · by_cases hp : p ∈ S <;> simp [hp]
  · by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [hp, hq, h.ne, h.ne', sgn_insert, h, h.not_gt, Finset.insert_comm p q]
    split_ifs <;> ring

/-- `b_p† b_q + b_q b_p† = δ_{pq}`. -/
theorem jw_car (p q : κ) : (jw p)ᴴ * jw q + jw q * (jw p)ᴴ = if p = q then 1 else 0 := by
  ext S T
  rw [Matrix.add_apply, jw_conj_mul, jw_mul]
  rcases eq_or_ne p q with rfl | h
  · by_cases hp : p ∈ S
    · simp [hp, jw, sgn_erase, Matrix.one_apply, eq_comm (a := S)]
      split_ifs <;> simp [sgn_mul_self]
    · simp [hp, jw_conj_apply, -conjTranspose_apply, sgn_insert, Matrix.one_apply, eq_comm (a := S)]
      split_ifs <;> simp [sgn_mul_self]
  · have h1 : ∀ S : Finset κ, p ∈ S → q ∉ S → insert q (S.erase p) = (insert q S).erase p :=
      fun S _ _ => (Finset.erase_insert_of_ne h.symm).symm
    rw [ite_eq_right h]
    by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [hp, hq, h, h.symm, jw, jw_conj_apply, -conjTranspose_apply]
    rw [h1 S hp hq, sgn_erase hp, sgn_insert hq]
    rcases lt_or_gt_of_ne h with h2 | h2
    · simp [h2, h2.not_gt]; split_ifs <;> ring
    · simp [h2, h2.not_gt]; split_ifs <;> ring

omit [Fintype κ] in
lemma parity_conj : (parity κ)ᴴ = parity κ := by
  rw [parity, diagonal_conjTranspose]; congr 1; ext S; simp

lemma parity_sq : parity κ * parity κ = 1 := by
  rw [parity, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext S; rw [← mul_pow]; simp

lemma jw_parity (p : κ) : jw p * parity κ = -(parity κ * jw p) := by
  ext S T
  rw [Matrix.neg_apply, jw_mul, parity, diagonal_mul]
  by_cases hp : p ∈ S
  · simp [hp, jw]
  · by_cases hT : T = insert p S
    · subst hT; simp [hp, jw, Finset.card_insert_of_notMem, pow_succ]; ring
    · simp [hp, jw, hT, diagonal_apply_ne _ (Ne.symm hT)]

/-- A function that adds `e p` when the mode `p` is filled. -/
lemma jw_diag (p : κ) (f : Finset κ → ℂ) (c : ℂ) (hf : ∀ S, p ∉ S → f (insert p S) = f S + c) :
    diagonal f * (jw p)ᴴ = (jw p)ᴴ * diagonal fun S => f S + c := by
  ext S T
  rw [jw_conj_mul, diagonal_mul, jw_conj_apply]
  by_cases hp : p ∈ S
  · by_cases hT : T = S.erase p
    · subst hT
      have h := hf (S.erase p) (Finset.notMem_erase p S)
      rw [Finset.insert_erase hp] at h
      simp [hp, h, mul_comm]
    · simp [hp, hT, diagonal_apply_ne _ (Ne.symm hT)]
  · simp [hp]

/-- The occupation number `b_p† b_p`. -/
lemma jw_number (p : κ) :
    (jw p)ᴴ * jw p = diagonal fun S => if p ∈ S then 1 else 0 := by
  ext S T
  rw [jw_conj_mul]
  by_cases hp : p ∈ S
  · rw [jw]
    by_cases hT : T = S
    · subst hT; simp [hp, sgn_erase, sgn_mul_self]
    · simp [hp, hT, diagonal_apply_ne _ (Ne.symm hT)]
  · by_cases hT : T = S
    · subst hT; simp [hp]
    · simp [hp, diagonal_apply_ne _ (Ne.symm hT)]

end ImpurityComplexity
