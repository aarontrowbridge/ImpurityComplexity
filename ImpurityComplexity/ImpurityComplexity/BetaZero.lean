import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic

/-!
# Infinite temperature: the correlator as a trace with one clean qubit

At `β = 0` the thermal state is `1/d`. A traceless observable `P` has no expectation value in it, so
adding `P(t)/d` to a correlator changes nothing: `Tr(P(t) Q)/d = Tr(P(t) (1 + Q)/d)`. For a traceless
reflection `Q` the matrix `(1 + Q)/d` is a state, and for `Q = Z ⊗ 1` it is one clean qubit next to
maximally mixed ones. This is the identity behind the `DQC1` containment. Circuits and complexity
classes are not formalized.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix
open scoped Kronecker ComplexOrder

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Heisenberg picture preserves the trace. -/
lemma trace_heisenberg {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (P : Matrix n n ℂ) :
    (Uᴴ * P * U).trace = P.trace := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]

/-- For a traceless `P` the correlator with `Q` at `β = 0` is the expectation value of `P(t)` in
    `(1 + Q)/d`. -/
theorem beta_zero_correlator {U P : Matrix n n ℂ} (hU : Uᴴ * U = 1) (hP : P.trace = 0)
    (Q : Matrix n n ℂ) :
    (Uᴴ * P * U * Q).trace / Fintype.card n =
      (Uᴴ * P * U * ((Fintype.card n : ℂ)⁻¹ • (1 + Q))).trace := by
  rw [Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, Matrix.mul_one, trace_heisenberg hU, hP,
    zero_add, smul_eq_mul, div_eq_inv_mul]

/-- For a traceless reflection `Q` the matrix `(1 + Q)/d` is a state. -/
theorem one_add_reflection_state [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hQ2 : Q * Q = 1) (hQ0 : Q.trace = 0) :
    ((Fintype.card n : ℂ)⁻¹ • (1 + Q)).PosSemidef ∧
      ((Fintype.card n : ℂ)⁻¹ • (1 + Q)).trace = 1 := by
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · have h : (1 + Q : Matrix n n ℂ) = (2⁻¹ : ℂ) • ((1 + Q)ᴴ * (1 + Q)) := by
      rw [conjTranspose_add, conjTranspose_one, hQ.eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        hQ2]
      simp only [Matrix.one_mul, Matrix.mul_one]
      module
    rw [h]
    exact ((posSemidef_conjTranspose_mul_self _).smul (by positivity)).smul (by positivity)
  · rw [trace_smul, trace_add, trace_one, hQ0, add_zero, smul_eq_mul, inv_mul_cancel₀ hd]

/-- Measuring the sign of a traceless reflection `P` at time `t` in the state `(1 + Q)/d` gives `+1`
    with probability `(1 + C)/2`, where `C` is the correlator at `β = 0`. -/
theorem reflection_prob_eq [Nonempty n] {U P Q : Matrix n n ℂ} (hU : Uᴴ * U = 1) (hP : P.trace = 0)
    (hQ0 : Q.trace = 0) :
    (Uᴴ * ((2⁻¹ : ℂ) • (1 + P)) * U * ((Fintype.card n : ℂ)⁻¹ • (1 + Q))).trace =
      (1 + (Uᴴ * P * U * Q).trace / Fintype.card n) / 2 := by
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ((Fintype.card n : ℂ)⁻¹ • (1 + Q)).trace = 1 := by
    rw [trace_smul, trace_add, trace_one, hQ0, add_zero, smul_eq_mul, inv_mul_cancel₀ hd]
  have h2 : Uᴴ * ((2⁻¹ : ℂ) • (1 + P)) * U = (2⁻¹ : ℂ) • (1 + Uᴴ * P * U) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU]
  rw [beta_zero_correlator hU hP, h2, Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add,
    Matrix.one_mul, h1, smul_eq_mul, div_eq_inv_mul]

end General

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- `Z ⊗ 1` on one impurity orbital and the rest. -/
def zImp : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ := !![1, 0; 0, -1] ⊗ₖ 1

/-- `|0⟩⟨0| ⊗ 1`. -/
def p0Imp : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ := !![1, 0; 0, 0] ⊗ₖ 1

/-- One clean qubit, the rest maximally mixed. -/
noncomputable def rhoDQC1 : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ := (Fintype.card ι : ℂ)⁻¹ • p0Imp ι

/-- The thermal state at `β = 0`. -/
noncomputable def rhoZero : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ := (2 * Fintype.card ι : ℂ)⁻¹ • 1

lemma zImp_trace : (zImp ι).trace = 0 := by
  rw [zImp, trace_kronecker]; simp [trace_fin_two]

lemma p0Imp_eq : p0Imp ι = (2⁻¹ : ℂ) • (1 + zImp ι) := by
  have h : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = (2⁻¹ : ℂ) • (1 + !![1, 0; 0, -1]) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [p0Imp, zImp, h, smul_kronecker, add_kronecker, one_kronecker_one]

lemma rhoDQC1_eq : rhoDQC1 ι = (Fintype.card (Fin 2 × ι) : ℂ)⁻¹ • (1 + zImp ι) := by
  rw [rhoDQC1, p0Imp_eq, smul_smul]
  congr 1
  simp [mul_comm]

lemma trace_rhoZero (A B : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    (rhoZero ι * A * B).trace = (A * B).trace / Fintype.card (Fin 2 × ι) := by
  rw [rhoZero, Matrix.smul_mul, Matrix.smul_mul, trace_smul, Matrix.one_mul, smul_eq_mul, div_eq_inv_mul]
  simp

variable {ι} {U : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ}

/-- **The autocorrelator of `Z` at `β = 0` is an expectation value with one clean qubit.** -/
theorem beta_zero_correlator_eq_dqc1 (hU : Uᴴ * U = 1) :
    (rhoZero ι * (Uᴴ * zImp ι * U) * zImp ι).trace = (Uᴴ * zImp ι * U * rhoDQC1 ι).trace := by
  rw [trace_rhoZero, beta_zero_correlator hU (zImp_trace ι), rhoDQC1_eq]

/-- **Measuring the clean qubit** at time `t` gives `0` with probability `(1 + C_ZZ(t))/2`. -/
theorem dqc1_prob_eq_half_one_add_correlator [Nonempty ι] (hU : Uᴴ * U = 1) :
    (Uᴴ * p0Imp ι * U * rhoDQC1 ι).trace =
      (1 + (rhoZero ι * (Uᴴ * zImp ι * U) * zImp ι).trace) / 2 := by
  rw [trace_rhoZero, rhoDQC1_eq, p0Imp_eq, reflection_prob_eq hU (zImp_trace ι) (zImp_trace ι)]

end ImpurityComplexity
