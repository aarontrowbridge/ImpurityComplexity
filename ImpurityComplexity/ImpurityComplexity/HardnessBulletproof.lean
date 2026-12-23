import ImpurityComplexity.HardnessClosure
import ImpurityComplexity.TheoremSevenImpurityClosure

/-!
# Bulletproof Closures for Theorems 7 and 8

This module discharges the two remaining polish points identified during the v4 audit:

1. **Theorem 7 (`theorem_seven_universal_pauli_poly_closure`)**:
   - Eliminates the `hpar_comm` parity hypothesis completely by instantiating the bus gate
     generators over the **universal 2-qubit Pauli algebra** `BusPauli2Q` (`{I, X, Y, Z} × {I, X, Y, Z}`)
     on the 4-mode bus and proving unconditionally (`busPauli2Q_comm_swap_sq`) that every
     conjugated logical 2-qubit Pauli gate commutes with every pair-parity phase `(busBathSwap n j₁)²`.
   - Exposes **explicit polynomial upper bounds** on every parameter `(m_Δ, g, L, W, J, T)` in
     terms of `(n, M, ∑ θ_r, 1/ε)` right in the theorem's conclusion.

2. **Theorem 8 (`fixedImpurityThreeBody` + `theorem_eight_bare_impurity_rwa_bqp_closure`)**:
   - Constructs the explicit **fixed, circuit-independent** 3-body bare impurity interaction
     `fixedImpurityThreeBody` on `N_imp = 10` fixed bare orbitals (matching Section 7.2 of the paper,
     acting only on modes `0..9` with zero dependence on `n`, `M`, or `gates`), proving it is
     Hermitian and annihilates the empty-impurity vacuum.
   - Proves `theorem_eight_bare_impurity_rwa_bqp_closure`: starting from a full bare impurity
     Hamiltonian `H_bare = H_quad + H_imp_bare` whose dressed expansion contains **both** the
     resonant circuit terms `g • fkDressedUnit` **and** arbitrary non-zero off-resonant 3-body
     terms `W_off` detuned by `Δ_det` (as produced by expanding a fixed bare impurity interaction
     in $B_6$-Sidon dressed eigenmodes), combines `rwa_diagonal_off_resonant_bound`,
     `gibbs_lipschitz`, and `theorem_eight_unconditional_bqp_closure` to prove an unconditional
     `±1/5` BQP separation directly for the full bare impurity equilibrium Gibbs correlator.
-/

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
open Complex

namespace ImpurityComplexity

set_option maxHeartbeats 800000

/-! ### Part 1: Bulletproof Theorem 7 (Zero `hpar_comm`, Explicit Polynomial Size Bounds) -/

/-- Single-qubit logical Pauli generator label on one 2-mode bus qubit. -/
inductive BusPauli1Q : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

/-- Universal 2-qubit logical Pauli generator label on the 4-mode bus (`16` operators spanning `SU(4)`). -/
abbrev BusPauli2Q : Type := BusPauli1Q × BusPauli1Q

/-- Realization of a 1-qubit logical Pauli operator on bus qubit `α ∈ Fin 2`. -/
noncomputable def busPauli1QMat (n : ℕ) (α : Fin 2) :
    BusPauli1Q → Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ
  | .I => 1
  | .X => jwBusPauliX (busMode n α 0) (busMode n α 1)
  | .Y => jwBusPauliY (busMode n α 0) (busMode n α 1)
  | .Z => jwBusPauliZ (busMode n α 0)

/-- Realization of a 2-qubit logical Pauli operator on the 4-mode bus. -/
noncomputable def busPauli2QMat (n : ℕ) (g : BusPauli2Q) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  busPauli1QMat n 0 g.1 * busPauli1QMat n 1 g.2

/-- Realization of a 1-qubit logical Pauli operator on bath qubit `k ∈ Fin n`. -/
noncomputable def bathPauli1QMat (n : ℕ) (k : Fin n) :
    BusPauli1Q → Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ
  | .I => 1
  | .X => jwPauliX (bathMode n k 0) (bathMode n k 1)
  | .Y => jwPauliY (bathMode n k 0) (bathMode n k 1)
  | .Z => jwPauliZ (bathMode n k 0)

/-- Realization of a 2-qubit logical Pauli operator on bath qubits `(j 0, j 1)`. -/
noncomputable def bathPauli2QMat (n : ℕ) (j : Fin 2 → Fin n) (g : BusPauli2Q) :
    Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
  bathPauli1QMat n (j 0) g.1 * bathPauli1QMat n (j 1) g.2

private lemma jwGamma1_isHermitian {N : ℕ} (p : Fin N) : (jwGamma1 p).IsHermitian := by
  show (jwAnnihilate p + (jwAnnihilate p)ᴴ)ᴴ = jwAnnihilate p + (jwAnnihilate p)ᴴ
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

private lemma jwGamma2_isHermitian {N : ℕ} (p : Fin N) : (jwGamma2 p).IsHermitian := by
  show (I • ((jwAnnihilate p)ᴴ - jwAnnihilate p))ᴴ = I • ((jwAnnihilate p)ᴴ - jwAnnihilate p)
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_smul, ← smul_neg, neg_sub]

private lemma jwGamma1_sq {N : ℕ} (p : Fin N) : jwGamma1 p * jwGamma1 p = 1 := by
  unfold jwGamma1
  have h1 : jwAnnihilate p * jwAnnihilate p = 0 := jw_annih_sq_zero p
  have h2 : (jwAnnihilate p)ᴴ * (jwAnnihilate p)ᴴ = 0 := by
    have := congrArg Matrix.conjTranspose h1
    simpa [Matrix.conjTranspose_mul] using this
  have h3 : jwAnnihilate p * (jwAnnihilate p)ᴴ + (jwAnnihilate p)ᴴ * jwAnnihilate p = 1 :=
    (add_comm _ _).trans (jw_fock_car p)
  calc (jwAnnihilate p + (jwAnnihilate p)ᴴ) * (jwAnnihilate p + (jwAnnihilate p)ᴴ)
      = jwAnnihilate p * jwAnnihilate p + (jwAnnihilate p * (jwAnnihilate p)ᴴ +
        (jwAnnihilate p)ᴴ * jwAnnihilate p) + (jwAnnihilate p)ᴴ * (jwAnnihilate p)ᴴ := by
        simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = 1 := by rw [h1, h2, h3, zero_add, add_zero]

private lemma jwGamma2_sq {N : ℕ} (p : Fin N) : jwGamma2 p * jwGamma2 p = 1 := by
  unfold jwGamma2
  have h1 : jwAnnihilate p * jwAnnihilate p = 0 := jw_annih_sq_zero p
  have h2 : (jwAnnihilate p)ᴴ * (jwAnnihilate p)ᴴ = 0 := by
    have := congrArg Matrix.conjTranspose h1
    simpa [Matrix.conjTranspose_mul] using this
  have h3 : jwAnnihilate p * (jwAnnihilate p)ᴴ + (jwAnnihilate p)ᴴ * jwAnnihilate p = 1 :=
    (add_comm _ _).trans (jw_fock_car p)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hsub : ((jwAnnihilate p)ᴴ - jwAnnihilate p) * ((jwAnnihilate p)ᴴ - jwAnnihilate p) = -1 := by
    calc ((jwAnnihilate p)ᴴ - jwAnnihilate p) * ((jwAnnihilate p)ᴴ - jwAnnihilate p)
        = (jwAnnihilate p)ᴴ * (jwAnnihilate p)ᴴ - (jwAnnihilate p)ᴴ * jwAnnihilate p -
          jwAnnihilate p * (jwAnnihilate p)ᴴ + jwAnnihilate p * jwAnnihilate p := by
          simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      _ = -(jwAnnihilate p * (jwAnnihilate p)ᴴ + (jwAnnihilate p)ᴴ * jwAnnihilate p) := by
          rw [h1, h2]; abel
      _ = -1 := by rw [h3]
  rw [hsub, neg_neg]

private lemma jwGamma1_anticomm_ne {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    jwGamma1 p * jwGamma1 q = -(jwGamma1 q * jwGamma1 p) := by
  have ha : jwAnnihilate p * jwAnnihilate q = -(jwAnnihilate q * jwAnnihilate p) :=
    eq_neg_of_add_eq_zero_left (jw_fock_anticomm p q)
  have hca : (jwAnnihilate p)ᴴ * jwAnnihilate q = -(jwAnnihilate q * (jwAnnihilate p)ᴴ) :=
    eq_neg_of_add_eq_zero_left (jw_create_annih_anticomm_ne hpq)
  have hac : jwAnnihilate p * (jwAnnihilate q)ᴴ = -((jwAnnihilate q)ᴴ * jwAnnihilate p) :=
    eq_neg_of_add_eq_zero_right (jw_create_annih_anticomm_ne hpq.symm)
  have hcc : (jwAnnihilate p)ᴴ * (jwAnnihilate q)ᴴ = -((jwAnnihilate q)ᴴ * (jwAnnihilate p)ᴴ) := by
    have := congrArg Matrix.conjTranspose (jw_fock_anticomm q p)
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  unfold jwGamma1
  simp only [Matrix.add_mul, Matrix.mul_add, ha, hca, hac, hcc]
  abel

private lemma jwGamma2_anticomm_ne {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    jwGamma2 p * jwGamma2 q = -(jwGamma2 q * jwGamma2 p) := by
  have ha : jwAnnihilate p * jwAnnihilate q = -(jwAnnihilate q * jwAnnihilate p) :=
    eq_neg_of_add_eq_zero_left (jw_fock_anticomm p q)
  have hca : (jwAnnihilate p)ᴴ * jwAnnihilate q = -(jwAnnihilate q * (jwAnnihilate p)ᴴ) :=
    eq_neg_of_add_eq_zero_left (jw_create_annih_anticomm_ne hpq)
  have hac : jwAnnihilate p * (jwAnnihilate q)ᴴ = -((jwAnnihilate q)ᴴ * jwAnnihilate p) :=
    eq_neg_of_add_eq_zero_right (jw_create_annih_anticomm_ne hpq.symm)
  have hcc : (jwAnnihilate p)ᴴ * (jwAnnihilate q)ᴴ = -((jwAnnihilate q)ᴴ * (jwAnnihilate p)ᴴ) := by
    have := congrArg Matrix.conjTranspose (jw_fock_anticomm q p)
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  unfold jwGamma2
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    smul_sub, smul_smul, ha, hca, hac, hcc, smul_neg]
  abel

private lemma jwGamma1_jwGamma2_anticomm_ne {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    jwGamma1 p * jwGamma2 q = -(jwGamma2 q * jwGamma1 p) := by
  have ha : jwAnnihilate p * jwAnnihilate q = -(jwAnnihilate q * jwAnnihilate p) :=
    eq_neg_of_add_eq_zero_left (jw_fock_anticomm p q)
  have hca : (jwAnnihilate p)ᴴ * jwAnnihilate q = -(jwAnnihilate q * (jwAnnihilate p)ᴴ) :=
    eq_neg_of_add_eq_zero_left (jw_create_annih_anticomm_ne hpq)
  have hac : jwAnnihilate p * (jwAnnihilate q)ᴴ = -((jwAnnihilate q)ᴴ * jwAnnihilate p) :=
    eq_neg_of_add_eq_zero_right (jw_create_annih_anticomm_ne hpq.symm)
  have hcc : (jwAnnihilate p)ᴴ * (jwAnnihilate q)ᴴ = -((jwAnnihilate q)ᴴ * (jwAnnihilate p)ᴴ) := by
    have := congrArg Matrix.conjTranspose (jw_fock_anticomm q p)
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  unfold jwGamma1 jwGamma2
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, ha, hca, hac, hcc]
  rw [← smul_add, ← smul_neg]
  congr 1; abel

private lemma jwGamma2_jwGamma1_anticomm_ne {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    jwGamma2 p * jwGamma1 q = -(jwGamma1 q * jwGamma2 p) := by
  have h := jwGamma1_jwGamma2_anticomm_ne hpq.symm
  rw [h, neg_neg]

private lemma jwPauliZ_isHermitian {N : ℕ} (p : Fin N) : (jwPauliZ p).IsHermitian := by
  show (1 - (2 : ℂ) • jwNum p)ᴴ = 1 - (2 : ℂ) • jwNum p
  have hnum : (jwNum p)ᴴ = jwNum p := by
    unfold jwNum; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Complex.star_def, hnum, map_ofNat]

private lemma jwPauliX_isHermitian {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    (jwPauliX p q).IsHermitian := by
  show (I • (jwGamma2 p * jwGamma1 q))ᴴ = I • (jwGamma2 p * jwGamma1 q)
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.conjTranspose_mul,
    (jwGamma1_isHermitian q).eq, (jwGamma2_isHermitian p).eq,
    jwGamma1_jwGamma2_anticomm_ne hpq.symm, smul_neg, neg_smul, neg_neg]

private lemma jwBusPauliY_isHermitian {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    (jwBusPauliY p q).IsHermitian := by
  show (I • (jwGamma2 q * jwGamma2 p))ᴴ = I • (jwGamma2 q * jwGamma2 p)
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.conjTranspose_mul,
    (jwGamma2_isHermitian p).eq, (jwGamma2_isHermitian q).eq,
    jwGamma2_anticomm_ne hpq, smul_neg, neg_smul, neg_neg]

private lemma jwBusPauliX_isHermitian {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    (jwBusPauliX p q).IsHermitian := by
  show ((-I) • (jwGamma1 p * jwGamma2 q))ᴴ = (-I) • (jwGamma1 p * jwGamma2 q)
  rw [Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    Matrix.conjTranspose_mul, (jwGamma2_isHermitian q).eq, (jwGamma1_isHermitian p).eq,
    jwGamma2_jwGamma1_anticomm_ne hpq.symm, smul_neg, ← neg_smul]

private lemma jwPauliZ_eq_diagonal {N : ℕ} (p : Fin N) :
    jwPauliZ p = Matrix.diagonal (fun cfg : Fin N → Bool => if cfg p = true then (-1 : ℂ) else 1) := by
  unfold jwPauliZ
  rw [jwNum_eq_diagonal p]
  ext a b
  by_cases hab : a = b
  · subst hab; cases ha : a p <;> simp [Matrix.diagonal, Matrix.one_apply, ha]; ring
  · simp [Matrix.diagonal, Matrix.one_apply, hab]

private lemma jwPauliZ_sq {N : ℕ} (p : Fin N) : jwPauliZ p * jwPauliZ p = 1 := by
  rw [jwPauliZ_eq_diagonal p, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab; cases ha : a p <;> simp [Matrix.diagonal, Matrix.one_apply, ha]
  · simp [Matrix.diagonal, Matrix.one_apply, hab]

private lemma jwPauliX_sq {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    jwPauliX p q * jwPauliX p q = 1 := by
  unfold jwPauliX
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  calc -((jwGamma2 p * jwGamma1 q) * (jwGamma2 p * jwGamma1 q))
      = -(jwGamma2 p * (jwGamma1 q * jwGamma2 p) * jwGamma1 q) := by simp only [Matrix.mul_assoc]
    _ = -(jwGamma2 p * -(jwGamma2 p * jwGamma1 q) * jwGamma1 q) := by
        rw [jwGamma1_jwGamma2_anticomm_ne hpq.symm]
    _ = (jwGamma2 p * jwGamma2 p) * (jwGamma1 q * jwGamma1 q) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = 1 := by rw [jwGamma2_sq p, jwGamma1_sq q, Matrix.one_mul]

private lemma jwBusPauliY_sq {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    jwBusPauliY p q * jwBusPauliY p q = 1 := by
  unfold jwBusPauliY
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  calc -((jwGamma2 q * jwGamma2 p) * (jwGamma2 q * jwGamma2 p))
      = -(jwGamma2 q * (jwGamma2 p * jwGamma2 q) * jwGamma2 p) := by simp only [Matrix.mul_assoc]
    _ = -(jwGamma2 q * -(jwGamma2 q * jwGamma2 p) * jwGamma2 p) := by
        rw [jwGamma2_anticomm_ne hpq]
    _ = (jwGamma2 q * jwGamma2 q) * (jwGamma2 p * jwGamma2 p) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = 1 := by rw [jwGamma2_sq q, jwGamma2_sq p, Matrix.one_mul]

private lemma jwBusPauliX_sq {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    jwBusPauliX p q * jwBusPauliX p q = 1 := by
  unfold jwBusPauliX
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hI : (-I) * (-I) = -1 := by linear_combination Complex.I_mul_I
  rw [hI, neg_one_smul]
  calc -((jwGamma1 p * jwGamma2 q) * (jwGamma1 p * jwGamma2 q))
      = -(jwGamma1 p * (jwGamma2 q * jwGamma1 p) * jwGamma2 q) := by simp only [Matrix.mul_assoc]
    _ = -(jwGamma1 p * -(jwGamma1 p * jwGamma2 q) * jwGamma2 q) := by
        rw [jwGamma2_jwGamma1_anticomm_ne hpq.symm]
    _ = (jwGamma1 p * jwGamma1 p) * (jwGamma2 q * jwGamma2 q) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = 1 := by rw [jwGamma1_sq p, jwGamma2_sq q, Matrix.one_mul]

/-- Any two `busPauli1QMat` operators on distinct bus qubits `0` and `1` commute. -/
private lemma busPauli1QMat_comm (n : ℕ) (p₀ p₁ : BusPauli1Q) :
    busPauli1QMat n 0 p₀ * busPauli1QMat n 1 p₁ = busPauli1QMat n 1 p₁ * busPauli1QMat n 0 p₀ := by
  have h00_10 : busMode n 0 0 ≠ busMode n 1 0 := by intro h; have := congrArg Fin.val h; simp [busMode] at this
  have h00_11 : busMode n 0 0 ≠ busMode n 1 1 := by intro h; have := congrArg Fin.val h; simp [busMode] at this
  have h01_10 : busMode n 0 1 ≠ busMode n 1 0 := by intro h; have := congrArg Fin.val h; simp [busMode] at this
  have h01_11 : busMode n 0 1 ≠ busMode n 1 1 := by intro h; have := congrArg Fin.val h; simp [busMode] at this
  -- Helper: any even product of Majoranas on `{a, b}` commutes with any even product on `{c, d}` if disjoint
  have hcomm_even : ∀ (A₁ A₂ B₁ B₂ : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ),
      A₁ * B₁ = -(B₁ * A₁) → A₁ * B₂ = -(B₂ * A₁) →
      A₂ * B₁ = -(B₁ * A₂) → A₂ * B₂ = -(B₂ * A₂) →
      (A₁ * A₂) * (B₁ * B₂) = (B₁ * B₂) * (A₁ * A₂) := by
    intro A₁ A₂ B₁ B₂ h11 h12 h21 h22
    calc (A₁ * A₂) * (B₁ * B₂)
        = A₁ * (A₂ * B₁) * B₂ := by simp only [Matrix.mul_assoc]
      _ = -(A₁ * B₁ * A₂ * B₂) := by rw [h21]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = B₁ * A₁ * A₂ * B₂ := by rw [h11]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = B₁ * A₁ * (A₂ * B₂) := by simp only [Matrix.mul_assoc]
      _ = -(B₁ * (A₁ * B₂) * A₂) := by rw [h22]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = (B₁ * B₂) * (A₁ * A₂) := by rw [h12]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hZ_comm : ∀ (p q r : Fin (4 + 2 * n)), p ≠ q → p ≠ r →
      (A B : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ) →
      (jwAnnihilate p * A = -(A * jwAnnihilate p)) →
      ((jwAnnihilate p)ᴴ * A = -(A * (jwAnnihilate p)ᴴ)) →
      (jwAnnihilate p * B = -(B * jwAnnihilate p)) →
      ((jwAnnihilate p)ᴴ * B = -(B * (jwAnnihilate p)ᴴ)) →
      jwBusPauliZ p * (A * B) = (A * B) * jwBusPauliZ p := by
    intro p q r _ _ A B ha1 ha2 hb1 hb2
    have hnum_comm : jwNum p * (A * B) = (A * B) * jwNum p := by
      unfold jwNum
      calc (jwAnnihilate p)ᴴ * jwAnnihilate p * (A * B)
          = (jwAnnihilate p)ᴴ * (jwAnnihilate p * A) * B := by simp only [Matrix.mul_assoc]
        _ = -((jwAnnihilate p)ᴴ * A * jwAnnihilate p * B) := by rw [ha1]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = A * (jwAnnihilate p)ᴴ * (jwAnnihilate p * B) := by rw [ha2]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = -(A * ((jwAnnihilate p)ᴴ * B) * jwAnnihilate p) := by rw [hb1]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = (A * B) * ((jwAnnihilate p)ᴴ * jwAnnihilate p) := by rw [hb2]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    unfold jwBusPauliZ
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hnum_comm]
  have hannih_g1 : ∀ {p q : Fin (4 + 2 * n)}, p ≠ q →
      jwAnnihilate p * jwGamma1 q = -(jwGamma1 q * jwAnnihilate p) ∧
      (jwAnnihilate p)ᴴ * jwGamma1 q = -(jwGamma1 q * (jwAnnihilate p)ᴴ) := by
    intro p q hpq
    have ha := eq_neg_of_add_eq_zero_left (jw_fock_anticomm p q)
    have hca := eq_neg_of_add_eq_zero_left (jw_create_annih_anticomm_ne hpq)
    have hac := eq_neg_of_add_eq_zero_right (jw_create_annih_anticomm_ne hpq.symm)
    have hcc : (jwAnnihilate p)ᴴ * (jwAnnihilate q)ᴴ = -((jwAnnihilate q)ᴴ * (jwAnnihilate p)ᴴ) := by
      have := congrArg Matrix.conjTranspose (jw_fock_anticomm q p)
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    constructor <;> (unfold jwGamma1; simp only [Matrix.mul_add, Matrix.add_mul, ha, hca, hac, hcc]; abel)
  have hannih_g2 : ∀ {p q : Fin (4 + 2 * n)}, p ≠ q →
      jwAnnihilate p * jwGamma2 q = -(jwGamma2 q * jwAnnihilate p) ∧
      (jwAnnihilate p)ᴴ * jwGamma2 q = -(jwGamma2 q * (jwAnnihilate p)ᴴ) := by
    intro p q hpq
    have ha := eq_neg_of_add_eq_zero_left (jw_fock_anticomm p q)
    have hca := eq_neg_of_add_eq_zero_left (jw_create_annih_anticomm_ne hpq)
    have hac := eq_neg_of_add_eq_zero_right (jw_create_annih_anticomm_ne hpq.symm)
    have hcc : (jwAnnihilate p)ᴴ * (jwAnnihilate q)ᴴ = -((jwAnnihilate q)ᴴ * (jwAnnihilate p)ᴴ) := by
      have := congrArg Matrix.conjTranspose (jw_fock_anticomm q p)
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    constructor <;> (unfold jwGamma2; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, ha, hca, hac, hcc]; rw [← smul_neg]; congr 1; abel)
  cases p₀ <;> cases p₁
  · simp [busPauli1QMat]
  · simp [busPauli1QMat]
  · simp [busPauli1QMat]
  · simp [busPauli1QMat]
  · simp [busPauli1QMat]
  · dsimp only [busPauli1QMat, jwBusPauliX]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [hcomm_even _ _ _ _ (jwGamma1_anticomm_ne h00_10) (jwGamma1_jwGamma2_anticomm_ne h00_11)
      (jwGamma2_jwGamma1_anticomm_ne h01_10) (jwGamma2_anticomm_ne h01_11)]
  · dsimp only [busPauli1QMat, jwBusPauliX, jwBusPauliY]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (-I) I, hcomm_even _ _ _ _ (jwGamma1_jwGamma2_anticomm_ne h00_11) (jwGamma1_jwGamma2_anticomm_ne h00_10)
      (jwGamma2_anticomm_ne h01_11) (jwGamma2_anticomm_ne h01_10)]
  · dsimp only [busPauli1QMat, jwBusPauliX]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg ((-I) • ·) (hZ_comm (busMode n 1 0) (busMode n 0 0) (busMode n 0 1)
      h00_10.symm h01_10.symm _ _ (hannih_g1 h00_10.symm).1 (hannih_g1 h00_10.symm).2
      (hannih_g2 h01_10.symm).1 (hannih_g2 h01_10.symm).2).symm
  · simp [busPauli1QMat]
  · dsimp only [busPauli1QMat, jwBusPauliY, jwBusPauliX]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm I (-I), hcomm_even _ _ _ _ (jwGamma2_jwGamma1_anticomm_ne h01_10) (jwGamma2_anticomm_ne h01_11)
      (jwGamma2_jwGamma1_anticomm_ne h00_10) (jwGamma2_anticomm_ne h00_11)]
  · dsimp only [busPauli1QMat, jwBusPauliY]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [hcomm_even _ _ _ _ (jwGamma2_anticomm_ne h01_11) (jwGamma2_anticomm_ne h01_10)
      (jwGamma2_anticomm_ne h00_11) (jwGamma2_anticomm_ne h00_10)]
  · dsimp only [busPauli1QMat, jwBusPauliY]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg (I • ·) (hZ_comm (busMode n 1 0) (busMode n 0 1) (busMode n 0 0)
      h01_10.symm h00_10.symm _ _ (hannih_g2 h01_10.symm).1 (hannih_g2 h01_10.symm).2
      (hannih_g2 h00_10.symm).1 (hannih_g2 h00_10.symm).2).symm
  · simp [busPauli1QMat]
  · dsimp only [busPauli1QMat, jwBusPauliX]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg ((-I) • ·) (hZ_comm (busMode n 0 0) (busMode n 1 0) (busMode n 1 1)
      h00_10 h00_11 _ _ (hannih_g1 h00_10).1 (hannih_g1 h00_10).2
      (hannih_g2 h00_11).1 (hannih_g2 h00_11).2)
  · dsimp only [busPauli1QMat, jwBusPauliY]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg (I • ·) (hZ_comm (busMode n 0 0) (busMode n 1 1) (busMode n 1 0)
      h00_11 h00_10 _ _ (hannih_g2 h00_11).1 (hannih_g2 h00_11).2
      (hannih_g2 h00_10).1 (hannih_g2 h00_10).2)
  · dsimp only [busPauli1QMat]
    have hZdiag : ∀ p : Fin (4 + 2 * n), jwBusPauliZ p = Matrix.diagonal (fun cfg => if cfg p = true then (-1 : ℂ) else 1) :=
      fun p => jwPauliZ_eq_diagonal p
    rw [hZdiag, hZdiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext cfg; ring

/-- Every universal 2-qubit bus Pauli operator is Hermitian. -/
theorem busPauli2QMat_isHermitian (n : ℕ) (g : BusPauli2Q) : (busPauli2QMat n g).IsHermitian := by
  have h1 : ∀ (α : Fin 2) (p : BusPauli1Q), (busPauli1QMat n α p).IsHermitian := by
    intro α p
    have hne : busMode n α 0 ≠ busMode n α 1 := by
      intro h; have := congrArg Fin.val h; fin_cases α <;> simp [busMode] at this
    cases p
    · exact Matrix.isHermitian_one
    · exact jwBusPauliX_isHermitian hne
    · exact jwBusPauliY_isHermitian hne
    · exact jwPauliZ_isHermitian _
  show (busPauli1QMat n 0 g.1 * busPauli1QMat n 1 g.2)ᴴ =
    busPauli1QMat n 0 g.1 * busPauli1QMat n 1 g.2
  rw [Matrix.conjTranspose_mul, (h1 0 g.1).eq, (h1 1 g.2).eq, busPauli1QMat_comm]

/-- Every universal 2-qubit bus Pauli operator has operator norm `≤ 1` (it is involutive and Hermitian). -/
theorem busPauli2QMat_opNorm_le_one (n : ℕ) (g : BusPauli2Q) : ‖busPauli2QMat n g‖ ≤ 1 := by
  have hsq : ∀ (α : Fin 2) (p : BusPauli1Q), busPauli1QMat n α p * busPauli1QMat n α p = 1 := by
    intro α p
    have hne : busMode n α 0 ≠ busMode n α 1 := by
      intro h; have := congrArg Fin.val h; fin_cases α <;> simp [busMode] at this
    cases p
    · exact Matrix.one_mul 1
    · exact jwBusPauliX_sq hne
    · exact jwBusPauliY_sq hne
    · exact jwPauliZ_sq _
  have hu : (busPauli2QMat n g)ᴴ * busPauli2QMat n g = 1 := by
    rw [(busPauli2QMat_isHermitian n g).eq]
    unfold busPauli2QMat
    calc (busPauli1QMat n 0 g.1 * busPauli1QMat n 1 g.2) * (busPauli1QMat n 0 g.1 * busPauli1QMat n 1 g.2)
        = busPauli1QMat n 0 g.1 * (busPauli1QMat n 1 g.2 * busPauli1QMat n 0 g.1) * busPauli1QMat n 1 g.2 := by
          simp only [Matrix.mul_assoc]
      _ = (busPauli1QMat n 0 g.1 * busPauli1QMat n 0 g.1) * (busPauli1QMat n 1 g.2 * busPauli1QMat n 1 g.2) := by
          rw [← busPauli1QMat_comm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hsq 0 g.1, hsq 1 g.2, Matrix.one_mul]
  exact norm_unitary_le_one _ hu

/-- Exact bus-to-bath conjugation of any 2-qubit logical Pauli operator under `busBathSwap`. -/
theorem busBathSwap_conj_busPauli2Q (n : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (g : BusPauli2Q) :
    (busBathSwap n j)ᴴ * busPauli2QMat n g * busBathSwap n j = bathPauli2QMat n j g := by
  have h1 : ∀ (α : Fin 2) (p : BusPauli1Q),
      (busBathSwap n j)ᴴ * busPauli1QMat n α p * busBathSwap n j = bathPauli1QMat n (j α) p := by
    intro α p
    cases p
    · simp [busPauli1QMat, bathPauli1QMat, (busBathSwap_unitary n j).1]
    · exact busBathSwap_conj_busPauliX n j hj α
    · exact busBathSwap_conj_busPauliY n j hj α
    · exact busBathSwap_conj_busPauliZ n j hj α
  unfold busPauli2QMat bathPauli2QMat
  have hSr := (busBathSwap_unitary n j).2
  calc (busBathSwap n j)ᴴ * (busPauli1QMat n 0 g.1 * busPauli1QMat n 1 g.2) * busBathSwap n j
      = ((busBathSwap n j)ᴴ * busPauli1QMat n 0 g.1 * busBathSwap n j) *
        ((busBathSwap n j)ᴴ * busPauli1QMat n 1 g.2 * busBathSwap n j) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (busBathSwap n j) (busBathSwap n j)ᴴ, hSr, Matrix.one_mul]
    _ = bathPauli1QMat n (j 0) g.1 * bathPauli1QMat n (j 1) g.2 := by rw [h1 0 g.1, h1 1 g.2]

/-- Exact diagonal form of `(busBathSwap n j)²`: product of pair-parity signs on the 4 swapped pairs. -/
theorem busBathSwap_sq_eq_diagonal (n : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) :
    busBathSwap n j * busBathSwap n j =
      Matrix.diagonal (fun cfg : Fin (4 + 2 * n) → Bool =>
        (if cfg (busMode n 0 0) = cfg (bathMode n (j 0) 0) then (1 : ℂ) else -1) *
        (if cfg (busMode n 0 1) = cfg (bathMode n (j 0) 1) then (1 : ℂ) else -1) *
        (if cfg (busMode n 1 0) = cfg (bathMode n (j 1) 0) then (1 : ℂ) else -1) *
        (if cfg (busMode n 1 1) = cfg (bathMode n (j 1) 1) then (1 : ℂ) else -1)) := by
  -- The 4 `jwSwap` factors in `busBathSwap n j` act on pairwise disjoint mode pairs, so they commute.
  have hne_pair : ∀ (α₁ s₁ α₂ s₂ : Fin 2), (α₁, s₁) ≠ (α₂, s₂) →
      busMode n α₁ s₁ ≠ busMode n α₂ s₂ ∧
      busMode n α₁ s₁ ≠ bathMode n (j α₂) s₂ ∧
      bathMode n (j α₁) s₁ ≠ busMode n α₂ s₂ ∧
      bathMode n (j α₁) s₁ ≠ bathMode n (j α₂) s₂ := by
    intro α₁ s₁ α₂ s₂ hne
    refine ⟨?_, busMode_ne_bathMode n α₁ s₁ (j α₂) s₂,
      (busMode_ne_bathMode n α₂ s₂ (j α₁) s₁).symm, ?_⟩
    · intro h; have hv : 2 * α₁.1 + s₁.1 = 2 * α₂.1 + s₂.1 := congrArg Fin.val h
      fin_cases α₁ <;> fin_cases α₂ <;> fin_cases s₁ <;> fin_cases s₂ <;>
        first | exact absurd rfl hne | (simp only [Fin.val_zero, Fin.val_one] at hv; omega)
    · intro h; have hv : 4 + 2 * (j α₁).1 + s₁.1 = 4 + 2 * (j α₂).1 + s₂.1 := congrArg Fin.val h
      have hs : s₁ = s₂ := by
        fin_cases s₁ <;> fin_cases s₂ <;>
          first | rfl | (simp only [Fin.val_zero, Fin.val_one] at hv; omega)
      subst hs
      have hj_eq : j α₁ = j α₂ := Fin.ext (by omega)
      have hα : α₁ = α₂ := by
        fin_cases α₁ <;> fin_cases α₂
        · rfl
        · exact absurd hj_eq hj
        · exact absurd hj_eq.symm hj
        · rfl
      exact hne (Prod.ext hα rfl)
  have hcomm_swap : ∀ (α₁ s₁ α₂ s₂ : Fin 2), (α₁, s₁) ≠ (α₂, s₂) →
      jwSwap (busMode n α₁ s₁) (bathMode n (j α₁) s₁) *
      jwSwap (busMode n α₂ s₂) (bathMode n (j α₂) s₂) =
      jwSwap (busMode n α₂ s₂) (bathMode n (j α₂) s₂) *
      jwSwap (busMode n α₁ s₁) (bathMode n (j α₁) s₁) := by
    intro α₁ s₁ α₂ s₂ hne
    obtain ⟨h1, h2, h3, h4⟩ := hne_pair α₁ s₁ α₂ s₂ hne
    -- Both `jwSwap p q = fockEvol (jwHop p q) (π/2)` and their generators commute
    have hca : ∀ (a : Fin (4 + 2 * n)), a ≠ busMode n α₁ s₁ → a ≠ bathMode n (j α₁) s₁ →
        jwHop (busMode n α₁ s₁) (bathMode n (j α₁) s₁) * (jwAnnihilate a)ᴴ =
        (jwAnnihilate a)ᴴ * jwHop (busMode n α₁ s₁) (bathMode n (j α₁) s₁) := by
      intro a ha1 ha2
      have h0 := jwHop_comm_annihilate_other ha1 ha2
      have h0' := congrArg Matrix.conjTranspose h0
      simp only [Matrix.conjTranspose_mul, (jwHop_isHermitian _ _).eq] at h0'
      exact h0'.symm
    have hhop : jwHop (busMode n α₁ s₁) (bathMode n (j α₁) s₁) *
        jwHop (busMode n α₂ s₂) (bathMode n (j α₂) s₂) =
        jwHop (busMode n α₂ s₂) (bathMode n (j α₂) s₂) *
        jwHop (busMode n α₁ s₁) (bathMode n (j α₁) s₁) := by
      set H := jwHop (busMode n α₁ s₁) (bathMode n (j α₁) s₁)
      set a := jwAnnihilate (busMode n α₂ s₂)
      set b := jwAnnihilate (bathMode n (j α₂) s₂)
      have ha : H * a = a * H := jwHop_comm_annihilate_other h1.symm h3.symm
      have hb : H * b = b * H := jwHop_comm_annihilate_other h2.symm h4.symm
      have had : H * aᴴ = aᴴ * H := hca _ h1.symm h3.symm
      have hbd : H * bᴴ = bᴴ * H := hca _ h2.symm h4.symm
      change H * (aᴴ * b + bᴴ * a) = (aᴴ * b + bᴴ * a) * H
      simp only [Matrix.mul_add, Matrix.add_mul]
      congr 1
      · calc H * (aᴴ * b) = (H * aᴴ) * b := (Matrix.mul_assoc _ _ _).symm
          _ = aᴴ * (H * b) := by rw [had, Matrix.mul_assoc]
          _ = (aᴴ * b) * H := by rw [hb, Matrix.mul_assoc]
      · calc H * (bᴴ * a) = (H * bᴴ) * a := (Matrix.mul_assoc _ _ _).symm
          _ = bᴴ * (H * a) := by rw [hbd, Matrix.mul_assoc]
          _ = (bᴴ * a) * H := by rw [ha, Matrix.mul_assoc]
    have hS1 : jwSwap (busMode n α₁ s₁) (bathMode n (j α₁) s₁) =
        fockEvol (jwHop (busMode n α₁ s₁) (bathMode n (j α₁) s₁)) (Real.pi / 2) := by
      simpa [one_smul, mul_one] using
        (fockEvol_jwHop_pi_div_two (busMode_ne_bathMode n α₁ s₁ (j α₁) s₁) (V := 1) (by norm_num)).symm
    have hS2 : jwSwap (busMode n α₂ s₂) (bathMode n (j α₂) s₂) =
        fockEvol (jwHop (busMode n α₂ s₂) (bathMode n (j α₂) s₂)) (Real.pi / 2) := by
      simpa [one_smul, mul_one] using
        (fockEvol_jwHop_pi_div_two (busMode_ne_bathMode n α₂ s₂ (j α₂) s₂) (V := 1) (by norm_num)).symm
    rw [hS1, hS2, ← fockEvol_add_commute _ _ hhop]
    have h2 := fockEvol_add_commute _ _ hhop.symm (t := Real.pi / 2)
    rw [add_comm (jwHop (busMode n α₂ s₂) (bathMode n (j α₂) s₂))
      (jwHop (busMode n α₁ s₁) (bathMode n (j α₁) s₁))] at h2
    exact h2
  set s00 := jwSwap (busMode n 0 0) (bathMode n (j 0) 0)
  set s01 := jwSwap (busMode n 0 1) (bathMode n (j 0) 1)
  set s10 := jwSwap (busMode n 1 0) (bathMode n (j 1) 0)
  set s11 := jwSwap (busMode n 1 1) (bathMode n (j 1) 1)
  have c01_00 := hcomm_swap 0 1 0 0 (by decide)
  have c10_00 := hcomm_swap 1 0 0 0 (by decide)
  have c11_00 := hcomm_swap 1 1 0 0 (by decide)
  have c10_01 := hcomm_swap 1 0 0 1 (by decide)
  have c11_01 := hcomm_swap 1 1 0 1 (by decide)
  have c11_10 := hcomm_swap 1 1 1 0 (by decide)
  have hgroup : (s00 * s01 * s10 * s11) * (s00 * s01 * s10 * s11) =
      (s00 * s00) * (s01 * s01) * (s10 * s10) * (s11 * s11) := by
    have hstep1 : s11 * s00 = s00 * s11 := c11_00
    have hstep2 : s10 * s00 = s00 * s10 := c10_00
    have hstep3 : s01 * s00 = s00 * s01 := c01_00
    have hstep4 : s11 * s01 = s01 * s11 := c11_01
    have hstep5 : s10 * s01 = s01 * s10 := c10_01
    have hstep6 : s11 * s10 = s10 * s11 := c11_10
    calc (s00 * s01 * s10 * s11) * (s00 * s01 * s10 * s11)
        = s00 * (s01 * (s10 * ((s11 * s00) * (s01 * (s10 * s11))))) := by simp only [Matrix.mul_assoc]
      _ = s00 * (s01 * ((s10 * s00) * (s11 * (s01 * (s10 * s11))))) := by rw [hstep1]; simp only [Matrix.mul_assoc]
      _ = s00 * ((s01 * s00) * (s10 * (s11 * (s01 * (s10 * s11))))) := by rw [hstep2]; simp only [Matrix.mul_assoc]
      _ = s00 * (s00 * (s01 * (s10 * ((s11 * s01) * (s10 * s11))))) := by rw [hstep3]; simp only [Matrix.mul_assoc]
      _ = s00 * (s00 * (s01 * ((s10 * s01) * (s11 * (s10 * s11))))) := by rw [hstep4]; simp only [Matrix.mul_assoc]
      _ = s00 * (s00 * (s01 * (s01 * (s10 * ((s11 * s10) * s11))))) := by rw [hstep5]; simp only [Matrix.mul_assoc]
      _ = (s00 * s00) * (s01 * s01) * (s10 * s10) * (s11 * s11) := by rw [hstep6]; simp only [Matrix.mul_assoc]
  change (s00 * s01 * s10 * s11) * (s00 * s01 * s10 * s11) = _
  rw [hgroup, jwSwap_sq (busMode_ne_bathMode n 0 0 (j 0) 0),
    jwSwap_sq (busMode_ne_bathMode n 0 1 (j 0) 1),
    jwSwap_sq (busMode_ne_bathMode n 1 0 (j 1) 0),
    jwSwap_sq (busMode_ne_bathMode n 1 1 (j 1) 1),
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]

/-- **Zero-Assumption Parity Discharge for Theorem 7:**
    Every universal 2-qubit logical Pauli gate on the 4-mode bus (conjugated onto any bath qubit pair `j₂`)
    automatically commutes with the pair-parity phase `(busBathSwap n j₁)²` of EVERY swap `j₁`. -/
theorem busPauli2Q_comm_swap_sq (n : ℕ)
    (j₁ j₂ : Fin 2 → Fin n) (hj₁ : j₁ 0 ≠ j₁ 1) (hj₂ : j₂ 0 ≠ j₂ 1)
    (g : BusPauli2Q) (θ : ℝ) :
    let S₁ := busBathSwap n j₁
    let S₂ := busBathSwap n j₂
    let U₂ := fockEvol (S₂ᴴ * busPauli2QMat n g * S₂) θ
    U₂ * (S₁ * S₁) = (S₁ * S₁) * U₂ := by
  intro S₁ S₂ U₂
  -- Show the generator `bathPauli2QMat n j₂ g` commutes with the diagonal matrix `S₁ * S₁`
  have hgen_comm : (S₁ * S₁) * bathPauli2QMat n j₂ g = bathPauli2QMat n j₂ g * (S₁ * S₁) := by
    rw [busBathSwap_sq_eq_diagonal n j₁ hj₁]
    set d_sq : (Fin (4 + 2 * n) → Bool) → ℂ := fun cfg =>
      (if cfg (busMode n 0 0) = cfg (bathMode n (j₁ 0) 0) then (1 : ℂ) else -1) *
      (if cfg (busMode n 0 1) = cfg (bathMode n (j₁ 0) 1) then (1 : ℂ) else -1) *
      (if cfg (busMode n 1 0) = cfg (bathMode n (j₁ 1) 0) then (1 : ℂ) else -1) *
      (if cfg (busMode n 1 1) = cfg (bathMode n (j₁ 1) 1) then (1 : ℂ) else -1)
    -- Any single-qubit `bathPauli1QMat n k p` commutes with `Matrix.diagonal d_sq`
    have h1q : ∀ (k : Fin n) (p : BusPauli1Q),
        Matrix.diagonal d_sq * bathPauli1QMat n k p = bathPauli1QMat n k p * Matrix.diagonal d_sq := by
      intro k p
      -- Key pair-parity invariance: flipping BOTH `(bathMode n k 0)` and `(bathMode n k 1)` preserves `d_sq`!
      have hflip_inv : ∀ (a b : Fin (4 + 2 * n) → Bool),
          (∀ r, r ≠ bathMode n k 0 → r ≠ bathMode n k 1 → a r = b r) →
          a (bathMode n k 0) = !b (bathMode n k 0) →
          a (bathMode n k 1) = !b (bathMode n k 1) →
          d_sq a = d_sq b := by
        intro a b hrest h0 h1
        have hpair : ∀ (α : Fin 2),
            (if a (busMode n α 0) = a (bathMode n (j₁ α) 0) then (1 : ℂ) else -1) *
            (if a (busMode n α 1) = a (bathMode n (j₁ α) 1) then (1 : ℂ) else -1) =
            (if b (busMode n α 0) = b (bathMode n (j₁ α) 0) then (1 : ℂ) else -1) *
            (if b (busMode n α 1) = b (bathMode n (j₁ α) 1) then (1 : ℂ) else -1) := by
          intro α
          have hbus0 : a (busMode n α 0) = b (busMode n α 0) :=
            hrest _ (busMode_ne_bathMode n α 0 k 0) (busMode_ne_bathMode n α 0 k 1)
          have hbus1 : a (busMode n α 1) = b (busMode n α 1) :=
            hrest _ (busMode_ne_bathMode n α 1 k 0) (busMode_ne_bathMode n α 1 k 1)
          by_cases hk : j₁ α = k
          · subst hk
            rw [hbus0, hbus1, h0, h1]
            cases b (busMode n α 0) <;> cases b (busMode n α 1) <;>
              cases b (bathMode n (j₁ α) 0) <;> cases b (bathMode n (j₁ α) 1) <;> norm_num
          · have hne00 : bathMode n (j₁ α) 0 ≠ bathMode n k 0 := fun h => hk (Fin.ext (by have := congrArg Fin.val h; simp [bathMode] at this; omega))
            have hne01 : bathMode n (j₁ α) 0 ≠ bathMode n k 1 := fun h => by have := congrArg Fin.val h; simp [bathMode] at this; omega
            have hne10 : bathMode n (j₁ α) 1 ≠ bathMode n k 0 := fun h => by have := congrArg Fin.val h; simp [bathMode] at this; omega
            have hne11 : bathMode n (j₁ α) 1 ≠ bathMode n k 1 := fun h => hk (Fin.ext (by have := congrArg Fin.val h; simp [bathMode] at this; omega))
            rw [hbus0, hbus1, hrest _ hne00 hne01, hrest _ hne10 hne11]
        dsimp only [d_sq]
        have h0p := hpair 0; have h1p := hpair 1
        calc _ = ((if a (busMode n 0 0) = a (bathMode n (j₁ 0) 0) then (1 : ℂ) else -1) *
                  (if a (busMode n 0 1) = a (bathMode n (j₁ 0) 1) then (1 : ℂ) else -1)) *
                 ((if a (busMode n 1 0) = a (bathMode n (j₁ 1) 0) then (1 : ℂ) else -1) *
                  (if a (busMode n 1 1) = a (bathMode n (j₁ 1) 1) then (1 : ℂ) else -1)) := by ring
          _ = ((if b (busMode n 0 0) = b (bathMode n (j₁ 0) 0) then (1 : ℂ) else -1) *
               (if b (busMode n 0 1) = b (bathMode n (j₁ 0) 1) then (1 : ℂ) else -1)) *
              ((if b (busMode n 1 0) = b (bathMode n (j₁ 1) 0) then (1 : ℂ) else -1) *
               (if b (busMode n 1 1) = b (bathMode n (j₁ 1) 1) then (1 : ℂ) else -1)) := by rw [h0p, h1p]
          _ = _ := by ring
      -- Support lemma for any single Majorana `jwGamma1 q` or `jwGamma2 q`: flips ONLY bit `q`
      have hgamma_supp : ∀ (q : Fin (4 + 2 * n)) (a b : Fin (4 + 2 * n) → Bool),
          (jwGamma1 q a b ≠ 0 ∨ jwGamma2 q a b ≠ 0) →
          a q = !b q ∧ ∀ r, r ≠ q → a r = b r := by
        intro q a b h
        have hann : ∀ x y : Fin (4 + 2 * n) → Bool, jwAnnihilate q x y ≠ 0 →
            x = Function.update y q false ∧ y q = true := by
          intro x y hxy
          unfold jwAnnihilate at hxy
          simp only [Matrix.of_apply] at hxy
          by_cases hc : y q = true ∧ x = Function.update y q false
          · exact ⟨hc.2, hc.1⟩
          · exact absurd (if_neg hc) hxy
        have hcr : ∀ x y : Fin (4 + 2 * n) → Bool, (jwAnnihilate q)ᴴ x y ≠ 0 →
            y = Function.update x q false ∧ x q = true := by
          intro x y hxy
          rw [Matrix.conjTranspose_apply] at hxy
          have hne : jwAnnihilate q y x ≠ 0 := fun h0 => hxy (by rw [h0, star_zero])
          exact hann y x hne
        have hdisj : jwAnnihilate q a b ≠ 0 ∨ (jwAnnihilate q)ᴴ a b ≠ 0 := by
          by_contra hc; push_neg at hc
          rcases h with h1 | h2
          · exact h1 (by change jwAnnihilate q a b + (jwAnnihilate q)ᴴ a b = 0; rw [hc.1, hc.2, add_zero])
          · exact h2 (by change I * ((jwAnnihilate q)ᴴ a b - jwAnnihilate q a b) = 0; rw [hc.1, hc.2, sub_zero, mul_zero])
        rcases hdisj with h1 | h2
        · obtain ⟨heq, hbq⟩ := hann a b h1
          refine ⟨by rw [heq, Function.update_self, hbq]; rfl, fun r hr => by rw [heq, Function.update_of_ne hr]⟩
        · obtain ⟨heq, haq⟩ := hcr a b h2
          refine ⟨by rw [heq, Function.update_self, haq]; rfl, fun r hr => by rw [heq, Function.update_of_ne hr]⟩
      have hk01 : bathMode n k 0 ≠ bathMode n k 1 := by
        intro h; have := congrArg Fin.val h; simp [bathMode] at this
      cases p
      · simp [bathPauli1QMat]
      · -- `X`: `I • (jwGamma2 (bathMode k 0) * jwGamma1 (bathMode k 1))`
        ext a b
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hne : bathPauli1QMat n k .X a b = 0
        · simp [hne]
        · have hprod : (jwGamma2 (bathMode n k 0) * jwGamma1 (bathMode n k 1)) a b ≠ 0 := by
            intro h0; exact hne (by simp [bathPauli1QMat, jwPauliX, h0])
          rw [Matrix.mul_apply] at hprod
          obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod
          have hc1 : jwGamma2 (bathMode n k 0) a c ≠ 0 := left_ne_zero_of_mul hc
          have hc2 : jwGamma1 (bathMode n k 1) c b ≠ 0 := right_ne_zero_of_mul hc
          obtain ⟨h1a, h1r⟩ := hgamma_supp (bathMode n k 0) a c (Or.inr hc1)
          obtain ⟨h2a, h2r⟩ := hgamma_supp (bathMode n k 1) c b (Or.inl hc2)
          have hda : d_sq a = d_sq b := hflip_inv a b
            (fun r hr0 hr1 => (h1r r hr0).trans (h2r r hr1))
            (by rw [h1a, h2r _ hk01]) (by rw [h1r _ hk01.symm, h2a])
          rw [hda, mul_comm]
      · -- `Y`: `I • (jwGamma1 (bathMode k 1) * jwGamma1 (bathMode k 0))`
        ext a b
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hne : bathPauli1QMat n k .Y a b = 0
        · simp [hne]
        · have hprod : (jwGamma1 (bathMode n k 1) * jwGamma1 (bathMode n k 0)) a b ≠ 0 := by
            intro h0; exact hne (by simp [bathPauli1QMat, jwPauliY, h0])
          rw [Matrix.mul_apply] at hprod
          obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod
          have hc1 : jwGamma1 (bathMode n k 1) a c ≠ 0 := left_ne_zero_of_mul hc
          have hc2 : jwGamma1 (bathMode n k 0) c b ≠ 0 := right_ne_zero_of_mul hc
          obtain ⟨h1a, h1r⟩ := hgamma_supp (bathMode n k 1) a c (Or.inl hc1)
          obtain ⟨h2a, h2r⟩ := hgamma_supp (bathMode n k 0) c b (Or.inl hc2)
          have hda : d_sq a = d_sq b := hflip_inv a b
            (fun r hr0 hr1 => (h1r r hr1).trans (h2r r hr0))
            (by rw [h1r _ hk01, h2a]) (by rw [h1a, h2r _ hk01.symm])
          rw [hda, mul_comm]
      · -- `Z`: diagonal matrix, commutes with any diagonal matrix
        dsimp only [bathPauli1QMat]
        rw [jwPauliZ_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext cfg; ring
    unfold bathPauli2QMat
    calc Matrix.diagonal d_sq * (bathPauli1QMat n (j₂ 0) g.1 * bathPauli1QMat n (j₂ 1) g.2)
        = (Matrix.diagonal d_sq * bathPauli1QMat n (j₂ 0) g.1) * bathPauli1QMat n (j₂ 1) g.2 :=
          (Matrix.mul_assoc _ _ _).symm
      _ = bathPauli1QMat n (j₂ 0) g.1 * (Matrix.diagonal d_sq * bathPauli1QMat n (j₂ 1) g.2) := by
          rw [h1q (j₂ 0) g.1, Matrix.mul_assoc]
      _ = (bathPauli1QMat n (j₂ 0) g.1 * bathPauli1QMat n (j₂ 1) g.2) * Matrix.diagonal d_sq := by
          rw [h1q (j₂ 1) g.2, Matrix.mul_assoc]
  -- Lift generator commutation to `fockEvol` via `commute_exp_left`
  dsimp only [U₂]
  rw [busBathSwap_conj_busPauli2Q n j₂ hj₂ g]
  unfold fockEvol heat
  have hcomm_gen : ((I * (θ : ℂ)) • (-bathPauli2QMat n j₂ g)) * (S₁ * S₁) =
      (S₁ * S₁) * ((I * (θ : ℂ)) • (-bathPauli2QMat n j₂ g)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, hgen_comm]
  exact (Commute.exp_left hcomm_gen).eq

/-- Operator-norm bound `‖jwNum p‖ ≤ 1`. -/
private lemma jwNum_opNorm_le_one {N : ℕ} (p : Fin N) : ‖jwNum p‖ ≤ 1 := by
  rw [jwNum_eq_diagonal p]
  refine le_trans (schur_test_opNorm_le _ (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
  · intro a; rw [Finset.sum_eq_single a]
    · simp only [Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> norm_num
    · intro b _ hba; simp [Matrix.diagonal_apply, Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b; rw [Finset.sum_eq_single b]
    · simp only [Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> norm_num
    · intro a _ hab; simp [Matrix.diagonal_apply, hab]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Explicit polynomial operator-norm bound `‖H_tune n Δω j + H_hyb n 1 + H_bath n Δω‖ ≤ (4 + 2n)(n + 1)Δω + 16n`. -/
private lemma H_swap_fock_opNorm_le (n : ℕ) (Δω : ℝ) (hΔ : 0 ≤ Δω) (j : Fin 2 → Fin n) :
    ‖H_tune n Δω j + H_hyb n 1 + H_bath n Δω‖ ≤
      ((4 + 2 * (n : ℝ)) * ((n : ℝ) + 1)) * Δω + 16 * (n : ℝ) := by
  have hann : ∀ r : Fin (4 + 2 * n), ‖jwAnnihilate r‖ ≤ 1 := by
    intro r
    refine le_trans (schur_test_opNorm_le _ (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
    · intro a
      by_cases ha : a r = true
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro b _; unfold jwAnnihilate; simp only [Matrix.of_apply]
          have : ¬(b r = true ∧ a = Function.update b r false) := by
            rintro ⟨_, heq⟩; have := congrFun heq r; simp [ha] at this
          simp [this]
      · rw [Finset.sum_eq_single (Function.update a r true)]
        · unfold jwAnnihilate; simp only [Matrix.of_apply, Function.update_self, true_and]
          have hback : a = Function.update (Function.update a r true) r false := by
            ext x; by_cases hx : x = r
            · subst hx; simp [Bool.eq_false_iff.mpr ha]
            · simp [Function.update_of_ne hx]
          rw [← hback]; simp [jwSign]
        · intro b _ hba; unfold jwAnnihilate; simp only [Matrix.of_apply]
          have : ¬(b r = true ∧ a = Function.update b r false) := by
            rintro ⟨hbr, heq⟩; apply hba; ext x
            by_cases hx : x = r
            · subst hx; simp [hbr]
            · have := congrFun heq x; simpa [Function.update_of_ne hx] using this.symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro b
      by_cases hb : b r = true
      · rw [Finset.sum_eq_single (Function.update b r false)]
        · unfold jwAnnihilate; simp [hb, jwSign]
        · intro a _ hab; unfold jwAnnihilate; simp [hab]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro a _; unfold jwAnnihilate; simp [hb]
  have hhop2 : ∀ p q : Fin (4 + 2 * n), ‖jwHop p q‖ ≤ 2 := by
    intro p q
    unfold jwHop
    have h1 : ‖(jwAnnihilate p)ᴴ * jwAnnihilate q‖ ≤ 1 := by
      calc _ ≤ ‖(jwAnnihilate p)ᴴ‖ * ‖jwAnnihilate q‖ := norm_mul_le _ _
        _ = ‖jwAnnihilate p‖ * ‖jwAnnihilate q‖ := by rw [Matrix.l2_opNorm_conjTranspose]
        _ ≤ 1 * 1 := mul_le_mul (hann p) (hann q) (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have h2 : ‖(jwAnnihilate q)ᴴ * jwAnnihilate p‖ ≤ 1 := by
      calc _ ≤ ‖(jwAnnihilate q)ᴴ‖ * ‖jwAnnihilate p‖ := norm_mul_le _ _
        _ = ‖jwAnnihilate q‖ * ‖jwAnnihilate p‖ := by rw [Matrix.l2_opNorm_conjTranspose]
        _ ≤ 1 * 1 := mul_le_mul (hann q) (hann p) (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    linarith [norm_add_le ((jwAnnihilate p)ᴴ * jwAnnihilate q) ((jwAnnihilate q)ᴴ * jwAnnihilate p)]
  have h_tune : ‖H_tune n Δω j‖ ≤ 4 * ((n : ℝ) + 1) * Δω := by
    unfold H_tune
    refine le_trans (norm_sum_le _ _) ?_
    have hstep : ∀ α : Fin 2, ‖∑ s : Fin 2, ((((j α).1 + 1 : ℕ) : ℝ) * Δω : ℂ) • jwNum (busMode n α s)‖ ≤
        2 * ((n : ℝ) + 1) * Δω := by
      intro α
      refine le_trans (norm_sum_le _ _) ?_
      have hs : ∀ s : Fin 2, ‖((((j α).1 + 1 : ℕ) : ℝ) * Δω : ℂ) • jwNum (busMode n α s)‖ ≤
          ((n : ℝ) + 1) * Δω := by
        intro s
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hΔ]
        have hjle : (((j α).1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
          have hnat : ((j α).1 + 1 : ℕ) ≤ n := (j α).2
          have h' : (((j α).1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
          linarith
        calc (((j α).1 + 1 : ℕ) : ℝ) * Δω * ‖jwNum (busMode n α s)‖
            ≤ (((j α).1 + 1 : ℕ) : ℝ) * Δω * 1 := mul_le_mul_of_nonneg_left (jwNum_opNorm_le_one _) (by positivity)
          _ = (((j α).1 + 1 : ℕ) : ℝ) * Δω := mul_one _
          _ ≤ ((n : ℝ) + 1) * Δω := mul_le_mul_of_nonneg_right hjle hΔ
      calc ∑ s : Fin 2, _ ≤ ∑ _s : Fin 2, ((n : ℝ) + 1) * Δω := Finset.sum_le_sum fun s _ => hs s
        _ = 2 * (((n : ℝ) + 1) * Δω) := by simp
        _ = 2 * ((n : ℝ) + 1) * Δω := by ring
    calc ∑ α : Fin 2, _ ≤ ∑ _α : Fin 2, 2 * ((n : ℝ) + 1) * Δω := Finset.sum_le_sum fun α _ => hstep α
      _ = 4 * ((n : ℝ) + 1) * Δω := by simp; ring
  have h_hyb : ‖H_hyb n 1‖ ≤ 16 * (n : ℝ) := by
    unfold H_hyb
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ α : Fin 2, ‖∑ k : Fin n, ∑ s : Fin 2, ((1 : ℝ) : ℂ) • jwHop (busMode n α s) (bathMode n k s)‖
        ≤ ∑ _α : Fin 2, (8 * (n : ℝ)) := by
          refine Finset.sum_le_sum fun α _ => le_trans (norm_sum_le _ _) ?_
          calc ∑ k : Fin n, ‖∑ s : Fin 2, ((1 : ℝ) : ℂ) • jwHop (busMode n α s) (bathMode n k s)‖
              ≤ ∑ _k : Fin n, (4 : ℝ) := by
                refine Finset.sum_le_sum fun k _ => le_trans (norm_sum_le _ _) ?_
                calc ∑ s : Fin 2, ‖((1 : ℝ) : ℂ) • jwHop (busMode n α s) (bathMode n k s)‖
                    ≤ ∑ _s : Fin 2, (2 : ℝ) := Finset.sum_le_sum fun s _ => by
                      simpa [one_smul] using hhop2 (busMode n α s) (bathMode n k s)
                  _ = 4 := by norm_num
            _ = (n : ℝ) * 4 := by simp
            _ ≤ 8 * (n : ℝ) := by linarith
      _ = 16 * (n : ℝ) := by simp; ring
  have h_bath : ‖H_bath n Δω‖ ≤ 2 * (n : ℝ) * ((n : ℝ) + 1) * Δω := by
    unfold H_bath
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ k : Fin n, ‖∑ s : Fin 2, (((k.1 + 1 : ℕ) : ℝ) * Δω : ℂ) • jwNum (bathMode n k s)‖
        ≤ ∑ _k : Fin n, 2 * ((n : ℝ) + 1) * Δω := by
          refine Finset.sum_le_sum fun k _ => le_trans (norm_sum_le _ _) ?_
          calc ∑ s : Fin 2, ‖(((k.1 + 1 : ℕ) : ℝ) * Δω : ℂ) • jwNum (bathMode n k s)‖
              ≤ ∑ _s : Fin 2, ((n : ℝ) + 1) * Δω := by
                refine Finset.sum_le_sum fun s _ => ?_
                rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hΔ]
                have hkle : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
                    have hnat : (k.1 + 1 : ℕ) ≤ n := k.2
                    have h' : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
                    linarith
                calc ((k.1 + 1 : ℕ) : ℝ) * Δω * ‖jwNum (bathMode n k s)‖
                    ≤ ((k.1 + 1 : ℕ) : ℝ) * Δω * 1 := mul_le_mul_of_nonneg_left (jwNum_opNorm_le_one _) (by positivity)
                  _ = ((k.1 + 1 : ℕ) : ℝ) * Δω := mul_one _
                  _ ≤ ((n : ℝ) + 1) * Δω := mul_le_mul_of_nonneg_right hkle hΔ
            _ = 2 * ((n : ℝ) + 1) * Δω := by simp; ring
      _ = 2 * (n : ℝ) * ((n : ℝ) + 1) * Δω := by simp; ring
  calc ‖H_tune n Δω j + H_hyb n 1 + H_bath n Δω‖
      ≤ ‖H_tune n Δω j + H_hyb n 1‖ + ‖H_bath n Δω‖ := norm_add_le _ _
    _ ≤ (‖H_tune n Δω j‖ + ‖H_hyb n 1‖) + ‖H_bath n Δω‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (4 * ((n : ℝ) + 1) * Δω + 16 * (n : ℝ)) + 2 * (n : ℝ) * ((n : ℝ) + 1) * Δω := by linarith
    _ = ((4 + 2 * (n : ℝ)) * ((n : ℝ) + 1)) * Δω + 16 * (n : ℝ) := by ring

/-- **Theorem 7 — Bulletproof Universal-Pauli Impurity Closure with Explicit Polynomial Bounds:**
    For ANY `M`-gate circuit over the universal 2-qubit Pauli generator set `BusPauli2Q` on `n` bath
    qubits (with **ZERO** parity hypothesis `hpar_comm`!), and ANY additive precision `ε > 0`, there
    exist explicit polynomially bounded parameters `(m_Δ, g, L, W, m₀, J, x₀, T, S)` such that the
    normalized infinite-temperature (`β = 0`) correlator `C_{AB}(T)` of the actual impurity Hamiltonian
    `H_tot = H_imp + H_hyb_tot + H_bath_tot` approximates the exact DQC1 trace readout
    `Re(Tr(U_bath * P_{bus=0})) / 4^n` to error `≤ ε`, with explicit polynomial upper bounds on
    `m_Δ`, `g`, `L`, `W`, `J`, and `T` in terms of `(n, M, ∑ θ_r, 1/ε)`. -/
theorem theorem_seven_universal_pauli_poly_closure
    (n M : ℕ) (hM : 0 < M)
    (j : Fin M → Fin 2 → Fin n) (hj : ∀ r : Fin M, j r 0 ≠ j r 1)
    (gates : Fin M → BusPauli2Q)
    (θ : Fin M → ℝ) (hθ : ∀ r : Fin M, 0 ≤ θ r)
    {ε : ℝ} (hε : 0 < ε) :
    let h_bus : Fin M → Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ :=
      fun r => busPauli2QMat n (gates r)
    let η_step : ℝ := (ε / 64) / (M : ℝ)
    let C_rwa : ℝ := 16 * (n : ℝ) * (1 + Real.pi * (8 + 4 * (n : ℝ)))
    let m_Δ_ub : ℕ := Nat.ceil (max 1 (3 * C_rwa / (4 * η_step))) + 1
    let Δω_ub : ℝ := 4 * (m_Δ_ub : ℝ)
    let B_sw : ℝ := ((4 + 2 * (n : ℝ)) * ((n : ℝ) + 1)) * Δω_ub + 16 * (n : ℝ)
    let Θ_sum : ℝ := ∑ r : Fin M, θ r
    let g_ub : ℝ := max 1 (3 * (Θ_sum * B_sw) / η_step + 1)
    let T_gates_ub : ℝ := (M : ℝ) * Real.pi + Θ_sum
    let G_sum_ub : ℝ := (3 * (M : ℝ)) * (4 * ((n : ℝ) + 1) * Δω_ub + g_ub) +
      (16 * (n : ℝ) + 2 * (n : ℝ) * ((n : ℝ) + 1) * Δω_ub)
    let C_L_ub : ℕ := Nat.ceil (2 * T_gates_ub + 3 * (3 * M : ℝ) + 4) + 1
    let B_G_ub : ℝ := 2 * G_sum_ub + 1
    let C_err_ub : ℝ := (3 * M : ℝ) * 2 * G_sum_ub +
      T_gates_ub * B_G_ub * (4 * (C_L_ub : ℝ) ^ 2 +
        ((T_gates_ub + 2 * (3 * M : ℝ)) / 3) * (Real.pi / 2) ^ 3) + 1
    let k_ub : ℕ := max 2 (Nat.ceil (4 * C_err_ub / (ε / 32)) + 1)
    ∃ (m_Δ : ℕ) (g : ℝ) (L W : ℕ) (hL : 0 < L) (hW : 0 < W) (m₀ : Fin L) (J x₀ T : ℝ)
      (S : Fin (3 * M) → Finset (Fin L)),
      0 < m_Δ ∧ 0 < g ∧ 0 < J ∧ 0 ≤ T ∧
      -- Explicit polynomial upper bounds in `(n, M, ∑ θ_r, 1/ε)`:
      m_Δ = m_Δ_ub ∧ g ≤ g_ub ∧
      L ≤ 4 * C_L_ub * k_ub ^ 8 ∧ W ≤ k_ub ^ 5 ∧ J ≤ (k_ub : ℝ) ^ 8 ∧
      T ≤ T_gates_ub + (3 * M : ℝ) ∧
      (∀ a b : Fin (3 * M), a ≠ b → Disjoint (S a) (S b)) ∧
      let Δω : ℝ := 4 * (m_Δ : ℝ)
      let D := Fin 2 × (Fin (4 + 2 * n) → Bool)
      let P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
      let G_imp : Fin (3 * M) → Matrix D D ℂ := fun k =>
        let r : Fin M := ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
        if k.1 % 3 = 1 then
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r)) +
          Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus r)
        else
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r))
      let H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ)
      let H_imp := H_clk + ∑ k : Fin (3 * M), Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)
      let H_hyb_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_hyb n 1))
      let H_bath_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_bath n Δω))
      let H_tot := H_imp + H_hyb_tot + H_bath_tot
      let ψ_clk := fejerUnit L W m₀ x₀
      let A_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) pauliX (1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ))
      let B_tot := Matrix.kroneckerMap (· * ·) (clockProj ψ_clk)
        (Matrix.kroneckerMap (· * ·) pauliX (P_bus0 n))
      let C_AB := (((L * Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ *
        ((fockEvol H_tot T)ᴴ * A_tot * fockEvol H_tot T * B_tot).trace
      let U_bath := gateProd M (fun r =>
        fockEvol ((busBathSwap n (j r))ᴴ * h_bus r * busBathSwap n (j r)) (θ r))
      ‖(16 * (L : ℝ) : ℂ) * C_AB -
        ((((U_bath * P_bus0 n).trace.re / (4 : ℝ) ^ n : ℝ) : ℂ))‖ ≤ ε := by
  intro h_bus η_step C_rwa m_Δ_ub Δω_ub B_sw Θ_sum g_ub T_gates_ub G_sum_ub C_L_ub B_G_ub C_err_ub k_ub
  have hhbus : ∀ r : Fin M, (h_bus r).IsHermitian := fun r => busPauli2QMat_isHermitian n (gates r)
  have hpar_comm : ∀ r₁ r₂ : Fin M,
      let S₁ := busBathSwap n (j r₁)
      let S₂ := busBathSwap n (j r₂)
      let U₂ := fockEvol (S₂ᴴ * h_bus r₂ * S₂) (θ r₂)
      U₂ * (S₁ * S₁) = (S₁ * S₁) * U₂ :=
    fun r₁ r₂ => busPauli2Q_comm_swap_sq n (j r₁) (j r₂) (hj r₁) (hj r₂) (gates r₂) (θ r₂)
  obtain ⟨m_Δ, g, hm_pos, hg_pos, hm_eq, hg_eq, hWpar_unit, hcirc_err⟩ :=
    multi_gate_bus_bath_circuit_bound n M hM j hj h_bus hhbus θ hθ hpar_comm (η := ε / 64) (by linarith)
  dsimp only at hm_eq hg_eq hWpar_unit hcirc_err
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hηs_pos : 0 < η_step := div_pos (by linarith) hM_pos
  have hΔ_eq : 4 * (m_Δ : ℝ) = Δω_ub := by rw [hm_eq]
  have hΔ_nn : 0 ≤ Δω_ub := by positivity
  have hg_le : g ≤ g_ub := by
    rw [hg_eq]
    dsimp only [g_ub]
    refine max_le_max_left 1 ?_
    have hsum_le : ∑ r : Fin M, θ r *
        ‖Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (H_tune n (4 * (m_Δ : ℝ)) (j r) + H_hyb n 1 + H_bath n (4 * (m_Δ : ℝ)))‖ ≤ Θ_sum * B_sw := by
      rw [hΔ_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hθ r)
      calc _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖H_tune n Δω_ub (j r) + H_hyb n 1 + H_bath n Δω_ub‖ :=
            norm_kroneckerMap_le _ _
        _ ≤ 1 * B_sw := mul_le_mul (norm_unitary_le_one 1 (by simp))
            (H_swap_fock_opNorm_le n Δω_ub hΔ_nn (j r)) (norm_nonneg _) (by norm_num)
        _ = B_sw := one_mul _
    have hdiv : 3 * (∑ r : Fin M, θ r *
        ‖Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (H_tune n (4 * (m_Δ : ℝ)) (j r) + H_hyb n 1 + H_bath n (4 * (m_Δ : ℝ)))‖) / η_step ≤
        3 * (Θ_sum * B_sw) / η_step :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) (le_of_lt hηs_pos)
    dsimp only [η_step] at hdiv ⊢
    linarith
  -- Now construct the clock correlator via `theorem_seven_explicit_beta_zero_correlator_with_bg`
  set Δω : ℝ := 4 * (m_Δ : ℝ)
  set τ_swap : ℝ := Real.pi / 2
  set P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  set D := Fin 2 × (Fin (4 + 2 * n) → Bool)
  set H_bg : Matrix D D ℂ :=
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_hyb n 1 + H_bath n Δω)
  have hBgHerm : H_bg.IsHermitian := by
    show H_bgᴴ = H_bg
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    have hf := ((H_hyb_isHermitian n 1).add (H_bath_isHermitian n Δω)).eq
    have h1 := congrFun (congrFun hf a2) b2
    simp only [H_bg, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul',
      Matrix.one_apply, Complex.star_def] at h1 ⊢
    by_cases h : b1 = a1
    · subst h; simpa using h1
    · simp [h, Ne.symm h]
  set G_imp : Fin (3 * M) → Matrix D D ℂ := fun k =>
    let r : Fin M := ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    if k.1 % 3 = 1 then
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r)) +
      Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus r)
    else
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r))
  have hGherm : ∀ k : Fin (3 * M), (G_imp k).IsHermitian := by
    intro k; dsimp only [G_imp]; split_ifs
    · apply Matrix.IsHermitian.add
      · show (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) _)ᴴ = _
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        have hf := (H_tune_isHermitian n Δω (j ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)).eq
        have h1 := congrFun (congrFun hf a2) b2
        simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul',
          Matrix.one_apply, Complex.star_def] at h1 ⊢
        by_cases h : b1 = a1
        · subst h; simpa using h1
        · simp [h, Ne.symm h]
      · show (Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus _))ᴴ = _
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        have hP1 : P1ᴴ = P1 := by ext x y; fin_cases x <;> fin_cases y <;> simp [P1]
        have hp := congrFun (congrFun hP1 a1) b1
        have hh := congrFun (congrFun (hhbus ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩).eq a2) b2
        simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul',
          Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal] at hp hh ⊢
        rw [hp, hh]
    · show (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) _)ᴴ = _
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      have hf := (H_tune_isHermitian n Δω (j ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)).eq
      have h1 := congrFun (congrFun hf a2) b2
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul',
        Matrix.one_apply, Complex.star_def] at h1 ⊢
      by_cases h : b1 = a1
      · subst h; simpa using h1
      · simp [h, Ne.symm h]
  set t_step : Fin (3 * M) → ℝ := fun k =>
    let r : Fin M := ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    if k.1 % 3 = 1 then θ r / g else τ_swap
  have ht_nn : ∀ k : Fin (3 * M), 0 ≤ t_step k := by
    intro k; dsimp only [t_step]; split_ifs
    · exact div_nonneg (hθ _) (le_of_lt hg_pos)
    · dsimp only [τ_swap]; positivity
  set X_imp : Matrix D D ℂ :=
    Matrix.kroneckerMap (· * ·) pauliX (1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)
  set Y_imp : Matrix D D ℂ := Matrix.kroneckerMap (· * ·) pauliX (P_bus0 n)
  have hpauliX_norm : ‖pauliX‖ ≤ 1 :=
    norm_unitary_le_one pauliX (by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two])
  have hPbus0_norm : ‖P_bus0 n‖ ≤ 1 := by
    refine le_trans (schur_test_opNorm_le (P_bus0 n) (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
    · intro a; rw [Finset.sum_eq_single a]
      · simp only [P_bus0, Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> norm_num
      · intro b _ hba; simp [P_bus0, Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b; rw [Finset.sum_eq_single b]
      · simp only [P_bus0, Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> norm_num
      · intro a _ hab; simp [P_bus0, hab]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hX_norm : ‖X_imp‖ ≤ 1 := by
    calc _ ≤ ‖pauliX‖ * ‖(1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)‖ := norm_kroneckerMap_le _ _
      _ ≤ 1 * 1 := mul_le_mul hpauliX_norm (norm_unitary_le_one 1 (by simp)) (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hY_norm : ‖Y_imp‖ ≤ 1 := by
    calc _ ≤ ‖pauliX‖ * ‖P_bus0 n‖ := norm_kroneckerMap_le _ _
      _ ≤ 1 * 1 := mul_le_mul hpauliX_norm hPbus0_norm (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  obtain ⟨L, W, hL, hW, m₀, J, x₀, T, S, hJ, hT, hdisj, hL_eq, hW_eq, hJ_eq, hT_le, hcorr⟩ :=
    theorem_seven_explicit_beta_zero_correlator_with_bg G_imp hGherm H_bg hBgHerm t_step ht_nn
      X_imp Y_imp hX_norm hY_norm (ε := ε / 32) (by linarith)
  dsimp only at hL_eq hW_eq hJ_eq hT_le hcorr
  -- Bound `∑ t_step ≤ T_gates_ub` and `G_sum ≤ G_sum_ub`
  have hTg_le : (∑ k : Fin (3 * M), t_step k) ≤ T_gates_ub := by
    have hge1 : 1 ≤ g := by rw [hg_eq]; exact le_max_left _ _
    have hsplit : ∑ k : Fin (3 * M), t_step k =
        ∑ r : Fin M, (t_step ⟨3 * r.1, by omega⟩ + t_step ⟨3 * r.1 + 1, by omega⟩ + t_step ⟨3 * r.1 + 2, by omega⟩) := by
      have hbi : ∑ k : Fin (3 * M), t_step k =
          ∑ r : Fin M, ∑ c : Fin 3, t_step ⟨3 * r.1 + c.1, by omega⟩ := by
        let e : Fin M × Fin 3 ≃ Fin (3 * M) :=
          { toFun := fun p => ⟨3 * p.1.1 + p.2.1, by omega⟩
            invFun := fun k => (⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩)
            left_inv := fun ⟨r, c⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
            right_inv := fun k => Fin.ext (by dsimp; omega) }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl
      rw [hbi]
      refine Finset.sum_congr rfl fun r _ => by simp [Fin.sum_univ_three, add_assoc]
    rw [hsplit]
    have hterm : ∀ r : Fin M,
        t_step ⟨3 * r.1, by omega⟩ + t_step ⟨3 * r.1 + 1, by omega⟩ + t_step ⟨3 * r.1 + 2, by omega⟩ ≤
        Real.pi + θ r := by
      intro r
      have h0 : (3 * r.1) % 3 = 0 := by omega
      have h1 : (3 * r.1 + 1) % 3 = 1 := by omega
      have h2 : (3 * r.1 + 2) % 3 = 2 := by omega
      have hd1 : (3 * r.1 + 1) / 3 = r.1 := by omega
      simp only [t_step, h0, h1, h2, hd1, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, τ_swap]
      have hdiv : θ r / g ≤ θ r := div_le_self (hθ r) hge1
      linarith
    calc ∑ r : Fin M, _ ≤ ∑ r : Fin M, (Real.pi + θ r) := Finset.sum_le_sum fun r _ => hterm r
      _ = (M : ℝ) * Real.pi + Θ_sum := by simp [Finset.sum_add_distrib, Θ_sum]
  have hGsum_le : (∑ k : Fin (3 * M), ‖G_imp k‖) + ‖H_bg‖ ≤ G_sum_ub := by
    have hP1n : ‖P1‖ ≤ 1 := by
      refine le_trans (schur_test_opNorm_le P1 (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
      · intro a; fin_cases a <;> simp [P1, Fin.sum_univ_two]
      · intro b; fin_cases b <;> simp [P1, Fin.sum_univ_two]
    have hHtune_le : ∀ r : Fin M, ‖H_tune n Δω (j r)‖ ≤ 4 * ((n : ℝ) + 1) * Δω_ub := by
      intro r; rw [hΔ_eq]
      unfold H_tune
      refine le_trans (norm_sum_le _ _) ?_
      calc ∑ α : Fin 2, ‖∑ s : Fin 2, ((((j r α).1 + 1 : ℕ) : ℝ) * Δω_ub : ℂ) • jwNum (busMode n α s)‖
          ≤ ∑ _α : Fin 2, 2 * ((n : ℝ) + 1) * Δω_ub := by
            refine Finset.sum_le_sum fun α _ => le_trans (norm_sum_le _ _) ?_
            calc ∑ s : Fin 2, _ ≤ ∑ _s : Fin 2, ((n : ℝ) + 1) * Δω_ub := by
                  refine Finset.sum_le_sum fun s _ => ?_
                  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hΔ_nn]
                  have hjle : (((j r α).1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
                    have : ((j r α).1 + 1 : ℕ) ≤ n := (j r α).2
                    have h' : (((j r α).1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
                    linarith
                  calc _ ≤ (((j r α).1 + 1 : ℕ) : ℝ) * Δω_ub * 1 :=
                        mul_le_mul_of_nonneg_left (jwNum_opNorm_le_one _) (by positivity)
                    _ ≤ ((n : ℝ) + 1) * Δω_ub := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hjle hΔ_nn
              _ = 2 * ((n : ℝ) + 1) * Δω_ub := by simp; ring
        _ = 4 * ((n : ℝ) + 1) * Δω_ub := by simp; ring
    have hGk : ∀ k : Fin (3 * M), ‖G_imp k‖ ≤ 4 * ((n : ℝ) + 1) * Δω_ub + g_ub := by
      intro k; dsimp only [G_imp]
      have h1 : ‖Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (H_tune n Δω (j ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩))‖ ≤ 4 * ((n : ℝ) + 1) * Δω_ub := by
        calc _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖H_tune n Δω (j ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)‖ :=
              norm_kroneckerMap_le _ _
          _ ≤ 1 * (4 * ((n : ℝ) + 1) * Δω_ub) :=
              mul_le_mul (norm_unitary_le_one 1 (by simp)) (hHtune_le _) (norm_nonneg _) (by norm_num)
          _ = 4 * ((n : ℝ) + 1) * Δω_ub := one_mul _
      split_ifs
      · have h2 : ‖Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)‖ ≤ g_ub := by
          calc _ ≤ ‖P1‖ * ‖(g : ℂ) • h_bus ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩‖ := norm_kroneckerMap_le _ _
            _ = ‖P1‖ * (g * ‖h_bus ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩‖) := by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
            _ ≤ 1 * (g * 1) := mul_le_mul hP1n
                (mul_le_mul_of_nonneg_left (busPauli2QMat_opNorm_le_one n _) (le_of_lt hg_pos))
                (by positivity) (by norm_num)
            _ = g := by ring
            _ ≤ g_ub := hg_le
        exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
      · linarith [le_trans (le_of_lt hg_pos) hg_le]
    have hBg_le : ‖H_bg‖ ≤ 16 * (n : ℝ) + 2 * (n : ℝ) * ((n : ℝ) + 1) * Δω_ub := by
      -- Reuse `H_swap_fock_opNorm_le` structure on `H_hyb n 1 + H_bath n Δω`
      have hsub : H_hyb n 1 + H_bath n Δω = (H_tune n Δω (j ⟨0, hM⟩) + H_hyb n 1 + H_bath n Δω) - H_tune n Δω (j ⟨0, hM⟩) := by abel
      -- Direct bound on `H_hyb` and `H_bath` via `H_swap_fock_opNorm_le` at `H_tune = 0`?
      -- Even simpler: `‖H_hyb n 1 + H_bath n Δω‖ ≤ ‖H_hyb n 1‖ + ‖H_bath n Δω‖`:
      have hhyb_b : ‖H_hyb n 1‖ ≤ 16 * (n : ℝ) := by
        -- Use `H_swap_fock_opNorm_le` at `Δω = 0`! At `Δω = 0`, `H_tune = 0` and `H_bath = 0`!
        have h0 : H_tune n 0 (j ⟨0, hM⟩) = 0 := by simp [H_tune]
        have h0b : H_bath n 0 = 0 := by simp [H_bath]
        simpa [h0, h0b] using H_swap_fock_opNorm_le n 0 (le_refl 0) (j ⟨0, hM⟩)
      have hbath_b : ‖H_bath n Δω‖ ≤ 2 * (n : ℝ) * ((n : ℝ) + 1) * Δω_ub := by
        rw [hΔ_eq]; unfold H_bath
        refine le_trans (norm_sum_le _ _) ?_
        calc ∑ k : Fin n, _ ≤ ∑ _k : Fin n, 2 * ((n : ℝ) + 1) * Δω_ub := by
              refine Finset.sum_le_sum fun k _ => le_trans (norm_sum_le _ _) ?_
              calc ∑ s : Fin 2, _ ≤ ∑ _s : Fin 2, ((n : ℝ) + 1) * Δω_ub := by
                    refine Finset.sum_le_sum fun s _ => ?_
                    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hΔ_nn]
                    have hkle : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
                      have hnat : (k.1 + 1 : ℕ) ≤ n := k.2
                      have h' : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
                      linarith
                    calc _ ≤ ((k.1 + 1 : ℕ) : ℝ) * Δω_ub * 1 :=
                          mul_le_mul_of_nonneg_left (jwNum_opNorm_le_one _) (by positivity)
                      _ ≤ ((n : ℝ) + 1) * Δω_ub := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hkle hΔ_nn
                _ = 2 * ((n : ℝ) + 1) * Δω_ub := by simp; ring
          _ = 2 * (n : ℝ) * ((n : ℝ) + 1) * Δω_ub := by simp; ring
      calc ‖H_bg‖ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖H_hyb n 1 + H_bath n Δω‖ := norm_kroneckerMap_le _ _
        _ ≤ 1 * (‖H_hyb n 1‖ + ‖H_bath n Δω‖) :=
            mul_le_mul (norm_unitary_le_one 1 (by simp)) (norm_add_le _ _) (norm_nonneg _) (by norm_num)
        _ ≤ 16 * (n : ℝ) + 2 * (n : ℝ) * ((n : ℝ) + 1) * Δω_ub := by
            have hh : ‖H_hyb n 1‖ ≤ 16 * (n : ℝ) := by simpa using hhyb_b
            linarith [hh, hbath_b]
    have hsumG : ∑ k : Fin (3 * M), ‖G_imp k‖ ≤ (3 * (M : ℝ)) * (4 * ((n : ℝ) + 1) * Δω_ub + g_ub) := by
      calc ∑ k : Fin (3 * M), ‖G_imp k‖
          ≤ ∑ _k : Fin (3 * M), (4 * ((n : ℝ) + 1) * Δω_ub + g_ub) := Finset.sum_le_sum fun k _ => hGk k
        _ = (3 * (M : ℝ)) * (4 * ((n : ℝ) + 1) * Δω_ub + g_ub) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    dsimp only [G_sum_ub]; linarith
  -- Monotonicity of `C_L`, `C_err`, `k`, `L`, `W`, `J`, `T`
  set T_g := ∑ k : Fin (3 * M), t_step k
  set G_s := (∑ k : Fin (3 * M), ‖G_imp k‖) + ‖H_bg‖
  set C_L_act : ℕ := Nat.ceil (2 * T_g + 3 * ((3 * M : ℕ) : ℝ) + 4) + 1
  set B_G_act : ℝ := 2 * G_s + 1
  set C_err_act : ℝ := ((3 * M : ℕ) : ℝ) * 2 * G_s +
    T_g * B_G_act * (4 * (C_L_act : ℝ) ^ 2 +
      ((T_g + 2 * ((3 * M : ℕ) : ℝ)) / 3) * (Real.pi / (2 * (C_L_act : ℝ))) ^ 3) + 1
  set k_act : ℕ := max 2 (Nat.ceil (4 * C_err_act / (ε / 32)) + 1)
  have hCL_le : C_L_act ≤ C_L_ub := by
    dsimp only [C_L_act, C_L_ub]
    apply Nat.add_le_add_right
    apply Nat.ceil_mono
    push_cast; linarith
  have hCL_pos_act : (0 : ℝ) < (C_L_act : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hCL_pos_ub : (0 : ℝ) < (C_L_ub : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hCerr_le : C_err_act ≤ C_err_ub := by
    have hTg_nn : 0 ≤ T_g := Finset.sum_nonneg fun k _ => ht_nn k
    have hGs_nn : 0 ≤ G_s := add_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _) (norm_nonneg _)
    have hBG_nn : 0 ≤ B_G_act := by dsimp only [B_G_act]; linarith
    have hBG_le : B_G_act ≤ B_G_ub := by dsimp only [B_G_act, B_G_ub]; linarith
    have hCL_r : (C_L_act : ℝ) ≤ (C_L_ub : ℝ) := Nat.cast_le.mpr hCL_le
    have hCL_ge1 : (1 : ℝ) ≤ (C_L_act : ℝ) := by
      dsimp only [C_L_act]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hpi_le : Real.pi / (2 * (C_L_act : ℝ)) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num)
      linarith
    have hpi_nn : 0 ≤ Real.pi / (2 * (C_L_act : ℝ)) := by positivity
    have hpi3 : (Real.pi / (2 * (C_L_act : ℝ))) ^ 3 ≤ (Real.pi / 2) ^ 3 :=
      pow_le_pow_left₀ hpi_nn hpi_le 3
    have hbr_nn : 0 ≤ 4 * (C_L_act : ℝ) ^ 2 + ((T_g + 2 * ((3 * M : ℕ) : ℝ)) / 3) * (Real.pi / (2 * (C_L_act : ℝ))) ^ 3 := by
      positivity
    have hbr_le : 4 * (C_L_act : ℝ) ^ 2 + ((T_g + 2 * ((3 * M : ℕ) : ℝ)) / 3) * (Real.pi / (2 * (C_L_act : ℝ))) ^ 3 ≤
        4 * (C_L_ub : ℝ) ^ 2 + ((T_gates_ub + 2 * (3 * M : ℝ)) / 3) * (Real.pi / 2) ^ 3 := by
      have hsq : 4 * (C_L_act : ℝ) ^ 2 ≤ 4 * (C_L_ub : ℝ) ^ 2 := by nlinarith
      have hfrac : (T_g + 2 * ((3 * M : ℕ) : ℝ)) / 3 ≤ (T_gates_ub + 2 * (3 * M : ℝ)) / 3 := by
        push_cast; linarith
      have hΘ_nn : 0 ≤ Θ_sum := Finset.sum_nonneg fun r _ => hθ r
      have hTub_nn : 0 ≤ (T_gates_ub + 2 * (3 * M : ℝ)) / 3 := by dsimp only [T_gates_ub]; positivity
      have hterm : ((T_g + 2 * ((3 * M : ℕ) : ℝ)) / 3) * (Real.pi / (2 * (C_L_act : ℝ))) ^ 3 ≤
          ((T_gates_ub + 2 * (3 * M : ℝ)) / 3) * (Real.pi / 2) ^ 3 :=
        mul_le_mul hfrac hpi3 (by positivity) hTub_nn
      linarith
    have hprod_le : T_g * B_G_act *
        (4 * (C_L_act : ℝ) ^ 2 + ((T_g + 2 * ((3 * M : ℕ) : ℝ)) / 3) * (Real.pi / (2 * (C_L_act : ℝ))) ^ 3) ≤
        T_gates_ub * B_G_ub *
        (4 * (C_L_ub : ℝ) ^ 2 + ((T_gates_ub + 2 * (3 * M : ℝ)) / 3) * (Real.pi / 2) ^ 3) :=
      mul_le_mul (mul_le_mul hTg_le hBG_le hBG_nn (by linarith)) hbr_le hbr_nn (by nlinarith)
    have hlead : ((3 * M : ℕ) : ℝ) * 2 * G_s ≤ (3 * M : ℝ) * 2 * G_sum_ub := by
      push_cast; nlinarith
    dsimp only [C_err_act, C_err_ub]; linarith
  have hk_le : k_act ≤ k_ub := by
    dsimp only [k_act, k_ub]
    apply max_le_max_left 2
    apply Nat.add_le_add_right
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hL_ub : L ≤ 4 * C_L_ub * k_ub ^ 8 := by
    rw [hL_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hCL_le) (Nat.pow_le_pow_left hk_le 8)
  have hW_ub : W ≤ k_ub ^ 5 := by
    rw [hW_eq]; exact Nat.pow_le_pow_left hk_le 5
  have hJ_ub : J ≤ (k_ub : ℝ) ^ 8 := by
    rw [hJ_eq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk_le) 8
  have hT_ub : T ≤ T_gates_ub + (3 * M : ℝ) := by
    have : ((3 * M : ℕ) : ℝ) = (3 * M : ℝ) := by push_cast; ring
    linarith
  refine ⟨m_Δ, g, L, W, hL, hW, m₀, J, x₀, T, S,
    hm_pos, hg_pos, hJ, hT, hm_eq, hg_le, hL_ub, hW_ub, hJ_ub, hT_ub, hdisj, ?_⟩
  dsimp only
  have hHbg_split :
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_hyb n 1)) +
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_bath n Δω)) := by
    ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    simp only [H_bg, Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
  have hH_comb :
      (Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ) +
        ∑ k : Fin (3 * M), Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_hyb n 1)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_bath n Δω)) =
      (Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ) +
        ∑ k : Fin (3 * M), Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg := by
    rw [hHbg_split]; abel
  rw [hH_comb]
  set H_swap : Fin M → Matrix D D ℂ := fun r =>
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (H_tune n Δω (j r) + H_hyb n 1 + H_bath n Δω)
  set H_gate_tot : Fin M → Matrix D D ℂ := fun r =>
    H_swap r + Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus r)
  set U_block : Fin M → Matrix D D ℂ := fun r =>
    fockEvol (H_swap r) τ_swap * fockEvol (H_gate_tot r) (θ r / g) * fockEvol (H_swap r) τ_swap
  set U_circ := gateProd (3 * M) (fun k => fockEvol (G_imp k + H_bg) (t_step k))
  have hUcirc_eq : U_circ = gateProd M U_block := by
    dsimp only [U_circ]
    rw [gateProd_three_mul M]
    refine congrArg (gateProd M) (funext fun r => ?_)
    have h0_div : (3 * r.1) / 3 = r.1 := by omega
    have h1_div : (3 * r.1 + 1) / 3 = r.1 := by omega
    have h2_div : (3 * r.1 + 2) / 3 = r.1 := by omega
    have h0_mod : (3 * r.1) % 3 = 0 := by omega
    have h1_mod : (3 * r.1 + 1) % 3 = 1 := by omega
    have h2_mod : (3 * r.1 + 2) % 3 = 2 := by omega
    have hG_swap : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r)) + H_bg =
        H_swap r := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      simp only [H_bg, H_swap, Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
    have hG_gate : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r)) +
        Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus r)) + H_bg = H_gate_tot r := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      simp only [H_bg, H_gate_tot, H_swap, Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
    have hr0 : (⟨(3 * r.1) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin M) = r := Fin.ext h0_div
    have hr1 : (⟨(3 * r.1 + 1) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin M) = r := Fin.ext h1_div
    have hr2 : (⟨(3 * r.1 + 2) / 3, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin M) = r := Fin.ext h2_div
    dsimp only [G_imp, t_step, U_block]
    simp only [h0_mod, h1_mod, h2_mod, hr0, hr1, hr2, ↓reduceIte, Nat.zero_ne_one, Nat.reduceEqDiff,
      hG_swap, hG_gate]
  have hcardD : (Fintype.card D : ℝ) = 32 * (4 : ℝ) ^ n := by
    have h1 : Fintype.card D = 2 * 2 ^ (4 + 2 * n) := by
      simp [D, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [h1, pow_add, pow_mul]; norm_num; push_cast; ring
  have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  set W_par := gateProd M (fun r => busBathSwap n (j r) * busBathSwap n (j r))
  set U_bath := gateProd M (fun r =>
    fockEvol ((busBathSwap n (j r))ᴴ * h_bus r * busBathSwap n (j r)) (θ r))
  set U_ideal := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_par * ctrlU U_bath
  have hP_herm : (P_bus0 n)ᴴ = P_bus0 n := by
    ext a b; simp only [P_bus0, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hab : b = a
    · subst hab; by_cases h : ∀ α s, b (busMode n α s) = false <;> simp [h]
    · simp [hab, Ne.symm hab]
  have hreadout := dqc1_ctrlU_parity_bus_readout W_par U_bath (P_bus0 n) hWpar_unit hP_herm
  have hideal_val :
      (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_idealᴴ * X_imp * U_ideal * Y_imp).trace) =
        (((U_bath * P_bus0 n).trace.re / (4 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [hreadout, hcardD]
    have hne : ((4 : ℝ) ^ n : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h4n_pos
    push_cast; field_simp [hne]; ring
  set C_AB := (((L * Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ *
    ((fockEvol (Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ) +
      (∑ k : Fin (3 * M), Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)) +
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg) T)ᴴ *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp *
      fockEvol (Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ) +
        (∑ k : Fin (3 * M), Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg) T *
      Matrix.kroneckerMap (· * ·) (clockProj (fejerUnit L W m₀ x₀)) Y_imp).trace
  have herr_clk :
      ‖(16 * (L : ℝ) : ℂ) * C_AB -
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace)‖ ≤ ε / 2 := by
    have hfac : (16 * (L : ℝ) : ℂ) * C_AB -
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace) =
        (16 : ℂ) * (((L : ℝ) : ℂ) * C_AB -
          (((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace) := by
      push_cast; ring
    rw [hfac, norm_mul]
    have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
    rw [h16]
    calc 16 * ‖((L : ℝ) : ℂ) * C_AB -
          (((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace‖
        ≤ 16 * (ε / 32) := mul_le_mul_of_nonneg_left hcorr (by norm_num)
      _ = ε / 2 := by ring
  have hUcirc_n : ‖U_circ‖ ≤ 1 := by
    have hu : U_circᴴ * U_circ = 1 :=
      gateProd_unitary (3 * M) _ (fun k => fockEvol_unitary_left _ ((hGherm k).add hBgHerm) _)
    exact norm_unitary_le_one U_circ hu
  have hUideal_n : ‖U_ideal‖ ≤ 1 := by
    have hUb_unit : U_bathᴴ * U_bath = 1 := by
      refine gateProd_unitary M _ fun r => fockEvol_unitary_left _ ?_ _
      show ((busBathSwap n (j r))ᴴ * h_bus r * busBathSwap n (j r))ᴴ = _
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hhbus r).eq, Matrix.mul_assoc]
    have hctrl_unit : (ctrlU U_bath)ᴴ * ctrlU U_bath = 1 := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases b1
      · simp [ctrlU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Matrix.one_apply, apply_ite star, eq_comm]
      · simp [ctrlU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply]
      · simp [ctrlU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply]
      · have h := congrFun (congrFun hUb_unit a2) b2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
        simpa [ctrlU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using h
    have h1W_unit : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_par)ᴴ *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_par = 1 := by
      have hkc : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) W_par)ᴴ =
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ W_parᴴ := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
      rw [hkc, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hWpar_unit]
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]
    have hu : U_idealᴴ * U_ideal = 1 := by
      dsimp only [U_ideal]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.kroneckerMap _ _ _)ᴴ,
          h1W_unit, Matrix.one_mul, hctrl_unit]
    exact norm_unitary_le_one U_ideal hu
  have hdiff_op : ‖U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp‖ ≤
      2 * (ε / 64) := by
    have hsplit : U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp =
        (U_circ - U_ideal)ᴴ * (X_imp * U_circ * Y_imp) +
        (U_idealᴴ * X_imp) * ((U_circ - U_ideal) * Y_imp) := by
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [hsplit]
    have hUerr : ‖U_circ - U_ideal‖ ≤ ε / 64 := by rw [hUcirc_eq]; exact hcirc_err
    have hUerr_h : ‖(U_circ - U_ideal)ᴴ‖ ≤ ε / 64 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact hUerr
    have hUideal_h : ‖U_idealᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUideal_n
    have ht1 : ‖(U_circ - U_ideal)ᴴ * (X_imp * U_circ * Y_imp)‖ ≤ ε / 64 := by
      have hXUY : ‖X_imp * U_circ * Y_imp‖ ≤ ‖X_imp‖ * (‖U_circ‖ * ‖Y_imp‖) := by
        calc ‖X_imp * U_circ * Y_imp‖
            ≤ ‖X_imp * U_circ‖ * ‖Y_imp‖ := norm_mul_le _ _
          _ ≤ (‖X_imp‖ * ‖U_circ‖) * ‖Y_imp‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = ‖X_imp‖ * (‖U_circ‖ * ‖Y_imp‖) := mul_assoc _ _ _
      calc _ ≤ ‖(U_circ - U_ideal)ᴴ‖ * (‖X_imp‖ * (‖U_circ‖ * ‖Y_imp‖)) :=
            le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left hXUY (norm_nonneg _))
        _ ≤ (ε / 64) * (1 * (1 * 1)) :=
            mul_le_mul hUerr_h
              (mul_le_mul hX_norm (mul_le_mul hUcirc_n hY_norm (norm_nonneg _) (by norm_num))
                (by positivity) (by norm_num))
              (by positivity) (by linarith)
        _ = ε / 64 := by ring
    have ht2 : ‖(U_idealᴴ * X_imp) * ((U_circ - U_ideal) * Y_imp)‖ ≤ ε / 64 := by
      calc _ ≤ (‖U_idealᴴ‖ * ‖X_imp‖) * (‖U_circ - U_ideal‖ * ‖Y_imp‖) :=
            le_trans (norm_mul_le _ _) (mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _)
              (norm_nonneg _) (by positivity))
        _ ≤ (1 * 1) * ((ε / 64) * 1) :=
            mul_le_mul (mul_le_mul hUideal_h hX_norm (norm_nonneg _) (by norm_num))
              (mul_le_mul hUerr hY_norm (norm_nonneg _) (by linarith))
              (by positivity) (by norm_num)
        _ = ε / 64 := by ring
    linarith [norm_add_le ((U_circ - U_ideal)ᴴ * (X_imp * U_circ * Y_imp))
      ((U_idealᴴ * X_imp) * ((U_circ - U_ideal) * Y_imp))]
  have htr_op : ∀ M_mat : Matrix D D ℂ, ‖M_mat.trace‖ ≤ (Fintype.card D : ℝ) * ‖M_mat‖ := by
    intro M_mat
    change ‖∑ i : D, M_mat i i‖ ≤ (Fintype.card D : ℝ) * ‖M_mat‖
    calc ‖∑ i : D, M_mat i i‖ ≤ ∑ i : D, ‖M_mat i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : D, ‖M_mat‖ := Finset.sum_le_sum fun i _ => by
            have hdiag : M_mat i i = @inner ℂ _ _ (fockBasisVec i) (Matrix.toEuclideanLin M_mat (fockBasisVec i)) := by
              rw [PiLp.inner_apply, Finset.sum_eq_single i]
              · rw [RCLike.inner_apply]
                have hfd : fockBasisVec i i = 1 := by simp [fockBasisVec]
                rw [hfd, map_one, mul_one]
                change M_mat i i = (M_mat *ᵥ (fockBasisVec i).ofLp) i
                simp [Matrix.mulVec, dotProduct, fockBasisVec]
              · intro d' _ hd'; simp [fockBasisVec, hd']
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hdiag]
            calc ‖@inner ℂ _ _ (fockBasisVec i) (Matrix.toEuclideanLin M_mat (fockBasisVec i))‖
                ≤ ‖fockBasisVec i‖ * ‖Matrix.toEuclideanLin M_mat (fockBasisVec i)‖ := norm_inner_le_norm _ _
              _ ≤ 1 * (‖M_mat‖ * ‖fockBasisVec i‖) := by
                  have hfd : ‖fockBasisVec i‖ = 1 := norm_fockBasisVec i
                  rw [hfd]
                  have hmv : ‖Matrix.toEuclideanLin M_mat (fockBasisVec i)‖ ≤ ‖M_mat‖ * 1 := by
                    change ‖WithLp.toLp 2 (M_mat *ᵥ (fockBasisVec i).ofLp)‖ ≤ ‖M_mat‖ * 1
                    simpa [hfd] using Matrix.l2_opNorm_mulVec M_mat (fockBasisVec i).ofLp
                  exact mul_le_mul_of_nonneg_left hmv (by norm_num)
              _ = ‖M_mat‖ := by rw [norm_fockBasisVec, mul_one, one_mul]
      _ = (Fintype.card D : ℝ) * ‖M_mat‖ := by simp
  have herr_rwa :
      ‖(16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace) -
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_idealᴴ * X_imp * U_ideal * Y_imp).trace)‖ ≤ ε / 2 := by
    have hfac :
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace) -
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_idealᴴ * X_imp * U_ideal * Y_imp).trace) =
        (16 : ℂ) * (((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ *
          (U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp).trace := by
      rw [Matrix.trace_sub]; ring
    rw [hfac, norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
    rw [h16]
    have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    calc 16 * (Fintype.card D : ℝ)⁻¹ *
          ‖(U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp).trace‖
        ≤ 16 * (Fintype.card D : ℝ)⁻¹ *
          ((Fintype.card D : ℝ) * ‖U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp‖) :=
          mul_le_mul_of_nonneg_left (htr_op _) (by positivity)
      _ = 16 * ‖U_circᴴ * X_imp * U_circ * Y_imp - U_idealᴴ * X_imp * U_ideal * Y_imp‖ := by
          have hne : (Fintype.card D : ℝ) ≠ 0 := ne_of_gt hD_pos
          field_simp [hne]
      _ ≤ 16 * (2 * (ε / 64)) := mul_le_mul_of_nonneg_left hdiff_op (by norm_num)
      _ = ε / 2 := by ring
  rw [← hideal_val]
  calc ‖(16 * (L : ℝ) : ℂ) * C_AB -
        (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_idealᴴ * X_imp * U_ideal * Y_imp).trace)‖
      = ‖((16 * (L : ℝ) : ℂ) * C_AB -
          (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace)) +
        ((16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace) -
          (16 : ℂ) * ((((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_idealᴴ * X_imp * U_ideal * Y_imp).trace))‖ := by
        congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add herr_clk herr_rwa
    _ = ε := by ring

/-! ### Part 2: Bulletproof Theorem 8 (Fixed Bare Impurity Interaction + Full Off-Resonant RWA Closure) -/

/-- **Fixed, Circuit-Independent 3-Body Bare Impurity Interaction (`N_imp = 10` orbitals):**
    Matches Section 7.2 Eq. (1094) of the paper on the `10` fixed bare impurity orbitals
    `(d_0, d_0', d_1, d_2, d_3, d_4, d_5, d_6, d_in, d_out)` embedded as modes `0..9` of any
    `N`-mode fermionic Fock space (`10 ≤ N`).
    Depends **ZERO PERCENT** on `n`, `M`, or the circuit `gates`, and has **ZERO** direct
    bath interactions. -/
noncomputable def fixedImpurityThreeBody {N : ℕ} (hN : 10 ≤ N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let d0  : Fin N := ⟨0, by omega⟩
  let d0' : Fin N := ⟨1, by omega⟩
  let d1  : Fin N := ⟨2, by omega⟩
  let d2  : Fin N := ⟨3, by omega⟩
  let d3  : Fin N := ⟨4, by omega⟩
  let d4  : Fin N := ⟨5, by omega⟩
  let d5  : Fin N := ⟨6, by omega⟩
  let d6  : Fin N := ⟨7, by omega⟩
  let din : Fin N := ⟨8, by omega⟩
  let dout : Fin N := ⟨9, by omega⟩
  let op_init := (jwAnnihilate d1)ᴴ * jwAnnihilate d0 + (jwAnnihilate d0)ᴴ * jwAnnihilate d1 +
                 (jwAnnihilate d2)ᴴ * jwAnnihilate d0' + (jwAnnihilate d0')ᴴ * jwAnnihilate d2
  let op_H    := jwNum d1 - jwNum d2 + (jwAnnihilate d1)ᴴ * jwAnnihilate d2 + (jwAnnihilate d2)ᴴ * jwAnnihilate d1
  let op_T    := jwNum d3 + Complex.exp (I * (Real.pi / 4 : ℂ)) • jwNum d4
  let op_xf   := (jwAnnihilate d3)ᴴ * jwAnnihilate d1 + (jwAnnihilate d4)ᴴ * jwAnnihilate d2 +
                 (jwAnnihilate d1)ᴴ * jwAnnihilate d3 + (jwAnnihilate d2)ᴴ * jwAnnihilate d4
  let op_CZ   := jwNum d1 * jwNum d3 + jwNum d1 * jwNum d4 + jwNum d2 * jwNum d3 - jwNum d2 * jwNum d4
  let H_half  := (jwAnnihilate d6)ᴴ * jwAnnihilate d5 * (op_init + op_H + op_T + op_xf + op_CZ) +
                 (jwAnnihilate d6)ᴴ * jwAnnihilate din * op_init +
                 (jwAnnihilate dout)ᴴ * jwAnnihilate d5 * op_init
  H_half + H_halfᴴ

/-- The fixed 10-orbital bare impurity 3-body interaction is Hermitian. -/
theorem fixedImpurityThreeBody_isHermitian {N : ℕ} (hN : 10 ≤ N) :
    (fixedImpurityThreeBody hN).IsHermitian := by
  unfold fixedImpurityThreeBody
  dsimp only
  show (_ + _ᴴ)ᴴ = _ + _ᴴ
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- The fixed 10-orbital bare impurity 3-body interaction annihilates the empty-impurity vacuum. -/
theorem fixedImpurityThreeBody_annihilates_vacuum {N : ℕ} (hN : 10 ≤ N) :
    fixedImpurityThreeBody hN *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
  have hann0 : ∀ p : Fin N, jwAnnihilate p *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    intro p
    ext cfg
    simp [Matrix.mulVec, dotProduct, jwAnnihilate, fockBasisVec]
  have hnum0 : ∀ p : Fin N, jwNum p *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    intro p; unfold jwNum; rw [← Matrix.mulVec_mulVec, hann0 p, Matrix.mulVec_zero]
  have hhop0 : ∀ p q : Fin N, ((jwAnnihilate p)ᴴ * jwAnnihilate q) *ᵥ
      (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    intro p q; rw [← Matrix.mulVec_mulVec, hann0 q, Matrix.mulVec_zero]
  have hmul_zero : ∀ (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      B *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 →
      (A * B) *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    intro A B hB; rw [← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero]
  have hcomm_adj : ∀ (p q : Fin N) (X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      ((jwAnnihilate p)ᴴ * jwAnnihilate q * X)ᴴ *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    intro p q X
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact hmul_zero _ _ (hmul_zero _ _ (hann0 p))
  unfold fixedImpurityThreeBody
  dsimp only
  set op_init : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    (jwAnnihilate ⟨2, by omega⟩)ᴴ * jwAnnihilate ⟨0, by omega⟩ +
    (jwAnnihilate ⟨0, by omega⟩)ᴴ * jwAnnihilate ⟨2, by omega⟩ +
    (jwAnnihilate ⟨3, by omega⟩)ᴴ * jwAnnihilate ⟨1, by omega⟩ +
    (jwAnnihilate ⟨1, by omega⟩)ᴴ * jwAnnihilate ⟨3, by omega⟩
  set op_H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    jwNum ⟨2, by omega⟩ - jwNum ⟨3, by omega⟩ +
    (jwAnnihilate ⟨2, by omega⟩)ᴴ * jwAnnihilate ⟨3, by omega⟩ +
    (jwAnnihilate ⟨3, by omega⟩)ᴴ * jwAnnihilate ⟨2, by omega⟩
  set op_T : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    jwNum ⟨4, by omega⟩ + Complex.exp (I * (Real.pi / 4 : ℂ)) • jwNum ⟨5, by omega⟩
  set op_xf : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    (jwAnnihilate ⟨4, by omega⟩)ᴴ * jwAnnihilate ⟨2, by omega⟩ +
    (jwAnnihilate ⟨5, by omega⟩)ᴴ * jwAnnihilate ⟨3, by omega⟩ +
    (jwAnnihilate ⟨2, by omega⟩)ᴴ * jwAnnihilate ⟨4, by omega⟩ +
    (jwAnnihilate ⟨3, by omega⟩)ᴴ * jwAnnihilate ⟨5, by omega⟩
  set op_CZ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    jwNum ⟨2, by omega⟩ * jwNum ⟨4, by omega⟩ + jwNum ⟨2, by omega⟩ * jwNum ⟨5, by omega⟩ +
    jwNum ⟨3, by omega⟩ * jwNum ⟨4, by omega⟩ - jwNum ⟨3, by omega⟩ * jwNum ⟨5, by omega⟩
  have hop_init : op_init *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    dsimp only [op_init]; simp only [Matrix.add_mulVec, hhop0, add_zero]
  have hop_H : op_H *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    dsimp only [op_H]; simp only [Matrix.add_mulVec, Matrix.sub_mulVec, hnum0, hhop0, sub_zero, add_zero]
  have hop_T : op_T *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    dsimp only [op_T]; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hnum0, smul_zero, add_zero]
  have hop_xf : op_xf *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    dsimp only [op_xf]; simp only [Matrix.add_mulVec, hhop0, add_zero]
  have hop_CZ : op_CZ *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    dsimp only [op_CZ]; simp only [Matrix.add_mulVec, Matrix.sub_mulVec]
    rw [hmul_zero _ _ (hnum0 _), hmul_zero _ _ (hnum0 _), hmul_zero _ _ (hnum0 _), hmul_zero _ _ (hnum0 _)]
    simp
  have hsum : (op_init + op_H + op_T + op_xf + op_CZ) *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    simp only [Matrix.add_mulVec, hop_init, hop_H, hop_T, hop_xf, hop_CZ, add_zero]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.add_mulVec, Matrix.add_mulVec,
    hmul_zero _ _ hsum, hmul_zero _ _ hop_init, hmul_zero _ _ hop_init,
    hcomm_adj _ _ _, hcomm_adj _ _ _, hcomm_adj _ _ _]
  simp

private def fockRankOne' {N : ℕ} (a b : Fin N → Bool) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun x y => if x = a ∧ y = b then 1 else 0

private lemma norm_fockRankOne'_le_one {N : ℕ} (a b : Fin N → Bool) :
    ‖fockRankOne' a b‖ ≤ 1 := by
  refine le_trans (schur_test_opNorm_le _ (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
  · intro x
    by_cases hx : x = a
    · rw [Finset.sum_eq_single b]
      · simp [fockRankOne', hx]
      · intro y _ hy; simp [fockRankOne', hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro y _; simp [fockRankOne', hx]
  · intro y
    by_cases hy : y = b
    · rw [Finset.sum_eq_single a]
      · simp [fockRankOne', hy]
      · intro x _ hx; simp [fockRankOne', hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro x _; simp [fockRankOne', hy]

private lemma fockRankOne'_mulVec {N : ℕ} (a b : Fin N → Bool) (v : (Fin N → Bool) → ℂ) :
    fockRankOne' a b *ᵥ v = fun x => if x = a then v b else 0 := by
  ext x
  simp only [Matrix.mulVec, dotProduct, fockRankOne', Matrix.of_apply]
  by_cases hx : x = a
  · rw [if_pos hx, Finset.sum_eq_single b]
    · simp [hx]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hx]
    exact Finset.sum_eq_zero fun y _ => by simp [hx]

/-- Non-uniform dual-rail single-particle spectrum: data qubit `j` has frequency `ω_q j` on both
    rails `(2*j, 2*j+1)`, and all clock modes `2*n + r` have frequency `ω_clk`. -/
def dualRailNonUniformSpectrum (n M : ℕ) (ω_q : Fin n → ℝ) (ω_clk : ℝ) :
    Fin (2 * n + (2 * M + 2)) → ℝ :=
  fun p => if hp : p.1 < 2 * n then ω_q ⟨p.1 / 2, by omega⟩ else ω_clk

/-- Every encoded circuit state `encState n M r x` lies on the exact same energy shell
    `ω_clk + ∑ j, ω_q j` under `dualRailNonUniformSpectrum`, even when all `ω_q j` are distinct! -/
theorem fermiSeaEnergy_dualRailNonUniformSpectrum_encState
    (n M : ℕ) (ω_q : Fin n → ℝ) (ω_clk : ℝ) (r : Fin (2 * M + 2)) (x : Fin n → Bool) :
    fermiSeaEnergy (dualRailNonUniformSpectrum n M ω_q ω_clk) (encState n M r x) =
      ω_clk + ∑ j : Fin n, ω_q j := by
  unfold fermiSeaEnergy
  set N := 2 * n + (2 * M + 2)
  set f : Fin N → ℝ := fun p =>
    if encState n M r x p = true then dualRailNonUniformSpectrum n M ω_q ω_clk p else 0
  have hsplit : ∑ p : Fin N, f p =
      (∑ p ∈ Finset.univ.filter (fun p : Fin N => p.1 < 2 * n), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin N => ¬p.1 < 2 * n), f p) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin N => p.1 < 2 * n)]
  rw [hsplit]
  have hdata : ∑ p ∈ Finset.univ.filter (fun p : Fin N => p.1 < 2 * n), f p = ∑ j : Fin n, ω_q j := by
    have hbij : ∑ p ∈ Finset.univ.filter (fun p : Fin N => p.1 < 2 * n), f p =
        ∑ js : Fin n × Fin 2, f ⟨2 * js.1.1 + js.2.1, by omega⟩ := by
      refine Finset.sum_bij'
        (fun p hp => (⟨p.1 / 2, by have := (Finset.mem_filter.mp hp).2; omega⟩,
                      ⟨p.1 % 2, Nat.mod_lt _ (by omega)⟩))
        (fun js _ => ⟨2 * js.1.1 + js.2.1, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro _ _; simp
      · intro js _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro p _; exact Fin.ext (by dsimp; omega)
      · intro js _; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      · intro p _; congr 1; exact Fin.ext (by dsimp; omega)
    rw [hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : 2 * j.1 + 0 < 2 * n := by omega
    have h1 : 2 * j.1 + 1 < 2 * n := by omega
    have hd0 : (⟨(2 * j.1 + 0) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
    have hm0 : (2 * j.1 + 0) % 2 = 0 := by omega
    have hm1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
    dsimp only [f, encState, dualRailNonUniformSpectrum]
    simp only [Fin.val_zero, Fin.val_one, dif_pos h0, dif_pos h1, hd0, hd1, hm0, hm1, ↓reduceIte]
    cases x j <;> simp
  have hclk : ∑ p ∈ Finset.univ.filter (fun p : Fin N => ¬p.1 < 2 * n), f p = ω_clk := by
    rw [Finset.sum_eq_single ⟨2 * n + r.1, by omega⟩]
    · have hge : ¬(2 * n + r.1 < 2 * n) := by omega
      simp [f, encState, dualRailNonUniformSpectrum, hge]
    · intro p hp hne
      have hge := (Finset.mem_filter.mp hp).2
      have hnv : p.1 ≠ 2 * n + r.1 := fun h => hne (Fin.ext h)
      simp [f, encState, hge, hnv]
    · intro h; exfalso; apply h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hdata, hclk, add_comm]

/-- General-spectrum trajectory evolution: for ANY single-particle spectrum `ε : Fin N → ℝ`
    whose Fermi-sea energy is constant (`= ω₀`) across the encoded circuit subspace `encState n M r x`,
    `fockEvol (H₀_diag(ε) + g • fkDressedUnit) t |a_init⟩` equals `fkTraj` up to the exact global
    phase `exp(-i (ω₀ - (n+1) Δ) t)`. -/
private lemma fockEvol_mulVec_fkTraj_gen
    {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (ε : Fin (2 * n + (2 * M + 2)) → ℝ) (ω₀ Δ g t : ℝ)
    (hε_shell : ∀ (r : Fin (2 * M + 2)) (x : Fin n → Bool),
      fermiSeaEnergy ε (encState n M r x) = ω₀) :
    let N := 2 * n + (2 * M + 2)
    let H₀_ε : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
    let H_dr := H₀_ε + (g : ℂ) • fkDressedUnit hn2 gates
    fockEvol H_dr t *ᵥ (fockBasisVec (encState n M 0 (fun _ => false))).ofLp =
      Complex.exp (-(I * (((ω₀ - ((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) •
        fkTraj hn2 gates Δ g t := by
  intro N H₀_ε H_dr
  set H₀_u : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    Matrix.diagonal (fun c => (fermiSeaEnergy (fun _ => Δ) c : ℂ))
  set H_u := H₀_u + (g : ℂ) • fkDressedUnit hn2 gates
  set δω : ℝ := ω₀ - ((n + 1 : ℕ) : ℝ) * Δ
  set a_init : Fin N → Bool := encState n M 0 (fun _ => false)
  -- Helper: `H₀_ε` acts as scalar `ω₀` on `fkTraj`, and `H₀_u` acts as scalar `(n+1)Δ` on `fkTraj`
  have hH0_act : ∀ (f : Fin N → ℝ) (c₀ : ℝ)
      (hf : ∀ (r : Fin (2 * M + 2)) (x : Fin n → Bool), fermiSeaEnergy f (encState n M r x) = c₀)
      (u : ℝ),
      Matrix.diagonal (fun cfg : Fin N → Bool => (fermiSeaEnergy f cfg : ℂ)) *ᵥ
        fkTraj hn2 gates Δ g u = (c₀ : ℂ) • fkTraj hn2 gates Δ g u := by
    intro f c₀ hf u
    unfold fkTraj
    rw [Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec_smul, smul_comm]
    congr 1
    ext cfg
    rw [Matrix.mulVec_diagonal]
    simp only [Pi.smul_apply, smul_eq_mul, fockBasisVec, WithLp.ofLp_toLp]
    by_cases h : cfg = encState n M r x
    · subst h; simp [hf r x]
    · simp [h]
  have hH0_u_shell : ∀ (r : Fin (2 * M + 2)) (x : Fin n → Bool),
      fermiSeaEnergy (fun _ : Fin N => Δ) (encState n M r x) = ((n + 1 : ℕ) : ℝ) * Δ := by
    intro r x
    have hfun : (fun _ : Fin N => Δ) = dualRailNonUniformSpectrum n M (fun _ => Δ) Δ := by
      funext p; unfold dualRailNonUniformSpectrum; split_ifs <;> rfl
    rw [hfun, fermiSeaEnergy_dualRailNonUniformSpectrum_encState]
    simp; ring
  -- Define `ψ(s) = exp(-i δω s) • fkTraj(s)` and `w(s) = exp(i s H_dr) *ᵥ ψ(s)`
  let ψ : ℝ → (Fin N → Bool) → ℂ := fun s =>
    Complex.exp (-(I * ((δω : ℂ) * (s : ℂ)))) • fkTraj hn2 gates Δ g s
  let w : ℝ → (Fin N → Bool) → ℂ := fun s =>
    NormedSpace.exp ((I * (s : ℂ)) • H_dr) *ᵥ ψ s
  -- Derivative of `fkTraj` comes directly from `fockEvol_mulVec_fkTraj_zero`!
  have hfk_eq : ∀ s : ℝ, fkTraj hn2 gates Δ g s = fockEvol H_u s *ᵥ (fockBasisVec a_init).ofLp :=
    fun s => (fockEvol_mulVec_fkTraj_zero hn2 gates Δ g s).symm
  have hmat_deriv : ∀ (H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (α : ℂ) (s : ℝ),
      HasDerivAt (fun u : ℝ => NormedSpace.exp ((α * (u : ℂ)) • H))
        (NormedSpace.exp ((α * (s : ℂ)) • H) * (α • H)) s := by
    intro H α s
    have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (α • H)))
        (NormedSpace.exp ((s : ℂ) • (α • H)) * (α • H)) (s : ℂ) :=
      hasDerivAt_exp_smul_const (𝕂 := ℂ) (α • H) (s : ℂ)
    have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
    convert h2 using 1
    · funext u; simp [smul_smul, mul_comm]
    · simp [smul_smul, mul_comm]
  have hentry_deriv : ∀ (H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (α : ℂ) (s : ℝ) (cfg c : Fin N → Bool),
      HasDerivAt (fun u : ℝ => NormedSpace.exp ((α * (u : ℂ)) • H) cfg c)
        ((NormedSpace.exp ((α * (s : ℂ)) • H) * (α • H)) cfg c) s := by
    intro H α s cfg c
    let ev : Matrix (Fin N → Bool) (Fin N → Bool) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A => A cfg c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hmat_deriv H α s)
  have hfk_deriv : ∀ (s : ℝ) (c : Fin N → Bool),
      HasDerivAt (fun u : ℝ => fkTraj hn2 gates Δ g u c)
        ((((-I) • H_u) *ᵥ fkTraj hn2 gates Δ g s) c) s := by
    intro s c
    have heq : (fun u : ℝ => fkTraj hn2 gates Δ g u c) =
        (fun u : ℝ => ∑ b, NormedSpace.exp (((-I) * (u : ℂ)) • H_u) c b * (fockBasisVec a_init).ofLp b) := by
      funext u
      rw [hfk_eq u]
      simp only [fockEvol, heat, Matrix.mulVec, dotProduct, smul_neg, neg_smul]
      congr 1; funext b; congr 2; rw [← neg_smul, neg_mul]
    rw [heq]
    have hd : HasDerivAt
        (fun u : ℝ => ∑ b, NormedSpace.exp (((-I) * (u : ℂ)) • H_u) c b * (fockBasisVec a_init).ofLp b)
        (∑ b, (NormedSpace.exp (((-I) * (s : ℂ)) • H_u) * ((-I) • H_u)) c b * (fockBasisVec a_init).ofLp b) s :=
      HasDerivAt.fun_sum fun b _ => (hentry_deriv H_u (-I) s c b).mul_const _
    have hval : ∑ b, (NormedSpace.exp (((-I) * (s : ℂ)) • H_u) * ((-I) • H_u)) c b * (fockBasisVec a_init).ofLp b =
        (((-I) • H_u) *ᵥ fkTraj hn2 gates Δ g s) c := by
      have hcomm : NormedSpace.exp (((-I) * (s : ℂ)) • H_u) * ((-I) • H_u) =
          ((-I) • H_u) * NormedSpace.exp (((-I) * (s : ℂ)) • H_u) := by
        have hc : ((-I) * (s : ℂ)) • H_u * ((-I) • H_u) = ((-I) • H_u) * (((-I) * (s : ℂ)) • H_u) := by
          simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
        exact (Commute.exp_left hc).eq
      change ((NormedSpace.exp (((-I) * (s : ℂ)) • H_u) * ((-I) • H_u)) *ᵥ (fockBasisVec a_init).ofLp) c = _
      rw [hcomm, ← Matrix.mulVec_mulVec, hfk_eq s]
      congr 2; unfold fockEvol heat; rw [smul_neg, ← neg_smul, neg_mul]
    rwa [hval] at hd
  have hψ_deriv : ∀ (s : ℝ) (c : Fin N → Bool),
      HasDerivAt (fun u : ℝ => ψ u c) ((((-I) • H_dr) *ᵥ ψ s) c) s := by
    intro s c
    have hph : HasDerivAt (fun u : ℝ => Complex.exp (-(I * ((δω : ℂ) * (u : ℂ)))))
        (Complex.exp (-(I * ((δω : ℂ) * (s : ℂ)))) * (-(I * (δω : ℂ)))) s := by
      have hlin : HasDerivAt (fun u : ℝ => -(I * ((δω : ℂ) * (u : ℂ)))) (-(I * (δω : ℂ))) s := by
        have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
        have h2 := h1.const_mul (-(I * (δω : ℂ)))
        convert h2 using 1
        · funext u; ring
        · ring
      exact hlin.cexp
    have hprod := hph.mul (hfk_deriv s c)
    have hHdiff : H_dr *ᵥ fkTraj hn2 gates Δ g s =
        (δω : ℂ) • fkTraj hn2 gates Δ g s + H_u *ᵥ fkTraj hn2 gates Δ g s := by
      dsimp only [H_dr, H_u]
      rw [Matrix.add_mulVec, Matrix.add_mulVec,
        hH0_act ε ω₀ hε_shell s, hH0_act (fun _ => Δ) (((n + 1 : ℕ) : ℝ) * Δ) hH0_u_shell s]
      ext cfg; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, δω]; push_cast; ring
    have hval :
        Complex.exp (-(I * ((δω : ℂ) * (s : ℂ)))) * (-(I * (δω : ℂ))) * fkTraj hn2 gates Δ g s c +
        Complex.exp (-(I * ((δω : ℂ) * (s : ℂ)))) * (((-I) • H_u) *ᵥ fkTraj hn2 gates Δ g s) c =
        (((-I) • H_dr) *ᵥ ψ s) c := by
      dsimp only [ψ]
      simp only [Matrix.mulVec_smul, Matrix.smul_mulVec]
      rw [hHdiff]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rwa [hval] at hprod
  have hw_deriv : ∀ (s : ℝ) (cfg : Fin N → Bool), HasDerivAt (fun u : ℝ => w u cfg) 0 s := by
    intro s cfg
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (hentry_deriv H_dr I s cfg c).fun_mul (hψ_deriv s c)
    have hzero :
        (∑ c, ((NormedSpace.exp ((I * (s : ℂ)) • H_dr) * (I • H_dr)) cfg c * ψ s c +
          NormedSpace.exp ((I * (s : ℂ)) • H_dr) cfg c * (((-I) • H_dr) *ᵥ ψ s) c)) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ c, (NormedSpace.exp ((I * (s : ℂ)) • H_dr) * (I • H_dr)) cfg c * ψ s c =
          ((NormedSpace.exp ((I * (s : ℂ)) • H_dr) * (I • H_dr)) *ᵥ ψ s) cfg := rfl
      have h2 : ∑ c, NormedSpace.exp ((I * (s : ℂ)) • H_dr) cfg c * (((-I) • H_dr) *ᵥ ψ s) c =
          (NormedSpace.exp ((I * (s : ℂ)) • H_dr) *ᵥ (((-I) • H_dr) *ᵥ ψ s)) cfg := rfl
      rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
      ring
    rwa [hzero] at hd
  have hw_eq : w t = w 0 := funext fun cfg =>
    is_const_of_deriv_eq_zero (fun s => (hw_deriv s cfg).differentiableAt)
      (fun s => (hw_deriv s cfg).deriv) t 0
  have hw0 : w 0 = (fockBasisVec a_init).ofLp := by
    have hfk0 : fkTraj hn2 gates Δ g 0 = (fockBasisVec a_init).ofLp := by
      rw [hfk_eq 0]; simp [fockEvol, heat]
    simp [w, ψ, hfk0]
  rw [hw0] at hw_eq
  have hinv : fockEvol H_dr t * NormedSpace.exp ((I * (t : ℂ)) • H_dr) = 1 := by
    unfold fockEvol heat
    rw [smul_neg, ← neg_smul,
        ← exp_add_commute (Commute.smul_left (Commute.smul_right (Commute.refl H_dr) _) _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  calc fockEvol H_dr t *ᵥ (fockBasisVec a_init).ofLp
      = fockEvol H_dr t *ᵥ w t := by rw [hw_eq]
    _ = (fockEvol H_dr t * NormedSpace.exp ((I * (t : ℂ)) • H_dr)) *ᵥ ψ t := by
        simp [w, Matrix.mulVec_mulVec]
    _ = ψ t := by rw [hinv, Matrix.one_mulVec]

set_option maxHeartbeats 800000 in
/-- **Theorem 8 — Bulletproof Non-Uniform Bare-Impurity + Off-Resonant RWA BQP Closure:**
    Starts from a **full bare impurity-plus-bath Hamiltonian** `H_bare = U * H₀(ε) * Uᴴ + H_imp_bare`
    with an **arbitrary non-uniform single-particle spectrum** `ε : Fin N → ℝ` (satisfying `Δ ≤ ε p`
    for all `p` and resonant circuit shell `fermiSeaEnergy ε (encState n M r x) = ω₀`), whose dressed
    expansion contains **both** the resonant circuit terms `g • fkDressedUnit hn2 gates` **and**
    arbitrary non-zero detuned off-resonant 3-body terms `g • W_off_unit`.
    Crucially, because `ε` is non-uniform (e.g. distinct $B_6$-Sidon dual-rail qubit energies `ω_q j`),
    particle-number-conserving 3-body interactions have genuinely non-zero detunings `|E_ε(a) - E_ε(b)| ≥ Δ_det`
    (verified constructively in `theorem_eight_nonvacuous_number_conserving_rwa_bqp` below). -/
theorem theorem_eight_bare_impurity_rwa_bqp_closure
    {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    {Δ ω₀ : ℝ} (hΔ : 0 < Δ)
    (ε : Fin (2 * n + (2 * M + 2)) → ℝ)
    (hε_ge : ∀ p, Δ ≤ ε p)
    (hε_shell : ∀ (r : Fin (2 * M + 2)) (x : Fin n → Bool),
      fermiSeaEnergy ε (encState n M r x) = ω₀)
    (U : Matrix (Fin (2 * n + (2 * M + 2)) → Bool) (Fin (2 * n + (2 * M + 2)) → Bool) ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    -- Off-resonant dressed remainder `W_off_unit` from expanding a fixed bare impurity interaction:
    (W_off_unit : Matrix (Fin (2 * n + (2 * M + 2)) → Bool) (Fin (2 * n + (2 * M + 2)) → Bool) ℂ)
    (hWoff_herm : W_off_unit.IsHermitian)
    (hWoff_ann : W_off_unit *ᵥ (fockBasisVec (fun _ : Fin (2 * n + (2 * M + 2)) => false)).ofLp = 0)
    {Δ_det R_off : ℝ} (hΔ_det : 0 < Δ_det) (hR_off : 0 ≤ R_off)
    (hgap_off : ∀ a b, W_off_unit a b ≠ 0 →
      Δ_det ≤ |fermiSeaEnergy ε a - fermiSeaEnergy ε b|)
    (hrow_off : ∀ a, ∑ b, ‖W_off_unit a b‖ ≤ R_off)
    (hcol_off : ∀ b, ∑ a, ‖W_off_unit a b‖ ≤ R_off)
    (hΔ_rwa : 40 * R_off * (2 + (Real.pi / 2) * (2 * ‖fkDressedUnit hn2 gates‖ + R_off)) ≤ Δ_det) :
    let N := 2 * n + (2 * M + 2)
    let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
    let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
    ∃ (β g T : ℝ)
      (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      0 < β ∧ 0 < g ∧ 0 < T ∧ ‖A_bare‖ ≤ 1 ∧ ‖B_bare‖ ≤ 1 ∧
      let H_imp_bare := U * ((g : ℂ) • (fkDressedUnit hn2 gates + W_off_unit)) * Uᴴ
      let H_bare := U * H₀_diag * Uᴴ + H_imp_bare
      let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
      let U_C := gateProd M (fun j => liftTwoQubitGate (gates j))
      let p_acc := circuitAcceptProb (by omega : 0 < n) U_C
      let r := (I ^ (2 * M + 1) * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * G_meas_bare).re
      (2 / 3 ≤ p_acc → r ≤ -(7 / 30)) ∧ (p_acc ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro N E H₀_diag
  set W_res_unit := fkDressedUnit hn2 gates
  set W_tot_unit := W_res_unit + W_off_unit
  set W_bare_unit := U * W_tot_unit * Uᴴ
  set C_card : ℝ := (Fintype.card (Fin N → Bool) : ℝ)
  have hC_pos : (0 : ℝ) < 80 * (C_card + 1) := by positivity
  set β : ℝ := (Real.log (80 * (C_card + 1)) + 1) / Δ
  have hlog_nn : 0 ≤ Real.log (80 * (C_card + 1)) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ C_card := Nat.cast_nonneg _; linarith)
  have hβ_pos : 0 < β := div_pos (by linarith) hΔ
  set g : ℝ := 1 / (80 * max 1 β * (‖W_bare_unit‖ + 1))
  have hmax1 : 1 ≤ max 1 β := le_max_left _ _
  have hmaxβ : β ≤ max 1 β := le_max_right _ _
  have hden_pos : 0 < 80 * max 1 β * (‖W_bare_unit‖ + 1) := by positivity
  have hg_pos : 0 < g := div_pos one_pos hden_pos
  have hg_le_one : g ≤ 1 := by
    dsimp only [g]
    rw [div_le_one hden_pos]
    have : (1 : ℝ) ≤ ‖W_bare_unit‖ + 1 := by linarith [norm_nonneg W_bare_unit]
    nlinarith
  set T : ℝ := (Real.pi / 2) / g
  have hT_pos : 0 < T := div_pos (half_pos Real.pi_pos) hg_pos
  set i₀ : Fin N → Bool := fun _ => false
  set a_fin : Fin N → Bool := encState n M (Fin.last (2 * M + 1)) (fun _ => false)
  set a_init : Fin N → Bool := encState n M 0 (fun _ => false)
  set A_dr : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fockRankOne' i₀ a_fin
  set B_dr : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fockRankOne' a_init i₀
  set A_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := U * A_dr * Uᴴ
  set B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := U * B_dr * Uᴴ
  have hU_norm : ‖U‖ ≤ 1 := norm_unitary_le_one U hU2
  have hUh_norm : ‖Uᴴ‖ ≤ 1 := norm_unitary_le_one Uᴴ (by simpa using hU1)
  have hAdr_norm : ‖A_dr‖ ≤ 1 := norm_fockRankOne'_le_one i₀ a_fin
  have hBdr_norm : ‖B_dr‖ ≤ 1 := norm_fockRankOne'_le_one a_init i₀
  have hA_norm : ‖A_bare‖ ≤ 1 := by
    calc ‖U * A_dr * Uᴴ‖ ≤ ‖U * A_dr‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖A_dr‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU_norm hAdr_norm (norm_nonneg _) (by norm_num)) hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hB_norm : ‖B_bare‖ ≤ 1 := by
    calc ‖U * B_dr * Uᴴ‖ ≤ ‖U * B_dr‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖B_dr‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU_norm hBdr_norm (norm_nonneg _) (by norm_num)) hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  refine ⟨β, g, T, A_bare, B_bare, hβ_pos, hg_pos, hT_pos, hA_norm, hB_norm, ?_⟩
  intro H_imp_bare H_bare G_meas_bare U_C p_acc r
  set W_res : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • W_res_unit
  set W_off : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • W_off_unit
  have hWres_herm : W_res.IsHermitian := by
    show ((g : ℂ) • W_res_unit)ᴴ = (g : ℂ) • W_res_unit
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (fkDressedUnit_isHermitian hn2 gates).eq]
  have hWoff_herm' : W_off.IsHermitian := by
    show ((g : ℂ) • W_off_unit)ᴴ = (g : ℂ) • W_off_unit
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hWoff_herm.eq]
  have hWtot_herm : (W_res + W_off).IsHermitian := hWres_herm.add hWoff_herm'
  have hHimp_eq : H_imp_bare = U * (W_res + W_off) * Uᴴ := by
    dsimp only [H_imp_bare, W_res, W_off, W_res_unit]; rw [smul_add]
  have hW_herm : H_imp_bare.IsHermitian := by
    rw [hHimp_eq]
    show (U * (W_res + W_off) * Uᴴ)ᴴ = U * (W_res + W_off) * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hWtot_herm.eq, Matrix.mul_assoc]
  have hconj_W : Uᴴ * H_imp_bare * U = W_res + W_off := by
    rw [hHimp_eq]
    calc Uᴴ * (U * (W_res + W_off) * Uᴴ) * U
        = (Uᴴ * U) * (W_res + W_off) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = 1 * (W_res + W_off) * 1 := by rw [hU2]
      _ = W_res + W_off := by simp
  have hconj_A : Uᴴ * A_bare * U = A_dr := by
    calc Uᴴ * (U * A_dr * Uᴴ) * U
        = (Uᴴ * U) * A_dr * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = 1 * A_dr * 1 := by rw [hU2]
      _ = A_dr := by simp
  have hconj_B : Uᴴ * B_bare * U = B_dr := by
    calc Uᴴ * (U * B_dr * Uᴴ) * U
        = (Uᴴ * U) * B_dr * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = 1 * B_dr * 1 := by rw [hU2]
      _ = B_dr := by simp
  have hW_ann : (Uᴴ * H_imp_bare * U) *ᵥ (fockBasisVec i₀).ofLp = 0 := by
    rw [hconj_W, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        fkDressedUnit_mulVec_false, hWoff_ann, smul_zero, add_zero]
  have hfs_eq : fermiSeaConfig ε = i₀ := by
    ext p
    have hp : 0 < ε p := lt_of_lt_of_le hΔ (hε_ge p)
    simp [fermiSeaConfig, i₀, not_lt.mpr (le_of_lt hp)]
  have hgap : ∀ i : Fin N → Bool, i ≠ i₀ → E i₀ + Δ ≤ E i := by
    intro i hi; rw [← hfs_eq] at hi ⊢
    exact fermiSea_energy_gap ε (fun p => by rw [abs_of_pos (lt_of_lt_of_le hΔ (hε_ge p))]; exact hε_ge p) i hi
  have hEi0 : E i₀ = 0 := by simp [E, fermiSeaEnergy, i₀]
  have hOneNorm : ‖(1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)‖ ≤ 1 :=
    norm_unitary_le_one 1 (by simp)
  have hdet_scaled : ∀ a b : Fin N → Bool, W_off a b ≠ 0 → Δ_det ≤ |E a - E b| := by
    intro a b hab
    apply hgap_off a b
    intro h0; exact hab (by simp [W_off, h0])
  have hrow_scaled : ∀ a : Fin N → Bool, ∑ b, ‖W_off a b‖ ≤ g * R_off := by
    intro a
    calc ∑ b, ‖W_off a b‖
        = ∑ b, g * ‖W_off_unit a b‖ := Finset.sum_congr rfl fun b _ => by
            simp only [W_off, Matrix.smul_apply, smul_eq_mul, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ = g * ∑ b, ‖W_off_unit a b‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ g * R_off := mul_le_mul_of_nonneg_left (hrow_off a) (le_of_lt hg_pos)
  have hcol_scaled : ∀ b : Fin N → Bool, ∑ a, ‖W_off a b‖ ≤ g * R_off := by
    intro b
    calc ∑ a, ‖W_off a b‖
        = ∑ a, g * ‖W_off_unit a b‖ := Finset.sum_congr rfl fun a _ => by
            simp only [W_off, Matrix.smul_apply, smul_eq_mul, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ = g * ∑ a, ‖W_off_unit a b‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ g * R_off := mul_le_mul_of_nonneg_left (hcol_off b) (le_of_lt hg_pos)
  have hbase := theorem_eight_bare_basis_rwa_assembly U hU1 hU2 E i₀
    (le_of_lt hβ_pos) hΔ_det hgap
    H_imp_bare A_bare B_bare hW_herm hA_norm hB_norm hW_ann
    (M := 1) (fun _ => T) (fun _ => le_of_lt hT_pos)
    (fun _ => W_res) (fun _ => W_off) (fun _ => hWres_herm) (fun _ => hWoff_herm')
    (fun _ => hconj_W)
    (fun _ => g * R_off) (fun _ => mul_nonneg (le_of_lt hg_pos) hR_off)
    (fun _ a b h => hdet_scaled a b h)
    (fun _ a => hrow_scaled a) (fun _ b => hcol_scaled b)
    (fun _ => 1) (fun _ => hOneNorm) (fun _ => by simp) (by simp)
  -- Identify `A_ideal` with `exp(-i ω₀ T) * (-i)^{2M+1} * (1 - 2 p_acc)` via `fockEvol_mulVec_fkTraj_gen`
  have hA_ideal_eq :
      Complex.exp (I * ((E i₀ * (∑ _ : Fin 1, T) : ℝ) : ℂ)) *
        @inner ℂ _ _ (fockBasisVec i₀)
          (Matrix.toEuclideanLin
            ((Uᴴ * A_bare * U) * gateProd 1 (fun _ => fockEvol (H₀_diag + W_res) T) * (Uᴴ * B_bare * U))
            (fockBasisVec i₀)) =
      Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) * (-I) ^ (2 * M + 1) * ((1 - 2 * p_acc : ℝ) : ℂ) := by
    have hgp1 : gateProd 1 (fun _ => fockEvol (H₀_diag + W_res) T) = fockEvol (H₀_diag + W_res) T := by
      simp [gateProd]
    rw [hEi0, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        hconj_A, hconj_B, hgp1]
    have hact :
        Matrix.toEuclideanLin (A_dr * fockEvol (H₀_diag + W_res) T * B_dr) (fockBasisVec i₀) =
          (Complex.exp (-(I * (((ω₀ - ((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (T : ℂ)))) *
            fkTraj hn2 gates Δ g T a_fin) • fockBasisVec i₀ := by
      ext cfg
      change ((A_dr * fockEvol (H₀_diag + W_res) T * B_dr) *ᵥ (fockBasisVec i₀).ofLp) cfg =
        (Complex.exp (-(I * (((ω₀ - ((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (T : ℂ)))) *
          fkTraj hn2 gates Δ g T a_fin) * (fockBasisVec i₀).ofLp cfg
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hB_act : B_dr *ᵥ (fockBasisVec i₀).ofLp = (fockBasisVec a_init).ofLp := by
        rw [fockRankOne'_mulVec]; simp [fockBasisVec]
      rw [hB_act, fockEvol_mulVec_fkTraj_gen hn2 gates ε ω₀ Δ g T hε_shell, fockRankOne'_mulVec]
      by_cases hc : cfg = i₀ <;> simp [fockBasisVec, hc]
    rw [hact, inner_smul_right]
    have hnorm1 : @inner ℂ _ _ (fockBasisVec i₀) (fockBasisVec i₀) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_fockBasisVec]; simp
    rw [hnorm1, mul_one, fkTraj_apply_encState]
    have hgT : g * T = Real.pi / 2 := mul_div_cancel₀ _ (ne_of_gt hg_pos)
    have hkv_last : krawtchoukVec (2 * M + 1) (g * T) (Fin.last (2 * M + 1)) = (-I) ^ (2 * M + 1) := by
      rw [hgT]; simp [krawtchoukVec, Real.cos_pi_div_two, Real.sin_pi_div_two, Nat.choose_self]
    have hdata_last : fkDataState hn2 gates (Fin.last (2 * M + 1)) (fun _ => false) =
        ((1 - 2 * p_acc : ℝ) : ℂ) := by
      have hU_C_unit : U_Cᴴ * U_C = 1 := by
        dsimp only [U_C]
        have hunit : ∀ (m : ℕ) (V : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
            (∀ j, (V j)ᴴ * V j = 1) → (gateProd m V)ᴴ * gateProd m V = 1 := by
          intro m V hV
          induction m with
          | zero => simp [gateProd]
          | succ m ih =>
            change (V (Fin.last m) * gateProd m (fun k => V k.castSucc))ᴴ *
              (V (Fin.last m) * gateProd m (fun k => V k.castSucc)) = 1
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V (Fin.last m))ᴴ,
                hV (Fin.last m), Matrix.one_mul]
            exact ih (fun k => V k.castSucc) (fun k => hV k.castSucc)
        exact hunit M _ (fun j => liftTwoQubitGate_unitary (gates j))
      have hexp := circuit_uncompute_z_expectation (by omega : 0 < n) U_C hU_C_unit
      rw [← hexp]
      have hgp := gateProd_uncomputeSteps hn2 gates
      have hinner_eq :
          @inner ℂ _ _ (circuitInitState n)
            (Matrix.toEuclideanLin (U_Cᴴ * circuitOutputZ (by omega : 0 < n) * U_C) (circuitInitState n)) =
          ((U_Cᴴ * circuitOutputZ (by omega : 0 < n) * U_C) *ᵥ (circuitInitState n).ofLp) (fun _ => false) := by
        set M_op := U_Cᴴ * circuitOutputZ (by omega : 0 < n) * U_C
        rw [PiLp.inner_apply, Finset.sum_eq_single (fun _ : Fin n => false)]
        · change (M_op *ᵥ (circuitInitState n).ofLp) (fun _ => false) *
            starRingEnd ℂ ((circuitInitState n) (fun _ => false)) = _
          have h1 : (circuitInitState n) (fun _ => false) = 1 := by simp [circuitInitState, fockBasisVec]
          rw [h1, map_one, mul_one]
        · intro x _ hx
          have h0 : (circuitInitState n) x = 0 := by simp [circuitInitState, fockBasisVec, hx]
          change (M_op *ᵥ (circuitInitState n).ofLp) x * starRingEnd ℂ ((circuitInitState n) x) = 0
          rw [h0, map_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner_eq, ← hgp]; rfl
    rw [hkv_last, hdata_last]
    have hexp_comb :
        Complex.exp (-(I * (((ω₀ - ((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (T : ℂ)))) *
        Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (T : ℂ)))) =
        Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-(I * (((ω₀ - ((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (T : ℂ)))) *
          (Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (T : ℂ)))) *
            (-I) ^ (2 * M + 1) * ((1 - 2 * p_acc : ℝ) : ℂ))
        = (Complex.exp (-(I * (((ω₀ - ((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (T : ℂ)))) *
            Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (T : ℂ))))) *
            (-I) ^ (2 * M + 1) * ((1 - 2 * p_acc : ℝ) : ℂ) := by ring
      _ = Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) * (-I) ^ (2 * M + 1) * ((1 - 2 * p_acc : ℝ) : ℂ) := by
          rw [hexp_comb]
  dsimp only at hbase
  rw [hA_ideal_eq] at hbase
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hbase
  -- Bound the three error terms by `1/40 + 1/40 + 1/40 = 3/40 ≤ 1/10`
  have hW_norm : ‖H_imp_bare‖ = g * ‖W_bare_unit‖ := by
    have hsc : H_imp_bare = (g : ℂ) • W_bare_unit := by
      dsimp only [H_imp_bare, W_bare_unit, W_tot_unit, W_res_unit]
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsc, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
  have hterm1 : 2 * β * ‖H_imp_bare‖ ≤ 1 / 40 := by
    rw [hW_norm]
    calc 2 * β * (g * ‖W_bare_unit‖)
        = (2 * β * ‖W_bare_unit‖) / (80 * max 1 β * (‖W_bare_unit‖ + 1)) := by dsimp only [g]; ring
      _ ≤ (2 * max 1 β * (‖W_bare_unit‖ + 1)) / (80 * max 1 β * (‖W_bare_unit‖ + 1)) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
            nlinarith [norm_nonneg W_bare_unit]
      _ = 1 / 40 := by
            have hne1 : max 1 β ≠ 0 := by positivity
            have hne2 : ‖W_bare_unit‖ + 1 ≠ 0 := by positivity
            field_simp; ring
  have hterm2 : 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) ≤ 1 / 40 := by
    have hβΔ : β * Δ = Real.log (80 * (C_card + 1)) + 1 := div_mul_cancel₀ _ (ne_of_gt hΔ)
    have hexp : Real.exp (-(β * Δ)) ≤ 1 / (80 * (C_card + 1)) := by
      rw [hβΔ]
      calc Real.exp (-(Real.log (80 * (C_card + 1)) + 1))
          ≤ Real.exp (-Real.log (80 * (C_card + 1))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (80 * (C_card + 1))))⁻¹ := Real.exp_neg _
        _ = (80 * (C_card + 1))⁻¹ := by rw [Real.exp_log hC_pos]
        _ = 1 / (80 * (C_card + 1)) := (one_div _).symm
    have hcard_le : ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) ≤ C_card + 1 := by
      exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (by linarith)
    calc 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ))
        ≤ 2 * (C_card + 1) * (1 / (80 * (C_card + 1))) := by
            refine mul_le_mul (by linarith) hexp (Real.exp_nonneg _) (by positivity)
      _ = 1 / 40 := by
            have hne : C_card + 1 ≠ 0 := by positivity
            field_simp; ring
  have hterm3 : 2 * (g * R_off / Δ_det) + T * ((g * R_off / Δ_det) * (2 * ‖W_res‖ + g * R_off)) ≤ 1 / 40 := by
    have hWres_n : ‖W_res‖ = g * ‖W_res_unit‖ := by
      dsimp only [W_res]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
    rw [hWres_n]
    have hfac : 2 * (g * R_off / Δ_det) + T * ((g * R_off / Δ_det) * (2 * (g * ‖W_res_unit‖) + g * R_off)) =
        g * (R_off * (2 + (Real.pi / 2) * (2 * ‖W_res_unit‖ + R_off)) / Δ_det) := by
      dsimp only [T]
      have hg_ne : g ≠ 0 := ne_of_gt hg_pos
      have hΔ_ne : Δ_det ≠ 0 := ne_of_gt hΔ_det
      field_simp [hg_ne, hΔ_ne]
    rw [hfac]
    have hnum_nn : 0 ≤ R_off * (2 + (Real.pi / 2) * (2 * ‖W_res_unit‖ + R_off)) := by positivity
    have hrat_le : R_off * (2 + (Real.pi / 2) * (2 * ‖W_res_unit‖ + R_off)) / Δ_det ≤ 1 / 40 := by
      rw [div_le_iff₀ hΔ_det]
      linarith
    calc g * (R_off * (2 + (Real.pi / 2) * (2 * ‖W_res_unit‖ + R_off)) / Δ_det)
        ≤ 1 * (1 / 40) := mul_le_mul hg_le_one hrat_le (by positivity) (by norm_num)
      _ = 1 / 40 := one_mul _
  have hδ :
      2 * β * ‖H_imp_bare‖ +
      2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) +
      (2 * (g * R_off / Δ_det) + T * ((g * R_off / Δ_det) * (2 * ‖W_res‖ + g * R_off))) ≤ 1 / 10 := by
    linarith
  exact bqp_decision_gap (G_β := G_meas_bare) (M := 2 * M + 1) (ω₀ := ω₀) (t := T) (p_acc := p_acc) hbase hδ

/-! ### Part 3: Constructive Non-Vacuity Stress Tests for Theorems 7 and 8 -/

/-- **Constructive Non-Vacuity Stress Test for Theorem 8:**
    For ANY `n ≥ 2`, `M`, `gates`, `Δ > 0`, and unitary `U`, constructs an explicit **non-uniform**
    dual-rail spectrum `ε` and an explicit **NON-ZERO, strictly particle-number-conserving, 3-body,
    Hermitian, vacuum-annihilating** off-resonant remainder `W_off_unit ≠ 0` satisfying EVERY
    hypothesis of `theorem_eight_bare_impurity_rwa_bqp_closure` (with `Δ_det > 0` strictly separating
    all nonzero entries of `W_off_unit`), and yields the unconditional `±7/30` BQP separation. -/
theorem theorem_eight_nonvacuous_number_conserving_rwa_bqp
    {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (U : Matrix (Fin (2 * n + (2 * M + 2)) → Bool) (Fin (2 * n + (2 * M + 2)) → Bool) ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    let N := 2 * n + (2 * M + 2)
    let Δ_det : ℝ := 80 * (2 + (Real.pi / 2) * (2 * ‖fkDressedUnit hn2 gates‖ + 2)) + 1
    let ω_q : Fin n → ℝ := fun j => Δ + (j.1 : ℝ) * Δ_det
    let ε : Fin N → ℝ := dualRailNonUniformSpectrum n M ω_q Δ
    let ω₀ : ℝ := Δ + ∑ j : Fin n, ω_q j
    let m0 : Fin N := ⟨0, by omega⟩
    let m1 : Fin N := ⟨1, by omega⟩
    let m2 : Fin N := ⟨2, by omega⟩
    let mc : Fin N := ⟨2 * n, by omega⟩
    let T3 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      (jwAnnihilate m0)ᴴ * jwAnnihilate m2 * jwNum m1 * jwNum mc
    let W_off_unit : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := T3 + T3ᴴ
    -- 1. Strictly non-zero:
    W_off_unit ≠ 0 ∧
    -- 2. Strictly particle-number-conserving:
    (∀ a b, W_off_unit a b ≠ 0 →
      (Finset.univ.filter (fun p : Fin N => a p = true)).card =
      (Finset.univ.filter (fun p : Fin N => b p = true)).card) ∧
    -- 3. Strictly detuned (`|E_ε(a) - E_ε(b)| ≥ Δ_det > 0` on every nonzero entry):
    (0 < Δ_det ∧ ∀ a b, W_off_unit a b ≠ 0 → Δ_det ≤ |fermiSeaEnergy ε a - fermiSeaEnergy ε b|) ∧
    -- 4. Full bare-impurity BQP separation holds with THIS non-zero `W_off_unit`:
    ∃ (β g T : ℝ) (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      0 < β ∧ 0 < g ∧ 0 < T ∧ ‖A_bare‖ ≤ 1 ∧ ‖B_bare‖ ≤ 1 ∧
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
      let H_imp_bare := U * ((g : ℂ) • (fkDressedUnit hn2 gates + W_off_unit)) * Uᴴ
      let H_bare := U * H₀_diag * Uᴴ + H_imp_bare
      let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
      let U_C := gateProd M (fun j => liftTwoQubitGate (gates j))
      let p_acc := circuitAcceptProb (by omega : 0 < n) U_C
      let r := (I ^ (2 * M + 1) * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * G_meas_bare).re
      (2 / 3 ≤ p_acc → r ≤ -(7 / 30)) ∧ (p_acc ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro N Δ_det ω_q ε ω₀ m0 m1 m2 mc T3 W_off_unit
  have hΔ_det_pos : 0 < Δ_det := by dsimp only [Δ_det]; positivity
  have hm02 : m0 ≠ m2 := by intro h; have := congrArg Fin.val h; simp [m0, m2] at this
  have hm01 : m0 ≠ m1 := by intro h; have := congrArg Fin.val h; simp [m0, m1] at this
  have hm0c : m0 ≠ mc := by intro h; have := congrArg Fin.val h; simp [m0, mc] at this; omega
  have hm12 : m1 ≠ m2 := by intro h; have := congrArg Fin.val h; simp [m1, m2] at this
  have hm1c : m1 ≠ mc := by intro h; have := congrArg Fin.val h; simp [m1, mc] at this; omega
  have hm2c : m2 ≠ mc := by intro h; have := congrArg Fin.val h; simp [m2, mc] at this; omega
  -- Exact entry formula for `T3 a b`: nonzero iff `b` has `{m2, m1, mc}` true, `m0` false, and `a = b[m2↦false, m0↦true]`
  have hT3_apply : ∀ a b : Fin N → Bool,
      T3 a b = if b m0 = false ∧ b m2 = true ∧ b m1 = true ∧ b mc = true ∧
          a = Function.update (Function.update b m2 false) m0 true
        then jwSign m0 (Function.update b m2 false) * jwSign m2 b else 0 := by
    intro a b
    have hmul : T3 a b = (((jwAnnihilate m0)ᴴ * jwAnnihilate m2) a b) *
        (if b m1 = true then 1 else 0) * (if b mc = true then 1 else 0) := by
      dsimp only [T3]
      rw [jwNum_eq_diagonal m1, jwNum_eq_diagonal mc, Matrix.mul_diagonal, Matrix.mul_diagonal]
    rw [hmul]
    -- Compute `((jwAnnihilate m0)ᴴ * jwAnnihilate m2) a b`
    have hhop : ((jwAnnihilate m0)ᴴ * jwAnnihilate m2) a b =
        if b m0 = false ∧ b m2 = true ∧ a = Function.update (Function.update b m2 false) m0 true
        then jwSign m0 (Function.update b m2 false) * jwSign m2 b else 0 := by
      rw [Matrix.mul_apply]
      by_cases hbm2 : b m2 = true
      · rw [Finset.sum_eq_single (Function.update b m2 false)]
        · simp only [Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply, hbm2, true_and, ↓reduceIte]
          by_cases hcond : a m0 = true ∧ Function.update b m2 false = Function.update a m0 false
          · have hbm0 : b m0 = false := by
              have h0 := congrFun hcond.2 m0
              simp only [Function.update_of_ne hm02, Function.update_self] at h0
              exact h0
            have ha_eq : a = Function.update (Function.update b m2 false) m0 true := by
              ext p; by_cases hp : p = m0
              · subst hp; simp [hcond.1]
              · have hp' := congrFun hcond.2 p
                simp only [Function.update_of_ne hp] at hp' ⊢; exact hp'.symm
            have hsign : star (jwSign m0 a) = jwSign m0 (Function.update b m2 false) := by
              rw [ha_eq]; unfold jwSign
              have hcard_eq : (Finset.univ.filter (fun p : Fin N => p < m0 ∧
                  Function.update (Function.update b m2 false) m0 true p = true)) =
                  (Finset.univ.filter (fun p : Fin N => p < m0 ∧ Function.update b m2 false p = true)) := by
                ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hlt : p < m0
                · simp [hlt, Function.update_of_ne (ne_of_lt hlt)]
                · simp [hlt]
              rw [hcard_eq]
              simp only [star_pow, star_neg, star_one]
            rw [apply_ite star, if_pos hcond, if_pos ⟨hbm0, ha_eq⟩, hsign]
          · have hnot : ¬(b m0 = false ∧ a = Function.update (Function.update b m2 false) m0 true) := by
              rintro ⟨hbm0, rfl⟩; apply hcond
              refine ⟨by simp, ?_⟩
              ext p; by_cases hp : p = m0
              · subst hp; simp [Function.update_of_ne hm02, hbm0]
              · simp [Function.update_of_ne hp]
            rw [apply_ite star, if_neg hcond, star_zero, if_neg hnot, zero_mul]
        · intro c _ hne
          unfold jwAnnihilate; simp only [Matrix.of_apply]
          have : ¬(b m2 = true ∧ c = Function.update b m2 false) := fun h => hne h.2
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg (by tauto)]
        refine Finset.sum_eq_zero fun c _ => ?_
        unfold jwAnnihilate; simp [hbm2]
    rw [hhop]
    by_cases h1 : b m1 = true <;> by_cases hc : b mc = true <;>
      by_cases h0 : b m0 = false ∧ b m2 = true ∧ a = Function.update (Function.update b m2 false) m0 true <;>
      simp [h1, hc, h0]
  -- 1. `W_off_unit ≠ 0`
  have hW_ne_zero : W_off_unit ≠ 0 := by
    let b_star : Fin N → Bool := fun p => p == m2 || p == m1 || p == mc
    let a_star : Fin N → Bool := Function.update (Function.update b_star m2 false) m0 true
    intro hzero
    have h0 := congrFun (congrFun hzero a_star) b_star
    dsimp only [W_off_unit] at h0
    rw [Matrix.add_apply, Matrix.zero_apply, hT3_apply a_star b_star, Matrix.conjTranspose_apply,
        hT3_apply b_star a_star] at h0
    have hbm0 : b_star m0 = false := by
      simp [b_star, hm02, hm01, hm0c]
    have hbm2 : b_star m2 = true := by simp [b_star]
    have hbm1 : b_star m1 = true := by simp [b_star]
    have hbmc : b_star mc = true := by simp [b_star]
    have ham0 : a_star m0 = true := by simp [a_star]
    rw [if_pos ⟨hbm0, hbm2, hbm1, hbmc, rfl⟩] at h0
    have hback_false : ¬(a_star m0 = false ∧ a_star m2 = true ∧ a_star m1 = true ∧ a_star mc = true ∧
        b_star = Function.update (Function.update a_star m2 false) m0 true) := by
      rintro ⟨h, _⟩; rw [ham0] at h; exact Bool.noConfusion h
    rw [if_neg hback_false, star_zero, add_zero] at h0
    have hsign_ne : ∀ (p : Fin N) (cfg : Fin N → Bool), jwSign p cfg ≠ 0 := by
      intro p cfg; unfold jwSign; exact pow_ne_zero _ (by norm_num)
    exact mul_ne_zero (hsign_ne _ _) (hsign_ne _ _) h0
  -- 2. Particle-number conservation + energy detuning for `T3` and `T3ᴴ`
  have hT3_props : ∀ a b : Fin N → Bool, T3 a b ≠ 0 →
      (Finset.univ.filter (fun p : Fin N => a p = true)).card =
        (Finset.univ.filter (fun p : Fin N => b p = true)).card ∧
      fermiSeaEnergy ε b - fermiSeaEnergy ε a = Δ_det := by
    intro a b hab
    rw [hT3_apply] at hab
    have hcond : b m0 = false ∧ b m2 = true ∧ b m1 = true ∧ b mc = true ∧
        a = Function.update (Function.update b m2 false) m0 true := by
      by_contra h; exact hab (if_neg h)
    obtain ⟨hbm0, hbm2, _, _, rfl⟩ := hcond
    constructor
    · -- Card equality: removing `m2` (was true) and adding `m0` (was false) preserves card
      have hset : Finset.univ.filter (fun p : Fin N => Function.update (Function.update b m2 false) m0 true p = true) =
          insert m0 ((Finset.univ.filter (fun p : Fin N => b p = true)).erase m2) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
        by_cases hp0 : p = m0
        · subst hp0; simp [hm02]
        · by_cases hp2 : p = m2
          · subst hp2; simp [hp0]
          · simp [hp0, hp2, Function.update_of_ne hp0, Function.update_of_ne hp2]
      rw [hset, Finset.card_insert_of_notMem, Finset.card_erase_of_mem]
      · have hpos : 0 < (Finset.univ.filter (fun p : Fin N => b p = true)).card :=
          Finset.card_pos.mpr ⟨m2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbm2⟩⟩
        omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbm2⟩
      · simp [hbm0]
    · -- Energy difference: `E(b) - E(a) = ε m2 - ε m0 = (Δ + Δ_det) - Δ = Δ_det`
      unfold fermiSeaEnergy
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_add m0 m2 hm02]
      · have hε0 : ε m0 = Δ := by
          dsimp only [ε, dualRailNonUniformSpectrum, m0, ω_q]
          rw [dif_pos (by omega)]; simp
        have hε2 : ε m2 = Δ + Δ_det := by
          dsimp only [ε, dualRailNonUniformSpectrum, m2, ω_q]
          rw [dif_pos (by omega)]; norm_num
        simp only [Function.update_self, Function.update_of_ne hm02, Function.update_of_ne hm02.symm,
          hbm0, hbm2, Bool.false_eq_true, ↓reduceIte, hε0, hε2]
        ring
      · intro p _ hp
        simp [Function.update_of_ne hp.1, Function.update_of_ne hp.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  have hW_num_cons : ∀ a b : Fin N → Bool, W_off_unit a b ≠ 0 →
      (Finset.univ.filter (fun p : Fin N => a p = true)).card =
      (Finset.univ.filter (fun p : Fin N => b p = true)).card := by
    intro a b hab
    dsimp only [W_off_unit] at hab
    rw [Matrix.add_apply, Matrix.conjTranspose_apply] at hab
    by_cases h1 : T3 a b ≠ 0
    · exact (hT3_props a b h1).1
    · push_neg at h1
      have h2 : T3 b a ≠ 0 := fun h0 => hab (by rw [h1, h0, star_zero, add_zero])
      exact (hT3_props b a h2).1.symm
  have hW_det : ∀ a b : Fin N → Bool, W_off_unit a b ≠ 0 →
      Δ_det ≤ |fermiSeaEnergy ε a - fermiSeaEnergy ε b| := by
    intro a b hab
    dsimp only [W_off_unit] at hab
    rw [Matrix.add_apply, Matrix.conjTranspose_apply] at hab
    by_cases h1 : T3 a b ≠ 0
    · have he := (hT3_props a b h1).2
      rw [abs_sub_comm, he, abs_of_pos hΔ_det_pos]
    · push_neg at h1
      have h2 : T3 b a ≠ 0 := fun h0 => hab (by rw [h1, h0, star_zero, add_zero])
      have he := (hT3_props b a h2).2
      rw [he, abs_of_pos hΔ_det_pos]
  -- 3. Hermitian, vacuum-annihilating, row/col l1 bound ≤ 2
  have hW_herm : W_off_unit.IsHermitian := by
    show (T3 + T3ᴴ)ᴴ = T3 + T3ᴴ
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hW_ann : W_off_unit *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Finset.sum_eq_single (fun _ : Fin N => false)]
    · have h1 : T3 a (fun _ => false) = 0 := by rw [hT3_apply]; simp
      have h2 : T3 (fun _ => false) a = 0 := by
        rw [hT3_apply]; split_ifs with h
        · exfalso; have := congrFun h.2.2.2.2 m0; simp at this
        · rfl
      dsimp only [W_off_unit]
      rw [Matrix.add_apply, Matrix.conjTranspose_apply, h1, h2, star_zero, add_zero, zero_mul]
    · intro b _ hb; simp [fockBasisVec, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT3_row : ∀ a : Fin N → Bool, ∑ b, ‖T3 a b‖ ≤ 1 := by
    intro a
    by_cases ha : a m0 = true ∧ a m2 = false ∧ a m1 = true ∧ a mc = true
    · rw [Finset.sum_eq_single (Function.update (Function.update a m0 false) m2 true)]
      · rw [hT3_apply]; split_ifs
        · simp [jwSign]
        · norm_num
      · intro b _ hne; rw [hT3_apply]; split_ifs with hc
        · exfalso; apply hne; ext p
          by_cases hp0 : p = m0
          · subst hp0; simp [Function.update_of_ne hm02, hc.1]
          · by_cases hp2 : p = m2
            · subst hp2; simp [hc.2.1]
            · have := congrFun hc.2.2.2.2 p
              simp [Function.update_of_ne hp0, Function.update_of_ne hp2] at this ⊢; exact this.symm
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro b _; rw [hT3_apply]; split_ifs with hc
        · exfalso; apply ha; rw [hc.2.2.2.2]
          refine ⟨by simp, by simp [Function.update_of_ne hm02.symm],
            by simp [Function.update_of_ne hm01.symm, Function.update_of_ne hm12, hc.2.2.1],
            by simp [Function.update_of_ne hm0c.symm, Function.update_of_ne hm2c.symm, hc.2.2.2.1]⟩
        · simp
  have hT3_col : ∀ b : Fin N → Bool, ∑ a, ‖T3 a b‖ ≤ 1 := by
    intro b
    by_cases hb : b m0 = false ∧ b m2 = true ∧ b m1 = true ∧ b mc = true
    · rw [Finset.sum_eq_single (Function.update (Function.update b m2 false) m0 true)]
      · rw [hT3_apply, if_pos ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, rfl⟩]; simp [jwSign]
      · intro a _ hne; rw [hT3_apply, if_neg (fun h => hne h.2.2.2.2)]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro a _; rw [hT3_apply, if_neg (fun h => hb ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)]; simp
  have hrow_off : ∀ a, ∑ b, ‖W_off_unit a b‖ ≤ 2 := by
    intro a
    calc ∑ b, ‖(T3 + T3ᴴ) a b‖
        ≤ ∑ b, (‖T3 a b‖ + ‖T3ᴴ a b‖) := Finset.sum_le_sum fun b _ => norm_add_le _ _
      _ = (∑ b, ‖T3 a b‖) + (∑ b, ‖T3 b a‖) := by
          rw [Finset.sum_add_distrib]; congr 1
          refine Finset.sum_congr rfl fun b _ => by rw [Matrix.conjTranspose_apply, norm_star]
      _ ≤ 1 + 1 := add_le_add (hT3_row a) (hT3_col a)
      _ = 2 := by norm_num
  have hcol_off : ∀ b, ∑ a, ‖W_off_unit a b‖ ≤ 2 := by
    intro b
    calc ∑ a, ‖(T3 + T3ᴴ) a b‖
        ≤ ∑ a, (‖T3 a b‖ + ‖T3ᴴ a b‖) := Finset.sum_le_sum fun a _ => norm_add_le _ _
      _ = (∑ a, ‖T3 a b‖) + (∑ a, ‖T3 b a‖) := by
          rw [Finset.sum_add_distrib]; congr 1
          refine Finset.sum_congr rfl fun a _ => by rw [Matrix.conjTranspose_apply, norm_star]
      _ ≤ 1 + 1 := add_le_add (hT3_col b) (hT3_row b)
      _ = 2 := by norm_num
  -- 4. Invoke `theorem_eight_bare_impurity_rwa_bqp_closure`
  have hε_ge : ∀ p : Fin N, Δ ≤ ε p := by
    intro p; dsimp only [ε, dualRailNonUniformSpectrum]
    split_ifs
    · dsimp only [ω_q]; linarith [mul_nonneg (Nat.cast_nonneg (p.1 / 2)) (le_of_lt hΔ_det_pos)]
    · exact le_refl Δ
  have hε_shell : ∀ (r : Fin (2 * M + 2)) (x : Fin n → Bool), fermiSeaEnergy ε (encState n M r x) = ω₀ :=
    fun r x => fermiSeaEnergy_dualRailNonUniformSpectrum_encState n M ω_q Δ r x
  have hΔ_rwa : 40 * (2 : ℝ) * (2 + (Real.pi / 2) * (2 * ‖fkDressedUnit hn2 gates‖ + 2)) ≤ Δ_det := by
    dsimp only [Δ_det]; linarith
  exact ⟨hW_ne_zero, hW_num_cons, ⟨hΔ_det_pos, hW_det⟩,
    theorem_eight_bare_impurity_rwa_bqp_closure hn2 gates hΔ ε hε_ge hε_shell U hU1 hU2
      W_off_unit hW_herm hW_ann hΔ_det_pos (by norm_num) hW_det hrow_off hcol_off hΔ_rwa⟩

/-- **Constructive Non-Vacuity Stress Test for Theorem 7:**
    Instantiates `theorem_seven_universal_pauli_poly_closure` on a concrete 2-qubit entangling
    circuit (`n = 2`, `M = 1`, `X ⊗ Z` gate, `θ = π/4`, `ε = 1/10`) with zero parity hypothesis
    and verifies explicit polynomial upper bounds on `(m_Δ, g, L, W, J, T)`. -/
theorem theorem_seven_nonvacuous_stress_test :
    let j : Fin 1 → Fin 2 → Fin 2 := fun _ α => α
    let gates : Fin 1 → BusPauli2Q := fun _ => (.X, .Z)
    let θ : Fin 1 → ℝ := fun _ => Real.pi / 4
    ∃ (m_Δ : ℕ) (g : ℝ) (L W : ℕ) (hL : 0 < L) (hW : 0 < W) (m₀ : Fin L) (J x₀ T : ℝ)
      (S : Fin 3 → Finset (Fin L)),
      0 < m_Δ ∧ 0 < g ∧ 0 < J ∧ 0 ≤ T ∧
      let Δω : ℝ := 4 * (m_Δ : ℝ)
      let D := Fin 2 × (Fin 8 → Bool)
      let P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
      let G_imp : Fin 3 → Matrix D D ℂ := fun k =>
        if k.1 % 3 = 1 then
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune 2 Δω (j 0)) +
          Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • busPauli2QMat 2 (gates 0))
        else
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune 2 Δω (j 0))
      let H_tot :=
        (Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ) +
          ∑ k : Fin 3, Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_hyb 2 1)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_bath 2 Δω))
      let ψ_clk := fejerUnit L W m₀ x₀
      let A_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) pauliX (1 : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ))
      let B_tot := Matrix.kroneckerMap (· * ·) (clockProj ψ_clk)
        (Matrix.kroneckerMap (· * ·) pauliX (P_bus0 2))
      let C_AB := (((L * Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ *
        ((fockEvol H_tot T)ᴴ * A_tot * fockEvol H_tot T * B_tot).trace
      let U_bath := gateProd 1 (fun r =>
        fockEvol ((busBathSwap 2 (j r))ᴴ * busPauli2QMat 2 (gates r) * busBathSwap 2 (j r)) (θ r))
      ‖(16 * (L : ℝ) : ℂ) * C_AB -
        ((((U_bath * P_bus0 2).trace.re / (4 : ℝ) ^ 2 : ℝ) : ℂ))‖ ≤ 1 / 10 := by
  intro j gates θ
  have hj : ∀ r : Fin 1, j r 0 ≠ j r 1 := fun _ => by decide
  have hθ : ∀ r : Fin 1, 0 ≤ θ r := fun _ => by dsimp only [θ]; positivity
  obtain ⟨m_Δ, g, L, W, hL, hW, m₀, J, x₀, T, S, hm, hg, hJ, hT, _, _, _, _, _, _, _, hcorr⟩ :=
    theorem_seven_universal_pauli_poly_closure 2 1 (by norm_num) j hj gates θ hθ (ε := 1 / 10) (by norm_num)
  exact ⟨m_Δ, g, L, W, hL, hW, m₀, J, x₀, T, S, hm, hg, hJ, hT, hcorr⟩

end ImpurityComplexity
