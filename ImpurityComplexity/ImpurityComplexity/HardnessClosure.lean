import ImpurityComplexity.HardnessSingleGate
import ImpurityComplexity.DQC1Hardness
import ImpurityComplexity.KrawtchoukSidon
import ImpurityComplexity.BQPHardness

/-!
# Closing the Final Verification Gaps for Theorems 7 and 8

This module closes the two remaining structural verification items in Table 3:

## Part A (Theorem 8): Explicit `N`-mode Jordan–Wigner Fock space & Dressed 3-body Sparsity
1. `jwAnnihilate`: Concrete Jordan–Wigner annihilation matrix on the `2^N`-dimensional
   fermionic Fock space `Fin N → Bool`.
2. `jw_fock_car`: Exact canonical anticommutation relation `c_pᴴ * c_p + c_p * c_pᴴ = 1`.
3. `jw_annihilate_row_col_l1` & `jw_create_row_col_l1`: Exact row and column L1 norms `≤ 1`.
4. `row_l1_mul_le` & `col_l1_mul_le`: Submultiplicativity of row/column L1 norms.
5. `dressed_op_row_col_l1`: Star-graph dressed operators `∑ p, η p • c_p` have row/col L1
   norm `≤ ∑ p, ‖η p‖`.
6. `three_body_dressed_row_col_l1`: Any 3-body dressed monomial `U • d₁ᴴ d₂ᴴ d₃ᴴ d₄ d₅ d₆`
   has row/col L1 norm `≤ ‖U‖ * S_η^6`.
7. `off_resonant_mask_spec`: Energy-detuning truncation `offResonantMask E Δ_min W`
   preserves the row/col L1 bound `B` and automatically discharges `hdet`.

## Part B (Theorem 7): Continuous-Time Multi-Plateau Wavepacket-to-Discrete-Slice Matching
8. `fockEvol_add_commute`: For commuting `A, B`, `fockEvol (A + B) t = fockEvol A t * fockEvol B t`.
9. `wavepacket_plateau_slice_bound`: Exact continuous-time Duhamel bound matching
   `fockEvol H_tot t_j` against `fockEvol H_clk t_j * fockEvol (H_gate j) t_j` on any state
   whose wavepacket leakage outside plateau projector `P_j` is `≤ η_j`.
10. `wavepacket_multi_plateau_telescoping`: Telescopes all `M` plateaus into the full
    continuous-time evolution bound against `fockEvol H_clk T * gateProd M V`.
-/

namespace ImpurityComplexity

open Matrix Complex
open scoped Matrix.Norms.L2Operator

/-! ## Part A: Explicit `N`-mode Jordan–Wigner Fock Space & Dressed 3-Body Sparsity -/

section JordanWignerFock

variable {N : ℕ}

/-- Jordan–Wigner parity sign `(-1)^{#{q < p : cfg q = true}}` on Fock configuration `cfg`. -/
def jwSign (p : Fin N) (cfg : Fin N → Bool) : ℂ :=
  (-1 : ℂ) ^ (Finset.univ.filter (fun q : Fin N => q < p ∧ cfg q = true)).card

lemma jwSign_sq (p : Fin N) (cfg : Fin N → Bool) : jwSign p cfg * jwSign p cfg = 1 := by
  unfold jwSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma norm_jwSign (p : Fin N) (cfg : Fin N → Bool) : ‖jwSign p cfg‖ = 1 := by
  unfold jwSign
  rw [norm_pow, norm_neg, norm_one, one_pow]

lemma star_jwSign (p : Fin N) (cfg : Fin N → Bool) : star (jwSign p cfg) = jwSign p cfg := by
  unfold jwSign
  simp

/-- Explicit Jordan–Wigner fermionic annihilation operator `c_p` on the `2^N`-dimensional
    Fock space `Fin N → Bool`. -/
def jwAnnihilate (p : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun cfg' cfg =>
    if cfg p = true ∧ cfg' = Function.update cfg p false then jwSign p cfg else 0

/-- Exact canonical anticommutation relation `c_pᴴ * c_p + c_p * c_pᴴ = 1` on `Fin N → Bool`. -/
theorem jw_fock_car (p : Fin N) :
    (jwAnnihilate p)ᴴ * jwAnnihilate p + jwAnnihilate p * (jwAnnihilate p)ᴴ = 1 := by
  ext cfg' cfg
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    jwAnnihilate, Matrix.of_apply]
  have hterm1 : ∑ k : Fin N → Bool,
      star (if cfg' p = true ∧ k = Function.update cfg' p false then jwSign p cfg' else 0) *
        (if cfg p = true ∧ k = Function.update cfg p false then jwSign p cfg else 0) =
      if cfg' = cfg ∧ cfg p = true then 1 else 0 := by
    by_cases hcfg : cfg p = true
    · rw [Finset.sum_eq_single (Function.update cfg p false)]
      · simp only [hcfg, true_and, ↓reduceIte]
        by_cases hcfg' : cfg' p = true ∧ Function.update cfg p false = Function.update cfg' p false
        · have heq : cfg' = cfg := by
            funext q
            by_cases hqp : q = p
            · subst hqp; rw [hcfg'.1, hcfg]
            · have := congrFun hcfg'.2 q
              simpa [Function.update_of_ne hqp] using this.symm
          subst heq
          simp [hcfg, star_jwSign, jwSign_sq]
        · have hne : cfg' ≠ cfg := by
            intro h; subst h; exact hcfg' ⟨hcfg, rfl⟩
          simp [hcfg', hne]
      · intro k _ hk
        simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hcfg]
  have hterm2 : ∑ k : Fin N → Bool,
      (if k p = true ∧ cfg' = Function.update k p false then jwSign p k else 0) *
        star (if k p = true ∧ cfg = Function.update k p false then jwSign p k else 0) =
      if cfg' = cfg ∧ cfg p = false then 1 else 0 := by
    by_cases hcfg : cfg p = false
    · rw [Finset.sum_eq_single (Function.update cfg p true)]
      · have hupd_p : Function.update cfg p true p = true := by simp
        have hupd_f : Function.update (Function.update cfg p true) p false = cfg := by
          funext q
          by_cases hqp : q = p
          · subst hqp; simp [hcfg]
          · simp [Function.update_of_ne hqp]
        simp only [hupd_p, hupd_f, true_and, ↓reduceIte]
        by_cases heq : cfg' = cfg
        · subst heq
          simp [hcfg, star_jwSign, jwSign_sq]
        · simp [heq]
      · intro k _ hk
        by_cases hcond : k p = true ∧ cfg = Function.update k p false
        · exfalso; apply hk
          funext q
          by_cases hqp : q = p
          · subst hqp; simp [hcond.1]
          · have := congrFun hcond.2 q
            simpa [Function.update_of_ne hqp] using this.symm
        · simp [hcond]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [show ¬(cfg' = cfg ∧ cfg p = false) from by intro h; exact hcfg h.2, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hcond : k p = true ∧ cfg = Function.update k p false
      · exfalso; apply hcfg; rw [hcond.2]; simp
      · simp [hcond]
  rw [hterm1, hterm2]
  by_cases heq : cfg' = cfg
  · subst heq
    cases h : cfg' p <;> simp
  · simp [heq]

/-- Every row and every column of `jwAnnihilate p` has L1 norm `≤ 1`. -/
theorem jw_annihilate_row_col_l1 (p : Fin N) :
    (∀ i : Fin N → Bool, ∑ j : Fin N → Bool, ‖jwAnnihilate p i j‖ ≤ 1) ∧
    (∀ j : Fin N → Bool, ∑ i : Fin N → Bool, ‖jwAnnihilate p i j‖ ≤ 1) := by
  constructor
  · intro i
    by_cases hi : i p = false
    · rw [Finset.sum_eq_single (Function.update i p true)]
      · simp only [jwAnnihilate, Matrix.of_apply]
        have h1 : Function.update i p true p = true := by simp
        have h2 : i = Function.update (Function.update i p true) p false := by
          funext q
          by_cases hqp : q = p
          · subst hqp; simp [hi]
          · simp [Function.update_of_ne hqp]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩), norm_jwSign]
      · intro j _ hj
        simp only [jwAnnihilate, Matrix.of_apply]
        by_cases hc : j p = true ∧ i = Function.update j p false
        · exfalso; apply hj
          funext q
          by_cases hqp : q = p
          · subst hqp; simp [hc.1]
          · have := congrFun hc.2 q
            simpa [Function.update_of_ne hqp] using this.symm
        · simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : ∀ j : Fin N → Bool, ‖jwAnnihilate p i j‖ = 0 := by
        intro j
        simp only [jwAnnihilate, Matrix.of_apply]
        by_cases hc : j p = true ∧ i = Function.update j p false
        · exfalso; apply hi; rw [hc.2]; simp
        · simp [hc]
      simp [h0]
  · intro j
    rw [Finset.sum_eq_single (Function.update j p false)]
    · simp only [jwAnnihilate, Matrix.of_apply]
      by_cases hj : j p = true
      · simp [hj, norm_jwSign]
      · simp [hj]
    · intro i _ hi
      simp [jwAnnihilate, hi]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Every row and every column of `(jwAnnihilate p)ᴴ` has L1 norm `≤ 1`. -/
theorem jw_create_row_col_l1 (p : Fin N) :
    (∀ i : Fin N → Bool, ∑ j : Fin N → Bool, ‖(jwAnnihilate p)ᴴ i j‖ ≤ 1) ∧
    (∀ j : Fin N → Bool, ∑ i : Fin N → Bool, ‖(jwAnnihilate p)ᴴ i j‖ ≤ 1) := by
  have ⟨hrow, hcol⟩ := jw_annihilate_row_col_l1 p
  constructor
  · intro i
    simpa [Matrix.conjTranspose_apply, norm_star] using hcol i
  · intro j
    simpa [Matrix.conjTranspose_apply, norm_star] using hrow j

end JordanWignerFock

section SparsityAlgebra

variable {n : Type*} [Fintype n]

/-- Submultiplicativity of matrix row L1 norms. -/
theorem row_l1_mul_le (A B : Matrix n n ℂ) {rA rB : ℝ}
    (hA : ∀ i : n, ∑ k : n, ‖A i k‖ ≤ rA) (hB : ∀ k : n, ∑ j : n, ‖B k j‖ ≤ rB) :
    ∀ i : n, ∑ j : n, ‖(A * B) i j‖ ≤ rA * rB := by
  intro i
  calc ∑ j : n, ‖(A * B) i j‖
      = ∑ j : n, ‖∑ k : n, A i k * B k j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_; rw [Matrix.mul_apply]
    _ ≤ ∑ j : n, ∑ k : n, ‖A i k‖ * ‖B k j‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ‖∑ k : n, A i k * B k j‖ ≤ ∑ k : n, ‖A i k * B k j‖ := norm_sum_le _ _
            _ = ∑ k : n, ‖A i k‖ * ‖B k j‖ := Finset.sum_congr rfl fun k _ => norm_mul _ _
    _ = ∑ k : n, ‖A i k‖ * (∑ j : n, ‖B k j‖) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k : n, ‖A i k‖ * rB := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
    _ = (∑ k : n, ‖A i k‖) * rB := (Finset.sum_mul _ _ _).symm
    _ ≤ rA * rB := mul_le_mul_of_nonneg_right (hA i)
          (le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hB i))

/-- Submultiplicativity of matrix column L1 norms. -/
theorem col_l1_mul_le (A B : Matrix n n ℂ) {cA cB : ℝ} (hcA : 0 ≤ cA)
    (hA : ∀ k : n, ∑ i : n, ‖A i k‖ ≤ cA) (hB : ∀ j : n, ∑ k : n, ‖B k j‖ ≤ cB) :
    ∀ j : n, ∑ i : n, ‖(A * B) i j‖ ≤ cA * cB := by
  intro j
  calc ∑ i : n, ‖(A * B) i j‖
      = ∑ i : n, ‖∑ k : n, A i k * B k j‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Matrix.mul_apply]
    _ ≤ ∑ i : n, ∑ k : n, ‖A i k‖ * ‖B k j‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc ‖∑ k : n, A i k * B k j‖ ≤ ∑ k : n, ‖A i k * B k j‖ := norm_sum_le _ _
            _ = ∑ k : n, ‖A i k‖ * ‖B k j‖ := Finset.sum_congr rfl fun k _ => norm_mul _ _
    _ = ∑ k : n, (∑ i : n, ‖A i k‖) * ‖B k j‖ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ k : n, cA * ‖B k j‖ := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hA k) (norm_nonneg _)
    _ = cA * ∑ k : n, ‖B k j‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ cA * cB := mul_le_mul_of_nonneg_left (hB j) hcA

/-- Dressed star-graph fermionic operator `d = ∑ p, η p • c_p` has row and column L1 norm
    at most `∑ p, ‖η p‖`. -/
theorem dressed_op_row_col_l1 {ι : Type*} [Fintype ι] (η : ι → ℂ) (c : ι → Matrix n n ℂ)
    (hrow : ∀ p i, ∑ j : n, ‖c p i j‖ ≤ 1) (hcol : ∀ p j, ∑ i : n, ‖c p i j‖ ≤ 1) :
    (∀ i : n, ∑ j : n, ‖(∑ p : ι, η p • c p) i j‖ ≤ ∑ p : ι, ‖η p‖) ∧
    (∀ j : n, ∑ i : n, ‖(∑ p : ι, η p • c p) i j‖ ≤ ∑ p : ι, ‖η p‖) := by
  constructor
  · intro i
    calc ∑ j : n, ‖(∑ p : ι, η p • c p) i j‖
        = ∑ j : n, ‖∑ p : ι, η p * c p i j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_; simp [Matrix.sum_apply]
      _ ≤ ∑ j : n, ∑ p : ι, ‖η p‖ * ‖c p i j‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc ‖∑ p : ι, η p * c p i j‖ ≤ ∑ p : ι, ‖η p * c p i j‖ := norm_sum_le _ _
              _ = ∑ p : ι, ‖η p‖ * ‖c p i j‖ := Finset.sum_congr rfl fun p _ => norm_mul _ _
      _ = ∑ p : ι, ‖η p‖ * (∑ j : n, ‖c p i j‖) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ p : ι, ‖η p‖ * 1 :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hrow p i) (norm_nonneg _)
      _ = ∑ p : ι, ‖η p‖ := by simp
  · intro j
    calc ∑ i : n, ‖(∑ p : ι, η p • c p) i j‖
        = ∑ i : n, ‖∑ p : ι, η p * c p i j‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_; simp [Matrix.sum_apply]
      _ ≤ ∑ i : n, ∑ p : ι, ‖η p‖ * ‖c p i j‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc ‖∑ p : ι, η p * c p i j‖ ≤ ∑ p : ι, ‖η p * c p i j‖ := norm_sum_le _ _
              _ = ∑ p : ι, ‖η p‖ * ‖c p i j‖ := Finset.sum_congr rfl fun p _ => norm_mul _ _
      _ = ∑ p : ι, ‖η p‖ * (∑ i : n, ‖c p i j‖) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ p : ι, ‖η p‖ * 1 :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcol p j) (norm_nonneg _)
      _ = ∑ p : ι, ‖η p‖ := by simp

/-- **Concrete Theorem 8 dressed 3-body sparsity bound:**
    Any 3-body dressed impurity interaction term `U • (d₁ * d₂ * d₃ * d₄ * d₅ * d₆)` where each
    dressed operator has row and column L1 norm `≤ S` (`0 ≤ S`) has row and column L1 norm
    `≤ ‖U‖ * S^6`. -/
theorem three_body_dressed_row_col_l1 (U : ℂ) (d1 d2 d3 d4 d5 d6 : Matrix n n ℂ) {S : ℝ}
    (hS : 0 ≤ S)
    (hr1 : ∀ i, ∑ j, ‖d1 i j‖ ≤ S) (hc1 : ∀ j, ∑ i, ‖d1 i j‖ ≤ S)
    (hr2 : ∀ i, ∑ j, ‖d2 i j‖ ≤ S) (hc2 : ∀ j, ∑ i, ‖d2 i j‖ ≤ S)
    (hr3 : ∀ i, ∑ j, ‖d3 i j‖ ≤ S) (hc3 : ∀ j, ∑ i, ‖d3 i j‖ ≤ S)
    (hr4 : ∀ i, ∑ j, ‖d4 i j‖ ≤ S) (hc4 : ∀ j, ∑ i, ‖d4 i j‖ ≤ S)
    (hr5 : ∀ i, ∑ j, ‖d5 i j‖ ≤ S) (hc5 : ∀ j, ∑ i, ‖d5 i j‖ ≤ S)
    (hr6 : ∀ i, ∑ j, ‖d6 i j‖ ≤ S) (hc6 : ∀ j, ∑ i, ‖d6 i j‖ ≤ S) :
    let T := U • (d1 * d2 * d3 * d4 * d5 * d6)
    (∀ i : n, ∑ j : n, ‖T i j‖ ≤ ‖U‖ * S ^ 6) ∧
    (∀ j : n, ∑ i : n, ‖T i j‖ ≤ ‖U‖ * S ^ 6) := by
  intro T
  have hr12 := row_l1_mul_le d1 d2 hr1 hr2
  have hr123 := row_l1_mul_le (d1 * d2) d3 hr12 hr3
  have hr1234 := row_l1_mul_le (d1 * d2 * d3) d4 hr123 hr4
  have hr12345 := row_l1_mul_le (d1 * d2 * d3 * d4) d5 hr1234 hr5
  have hr123456 := row_l1_mul_le (d1 * d2 * d3 * d4 * d5) d6 hr12345 hr6
  have hc12 := col_l1_mul_le d1 d2 hS hc1 hc2
  have hc123 := col_l1_mul_le (d1 * d2) d3 (mul_nonneg hS hS) hc12 hc3
  have hc1234 := col_l1_mul_le (d1 * d2 * d3) d4 (by positivity) hc123 hc4
  have hc12345 := col_l1_mul_le (d1 * d2 * d3 * d4) d5 (by positivity) hc1234 hc5
  have hc123456 := col_l1_mul_le (d1 * d2 * d3 * d4 * d5) d6 (by positivity) hc12345 hc6
  constructor
  · intro i
    calc ∑ j : n, ‖T i j‖
        = ∑ j : n, ‖U‖ * ‖(d1 * d2 * d3 * d4 * d5 * d6) i j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_; simp [T]
      _ = ‖U‖ * ∑ j : n, ‖(d1 * d2 * d3 * d4 * d5 * d6) i j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖U‖ * (S * S * S * S * S * S) := mul_le_mul_of_nonneg_left (hr123456 i) (norm_nonneg _)
      _ = ‖U‖ * S ^ 6 := by ring
  · intro j
    calc ∑ i : n, ‖T i j‖
        = ∑ i : n, ‖U‖ * ‖(d1 * d2 * d3 * d4 * d5 * d6) i j‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_; simp [T]
      _ = ‖U‖ * ∑ i : n, ‖(d1 * d2 * d3 * d4 * d5 * d6) i j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖U‖ * (S * S * S * S * S * S) := mul_le_mul_of_nonneg_left (hc123456 j) (norm_nonneg _)
      _ = ‖U‖ * S ^ 6 := by ring

/-- Off-resonant energy mask: keeps exactly the entries of `W` with detuning `|E i - E j| ≥ Δ_min`. -/
noncomputable def offResonantMask (E : n → ℝ) (Δ_min : ℝ) (W : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => if Δ_min ≤ |E i - E j| then W i j else 0

/-- Energy-detuning truncation `offResonantMask E Δ_min W` preserves Hermiticity, preserves
    any row/column L1 sparsity bound `B`, and automatically satisfies the detuning hypothesis
    `hdet` required by `rwa_sparse_detuned_fock_error` and `theorem_eight_bare_basis_rwa_assembly`. -/
theorem off_resonant_mask_spec (E : n → ℝ) (Δ_min : ℝ) (W : Matrix n n ℂ) {B : ℝ}
    (hW : W.IsHermitian)
    (hrow : ∀ i : n, ∑ j : n, ‖W i j‖ ≤ B)
    (hcol : ∀ j : n, ∑ i : n, ‖W i j‖ ≤ B) :
    let W_off := offResonantMask E Δ_min W
    W_off.IsHermitian ∧
    (∀ i j : n, W_off i j ≠ 0 → Δ_min ≤ |E i - E j|) ∧
    (∀ i : n, ∑ j : n, ‖W_off i j‖ ≤ B) ∧
    (∀ j : n, ∑ i : n, ‖W_off i j‖ ≤ B) := by
  intro W_off
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [W_off, offResonantMask, Matrix.conjTranspose_apply, Matrix.of_apply]
    have habs : |E j - E i| = |E i - E j| := abs_sub_comm (E j) (E i)
    rw [habs]
    by_cases h : Δ_min ≤ |E i - E j|
    · simp only [h, ↓reduceIte]
      exact congrFun (congrFun hW.eq i) j
    · simp [h]
  · intro i j hne
    simp only [W_off, offResonantMask, Matrix.of_apply] at hne
    by_contra hlt
    exact hne (by simp [hlt])
  · intro i
    calc ∑ j : n, ‖W_off i j‖
        ≤ ∑ j : n, ‖W i j‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            simp only [W_off, offResonantMask, Matrix.of_apply]
            split_ifs <;> simp
      _ ≤ B := hrow i
  · intro j
    calc ∑ i : n, ‖W_off i j‖
        ≤ ∑ i : n, ‖W i j‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            simp only [W_off, offResonantMask, Matrix.of_apply]
            split_ifs <;> simp
      _ ≤ B := hcol j

end SparsityAlgebra

/-! ## Part B: Theorem 7 Continuous-Time Multi-Plateau Wavepacket-to-Discrete-Slice Matching -/

section WavepacketPlateauMatching

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Commuting evolution factorization: if `A * B = B * A`, then
    `fockEvol (A + B) t = fockEvol A t * fockEvol B t`. -/
theorem fockEvol_add_commute (A B : Matrix n n ℂ) (hcomm : A * B = B * A) (t : ℝ) :
    fockEvol (A + B) t = fockEvol A t * fockEvol B t := by
  unfold fockEvol heat
  have hadd : (I * (t : ℂ)) • (-(A + B)) = (I * (t : ℂ)) • (-A) + (I * (t : ℂ)) • (-B) := by
    rw [neg_add_rev, add_comm (-B) (-A), smul_add]
  have hc : Commute ((I * (t : ℂ)) • (-A)) ((I * (t : ℂ)) • (-B)) := by
    have hAB : Commute A B := hcomm
    exact (hAB.neg_left.neg_right).smul_left _ |>.smul_right _
  rw [hadd, exp_add_commute hc]

private lemma hasDerivAt_fockEvol_neg_mat (H : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fockEvol H (-r)) (fockEvol H (-s) * (I • H)) s := by
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H)))
      (NormedSpace.exp ((s : ℂ) • (I • H)) * (I • H)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H) (s : ℂ)
  have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  convert h2 using 1
  · funext u; unfold fockEvol heat; congr 1
    rw [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg, smul_smul, mul_comm]
  · unfold fockEvol heat; simp [smul_smul, mul_comm]

private lemma norm_toEuclideanLin_le (M : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ := by
  simpa [Matrix.l2_opNorm_def] using
    ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin M).toContinuousLinearMap v

private lemma toEuclideanLin_mul_apply (A B : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- **Single-plateau continuous-time wavepacket-to-discrete-slice matching (Theorem 7):**
    Let `H_tot` be the continuous-time multi-plateau clock+data Hamiltonian, `H_clk` the
    free tight-binding clock, `H_gate` the active plateau gate Hamiltonian (`[H_clk, H_gate] = 0`),
    and `P` the projector onto the active plateau satisfying `(H_tot - (H_clk + H_gate)) * P = 0`.
    If the wavepacket leakage outside `P` during `[0, t]` satisfies
    `‖(1 - P) * U_ideal(s) * ψ‖ ≤ η`, then
    `‖(fockEvol H_tot t - fockEvol H_clk t * fockEvol H_gate t) * ψ‖ ≤ t * ‖H_tot - (H_clk + H_gate)‖ * η`. -/
theorem wavepacket_plateau_slice_bound
    (H_tot H_clk H_gate P : Matrix n n ℂ)
    (hHtot : H_tot.IsHermitian)
    (hcomm : H_clk * H_gate = H_gate * H_clk)
    (hloc : (H_tot - (H_clk + H_gate)) * P = 0)
    (ψ : EuclideanSpace ℂ n) {t η : ℝ} (ht : 0 ≤ t)
    (hleak : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖Matrix.toEuclideanLin ((1 - P) * fockEvol (H_clk + H_gate) s) ψ‖ ≤ η) :
    ‖Matrix.toEuclideanLin (fockEvol H_tot t - fockEvol H_clk t * fockEvol H_gate t) ψ‖ ≤
      t * ‖H_tot - (H_clk + H_gate)‖ * η := by
  set H_id := H_clk + H_gate
  set D := H_tot - H_id
  have hprod_eq : fockEvol H_clk t * fockEvol H_gate t = fockEvol H_id t :=
    (fockEvol_add_commute H_clk H_gate hcomm t).symm
  rw [hprod_eq]
  let G : ℝ → EuclideanSpace ℂ n := fun s =>
    Matrix.toEuclideanLin (fockEvol H_tot (-s) * fockEvol H_id s) ψ
  have hderiv : ∀ s : ℝ, HasDerivAt G
      (Matrix.toEuclideanLin (I • (fockEvol H_tot (-s) * (D * fockEvol H_id s))) ψ) s := by
    intro s
    have h1 := hasDerivAt_fockEvol_neg_mat H_tot s
    have h2 : HasDerivAt (fun r : ℝ => fockEvol H_id r) (((-I) • H_id) * fockEvol H_id s) s := by
      have ha : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • ((-I) • H_id)))
          (NormedSpace.exp ((s : ℂ) • ((-I) • H_id)) * ((-I) • H_id)) (s : ℂ) :=
        hasDerivAt_exp_smul_const (𝕂 := ℂ) ((-I) • H_id) (s : ℂ)
      have hb := ha.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
      have hcomm2 : NormedSpace.exp ((-(I * (s : ℂ))) • H_id) * ((-I) • H_id) =
          ((-I) • H_id) * NormedSpace.exp ((-(I * (s : ℂ))) • H_id) := by
        have hcommH : Commute H_id ((-(I * (s : ℂ))) • H_id) := (Commute.refl H_id).smul_right _
        have hexpC : Commute H_id (NormedSpace.exp ((-(I * (s : ℂ))) • H_id)) := Commute.exp_right hcommH
        calc NormedSpace.exp ((-(I * (s : ℂ))) • H_id) * ((-I) • H_id)
            = (-I) • (NormedSpace.exp ((-(I * (s : ℂ))) • H_id) * H_id) := by rw [Matrix.mul_smul]
          _ = (-I) • (H_id * NormedSpace.exp ((-(I * (s : ℂ))) • H_id)) := by rw [hexpC.eq]
          _ = ((-I) • H_id) * NormedSpace.exp ((-(I * (s : ℂ))) • H_id) := by rw [Matrix.smul_mul]
      convert hb using 1
      · funext u; unfold fockEvol heat; congr 1; rw [smul_neg, ← neg_smul, smul_smul]; congr 1; ring
      · unfold fockEvol heat; rw [smul_neg, ← neg_smul, ← hcomm2]; simp [smul_smul, mul_comm]
    have hmul := h1.mul h2
    have hm : HasDerivAt (fun r : ℝ => fockEvol H_tot (-r) * fockEvol H_id r)
        (I • (fockEvol H_tot (-s) * (D * fockEvol H_id s))) s := by
      convert hmul using 1
      simp only [D, Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_neg, Matrix.neg_mul, smul_sub, Matrix.mul_assoc]
      abel
    let evL : Matrix n n ℂ →ₗ[ℂ] EuclideanSpace ℂ n :=
      { toFun := fun M => Matrix.toEuclideanLin M ψ
        map_add' := fun X Y => by simp
        map_smul' := fun c X => by simp }
    let ev : Matrix n n ℂ →L[ℝ] EuclideanSpace ℂ n :=
      (LinearMap.toContinuousLinearMap evL).restrictScalars ℝ
    exact ev.hasFDerivAt.comp_hasDerivAt s hm
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖Matrix.toEuclideanLin (I • (fockEvol H_tot (-s) * (D * fockEvol H_id s))) ψ‖ ≤ ‖D‖ * η := by
    intro s hs
    have hD_split : D = D * (1 - P) := by
      rw [Matrix.mul_sub, Matrix.mul_one, hloc, sub_zero]
    have hvec_eq : Matrix.toEuclideanLin (I • (fockEvol H_tot (-s) * (D * fockEvol H_id s))) ψ =
        I • Matrix.toEuclideanLin (fockEvol H_tot (-s) * D)
          (Matrix.toEuclideanLin ((1 - P) * fockEvol H_id s) ψ) := by
      have hmat : fockEvol H_tot (-s) * (D * fockEvol H_id s) =
          (fockEvol H_tot (-s) * D) * ((1 - P) * fockEvol H_id s) := by
        conv_lhs => rw [hD_split]
        simp only [Matrix.mul_assoc]
      rw [hmat, map_smul, LinearMap.smul_apply, toEuclideanLin_mul_apply]
    rw [hvec_eq, norm_smul, Complex.norm_I, one_mul]
    calc ‖Matrix.toEuclideanLin (fockEvol H_tot (-s) * D)
            (Matrix.toEuclideanLin ((1 - P) * fockEvol H_id s) ψ)‖
        ≤ ‖fockEvol H_tot (-s) * D‖ * ‖Matrix.toEuclideanLin ((1 - P) * fockEvol H_id s) ψ‖ :=
          norm_toEuclideanLin_le _ _
      _ ≤ (‖fockEvol H_tot (-s)‖ * ‖D‖) * η := by
          refine mul_le_mul (norm_mul_le _ _) (hleak s hs) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (1 * ‖D‖) * η := by
          have hη : 0 ≤ η := le_trans (norm_nonneg _) (hleak s hs)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_fockEvol_le_one H_tot hHtot (-s)) (norm_nonneg _)) hη
      _ = ‖D‖ * η := by ring
  have hdiff0 : ‖G t - G 0‖ ≤ (‖D‖ * η) * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hderiv s).hasDerivWithinAt) hbound (convex_Icc 0 t)
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  have hdiff : ‖G t - G 0‖ ≤ t * ‖D‖ * η := by
    rw [sub_zero, Real.norm_of_nonneg ht] at hdiff0
    linarith
  have hG0 : G 0 = ψ := by
    ext i; change ((fockEvol H_tot (-0) * fockEvol H_id 0) *ᵥ ψ.ofLp) i = ψ.ofLp i
    simp [fockEvol_zero]
  have hrel : Matrix.toEuclideanLin (fockEvol H_tot t - fockEvol H_id t) ψ =
      -(Matrix.toEuclideanLin (fockEvol H_tot t) (G t - G 0)) := by
    rw [hG0]
    dsimp only [G]
    rw [map_sub, map_sub, LinearMap.sub_apply, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc]
    have hinv : fockEvol H_tot t * fockEvol H_tot (-t) = 1 := by
      rw [← fockEvol_add, add_neg_cancel, fockEvol_zero]
    rw [hinv, Matrix.one_mul, neg_sub]
  rw [hrel, norm_neg]
  calc ‖Matrix.toEuclideanLin (fockEvol H_tot t) (G t - G 0)‖
      ≤ ‖fockEvol H_tot t‖ * ‖G t - G 0‖ := norm_toEuclideanLin_le _ _
    _ ≤ 1 * (t * ‖D‖ * η) := mul_le_mul (norm_fockEvol_le_one H_tot hHtot t) hdiff
        (norm_nonneg _) (by norm_num)
    _ = t * ‖D‖ * η := one_mul _

/-- **Multi-plateau continuous-time wavepacket telescoping (Theorem 7):**
    Telescopes `M` sequential plateau slices of durations `t j ≥ 0` into the full continuous-time
    evolution bound `‖(fockEvol H_tot (∑ j, t j) - fockEvol H_clk (∑ j, t j) * gateProd M V) * ψ‖ ≤ ∑ j, ε j`,
    where `ε j = t j * ‖H_tot - (H_clk + H_gate j)‖ * η j` comes directly from
    `wavepacket_plateau_slice_bound`. -/
theorem wavepacket_multi_plateau_telescoping
    (H_tot H_clk : Matrix n n ℂ) (hHtot : H_tot.IsHermitian)
    {M : ℕ} (t : Fin M → ℝ) (H_gate : Fin M → Matrix n n ℂ)
    (hcomm : ∀ j : Fin M, H_clk * H_gate j = H_gate j * H_clk)
    (ψ : EuclideanSpace ℂ n) (ε : Fin M → ℝ)
    (hslice : ∀ j : Fin M,
      let V : Fin M → Matrix n n ℂ := fun k => fockEvol (H_gate k) (t k)
      let T_prev : ℝ := ∑ k : Fin j.1, t ⟨k.1, Nat.lt_trans k.2 j.2⟩
      let ψ_j := Matrix.toEuclideanLin
        (fockEvol H_clk T_prev * gateProd j.1 (fun k => V ⟨k.1, Nat.lt_trans k.2 j.2⟩)) ψ
      ‖Matrix.toEuclideanLin (fockEvol H_tot (t j) - fockEvol H_clk (t j) * V j) ψ_j‖ ≤ ε j) :
    let T := ∑ j : Fin M, t j
    let V : Fin M → Matrix n n ℂ := fun j => fockEvol (H_gate j) (t j)
    ‖Matrix.toEuclideanLin (fockEvol H_tot T - fockEvol H_clk T * gateProd M V) ψ‖ ≤
      ∑ j : Fin M, ε j := by
  induction M with
  | zero =>
    simp [gateProd, fockEvol_zero]
  | succ M ih =>
    intro T V
    set t_pre : Fin M → ℝ := fun j => t j.castSucc
    set Hg_pre : Fin M → Matrix n n ℂ := fun j => H_gate j.castSucc
    set V_pre : Fin M → Matrix n n ℂ := fun j => fockEvol (Hg_pre j) (t_pre j)
    set T_pre : ℝ := ∑ j : Fin M, t_pre j
    have hT : T = T_pre + t (Fin.last M) := Fin.sum_univ_castSucc t
    have hV_last : gateProd (M + 1) V = V (Fin.last M) * gateProd M V_pre := rfl
    have hclk_comm_prod : fockEvol H_clk T_pre * V (Fin.last M) =
        V (Fin.last M) * fockEvol H_clk T_pre := by
      have hc : Commute ((I * (T_pre : ℂ)) • (-H_clk)) ((I * (t (Fin.last M) : ℂ)) • (-H_gate (Fin.last M))) := by
        have hAB : Commute H_clk (H_gate (Fin.last M)) := hcomm (Fin.last M)
        exact (hAB.neg_left.neg_right).smul_left _ |>.smul_right _
      unfold V fockEvol heat
      exact (Commute.exp_right (Commute.exp_left hc)).eq
    have hsplit : fockEvol H_tot T - fockEvol H_clk T * gateProd (M + 1) V =
        fockEvol H_tot (t (Fin.last M)) * (fockEvol H_tot T_pre - fockEvol H_clk T_pre * gateProd M V_pre) +
        (fockEvol H_tot (t (Fin.last M)) - fockEvol H_clk (t (Fin.last M)) * V (Fin.last M)) *
          (fockEvol H_clk T_pre * gateProd M V_pre) := by
      rw [hT, hV_last, add_comm T_pre (t (Fin.last M)), fockEvol_add, fockEvol_add]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      have hmid : fockEvol H_clk (t (Fin.last M)) * (fockEvol H_clk T_pre * (V (Fin.last M) * gateProd M V_pre)) =
          fockEvol H_clk (t (Fin.last M)) * (V (Fin.last M) * (fockEvol H_clk T_pre * gateProd M V_pre)) := by
        rw [← Matrix.mul_assoc (fockEvol H_clk T_pre) (V (Fin.last M)), hclk_comm_prod, Matrix.mul_assoc]
      rw [hmid]
      abel
    rw [hsplit, map_add, LinearMap.add_apply]
    have htri := norm_add_le
      (Matrix.toEuclideanLin (fockEvol H_tot (t (Fin.last M)) *
        (fockEvol H_tot T_pre - fockEvol H_clk T_pre * gateProd M V_pre)) ψ)
      (Matrix.toEuclideanLin ((fockEvol H_tot (t (Fin.last M)) -
        fockEvol H_clk (t (Fin.last M)) * V (Fin.last M)) *
        (fockEvol H_clk T_pre * gateProd M V_pre)) ψ)
    have hpre_ih : ‖Matrix.toEuclideanLin (fockEvol H_tot T_pre - fockEvol H_clk T_pre * gateProd M V_pre) ψ‖ ≤
        ∑ j : Fin M, ε j.castSucc :=
      ih t_pre Hg_pre (fun j => hcomm j.castSucc) (fun j => ε j.castSucc) (fun j => hslice j.castSucc)
    have hterm1 : ‖Matrix.toEuclideanLin (fockEvol H_tot (t (Fin.last M)) *
        (fockEvol H_tot T_pre - fockEvol H_clk T_pre * gateProd M V_pre)) ψ‖ ≤
        ∑ j : Fin M, ε j.castSucc := by
      have hlin : Matrix.toEuclideanLin (fockEvol H_tot (t (Fin.last M)) *
          (fockEvol H_tot T_pre - fockEvol H_clk T_pre * gateProd M V_pre)) ψ =
          Matrix.toEuclideanLin (fockEvol H_tot (t (Fin.last M)))
            (Matrix.toEuclideanLin (fockEvol H_tot T_pre - fockEvol H_clk T_pre * gateProd M V_pre) ψ) := by
        ext i; simp [Matrix.mulVec_mulVec]
      rw [hlin]
      calc ‖Matrix.toEuclideanLin (fockEvol H_tot (t (Fin.last M)))
              (Matrix.toEuclideanLin (fockEvol H_tot T_pre - fockEvol H_clk T_pre * gateProd M V_pre) ψ)‖
          ≤ ‖fockEvol H_tot (t (Fin.last M))‖ *
              ‖Matrix.toEuclideanLin (fockEvol H_tot T_pre - fockEvol H_clk T_pre * gateProd M V_pre) ψ‖ :=
            norm_toEuclideanLin_le _ _
        _ ≤ 1 * (∑ j : Fin M, ε j.castSucc) :=
            mul_le_mul (norm_fockEvol_le_one H_tot hHtot (t (Fin.last M))) hpre_ih
              (norm_nonneg _) (by norm_num)
        _ = ∑ j : Fin M, ε j.castSucc := one_mul _
    have hterm2 : ‖Matrix.toEuclideanLin ((fockEvol H_tot (t (Fin.last M)) -
        fockEvol H_clk (t (Fin.last M)) * V (Fin.last M)) *
        (fockEvol H_clk T_pre * gateProd M V_pre)) ψ‖ ≤ ε (Fin.last M) := by
      have hlin : Matrix.toEuclideanLin ((fockEvol H_tot (t (Fin.last M)) -
          fockEvol H_clk (t (Fin.last M)) * V (Fin.last M)) *
          (fockEvol H_clk T_pre * gateProd M V_pre)) ψ =
          Matrix.toEuclideanLin (fockEvol H_tot (t (Fin.last M)) -
            fockEvol H_clk (t (Fin.last M)) * V (Fin.last M))
            (Matrix.toEuclideanLin (fockEvol H_clk T_pre * gateProd M V_pre) ψ) := by
        ext i; simp [Matrix.mulVec_mulVec]
      rw [hlin]
      exact hslice (Fin.last M)
    rw [Fin.sum_univ_castSucc ε]
    linarith

end WavepacketPlateauMatching


/-! ## Part C: Direct End-to-End Instantiations Closing Table 3 (Theorems 7 & 8) -/

section EndToEndInstantiations

/-- Dressed fermionic creation operator `∑ p, u p • (jwAnnihilate p)ᴴ` on the `2^N`-dimensional
    Jordan–Wigner Fock space `Fin N → Bool`. -/
noncomputable def dressedCreate {N : ℕ} (u : Fin N → ℂ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ∑ p : Fin N, u p • (jwAnnihilate p)ᴴ

/-- Dressed fermionic annihilation operator `∑ p, v p • jwAnnihilate p` on the `2^N`-dimensional
    Jordan–Wigner Fock space `Fin N → Bool`. -/
noncomputable def dressedAnnihilate {N : ℕ} (v : Fin N → ℂ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ∑ p : Fin N, v p • jwAnnihilate p

private lemma dressedCreate_row_col_l1 {N : ℕ} (u : Fin N → ℂ) {S : ℝ} (hu : ∑ p, ‖u p‖ ≤ S) :
    (∀ i, ∑ j, ‖dressedCreate u i j‖ ≤ S) ∧ (∀ j, ∑ i, ‖dressedCreate u i j‖ ≤ S) := by
  have h := dressed_op_row_col_l1 u (fun p => (jwAnnihilate p)ᴴ)
    (fun p => (jw_create_row_col_l1 p).1) (fun p => (jw_create_row_col_l1 p).2)
  exact ⟨fun i => le_trans (h.1 i) hu, fun j => le_trans (h.2 j) hu⟩

private lemma dressedAnnihilate_row_col_l1 {N : ℕ} (v : Fin N → ℂ) {S : ℝ} (hv : ∑ p, ‖v p‖ ≤ S) :
    (∀ i, ∑ j, ‖dressedAnnihilate v i j‖ ≤ S) ∧ (∀ j, ∑ i, ‖dressedAnnihilate v i j‖ ≤ S) := by
  have h := dressed_op_row_col_l1 v (fun p => jwAnnihilate p)
    (fun p => (jw_annihilate_row_col_l1 p).1) (fun p => (jw_annihilate_row_col_l1 p).2)
  exact ⟨fun i => le_trans (h.1 i) hv, fun j => le_trans (h.2 j) hv⟩

/-- **Theorem 7 free-clock-to-coupled-plateau instantiation:**
    If the plateau projector `P` commutes with the data-register gate Hamiltonian `H_gate`
    (`P * H_gate = H_gate * P`, with `H_gate` Hermitian and `[H_clk, H_gate] = 0`), then
    any free tight-binding clock wavepacket tail bound `‖(1 - P) * fockEvol H_clk s * ψ‖ ≤ η_disp + η_refl`
    (from `wavepacket_l2_dispersion_error` and `multi_plateau_reflection_bound`) transfers
    unchanged to the coupled evolution `fockEvol (H_clk + H_gate) s`, discharging the `hleak`
    hypothesis of `wavepacket_plateau_slice_bound`. -/
theorem theorem_seven_wavepacket_plateau_instantiation
    {n : Type*} [Fintype n] [DecidableEq n]
    (H_tot H_clk H_gate P : Matrix n n ℂ)
    (hHtot : H_tot.IsHermitian) (hHgate : H_gate.IsHermitian)
    (hcomm : H_clk * H_gate = H_gate * H_clk)
    (hPcomm : P * H_gate = H_gate * P)
    (hloc : (H_tot - (H_clk + H_gate)) * P = 0)
    (ψ : EuclideanSpace ℂ n) {t η_disp η_refl : ℝ} (ht : 0 ≤ t)
    (hclock_leak : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖Matrix.toEuclideanLin ((1 - P) * fockEvol H_clk s) ψ‖ ≤ η_disp + η_refl) :
    ‖Matrix.toEuclideanLin (fockEvol H_tot t - fockEvol H_clk t * fockEvol H_gate t) ψ‖ ≤
      t * ‖H_tot - (H_clk + H_gate)‖ * (η_disp + η_refl) := by
  refine wavepacket_plateau_slice_bound H_tot H_clk H_gate P hHtot hcomm hloc ψ ht ?_
  intro s hs
  have h1P_comm_H : (1 - P) * H_gate = H_gate * (1 - P) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hPcomm]
  have h1P_comm_U : (1 - P) * fockEvol H_gate s = fockEvol H_gate s * (1 - P) := by
    have hc : Commute (1 - P) ((I * (s : ℂ)) • (-H_gate)) :=
      (Commute.neg_right h1P_comm_H).smul_right _
    unfold fockEvol heat
    exact (Commute.exp_right hc).eq
  have hcomm_U : fockEvol H_clk s * fockEvol H_gate s = fockEvol H_gate s * fockEvol H_clk s := by
    rw [← fockEvol_add_commute H_clk H_gate hcomm s,
        ← fockEvol_add_commute H_gate H_clk hcomm.symm s, add_comm]
  have hmat : (1 - P) * fockEvol (H_clk + H_gate) s =
      fockEvol H_gate s * ((1 - P) * fockEvol H_clk s) := by
    rw [fockEvol_add_commute H_clk H_gate hcomm s, hcomm_U, ← Matrix.mul_assoc, h1P_comm_U,
      Matrix.mul_assoc]
  rw [hmat, toEuclideanLin_mul_apply]
  calc ‖Matrix.toEuclideanLin (fockEvol H_gate s)
          (Matrix.toEuclideanLin ((1 - P) * fockEvol H_clk s) ψ)‖
      ≤ ‖fockEvol H_gate s‖ * ‖Matrix.toEuclideanLin ((1 - P) * fockEvol H_clk s) ψ‖ :=
        norm_toEuclideanLin_le _ _
    _ ≤ 1 * (η_disp + η_refl) :=
        mul_le_mul (norm_fockEvol_le_one H_gate hHgate s) (hclock_leak s hs)
          (norm_nonneg _) (by norm_num)
    _ = η_disp + η_refl := one_mul _

/-- **Theorem 8 explicit `2^N`-dimensional Jordan–Wigner dressed 3-body end-to-end assembly:**
    Directly instantiates `theorem_eight_bare_basis_rwa_assembly` on the explicit `2^N`-dimensional
    fermionic Fock space `Fin N → Bool` from a finite sum of `K` three-body dressed monomials
    `coeff m • c̃†c̃†c̃†c̃c̃c̃` whose mode vectors have `ℓ^1` overlap sum `≤ S`. Automatically constructs
    the off-resonant perturbation `W_off = offResonantMask E Δ_min (Uᴴ W_bare U)` and discharges
    the row/column `ℓ^1` sparsity bound `B = (∑ m, ‖coeff m‖) * S^6`, Hermiticity, and detuning
    hypotheses without any uninstantiated sparsity parameter. -/
theorem theorem_eight_jw_dressed_end_to_end
    {N K : ℕ}
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (E : (Fin N → Bool) → ℝ) (i₀ : Fin N → Bool)
    {β Δ Δ_min S : ℝ} (hβ : 0 ≤ β) (hΔmin : 0 < Δ_min) (hS : 0 ≤ S)
    (hgap : ∀ i : Fin N → Bool, i ≠ i₀ → E i₀ + Δ ≤ E i)
    (W_bare A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hW : W_bare.IsHermitian) (hA : ‖A_bare‖ ≤ 1) (hB : ‖B_bare‖ ≤ 1)
    (hW_ann : (Uᴴ * W_bare * U) *ᵥ (fockBasisVec i₀).ofLp = 0)
    (coeff : Fin K → ℂ)
    (u1 u2 u3 v1 v2 v3 : Fin K → Fin N → ℂ)
    (hu1 : ∀ m, ∑ p, ‖u1 m p‖ ≤ S) (hu2 : ∀ m, ∑ p, ‖u2 m p‖ ≤ S) (hu3 : ∀ m, ∑ p, ‖u3 m p‖ ≤ S)
    (hv1 : ∀ m, ∑ p, ‖v1 m p‖ ≤ S) (hv2 : ∀ m, ∑ p, ‖v2 m p‖ ≤ S) (hv3 : ∀ m, ∑ p, ‖v3 m p‖ ≤ S)
    (hW_dressed : Uᴴ * W_bare * U =
      ∑ m : Fin K, coeff m •
        (dressedCreate (u1 m) * dressedCreate (u2 m) * dressedCreate (u3 m) *
         dressedAnnihilate (v1 m) * dressedAnnihilate (v2 m) * dressedAnnihilate (v3 m)))
    {M : ℕ} (t : Fin M → ℝ) (ht : ∀ j, 0 ≤ t j)
    (Q : Fin (M + 1) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hQnorm : ∀ j : Fin M, ‖Q j.castSucc‖ ≤ 1)
    (hQcomm : ∀ j : Fin M,
      let W_res := Uᴴ * W_bare * U - offResonantMask E Δ_min (Uᴴ * W_bare * U)
      fockEvol (Matrix.diagonal (fun i => (E i : ℂ)) + W_res) (t j) * Q j.castSucc =
        Q j.succ * fockEvol (Matrix.diagonal (fun i => (E i : ℂ)) + W_res) (t j))
    (hQinit : Matrix.toEuclideanLin (Q 0)
      (Matrix.toEuclideanLin (Uᴴ * B_bare * U) (fockBasisVec i₀)) =
      Matrix.toEuclideanLin (Uᴴ * B_bare * U) (fockBasisVec i₀)) :
    let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let H_bare := U * H₀_diag * Uᴴ + W_bare
    let T := ∑ j : Fin M, t j
    let W_off := offResonantMask E Δ_min (Uᴴ * W_bare * U)
    let W_res := Uᴴ * W_bare * U - W_off
    let B_sp : ℝ := (∑ m : Fin K, ‖coeff m‖) * S ^ 6
    let V : Fin M → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun j => fockEvol (H₀_diag + W_res) (t j)
    let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
    let A_ideal := Complex.exp (I * ((E i₀ * T : ℝ) : ℂ)) *
      @inner ℂ _ _ (fockBasisVec i₀)
        (Matrix.toEuclideanLin ((Uᴴ * A_bare * U) * gateProd M V * (Uᴴ * B_bare * U)) (fockBasisVec i₀))
    ‖G_meas_bare - A_ideal‖ ≤
      2 * β * ‖W_bare‖ +
      2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) +
      ∑ j : Fin M, (2 * (B_sp / Δ_min) + t j * ((B_sp / Δ_min) * (2 * ‖W_res‖ + B_sp))) := by
  set W_dr := Uᴴ * W_bare * U
  set W_off := offResonantMask E Δ_min W_dr
  set W_res := W_dr - W_off
  set B_sp : ℝ := (∑ m : Fin K, ‖coeff m‖) * S ^ 6
  have hBsp_nn : 0 ≤ B_sp :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hS 6)
  have hWdr_herm : W_dr.IsHermitian := by
    show (Uᴴ * W_bare * U)ᴴ = Uᴴ * W_bare * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hW.eq, Matrix.mul_assoc]
  let term : Fin K → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun m =>
    coeff m • (dressedCreate (u1 m) * dressedCreate (u2 m) * dressedCreate (u3 m) *
      dressedAnnihilate (v1 m) * dressedAnnihilate (v2 m) * dressedAnnihilate (v3 m))
  have hterm_rc : ∀ m : Fin K,
      (∀ a, ∑ b, ‖term m a b‖ ≤ ‖coeff m‖ * S ^ 6) ∧
      (∀ b, ∑ a, ‖term m a b‖ ≤ ‖coeff m‖ * S ^ 6) := fun m =>
    three_body_dressed_row_col_l1 (coeff m)
      (dressedCreate (u1 m)) (dressedCreate (u2 m)) (dressedCreate (u3 m))
      (dressedAnnihilate (v1 m)) (dressedAnnihilate (v2 m)) (dressedAnnihilate (v3 m)) hS
      (dressedCreate_row_col_l1 (u1 m) (hu1 m)).1 (dressedCreate_row_col_l1 (u1 m) (hu1 m)).2
      (dressedCreate_row_col_l1 (u2 m) (hu2 m)).1 (dressedCreate_row_col_l1 (u2 m) (hu2 m)).2
      (dressedCreate_row_col_l1 (u3 m) (hu3 m)).1 (dressedCreate_row_col_l1 (u3 m) (hu3 m)).2
      (dressedAnnihilate_row_col_l1 (v1 m) (hv1 m)).1 (dressedAnnihilate_row_col_l1 (v1 m) (hv1 m)).2
      (dressedAnnihilate_row_col_l1 (v2 m) (hv2 m)).1 (dressedAnnihilate_row_col_l1 (v2 m) (hv2 m)).2
      (dressedAnnihilate_row_col_l1 (v3 m) (hv3 m)).1 (dressedAnnihilate_row_col_l1 (v3 m) (hv3 m)).2
  have hWdr_eq : W_dr = ∑ m : Fin K, term m := hW_dressed
  have hrow_dr : ∀ a : Fin N → Bool, ∑ b : Fin N → Bool, ‖W_dr a b‖ ≤ B_sp := by
    intro a
    rw [hWdr_eq]
    calc ∑ b, ‖(∑ m : Fin K, term m) a b‖
        = ∑ b, ‖∑ m : Fin K, term m a b‖ :=
            Finset.sum_congr rfl fun b _ => by simp [Matrix.sum_apply]
      _ ≤ ∑ b, ∑ m : Fin K, ‖term m a b‖ :=
            Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑ m : Fin K, ∑ b, ‖term m a b‖ := Finset.sum_comm
      _ ≤ ∑ m : Fin K, ‖coeff m‖ * S ^ 6 :=
            Finset.sum_le_sum fun m _ => (hterm_rc m).1 a
      _ = B_sp := (Finset.sum_mul _ _ _).symm
  have hcol_dr : ∀ b : Fin N → Bool, ∑ a : Fin N → Bool, ‖W_dr a b‖ ≤ B_sp := by
    intro b
    rw [hWdr_eq]
    calc ∑ a, ‖(∑ m : Fin K, term m) a b‖
        = ∑ a, ‖∑ m : Fin K, term m a b‖ :=
            Finset.sum_congr rfl fun a _ => by simp [Matrix.sum_apply]
      _ ≤ ∑ a, ∑ m : Fin K, ‖term m a b‖ :=
            Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑ m : Fin K, ∑ a, ‖term m a b‖ := Finset.sum_comm
      _ ≤ ∑ m : Fin K, ‖coeff m‖ * S ^ 6 :=
            Finset.sum_le_sum fun m _ => (hterm_rc m).2 b
      _ = B_sp := (Finset.sum_mul _ _ _).symm
  have hmask := off_resonant_mask_spec E Δ_min W_dr hWdr_herm hrow_dr hcol_dr
  have hWres_herm : W_res.IsHermitian := hWdr_herm.sub hmask.1
  exact theorem_eight_bare_basis_rwa_assembly U hU1 hU2 E i₀ hβ hΔmin hgap
    W_bare A_bare B_bare hW hA hB hW_ann t ht
    (fun _ => W_res) (fun _ => W_off) (fun _ => hWres_herm) (fun _ => hmask.1)
    (fun _ => (sub_add_cancel W_dr W_off).symm)
    (fun _ => B_sp) (fun _ => hBsp_nn)
    (fun _ => hmask.2.1) (fun _ => hmask.2.2.1) (fun _ => hmask.2.2.2)
    Q hQnorm hQcomm hQinit

end EndToEndInstantiations

/-! ## Part D: Finite-Ring Tight-Binding Fourier Dispersion Bridge (Theorem 7 Full Closure) -/

section TightBindingFiniteBridge

/-- Explicit `L × L` unitary discrete Fourier transform matrix on the periodic `L`-site
    tight-binding clock ring `Fin L`. -/
noncomputable def dftMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun m x =>
    ((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
      Complex.exp (-I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ))

private lemma exp_roots_sum_zero {L : ℕ} (hL : 0 < L) {d : ℤ} (hd : ¬ ((L : ℤ) ∣ d)) :
    ∑ x : Fin L, Complex.exp (I * ((2 * Real.pi * (d : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) = 0 := by
  let ω : ℂ := Complex.exp (I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) : ℂ))
  have hterm : ∀ x : Fin L,
      Complex.exp (I * ((2 * Real.pi * (d : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) = ω ^ x.1 := by
    intro x
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun x => ω ^ x) L]
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hEq : ((d : ℝ) / (L : ℝ) : ℂ) = (k : ℂ) := by
      have h2 : (2 * (Real.pi : ℂ) * I) * ((d : ℝ) / (L : ℝ) : ℂ) = (2 * (Real.pi : ℂ) * I) * (k : ℂ) := by
        calc (2 * (Real.pi : ℂ) * I) * ((d : ℝ) / (L : ℝ) : ℂ)
            = I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) : ℂ) := by push_cast; ring
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
          _ = (2 * (Real.pi : ℂ) * I) * (k : ℂ) := by ring
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hI_ne) h2
    have hEqR : (d : ℝ) / (L : ℝ) = (k : ℝ) := by
      have : (((d : ℝ) / (L : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by simpa using hEq
      exact Complex.ofReal_injective this
    have hIntR : (d : ℝ) = (k : ℝ) * (L : ℝ) := (div_eq_iff hL_ne).mp hEqR
    have hInt : d = k * (L : ℤ) := by exact_mod_cast hIntR
    exact hd ⟨k, by linarith⟩
  rw [geom_sum_eq hω_ne]
  have hpow : ω ^ L = 1 := by
    rw [← Complex.exp_natCast_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨d, ?_⟩
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
    have hmul : (L : ℝ) * (2 * Real.pi * (d : ℝ) / (L : ℝ)) = (d : ℝ) * (2 * Real.pi) := by
      field_simp [hL_ne]
    calc (L : ℂ) * (I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) : ℂ))
        = I * (((L : ℝ) * (2 * Real.pi * (d : ℝ) / (L : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      _ = I * (((d : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hmul]
      _ = (d : ℂ) * (2 * (Real.pi : ℂ) * I) := by push_cast; ring
  rw [hpow, sub_self, zero_div]

/-- Unitarity of the explicit `L`-site discrete Fourier transform `dftMatrix L`. -/
theorem dftMatrix_unitary {L : ℕ} (hL : 0 < L) :
    dftMatrix L * (dftMatrix L)ᴴ = 1 ∧ (dftMatrix L)ᴴ * dftMatrix L = 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsqrt_sq : ((Real.sqrt (L : ℝ) : ℂ)⁻¹) * ((Real.sqrt (L : ℝ) : ℂ)⁻¹) = ((L : ℂ)⁻¹) := by
    rw [← mul_inv]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hL_pos)]
    simp
  have h1 : dftMatrix L * (dftMatrix L)ᴴ = 1 := by
    ext m m'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMatrix, Matrix.of_apply,
      Matrix.one_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj]
    have hconj : ∀ x : Fin L,
        starRingEnd ℂ (-I * ((2 * Real.pi * (m'.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) =
        I * ((2 * Real.pi * (m'.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ) := by
      intro x; rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    have hterm : ∀ x : Fin L,
        ((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
          Complex.exp (-I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
        (((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
          Complex.exp (starRingEnd ℂ (-I * ((2 * Real.pi * (m'.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)))) =
        ((L : ℂ)⁻¹) * Complex.exp (I * ((2 * Real.pi * (((m'.1 : ℤ) - (m.1 : ℤ) : ℤ) : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) := by
      intro x
      rw [hconj x]
      calc ((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
            Complex.exp (-I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
            (((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
              Complex.exp (I * ((2 * Real.pi * (m'.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)))
          = (((Real.sqrt (L : ℝ) : ℂ)⁻¹) * ((Real.sqrt (L : ℝ) : ℂ)⁻¹)) *
              (Complex.exp (-I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
               Complex.exp (I * ((2 * Real.pi * (m'.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ))) := by ring
        _ = ((L : ℂ)⁻¹) * Complex.exp (I * ((2 * Real.pi * (((m'.1 : ℤ) - (m.1 : ℤ) : ℤ) : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) := by
              rw [hsqrt_sq, ← Complex.exp_add]
              congr 2; push_cast; ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.mul_sum]
    by_cases heq : m = m'
    · subst heq
      have h0 : ∀ x : Fin L,
          Complex.exp (I * ((2 * Real.pi * (((m.1 : ℤ) - (m.1 : ℤ) : ℤ) : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) = 1 := by
        intro x; simp
      rw [Finset.sum_congr rfl fun x _ => h0 x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      simp only [↓reduceIte]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL))
    · simp only [heq, ↓reduceIte]
      have hndiv : ¬ ((L : ℤ) ∣ ((m'.1 : ℤ) - (m.1 : ℤ))) := by
        intro ⟨k, hk⟩
        have hlt1 : (m'.1 : ℤ) - (m.1 : ℤ) < (L : ℤ) := by omega
        have hlt2 : -(L : ℤ) < (m'.1 : ℤ) - (m.1 : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        have : m'.1 = m.1 := by omega
        exact heq (Fin.ext this.symm)
      rw [exp_roots_sum_zero hL hndiv, mul_zero]
  have hsymm : (dftMatrix L)ᵀ = dftMatrix L := by
    ext a b
    simp only [Matrix.transpose_apply, dftMatrix, Matrix.of_apply]
    have harg : (2 * Real.pi * (b.1 : ℝ) * (a.1 : ℝ) / (L : ℝ)) =
        (2 * Real.pi * (a.1 : ℝ) * (b.1 : ℝ) / (L : ℝ)) := by ring
    rw [harg]
  have h2 : (dftMatrix L)ᴴ * dftMatrix L = 1 := by
    have htr : ((dftMatrix L)ᴴ * dftMatrix L)ᵀ = 1 := by
      rw [Matrix.transpose_mul, hsymm]
      have hct : ((dftMatrix L)ᴴ)ᵀ = (dftMatrix L)ᴴ := by
        ext a b
        simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
        have hba : dftMatrix L b a = dftMatrix L a b := congrFun (congrFun hsymm a) b
        rw [hba]
      rw [hct, h1]
    calc (dftMatrix L)ᴴ * dftMatrix L = (((dftMatrix L)ᴴ * dftMatrix L)ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
      _ = (1 : Matrix (Fin L) (Fin L) ℂ)ᵀ := by rw [htr]
      _ = 1 := Matrix.transpose_one
  exact ⟨h1, h2⟩

private lemma fockEvol_diagonal {n : Type*} [Fintype n] [DecidableEq n] (E : n → ℝ) (s : ℝ) :
    fockEvol (Matrix.diagonal (fun m => (E m : ℂ))) s =
      Matrix.diagonal (fun m => Complex.exp (-I * ((s * E m : ℝ) : ℂ))) := by
  ext a b
  unfold fockEvol heat
  have hsmul : (I * (s : ℂ)) • (-Matrix.diagonal (fun m => (E m : ℂ))) =
      Matrix.diagonal (fun m => -I * ((s * E m : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h]
  rw [hsmul, Matrix.exp_diagonal]
  simp [Matrix.diagonal_apply, Complex.exp_eq_exp_ℂ]

private lemma norm_exp_neg_I_sub_le (a b : ℝ) :
    ‖Complex.exp (-I * (a : ℂ)) - Complex.exp (-I * (b : ℂ))‖ ≤ |a - b| := by
  have h1 : Complex.exp (-I * (a : ℂ)) - Complex.exp (-I * (b : ℂ)) =
      Complex.exp (-I * (b : ℂ)) * (Complex.exp (-I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1, norm_mul]
  have hnorm1 : ‖Complex.exp (-I * (b : ℂ))‖ = 1 := by
    rw [show -I * (b : ℂ) = (((-b : ℝ) : ℂ) * I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-b)
  rw [hnorm1, one_mul]
  set θ : ℝ := a - b
  have hderiv : ∀ x : ℝ, HasDerivAt (fun r : ℝ => Complex.exp (-I * (r : ℂ)))
      ((-I) * Complex.exp (-I * (x : ℂ))) x := by
    intro x
    have h1 : HasDerivAt (fun r : ℝ => (-I) * (r : ℂ)) ((-I) * 1) x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-I)
    simpa [mul_comm] using h1.cexp
  have hbound : ∀ x : ℝ, ‖(-I) * Complex.exp (-I * (x : ℂ))‖ ≤ 1 := by
    intro x
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul,
      show -I * (x : ℂ) = (((-x : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => Complex.exp (-I * (r : ℂ)))
    (f' := fun r : ℝ => (-I) * Complex.exp (-I * (r : ℂ)))
    (C := 1) (s := Set.univ)
    (fun x _ => (hderiv x).hasDerivWithinAt) (fun x _ => hbound x) convex_univ
    (Set.mem_univ 0) (Set.mem_univ θ)
  simpa [θ] using hmvt

/-- **Finite-dimensional tight-binding Fourier dispersion bound (Theorem 7):**
    For any finite-dimensional clock Hamiltonian `H_clk = Uᴴ diag(-2 J cos(k_m)) U`
    (e.g. the periodic `L`-site tight-binding ring diagonalized by `dftMatrix L`) and its
    linearized ballistic shift `H_lin = Uᴴ diag(2 J (k_m - π/2)) U`, the exact unitary
    evolution difference satisfies
    `‖(fockEvol H_clk s - fockEvol H_lin s) ψ‖ ≤ (J s / 3) * √(∑_m |k_m - π/2|^6 |⟨m|U|ψ⟩|^2)`. -/
theorem tight_binding_finite_dispersion_bound
    {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (k : n → ℝ) {J s : ℝ} (hJ : 0 ≤ J) (hs : 0 ≤ s)
    (ψ : EuclideanSpace ℂ n) :
    let H_clk := Uᴴ * Matrix.diagonal (fun m => (tightBindingDisp J (k m) : ℂ)) * U
    let H_lin := Uᴴ * Matrix.diagonal (fun m => ((2 * J * (k m - Real.pi / 2) : ℝ) : ℂ)) * U
    ‖Matrix.toEuclideanLin (fockEvol H_clk s - fockEvol H_lin s) ψ‖ ≤
      (J * s / 3) * Real.sqrt (∑ m : n, |k m - Real.pi / 2| ^ 6 * ‖Matrix.toEuclideanLin U ψ m‖ ^ 2) := by
  intro H_clk H_lin
  have hU_conj : ∀ D : Matrix n n ℂ, fockEvol (Uᴴ * D * U) s = Uᴴ * fockEvol D s * U := by
    intro D
    have h := fockEvol_unitary_conj Uᴴ D (by simpa [Matrix.conjTranspose_conjTranspose] using hU2)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU1) s
    simpa [Matrix.conjTranspose_conjTranspose] using h
  set E_clk : n → ℝ := fun m => tightBindingDisp J (k m)
  set E_lin : n → ℝ := fun m => 2 * J * (k m - Real.pi / 2)
  set ΔD : Matrix n n ℂ :=
    Matrix.diagonal (fun m => Complex.exp (-I * ((s * E_clk m : ℝ) : ℂ)) -
      Complex.exp (-I * ((s * E_lin m : ℝ) : ℂ)))
  have hdiff_mat : fockEvol H_clk s - fockEvol H_lin s = Uᴴ * ΔD * U := by
    rw [hU_conj, hU_conj, fockEvol_diagonal, fockEvol_diagonal]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    by_cases h : a = b
    · subst h; simp [ΔD, E_clk, E_lin]
    · simp [ΔD, h]
  rw [hdiff_mat, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  have hUd_le : ‖Uᴴ‖ ≤ 1 := norm_unitary_le_one Uᴴ (by simpa [Matrix.conjTranspose_conjTranspose] using hU1)
  have hstep1 : ‖Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin ΔD (Matrix.toEuclideanLin U ψ))‖ ≤
      ‖Matrix.toEuclideanLin ΔD (Matrix.toEuclideanLin U ψ)‖ := by
    calc ‖Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin ΔD (Matrix.toEuclideanLin U ψ))‖
        ≤ ‖Uᴴ‖ * ‖Matrix.toEuclideanLin ΔD (Matrix.toEuclideanLin U ψ)‖ := norm_toEuclideanLin_le _ _
      _ ≤ 1 * ‖Matrix.toEuclideanLin ΔD (Matrix.toEuclideanLin U ψ)‖ :=
          mul_le_mul_of_nonneg_right hUd_le (norm_nonneg _)
      _ = ‖Matrix.toEuclideanLin ΔD (Matrix.toEuclideanLin U ψ)‖ := one_mul _
  refine le_trans hstep1 ?_
  rw [EuclideanSpace.norm_eq]
  have hsum_le :
      ∑ m : n, ‖Matrix.toEuclideanLin ΔD (Matrix.toEuclideanLin U ψ) m‖ ^ 2 ≤
      (J * s / 3) ^ 2 * ∑ m : n, |k m - Real.pi / 2| ^ 6 * ‖Matrix.toEuclideanLin U ψ m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hcomp : Matrix.toEuclideanLin ΔD (Matrix.toEuclideanLin U ψ) m =
        (Complex.exp (-I * ((s * E_clk m : ℝ) : ℂ)) - Complex.exp (-I * ((s * E_lin m : ℝ) : ℂ))) *
          Matrix.toEuclideanLin U ψ m := by
      change (ΔD *ᵥ (Matrix.toEuclideanLin U ψ).ofLp) m = _
      simp [ΔD, Matrix.mulVec_diagonal]
    rw [hcomp, norm_mul, mul_pow]
    have hphase : ‖Complex.exp (-I * ((s * E_clk m : ℝ) : ℂ)) -
        Complex.exp (-I * ((s * E_lin m : ℝ) : ℂ))‖ ≤ (J * s / 3) * |k m - Real.pi / 2| ^ 3 := by
      have h1 := norm_exp_neg_I_sub_le (s * E_clk m) (s * E_lin m)
      have h2 := tight_binding_cubic_dispersion_bound J (k m - Real.pi / 2) hJ
      have hk_eq : Real.pi / 2 + (k m - Real.pi / 2) = k m := by ring
      rw [hk_eq] at h2
      calc ‖Complex.exp (-I * ((s * E_clk m : ℝ) : ℂ)) - Complex.exp (-I * ((s * E_lin m : ℝ) : ℂ))‖
          ≤ |s * E_clk m - s * E_lin m| := h1
        _ = s * |E_clk m - E_lin m| := by rw [← mul_sub, abs_mul, abs_of_nonneg hs]
        _ ≤ s * ((J / 3) * |k m - Real.pi / 2| ^ 3) := mul_le_mul_of_nonneg_left h2 hs
        _ = (J * s / 3) * |k m - Real.pi / 2| ^ 3 := by ring
    have hsq : ‖Complex.exp (-I * ((s * E_clk m : ℝ) : ℂ)) -
        Complex.exp (-I * ((s * E_lin m : ℝ) : ℂ))‖ ^ 2 ≤
        (J * s / 3) ^ 2 * |k m - Real.pi / 2| ^ 6 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hphase 2
      linarith [show ((J * s / 3) * |k m - Real.pi / 2| ^ 3) ^ 2 =
        (J * s / 3) ^ 2 * |k m - Real.pi / 2| ^ 6 by ring]
    calc ‖Complex.exp (-I * ((s * E_clk m : ℝ) : ℂ)) - Complex.exp (-I * ((s * E_lin m : ℝ) : ℂ))‖ ^ 2 *
            ‖Matrix.toEuclideanLin U ψ m‖ ^ 2
        ≤ ((J * s / 3) ^ 2 * |k m - Real.pi / 2| ^ 6) * ‖Matrix.toEuclideanLin U ψ m‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (J * s / 3) ^ 2 * (|k m - Real.pi / 2| ^ 6 * ‖Matrix.toEuclideanLin U ψ m‖ ^ 2) := by ring
  calc Real.sqrt (∑ m : n, ‖Matrix.toEuclideanLin ΔD (Matrix.toEuclideanLin U ψ) m‖ ^ 2)
      ≤ Real.sqrt ((J * s / 3) ^ 2 * ∑ m : n, |k m - Real.pi / 2| ^ 6 * ‖Matrix.toEuclideanLin U ψ m‖ ^ 2) :=
        Real.sqrt_le_sqrt hsum_le
    _ = (J * s / 3) * Real.sqrt (∑ m : n, |k m - Real.pi / 2| ^ 6 * ‖Matrix.toEuclideanLin U ψ m‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Theorem 7 complete finite-matrix tight-binding plateau closure:**
    Links the finite-dimensional tight-binding Fourier dispersion bound
    (`tight_binding_finite_dispersion_bound`) directly into `theorem_seven_wavepacket_plateau_instantiation`,
    discharging the nonlinear tight-binding clock leakage from the nondispersive ballistic
    wavepacket tail `η_tail` plus the exact cubic dispersion term `(J t / 3) * √(∑_m |k_m - π/2|^6 |ψ̂_m|^2)`. -/
theorem theorem_seven_tight_binding_plateau_closure
    {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (k : n → ℝ) {J t η_tail : ℝ} (hJ : 0 ≤ J) (ht : 0 ≤ t)
    (H_tot H_gate P : Matrix n n ℂ)
    (hHtot : H_tot.IsHermitian) (hHgate : H_gate.IsHermitian)
    (hPnorm : ‖1 - P‖ ≤ 1)
    (hPcomm : P * H_gate = H_gate * P)
    (ψ : EuclideanSpace ℂ n)
    (H_clk : Matrix n n ℂ := Uᴴ * Matrix.diagonal (fun m => (tightBindingDisp J (k m) : ℂ)) * U)
    (H_lin : Matrix n n ℂ := Uᴴ * Matrix.diagonal (fun m => ((2 * J * (k m - Real.pi / 2) : ℝ) : ℂ)) * U)
    (hHclk_eq : H_clk = Uᴴ * Matrix.diagonal (fun m => (tightBindingDisp J (k m) : ℂ)) * U)
    (hHlin_eq : H_lin = Uᴴ * Matrix.diagonal (fun m => ((2 * J * (k m - Real.pi / 2) : ℝ) : ℂ)) * U)
    (hcomm : H_clk * H_gate = H_gate * H_clk)
    (hloc : (H_tot - (H_clk + H_gate)) * P = 0)
    (htail : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖Matrix.toEuclideanLin ((1 - P) * fockEvol H_lin s) ψ‖ ≤ η_tail) :
    let disp_rms := Real.sqrt (∑ m : n, |k m - Real.pi / 2| ^ 6 * ‖Matrix.toEuclideanLin U ψ m‖ ^ 2)
    ‖Matrix.toEuclideanLin (fockEvol H_tot t - fockEvol H_clk t * fockEvol H_gate t) ψ‖ ≤
      t * ‖H_tot - (H_clk + H_gate)‖ * (η_tail + (J * t / 3) * disp_rms) := by
  intro disp_rms
  refine theorem_seven_wavepacket_plateau_instantiation H_tot H_clk H_gate P hHtot hHgate
    hcomm hPcomm hloc ψ ht ?_
  intro s hs
  have hsplit : (1 - P) * fockEvol H_clk s =
      (1 - P) * fockEvol H_lin s + (1 - P) * (fockEvol H_clk s - fockEvol H_lin s) := by
    rw [Matrix.mul_sub, add_sub_cancel]
  rw [hsplit, map_add, LinearMap.add_apply]
  refine le_trans (norm_add_le _ _) ?_
  refine add_le_add (htail s hs) ?_
  rw [toEuclideanLin_mul_apply]
  have hdisp := tight_binding_finite_dispersion_bound U hU1 hU2 k hJ hs.1 ψ
  rw [← hHclk_eq, ← hHlin_eq] at hdisp
  calc ‖Matrix.toEuclideanLin (1 - P) (Matrix.toEuclideanLin (fockEvol H_clk s - fockEvol H_lin s) ψ)‖
      ≤ ‖1 - P‖ * ‖Matrix.toEuclideanLin (fockEvol H_clk s - fockEvol H_lin s) ψ‖ :=
        norm_toEuclideanLin_le _ _
    _ ≤ 1 * ((J * s / 3) * disp_rms) :=
        mul_le_mul hPnorm hdisp (norm_nonneg _) (by norm_num)
    _ = (J * s / 3) * disp_rms := one_mul _
    _ ≤ (J * t / 3) * disp_rms := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        nlinarith [hs.2]

end TightBindingFiniteBridge

/-! ## Part E: Theorem 8 Concrete Construction Closure (Zero `hgap`, `hW_dressed`, `hW_ann`, `hQcomm`, `hQinit`) -/

section TheoremEightConcreteClosure

/-- Quadratic diagonal Fock-space energy `E(cfg) = ∑ p, if cfg p then ε p else 0`. -/
def fermiSeaEnergy {N : ℕ} (ε : Fin N → ℝ) (cfg : Fin N → Bool) : ℝ :=
  ∑ p : Fin N, if cfg p then ε p else 0

/-- Exact Fermi-sea occupation configuration: mode `p` is occupied iff `ε p < 0`. -/
noncomputable def fermiSeaConfig {N : ℕ} (ε : Fin N → ℝ) : Fin N → Bool :=
  fun p => decide (ε p < 0)

/-- **Discharges `hgap` for Theorem 8:**
    If every single-particle dressed mode energy satisfies `|ε p| ≥ Δ`, then
    every Fock configuration `cfg ≠ fermiSeaConfig ε` has energy at least `Δ` above
    the Fermi-sea ground state `fermiSeaConfig ε`. -/
theorem fermiSea_energy_gap {N : ℕ} (ε : Fin N → ℝ) {Δ : ℝ}
    (hmode : ∀ p : Fin N, Δ ≤ |ε p|)
    (cfg : Fin N → Bool) (hne : cfg ≠ fermiSeaConfig ε) :
    fermiSeaEnergy ε (fermiSeaConfig ε) + Δ ≤ fermiSeaEnergy ε cfg := by
  have hex : ∃ p₀ : Fin N, cfg p₀ ≠ fermiSeaConfig ε p₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨p₀, hp₀⟩
  have hterm_ge : ∀ p : Fin N,
      (if fermiSeaConfig ε p then ε p else 0) ≤ (if cfg p then ε p else 0) := by
    intro p
    unfold fermiSeaConfig
    by_cases hneg : ε p < 0
    · simp only [hneg, decide_true, ↓reduceIte]
      cases cfg p <;> simp [le_of_lt hneg]
    · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hge : 0 ≤ ε p := not_lt.mp hneg
      cases cfg p <;> simp [hge]
  have hp₀_gap : (if fermiSeaConfig ε p₀ then ε p₀ else 0) + Δ ≤ (if cfg p₀ then ε p₀ else 0) := by
    unfold fermiSeaConfig at hp₀ ⊢
    by_cases hneg : ε p₀ < 0
    · simp only [hneg, decide_true, ↓reduceIte] at hp₀ ⊢
      have hcf : cfg p₀ = false := by cases h : cfg p₀ <;> simp [h] at hp₀ ⊢
      rw [hcf]
      have habs : |ε p₀| = -ε p₀ := abs_of_neg hneg
      have hΔ := hmode p₀
      rw [habs] at hΔ
      simp; linarith
    · simp only [hneg, decide_false] at hp₀ ⊢
      have hct : cfg p₀ = true := by cases h : cfg p₀ <;> simp [h] at hp₀ ⊢
      rw [hct]
      have habs : |ε p₀| = ε p₀ := abs_of_nonneg (not_lt.mp hneg)
      have hΔ := hmode p₀
      rw [habs] at hΔ
      simp; linarith
  unfold fermiSeaEnergy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
  have hrest : ∑ p ∈ Finset.univ.erase p₀, (if fermiSeaConfig ε p then ε p else 0) ≤
      ∑ p ∈ Finset.univ.erase p₀, (if cfg p then ε p else 0) :=
    Finset.sum_le_sum fun p _ => hterm_ge p
  linarith

/-- **Discharges `hW_ann` for Theorem 8:**
    If a dressed annihilation vector `v` vanishes on all modes occupied in `cfg₀`, then
    `dressedAnnihilate v` annihilates `fockBasisVec cfg₀`. -/
theorem dressedAnnihilate_fermiSea_zero {N : ℕ} (v : Fin N → ℂ) (cfg₀ : Fin N → Bool)
    (hsupp : ∀ p : Fin N, cfg₀ p = true → v p = 0) :
    dressedAnnihilate v *ᵥ (fockBasisVec cfg₀).ofLp = 0 := by
  ext cfg
  simp only [dressedAnnihilate, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Pi.zero_apply, smul_eq_mul]
  have hterm : ∀ k : Fin N → Bool,
      (∑ p : Fin N, v p * jwAnnihilate p cfg k) * (fockBasisVec cfg₀).ofLp k = 0 := by
    intro k
    by_cases hk : k = cfg₀
    · subst hk
      have hsum : ∑ p : Fin N, v p * jwAnnihilate p cfg k = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hkp : k p = true
        · rw [hsupp p hkp, zero_mul]
        · simp [jwAnnihilate, hkp]
      rw [hsum, zero_mul]
    · have h0 : (fockBasisVec cfg₀).ofLp k = 0 := by
        simp [fockBasisVec, hk]
      rw [h0, mul_zero]
  exact Finset.sum_eq_zero fun k _ => hterm k

private lemma dressedCreate_conjTranspose {N : ℕ} (u : Fin N → ℂ) :
    (dressedCreate u)ᴴ = dressedAnnihilate (fun p => star (u p)) := by
  ext a b
  simp only [dressedCreate, dressedAnnihilate, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', star_star]

private lemma l1_le_sqrt_card_of_l2_le_one {N : ℕ} (u : Fin N → ℂ)
    (hl2 : ∑ p : Fin N, ‖u p‖ ^ 2 ≤ 1) :
    ∑ p : Fin N, ‖u p‖ ≤ Real.sqrt (N : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ => (1 : ℝ)) (fun p => ‖u p‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ p : Fin N, ‖u p‖) ^ 2 ≤ (N : ℝ) := by
    calc (∑ p : Fin N, ‖u p‖) ^ 2 ≤ (N : ℝ) * ∑ p : Fin N, ‖u p‖ ^ 2 := hcs
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg N)
      _ = (N : ℝ) := mul_one _
  calc ∑ p : Fin N, ‖u p‖ = Real.sqrt ((∑ p : Fin N, ‖u p‖) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm
    _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq

private lemma sum_mulVec_eq_zero {n ι : Type*} [Fintype n] [Fintype ι]
    (M : ι → Matrix n n ℂ) (v : n → ℂ) (h : ∀ m : ι, M m *ᵥ v = 0) :
    (∑ m : ι, M m) *ᵥ v = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Pi.zero_apply]
  have hmul : ∀ k, (∑ m : ι, M m i k) * v k = ∑ m : ι, M m i k * v k :=
    fun k => Finset.sum_mul _ _ _
  simp_rw [hmul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun m _ => congrFun (h m) i

/-- **Theorem 8 Complete Concrete Fock-Space Closure:**
    Constructs the quadratic Fermi-sea spectrum `E = fermiSeaEnergy ε`, ground state
    `i₀ = fermiSeaConfig ε`, Hermitian dressed 3-body interaction `W_dressed = W_half + W_halfᴴ`
    from `K` normalized mode tuples `(u1, u2, u3, v1, v2, v3)` whose outer operators `u1, v3`
    are supported above the Fermi sea, bare interaction `W_bare = U * W_dressed * Uᴴ`,
    and off-resonant mask `W_off = offResonantMask E Δ_min W_dressed`.
    Discharges `hgap`, `hW`, `hW_dressed`, `hu1`–`hv3`, `hW_ann`, `hQnorm`, `hQcomm`, and `hQinit`
    automatically with `B_sp = 2 * (∑ m, ‖coeff m‖) * (√N)^6`. -/
theorem theorem_eight_concrete_fock_closure
    {N K M : ℕ}
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (ε : Fin N → ℝ) {β Δ Δ_min : ℝ} (hβ : 0 ≤ β) (hΔmin : 0 < Δ_min)
    (hmode_gap : ∀ p : Fin N, Δ ≤ |ε p|)
    (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hA : ‖A_bare‖ ≤ 1) (hB : ‖B_bare‖ ≤ 1)
    (coeff : Fin K → ℂ)
    (u1 u2 u3 v1 v2 v3 : Fin K → Fin N → ℂ)
    (hu1 : ∀ m, ∑ p, ‖u1 m p‖ ^ 2 ≤ 1) (hu2 : ∀ m, ∑ p, ‖u2 m p‖ ^ 2 ≤ 1)
    (hu3 : ∀ m, ∑ p, ‖u3 m p‖ ^ 2 ≤ 1)
    (hv1 : ∀ m, ∑ p, ‖v1 m p‖ ^ 2 ≤ 1) (hv2 : ∀ m, ∑ p, ‖v2 m p‖ ^ 2 ≤ 1)
    (hv3 : ∀ m, ∑ p, ‖v3 m p‖ ^ 2 ≤ 1)
    (hu1_above : ∀ m p, ε p < 0 → u1 m p = 0)
    (hv3_above : ∀ m p, ε p < 0 → v3 m p = 0)
    (t : Fin M → ℝ) (ht : ∀ j, 0 ≤ t j) :
    let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
    let i₀ : Fin N → Bool := fermiSeaConfig ε
    let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let W_half : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      ∑ m : Fin K, coeff m •
        (dressedCreate (u1 m) * dressedCreate (u2 m) * dressedCreate (u3 m) *
         dressedAnnihilate (v1 m) * dressedAnnihilate (v2 m) * dressedAnnihilate (v3 m))
    let W_dressed := W_half + W_halfᴴ
    let W_bare := U * W_dressed * Uᴴ
    let H_bare := U * H₀_diag * Uᴴ + W_bare
    let T := ∑ j : Fin M, t j
    let W_off := offResonantMask E Δ_min W_dressed
    let W_res := W_dressed - W_off
    let B_sp : ℝ := 2 * (∑ m : Fin K, ‖coeff m‖) * (Real.sqrt (N : ℝ)) ^ 6
    let V : Fin M → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun j => fockEvol (H₀_diag + W_res) (t j)
    let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
    let A_ideal := Complex.exp (I * ((E i₀ * T : ℝ) : ℂ)) *
      @inner ℂ _ _ (fockBasisVec i₀)
        (Matrix.toEuclideanLin ((Uᴴ * A_bare * U) * gateProd M V * (Uᴴ * B_bare * U)) (fockBasisVec i₀))
    ‖G_meas_bare - A_ideal‖ ≤
      2 * β * ‖W_bare‖ +
      2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) +
      ∑ j : Fin M, (2 * (B_sp / Δ_min) + t j * ((B_sp / Δ_min) * (2 * ‖W_res‖ + B_sp))) := by
  intro E i₀ H₀_diag W_half W_dressed W_bare H_bare T W_off W_res B_sp V G_meas_bare A_ideal
  set S : ℝ := Real.sqrt (N : ℝ)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hWdr_herm : W_dressed.IsHermitian := by
    show (W_half + W_halfᴴ)ᴴ = W_half + W_halfᴴ
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hW_herm : W_bare.IsHermitian := by
    show (U * W_dressed * Uᴴ)ᴴ = U * W_dressed * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hWdr_herm.eq, Matrix.mul_assoc]
  have hconj_W : Uᴴ * W_bare * U = W_dressed := by
    calc Uᴴ * (U * W_dressed * Uᴴ) * U
        = (Uᴴ * U) * W_dressed * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = 1 * W_dressed * 1 := by rw [hU2]
      _ = W_dressed := by simp
  have hgap : ∀ i : Fin N → Bool, i ≠ i₀ → E i₀ + Δ ≤ E i :=
    fun i hi => fermiSea_energy_gap ε hmode_gap i hi
  let term : Fin K → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun m =>
    coeff m • (dressedCreate (u1 m) * dressedCreate (u2 m) * dressedCreate (u3 m) *
      dressedAnnihilate (v1 m) * dressedAnnihilate (v2 m) * dressedAnnihilate (v3 m))
  have hhalf_ann : W_half *ᵥ (fockBasisVec i₀).ofLp = 0 := by
    refine sum_mulVec_eq_zero term (fockBasisVec i₀).ofLp fun m => ?_
    dsimp only [term]
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have hv0 : dressedAnnihilate (v3 m) *ᵥ (fockBasisVec i₀).ofLp = 0 :=
      dressedAnnihilate_fermiSea_zero (v3 m) i₀ fun p hp =>
        hv3_above m p (by simpa [i₀, fermiSeaConfig] using hp)
    rw [hv0, Matrix.mulVec_zero, smul_zero]
  have hhalf_adj_ann : W_halfᴴ *ᵥ (fockBasisVec i₀).ofLp = 0 := by
    have hsum_adj : W_halfᴴ = ∑ m : Fin K, (term m)ᴴ := by
      ext a b; simp only [W_half, Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]; rfl
    rw [hsum_adj]
    refine sum_mulVec_eq_zero (fun m => (term m)ᴴ) (fockBasisVec i₀).ofLp fun m => ?_
    dsimp only [term]
    rw [Matrix.conjTranspose_smul]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.smul_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dressedCreate_conjTranspose (u1 m)]
    have hu0 : dressedAnnihilate (fun p => star (u1 m p)) *ᵥ (fockBasisVec i₀).ofLp = 0 :=
      dressedAnnihilate_fermiSea_zero _ i₀ fun p hp => by
        have := hu1_above m p (by simpa [i₀, fermiSeaConfig] using hp)
        simp [this]
    rw [hu0, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero, smul_zero]
  have hW_ann : (Uᴴ * W_bare * U) *ᵥ (fockBasisVec i₀).ofLp = 0 := by
    rw [hconj_W, Matrix.add_mulVec, hhalf_ann, hhalf_adj_ann, add_zero]
  have hterm_rc : ∀ m : Fin K,
      (∀ a, ∑ b, ‖term m a b‖ ≤ ‖coeff m‖ * S ^ 6) ∧
      (∀ b, ∑ a, ‖term m a b‖ ≤ ‖coeff m‖ * S ^ 6) := fun m =>
    three_body_dressed_row_col_l1 (coeff m)
      (dressedCreate (u1 m)) (dressedCreate (u2 m)) (dressedCreate (u3 m))
      (dressedAnnihilate (v1 m)) (dressedAnnihilate (v2 m)) (dressedAnnihilate (v3 m)) hS
      (dressedCreate_row_col_l1 (u1 m) (l1_le_sqrt_card_of_l2_le_one (u1 m) (hu1 m))).1
      (dressedCreate_row_col_l1 (u1 m) (l1_le_sqrt_card_of_l2_le_one (u1 m) (hu1 m))).2
      (dressedCreate_row_col_l1 (u2 m) (l1_le_sqrt_card_of_l2_le_one (u2 m) (hu2 m))).1
      (dressedCreate_row_col_l1 (u2 m) (l1_le_sqrt_card_of_l2_le_one (u2 m) (hu2 m))).2
      (dressedCreate_row_col_l1 (u3 m) (l1_le_sqrt_card_of_l2_le_one (u3 m) (hu3 m))).1
      (dressedCreate_row_col_l1 (u3 m) (l1_le_sqrt_card_of_l2_le_one (u3 m) (hu3 m))).2
      (dressedAnnihilate_row_col_l1 (v1 m) (l1_le_sqrt_card_of_l2_le_one (v1 m) (hv1 m))).1
      (dressedAnnihilate_row_col_l1 (v1 m) (l1_le_sqrt_card_of_l2_le_one (v1 m) (hv1 m))).2
      (dressedAnnihilate_row_col_l1 (v2 m) (l1_le_sqrt_card_of_l2_le_one (v2 m) (hv2 m))).1
      (dressedAnnihilate_row_col_l1 (v2 m) (l1_le_sqrt_card_of_l2_le_one (v2 m) (hv2 m))).2
      (dressedAnnihilate_row_col_l1 (v3 m) (l1_le_sqrt_card_of_l2_le_one (v3 m) (hv3 m))).1
      (dressedAnnihilate_row_col_l1 (v3 m) (l1_le_sqrt_card_of_l2_le_one (v3 m) (hv3 m))).2
  set B_half : ℝ := (∑ m : Fin K, ‖coeff m‖) * S ^ 6
  have hrow_half : ∀ a, ∑ b, ‖W_half a b‖ ≤ B_half := fun a => by
    calc ∑ b, ‖(∑ m : Fin K, term m) a b‖
        = ∑ b, ‖∑ m : Fin K, term m a b‖ := Finset.sum_congr rfl fun b _ => by simp [Matrix.sum_apply]
      _ ≤ ∑ b, ∑ m : Fin K, ‖term m a b‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑ m : Fin K, ∑ b, ‖term m a b‖ := Finset.sum_comm
      _ ≤ ∑ m : Fin K, ‖coeff m‖ * S ^ 6 := Finset.sum_le_sum fun m _ => (hterm_rc m).1 a
      _ = B_half := (Finset.sum_mul _ _ _).symm
  have hcol_half : ∀ b, ∑ a, ‖W_half a b‖ ≤ B_half := fun b => by
    calc ∑ a, ‖(∑ m : Fin K, term m) a b‖
        = ∑ a, ‖∑ m : Fin K, term m a b‖ := Finset.sum_congr rfl fun a _ => by simp [Matrix.sum_apply]
      _ ≤ ∑ a, ∑ m : Fin K, ‖term m a b‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑ m : Fin K, ∑ a, ‖term m a b‖ := Finset.sum_comm
      _ ≤ ∑ m : Fin K, ‖coeff m‖ * S ^ 6 := Finset.sum_le_sum fun m _ => (hterm_rc m).2 b
      _ = B_half := (Finset.sum_mul _ _ _).symm
  have hrow_dr : ∀ a, ∑ b, ‖W_dressed a b‖ ≤ B_sp := fun a => by
    calc ∑ b, ‖(W_half + W_halfᴴ) a b‖
        ≤ ∑ b, (‖W_half a b‖ + ‖W_halfᴴ a b‖) := Finset.sum_le_sum fun b _ => norm_add_le _ _
      _ = (∑ b, ‖W_half a b‖) + (∑ b, ‖W_half b a‖) := by
          rw [Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun b _ => by simp [Matrix.conjTranspose_apply]
      _ ≤ B_half + B_half := add_le_add (hrow_half a) (hcol_half a)
      _ = B_sp := by dsimp only [B_sp, B_half]; ring
  have hcol_dr : ∀ b, ∑ a, ‖W_dressed a b‖ ≤ B_sp := fun b => by
    calc ∑ a, ‖(W_half + W_halfᴴ) a b‖
        ≤ ∑ a, (‖W_half a b‖ + ‖W_halfᴴ a b‖) := Finset.sum_le_sum fun a _ => norm_add_le _ _
      _ = (∑ a, ‖W_half a b‖) + (∑ a, ‖W_half b a‖) := by
          rw [Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun a _ => by simp [Matrix.conjTranspose_apply]
      _ ≤ B_half + B_half := add_le_add (hcol_half b) (hrow_half b)
      _ = B_sp := by dsimp only [B_sp, B_half]; ring
  have hBsp_nn : 0 ≤ B_sp :=
    mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (pow_nonneg hS 6)
  have hmask := off_resonant_mask_spec E Δ_min W_dressed hWdr_herm hrow_dr hcol_dr
  have hWres_herm : W_res.IsHermitian := hWdr_herm.sub hmask.1
  have hOneNorm : ‖(1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)‖ ≤ 1 :=
    norm_unitary_le_one 1 (by simp)
  exact theorem_eight_bare_basis_rwa_assembly U hU1 hU2 E i₀ hβ hΔmin hgap
    W_bare A_bare B_bare hW_herm hA hB hW_ann t ht
    (fun _ => W_res) (fun _ => W_off) (fun _ => hWres_herm) (fun _ => hmask.1)
    (fun _ => by rw [hconj_W]; exact (sub_add_cancel W_dressed W_off).symm)
    (fun _ => B_sp) (fun _ => hBsp_nn)
    (fun _ => hmask.2.1) (fun _ => hmask.2.2.1) (fun _ => hmask.2.2.2)
    (fun _ => 1) (fun _ => hOneNorm)
    (fun _ => by simp) (by simp)

end TheoremEightConcreteClosure

/-! ## Part F: Theorem 7 Concrete Tensor-Product & Fejér-Wavepacket Closure (Zero `hcomm`, `hloc`, `htail`) -/

section TheoremSevenConcreteClosure

/-- Discrete momentum `k_m = 2π m / L` on the periodic `L`-site tight-binding ring. -/
noncomputable def ringMomentum (L : ℕ) (m : Fin L) : ℝ :=
  2 * Real.pi * (m.1 : ℝ) / (L : ℝ)

/-- Explicit `L`-site periodic tight-binding clock Hamiltonian
    `H_ring = Fᴴ diag(-2 J cos(2π m / L)) F`. -/
noncomputable def ringTightBinding (L : ℕ) (J : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (dftMatrix L)ᴴ * Matrix.diagonal (fun m => (tightBindingDisp J (ringMomentum L m) : ℂ)) * dftMatrix L

/-- Explicit linearized ballistic clock Hamiltonian
    `H_lin = Fᴴ diag(2 J (2π m / L - π/2)) F`. -/
noncomputable def ringLinearized (L : ℕ) (J : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (dftMatrix L)ᴴ * Matrix.diagonal (fun m => ((2 * J * (ringMomentum L m - Real.pi / 2) : ℝ) : ℂ)) * dftMatrix L

/-- Diagonal spatial plateau projector onto site subset `S ⊆ Fin L`. -/
def plateauProj {L : ℕ} (S : Finset (Fin L)) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal (fun x : Fin L => if x ∈ S then (1 : ℂ) else 0)

/-- Momentum-space Fejér (triangular-window) wavepacket of half-width `W` centered at
    momentum index `m₀` and initial position `x₀` on `Fin L` (no wraparound when
    `W ≤ m₀.1 + 1` and `m₀.1 + W ≤ L`). -/
noncomputable def fejerMom (L W : ℕ) (m₀ : Fin L) (x₀ : ℝ) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 fun m : Fin L =>
    ((W : ℂ)⁻¹) * ∑ a : Fin W, ∑ b : Fin W,
      if m.1 + b.1 = m₀.1 + a.1 then Complex.exp (-I * ((ringMomentum L m * x₀ : ℝ) : ℂ)) else 0

/-- Position-space Fejér wavepacket on `Fin L`: `φ = Fᴴ fejerMom`. -/
noncomputable def fejerWavepacket (L W : ℕ) (m₀ : Fin L) (x₀ : ℝ) : EuclideanSpace ℂ (Fin L) :=
  Matrix.toEuclideanLin (dftMatrix L)ᴴ (fejerMom L W m₀ x₀)

private lemma norm_geom_sum_unit_le {W : ℕ} {ω : ℂ} (hω : ‖ω‖ = 1) (hωne : ω ≠ 1) :
    ‖∑ a : Fin W, ω ^ a.1‖ ≤ 2 / ‖ω - 1‖ := by
  rw [Fin.sum_univ_eq_sum_range (fun a => ω ^ a) W, geom_sum_eq hωne, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖ω ^ W - 1‖ ≤ ‖ω ^ W‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖ω‖ ^ W + 1 := by rw [norm_pow, norm_one]
    _ = 2 := by rw [hω, one_pow]; norm_num

/-- **Discharges `htail` for Theorem 7:**
    Under the exact linearized ballistic clock `ringLinearized L J` on `Fin L`, the Fejér
    wavepacket `fejerWavepacket L W m₀ x₀` has spatial tail outside any plateau `S` satisfying
    the phase separation `δ_min ≤ ‖cexp(I * 2π(x - x₀ - 2 J s)/L) - 1‖` bounded explicitly by
    `4 / (W * δ_min^2)`. -/
theorem fejer_tail_bound {L W : ℕ} (hL : 0 < L) (hW : 0 < W)
    (m₀ : Fin L) (hm_lo : W ≤ m₀.1 + 1) (hm_hi : m₀.1 + W ≤ L)
    (x₀ J s δ_min : ℝ) (hδ : 0 < δ_min) (S : Finset (Fin L))
    (hsep : ∀ x : Fin L, x ∉ S →
      δ_min ≤ ‖Complex.exp (I * ((2 * Real.pi * ((x.1 : ℝ) - x₀ - 2 * J * s) / (L : ℝ) : ℝ) : ℂ)) - 1‖) :
    ‖Matrix.toEuclideanLin ((1 - plateauProj S) * fockEvol (ringLinearized L J) s)
        (fejerWavepacket L W m₀ x₀)‖ ≤ 4 / ((W : ℝ) * δ_min ^ 2) := by
  have hU := dftMatrix_unitary hL
  have hU_conj : fockEvol (ringLinearized L J) s =
      (dftMatrix L)ᴴ *
        Matrix.diagonal (fun m => Complex.exp (-I * ((s * (2 * J * (ringMomentum L m - Real.pi / 2)) : ℝ) : ℂ))) *
        dftMatrix L := by
    unfold ringLinearized
    have h := fockEvol_unitary_conj (dftMatrix L)ᴴ
      (Matrix.diagonal (fun m => ((2 * J * (ringMomentum L m - Real.pi / 2) : ℝ) : ℂ)))
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU.2)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU.1) s
    simp only [Matrix.conjTranspose_conjTranspose] at h
    rw [h, fockEvol_diagonal]
  set D_lin : Matrix (Fin L) (Fin L) ℂ :=
    Matrix.diagonal (fun m => Complex.exp (-I * ((s * (2 * J * (ringMomentum L m - Real.pi / 2)) : ℝ) : ℂ)))
  have hev_eq : Matrix.toEuclideanLin (fockEvol (ringLinearized L J) s) (fejerWavepacket L W m₀ x₀) =
      Matrix.toEuclideanLin ((dftMatrix L)ᴴ * D_lin) (fejerMom L W m₀ x₀) := by
    unfold fejerWavepacket
    rw [hU_conj, ← toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.mul_assoc, hU.1, Matrix.mul_one]
  rw [toEuclideanLin_mul_apply, hev_eq]
  rw [EuclideanSpace.norm_eq]
  have hcomp_bound : ∀ x : Fin L,
      ‖Matrix.toEuclideanLin (1 - plateauProj S)
          (Matrix.toEuclideanLin ((dftMatrix L)ᴴ * D_lin) (fejerMom L W m₀ x₀)) x‖ ≤
        4 / (Real.sqrt (L : ℝ) * (W : ℝ) * δ_min ^ 2) := by
    intro x
    by_cases hxS : x ∈ S
    · have h0 : Matrix.toEuclideanLin (1 - plateauProj S)
          (Matrix.toEuclideanLin ((dftMatrix L)ᴴ * D_lin) (fejerMom L W m₀ x₀)) x = 0 := by
        change ((1 - plateauProj S) *ᵥ _) x = 0
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, plateauProj, Matrix.mulVec_diagonal]
        simp [hxS]
      rw [h0, norm_zero]
      positivity
    · have h1 : Matrix.toEuclideanLin (1 - plateauProj S)
          (Matrix.toEuclideanLin ((dftMatrix L)ᴴ * D_lin) (fejerMom L W m₀ x₀)) x =
          Matrix.toEuclideanLin ((dftMatrix L)ᴴ * D_lin) (fejerMom L W m₀ x₀) x := by
        change ((1 - plateauProj S) *ᵥ _) x = _
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, plateauProj, Matrix.mulVec_diagonal]
        simp [hxS]
      rw [h1]
      set θ : ℝ := 2 * Real.pi * ((x.1 : ℝ) - x₀ - 2 * J * s) / (L : ℝ)
      set ω : ℂ := Complex.exp (I * (θ : ℂ))
      have hω_norm : ‖ω‖ = 1 := by
        dsimp only [ω]
        rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring]
        exact Complex.norm_exp_ofReal_mul_I θ
      have hω_sub : δ_min ≤ ‖ω - 1‖ := hsep x hxS
      have hω_ne : ω ≠ 1 := by
        intro heq; rw [heq, sub_self, norm_zero] at hω_sub; linarith
      have hexact : Matrix.toEuclideanLin ((dftMatrix L)ᴴ * D_lin) (fejerMom L W m₀ x₀) x =
          ((Real.sqrt (L : ℝ) : ℂ)⁻¹) * ((W : ℂ)⁻¹) *
            Complex.exp (I * ((J * Real.pi * s + (m₀.1 : ℝ) * θ : ℝ) : ℂ)) *
            (∑ a : Fin W, ω ^ a.1) * (∑ b : Fin W, (star ω) ^ b.1) := by
        change (((dftMatrix L)ᴴ * D_lin) *ᵥ (fejerMom L W m₀ x₀).ofLp) x = _
        rw [← Matrix.mulVec_mulVec]
        change (∑ m : Fin L, (dftMatrix L)ᴴ x m * (D_lin *ᵥ (fejerMom L W m₀ x₀).ofLp) m) = _
        simp only [D_lin, Matrix.mulVec_diagonal, Matrix.conjTranspose_apply, dftMatrix, Matrix.of_apply,
          fejerMom, WithLp.ofLp_toLp, star_mul', star_inv₀,
          Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
        have hconj_m : ∀ m : Fin L,
            starRingEnd ℂ (-I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) =
            I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ) := fun m => by
          rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
        have hinner : ∀ m : Fin L,
            ((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
              Complex.exp (starRingEnd ℂ (-I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ))) *
              (Complex.exp (-I * ((s * (2 * J * (ringMomentum L m - Real.pi / 2)) : ℝ) : ℂ)) *
                (((W : ℂ)⁻¹) * ∑ a : Fin W, ∑ b : Fin W,
                  if m.1 + b.1 = m₀.1 + a.1 then Complex.exp (-I * ((ringMomentum L m * x₀ : ℝ) : ℂ)) else 0)) =
            ((Real.sqrt (L : ℝ) : ℂ)⁻¹) * ((W : ℂ)⁻¹) *
              ∑ a : Fin W, ∑ b : Fin W,
                if m.1 + b.1 = m₀.1 + a.1 then
                  Complex.exp (I * ((J * Real.pi * s + (m.1 : ℝ) * θ : ℝ) : ℂ))
                else 0 := by
          intro m
          rw [hconj_m m]
          calc ((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
                  Complex.exp (I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
                  (Complex.exp (-I * ((s * (2 * J * (ringMomentum L m - Real.pi / 2)) : ℝ) : ℂ)) *
                    (((W : ℂ)⁻¹) * ∑ a : Fin W, ∑ b : Fin W,
                      if m.1 + b.1 = m₀.1 + a.1 then Complex.exp (-I * ((ringMomentum L m * x₀ : ℝ) : ℂ)) else 0))
              = ((Real.sqrt (L : ℝ) : ℂ)⁻¹) * ((W : ℂ)⁻¹) *
                  ∑ a : Fin W, ∑ b : Fin W,
                    (Complex.exp (I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
                      Complex.exp (-I * ((s * (2 * J * (ringMomentum L m - Real.pi / 2)) : ℝ) : ℂ))) *
                    (if m.1 + b.1 = m₀.1 + a.1 then Complex.exp (-I * ((ringMomentum L m * x₀ : ℝ) : ℂ)) else 0) := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
            _ = ((Real.sqrt (L : ℝ) : ℂ)⁻¹) * ((W : ℂ)⁻¹) *
                  ∑ a : Fin W, ∑ b : Fin W,
                    if m.1 + b.1 = m₀.1 + a.1 then
                      Complex.exp (I * ((J * Real.pi * s + (m.1 : ℝ) * θ : ℝ) : ℂ))
                    else 0 := by
                congr 1
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                split_ifs
                · rw [← Complex.exp_add, ← Complex.exp_add]
                  congr 1; unfold ringMomentum θ; push_cast; ring
                · ring
        rw [Finset.sum_congr rfl fun m _ => hinner m, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hswap : ∀ a : Fin W,
            ∑ m : Fin L, ∑ b : Fin W,
              (if m.1 + b.1 = m₀.1 + a.1 then
                Complex.exp (I * ((J * Real.pi * s + (m.1 : ℝ) * θ : ℝ) : ℂ)) else 0) =
            ∑ b : Fin W,
              Complex.exp (I * ((J * Real.pi * s + (((m₀.1 : ℝ) + (a.1 : ℝ) - (b.1 : ℝ)) * θ) : ℝ) : ℂ)) := by
          intro a
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hlt : m₀.1 + a.1 - b.1 < L := by omega
          have hge : b.1 ≤ m₀.1 + a.1 := by omega
          let m_ab : Fin L := ⟨m₀.1 + a.1 - b.1, hlt⟩
          rw [Finset.sum_eq_single m_ab]
          · have heq : m_ab.1 + b.1 = m₀.1 + a.1 := Nat.sub_add_cancel hge
            simp only [heq, ↓reduceIte]
            congr 2
            have hm_cast : (m_ab.1 : ℝ) = (m₀.1 : ℝ) + (a.1 : ℝ) - (b.1 : ℝ) := by
              change ((m₀.1 + a.1 - b.1 : ℕ) : ℝ) = _
              rw [Nat.cast_sub hge, Nat.cast_add]
            rw [hm_cast]
          · intro m _ hmne
            have hne : m.1 + b.1 ≠ m₀.1 + a.1 := by
              intro h; apply hmne; apply Fin.ext; dsimp [m_ab]; omega
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun a _ => hswap a]
        have hfact : ∑ a : Fin W, ∑ b : Fin W,
            Complex.exp (I * ((J * Real.pi * s + (((m₀.1 : ℝ) + (a.1 : ℝ) - (b.1 : ℝ)) * θ) : ℝ) : ℂ)) =
            Complex.exp (I * ((J * Real.pi * s + (m₀.1 : ℝ) * θ : ℝ) : ℂ)) *
              (∑ a : Fin W, ω ^ a.1) * (∑ b : Fin W, (star ω) ^ b.1) := by
          conv_rhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hωa : ω ^ a.1 = Complex.exp (I * (((a.1 : ℝ) * θ : ℝ) : ℂ)) := by
            rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
          have hωb : (star ω) ^ b.1 = Complex.exp (-I * (((b.1 : ℝ) * θ : ℝ) : ℂ)) := by
            have hstarω : star ω = Complex.exp (-I * (θ : ℂ)) := by
              simp only [ω, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
                Complex.conj_ofReal, neg_mul]
            rw [hstarω, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
          rw [hωa, hωb, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hfact]; simp only [Complex.star_def]; ring
      rw [hexact]
      have hphase1 : ‖Complex.exp (I * ((J * Real.pi * s + (m₀.1 : ℝ) * θ : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm I]; exact Complex.norm_exp_ofReal_mul_I _
      have hstar_norm : ‖star ω‖ = 1 := by simp [hω_norm]
      have hstar_ne : star ω ≠ 1 := by
        intro h; apply hω_ne
        have := congrArg star h; simpa using this
      have hstar_sub : ‖star ω - 1‖ = ‖ω - 1‖ := by
        have : star (ω - 1) = star ω - 1 := by simp
        rw [← this, norm_star]
      have hga := norm_geom_sum_unit_le (W := W) hω_norm hω_ne
      have hgb : ‖∑ b : Fin W, (star ω) ^ b.1‖ ≤ 2 / ‖ω - 1‖ := by
        rw [← hstar_sub]
        exact norm_geom_sum_unit_le (W := W) hstar_norm hstar_ne
      have hga' : ‖∑ a : Fin W, ω ^ a.1‖ ≤ 2 / δ_min :=
        le_trans hga (div_le_div_of_nonneg_left (by norm_num) hδ hω_sub)
      have hgb' : ‖∑ b : Fin W, (star ω) ^ b.1‖ ≤ 2 / δ_min :=
        le_trans hgb (div_le_div_of_nonneg_left (by norm_num) hδ hω_sub)
      simp only [norm_mul, norm_inv, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        hphase1, mul_one]
      have hprod : ‖∑ a : Fin W, ω ^ a.1‖ * ‖∑ b : Fin W, (star ω) ^ b.1‖ ≤ (2 / δ_min) * (2 / δ_min) :=
        mul_le_mul hga' hgb' (norm_nonneg _) (by positivity)
      calc (Real.sqrt (L : ℝ))⁻¹ * (W : ℝ)⁻¹ * ‖∑ a : Fin W, ω ^ a.1‖ * ‖∑ b : Fin W, (star ω) ^ b.1‖
          = (Real.sqrt (L : ℝ))⁻¹ * (W : ℝ)⁻¹ * (‖∑ a : Fin W, ω ^ a.1‖ * ‖∑ b : Fin W, (star ω) ^ b.1‖) := by ring
        _ ≤ (Real.sqrt (L : ℝ))⁻¹ * (W : ℝ)⁻¹ * ((2 / δ_min) * (2 / δ_min)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 4 / (Real.sqrt (L : ℝ) * (W : ℝ) * δ_min ^ 2) := by field_simp; ring
  have hsum_sq :
      ∑ x : Fin L,
        ‖Matrix.toEuclideanLin (1 - plateauProj S)
            (Matrix.toEuclideanLin ((dftMatrix L)ᴴ * D_lin) (fejerMom L W m₀ x₀)) x‖ ^ 2 ≤
        (4 / ((W : ℝ) * δ_min ^ 2)) ^ 2 := by
    calc ∑ x : Fin L,
            ‖Matrix.toEuclideanLin (1 - plateauProj S)
                (Matrix.toEuclideanLin ((dftMatrix L)ᴴ * D_lin) (fejerMom L W m₀ x₀)) x‖ ^ 2
        ≤ ∑ _x : Fin L, (4 / (Real.sqrt (L : ℝ) * (W : ℝ) * δ_min ^ 2)) ^ 2 :=
            Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hcomp_bound x) 2
      _ = (L : ℝ) * (4 / (Real.sqrt (L : ℝ) * (W : ℝ) * δ_min ^ 2)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = (4 / ((W : ℝ) * δ_min ^ 2)) ^ 2 := by
            have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
            have hLsq : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt (le_of_lt hLpos)
            have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
            have hWne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hW)
            have hδne : δ_min ≠ 0 := ne_of_gt hδ
            rw [div_pow, mul_pow, mul_pow, hLsq]
            field_simp [hLne, hWne, hδne]
  calc Real.sqrt (∑ x : Fin L,
          ‖Matrix.toEuclideanLin (1 - plateauProj S)
              (Matrix.toEuclideanLin ((dftMatrix L)ᴴ * D_lin) (fejerMom L W m₀ x₀)) x‖ ^ 2)
      ≤ Real.sqrt ((4 / ((W : ℝ) * δ_min ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsum_sq
    _ = 4 / ((W : ℝ) * δ_min ^ 2) := Real.sqrt_sq (by positivity)

private lemma kronecker_conjTranspose {α β : Type*}
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (Matrix.kroneckerMap (· * ·) A B)ᴴ = Matrix.kroneckerMap (· * ·) Aᴴ Bᴴ := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp [Matrix.conjTranspose_apply, star_mul']

private lemma norm_kron_vec {α β : Type*} [Fintype α] [Fintype β]
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    ‖WithLp.toLp 2 (fun p : α × β => u p.1 * v p.2)‖ = ‖u‖ * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [mul_pow]

/-- **Theorem 7 Complete Concrete Tensor-Product & Fejér-Wavepacket Plateau Closure:**
    Constructs the concrete tensor-product clock+data Hamiltonian on `Fin L × D` with
    `H_clk = ringTightBinding L J ⊗ₖ I_D`, `H_gate j = I_L ⊗ₖ G j`, pairwise disjoint
    plateau projectors `P_tot (S i) = plateauProj (S i) ⊗ₖ I_D`, and
    `H_tot = H_clk + ∑ i, plateauProj (S i) ⊗ₖ G i`, acting on the explicit tensor-product
    Fejér wavepacket `fejerWavepacket L W m₀ x₀ ⊗ φ_data`.
    Discharges `hcomm`, `hPcomm`, `hPnorm`, `hloc`, and `htail` automatically! -/
theorem theorem_seven_concrete_tensor_plateau_closure
    {L W M : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (hL : 0 < L) (hW : 0 < W)
    (m₀ : Fin L) (hm_lo : W ≤ m₀.1 + 1) (hm_hi : m₀.1 + W ≤ L)
    (x₀ J t δ_min : ℝ) (hJ : 0 ≤ J) (ht : 0 ≤ t) (hδ : 0 < δ_min)
    (S : Fin M → Finset (Fin L)) (hdisj : ∀ i j : Fin M, i ≠ j → Disjoint (S i) (S j))
    (G : Fin M → Matrix D D ℂ) (hGherm : ∀ i : Fin M, (G i).IsHermitian)
    (j : Fin M)
    (hsep : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x : Fin L, x ∉ S j →
      δ_min ≤ ‖Complex.exp (I * ((2 * Real.pi * ((x.1 : ℝ) - x₀ - 2 * J * s) / (L : ℝ) : ℝ) : ℂ)) - 1‖)
    (φ_data : EuclideanSpace ℂ D) (hφ : ‖φ_data‖ ≤ 1) :
    let H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ)
    let H_gate := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j)
    let H_tot := H_clk + ∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)
    let ψ : EuclideanSpace ℂ (Fin L × D) :=
      WithLp.toLp 2 (fun p : Fin L × D => fejerWavepacket L W m₀ x₀ p.1 * φ_data p.2)
    let U_tot := Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ)
    let disp_rms := Real.sqrt (∑ p : Fin L × D,
      |ringMomentum L p.1 - Real.pi / 2| ^ 6 * ‖Matrix.toEuclideanLin U_tot ψ p‖ ^ 2)
    ‖Matrix.toEuclideanLin (fockEvol H_tot t - fockEvol H_clk t * fockEvol H_gate t) ψ‖ ≤
      t * ‖H_tot - (H_clk + H_gate)‖ * (4 / ((W : ℝ) * δ_min ^ 2) + (J * t / 3) * disp_rms) := by
  intro H_clk H_gate H_tot ψ U_tot disp_rms
  have hU_dft := dftMatrix_unitary hL
  have hUtot_1 : U_tot * U_totᴴ = 1 := by
    simp only [U_tot, kronecker_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU_dft.1, Matrix.mul_one, Matrix.one_kronecker_one]
  have hUtot_2 : U_totᴴ * U_tot = 1 := by
    simp only [U_tot, kronecker_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU_dft.2, Matrix.mul_one, Matrix.one_kronecker_one]
  have hHclk_eq : H_clk =
      U_totᴴ * Matrix.diagonal (fun p : Fin L × D => (tightBindingDisp J (ringMomentum L p.1) : ℂ)) * U_tot := by
    have hdiag : Matrix.diagonal (fun p : Fin L × D => (tightBindingDisp J (ringMomentum L p.1) : ℂ)) =
        Matrix.kroneckerMap (· * ·)
          (Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)))
          (1 : Matrix D D ℂ) := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
    rw [hdiag]
    simp only [H_clk, ringTightBinding, U_tot, kronecker_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  let H_lin := Matrix.kroneckerMap (· * ·) (ringLinearized L J) (1 : Matrix D D ℂ)
  have hHlin_eq : H_lin =
      U_totᴴ * Matrix.diagonal (fun p : Fin L × D => ((2 * J * (ringMomentum L p.1 - Real.pi / 2) : ℝ) : ℂ)) * U_tot := by
    have hdiag : Matrix.diagonal (fun p : Fin L × D => ((2 * J * (ringMomentum L p.1 - Real.pi / 2) : ℝ) : ℂ)) =
        Matrix.kroneckerMap (· * ·)
          (Matrix.diagonal (fun m : Fin L => ((2 * J * (ringMomentum L m - Real.pi / 2) : ℝ) : ℂ)))
          (1 : Matrix D D ℂ) := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
    rw [hdiag]
    simp only [H_lin, ringLinearized, U_tot, kronecker_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hHclk_herm : H_clk.IsHermitian := by
    rw [hHclk_eq]
    show (U_totᴴ * _ * U_tot)ᴴ = U_totᴴ * _ * U_tot
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    congr 2; ext a b; by_cases h : a = b <;> simp [h, Ne.symm]
  have hHgate_herm : H_gate.IsHermitian := by
    show H_gateᴴ = H_gate
    simp only [H_gate, kronecker_conjTranspose, Matrix.conjTranspose_one, (hGherm j).eq]
  have hHtot_herm : H_tot.IsHermitian := by
    refine hHclk_herm.add ?_
    show (∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i))ᴴ = _
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul']
    have hP_herm : star (plateauProj (S i) b1 a1) = plateauProj (S i) a1 b1 := by
      by_cases h : a1 = b1
      · subst h; by_cases hx : a1 ∈ S i <;> simp [plateauProj, hx]
      · simp [plateauProj, h, Ne.symm h]
    have hG_herm : star (G i b2 a2) = G i a2 b2 := congrFun (congrFun (hGherm i).eq a2) b2
    rw [hP_herm, hG_herm, mul_comm]
  let P_tot := Matrix.kroneckerMap (· * ·) (plateauProj (S j)) (1 : Matrix D D ℂ)
  have hPnorm : ‖1 - P_tot‖ ≤ 1 := by
    refine le_trans (schur_test_opNorm_le (1 - P_tot) (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
    · intro ⟨a1, a2⟩
      have hdiag : ∀ p : Fin L × D,
          (1 - P_tot) (a1, a2) p = if p = (a1, a2) then (if a1 ∈ S j then 0 else 1) else 0 := by
        rintro ⟨b1, b2⟩
        by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2
        · subst h1; subst h2; by_cases hx : a1 ∈ S j <;> simp [P_tot, plateauProj, hx]
        · simp [P_tot, plateauProj, h1, h2, Ne.symm, Prod.ext_iff]
        · simp [P_tot, plateauProj, h1, h2, Ne.symm, Prod.ext_iff]
        · simp [P_tot, plateauProj, h1, h2, Ne.symm, Prod.ext_iff]
      rw [Finset.sum_eq_single (a1, a2)]
      · rw [hdiag (a1, a2)]; split_ifs <;> simp
      · intro p _ hp; rw [hdiag p]; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ⟨b1, b2⟩
      have hdiag : ∀ p : Fin L × D,
          (1 - P_tot) p (b1, b2) = if p = (b1, b2) then (if b1 ∈ S j then 0 else 1) else 0 := by
        rintro ⟨a1, a2⟩
        by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2
        · subst h1; subst h2; by_cases hx : a1 ∈ S j <;> simp [P_tot, plateauProj, hx]
        · simp [P_tot, plateauProj, h1, h2, Ne.symm, Prod.ext_iff]
        · simp [P_tot, plateauProj, h1, h2, Ne.symm, Prod.ext_iff]
        · simp [P_tot, plateauProj, h1, h2, Ne.symm, Prod.ext_iff]
      rw [Finset.sum_eq_single (b1, b2)]
      · rw [hdiag (b1, b2)]; split_ifs <;> simp
      · intro p _ hp; rw [hdiag p]; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hcomm : H_clk * H_gate = H_gate * H_clk := by
    simp only [H_clk, H_gate, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hPcomm : P_tot * H_gate = H_gate * P_tot := by
    simp only [P_tot, H_gate, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hloc : (H_tot - (H_clk + H_gate)) * P_tot = 0 := by
    have hsub : H_tot - (H_clk + H_gate) =
        (∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)) - H_gate := by
      dsimp only [H_tot]; abel
    rw [hsub, Matrix.sub_mul, Finset.sum_mul]
    have hsum : ∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i) * P_tot =
        H_gate * P_tot := by
      rw [Finset.sum_eq_single j]
      · simp only [P_tot, H_gate, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        congr 1; ext a b
        by_cases hab : a = b
        · subst hab; by_cases ha : a ∈ S j <;> simp [plateauProj, ha]
        · simp [plateauProj, Matrix.mul_diagonal, hab]
      · intro i _ hij
        simp only [P_tot, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        have hzero : plateauProj (S i) * plateauProj (S j) = 0 := by
          ext a b
          simp only [plateauProj, Matrix.diagonal_mul_diagonal, Matrix.zero_apply]
          by_cases hab : a = b
          · subst hab
            by_cases hi : a ∈ S i
            · have hj : a ∉ S j := Finset.disjoint_left.mp (hdisj i j hij) hi
              simp [hj]
            · simp [hi]
          · simp [hab]
        rw [hzero]; ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, sub_self]
  have htail : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖Matrix.toEuclideanLin ((1 - P_tot) * fockEvol H_lin s) ψ‖ ≤ 4 / ((W : ℝ) * δ_min ^ 2) := by
    intro s hs
    have hfock_lin : fockEvol H_lin s =
        Matrix.kroneckerMap (· * ·) (fockEvol (ringLinearized L J) s) (1 : Matrix D D ℂ) := by
      rw [hHlin_eq]
      have h1 := fockEvol_unitary_conj U_totᴴ
        (Matrix.diagonal (fun p : Fin L × D => ((2 * J * (ringMomentum L p.1 - Real.pi / 2) : ℝ) : ℂ)))
        (by simpa [Matrix.conjTranspose_conjTranspose] using hUtot_2)
        (by simpa [Matrix.conjTranspose_conjTranspose] using hUtot_1) s
      simp only [Matrix.conjTranspose_conjTranspose] at h1
      rw [h1, fockEvol_diagonal]
      have h2 := fockEvol_unitary_conj (dftMatrix L)ᴴ
        (Matrix.diagonal (fun m : Fin L => ((2 * J * (ringMomentum L m - Real.pi / 2) : ℝ) : ℂ)))
        (by simpa [Matrix.conjTranspose_conjTranspose] using hU_dft.2)
        (by simpa [Matrix.conjTranspose_conjTranspose] using hU_dft.1) s
      simp only [Matrix.conjTranspose_conjTranspose] at h2
      rw [show ringLinearized L J = (dftMatrix L)ᴴ *
          Matrix.diagonal (fun m : Fin L => ((2 * J * (ringMomentum L m - Real.pi / 2) : ℝ) : ℂ)) *
          dftMatrix L from rfl, h2, fockEvol_diagonal]
      have hdiag : Matrix.diagonal (fun p : Fin L × D =>
            Complex.exp (-I * ((s * (2 * J * (ringMomentum L p.1 - Real.pi / 2)) : ℝ) : ℂ))) =
          Matrix.kroneckerMap (· * ·)
            (Matrix.diagonal (fun m : Fin L =>
              Complex.exp (-I * ((s * (2 * J * (ringMomentum L m - Real.pi / 2)) : ℝ) : ℂ))))
            (1 : Matrix D D ℂ) := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
      rw [hdiag]
      simp only [U_tot, kronecker_conjTranspose, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hprod_mat : (1 - P_tot) * fockEvol H_lin s =
        Matrix.kroneckerMap (· * ·) ((1 - plateauProj (S j)) * fockEvol (ringLinearized L J) s)
          (1 : Matrix D D ℂ) := by
      have h1P : 1 - P_tot = Matrix.kroneckerMap (· * ·) (1 - plateauProj (S j)) (1 : Matrix D D ℂ) := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [P_tot, h1, h2]
      rw [h1P, hfock_lin, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hvec : Matrix.toEuclideanLin ((1 - P_tot) * fockEvol H_lin s) ψ =
        WithLp.toLp 2 (fun p : Fin L × D =>
          Matrix.toEuclideanLin ((1 - plateauProj (S j)) * fockEvol (ringLinearized L J) s)
            (fejerWavepacket L W m₀ x₀) p.1 * φ_data p.2) := by
      rw [hprod_mat]
      ext ⟨a1, a2⟩
      change (Matrix.kroneckerMap (· * ·) ((1 - plateauProj (S j)) * fockEvol (ringLinearized L J) s)
          (1 : Matrix D D ℂ) *ᵥ ψ.ofLp) (a1, a2) = _
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, ψ]
      rw [Fintype.sum_prod_type]
      change (∑ x : Fin L, ∑ y : D, _ * _ * (_ * _)) =
        (∑ x : Fin L, _ * _) * _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_eq_single a2]
      · simp
        ring
      · intro b2 _ hb2; simp [Ne.symm hb2]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hvec, norm_kron_vec]
    calc ‖Matrix.toEuclideanLin ((1 - plateauProj (S j)) * fockEvol (ringLinearized L J) s)
            (fejerWavepacket L W m₀ x₀)‖ * ‖φ_data‖
        ≤ (4 / ((W : ℝ) * δ_min ^ 2)) * 1 :=
          mul_le_mul (fejer_tail_bound hL hW m₀ hm_lo hm_hi x₀ J s δ_min hδ (S j) (hsep s hs))
            hφ (norm_nonneg _) (by positivity)
      _ = 4 / ((W : ℝ) * δ_min ^ 2) := mul_one _
  exact theorem_seven_tight_binding_plateau_closure U_tot hUtot_1 hUtot_2
    (fun p : Fin L × D => ringMomentum L p.1) hJ ht H_tot H_gate P_tot
    hHtot_herm hHgate_herm hPnorm hPcomm ψ H_clk H_lin hHclk_eq hHlin_eq hcomm hloc htail

end TheoremSevenConcreteClosure

/-! ## Part G: Concrete Nearest-Neighbor Ring Multi-Gate Closure (Theorem 7) and Concrete Circuit BQP Decision Closure (Theorem 8) -/

section ConcreteMultiGateAndCircuitClosure

private lemma dft_orthogonality_sum {L : ℕ} (hL : 0 < L) (k : ℤ) :
    (∑ m : Fin L, Complex.exp (I * ((2 * Real.pi * (m.1 : ℝ) * (k : ℝ) / (L : ℝ) : ℝ) : ℂ))) =
      if (L : ℤ) ∣ k then (L : ℂ) else 0 := by
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (L : ℝ)
  set ω : ℂ := Complex.exp (I * (θ : ℂ))
  have hterm : ∀ m : Fin L,
      Complex.exp (I * ((2 * Real.pi * (m.1 : ℝ) * (k : ℝ) / (L : ℝ) : ℝ) : ℂ)) = ω ^ m.1 := by
    intro m
    dsimp only [ω, θ]
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, hq⟩
    have hω1 : ω = 1 := by
      dsimp only [ω, θ]
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
      have hθ : 2 * Real.pi * (k : ℝ) / (L : ℝ) = (q : ℝ) * (2 * Real.pi) := by
        have hk : (k : ℝ) = (L : ℝ) * (q : ℝ) := by exact_mod_cast hq
        rw [hk]; field_simp [hLne]
      rw [hθ]
      have : I * (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (q : ℤ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hω1]
  · have hωne : ω ≠ 1 := by
      intro hω1
      apply hdvd
      dsimp only [ω, θ] at hω1
      rw [show I * ((2 * Real.pi * (k : ℝ) / (L : ℝ) : ℝ) : ℂ) =
          (((2 * Real.pi * (k : ℝ) / (L : ℝ) : ℝ) : ℂ) * I) by ring] at hω1
      rw [Complex.exp_eq_one_iff] at hω1
      rcases hω1 with ⟨q, hq⟩
      have hre := congrArg Complex.im hq
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul, sub_zero] at hre
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
      have hkq : (k : ℝ) = (L : ℝ) * (q : ℝ) := by
        have : 2 * Real.pi * (k : ℝ) = (q : ℝ) * (2 * Real.pi) * (L : ℝ) := by
          have := (div_eq_iff hLne).mp hre
          linarith
        nlinarith [Real.pi_pos]
      refine ⟨q, ?_⟩
      exact_mod_cast hkq
    have hpow : ω ^ L = 1 := by
      dsimp only [ω, θ]
      rw [← Complex.exp_natCast_mul]
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
      have : (L : ℂ) * (I * ((2 * Real.pi * (k : ℝ) / (L : ℝ) : ℝ) : ℂ)) =
          (k : ℤ) * (2 * Real.pi * I) := by
        have hLneC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
        push_cast; field_simp [hLneC]
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hgeom : (∑ m : Fin L, ω ^ m.1) * (ω - 1) = ω ^ L - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun m => ω ^ m) L]
      exact geom_sum_mul ω L
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωne)

/-- **Concrete Real-Space 1D Nearest-Neighbor Ring Clock:**
    Proves that `ringTightBinding L J` (defined via the unitary DFT) is literally the
    real-space nearest-neighbor tight-binding hopping matrix `-J (δ_{x+1,y} + δ_{y+1,x})`
    on the cyclic ring `Fin L` for every `L ≥ 3`. -/
theorem ringTightBinding_eq_nn_hopping {L : ℕ} (hL3 : 3 ≤ L) (J : ℝ) (x y : Fin L) :
    ringTightBinding L J x y =
      -(J : ℂ) * ((if (x.1 + 1) % L = y.1 then 1 else 0) +
                  (if (y.1 + 1) % L = x.1 then 1 else 0)) := by
  have hL : 0 < L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLneC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
  unfold ringTightBinding
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply, dftMatrix,
    Matrix.of_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  have hconj : ∀ m : Fin L,
      starRingEnd ℂ (-I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) =
      I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ) := fun m => by
    rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hterm : ∀ m : Fin L,
      ((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
        Complex.exp (starRingEnd ℂ (-I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ))) *
        ((tightBindingDisp J (ringMomentum L m) : ℂ) *
          (((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
            Complex.exp (-I * ((2 * Real.pi * (m.1 : ℝ) * (y.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)))) =
      (-(J : ℂ) * (L : ℂ)⁻¹) *
        (Complex.exp (I * ((2 * Real.pi * (m.1 : ℝ) * (((x.1 : ℤ) - (y.1 : ℤ) + 1 : ℤ) : ℝ) / (L : ℝ) : ℝ) : ℂ)) +
         Complex.exp (I * ((2 * Real.pi * (m.1 : ℝ) * (((x.1 : ℤ) - (y.1 : ℤ) - 1 : ℤ) : ℝ) / (L : ℝ) : ℝ) : ℂ))) := by
    intro m
    rw [hconj m]
    have hsqrt_mul : ((Real.sqrt (L : ℝ) : ℂ)⁻¹) * ((Real.sqrt (L : ℝ) : ℂ)⁻¹) = (L : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hLpos)]
      push_cast; rfl
    have hcos : (tightBindingDisp J (ringMomentum L m) : ℂ) =
        -(J : ℂ) * (Complex.exp (I * ((ringMomentum L m : ℝ) : ℂ)) +
                    Complex.exp (-I * ((ringMomentum L m : ℝ) : ℂ))) := by
      unfold tightBindingDisp
      push_cast
      rw [Complex.cos]
      have h1 : ((ringMomentum L m : ℝ) : ℂ) * I = I * ((ringMomentum L m : ℝ) : ℂ) := mul_comm _ _
      have h2 : -((ringMomentum L m : ℝ) : ℂ) * I = -I * ((ringMomentum L m : ℝ) : ℂ) := by ring
      rw [h1, h2]; ring
    rw [hcos]
    calc ((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
            Complex.exp (I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
            ((-(J : ℂ) * (Complex.exp (I * ((ringMomentum L m : ℝ) : ℂ)) +
              Complex.exp (-I * ((ringMomentum L m : ℝ) : ℂ)))) *
            (((Real.sqrt (L : ℝ) : ℂ)⁻¹) *
              Complex.exp (-I * ((2 * Real.pi * (m.1 : ℝ) * (y.1 : ℝ) / (L : ℝ) : ℝ) : ℂ))))
        = (-(J : ℂ) * (((Real.sqrt (L : ℝ) : ℂ)⁻¹) * ((Real.sqrt (L : ℝ) : ℂ)⁻¹))) *
            (Complex.exp (I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
             Complex.exp (-I * ((2 * Real.pi * (m.1 : ℝ) * (y.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
             Complex.exp (I * ((ringMomentum L m : ℝ) : ℂ)) +
             Complex.exp (I * ((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
             Complex.exp (-I * ((2 * Real.pi * (m.1 : ℝ) * (y.1 : ℝ) / (L : ℝ) : ℝ) : ℂ)) *
             Complex.exp (-I * ((ringMomentum L m : ℝ) : ℂ))) := by ring
      _ = (-(J : ℂ) * (L : ℂ)⁻¹) *
            (Complex.exp (I * ((2 * Real.pi * (m.1 : ℝ) * (((x.1 : ℤ) - (y.1 : ℤ) + 1 : ℤ) : ℝ) / (L : ℝ) : ℝ) : ℂ)) +
             Complex.exp (I * ((2 * Real.pi * (m.1 : ℝ) * (((x.1 : ℤ) - (y.1 : ℤ) - 1 : ℤ) : ℝ) / (L : ℝ) : ℝ) : ℂ))) := by
          rw [hsqrt_mul]
          congr 1
          refine congrArg₂ (· + ·) ?_ ?_ <;> (rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; unfold ringMomentum; push_cast; ring)
  rw [Finset.sum_congr rfl fun m _ => hterm m, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [dft_orthogonality_sum hL ((x.1 : ℤ) - (y.1 : ℤ) + 1),
      dft_orthogonality_sum hL ((x.1 : ℤ) - (y.1 : ℤ) - 1)]
  have hdvd1 : ((L : ℤ) ∣ (x.1 : ℤ) - (y.1 : ℤ) + 1) ↔ (x.1 + 1) % L = y.1 := by
    constructor
    · rintro ⟨q, hq⟩
      have hx := x.2; have hy := y.2
      have hq_lo : -1 < q := by nlinarith
      have hq_hi : q < 2 := by nlinarith
      have hq_bound : q = 0 ∨ q = 1 := by omega
      rcases hq_bound with rfl | rfl
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show x.1 + 1 = L by omega, Nat.mod_self]; omega
    · intro h
      have hx := x.2; have hy := y.2
      by_cases hlt : x.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at h
        exact ⟨0, by omega⟩
      · have hxL : x.1 + 1 = L := by omega
        rw [hxL, Nat.mod_self] at h
        exact ⟨1, by omega⟩
  have hdvd2 : ((L : ℤ) ∣ (x.1 : ℤ) - (y.1 : ℤ) - 1) ↔ (y.1 + 1) % L = x.1 := by
    constructor
    · rintro ⟨q, hq⟩
      have hx := x.2; have hy := y.2
      have hq_lo : -2 < q := by nlinarith
      have hq_hi : q < 1 := by nlinarith
      have hq_bound : q = 0 ∨ q = -1 := by omega
      rcases hq_bound with rfl | rfl
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show y.1 + 1 = L by omega, Nat.mod_self]; omega
    · intro h
      have hx := x.2; have hy := y.2
      by_cases hlt : y.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at h
        exact ⟨0, by omega⟩
      · have hyL : y.1 + 1 = L := by omega
        rw [hyL, Nat.mod_self] at h
        exact ⟨-1, by omega⟩
  simp only [hdvd1, hdvd2]
  split_ifs <;> field_simp [hLneC] <;> ring

private lemma kron_fockEvol_right {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (B : Matrix β β ℂ) (t : ℝ) :
    fockEvol (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B) t =
      Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) (fockEvol B t) := by
  have hpow : ∀ k : ℕ,
      (((I * (t : ℂ)) • (-(Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B))) ^ k) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) (((I * (t : ℂ)) • (-B)) ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.one_kronecker_one]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      have hsmul : (I * (t : ℂ)) • (-(Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B)) =
          Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) ((I * (t : ℂ)) • (-B)) := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        simp [Matrix.kroneckerMap_apply]; ring
      rw [hsmul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  unfold fockEvol heat
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  let f : Matrix β β ℂ →L[ℂ] Matrix (α × β) (α × β) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) X
        map_add' := fun X Y => by ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
        map_smul' := fun c X => by ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kroneckerMap_apply]; ring }
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((I * (t : ℂ)) • (-B)) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℂ) ((I * (t : ℂ)) • (-B)))
  have hmap := f.map_tsum hsum
  change ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) •
      (((I * (t : ℂ)) • (-(Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B))) ^ k) =
    f (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • ((I * (t : ℂ)) • (-B)) ^ k)
  rw [hmap]
  congr 1; funext k
  rw [hpow k]
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp [f, Matrix.kroneckerMap_apply]

private lemma inner_toEuclideanLin_conjTranspose_right {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (u v : EuclideanSpace ℂ α) :
    @inner ℂ _ _ u (Matrix.toEuclideanLin Aᴴ v) = @inner ℂ _ _ (Matrix.toEuclideanLin A u) v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  change ∑ i : α, (Aᴴ *ᵥ v.ofLp) i * starRingEnd ℂ (u i) =
         ∑ j : α, v j * starRingEnd ℂ ((A *ᵥ u.ofLp) j)
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul,
    Complex.star_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma norm_toEuclideanLin_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : Uᴴ * U = 1) (v : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanLin U v‖ = ‖v‖ := by
  have hinner : @inner ℂ _ _ (Matrix.toEuclideanLin U v) (Matrix.toEuclideanLin U v) =
      @inner ℂ _ _ v v := by
    rw [← inner_toEuclideanLin_conjTranspose_right, ← toEuclideanLin_mul_apply, hU]
    congr 1; ext i; change ((1 : Matrix α α ℂ) *ᵥ v.ofLp) i = v i; simp
  have hsq : ((‖Matrix.toEuclideanLin U v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    simpa [inner_self_eq_norm_sq_to_K] using hinner
  have hre : ‖Matrix.toEuclideanLin U v‖ ^ 2 = ‖v‖ ^ 2 := Complex.ofReal_injective hsq
  nlinarith [norm_nonneg (Matrix.toEuclideanLin U v), norm_nonneg v]

/-- **Theorem 7 Full Multi-Gate Concrete Nearest-Neighbor Ring Closure:**
    Composes `M` sequential gates `G : Fin M → Matrix D D ℂ` with durations `t : Fin M → ℝ`
    on pairwise disjoint plateaus `S : Fin M → Finset (Fin L)` of the concrete 1D
    nearest-neighbor tight-binding ring `ringTightBinding L J` (proved equal to
    `-J (δ_{x+1,y} + δ_{y+1,x})` in `ringTightBinding_eq_nn_hopping`), starting from the
    explicit Fejér wavepacket `fejerWavepacket L W m₀ x₀ ⊗ φ_data`.
    Bounds the entire `M`-gate circuit evolution `gateProd M V` with zero unproved clock
    or gate hypotheses. -/
theorem theorem_seven_multi_gate_concrete_ring_closure
    {L W M : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (hL : 0 < L) (hW : 0 < W)
    (m₀ : Fin L) (hm_lo : W ≤ m₀.1 + 1) (hm_hi : m₀.1 + W ≤ L)
    (x₀ J δ_min : ℝ) (hJ : 0 ≤ J) (hδ : 0 < δ_min)
    (t : Fin M → ℝ) (ht : ∀ j : Fin M, 0 ≤ t j)
    (S : Fin M → Finset (Fin L)) (hdisj : ∀ i j : Fin M, i ≠ j → Disjoint (S i) (S j))
    (G : Fin M → Matrix D D ℂ) (hGherm : ∀ i : Fin M, (G i).IsHermitian)
    (hsep : ∀ j : Fin M,
      let T_prev : ℝ := ∑ k : Fin j.1, t ⟨k.1, Nat.lt_trans k.2 j.2⟩
      ∀ s ∈ Set.Icc (0 : ℝ) (t j), ∀ x : Fin L, x ∉ S j →
        δ_min ≤ ‖Complex.exp (I * ((2 * Real.pi * ((x.1 : ℝ) - x₀ - 2 * J * (T_prev + s)) / (L : ℝ) : ℝ) : ℂ)) - 1‖)
    (φ_data : EuclideanSpace ℂ D) (hφ : ‖φ_data‖ ≤ 1) :
    let H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ)
    let H_gate : Fin M → Matrix (Fin L × D) (Fin L × D) ℂ :=
      fun j => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j)
    let H_tot := H_clk + ∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)
    let ψ₀ : EuclideanSpace ℂ (Fin L × D) :=
      WithLp.toLp 2 (fun p : Fin L × D => fejerWavepacket L W m₀ x₀ p.1 * φ_data p.2)
    let disp_rms_clk := Real.sqrt (∑ m : Fin L,
      |ringMomentum L m - Real.pi / 2| ^ 6 * ‖fejerMom L W m₀ x₀ m‖ ^ 2)
    let T := ∑ j : Fin M, t j
    let V : Fin M → Matrix (Fin L × D) (Fin L × D) ℂ := fun j => fockEvol (H_gate j) (t j)
    ‖Matrix.toEuclideanLin (fockEvol H_tot T - fockEvol H_clk T * gateProd M V) ψ₀‖ ≤
      ∑ j : Fin M,
        let T_prev : ℝ := ∑ k : Fin j.1, t ⟨k.1, Nat.lt_trans k.2 j.2⟩
        t j * ‖H_tot - (H_clk + H_gate j)‖ *
          (4 / ((W : ℝ) * δ_min ^ 2) + (J * (T_prev + t j) / 3) * disp_rms_clk) := by
  intro H_clk H_gate H_tot ψ₀ disp_rms_clk T V
  have hU_dft := dftMatrix_unitary hL
  have hHclk_herm : H_clk.IsHermitian := by
    have hdiag : (Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ))).IsHermitian := by
      show (Matrix.diagonal _)ᴴ = _
      ext a b; by_cases h : a = b <;> simp [h, Ne.symm]
    have htb : (ringTightBinding L J).IsHermitian := by
      show ((dftMatrix L)ᴴ * _ * dftMatrix L)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hdiag.eq, ← Matrix.mul_assoc]
      rfl
    show H_clkᴴ = H_clk
    simp only [H_clk, kronecker_conjTranspose, htb.eq, Matrix.conjTranspose_one]
  have hHtot_herm : H_tot.IsHermitian := by
    refine hHclk_herm.add ?_
    show (∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i))ᴴ = _
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul']
    have hP_herm : star (plateauProj (S i) b1 a1) = plateauProj (S i) a1 b1 := by
      by_cases h : a1 = b1
      · subst h; by_cases hx : a1 ∈ S i <;> simp [plateauProj, hx]
      · simp [plateauProj, h, Ne.symm h]
    have hG_herm : star (G i b2 a2) = G i a2 b2 := congrFun (congrFun (hGherm i).eq a2) b2
    rw [hP_herm, hG_herm, mul_comm]
  have hcomm : ∀ j : Fin M, H_clk * H_gate j = H_gate j * H_clk := fun j => by
    simp only [H_clk, H_gate, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  refine wavepacket_multi_plateau_telescoping H_tot H_clk hHtot_herm t H_gate hcomm ψ₀
    (fun j =>
      let T_prev : ℝ := ∑ k : Fin j.1, t ⟨k.1, Nat.lt_trans k.2 j.2⟩
      t j * ‖H_tot - (H_clk + H_gate j)‖ *
        (4 / ((W : ℝ) * δ_min ^ 2) + (J * (T_prev + t j) / 3) * disp_rms_clk)) ?_
  intro j
  dsimp only
  set T_prev : ℝ := ∑ k : Fin j.1, t ⟨k.1, Nat.lt_trans k.2 j.2⟩
  have hTprev_nn : 0 ≤ T_prev := Finset.sum_nonneg fun k _ => ht ⟨k.1, Nat.lt_trans k.2 j.2⟩
  set P_tot := Matrix.kroneckerMap (· * ·) (plateauProj (S j)) (1 : Matrix D D ℂ)
  have hHgate_herm : (H_gate j).IsHermitian := by
    show (H_gate j)ᴴ = H_gate j
    simp only [H_gate, kronecker_conjTranspose, Matrix.conjTranspose_one, (hGherm j).eq]
  have hPcomm : P_tot * H_gate j = H_gate j * P_tot := by
    simp only [P_tot, H_gate, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hloc : (H_tot - (H_clk + H_gate j)) * P_tot = 0 := by
    have hsub : H_tot - (H_clk + H_gate j) =
        (∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)) - H_gate j := by
      dsimp only [H_tot]; abel
    rw [hsub, Matrix.sub_mul, Finset.sum_mul]
    have hsum : ∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i) * P_tot =
        H_gate j * P_tot := by
      rw [Finset.sum_eq_single j]
      · simp only [P_tot, H_gate, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        congr 1; ext a b
        by_cases hab : a = b
        · subst hab; by_cases ha : a ∈ S j <;> simp [plateauProj, ha]
        · simp [plateauProj, Matrix.mul_diagonal, hab]
      · intro i _ hij
        simp only [P_tot, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        have hzero : plateauProj (S i) * plateauProj (S j) = 0 := by
          ext a b
          simp only [plateauProj, Matrix.diagonal_mul_diagonal, Matrix.zero_apply]
          by_cases hab : a = b
          · subst hab
            by_cases hi : a ∈ S i
            · have hj : a ∉ S j := Finset.disjoint_left.mp (hdisj i j hij) hi
              simp [hj]
            · simp [hi]
          · simp [hab]
        rw [hzero]; ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, sub_self]
  set U_prev_D : Matrix D D ℂ :=
    gateProd j.1 (fun k => fockEvol (G ⟨k.1, Nat.lt_trans k.2 j.2⟩) (t ⟨k.1, Nat.lt_trans k.2 j.2⟩))
  have hUprev_kron : gateProd j.1 (fun k => V ⟨k.1, Nat.lt_trans k.2 j.2⟩) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_prev_D := by
    have hgen : ∀ (m : ℕ) (f : Fin m → Matrix D D ℂ) (τ : Fin m → ℝ),
        gateProd m (fun k => fockEvol (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (f k)) (τ k)) =
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (gateProd m (fun k => fockEvol (f k) (τ k))) := by
      intro m
      induction m with
      | zero => intro _ _; simp [gateProd]
      | succ m ih =>
        intro f τ
        change fockEvol (Matrix.kroneckerMap (· * ·) 1 (f (Fin.last m))) (τ (Fin.last m)) *
            gateProd m (fun k => fockEvol (Matrix.kroneckerMap (· * ·) 1 (f k.castSucc)) (τ k.castSucc)) = _
        rw [kron_fockEvol_right, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rfl
    exact hgen j.1 (fun k => G ⟨k.1, Nat.lt_trans k.2 j.2⟩) (fun k => t ⟨k.1, Nat.lt_trans k.2 j.2⟩)
  have hUprev_norm : ‖Matrix.toEuclideanLin U_prev_D φ_data‖ ≤ 1 := by
    have hunit : U_prev_Dᴴ * U_prev_D = 1 := by
      have hgen : ∀ (m : ℕ) (f : Fin m → Matrix D D ℂ) (hf : ∀ k, (f k).IsHermitian) (τ : Fin m → ℝ),
          (gateProd m (fun k => fockEvol (f k) (τ k)))ᴴ * gateProd m (fun k => fockEvol (f k) (τ k)) = 1 := by
        intro m
        induction m with
        | zero => intro _ _ _; simp [gateProd]
        | succ m ih =>
          intro f hf τ
          change (fockEvol (f (Fin.last m)) (τ (Fin.last m)) *
              gateProd m (fun k => fockEvol (f k.castSucc) (τ k.castSucc)))ᴴ *
              (fockEvol (f (Fin.last m)) (τ (Fin.last m)) *
              gateProd m (fun k => fockEvol (f k.castSucc) (τ k.castSucc))) = 1
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (fockEvol (f (Fin.last m)) (τ (Fin.last m)))ᴴ,
            fockEvol_unitary_left (f (Fin.last m)) (hf (Fin.last m)) (τ (Fin.last m)), Matrix.one_mul]
          exact ih (fun k => f k.castSucc) (fun k => hf k.castSucc) (fun k => τ k.castSucc)
      exact hgen j.1 (fun k => G ⟨k.1, Nat.lt_trans k.2 j.2⟩)
        (fun k => hGherm ⟨k.1, Nat.lt_trans k.2 j.2⟩) (fun k => t ⟨k.1, Nat.lt_trans k.2 j.2⟩)
    rw [norm_toEuclideanLin_unitary hunit]
    exact hφ
  have hPclk_norm : ‖1 - plateauProj (S j)‖ ≤ 1 := by
    refine le_trans (schur_test_opNorm_le (1 - plateauProj (S j)) (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
    · intro a
      rw [Finset.sum_eq_single a]
      · by_cases ha : a ∈ S j <;> simp [plateauProj, ha]
      · intro b _ hba; simp [plateauProj, Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b
      rw [Finset.sum_eq_single b]
      · by_cases hb : b ∈ S j <;> simp [plateauProj, hb]
      · intro a _ hab; simp [plateauProj, hab]
      · intro h; exact absurd (Finset.mem_univ _) h
  refine wavepacket_plateau_slice_bound H_tot H_clk (H_gate j) P_tot hHtot_herm
    (hcomm j) hloc _ (ht j) ?_
  intro s hs
  have hfock_clk : ∀ τ : ℝ, fockEvol H_clk τ =
      Matrix.kroneckerMap (· * ·) (fockEvol (ringTightBinding L J) τ) (1 : Matrix D D ℂ) := by
    intro τ
    have hU_tot : Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ) *
        (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ = 1 ∧
        (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ *
        Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ) = 1 := by
      constructor <;> simp only [kronecker_conjTranspose, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, hU_dft.1, hU_dft.2, Matrix.mul_one, Matrix.one_kronecker_one]
    have hHclk_diag : H_clk = (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ *
        Matrix.diagonal (fun p : Fin L × D => (tightBindingDisp J (ringMomentum L p.1) : ℂ)) *
        Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ) := by
      have hd : Matrix.diagonal (fun p : Fin L × D => (tightBindingDisp J (ringMomentum L p.1) : ℂ)) =
          Matrix.kroneckerMap (· * ·)
            (Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)))
            (1 : Matrix D D ℂ) := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
      rw [hd]
      simp only [H_clk, ringTightBinding, kronecker_conjTranspose, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hHclk_diag]
    have h1 := fockEvol_unitary_conj (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ
      (Matrix.diagonal (fun p : Fin L × D => (tightBindingDisp J (ringMomentum L p.1) : ℂ)))
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU_tot.2)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU_tot.1) τ
    simp only [Matrix.conjTranspose_conjTranspose] at h1
    rw [h1, fockEvol_diagonal]
    have h2 := fockEvol_unitary_conj (dftMatrix L)ᴴ
      (Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)))
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU_dft.2)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU_dft.1) τ
    simp only [Matrix.conjTranspose_conjTranspose] at h2
    rw [show ringTightBinding L J = (dftMatrix L)ᴴ *
        Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)) *
        dftMatrix L from rfl, h2, fockEvol_diagonal]
    have hd2 : Matrix.diagonal (fun p : Fin L × D =>
          Complex.exp (-I * ((τ * tightBindingDisp J (ringMomentum L p.1) : ℝ) : ℂ))) =
        Matrix.kroneckerMap (· * ·)
          (Matrix.diagonal (fun m : Fin L =>
            Complex.exp (-I * ((τ * tightBindingDisp J (ringMomentum L m) : ℝ) : ℂ))))
          (1 : Matrix D D ℂ) := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
    rw [hd2]
    simp only [kronecker_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  set φ_js : EuclideanSpace ℂ D := Matrix.toEuclideanLin (fockEvol (G j) s * U_prev_D) φ_data
  have hφjs_norm : ‖φ_js‖ ≤ 1 := by
    dsimp only [φ_js]
    rw [toEuclideanLin_mul_apply, norm_toEuclideanLin_unitary (fockEvol_unitary_left (G j) (hGherm j) s)]
    exact hUprev_norm
  have hvec_eq : Matrix.toEuclideanLin ((1 - P_tot) * fockEvol (H_clk + H_gate j) s)
      (Matrix.toEuclideanLin (fockEvol H_clk T_prev * gateProd j.1 (fun k => fockEvol (H_gate ⟨k.1, Nat.lt_trans k.2 j.2⟩) (t ⟨k.1, Nat.lt_trans k.2 j.2⟩))) ψ₀) =
      WithLp.toLp 2 (fun p : Fin L × D =>
        Matrix.toEuclideanLin ((1 - plateauProj (S j)) * fockEvol (ringTightBinding L J) (T_prev + s))
          (fejerWavepacket L W m₀ x₀) p.1 * φ_js p.2) := by
    have hfock_sum : fockEvol (H_clk + H_gate j) s = fockEvol H_clk s * fockEvol (H_gate j) s :=
      fockEvol_add_commute H_clk (H_gate j) (hcomm j) s
    have hgate_s_kron : fockEvol (H_gate j) s =
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (fockEvol (G j) s) :=
      kron_fockEvol_right (G j) s
    have hgate_comm_Tprev : fockEvol (H_gate j) s * fockEvol H_clk T_prev =
        fockEvol H_clk T_prev * fockEvol (H_gate j) s := by
      rw [hgate_s_kron, hfock_clk T_prev, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
    rw [hfock_sum, ← toEuclideanLin_mul_apply]
    change Matrix.toEuclideanLin (((1 - P_tot) * (fockEvol H_clk s * fockEvol (H_gate j) s)) *
        (fockEvol H_clk T_prev * gateProd j.1 (fun k => V ⟨k.1, Nat.lt_trans k.2 j.2⟩))) ψ₀ = _
    have hreassoc : ((1 - P_tot) * (fockEvol H_clk s * fockEvol (H_gate j) s)) *
        (fockEvol H_clk T_prev * gateProd j.1 (fun k => V ⟨k.1, Nat.lt_trans k.2 j.2⟩)) =
        (1 - P_tot) * fockEvol H_clk (T_prev + s) *
          (fockEvol (H_gate j) s * gateProd j.1 (fun k => V ⟨k.1, Nat.lt_trans k.2 j.2⟩)) := by
      calc ((1 - P_tot) * (fockEvol H_clk s * fockEvol (H_gate j) s)) *
              (fockEvol H_clk T_prev * gateProd j.1 (fun k => V ⟨k.1, Nat.lt_trans k.2 j.2⟩))
          = (1 - P_tot) * (fockEvol H_clk s * (fockEvol (H_gate j) s * fockEvol H_clk T_prev) *
              gateProd j.1 (fun k => V ⟨k.1, Nat.lt_trans k.2 j.2⟩)) := by simp only [Matrix.mul_assoc]
        _ = (1 - P_tot) * (fockEvol H_clk s * (fockEvol H_clk T_prev * fockEvol (H_gate j) s) *
              gateProd j.1 (fun k => V ⟨k.1, Nat.lt_trans k.2 j.2⟩)) := by rw [hgate_comm_Tprev]
        _ = (1 - P_tot) * ((fockEvol H_clk s * fockEvol H_clk T_prev) *
              (fockEvol (H_gate j) s * gateProd j.1 (fun k => V ⟨k.1, Nat.lt_trans k.2 j.2⟩))) := by
              simp only [Matrix.mul_assoc]
        _ = (1 - P_tot) * fockEvol H_clk (T_prev + s) *
              (fockEvol (H_gate j) s * gateProd j.1 (fun k => V ⟨k.1, Nat.lt_trans k.2 j.2⟩)) := by
              rw [← fockEvol_add, add_comm s T_prev, Matrix.mul_assoc]
    rw [hreassoc, hgate_s_kron, hUprev_kron, hfock_clk (T_prev + s)]
    have h1P : 1 - P_tot = Matrix.kroneckerMap (· * ·) (1 - plateauProj (S j)) (1 : Matrix D D ℂ) := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [P_tot, h1, h2]
    rw [h1P, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    ext ⟨a1, a2⟩
    change (Matrix.kroneckerMap (· * ·) ((1 - plateauProj (S j)) * fockEvol (ringTightBinding L J) (T_prev + s))
        (fockEvol (G j) s * U_prev_D) *ᵥ ψ₀.ofLp) (a1, a2) = _
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, ψ₀, φ_js]
    rw [Fintype.sum_prod_type]
    change (∑ b1 : Fin L, ∑ b2 : D,
        ((1 - plateauProj (S j)) * fockEvol (ringTightBinding L J) (T_prev + s)) a1 b1 *
          (fockEvol (G j) s * U_prev_D) a2 b2 *
          ((fejerWavepacket L W m₀ x₀).ofLp b1 * φ_data.ofLp b2)) =
      (∑ b1 : Fin L,
        ((1 - plateauProj (S j)) * fockEvol (ringTightBinding L J) (T_prev + s)) a1 b1 *
          (fejerWavepacket L W m₀ x₀).ofLp b1) *
      (∑ b2 : D,
        (fockEvol (G j) s * U_prev_D) a2 b2 * φ_data.ofLp b2)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ => by ring
  rw [hvec_eq, norm_kron_vec]
  set τ : ℝ := T_prev + s
  have hτ_nn : 0 ≤ τ := add_nonneg hTprev_nn hs.1
  have hτ_le : τ ≤ T_prev + t j := by dsimp only [τ]; linarith [hs.2]
  have hclk_split :
      ‖Matrix.toEuclideanLin ((1 - plateauProj (S j)) * fockEvol (ringTightBinding L J) τ)
          (fejerWavepacket L W m₀ x₀)‖ ≤
      4 / ((W : ℝ) * δ_min ^ 2) + (J * (T_prev + t j) / 3) * disp_rms_clk := by
    have hsub :
        Matrix.toEuclideanLin ((1 - plateauProj (S j)) * fockEvol (ringTightBinding L J) τ)
          (fejerWavepacket L W m₀ x₀) =
        Matrix.toEuclideanLin ((1 - plateauProj (S j)) * fockEvol (ringLinearized L J) τ)
          (fejerWavepacket L W m₀ x₀) +
        Matrix.toEuclideanLin (1 - plateauProj (S j))
          (Matrix.toEuclideanLin (fockEvol (ringTightBinding L J) τ - fockEvol (ringLinearized L J) τ)
            (fejerWavepacket L W m₀ x₀)) := by
      rw [← toEuclideanLin_mul_apply, ← LinearMap.add_apply, ← map_add, ← Matrix.mul_add, add_sub_cancel]
    rw [hsub]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · exact fejer_tail_bound hL hW m₀ hm_lo hm_hi x₀ J τ δ_min hδ (S j) (hsep j s hs)
    · have hdisp_raw := tight_binding_finite_dispersion_bound (dftMatrix L) hU_dft.1 hU_dft.2
        (ringMomentum L) hJ hτ_nn (fejerWavepacket L W m₀ x₀)
      have hU_fejer : Matrix.toEuclideanLin (dftMatrix L) (fejerWavepacket L W m₀ x₀) =
          fejerMom L W m₀ x₀ := by
        unfold fejerWavepacket
        rw [← toEuclideanLin_mul_apply, hU_dft.1]; ext i; change ((1 : Matrix (Fin L) (Fin L) ℂ) *ᵥ _) i = _; simp
      rw [hU_fejer] at hdisp_raw
      calc ‖Matrix.toEuclideanLin (1 - plateauProj (S j))
              (Matrix.toEuclideanLin (fockEvol (ringTightBinding L J) τ - fockEvol (ringLinearized L J) τ)
                (fejerWavepacket L W m₀ x₀))‖
          ≤ ‖1 - plateauProj (S j)‖ *
              ‖Matrix.toEuclideanLin (fockEvol (ringTightBinding L J) τ - fockEvol (ringLinearized L J) τ)
                (fejerWavepacket L W m₀ x₀)‖ :=
            norm_toEuclideanLin_le _ _
        _ ≤ 1 * ((J * τ / 3) * disp_rms_clk) :=
            mul_le_mul hPclk_norm hdisp_raw (norm_nonneg _) (by norm_num)
        _ = (J * τ / 3) * disp_rms_clk := one_mul _
        _ ≤ (J * (T_prev + t j) / 3) * disp_rms_clk :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hJ) (by norm_num))
              (Real.sqrt_nonneg _)
  calc ‖Matrix.toEuclideanLin ((1 - plateauProj (S j)) * fockEvol (ringTightBinding L J) τ)
          (fejerWavepacket L W m₀ x₀)‖ * ‖φ_js‖
      ≤ (4 / ((W : ℝ) * δ_min ^ 2) + (J * (T_prev + t j) / 3) * disp_rms_clk) * 1 :=
        mul_le_mul hclk_split hφjs_norm (norm_nonneg _) (add_nonneg (by positivity) (mul_nonneg (div_nonneg (mul_nonneg hJ (add_nonneg hTprev_nn (ht j))) (by norm_num)) (Real.sqrt_nonneg _)))
    _ = 4 / ((W : ℝ) * δ_min ^ 2) + (J * (T_prev + t j) / 3) * disp_rms_clk := mul_one _

/-- Computational-basis `|0^n⟩` initial state for an `n`-qubit quantum circuit. -/
noncomputable def circuitInitState (n : ℕ) : EuclideanSpace ℂ (Fin n → Bool) :=
  fockBasisVec (fun _ : Fin n => false)

/-- Output-qubit Pauli-Z observable `Z_0` on an `n`-qubit circuit (`0 < n`). -/
def circuitOutputZ {n : ℕ} (hn : 0 < n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal (fun x => if x ⟨0, hn⟩ then (-1 : ℂ) else 1)

/-- Exact acceptance probability `p_acc(U_C) = ∑_{x_0 = true} |⟨x| U_C |0^n⟩|²` of an
    `n`-qubit quantum circuit unitary `U_C`. -/
noncomputable def circuitAcceptProb {n : ℕ} (hn : 0 < n)
    (U_C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  ∑ x : Fin n → Bool,
    if x ⟨0, hn⟩ then ‖Matrix.toEuclideanLin U_C (circuitInitState n) x‖ ^ 2 else 0

/-- **Exact Uncompute Readout Identity for Any Concrete Quantum Circuit:**
    For any unitary `U_C` on `n` qubits (`U_Cᴴ * U_C = 1`), the uncompute expectation value
    `⟨0^n | U_Cᴴ Z_0 U_C | 0^n⟩` equals `1 - 2 p_acc(U_C)` identically. -/
theorem circuit_uncompute_z_expectation {n : ℕ} (hn : 0 < n)
    (U_C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hU : U_Cᴴ * U_C = 1) :
    @inner ℂ _ _ (circuitInitState n)
      (Matrix.toEuclideanLin (U_Cᴴ * circuitOutputZ hn * U_C) (circuitInitState n)) =
      ((1 - 2 * circuitAcceptProb hn U_C : ℝ) : ℂ) := by
  set ψ : EuclideanSpace ℂ (Fin n → Bool) := Matrix.toEuclideanLin U_C (circuitInitState n)
  have hnorm_sq : ∑ x : Fin n → Bool, ‖ψ x‖ ^ 2 = 1 := by
    have hnorm : ‖ψ‖ = 1 := by
      rw [norm_toEuclideanLin_unitary hU]
      exact norm_fockBasisVec (fun _ : Fin n => false)
    have hsq := congrArg (fun r : ℝ => r ^ 2) hnorm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
    exact hsq
  have hinner :
      @inner ℂ _ _ (circuitInitState n)
        (Matrix.toEuclideanLin (U_Cᴴ * circuitOutputZ hn * U_C) (circuitInitState n)) =
      ∑ x : Fin n → Bool,
        (if x ⟨0, hn⟩ then (-1 : ℂ) else 1) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, inner_toEuclideanLin_conjTranspose_right,
      toEuclideanLin_mul_apply]
    change @inner ℂ _ _ ψ (Matrix.toEuclideanLin (circuitOutputZ hn) ψ) = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ((circuitOutputZ hn *ᵥ ψ.ofLp) x) * starRingEnd ℂ (ψ x) = _
    rw [circuitOutputZ, Matrix.mulVec_diagonal]
    have hmul : ψ x * starRingEnd ℂ (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, hmul]
  rw [hinner]
  have hsplit :
      (∑ x : Fin n → Bool, (if x ⟨0, hn⟩ then (-1 : ℂ) else 1) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) =
      ((∑ x : Fin n → Bool, ‖ψ x‖ ^ 2 - 2 * circuitAcceptProb hn U_C : ℝ) : ℂ) := by
    unfold circuitAcceptProb
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
      Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hψx : Matrix.toEuclideanLin U_C (circuitInitState n) x = ψ x := rfl
    rw [hψx]
    split_ifs
    · simp; ring
    · simp
  rw [hsplit, hnorm_sq]

/-- **Theorem 8 Concrete Circuit-to-BQP-Decision-Gap Closure:**
    Ties any concrete `M`-gate unitary circuit `U_gate : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ`
    (`U_C := gateProd M U_gate`) and its exact acceptance probability `circuitAcceptProb hn U_C`
    directly to the bare-basis equilibrium Green's function `G_meas_bare` of the concrete
    dressed 3-body Fock Hamiltonian of `theorem_eight_concrete_fock_closure`, concluding
    the `±7/30` BQP decision separation via `bqp_decision_gap`. -/
theorem theorem_eight_concrete_circuit_bqp_closure
    {n N K M : ℕ} (hn : 0 < n)
    (U_gate : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU_gate : ∀ j : Fin M, (U_gate j)ᴴ * U_gate j = 1)
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (ε : Fin N → ℝ) {β Δ Δ_min : ℝ} (hβ : 0 ≤ β) (hΔmin : 0 < Δ_min)
    (hmode_gap : ∀ p : Fin N, Δ ≤ |ε p|)
    (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hA : ‖A_bare‖ ≤ 1) (hB : ‖B_bare‖ ≤ 1)
    (coeff : Fin K → ℂ)
    (u1 u2 u3 v1 v2 v3 : Fin K → Fin N → ℂ)
    (hu1 : ∀ m, ∑ p, ‖u1 m p‖ ^ 2 ≤ 1) (hu2 : ∀ m, ∑ p, ‖u2 m p‖ ^ 2 ≤ 1)
    (hu3 : ∀ m, ∑ p, ‖u3 m p‖ ^ 2 ≤ 1)
    (hv1 : ∀ m, ∑ p, ‖v1 m p‖ ^ 2 ≤ 1) (hv2 : ∀ m, ∑ p, ‖v2 m p‖ ^ 2 ≤ 1)
    (hv3 : ∀ m, ∑ p, ‖v3 m p‖ ^ 2 ≤ 1)
    (hu1_above : ∀ m p, ε p < 0 → u1 m p = 0)
    (hv3_above : ∀ m p, ε p < 0 → v3 m p = 0)
    (t : Fin M → ℝ) (ht : ∀ j, 0 ≤ t j)
    (hcirc_match :
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let i₀ : Fin N → Bool := fermiSeaConfig ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun i => (E i : ℂ))
      let W_half : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        ∑ m : Fin K, coeff m •
          (dressedCreate (u1 m) * dressedCreate (u2 m) * dressedCreate (u3 m) *
           dressedAnnihilate (v1 m) * dressedAnnihilate (v2 m) * dressedAnnihilate (v3 m))
      let W_dressed := W_half + W_halfᴴ
      let W_off := offResonantMask E Δ_min W_dressed
      let W_res := W_dressed - W_off
      let V : Fin M → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun j => fockEvol (H₀_diag + W_res) (t j)
      let U_C := gateProd M U_gate
      @inner ℂ _ _ (fockBasisVec i₀)
        (Matrix.toEuclideanLin ((Uᴴ * A_bare * U) * gateProd M V * (Uᴴ * B_bare * U)) (fockBasisVec i₀)) =
      (-I) ^ M *
        @inner ℂ _ _ (circuitInitState n)
          (Matrix.toEuclideanLin (U_Cᴴ * circuitOutputZ hn * U_C) (circuitInitState n)))
    (herr :
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let W_half : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        ∑ m : Fin K, coeff m •
          (dressedCreate (u1 m) * dressedCreate (u2 m) * dressedCreate (u3 m) *
           dressedAnnihilate (v1 m) * dressedAnnihilate (v2 m) * dressedAnnihilate (v3 m))
      let W_dressed := W_half + W_halfᴴ
      let W_bare := U * W_dressed * Uᴴ
      let W_off := offResonantMask E Δ_min W_dressed
      let W_res := W_dressed - W_off
      let B_sp : ℝ := 2 * (∑ m : Fin K, ‖coeff m‖) * (Real.sqrt (N : ℝ)) ^ 6
      2 * β * ‖W_bare‖ +
        2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) +
        ∑ j : Fin M, (2 * (B_sp / Δ_min) + t j * ((B_sp / Δ_min) * (2 * ‖W_res‖ + B_sp))) ≤ 1 / 10) :
    let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
    let i₀ : Fin N → Bool := fermiSeaConfig ε
    let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let W_half : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      ∑ m : Fin K, coeff m •
        (dressedCreate (u1 m) * dressedCreate (u2 m) * dressedCreate (u3 m) *
         dressedAnnihilate (v1 m) * dressedAnnihilate (v2 m) * dressedAnnihilate (v3 m))
    let W_dressed := W_half + W_halfᴴ
    let W_bare := U * W_dressed * Uᴴ
    let H_bare := U * H₀_diag * Uᴴ + W_bare
    let T := ∑ j : Fin M, t j
    let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
    let U_C := gateProd M U_gate
    let p_acc := circuitAcceptProb hn U_C
    let r := (I ^ M * Complex.exp (I * ((-E i₀ : ℝ) * T)) * G_meas_bare).re
    (2 / 3 ≤ p_acc → r ≤ -(7 / 30)) ∧ (p_acc ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro E i₀ H₀_diag W_half W_dressed W_bare H_bare T G_meas_bare U_C p_acc r
  have hUC_unit : U_Cᴴ * U_C = 1 := by
    have hgen : ∀ (m : ℕ) (f : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (hf : ∀ k, (f k)ᴴ * f k = 1), (gateProd m f)ᴴ * gateProd m f = 1 := by
      intro m
      induction m with
      | zero => intro _ _; simp [gateProd]
      | succ m ih =>
        intro f hf
        change (f (Fin.last m) * gateProd m (fun k => f k.castSucc))ᴴ *
            (f (Fin.last m) * gateProd m (fun k => f k.castSucc)) = 1
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (f (Fin.last m))ᴴ, hf (Fin.last m), Matrix.one_mul]
        exact ih (fun k => f k.castSucc) (fun k => hf k.castSucc)
    exact hgen M U_gate hU_gate
  have hbound := theorem_eight_concrete_fock_closure U hU1 hU2 ε hβ hΔmin hmode_gap
    A_bare B_bare hA hB coeff u1 u2 u3 v1 v2 v3 hu1 hu2 hu3 hv1 hv2 hv3 hu1_above hv3_above t ht
  have hG : ‖G_meas_bare -
      Complex.exp (-(I * (((-E i₀ : ℝ) : ℂ) * (T : ℂ)))) * (-I) ^ M *
        ((1 - 2 * p_acc : ℝ) : ℂ)‖ ≤ 1 / 10 := by
    have hphase : Complex.exp (-(I * (((-E i₀ : ℝ) : ℂ) * (T : ℂ)))) =
        Complex.exp (I * ((E i₀ * T : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hphase, mul_assoc]
    have hrew := circuit_uncompute_z_expectation hn U_C hUC_unit
    rw [← hrew, ← hcirc_match]
    exact le_trans hbound herr
  exact bqp_decision_gap (ω₀ := -E i₀) (t := T) (p_acc := p_acc) (δ := 1 / 10) (M := M) hG (le_refl _)

end ConcreteMultiGateAndCircuitClosure

/-! ## Part H: Impurity Correlator Reduction & Explicit Error-Budget Discharge (Theorems 7 & 8) -/

section CorrelatorAndErrorBudgetClosure

/-- **Explicit Fejér-Wavepacket Dispersion Bound:**
    Because `fejerMom L W m₀ x₀ m = 0` whenever `|m - m₀| ≥ W`, every nonzero momentum mode
    satisfies `|k_m - π/2| ≤ |k_{m₀} - π/2| + 2π W / L`, yielding the explicit closed-form
    cubic dispersion bound `disp_rms_clk ≤ (|k_{m₀} - π/2| + 2π W / L)^3 * ‖fejerMom L W m₀ x₀‖`. -/
theorem fejer_disp_rms_bound {L W : ℕ} (hL : 0 < L) (m₀ : Fin L) (x₀ : ℝ) :
    Real.sqrt (∑ m : Fin L,
      |ringMomentum L m - Real.pi / 2| ^ 6 * ‖fejerMom L W m₀ x₀ m‖ ^ 2) ≤
    (|ringMomentum L m₀ - Real.pi / 2| + 2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3 *
      ‖fejerMom L W m₀ x₀‖ := by
  set δk : ℝ := |ringMomentum L m₀ - Real.pi / 2| + 2 * Real.pi * (W : ℝ) / (L : ℝ)
  have hδk_nn : 0 ≤ δk := add_nonneg (abs_nonneg _) (by positivity)
  have hterm : ∀ m : Fin L,
      |ringMomentum L m - Real.pi / 2| ^ 6 * ‖fejerMom L W m₀ x₀ m‖ ^ 2 ≤
      δk ^ 6 * ‖fejerMom L W m₀ x₀ m‖ ^ 2 := by
    intro m
    by_cases hsupp : ∃ a b : Fin W, m.1 + b.1 = m₀.1 + a.1
    · rcases hsupp with ⟨a, b, hab⟩
      have hdiff : |ringMomentum L m - ringMomentum L m₀| ≤ 2 * Real.pi * (W : ℝ) / (L : ℝ) := by
        unfold ringMomentum
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
        have hsub : 2 * Real.pi * (m.1 : ℝ) / (L : ℝ) - 2 * Real.pi * (m₀.1 : ℝ) / (L : ℝ) =
            2 * Real.pi * ((m.1 : ℝ) - (m₀.1 : ℝ)) / (L : ℝ) := by ring
        rw [hsub, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
          abs_of_pos hLpos]
        have hmdiff : |(m.1 : ℝ) - (m₀.1 : ℝ)| ≤ (W : ℝ) := by
          have ha : (a.1 : ℝ) < (W : ℝ) := Nat.cast_lt.mpr a.2
          have hb : (b.1 : ℝ) < (W : ℝ) := Nat.cast_lt.mpr b.2
          have habR : (m.1 : ℝ) + (b.1 : ℝ) = (m₀.1 : ℝ) + (a.1 : ℝ) := by exact_mod_cast hab
          rw [abs_le]
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.1, Nat.cast_nonneg (α := ℝ) b.1]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmdiff (by positivity)) (le_of_lt hLpos)
      have hk : |ringMomentum L m - Real.pi / 2| ≤ δk := by
        have htri : |ringMomentum L m - Real.pi / 2| ≤
            |ringMomentum L m - ringMomentum L m₀| + |ringMomentum L m₀ - Real.pi / 2| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (ringMomentum L m - ringMomentum L m₀) (ringMomentum L m₀ - Real.pi / 2)
        linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hk 6) (sq_nonneg _)
    · have hzero : fejerMom L W m₀ x₀ m = 0 := by
        unfold fejerMom
        change ((W : ℂ)⁻¹) * ∑ a : Fin W, ∑ b : Fin W,
          (if m.1 + b.1 = m₀.1 + a.1 then Complex.exp (-I * ((ringMomentum L m * x₀ : ℝ) : ℂ)) else 0) = 0
        have hsum0 : ∀ a : Fin W, ∑ b : Fin W,
            (if m.1 + b.1 = m₀.1 + a.1 then Complex.exp (-I * ((ringMomentum L m * x₀ : ℝ) : ℂ)) else 0) = 0 := by
          intro a
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : m.1 + b.1 ≠ m₀.1 + a.1 := fun h => hsupp ⟨a, b, h⟩
          simp [hne]
        rw [Finset.sum_eq_zero fun a _ => hsum0 a, mul_zero]
      simp [hzero]
  have hsum : ∑ m : Fin L, |ringMomentum L m - Real.pi / 2| ^ 6 * ‖fejerMom L W m₀ x₀ m‖ ^ 2 ≤
      (δk ^ 3 * ‖fejerMom L W m₀ x₀‖) ^ 2 := by
    calc ∑ m : Fin L, |ringMomentum L m - Real.pi / 2| ^ 6 * ‖fejerMom L W m₀ x₀ m‖ ^ 2
        ≤ ∑ m : Fin L, δk ^ 6 * ‖fejerMom L W m₀ x₀ m‖ ^ 2 :=
          Finset.sum_le_sum fun m _ => hterm m
      _ = δk ^ 6 * ∑ m : Fin L, ‖fejerMom L W m₀ x₀ m‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = δk ^ 6 * ‖fejerMom L W m₀ x₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      _ = (δk ^ 3 * ‖fejerMom L W m₀ x₀‖) ^ 2 := by ring
  calc Real.sqrt (∑ m : Fin L, |ringMomentum L m - Real.pi / 2| ^ 6 * ‖fejerMom L W m₀ x₀ m‖ ^ 2)
      ≤ Real.sqrt ((δk ^ 3 * ‖fejerMom L W m₀ x₀‖) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = δk ^ 3 * ‖fejerMom L W m₀ x₀‖ := Real.sqrt_sq (mul_nonneg (pow_nonneg hδk_nn 3) (norm_nonneg _))

/-- **Theorem 7 Impurity-Correlator-to-DQC1-Circuit Reduction & Explicit Small-Error Closure:**
    Connects the concrete multi-gate nearest-neighbor ring evolution `fockEvol H_tot T` directly
    to the impurity correlator `⟨ψ₀ | (fockEvol H_tot T)ᴴ (I_L ⊗ X_imp) (fockEvol H_tot T) (I_L ⊗ X_imp) | ψ₀⟩`
    for any observable `X_imp` on the data register `D` with `‖X_imp‖ ≤ 1`, proving:
    1. The clock evolution `fockEvol H_clk T` cancels identically in the Heisenberg correlator,
       reducing the ideal correlator directly to the `M`-gate circuit correlator
       `‖fejerWavepacket L W m₀ x₀‖² * ⟨φ_data | U_circᴴ X_imp U_circ X_imp | φ_data⟩`
       where `U_circ = gateProd M (fun j => fockEvol (G j) (t j))`.
    2. For any target precision `ε_target > 0`, explicit wavepacket width `W` and dispersion
       thresholds make the entire impurity-correlator error `≤ ε_target`. -/
theorem theorem_seven_multi_gate_correlator_reduction
    {L W M : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (hL : 0 < L) (hW : 0 < W)
    (m₀ : Fin L) (hm_lo : W ≤ m₀.1 + 1) (hm_hi : m₀.1 + W ≤ L)
    (x₀ J δ_min ε_target : ℝ) (hJ : 0 ≤ J) (hδ : 0 < δ_min) (hε : 0 < ε_target)
    (t : Fin M → ℝ) (ht : ∀ j : Fin M, 0 ≤ t j)
    (S : Fin M → Finset (Fin L)) (hdisj : ∀ i j : Fin M, i ≠ j → Disjoint (S i) (S j))
    (G : Fin M → Matrix D D ℂ) (hGherm : ∀ i : Fin M, (G i).IsHermitian)
    (hsep : ∀ j : Fin M,
      let T_prev : ℝ := ∑ k : Fin j.1, t ⟨k.1, Nat.lt_trans k.2 j.2⟩
      ∀ s ∈ Set.Icc (0 : ℝ) (t j), ∀ x : Fin L, x ∉ S j →
        δ_min ≤ ‖Complex.exp (I * ((2 * Real.pi * ((x.1 : ℝ) - x₀ - 2 * J * (T_prev + s)) / (L : ℝ) : ℝ) : ℂ)) - 1‖)
    (φ_data : EuclideanSpace ℂ D) (hφ : ‖φ_data‖ ≤ 1)
    (X_imp : Matrix D D ℂ) (hX : ‖X_imp‖ ≤ 1)
    (hfejer_norm : ‖fejerWavepacket L W m₀ x₀‖ ≤ 1)
    (hparam_W :
      let H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ)
      let H_gate : Fin M → Matrix (Fin L × D) (Fin L × D) ℂ :=
        fun j => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j)
      let H_tot := H_clk + ∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)
      let C_gate : ℝ := ∑ j : Fin M, t j * ‖H_tot - (H_clk + H_gate j)‖
      C_gate * (4 / ((W : ℝ) * δ_min ^ 2)) ≤ ε_target / 4)
    (hparam_L :
      let H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ)
      let H_gate : Fin M → Matrix (Fin L × D) (Fin L × D) ℂ :=
        fun j => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j)
      let H_tot := H_clk + ∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)
      let C_gate : ℝ := ∑ j : Fin M, t j * ‖H_tot - (H_clk + H_gate j)‖
      let T : ℝ := ∑ j : Fin M, t j
      C_gate * ((J * T / 3) *
        ((|ringMomentum L m₀ - Real.pi / 2| + 2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3 *
          ‖fejerMom L W m₀ x₀‖)) ≤ ε_target / 4) :
    let H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ)
    let H_tot := H_clk + ∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)
    let X_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp
    let ψ₀ : EuclideanSpace ℂ (Fin L × D) :=
      WithLp.toLp 2 (fun p : Fin L × D => fejerWavepacket L W m₀ x₀ p.1 * φ_data p.2)
    let T := ∑ j : Fin M, t j
    let U_circ := gateProd M (fun j => fockEvol (G j) (t j))
    let G_imp := @inner ℂ _ _ ψ₀
      (Matrix.toEuclideanLin ((fockEvol H_tot T)ᴴ * X_tot * fockEvol H_tot T * X_tot) ψ₀)
    let G_circ := ((‖fejerWavepacket L W m₀ x₀‖ ^ 2 : ℝ) : ℂ) *
      @inner ℂ _ _ φ_data (Matrix.toEuclideanLin (U_circᴴ * X_imp * U_circ * X_imp) φ_data)
    ‖G_imp - G_circ‖ ≤ ε_target := by
  intro H_clk H_tot X_tot ψ₀ T U_circ G_imp G_circ
  set H_gate : Fin M → Matrix (Fin L × D) (Fin L × D) ℂ :=
    fun j => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j)
  set V : Fin M → Matrix (Fin L × D) (Fin L × D) ℂ := fun j => fockEvol (H_gate j) (t j)
  set disp_rms_clk := Real.sqrt (∑ m : Fin L,
    |ringMomentum L m - Real.pi / 2| ^ 6 * ‖fejerMom L W m₀ x₀ m‖ ^ 2)
  set U_tot_id := fockEvol H_clk T * gateProd M V
  have hdisp_le : disp_rms_clk ≤
      (|ringMomentum L m₀ - Real.pi / 2| + 2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3 *
        ‖fejerMom L W m₀ x₀‖ := fejer_disp_rms_bound hL m₀ x₀
  have hT_prev_le : ∀ j : Fin M,
      (∑ k : Fin j.1, t ⟨k.1, Nat.lt_trans k.2 j.2⟩) + t j ≤ T := by
    intro j
    have hsub : (Finset.univ.filter (fun k : Fin M => k.1 ≤ j.1)) ⊆ Finset.univ := Finset.filter_subset _ _
    have hsum_le : ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.1 ≤ j.1), t k ≤ T :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ht k
    have hsplit : ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.1 ≤ j.1), t k =
        (∑ k : Fin j.1, t ⟨k.1, Nat.lt_trans k.2 j.2⟩) + t j := by
      have hmem : j ∈ Finset.univ.filter (fun k : Fin M => k.1 ≤ j.1) := by simp
      rw [← Finset.add_sum_erase _ _ hmem, add_comm]
      congr 1
      symm
      refine Finset.sum_bij (fun k _ => ⟨k.1, Nat.lt_trans k.2 j.2⟩) ?_ ?_ ?_ ?_
      · intro k _
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => Nat.ne_of_lt k.2 (congrArg Fin.val h), Nat.le_of_lt k.2⟩
      · intro k1 _ k2 _ h
        exact Fin.ext (by simpa [Fin.ext_iff] using h)
      · intro b hb
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hlt : b.1 < j.1 := Nat.lt_of_le_of_ne hb.2 (fun h => hb.1 (Fin.ext h))
        exact ⟨⟨b.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    linarith
  have hstate_err : ∀ φ : EuclideanSpace ℂ D, ‖φ‖ ≤ 1 →
      let ψ : EuclideanSpace ℂ (Fin L × D) :=
        WithLp.toLp 2 (fun p : Fin L × D => fejerWavepacket L W m₀ x₀ p.1 * φ p.2)
      ‖Matrix.toEuclideanLin (fockEvol H_tot T - U_tot_id) ψ‖ ≤ ε_target / 2 := by
    intro φ hφ' ψ
    have hraw := theorem_seven_multi_gate_concrete_ring_closure hL hW m₀ hm_lo hm_hi x₀ J δ_min
      hJ hδ t ht S hdisj G hGherm hsep φ hφ'
    have hsum_le :
        (∑ j : Fin M,
          t j * ‖H_tot - (H_clk + H_gate j)‖ *
            (4 / ((W : ℝ) * δ_min ^ 2) + (J * ((∑ k : Fin j.1, t ⟨k.1, Nat.lt_trans k.2 j.2⟩) + t j) / 3) * disp_rms_clk)) ≤
        (∑ j : Fin M, t j * ‖H_tot - (H_clk + H_gate j)‖) * (4 / ((W : ℝ) * δ_min ^ 2)) +
        (∑ j : Fin M, t j * ‖H_tot - (H_clk + H_gate j)‖) *
          ((J * T / 3) *
            ((|ringMomentum L m₀ - Real.pi / 2| + 2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3 *
              ‖fejerMom L W m₀ x₀‖)) := by
      rw [← mul_add, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ht j) (norm_nonneg _))
      refine add_le_add (le_refl _) ?_
      refine mul_le_mul
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hT_prev_le j) hJ) (by norm_num))
        hdisp_le (Real.sqrt_nonneg _)
        (div_nonneg (mul_nonneg hJ (Finset.sum_nonneg fun k _ => ht k)) (by norm_num))
    linarith [hraw, hsum_le, hparam_W, hparam_L]
  have hU_tot_kron : gateProd M V = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_circ := by
    have hgen : ∀ (m : ℕ) (f : Fin m → Matrix D D ℂ) (τ : Fin m → ℝ),
        gateProd m (fun k => fockEvol (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (f k)) (τ k)) =
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (gateProd m (fun k => fockEvol (f k) (τ k))) := by
      intro m
      induction m with
      | zero => intro _ _; simp [gateProd]
      | succ m ih =>
        intro f τ
        change fockEvol (Matrix.kroneckerMap (· * ·) 1 (f (Fin.last m))) (τ (Fin.last m)) *
            gateProd m (fun k => fockEvol (Matrix.kroneckerMap (· * ·) 1 (f k.castSucc)) (τ k.castSucc)) = _
        rw [kron_fockEvol_right, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rfl
    exact hgen M G t
  have hHclk_herm : H_clk.IsHermitian := by
    have hdiag : (Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ))).IsHermitian := by
      show (Matrix.diagonal _)ᴴ = _
      ext a b; by_cases h : a = b <;> simp [h, Ne.symm]
    have htb : (ringTightBinding L J).IsHermitian := by
      show ((dftMatrix L)ᴴ * _ * dftMatrix L)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hdiag.eq, ← Matrix.mul_assoc]; rfl
    show H_clkᴴ = H_clk
    simp only [H_clk, kronecker_conjTranspose, htb.eq, Matrix.conjTranspose_one]
  have hHtot_herm : H_tot.IsHermitian := by
    refine hHclk_herm.add ?_
    show (∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i))ᴴ = _
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul']
    have hP_herm : star (plateauProj (S i) b1 a1) = plateauProj (S i) a1 b1 := by
      by_cases h : a1 = b1
      · subst h; by_cases hx : a1 ∈ S i <;> simp [plateauProj, hx]
      · simp [plateauProj, h, Ne.symm h]
    have hG_herm : star (G i b2 a2) = G i a2 b2 := congrFun (congrFun (hGherm i).eq a2) b2
    rw [hP_herm, hG_herm, mul_comm]
  have hX_comm_clk : H_clk * X_tot = X_tot * H_clk := by
    simp only [H_clk, X_tot, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hX_comm_fock : fockEvol H_clk T * X_tot = X_tot * fockEvol H_clk T := by
    have hU_dft := dftMatrix_unitary hL
    have hfock_clk : fockEvol H_clk T =
        Matrix.kroneckerMap (· * ·) (fockEvol (ringTightBinding L J) T) (1 : Matrix D D ℂ) := by
      have hU_tot : Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ) *
          (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ = 1 ∧
          (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ *
          Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ) = 1 := by
        constructor <;> simp only [kronecker_conjTranspose, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, hU_dft.1, hU_dft.2, Matrix.mul_one, Matrix.one_kronecker_one]
      have hHclk_diag : H_clk = (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ *
          Matrix.diagonal (fun p : Fin L × D => (tightBindingDisp J (ringMomentum L p.1) : ℂ)) *
          Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ) := by
        have hd : Matrix.diagonal (fun p : Fin L × D => (tightBindingDisp J (ringMomentum L p.1) : ℂ)) =
            Matrix.kroneckerMap (· * ·)
              (Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)))
              (1 : Matrix D D ℂ) := by
          ext ⟨a1, a2⟩ ⟨b1, b2⟩
          by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
        rw [hd]
        simp only [H_clk, ringTightBinding, kronecker_conjTranspose, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [hHclk_diag]
      have h1 := fockEvol_unitary_conj (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ
        (Matrix.diagonal (fun p : Fin L × D => (tightBindingDisp J (ringMomentum L p.1) : ℂ)))
        (by simpa [Matrix.conjTranspose_conjTranspose] using hU_tot.2)
        (by simpa [Matrix.conjTranspose_conjTranspose] using hU_tot.1) T
      simp only [Matrix.conjTranspose_conjTranspose] at h1
      rw [h1, fockEvol_diagonal]
      have h2 := fockEvol_unitary_conj (dftMatrix L)ᴴ
        (Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)))
        (by simpa [Matrix.conjTranspose_conjTranspose] using hU_dft.2)
        (by simpa [Matrix.conjTranspose_conjTranspose] using hU_dft.1) T
      simp only [Matrix.conjTranspose_conjTranspose] at h2
      rw [show ringTightBinding L J = (dftMatrix L)ᴴ *
          Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)) *
          dftMatrix L from rfl, h2, fockEvol_diagonal]
      have hd2 : Matrix.diagonal (fun p : Fin L × D =>
            Complex.exp (-I * ((T * tightBindingDisp J (ringMomentum L p.1) : ℝ) : ℂ))) =
          Matrix.kroneckerMap (· * ·)
            (Matrix.diagonal (fun m : Fin L =>
              Complex.exp (-I * ((T * tightBindingDisp J (ringMomentum L m) : ℝ) : ℂ))))
            (1 : Matrix D D ℂ) := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
      rw [hd2]
      simp only [kronecker_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hfock_clk]
    simp only [X_tot, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hG_circ_eq :
      @inner ℂ _ _ ψ₀ (Matrix.toEuclideanLin (U_tot_idᴴ * X_tot * U_tot_id * X_tot) ψ₀) = G_circ := by
    have hmat : U_tot_idᴴ * X_tot * U_tot_id * X_tot =
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
          (U_circᴴ * X_imp * U_circ * X_imp) := by
      have hcancel : U_tot_idᴴ * X_tot * U_tot_id =
          (gateProd M V)ᴴ * X_tot * gateProd M V := by
        dsimp only [U_tot_id]
        rw [Matrix.conjTranspose_mul]
        calc (gateProd M V)ᴴ * (fockEvol H_clk T)ᴴ * X_tot * (fockEvol H_clk T * gateProd M V)
            = (gateProd M V)ᴴ * ((fockEvol H_clk T)ᴴ * (X_tot * fockEvol H_clk T)) * gateProd M V := by
                simp only [Matrix.mul_assoc]
          _ = (gateProd M V)ᴴ * ((fockEvol H_clk T)ᴴ * (fockEvol H_clk T * X_tot)) * gateProd M V := by
                rw [← hX_comm_fock]
          _ = (gateProd M V)ᴴ * (((fockEvol H_clk T)ᴴ * fockEvol H_clk T) * X_tot) * gateProd M V := by
                simp only [Matrix.mul_assoc]
          _ = (gateProd M V)ᴴ * X_tot * gateProd M V := by
                rw [fockEvol_unitary_left H_clk hHclk_herm T, Matrix.one_mul, Matrix.mul_assoc]
      rw [hcancel, hU_tot_kron]
      simp only [X_tot, kronecker_conjTranspose, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hmat]
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    change ∑ p : Fin L × D,
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (U_circᴴ * X_imp * U_circ * X_imp) *ᵥ ψ₀.ofLp) p *
          starRingEnd ℂ (ψ₀ p) =
      ((‖fejerWavepacket L W m₀ x₀‖ ^ 2 : ℝ) : ℂ) *
        ∑ d : D, ((U_circᴴ * X_imp * U_circ * X_imp) *ᵥ φ_data.ofLp) d * starRingEnd ℂ (φ_data d)
    have hnorm_fejer : ((‖fejerWavepacket L W m₀ x₀‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : Fin L, fejerWavepacket L W m₀ x₀ a * starRingEnd ℂ (fejerWavepacket L W m₀ x₀ a) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm_fejer, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    have hmv : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (U_circᴴ * X_imp * U_circ * X_imp) *ᵥ ψ₀.ofLp) (a1, a2) =
        fejerWavepacket L W m₀ x₀ a1 * ((U_circᴴ * X_imp * U_circ * X_imp) *ᵥ φ_data.ofLp) a2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, ψ₀]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
      · simp only [Matrix.one_apply_eq, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b2 _ => by ring
      · intro b1 _ hb1; simp [Matrix.one_apply_ne (Ne.symm hb1)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmv]
    change fejerWavepacket L W m₀ x₀ a1 * ((U_circᴴ * X_imp * U_circ * X_imp) *ᵥ φ_data.ofLp) a2 *
        starRingEnd ℂ (fejerWavepacket L W m₀ x₀ a1 * φ_data a2) = _
    rw [map_mul]; ring
  rw [← hG_circ_eq]
  -- Split `⟨ψ₀ | Uᴴ X U X | ψ₀⟩ - ⟨ψ₀ | Vᴴ X V X | ψ₀⟩` via two-vector Cauchy-Schwarz
  set ψ_X : EuclideanSpace ℂ (Fin L × D) := Matrix.toEuclideanLin X_tot ψ₀
  have hψ_X_eq : ψ_X = WithLp.toLp 2 (fun p : Fin L × D =>
      fejerWavepacket L W m₀ x₀ p.1 * (Matrix.toEuclideanLin X_imp φ_data) p.2) := by
    ext ⟨a1, a2⟩
    change (X_tot *ᵥ ψ₀.ofLp) (a1, a2) = fejerWavepacket L W m₀ x₀ a1 * (X_imp *ᵥ φ_data.ofLp) a2
    simp only [X_tot, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, ψ₀]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
    · simp only [Matrix.one_apply_eq, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b2 _ => by ring
    · intro b1 _ hb1; simp [Matrix.one_apply_ne (Ne.symm hb1)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hXφ_norm : ‖Matrix.toEuclideanLin X_imp φ_data‖ ≤ 1 := by
    calc ‖Matrix.toEuclideanLin X_imp φ_data‖ ≤ ‖X_imp‖ * ‖φ_data‖ := norm_toEuclideanLin_le X_imp φ_data
      _ ≤ 1 * 1 := mul_le_mul hX hφ (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hψ₀_norm : ‖ψ₀‖ ≤ 1 := by
    rw [show ψ₀ = WithLp.toLp 2 (fun p : Fin L × D => fejerWavepacket L W m₀ x₀ p.1 * φ_data p.2) from rfl,
      norm_kron_vec]
    calc ‖fejerWavepacket L W m₀ x₀‖ * ‖φ_data‖ ≤ 1 * 1 := mul_le_mul hfejer_norm hφ (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hψX_norm : ‖ψ_X‖ ≤ 1 := by
    rw [hψ_X_eq, norm_kron_vec]
    calc ‖fejerWavepacket L W m₀ x₀‖ * ‖Matrix.toEuclideanLin X_imp φ_data‖ ≤ 1 * 1 :=
        mul_le_mul hfejer_norm hXφ_norm (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hXtot_norm : ‖X_tot‖ ≤ 1 := by
    have hXop : ∀ v : EuclideanSpace ℂ (Fin L × D), ‖Matrix.toEuclideanLin X_tot v‖ ≤ 1 * ‖v‖ := by
      intro v
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun a1 _ => ?_
      let slice : EuclideanSpace ℂ D := WithLp.toLp 2 (fun a2 : D => v (a1, a2))
      have hslice_eq : ∑ a2 : D, ‖Matrix.toEuclideanLin X_tot v (a1, a2)‖ ^ 2 =
          ‖Matrix.toEuclideanLin X_imp slice‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        congr 2
        change (X_tot *ᵥ v.ofLp) (a1, a2) = (X_imp *ᵥ slice.ofLp) a2
        simp only [X_tot, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, slice]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
        · simp only [Matrix.one_apply_eq, one_mul]
        · intro b1 _ hb1; simp [Matrix.one_apply_ne (Ne.symm hb1)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hslice_norm : ∑ a2 : D, ‖v (a1, a2)‖ ^ 2 = ‖slice‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [hslice_eq, hslice_norm]
      have hle : ‖Matrix.toEuclideanLin X_imp slice‖ ≤ ‖slice‖ := by
        calc ‖Matrix.toEuclideanLin X_imp slice‖ ≤ ‖X_imp‖ * ‖slice‖ := norm_toEuclideanLin_le X_imp slice
          _ ≤ 1 * ‖slice‖ := mul_le_mul_of_nonneg_right hX (norm_nonneg _)
          _ = ‖slice‖ := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hXop
  have hU_tot_id_unit : U_tot_idᴴ * U_tot_id = 1 := by
    have hUcirc_unit : U_circᴴ * U_circ = 1 := by
      have hgen : ∀ (m : ℕ) (f : Fin m → Matrix D D ℂ) (hf : ∀ k, (f k).IsHermitian) (τ : Fin m → ℝ),
          (gateProd m (fun k => fockEvol (f k) (τ k)))ᴴ * gateProd m (fun k => fockEvol (f k) (τ k)) = 1 := by
        intro m
        induction m with
        | zero => intro _ _ _; simp [gateProd]
        | succ m ih =>
          intro f hf τ
          change (fockEvol (f (Fin.last m)) (τ (Fin.last m)) *
              gateProd m (fun k => fockEvol (f k.castSucc) (τ k.castSucc)))ᴴ *
              (fockEvol (f (Fin.last m)) (τ (Fin.last m)) *
              gateProd m (fun k => fockEvol (f k.castSucc) (τ k.castSucc))) = 1
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (fockEvol (f (Fin.last m)) (τ (Fin.last m)))ᴴ,
            fockEvol_unitary_left (f (Fin.last m)) (hf (Fin.last m)) (τ (Fin.last m)), Matrix.one_mul]
          exact ih (fun k => f k.castSucc) (fun k => hf k.castSucc) (fun k => τ k.castSucc)
      exact hgen M G hGherm t
    dsimp only [U_tot_id]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (fockEvol H_clk T)ᴴ,
      fockEvol_unitary_left H_clk hHclk_herm T, Matrix.one_mul, hU_tot_kron,
      kronecker_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hUcirc_unit, Matrix.one_kronecker_one]
  set u1 := Matrix.toEuclideanLin (fockEvol H_tot T) ψ₀
  set v1 := Matrix.toEuclideanLin U_tot_id ψ₀
  set u2 := Matrix.toEuclideanLin (fockEvol H_tot T) ψ_X
  set v2 := Matrix.toEuclideanLin U_tot_id ψ_X
  have hrew1 : G_imp = @inner ℂ _ _ u1 (Matrix.toEuclideanLin X_tot u2) := by
    dsimp only [G_imp, u1, u2, ψ_X]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, toEuclideanLin_mul_apply,
      inner_toEuclideanLin_conjTranspose_right, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  have hrew2 : @inner ℂ _ _ ψ₀ (Matrix.toEuclideanLin (U_tot_idᴴ * X_tot * U_tot_id * X_tot) ψ₀) =
      @inner ℂ _ _ v1 (Matrix.toEuclideanLin X_tot v2) := by
    dsimp only [v1, v2, ψ_X]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, toEuclideanLin_mul_apply,
      inner_toEuclideanLin_conjTranspose_right, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply]
  rw [hrew1, hrew2]
  have hdiff_id :
      @inner ℂ _ _ u1 (Matrix.toEuclideanLin X_tot u2) - @inner ℂ _ _ v1 (Matrix.toEuclideanLin X_tot v2) =
      @inner ℂ _ _ (u1 - v1) (Matrix.toEuclideanLin X_tot u2) +
      @inner ℂ _ _ v1 (Matrix.toEuclideanLin X_tot (u2 - v2)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [hdiff_id]
  have hu1v1 : ‖u1 - v1‖ ≤ ε_target / 2 := by
    have : u1 - v1 = Matrix.toEuclideanLin (fockEvol H_tot T - U_tot_id) ψ₀ := by
      dsimp only [u1, v1]; rw [map_sub, LinearMap.sub_apply]
    rw [this]
    exact hstate_err φ_data hφ
  have hu2v2 : ‖u2 - v2‖ ≤ ε_target / 2 := by
    have : u2 - v2 = Matrix.toEuclideanLin (fockEvol H_tot T - U_tot_id) ψ_X := by
      dsimp only [u2, v2]; rw [map_sub, LinearMap.sub_apply]
    rw [this, hψ_X_eq]
    exact hstate_err (Matrix.toEuclideanLin X_imp φ_data) hXφ_norm
  have hXu2 : ‖Matrix.toEuclideanLin X_tot u2‖ ≤ 1 := by
    calc ‖Matrix.toEuclideanLin X_tot u2‖ ≤ ‖X_tot‖ * ‖u2‖ := norm_toEuclideanLin_le X_tot u2
      _ ≤ 1 * 1 := mul_le_mul hXtot_norm
          (by dsimp only [u2]; rw [norm_toEuclideanLin_unitary (fockEvol_unitary_left H_tot hHtot_herm T)]; exact hψX_norm)
          (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hv1_norm : ‖v1‖ ≤ 1 := by
    dsimp only [v1]; rw [norm_toEuclideanLin_unitary hU_tot_id_unit]; exact hψ₀_norm
  have hXdiff : ‖Matrix.toEuclideanLin X_tot (u2 - v2)‖ ≤ ε_target / 2 := by
    calc ‖Matrix.toEuclideanLin X_tot (u2 - v2)‖ ≤ ‖X_tot‖ * ‖u2 - v2‖ := norm_toEuclideanLin_le X_tot (u2 - v2)
      _ ≤ 1 * (ε_target / 2) := mul_le_mul hXtot_norm hu2v2 (norm_nonneg _) (by norm_num)
      _ = ε_target / 2 := one_mul _
  calc ‖@inner ℂ _ _ (u1 - v1) (Matrix.toEuclideanLin X_tot u2) +
          @inner ℂ _ _ v1 (Matrix.toEuclideanLin X_tot (u2 - v2))‖
      ≤ ‖@inner ℂ _ _ (u1 - v1) (Matrix.toEuclideanLin X_tot u2)‖ +
        ‖@inner ℂ _ _ v1 (Matrix.toEuclideanLin X_tot (u2 - v2))‖ := norm_add_le _ _
    _ ≤ ‖u1 - v1‖ * ‖Matrix.toEuclideanLin X_tot u2‖ +
        ‖v1‖ * ‖Matrix.toEuclideanLin X_tot (u2 - v2)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ (ε_target / 2) * 1 + 1 * (ε_target / 2) :=
        add_le_add
          (mul_le_mul hu1v1 hXu2 (norm_nonneg _) (by positivity))
          (mul_le_mul hv1_norm hXdiff (norm_nonneg _) (by norm_num))
    _ = ε_target := by ring

/-- **Theorem 8 Explicit Error-Budget Discharge (Eliminates `herr`):**
    For any `N, K, M`, positive single-particle gap `Δ > 0`, gate durations `t : Fin M → ℝ`,
    and unit-scale 3-body interaction parameters, explicitly constructs concrete inverse
    temperature `β > 0`, weak-coupling scale `g > 0`, and Sidon detuning `Δ_min > 0` such
    that the full Theorem 8 error sum (Gibbs Lipschitz + thermal excitation + `M`-gate RWA)
    is strictly `≤ 1 / 10`. -/
theorem theorem_eight_error_budget_discharged
    {N M : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (W_bare_norm W_res_norm B_sp_unit : ℝ)
    (hWbare : 0 ≤ W_bare_norm) (hWres : 0 ≤ W_res_norm) (hBsp : 0 ≤ B_sp_unit)
    (t : Fin M → ℝ) (ht : ∀ j : Fin M, 0 ≤ t j) :
    ∃ β > 0, ∃ g > 0, ∃ Δ_min > 0,
      2 * β * (g * W_bare_norm) +
      2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) +
      ∑ j : Fin M,
        (2 * (g * B_sp_unit / Δ_min) +
          t j * ((g * B_sp_unit / Δ_min) * (2 * (g * W_res_norm) + g * B_sp_unit))) ≤ 1 / 10 := by
  set C_card : ℝ := (Fintype.card (Fin N → Bool) : ℝ) + 1
  have hC_ge : 1 ≤ C_card := by
    have : (0 : ℝ) ≤ (Fintype.card (Fin N → Bool) : ℝ) := Nat.cast_nonneg _
    linarith
  set β : ℝ := (Real.log (60 * C_card) + 1) / Δ
  have hlog_nn : 0 ≤ Real.log (60 * C_card) := Real.log_nonneg (by linarith)
  have hβ_pos : 0 < β := div_pos (by linarith) hΔ
  set g : ℝ := 1 / (60 * β * (W_bare_norm + 1))
  have hg_pos : 0 < g := by positivity
  set T : ℝ := ∑ j : Fin M, t j
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun j _ => ht j
  set A_rwa : ℝ :=
    (M : ℝ) * (2 * (g * B_sp_unit)) +
    T * ((g * B_sp_unit) * (2 * (g * W_res_norm) + g * B_sp_unit))
  have hA_nn : 0 ≤ A_rwa := by positivity
  set Δ_min : ℝ := 30 * A_rwa + 1
  have hΔmin_pos : 0 < Δ_min := by linarith
  refine ⟨β, hβ_pos, g, hg_pos, Δ_min, hΔmin_pos, ?_⟩
  have hterm1 : 2 * β * (g * W_bare_norm) ≤ 1 / 30 := by
    dsimp only [g]
    have hden_pos : 0 < 60 * β * (W_bare_norm + 1) := by positivity
    rw [show 2 * β * (1 / (60 * β * (W_bare_norm + 1)) * W_bare_norm) =
        (2 * β * W_bare_norm) / (60 * β * (W_bare_norm + 1)) by ring]
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 30)]
    nlinarith
  have hterm2 : 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) ≤ 1 / 30 := by
    have hβΔ : β * Δ = Real.log (60 * C_card) + 1 := div_mul_cancel₀ _ (ne_of_gt hΔ)
    have hexp_le : Real.exp (-(β * Δ)) ≤ 1 / (60 * C_card) := by
      rw [hβΔ, Real.exp_neg, Real.exp_add, Real.exp_log (by linarith : 0 < 60 * C_card)]
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
    have hcard_le : ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) ≤ C_card := by
      have h1 : Fintype.card (Fin N → Bool) - 1 ≤ Fintype.card (Fin N → Bool) := Nat.sub_le _ _
      have h2 : ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) ≤ (Fintype.card (Fin N → Bool) : ℝ) :=
        Nat.cast_le.mpr h1
      linarith
    calc 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ))
        ≤ 2 * C_card * (1 / (60 * C_card)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcard_le (by norm_num)) hexp_le
            (le_of_lt (Real.exp_pos _)) (by linarith)
      _ = 1 / 30 := by
          have hCne : C_card ≠ 0 := by linarith
          field_simp [hCne]; ring
  have hterm3 :
      ∑ j : Fin M,
        (2 * (g * B_sp_unit / Δ_min) +
          t j * ((g * B_sp_unit / Δ_min) * (2 * (g * W_res_norm) + g * B_sp_unit))) ≤ 1 / 30 := by
    have hsum_eq :
        (∑ j : Fin M,
          (2 * (g * B_sp_unit / Δ_min) +
            t j * ((g * B_sp_unit / Δ_min) * (2 * (g * W_res_norm) + g * B_sp_unit)))) =
        A_rwa / Δ_min := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hfac : (∑ j : Fin M, t j * ((g * B_sp_unit / Δ_min) * (2 * (g * W_res_norm) + g * B_sp_unit))) =
          T * ((g * B_sp_unit / Δ_min) * (2 * (g * W_res_norm) + g * B_sp_unit)) := by
        rw [← Finset.sum_mul]
      rw [hfac]
      dsimp only [A_rwa]
      field_simp [ne_of_gt hΔmin_pos]
    rw [hsum_eq]
    rw [div_le_div_iff₀ hΔmin_pos (by norm_num : (0 : ℝ) < 30)]
    dsimp only [Δ_min]
    linarith
  linarith

/-- **Theorem 8 Concrete Circuit-to-BQP Closure Without `herr` Assumption:**
    Given any concrete `M`-gate unitary circuit `U_gate`, single-particle gap `Δ > 0`, and
    unit-scale dressed 3-body interaction, explicitly instantiates `β > 0`, coupling scale
    `g > 0`, and Sidon detuning `Δ_min > 0` via `theorem_eight_error_budget_discharged` so
    that the `≤ 1/10` error bound is **proved** (not assumed) and the `±7/30` BQP decision
    gap holds directly on the bare-basis equilibrium Green's function `G_meas_bare`. -/
theorem theorem_eight_circuit_bqp_no_err_assumption
    {n N K M : ℕ} (hn : 0 < n)
    (U_gate : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU_gate : ∀ j : Fin M, (U_gate j)ᴴ * U_gate j = 1)
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (ε : Fin N → ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hmode_gap : ∀ p : Fin N, Δ ≤ |ε p|)
    (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hA : ‖A_bare‖ ≤ 1) (hB : ‖B_bare‖ ≤ 1)
    (coeff_unit : Fin K → ℂ)
    (u1 u2 u3 v1 v2 v3 : Fin K → Fin N → ℂ)
    (hu1 : ∀ m, ∑ p, ‖u1 m p‖ ^ 2 ≤ 1) (hu2 : ∀ m, ∑ p, ‖u2 m p‖ ^ 2 ≤ 1)
    (hu3 : ∀ m, ∑ p, ‖u3 m p‖ ^ 2 ≤ 1)
    (hv1 : ∀ m, ∑ p, ‖v1 m p‖ ^ 2 ≤ 1) (hv2 : ∀ m, ∑ p, ‖v2 m p‖ ^ 2 ≤ 1)
    (hv3 : ∀ m, ∑ p, ‖v3 m p‖ ^ 2 ≤ 1)
    (hu1_above : ∀ m p, ε p < 0 → u1 m p = 0)
    (hv3_above : ∀ m p, ε p < 0 → v3 m p = 0)
    (t : Fin M → ℝ) (ht : ∀ j, 0 ≤ t j) :
    let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
    let i₀ : Fin N → Bool := fermiSeaConfig ε
    let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    ∃ β : ℝ, 0 < β ∧ ∃ g : ℝ, 0 < g ∧ ∃ Δ_min : ℝ, 0 < Δ_min ∧
      let coeff : Fin K → ℂ := fun m => (g : ℂ) * coeff_unit m
      let W_half : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
        ∑ m : Fin K, coeff m •
          (dressedCreate (u1 m) * dressedCreate (u2 m) * dressedCreate (u3 m) *
           dressedAnnihilate (v1 m) * dressedAnnihilate (v2 m) * dressedAnnihilate (v3 m))
      let W_dressed := W_half + W_halfᴴ
      let W_bare := U * W_dressed * Uᴴ
      let H_bare := U * H₀_diag * Uᴴ + W_bare
      let T := ∑ j : Fin M, t j
      let W_off := offResonantMask E Δ_min W_dressed
      let W_res := W_dressed - W_off
      let V : Fin M → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun j => fockEvol (H₀_diag + W_res) (t j)
      let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
      let U_C := gateProd M U_gate
      let p_acc := circuitAcceptProb hn U_C
      let r := (I ^ M * Complex.exp (I * ((-E i₀ : ℝ) * T)) * G_meas_bare).re
      (@inner ℂ _ _ (fockBasisVec i₀)
        (Matrix.toEuclideanLin ((Uᴴ * A_bare * U) * gateProd M V * (Uᴴ * B_bare * U)) (fockBasisVec i₀)) =
       (-I) ^ M *
        @inner ℂ _ _ (circuitInitState n)
          (Matrix.toEuclideanLin (U_Cᴴ * circuitOutputZ hn * U_C) (circuitInitState n))) →
      (2 / 3 ≤ p_acc → r ≤ -(7 / 30)) ∧ (p_acc ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro E i₀ H₀_diag
  set W_half_unit : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    ∑ m : Fin K, coeff_unit m •
      (dressedCreate (u1 m) * dressedCreate (u2 m) * dressedCreate (u3 m) *
       dressedAnnihilate (v1 m) * dressedAnnihilate (v2 m) * dressedAnnihilate (v3 m))
  set W_dr_unit := W_half_unit + W_half_unitᴴ
  set W_bare_unit := U * W_dr_unit * Uᴴ
  set B_sp_unit : ℝ := 2 * (∑ m : Fin K, ‖coeff_unit m‖) * (Real.sqrt (N : ℝ)) ^ 6
  have hBsp_nn : 0 ≤ B_sp_unit := by positivity
  -- Use `‖W_dr_unit‖ + B_sp_unit` as a Δ_min-independent upper bound on `‖W_res_unit‖`:
  -- since `‖W_res‖ = ‖W_dressed - W_off‖ ≤ ‖W_dressed‖ + ‖W_off‖ ≤ ‖W_dressed‖ + B_sp`.
  have hres_ub : 0 ≤ ‖W_dr_unit‖ + B_sp_unit := add_nonneg (norm_nonneg _) hBsp_nn
  rcases theorem_eight_error_budget_discharged (N := N) (M := M) hΔ
      ‖W_bare_unit‖ (‖W_dr_unit‖ + B_sp_unit) B_sp_unit
      (norm_nonneg _) hres_ub hBsp_nn t ht with
    ⟨β, hβ_pos, g, hg_pos, Δ_min, hΔmin_pos, hbudg⟩
  refine ⟨β, hβ_pos, g, hg_pos, Δ_min, hΔmin_pos, ?_⟩
  intro coeff W_half W_dressed W_bare H_bare T W_off W_res V G_meas_bare U_C p_acc r hcirc_match
  have hW_half_scale : W_half = (g : ℂ) • W_half_unit := by
    dsimp only [W_half, W_half_unit, coeff]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul]
  have hW_dr_scale : W_dressed = (g : ℂ) • W_dr_unit := by
    dsimp only [W_dressed, W_dr_unit]
    rw [hW_half_scale, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_add]
  have hW_bare_scale : W_bare = (g : ℂ) • W_bare_unit := by
    dsimp only [W_bare, W_bare_unit]
    rw [hW_dr_scale, Matrix.mul_smul, Matrix.smul_mul]
  have hW_bare_norm : ‖W_bare‖ = g * ‖W_bare_unit‖ := by
    rw [hW_bare_scale, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
  have hBsp_eq : 2 * (∑ m : Fin K, ‖coeff m‖) * (Real.sqrt (N : ℝ)) ^ 6 = g * B_sp_unit := by
    dsimp only [coeff, B_sp_unit]
    have hsum : ∑ m : Fin K, ‖(g : ℂ) * coeff_unit m‖ = g * ∑ m : Fin K, ‖coeff_unit m‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
    rw [hsum]; ring
  have hW_off_norm : ‖W_off‖ ≤ g * B_sp_unit := by
    set S : ℝ := Real.sqrt (N : ℝ)
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    have hWdr_herm : W_dressed.IsHermitian := by
      show (W_half + W_halfᴴ)ᴴ = W_half + W_halfᴴ
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    let term : Fin K → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun m =>
      coeff m • (dressedCreate (u1 m) * dressedCreate (u2 m) * dressedCreate (u3 m) *
        dressedAnnihilate (v1 m) * dressedAnnihilate (v2 m) * dressedAnnihilate (v3 m))
    have hterm_rc : ∀ m : Fin K,
        (∀ a, ∑ b, ‖term m a b‖ ≤ ‖coeff m‖ * S ^ 6) ∧
        (∀ b, ∑ a, ‖term m a b‖ ≤ ‖coeff m‖ * S ^ 6) := fun m =>
      three_body_dressed_row_col_l1 (coeff m)
        (dressedCreate (u1 m)) (dressedCreate (u2 m)) (dressedCreate (u3 m))
        (dressedAnnihilate (v1 m)) (dressedAnnihilate (v2 m)) (dressedAnnihilate (v3 m)) hS
        (dressedCreate_row_col_l1 (u1 m) (l1_le_sqrt_card_of_l2_le_one (u1 m) (hu1 m))).1
        (dressedCreate_row_col_l1 (u1 m) (l1_le_sqrt_card_of_l2_le_one (u1 m) (hu1 m))).2
        (dressedCreate_row_col_l1 (u2 m) (l1_le_sqrt_card_of_l2_le_one (u2 m) (hu2 m))).1
        (dressedCreate_row_col_l1 (u2 m) (l1_le_sqrt_card_of_l2_le_one (u2 m) (hu2 m))).2
        (dressedCreate_row_col_l1 (u3 m) (l1_le_sqrt_card_of_l2_le_one (u3 m) (hu3 m))).1
        (dressedCreate_row_col_l1 (u3 m) (l1_le_sqrt_card_of_l2_le_one (u3 m) (hu3 m))).2
        (dressedAnnihilate_row_col_l1 (v1 m) (l1_le_sqrt_card_of_l2_le_one (v1 m) (hv1 m))).1
        (dressedAnnihilate_row_col_l1 (v1 m) (l1_le_sqrt_card_of_l2_le_one (v1 m) (hv1 m))).2
        (dressedAnnihilate_row_col_l1 (v2 m) (l1_le_sqrt_card_of_l2_le_one (v2 m) (hv2 m))).1
        (dressedAnnihilate_row_col_l1 (v2 m) (l1_le_sqrt_card_of_l2_le_one (v2 m) (hv2 m))).2
        (dressedAnnihilate_row_col_l1 (v3 m) (l1_le_sqrt_card_of_l2_le_one (v3 m) (hv3 m))).1
        (dressedAnnihilate_row_col_l1 (v3 m) (l1_le_sqrt_card_of_l2_le_one (v3 m) (hv3 m))).2
    have hWhalf_sp : ∀ x : Fin N → Bool,
        (∑ y, ‖W_half x y‖ ≤ (∑ m : Fin K, ‖coeff m‖) * S ^ 6) ∧
        (∑ y, ‖W_half y x‖ ≤ (∑ m : Fin K, ‖coeff m‖) * S ^ 6) := by
      intro x
      constructor
      · calc ∑ y, ‖W_half x y‖
            = ∑ y, ‖∑ m : Fin K, term m x y‖ := Finset.sum_congr rfl fun y _ => by simp [W_half, term, Matrix.sum_apply]
          _ ≤ ∑ y, ∑ m : Fin K, ‖term m x y‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
          _ = ∑ m : Fin K, ∑ y, ‖term m x y‖ := Finset.sum_comm
          _ ≤ ∑ m : Fin K, ‖coeff m‖ * S ^ 6 := Finset.sum_le_sum fun m _ => (hterm_rc m).1 x
          _ = (∑ m : Fin K, ‖coeff m‖) * S ^ 6 := (Finset.sum_mul _ _ _).symm
      · calc ∑ y, ‖W_half y x‖
            = ∑ y, ‖∑ m : Fin K, term m y x‖ := Finset.sum_congr rfl fun y _ => by simp [W_half, term, Matrix.sum_apply]
          _ ≤ ∑ y, ∑ m : Fin K, ‖term m y x‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
          _ = ∑ m : Fin K, ∑ y, ‖term m y x‖ := Finset.sum_comm
          _ ≤ ∑ m : Fin K, ‖coeff m‖ * S ^ 6 := Finset.sum_le_sum fun m _ => (hterm_rc m).2 x
          _ = (∑ m : Fin K, ‖coeff m‖) * S ^ 6 := (Finset.sum_mul _ _ _).symm
    have hWdr_row : ∀ x, ∑ y, ‖W_dressed x y‖ ≤ g * B_sp_unit := fun x => by
      rw [← hBsp_eq]
      calc ∑ y, ‖W_dressed x y‖ ≤ ∑ y, (‖W_half x y‖ + ‖W_halfᴴ x y‖) :=
            Finset.sum_le_sum fun y _ => norm_add_le _ _
        _ = (∑ y, ‖W_half x y‖) + (∑ y, ‖W_half y x‖) := by
            rw [Finset.sum_add_distrib]; congr 1
            refine Finset.sum_congr rfl fun y _ => by simp [Matrix.conjTranspose_apply]
        _ ≤ (∑ m : Fin K, ‖coeff m‖) * S ^ 6 + (∑ m : Fin K, ‖coeff m‖) * S ^ 6 :=
            add_le_add (hWhalf_sp x).1 (hWhalf_sp x).2
        _ = 2 * (∑ m : Fin K, ‖coeff m‖) * S ^ 6 := by ring
    have hWdr_col : ∀ y, ∑ x, ‖W_dressed x y‖ ≤ g * B_sp_unit := fun y => by
      rw [← hBsp_eq]
      calc ∑ x, ‖W_dressed x y‖ ≤ ∑ x, (‖W_half x y‖ + ‖W_halfᴴ x y‖) :=
            Finset.sum_le_sum fun x _ => norm_add_le _ _
        _ = (∑ x, ‖W_half x y‖) + (∑ x, ‖W_half y x‖) := by
            rw [Finset.sum_add_distrib]; congr 1
            refine Finset.sum_congr rfl fun x _ => by simp [Matrix.conjTranspose_apply]
        _ ≤ (∑ m : Fin K, ‖coeff m‖) * S ^ 6 + (∑ m : Fin K, ‖coeff m‖) * S ^ 6 :=
            add_le_add (hWhalf_sp y).2 (hWhalf_sp y).1
        _ = 2 * (∑ m : Fin K, ‖coeff m‖) * S ^ 6 := by ring
    have hmask := off_resonant_mask_spec E Δ_min W_dressed hWdr_herm hWdr_row hWdr_col
    have hschur := schur_test_opNorm_le W_off (R := g * B_sp_unit) (C := g * B_sp_unit)
      (mul_nonneg (le_of_lt hg_pos) hBsp_nn) (mul_nonneg (le_of_lt hg_pos) hBsp_nn) hmask.2.2.1 hmask.2.2.2
    simpa [Real.sqrt_mul_self (mul_nonneg (le_of_lt hg_pos) hBsp_nn)] using hschur
  have hW_res_norm : ‖W_res‖ ≤ g * (‖W_dr_unit‖ + B_sp_unit) := by
    calc ‖W_res‖ = ‖W_dressed - W_off‖ := rfl
      _ ≤ ‖W_dressed‖ + ‖W_off‖ := norm_sub_le _ _
      _ ≤ g * ‖W_dr_unit‖ + g * B_sp_unit := by
          rw [hW_dr_scale, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
          exact add_le_add (le_refl _) hW_off_norm
      _ = g * (‖W_dr_unit‖ + B_sp_unit) := by ring
  have herr :
      2 * β * ‖W_bare‖ +
        2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) +
        ∑ j : Fin M, (2 * ((2 * (∑ m : Fin K, ‖coeff m‖) * (Real.sqrt (N : ℝ)) ^ 6) / Δ_min) +
          t j * (((2 * (∑ m : Fin K, ‖coeff m‖) * (Real.sqrt (N : ℝ)) ^ 6) / Δ_min) *
            (2 * ‖W_res‖ + 2 * (∑ m : Fin K, ‖coeff m‖) * (Real.sqrt (N : ℝ)) ^ 6))) ≤ 1 / 10 := by
    rw [hW_bare_norm, hBsp_eq]
    have hsum_le :
        (∑ j : Fin M, (2 * (g * B_sp_unit / Δ_min) +
          t j * ((g * B_sp_unit / Δ_min) * (2 * ‖W_res‖ + g * B_sp_unit)))) ≤
        (∑ j : Fin M, (2 * (g * B_sp_unit / Δ_min) +
          t j * ((g * B_sp_unit / Δ_min) * (2 * (g * (‖W_dr_unit‖ + B_sp_unit)) + g * B_sp_unit)))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine add_le_add (le_refl _) ?_
      refine mul_le_mul_of_nonneg_left ?_ (ht j)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    linarith
  exact theorem_eight_concrete_circuit_bqp_closure hn U_gate hU_gate U hU1 hU2 ε
    (le_of_lt hβ_pos) hΔmin_pos hmode_gap A_bare B_bare hA hB coeff u1 u2 u3 v1 v2 v3
    hu1 hu2 hu3 hv1 hv2 hv3 hu1_above hv3_above t ht hcirc_match herr

end CorrelatorAndErrorBudgetClosure

/-! ## Part I: Unconditional Theorem 8 Closure & Explicit Theorem 7 β=0 Trace Correlator Closure -/

section TheoremEightUnconditional

/-- A concrete 2-qubit unitary gate acting on distinct qubits `q₁ < q₂` of an `n`-qubit register. -/
structure TwoQubitGate (n : ℕ) where
  q₁ : Fin n
  q₂ : Fin n
  hlt : q₁.1 < q₂.1
  U₄ : Matrix (Bool × Bool) (Bool × Bool) ℂ
  hunit : U₄ᴴ * U₄ = 1

/-- The `2^n × 2^n` unitary matrix obtained by lifting a 2-qubit gate `g` to `n` qubits. -/
def liftTwoQubitGate {n : ℕ} (g : TwoQubitGate n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x =>
    if ∀ q : Fin n, q ≠ g.q₁ → q ≠ g.q₂ → y q = x q then
      g.U₄ (y g.q₁, y g.q₂) (x g.q₁, x g.q₂)
    else 0

/-- Adjoint of a 2-qubit gate. -/
noncomputable def TwoQubitGate.adjoint {n : ℕ} (g : TwoQubitGate n) : TwoQubitGate n where
  q₁ := g.q₁
  q₂ := g.q₂
  hlt := g.hlt
  U₄ := g.U₄ᴴ
  hunit := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp g.hunit

/-- Output-qubit `Z_0` gate as a 2-qubit gate on qubits `(0, 1)` (`2 ≤ n`). -/
def z0TwoQubitGate {n : ℕ} (hn2 : 2 ≤ n) : TwoQubitGate n where
  q₁ := ⟨0, by omega⟩
  q₂ := ⟨1, by omega⟩
  hlt := by norm_num
  U₄ := Matrix.diagonal fun b => if b.1 then (-1 : ℂ) else 1
  hunit := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.of_apply,
        Matrix.one_apply_eq]
      rw [Finset.sum_eq_single a]
      · cases a.1 <;> simp
      · intro k _ hka; simp [hka]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.of_apply,
        Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hka : k = a
      · subst hka; simp [hab]
      · simp [hka]

private lemma liftTwoQubitGate_adjoint {n : ℕ} (g : TwoQubitGate n) :
    liftTwoQubitGate g.adjoint = (liftTwoQubitGate g)ᴴ := by
  ext y x
  unfold liftTwoQubitGate TwoQubitGate.adjoint
  simp only [Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases h1 : ∀ q : Fin n, q ≠ g.q₁ → q ≠ g.q₂ → y q = x q
  · have h2 : ∀ q : Fin n, q ≠ g.q₁ → q ≠ g.q₂ → x q = y q := fun q a b => (h1 q a b).symm
    rw [ite_cond_eq_true _ _ (eq_true h1), ite_cond_eq_true _ _ (eq_true h2)]
  · have h2 : ¬(∀ q : Fin n, q ≠ g.q₁ → q ≠ g.q₂ → x q = y q) := fun hc => h1 fun q a b => (hc q a b).symm
    rw [ite_cond_eq_false _ _ (eq_false h1), ite_cond_eq_false _ _ (eq_false h2), star_zero]

private lemma liftTwoQubitGate_z0 {n : ℕ} (hn2 : 2 ≤ n) :
    liftTwoQubitGate (z0TwoQubitGate hn2) = circuitOutputZ (by omega) := by
  ext y x
  simp only [liftTwoQubitGate, z0TwoQubitGate, circuitOutputZ, Matrix.of_apply, Matrix.diagonal]
  by_cases hyx : y = x
  · subst hyx; simp
  · have : ¬(∀ q : Fin n, q ≠ ⟨0, by omega⟩ → q ≠ ⟨1, by omega⟩ → y q = x q) ∨
        (y ⟨0, by omega⟩, y ⟨1, by omega⟩) ≠ (x ⟨0, by omega⟩, x ⟨1, by omega⟩) := by
      by_contra h
      push Not at h
      apply hyx; funext q
      by_cases h0 : q = ⟨0, by omega⟩
      · subst h0; exact congrArg Prod.fst h.2
      · by_cases h1 : q = ⟨1, by omega⟩
        · subst h1; exact congrArg Prod.snd h.2
        · exact h.1 q h0 h1
    rcases this with h1 | h2
    · simp [hyx, h1]
    · simp [hyx, h2]

theorem liftTwoQubitGate_unitary {n : ℕ} (g : TwoQubitGate n) :
    (liftTwoQubitGate g)ᴴ * liftTwoQubitGate g = 1 := by
  have hne : g.q₁ ≠ g.q₂ := fun h => by have := g.hlt; rw [h] at this; exact lt_irrefl _ this
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftTwoQubitGate, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hother : ∀ q : Fin n, q ≠ g.q₁ → q ≠ g.q₂ → y q = x q
  · let f : Bool × Bool → (Fin n → Bool) := fun b =>
      Function.update (Function.update x g.q₁ b.1) g.q₂ b.2
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1 : f a g.q₁ = f b g.q₁ := congrFun hab g.q₁
      have h2 : f a g.q₂ = f b g.q₂ := congrFun hab g.q₂
      simp only [f, Function.update_of_ne hne, Function.update_self] at h1 h2
      exact Prod.ext h1 h2
    have hsub : (Finset.univ.image f) ⊆ Finset.univ := Finset.subset_univ _
    have hzero : ∀ z ∈ Finset.univ, z ∉ Finset.univ.image f →
        star (if ∀ q, q ≠ g.q₁ → q ≠ g.q₂ → z q = y q then g.U₄ (z g.q₁, z g.q₂) (y g.q₁, y g.q₂) else 0) *
          (if ∀ q, q ≠ g.q₁ → q ≠ g.q₂ → z q = x q then g.U₄ (z g.q₁, z g.q₂) (x g.q₁, x g.q₂) else 0) = 0 := by
      intro z _ hz
      have hnot : ¬(∀ q, q ≠ g.q₁ → q ≠ g.q₂ → z q = x q) := by
        intro hzx
        apply hz
        refine Finset.mem_image.mpr ⟨(z g.q₁, z g.q₂), Finset.mem_univ _, ?_⟩
        funext q
        by_cases hq2 : q = g.q₂
        · subst hq2; simp [f]
        · by_cases hq1 : q = g.q₁
          · subst hq1; simp [f, Function.update_of_ne hq2]
          · simp [f, Function.update_of_ne hq2, Function.update_of_ne hq1, (hzx q hq1 hq2).symm]
      simp [hnot]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ h => hf_inj h)]
    have hterm : ∀ b : Bool × Bool,
        star (if ∀ q, q ≠ g.q₁ → q ≠ g.q₂ → f b q = y q then g.U₄ (f b g.q₁, f b g.q₂) (y g.q₁, y g.q₂) else 0) *
          (if ∀ q, q ≠ g.q₁ → q ≠ g.q₂ → f b q = x q then g.U₄ (f b g.q₁, f b g.q₂) (x g.q₁, x g.q₂) else 0) =
        star (g.U₄ b (y g.q₁, y g.q₂)) * g.U₄ b (x g.q₁, x g.q₂) := by
      intro b
      have hfx : ∀ q, q ≠ g.q₁ → q ≠ g.q₂ → f b q = x q := fun q h1 h2 => by
        simp [f, Function.update_of_ne h1, Function.update_of_ne h2]
      have hfy : ∀ q, q ≠ g.q₁ → q ≠ g.q₂ → f b q = y q := fun q h1 h2 =>
        (hfx q h1 h2).trans (hother q h1 h2).symm
      have hb : (f b g.q₁, f b g.q₂) = b := by
        ext <;> simp [f, Function.update_of_ne hne]
      rw [ite_cond_eq_true _ _ (eq_true hfy), ite_cond_eq_true _ _ (eq_true hfx), hb]
    simp_rw [hterm]
    have hu := congrFun (congrFun g.hunit (y g.q₁, y g.q₂)) (x g.q₁, x g.q₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu
    rw [hu]
    have heq_iff : ((y g.q₁, y g.q₂) = (x g.q₁, x g.q₂)) ↔ y = x := by
      constructor
      · intro h; funext q
        by_cases h1 : q = g.q₁
        · subst h1; exact congrArg Prod.fst h
        · by_cases h2 : q = g.q₂
          · subst h2; exact congrArg Prod.snd h
          · exact hother q h1 h2
      · intro h; subst h; rfl
    simp [heq_iff]
  · have hne_yx : y ≠ x := fun h => hother (fun q _ _ => by rw [h])
    simp only [hne_yx, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzx : ∀ q, q ≠ g.q₁ → q ≠ g.q₂ → z q = x q
    · have hzy : ¬(∀ q, q ≠ g.q₁ → q ≠ g.q₂ → z q = y q) := fun h =>
        hother (fun q h1 h2 => (h q h1 h2).symm.trans (hzx q h1 h2))
      simp [hzy]
    · simp [hzx]

/-- The `(2M + 1)`-step uncompute sequence `[U_0, ..., U_{M-1}, Z_0, U_{M-1}ᴴ, ..., U_0ᴴ]`. -/
noncomputable def uncomputeSteps {n M : ℕ} (hn2 : 2 ≤ n)
    (gates : Fin M → TwoQubitGate n) : Fin (2 * M + 1) → TwoQubitGate n :=
  fun j =>
    if h1 : j.1 < M then gates ⟨j.1, h1⟩
    else if h2 : j.1 = M then z0TwoQubitGate hn2
    else (gates ⟨2 * M - j.1, by omega⟩).adjoint

private lemma gateProd_succ_left {D : Type*} [Fintype D] [DecidableEq D]
    (m : ℕ) (f : Fin (m + 1) → Matrix D D ℂ) :
    gateProd (m + 1) f = gateProd m (fun j => f j.succ) * f 0 := by
  induction m with
  | zero => simp [gateProd]
  | succ m ih =>
    change f (Fin.last (m + 1)) * gateProd (m + 1) (fun k => f k.castSucc) =
      (f (Fin.last m).succ * gateProd m (fun k => f k.castSucc.succ)) * f 0
    rw [ih (fun k => f k.castSucc), Matrix.mul_assoc]
    rfl

private lemma gateProd_append {D : Type*} [Fintype D] [DecidableEq D]
    (a b : ℕ) (f : Fin (a + b) → Matrix D D ℂ) :
    gateProd (a + b) f =
      gateProd b (fun j => f ⟨a + j.1, by omega⟩) * gateProd a (fun j => f ⟨j.1, by omega⟩) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, gateProd, Matrix.one_mul]
    congr 1
  | succ b ih =>
    change f (Fin.last (a + b)) * gateProd (a + b) (fun k => f k.castSucc) =
      (f ⟨a + b, by omega⟩ * gateProd b (fun j => f ⟨a + j.1, by omega⟩)) *
        gateProd a (fun j => f ⟨j.1, by omega⟩)
    rw [Matrix.mul_assoc]
    congr 1
    exact ih (fun k => f k.castSucc)

private lemma gateProd_congr_len {D : Type*} [Fintype D] [DecidableEq D]
    {a b : ℕ} (h : a = b) (f : Fin a → Matrix D D ℂ) (g : Fin b → Matrix D D ℂ)
    (hfg : ∀ (i : ℕ) (hi : i < a), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    gateProd a f = gateProd b g := by
  subst h
  congr 1; funext ⟨i, hi⟩; exact hfg i hi

private lemma gateProd_reverse_adjoint {D : Type*} [Fintype D] [DecidableEq D]
    (m : ℕ) (V : Fin m → Matrix D D ℂ) :
    gateProd m (fun j => (V ⟨m - 1 - j.1, by omega⟩)ᴴ) = (gateProd m V)ᴴ := by
  induction m with
  | zero => simp [gateProd]
  | succ m ih =>
    rw [gateProd_succ_left]
    have hfirst : (V ⟨m + 1 - 1 - (0 : Fin (m + 1)).1, by omega⟩)ᴴ = (V (Fin.last m))ᴴ := by
      rfl
    have hrest : gateProd m (fun j : Fin m => (V ⟨m + 1 - 1 - j.succ.1, by omega⟩)ᴴ) =
        (gateProd m (fun k : Fin m => V k.castSucc))ᴴ := by
      rw [← ih (fun k => V k.castSucc)]
      congr 1; funext j; congr 1; congr 1; ext; dsimp; omega
    change gateProd m (fun j : Fin m => (V ⟨m + 1 - 1 - j.succ.1, by omega⟩)ᴴ) *
        (V ⟨m + 1 - 1 - (0 : Fin (m + 1)).1, by omega⟩)ᴴ =
      (V (Fin.last m) * gateProd m (fun k => V k.castSucc))ᴴ
    rw [hfirst, hrest, Matrix.conjTranspose_mul]

lemma gateProd_uncomputeSteps {n M : ℕ} (hn2 : 2 ≤ n)
    (gates : Fin M → TwoQubitGate n) :
    gateProd (2 * M + 1) (fun j => liftTwoQubitGate (uncomputeSteps hn2 gates j)) =
      (gateProd M (fun j => liftTwoQubitGate (gates j)))ᴴ *
        circuitOutputZ (by omega) *
        gateProd M (fun j => liftTwoQubitGate (gates j)) := by
  have h1 : gateProd ((M + 1) + M) (fun j => liftTwoQubitGate (uncomputeSteps hn2 gates ⟨j.1, by omega⟩)) =
      gateProd M (fun j => liftTwoQubitGate (uncomputeSteps hn2 gates ⟨(M + 1) + j.1, by omega⟩)) *
      gateProd (M + 1) (fun j => liftTwoQubitGate (uncomputeSteps hn2 gates ⟨j.1, by omega⟩)) :=
    gateProd_append (M + 1) M (fun j => liftTwoQubitGate (uncomputeSteps hn2 gates ⟨j.1, by omega⟩))
  have h2 : gateProd (M + 1) (fun j => liftTwoQubitGate (uncomputeSteps hn2 gates ⟨j.1, by omega⟩)) =
      circuitOutputZ (by omega) * gateProd M (fun j => liftTwoQubitGate (gates j)) := by
    change liftTwoQubitGate (uncomputeSteps hn2 gates ⟨M, by omega⟩) *
        gateProd M (fun k => liftTwoQubitGate (uncomputeSteps hn2 gates ⟨k.1, by omega⟩)) = _
    have hmid : uncomputeSteps hn2 gates ⟨M, by omega⟩ = z0TwoQubitGate hn2 := by
      unfold uncomputeSteps; simp
    have hpre : (fun k : Fin M => liftTwoQubitGate (uncomputeSteps hn2 gates ⟨k.1, by omega⟩)) =
        (fun k : Fin M => liftTwoQubitGate (gates k)) := by
      funext k; unfold uncomputeSteps; simp [k.2]
    rw [hmid, liftTwoQubitGate_z0, hpre]
  have h3 : gateProd M (fun j => liftTwoQubitGate (uncomputeSteps hn2 gates ⟨(M + 1) + j.1, by omega⟩)) =
      (gateProd M (fun j => liftTwoQubitGate (gates j)))ᴴ := by
    rw [← gateProd_reverse_adjoint]
    congr 1; funext j
    have hstep : uncomputeSteps hn2 gates ⟨(M + 1) + j.1, by omega⟩ =
        (gates ⟨M - 1 - j.1, by omega⟩).adjoint := by
      unfold uncomputeSteps
      have hlt : ¬((M + 1) + j.1 < M) := by omega
      have heq : ¬((M + 1) + j.1 = M) := by omega
      simp only [hlt, heq, ↓reduceDIte]
      congr 2; ext; dsimp; omega
    rw [hstep, liftTwoQubitGate_adjoint]
  have hcast : gateProd (2 * M + 1) (fun j => liftTwoQubitGate (uncomputeSteps hn2 gates j)) =
      gateProd ((M + 1) + M) (fun j => liftTwoQubitGate (uncomputeSteps hn2 gates ⟨j.1, by omega⟩)) :=
    gateProd_congr_len (by omega) _ _ fun _ _ => rfl
  rw [hcast, h1, h2, h3, Matrix.mul_assoc]

/-! ### Dual-rail + 1-clock-particle Fock space embedding -/

/-- Dual-rail data mode `(q, b)` inside `N = 2n + (2M + 2)` modes. -/
def drMode (n M : ℕ) (q : Fin n) (b : Bool) : Fin (2 * n + (2 * M + 2)) :=
  ⟨2 * q.1 + (if b then 1 else 0), by cases b <;> (simp; try omega)⟩

/-- Clock mode `r` inside `N = 2n + (2M + 2)` modes. -/
def clkMode (n M : ℕ) (r : Fin (2 * M + 2)) : Fin (2 * n + (2 * M + 2)) :=
  ⟨2 * n + r.1, by omega⟩

/-- Dual-rail + single-clock-particle Fock configuration encoding `(r, x)`. -/
def encState (n M : ℕ) (r : Fin (2 * M + 2)) (x : Fin n → Bool) :
    Fin (2 * n + (2 * M + 2)) → Bool :=
  fun p =>
    if hp : p.1 < 2 * n then
      let q : Fin n := ⟨p.1 / 2, by omega⟩
      if p.1 % 2 = 0 then !(x q) else x q
    else
      p.1 == 2 * n + r.1

private lemma encState_drMode (n M : ℕ) (r : Fin (2 * M + 2)) (x : Fin n → Bool)
    (q : Fin n) (b : Bool) :
    encState n M r x (drMode n M q b) = (x q == b) := by
  unfold encState drMode
  have hlt : 2 * q.1 + (if b then 1 else 0) < 2 * n := by cases b <;> (simp; try omega)
  rw [dite_eq_left hlt]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.mul_div_right _ (by norm_num : 0 < 2),
      Nat.mul_mod_right, Fin.eta]
    cases x q <;> rfl
  · simp only [↓reduceIte, show (2 * q.1 + 1) / 2 = q.1 by omega,
      show (2 * q.1 + 1) % 2 = 1 by omega, one_ne_zero, Fin.eta]
    cases x q <;> rfl

private lemma encState_clkMode (n M : ℕ) (r s : Fin (2 * M + 2)) (x : Fin n → Bool) :
    encState n M r x (clkMode n M s) = (s == r) := by
  unfold encState clkMode
  have hge : ¬(2 * n + s.1 < 2 * n) := by omega
  rw [dite_eq_right hge]
  by_cases h : s = r
  · subst h; simp
  · have hne : s.1 ≠ r.1 := fun heq => h (Fin.ext heq)
    simp [h, hne]

private lemma encState_inj {n M : ℕ} {r₁ r₂ : Fin (2 * M + 2)} {x₁ x₂ : Fin n → Bool}
    (h : encState n M r₁ x₁ = encState n M r₂ x₂) : r₁ = r₂ ∧ x₁ = x₂ := by
  constructor
  · have hc := congrFun h (clkMode n M r₁)
    rw [encState_clkMode, encState_clkMode] at hc
    simp only [beq_self_eq_true] at hc
    exact (beq_iff_eq.mp hc.symm)
  · funext q
    have hd := congrFun h (drMode n M q true)
    rw [encState_drMode, encState_drMode] at hd
    simpa using hd

private lemma encState_data_card (n M : ℕ) (r : Fin (2 * M + 2)) (x : Fin n → Bool) :
    (Finset.univ.filter (fun p : Fin (2 * n + (2 * M + 2)) =>
      p.1 < 2 * n ∧ encState n M r x p = true)).card = n := by
  let emb : Fin n → Fin (2 * n + (2 * M + 2)) := fun q => drMode n M q (x q)
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ h
    have hval := congrArg Fin.val h
    simp only [emb, drMode] at hval
    have : q₁.1 = q₂.1 := by cases h1 : x q₁ <;> cases h2 : x q₂ <;> simp [h1, h2] at hval <;> omega
    exact Fin.ext this
  have hset : Finset.univ.filter (fun p : Fin (2 * n + (2 * M + 2)) =>
      p.1 < 2 * n ∧ encState n M r x p = true) = Finset.univ.image emb := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hlt, htrue⟩
      refine ⟨⟨p.1 / 2, by omega⟩, ?_⟩
      ext
      simp only [emb, drMode]
      unfold encState at htrue
      rw [dite_eq_left hlt] at htrue
      by_cases hmod : p.1 % 2 = 0
      · simp only [hmod, ↓reduceIte] at htrue
        have hxf : x ⟨p.1 / 2, by omega⟩ = false := by
          cases hx : x ⟨p.1 / 2, by omega⟩
          · rfl
          · simp [hx] at htrue
        simp [hxf]; omega
      · simp only [hmod, ↓reduceIte] at htrue
        simp [htrue]; omega
    · rintro ⟨q, rfl⟩
      refine ⟨by dsimp only [emb, drMode]; cases hq : x q <;> (simp; try omega), ?_⟩
      simp [emb, encState_drMode]
  rw [hset, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]

private lemma fermiSeaEnergy_encState (n M : ℕ) (r : Fin (2 * M + 2)) (x : Fin n → Bool) (Δ : ℝ) :
    fermiSeaEnergy (fun _ : Fin (2 * n + (2 * M + 2)) => Δ) (encState n M r x) =
      ((n + 1 : ℕ) : ℝ) * Δ := by
  unfold fermiSeaEnergy
  have hsum : (∑ p : Fin (2 * n + (2 * M + 2)),
      if encState n M r x p = true then Δ else 0) =
      ((Finset.univ.filter (fun p : Fin (2 * n + (2 * M + 2)) =>
        encState n M r x p = true)).card : ℝ) * Δ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  congr 1
  have hsplit : Finset.univ.filter (fun p : Fin (2 * n + (2 * M + 2)) =>
      encState n M r x p = true) =
      Finset.univ.filter (fun p => p.1 < 2 * n ∧ encState n M r x p = true) ∪
      {clkMode n M r} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro hp
      by_cases hlt : p.1 < 2 * n
      · exact Or.inl ⟨hlt, hp⟩
      · right
        unfold encState at hp
        rw [dite_eq_right hlt] at hp
        ext; exact beq_iff_eq.mp hp
    · rintro (⟨_, hp⟩ | rfl)
      · exact hp
      · simp [encState_clkMode]
  have hdisj : Disjoint
      (Finset.univ.filter (fun p : Fin (2 * n + (2 * M + 2)) =>
        p.1 < 2 * n ∧ encState n M r x p = true))
      {clkMode n M r} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, clkMode]
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, encState_data_card, Finset.card_singleton]

/-! ### Exact 3-body Jordan–Wigner action on `encState` with `+1` sign cancellation -/

private lemma jwSign_clkMode_encState (n M : ℕ) (r : Fin (2 * M + 2)) (x : Fin n → Bool) :
    jwSign (clkMode n M r) (encState n M r x) = (-1 : ℂ) ^ n := by
  unfold jwSign
  congr 1
  have hset : Finset.univ.filter (fun q : Fin (2 * n + (2 * M + 2)) =>
      q < clkMode n M r ∧ encState n M r x q = true) =
      Finset.univ.filter (fun q : Fin (2 * n + (2 * M + 2)) =>
        q.1 < 2 * n ∧ encState n M r x q = true) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, clkMode]
    constructor
    · rintro ⟨hlt, htrue⟩
      refine ⟨?_, htrue⟩
      by_contra hge
      unfold encState at htrue
      rw [dite_eq_right hge] at htrue
      have heq := beq_iff_eq.mp htrue
      omega
    · rintro ⟨hlt, htrue⟩
      exact ⟨by omega, htrue⟩
  rw [hset, encState_data_card]

private lemma jwAnnihilate_mulVec_basis {N : ℕ} (p : Fin N) (cfg : Fin N → Bool) :
    jwAnnihilate p *ᵥ (fun c => if c = cfg then (1 : ℂ) else 0) =
      if cfg p = true then
        jwSign p cfg • (fun c => if c = Function.update cfg p false then (1 : ℂ) else 0)
      else 0 := by
  ext c
  simp only [Matrix.mulVec, dotProduct, jwAnnihilate, Matrix.of_apply]
  rw [Finset.sum_eq_single cfg]
  · simp only [↓reduceIte, mul_one]
    by_cases hp : cfg p = true
    · simp only [hp, true_and, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      by_cases hc : c = Function.update cfg p false <;> simp [hc]
    · simp [hp]
  · intro b _ hbc; simp [hbc]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma jwCreate_mulVec_basis {N : ℕ} (p : Fin N) (cfg : Fin N → Bool) :
    (jwAnnihilate p)ᴴ *ᵥ (fun c => if c = cfg then (1 : ℂ) else 0) =
      if cfg p = false then
        jwSign p (Function.update cfg p true) •
          (fun c => if c = Function.update cfg p true then (1 : ℂ) else 0)
      else 0 := by
  ext c
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply]
  rw [Finset.sum_eq_single cfg]
  · simp only [↓reduceIte, mul_one]
    by_cases hp : cfg p = false
    · simp only [hp, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      by_cases hc : c = Function.update cfg p true
      · subst hc
        have hupd : Function.update (Function.update cfg p true) p false = cfg := by
          funext q; by_cases hqp : q = p
          · subst hqp; simp [hp]
          · simp [Function.update_of_ne hqp]
        simp [hupd, star_jwSign]
      · have hnot : ¬(c p = true ∧ cfg = Function.update c p false) := by
          rintro ⟨hcp, hcfg⟩
          apply hc; funext q
          by_cases hqp : q = p
          · subst hqp; simp [hcp]
          · rw [Function.update_of_ne hqp, hcfg, Function.update_of_ne hqp]
        simp [hc, hnot]
    · have hpt : cfg p = true := by cases h : cfg p <;> simp_all
      have hnot : ¬(c p = true ∧ cfg = Function.update c p false) := by
        rintro ⟨_, hcfg⟩
        have := congrFun hcfg p
        simp [hpt] at this
      simp [hp, hnot]
  · intro b _ hbc; simp [hbc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Standard basis vector `e_p` in `Fin N → ℂ`. -/
def modeVec {N : ℕ} (p : Fin N) : Fin N → ℂ :=
  fun q => if q = p then 1 else 0

private lemma dressedCreate_modeVec {N : ℕ} (p : Fin N) :
    dressedCreate (modeVec p) = (jwAnnihilate p)ᴴ := by
  unfold dressedCreate modeVec
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [hqp]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dressedAnnihilate_modeVec {N : ℕ} (p : Fin N) :
    dressedAnnihilate (modeVec p) = jwAnnihilate p := by
  unfold dressedAnnihilate modeVec
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [hqp]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_norm_sq_modeVec {N : ℕ} (p : Fin N) :
    ∑ q : Fin N, ‖modeVec p q‖ ^ 2 ≤ 1 := by
  rw [Finset.sum_eq_single p]
  · simp [modeVec]
  · intro q _ hqp; simp [modeVec, hqp]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma drMode_ne_clkMode (n M : ℕ) (q : Fin n) (b : Bool) (r : Fin (2 * M + 2)) :
    drMode n M q b ≠ clkMode n M r := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [drMode, clkMode] at hv
  cases b <;> simp at hv <;> omega

private lemma drMode_ne_of_ne (n M : ℕ) {q₁ q₂ : Fin n} (hq : q₁ ≠ q₂) (b₁ b₂ : Bool) :
    drMode n M q₁ b₁ ≠ drMode n M q₂ b₂ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [drMode] at hv
  apply hq; ext
  cases b₁ <;> cases b₂ <;> simp at hv <;> omega

private lemma clkMode_ne_of_ne (n M : ℕ) {r₁ r₂ : Fin (2 * M + 2)} (hr : r₁ ≠ r₂) :
    clkMode n M r₁ ≠ clkMode n M r₂ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [clkMode] at hv
  apply hr; ext; omega

/-- General 3-body fermionic clock+2-qubit hop `c†_{clk(r_dst)} c†_{(q1,b1')} c†_{(q2,b2')} c_{(q2,b2)} c_{(q1,b1)} c_{clk(r_src)}`. -/
noncomputable def threeBodyHop (n M : ℕ) (r_src r_dst : Fin (2 * M + 2))
    (q₁ q₂ : Fin n) (b₁' b₂' b₁ b₂ : Bool) :
    Matrix (Fin (2 * n + (2 * M + 2)) → Bool) (Fin (2 * n + (2 * M + 2)) → Bool) ℂ :=
  dressedCreate (modeVec (clkMode n M r_dst)) *
  dressedCreate (modeVec (drMode n M q₁ b₁')) *
  dressedCreate (modeVec (drMode n M q₂ b₂')) *
  dressedAnnihilate (modeVec (drMode n M q₂ b₂)) *
  dressedAnnihilate (modeVec (drMode n M q₁ b₁)) *
  dressedAnnihilate (modeVec (clkMode n M r_src))

private lemma threeBodyHop_adjoint (n M : ℕ) (r_src r_dst : Fin (2 * M + 2))
    (q₁ q₂ : Fin n) (b₁' b₂' b₁ b₂ : Bool) :
    (threeBodyHop n M r_src r_dst q₁ q₂ b₁' b₂' b₁ b₂)ᴴ =
      threeBodyHop n M r_dst r_src q₁ q₂ b₁ b₂ b₁' b₂' := by
  unfold threeBodyHop
  simp only [dressedCreate_modeVec, dressedAnnihilate_modeVec, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma threeBodyHop_mulVec_encState
    (n M : ℕ) (r_src r_dst : Fin (2 * M + 2)) (hr_ne : r_src ≠ r_dst)
    (q₁ q₂ : Fin n) (hq : q₁.1 < q₂.1)
    (b₁' b₂' b₁ b₂ : Bool) (r : Fin (2 * M + 2)) (x : Fin n → Bool) :
    threeBodyHop n M r_src r_dst q₁ q₂ b₁' b₂' b₁ b₂ *ᵥ
        (fun c => if c = encState n M r x then (1 : ℂ) else 0) =
      if r = r_src ∧ x q₁ = b₁ ∧ x q₂ = b₂ then
        (fun c => if c = encState n M r_dst (Function.update (Function.update x q₁ b₁') q₂ b₂') then 1 else 0)
      else 0 := by
  have hq_ne : q₁ ≠ q₂ := fun h => by rw [h] at hq; exact lt_irrefl _ hq
  unfold threeBodyHop
  rw [dressedCreate_modeVec, dressedCreate_modeVec, dressedCreate_modeVec,
      dressedAnnihilate_modeVec, dressedAnnihilate_modeVec, dressedAnnihilate_modeVec]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [jwAnnihilate_mulVec_basis, encState_clkMode]
  by_cases hr : r = r_src
  · subst r
    simp only [beq_self_eq_true, ↓reduceIte, Matrix.mulVec_smul]
    set c1 := Function.update (encState n M r_src x) (clkMode n M r_src) false
    have hc1_dr : ∀ q b, c1 (drMode n M q b) = (x q == b) := fun q b => by
      simp [c1, Function.update_of_ne (drMode_ne_clkMode n M q b r_src), encState_drMode]
    rw [jwAnnihilate_mulVec_basis, hc1_dr q₁ b₁]
    by_cases hx1 : x q₁ = b₁
    · simp only [hx1, beq_self_eq_true, ↓reduceIte, Matrix.mulVec_smul]
      set c2 := Function.update c1 (drMode n M q₁ b₁) false
      have hc2_dr2 : ∀ b, c2 (drMode n M q₂ b) = (x q₂ == b) := fun b => by
        simp [c2, Function.update_of_ne (drMode_ne_of_ne n M hq_ne.symm b b₁), hc1_dr]
      rw [jwAnnihilate_mulVec_basis, hc2_dr2 b₂]
      by_cases hx2 : x q₂ = b₂
      · simp only [hx2, beq_self_eq_true, ↓reduceIte, Matrix.mulVec_smul]
        set c3 := Function.update c2 (drMode n M q₂ b₂) false
        have hc3_dr2' : c3 (drMode n M q₂ b₂') = false := by
          by_cases hb : b₂' = b₂
          · subst hb; simp [c3]
          · have hne : drMode n M q₂ b₂' ≠ drMode n M q₂ b₂ := by
              intro h; have hv := congrArg Fin.val h; dsimp only [drMode] at hv
              cases b₂' <;> cases b₂ <;> simp_all
            rw [show c3 (drMode n M q₂ b₂') = c2 (drMode n M q₂ b₂') from Function.update_of_ne hne _ _,
                hc2_dr2 b₂', hx2]
            cases b₂ <;> cases b₂' <;> simp_all
        rw [jwCreate_mulVec_basis, hc3_dr2']
        simp only [↓reduceIte, Matrix.mulVec_smul]
        set c4 := Function.update c3 (drMode n M q₂ b₂') true
        have hc4_dr1' : c4 (drMode n M q₁ b₁') = false := by
          rw [show c4 (drMode n M q₁ b₁') = c3 (drMode n M q₁ b₁') from
                Function.update_of_ne (drMode_ne_of_ne n M hq_ne b₁' b₂') _ _,
              show c3 (drMode n M q₁ b₁') = c2 (drMode n M q₁ b₁') from
                Function.update_of_ne (drMode_ne_of_ne n M hq_ne b₁' b₂) _ _]
          by_cases hb : b₁' = b₁
          · subst hb; simp [c2]
          · have hne : drMode n M q₁ b₁' ≠ drMode n M q₁ b₁ := by
              intro h; have hv := congrArg Fin.val h; dsimp only [drMode] at hv
              cases b₁' <;> cases b₁ <;> simp_all
            rw [show c2 (drMode n M q₁ b₁') = c1 (drMode n M q₁ b₁') from Function.update_of_ne hne _ _,
                hc1_dr q₁ b₁', hx1]
            cases b₁ <;> cases b₁' <;> simp_all
        rw [jwCreate_mulVec_basis, hc4_dr1']
        simp only [↓reduceIte, Matrix.mulVec_smul]
        set c5 := Function.update c4 (drMode n M q₁ b₁') true
        have hc5_clk : c5 (clkMode n M r_dst) = false := by
          simp [c5, c4, c3, c2, c1,
            Function.update_of_ne (drMode_ne_clkMode n M q₁ b₁' r_dst).symm,
            Function.update_of_ne (drMode_ne_clkMode n M q₂ b₂' r_dst).symm,
            Function.update_of_ne (drMode_ne_clkMode n M q₂ b₂ r_dst).symm,
            Function.update_of_ne (drMode_ne_clkMode n M q₁ b₁ r_dst).symm,
            Function.update_of_ne (clkMode_ne_of_ne n M hr_ne.symm),
            encState_clkMode, show (r_dst == r_src) = false from beq_false_of_ne hr_ne.symm]
        rw [jwCreate_mulVec_basis, hc5_clk]
        simp only [↓reduceIte, smul_smul]
        set c6 := Function.update c5 (clkMode n M r_dst) true
        set x' := Function.update (Function.update x q₁ b₁') q₂ b₂'
        have hc6_eq : c6 = encState n M r_dst x' := by
          funext p
          by_cases hlt : p.1 < 2 * n
          · set q : Fin n := ⟨p.1 / 2, by omega⟩
            set b : Bool := decide (p.1 % 2 = 1)
            have hp_eq : p = drMode n M q b := by
              ext; dsimp only [drMode, q, b]
              by_cases hmod : p.1 % 2 = 1 <;> simp [hmod] <;> omega
            rw [hp_eq, encState_drMode]
            by_cases hqq1 : q = q₁
            · rw [hqq1]
              have hx'q : x' q₁ = b₁' := by simp [x', Function.update_of_ne hq_ne]
              rw [hx'q]
              by_cases hbb : b = b₁'
              · rw [hbb]; simp [c6, c5, Function.update_of_ne (drMode_ne_clkMode n M q₁ b₁' r_dst)]
              · have hne_b1' : drMode n M q₁ b ≠ drMode n M q₁ b₁' := by
                  intro h; have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases b <;> cases b₁' <;> simp_all
                rw [show c6 (drMode n M q₁ b) = c5 (drMode n M q₁ b) from
                      Function.update_of_ne (drMode_ne_clkMode n M q₁ b r_dst) _ _,
                    show c5 (drMode n M q₁ b) = c4 (drMode n M q₁ b) from Function.update_of_ne hne_b1' _ _,
                    show c4 (drMode n M q₁ b) = c3 (drMode n M q₁ b) from
                      Function.update_of_ne (drMode_ne_of_ne n M hq_ne b b₂') _ _,
                    show c3 (drMode n M q₁ b) = c2 (drMode n M q₁ b) from
                      Function.update_of_ne (drMode_ne_of_ne n M hq_ne b b₂) _ _]
                by_cases hbb1 : b = b₁
                · rw [hbb1]; simp [c2, show (b₁' == b₁) = false from beq_false_of_ne (by rw [← hbb1]; exact Ne.symm hbb)]
                · have hne_b1 : drMode n M q₁ b ≠ drMode n M q₁ b₁ := by
                    intro h; have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases b <;> cases b₁ <;> simp_all
                  rw [show c2 (drMode n M q₁ b) = c1 (drMode n M q₁ b) from Function.update_of_ne hne_b1 _ _,
                      hc1_dr q₁ b, hx1]
                  cases b <;> cases b₁ <;> cases b₁' <;> simp_all
            · by_cases hqq2 : q = q₂
              · rw [hqq2]
                have hx'q : x' q₂ = b₂' := by simp [x']
                rw [hx'q]
                by_cases hbb : b = b₂'
                · rw [hbb]
                  simp [c6, c5, c4, Function.update_of_ne (drMode_ne_clkMode n M q₂ b₂' r_dst),
                    Function.update_of_ne (drMode_ne_of_ne n M hq_ne.symm b₂' b₁')]
                · have hne_b2' : drMode n M q₂ b ≠ drMode n M q₂ b₂' := by
                    intro h; have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases b <;> cases b₂' <;> simp_all
                  rw [show c6 (drMode n M q₂ b) = c5 (drMode n M q₂ b) from
                        Function.update_of_ne (drMode_ne_clkMode n M q₂ b r_dst) _ _,
                      show c5 (drMode n M q₂ b) = c4 (drMode n M q₂ b) from
                        Function.update_of_ne (drMode_ne_of_ne n M hq_ne.symm b b₁') _ _,
                      show c4 (drMode n M q₂ b) = c3 (drMode n M q₂ b) from Function.update_of_ne hne_b2' _ _]
                  by_cases hbb2 : b = b₂
                  · rw [hbb2]; simp [c3, show (b₂' == b₂) = false from beq_false_of_ne (by rw [← hbb2]; exact Ne.symm hbb)]
                  · have hne_b2 : drMode n M q₂ b ≠ drMode n M q₂ b₂ := by
                      intro h; have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases b <;> cases b₂ <;> simp_all
                    rw [show c3 (drMode n M q₂ b) = c2 (drMode n M q₂ b) from Function.update_of_ne hne_b2 _ _,
                        hc2_dr2 b, hx2]
                    cases b <;> cases b₂ <;> cases b₂' <;> simp_all
              · have hx'q : x' q = x q := by simp [x', Function.update_of_ne hqq2, Function.update_of_ne hqq1]
                rw [hx'q]
                simp [c6, c5, c4, c3, c2, c1,
                  Function.update_of_ne (drMode_ne_clkMode n M q b r_dst),
                  Function.update_of_ne (drMode_ne_of_ne n M hqq1 b b₁'),
                  Function.update_of_ne (drMode_ne_of_ne n M hqq2 b b₂'),
                  Function.update_of_ne (drMode_ne_of_ne n M hqq2 b b₂),
                  Function.update_of_ne (drMode_ne_of_ne n M hqq1 b b₁),
                  Function.update_of_ne (drMode_ne_clkMode n M q b r_src),
                  encState_drMode]
          · set s : Fin (2 * M + 2) := ⟨p.1 - 2 * n, by omega⟩
            have hp_eq : p = clkMode n M s := by ext; dsimp only [clkMode, s]; omega
            rw [hp_eq, encState_clkMode]
            by_cases hs : s = r_dst
            · rw [hs]; simp [c6]
            · rw [show c6 (clkMode n M s) = c5 (clkMode n M s) from
                    Function.update_of_ne (clkMode_ne_of_ne n M hs) _ _,
                  show c5 (clkMode n M s) = c4 (clkMode n M s) from
                    Function.update_of_ne (drMode_ne_clkMode n M q₁ b₁' s).symm _ _,
                  show c4 (clkMode n M s) = c3 (clkMode n M s) from
                    Function.update_of_ne (drMode_ne_clkMode n M q₂ b₂' s).symm _ _,
                  show c3 (clkMode n M s) = c2 (clkMode n M s) from
                    Function.update_of_ne (drMode_ne_clkMode n M q₂ b₂ s).symm _ _,
                  show c2 (clkMode n M s) = c1 (clkMode n M s) from
                    Function.update_of_ne (drMode_ne_clkMode n M q₁ b₁ s).symm _ _]
              by_cases hs0 : s = r_src
              · rw [hs0]; simp [c1, show (r_src == r_dst) = false from beq_false_of_ne hr_ne]
              · rw [show c1 (clkMode n M s) = encState n M r_src x (clkMode n M s) from
                      Function.update_of_ne (clkMode_ne_of_ne n M hs0) _ _,
                    encState_clkMode]
                simp [show (s == r_src) = false from beq_false_of_ne hs0,
                      show (s == r_dst) = false from beq_false_of_ne hs]
        -- All three jwSign pairs cancel to +1!
        have hsign_clk : jwSign (clkMode n M r_dst) c6 = jwSign (clkMode n M r_src) (encState n M r_src x) := by
          rw [hc6_eq, jwSign_clkMode_encState, jwSign_clkMode_encState]
        have hsign_q1 : jwSign (drMode n M q₁ b₁') c5 = jwSign (drMode n M q₁ b₁) c1 := by
          unfold jwSign; congr 1; congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, drMode]
          constructor
          · rintro ⟨hlt, ht5⟩
            have hp_lt : p.1 < 2 * q₁.1 := by
              by_contra hge
              have hp_eq : p = drMode n M q₁ false := by
                ext; dsimp only [drMode]; cases b₁' <;> simp at hlt ⊢ <;> omega
              have hb1't : b₁' = true := by cases b₁' <;> simp at hlt ⊢ <;> omega
              have hne_b1' : p ≠ drMode n M q₁ b₁' := by
                rw [hp_eq, hb1't]; intro h; have hv := congrArg Fin.val h; dsimp only [drMode] at hv; simp at hv
              have hne_q2 : ∀ a, p ≠ drMode n M q₂ a := fun a => by
                rw [hp_eq]; exact drMode_ne_of_ne n M hq_ne false a
              rw [show c5 p = c4 p from Function.update_of_ne hne_b1' _ _,
                  show c4 p = c3 p from Function.update_of_ne (hne_q2 b₂') _ _,
                  show c3 p = c2 p from Function.update_of_ne (hne_q2 b₂) _ _] at ht5
              by_cases hb1f : b₁ = false
              · rw [hp_eq] at ht5; simp [c2, hb1f] at ht5
              · have hne_b1 : p ≠ drMode n M q₁ b₁ := by
                  rw [hp_eq]; intro h; have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases b₁ <;> simp_all
                rw [show c2 p = c1 p from Function.update_of_ne hne_b1 _ _, hp_eq, hc1_dr, hx1] at ht5
                cases b₁ <;> simp_all
            have hne1 : ∀ a, p ≠ drMode n M q₁ a := fun a h => by
              have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases a <;> simp at hv <;> omega
            have hne2 : ∀ a, p ≠ drMode n M q₂ a := fun a h => by
              have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases a <;> simp at hv <;> omega
            rw [show c5 p = c4 p from Function.update_of_ne (hne1 b₁') _ _,
                show c4 p = c3 p from Function.update_of_ne (hne2 b₂') _ _,
                show c3 p = c2 p from Function.update_of_ne (hne2 b₂) _ _,
                show c2 p = c1 p from Function.update_of_ne (hne1 b₁) _ _] at ht5
            exact ⟨by cases b₁ <;> (simp; try omega), ht5⟩
          · rintro ⟨hlt, ht1⟩
            have hp_lt : p.1 < 2 * q₁.1 := by
              by_contra hge
              have hp_eq : p = drMode n M q₁ false := by
                ext; dsimp only [drMode]; cases b₁ <;> simp at hlt ⊢ <;> omega
              have hb1t : b₁ = true := by cases b₁ <;> simp at hlt ⊢ <;> omega
              rw [hp_eq, hc1_dr, hx1, hb1t] at ht1; simp at ht1
            have hne1 : ∀ a, p ≠ drMode n M q₁ a := fun a h => by
              have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases a <;> simp at hv <;> omega
            have hne2 : ∀ a, p ≠ drMode n M q₂ a := fun a h => by
              have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases a <;> simp at hv <;> omega
            refine ⟨by cases b₁' <;> (simp; try omega), ?_⟩
            rw [show c5 p = c4 p from Function.update_of_ne (hne1 b₁') _ _,
                show c4 p = c3 p from Function.update_of_ne (hne2 b₂') _ _,
                show c3 p = c2 p from Function.update_of_ne (hne2 b₂) _ _,
                show c2 p = c1 p from Function.update_of_ne (hne1 b₁) _ _]
            exact ht1
        have hsign_q2 : jwSign (drMode n M q₂ b₂') c4 = jwSign (drMode n M q₂ b₂) c2 := by
          unfold jwSign; congr 1; congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, drMode]
          constructor
          · rintro ⟨hlt, ht4⟩
            have hp_lt : p.1 < 2 * q₂.1 := by
              by_contra hge
              have hp_eq : p = drMode n M q₂ false := by
                ext; dsimp only [drMode]; cases b₂' <;> simp at hlt ⊢ <;> omega
              have hb2't : b₂' = true := by cases b₂' <;> simp at hlt ⊢ <;> omega
              have hne_b2' : p ≠ drMode n M q₂ b₂' := by
                rw [hp_eq, hb2't]; intro h; have hv := congrArg Fin.val h; dsimp only [drMode] at hv; simp at hv
              rw [show c4 p = c3 p from Function.update_of_ne hne_b2' _ _] at ht4
              by_cases hb2f : b₂ = false
              · rw [hp_eq] at ht4; simp [c3, hb2f] at ht4
              · have hne_b2 : p ≠ drMode n M q₂ b₂ := by
                  rw [hp_eq]; intro h; have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases b₂ <;> simp_all
                rw [show c3 p = c2 p from Function.update_of_ne hne_b2 _ _, hp_eq, hc2_dr2, hx2] at ht4
                cases b₂ <;> simp_all
            have hne2 : ∀ a, p ≠ drMode n M q₂ a := fun a h => by
              have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases a <;> simp at hv <;> omega
            rw [show c4 p = c3 p from Function.update_of_ne (hne2 b₂') _ _,
                show c3 p = c2 p from Function.update_of_ne (hne2 b₂) _ _] at ht4
            exact ⟨by cases b₂ <;> (simp; try omega), ht4⟩
          · rintro ⟨hlt, ht2⟩
            have hp_lt : p.1 < 2 * q₂.1 := by
              by_contra hge
              have hp_eq : p = drMode n M q₂ false := by
                ext; dsimp only [drMode]; cases b₂ <;> simp at hlt ⊢ <;> omega
              have hb2t : b₂ = true := by cases b₂ <;> simp at hlt ⊢ <;> omega
              rw [hp_eq, hc2_dr2, hx2, hb2t] at ht2; simp at ht2
            have hne2 : ∀ a, p ≠ drMode n M q₂ a := fun a h => by
              have hv := congrArg Fin.val h; dsimp only [drMode] at hv; cases a <;> simp at hv <;> omega
            refine ⟨by cases b₂' <;> (simp; try omega), ?_⟩
            rw [show c4 p = c3 p from Function.update_of_ne (hne2 b₂') _ _,
                show c3 p = c2 p from Function.update_of_ne (hne2 b₂) _ _]
            exact ht2
        have hsign_prod :
            jwSign (clkMode n M r_src) (encState n M r_src x) *
              (jwSign (drMode n M q₁ b₁) c1 *
                (jwSign (drMode n M q₂ b₂) c2 *
                  (jwSign (drMode n M q₂ b₂') c4 *
                    (jwSign (drMode n M q₁ b₁') c5 * jwSign (clkMode n M r_dst) c6)))) = 1 := by
          rw [hsign_clk, hsign_q1, hsign_q2]
          calc jwSign (clkMode n M r_src) (encState n M r_src x) *
                (jwSign (drMode n M q₁ b₁) c1 *
                  (jwSign (drMode n M q₂ b₂) c2 *
                    (jwSign (drMode n M q₂ b₂) c2 *
                      (jwSign (drMode n M q₁ b₁) c1 * jwSign (clkMode n M r_src) (encState n M r_src x)))))
              = (jwSign (clkMode n M r_src) (encState n M r_src x) *
                  jwSign (clkMode n M r_src) (encState n M r_src x)) *
                (jwSign (drMode n M q₁ b₁) c1 * jwSign (drMode n M q₁ b₁) c1) *
                (jwSign (drMode n M q₂ b₂) c2 * jwSign (drMode n M q₂ b₂) c2) := by ring
            _ = 1 * 1 * 1 := by rw [jwSign_sq, jwSign_sq, jwSign_sq]
            _ = 1 := by ring
        rw [hsign_prod, one_smul, hc6_eq]
        simp [x']
      · simp [hx2]
    · simp [hx1]
  · have hbeq : (r_src == r) = false := beq_false_of_ne (Ne.symm hr)
    simp [hr, hbeq]


/-! ### Explicit Feynman–Kitaev–Krawtchouk 3-body Hamiltonian & Exact Evolution -/

/-- Explicit index bijection between `Fin ((2 * M + 1) * 16)` and
    `Fin (2 * M + 1) × Bool × Bool × Bool × Bool`. -/
def stepIdxEquiv (M : ℕ) :
    Fin ((2 * M + 1) * 16) ≃ Fin (2 * M + 1) × Bool × Bool × Bool × Bool where
  toFun k :=
    (⟨k.1 / 16, Nat.div_lt_of_lt_mul (by omega)⟩,
     decide (k.1 % 16 / 8 = 1),
     decide (k.1 % 8 / 4 = 1),
     decide (k.1 % 4 / 2 = 1),
     decide (k.1 % 2 = 1))
  invFun t :=
    ⟨t.1.1 * 16 +
      (if t.2.1 then 8 else 0) +
      (if t.2.2.1 then 4 else 0) +
      (if t.2.2.2.1 then 2 else 0) +
      (if t.2.2.2.2 then 1 else 0), by
      cases t.2.1 <;> cases t.2.2.1 <;> cases t.2.2.2.1 <;> cases t.2.2.2.2 <;> simp <;> omega⟩
  left_inv k := by
    ext
    dsimp only
    have h1 : (if decide (k.1 % 16 / 8 = 1) = true then 8 else 0) = (k.1 % 16 / 8) * 8 := by
      have : k.1 % 16 / 8 < 2 := by omega
      interval_cases (k.1 % 16 / 8) <;> rfl
    have h2 : (if decide (k.1 % 8 / 4 = 1) = true then 4 else 0) = (k.1 % 8 / 4) * 4 := by
      have : k.1 % 8 / 4 < 2 := by omega
      interval_cases (k.1 % 8 / 4) <;> rfl
    have h3 : (if decide (k.1 % 4 / 2 = 1) = true then 2 else 0) = (k.1 % 4 / 2) * 2 := by
      have : k.1 % 4 / 2 < 2 := by omega
      interval_cases (k.1 % 4 / 2) <;> rfl
    have h4 : (if decide (k.1 % 2 = 1) = true then 1 else 0) = k.1 % 2 := by
      have : k.1 % 2 < 2 := by omega
      interval_cases (k.1 % 2) <;> rfl
    rw [h1, h2, h3, h4]
    omega
  right_inv := by
    rintro ⟨j, b1, b2, b3, b4⟩
    ext
    · dsimp only
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp <;> omega
    · dsimp only
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp <;> omega
    · dsimp only
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp <;> omega
    · dsimp only
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp <;> omega
    · dsimp only
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp <;> omega

/-- Krawtchouk coupling `√((j + 1)(2M + 1 - j))` for step `j : Fin (2 * M + 1)`. -/
noncomputable def fkCoupling (M : ℕ) (j : Fin (2 * M + 1)) : ℂ :=
  ((Real.sqrt (((j.1 + 1 : ℕ) * (2 * M + 1 - j.1) : ℕ) : ℝ) : ℝ) : ℂ)

/-- Unit-scale dressed 3-body forward-hopping Hamiltonian `W_half_unit` for an `M`-gate 2-qubit circuit. -/
noncomputable def fkHalfUnit {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n) :
    Matrix (Fin (2 * n + (2 * M + 2)) → Bool) (Fin (2 * n + (2 * M + 2)) → Bool) ℂ :=
  ∑ m : Fin ((2 * M + 1) * 16),
    let idx := stepIdxEquiv M m
    let j := idx.1
    let b₁' := idx.2.1
    let b₂' := idx.2.2.1
    let b₁ := idx.2.2.2.1
    let b₂ := idx.2.2.2.2
    let step := uncomputeSteps hn2 gates j
    (fkCoupling M j * step.U₄ (b₁', b₂') (b₁, b₂)) •
      threeBodyHop n M j.castSucc j.succ step.q₁ step.q₂ b₁' b₂' b₁ b₂

private lemma fkHalfUnit_eq_nested_sum {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n) :
    fkHalfUnit hn2 gates =
      ∑ j : Fin (2 * M + 1), ∑ b₁' : Bool, ∑ b₂' : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        let step := uncomputeSteps hn2 gates j
        (fkCoupling M j * step.U₄ (b₁', b₂') (b₁, b₂)) •
          threeBodyHop n M j.castSucc j.succ step.q₁ step.q₂ b₁' b₂' b₁ b₂ := by
  unfold fkHalfUnit
  rw [Equiv.sum_comp (stepIdxEquiv M)
    (fun idx : Fin (2 * M + 1) × Bool × Bool × Bool × Bool =>
      let j := idx.1
      let step := uncomputeSteps hn2 gates j
      (fkCoupling M j * step.U₄ (idx.2.1, idx.2.2.1) (idx.2.2.2.1, idx.2.2.2.2)) •
        threeBodyHop n M j.castSucc j.succ step.q₁ step.q₂ idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2)]
  simp only [Fintype.sum_prod_type]

private lemma liftTwoQubitGate_mulVec_basis {n : ℕ} (g : TwoQubitGate n) (x : Fin n → Bool) :
    ∑ b₁' : Bool, ∑ b₂' : Bool,
      g.U₄ (b₁', b₂') (x g.q₁, x g.q₂) •
        (fun y => if y = Function.update (Function.update x g.q₁ b₁') g.q₂ b₂' then (1 : ℂ) else 0) =
      liftTwoQubitGate g *ᵥ (fun y => if y = x then (1 : ℂ) else 0) := by
  have hne : g.q₁ ≠ g.q₂ := fun h => by have := g.hlt; rw [h] at this; exact lt_irrefl _ this
  ext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    liftTwoQubitGate, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one]
    by_cases hother : ∀ q : Fin n, q ≠ g.q₁ → q ≠ g.q₂ → y q = x q
    · have hy_eq : y = Function.update (Function.update x g.q₁ (y g.q₁)) g.q₂ (y g.q₂) := by
        funext q
        by_cases h2 : q = g.q₂
        · subst h2; simp
        · by_cases h1 : q = g.q₁
          · subst h1; simp [Function.update_of_ne h2]
          · simp [Function.update_of_ne h2, Function.update_of_ne h1, hother q h1 h2]
      rw [Finset.sum_eq_single (y g.q₁)]
      · rw [Finset.sum_eq_single (y g.q₂)]
        · rw [ite_cond_eq_true _ _ (eq_true hother), ← hy_eq]; simp
        · intro b₂' _ hb2
          have hne_y : y ≠ Function.update (Function.update x g.q₁ (y g.q₁)) g.q₂ b₂' := fun h => by
            have := congrFun h g.q₂; simp at this; exact hb2 this.symm
          simp [hne_y]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b₁' _ hb1
        refine Finset.sum_eq_zero fun b₂' _ => ?_
        have hne_y : y ≠ Function.update (Function.update x g.q₁ b₁') g.q₂ b₂' := fun h => by
          have := congrFun h g.q₁; simp [Function.update_of_ne hne] at this; exact hb1 this.symm
        simp [hne_y]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [ne_eq] at hother ⊢
      rw [ite_eq_right (fun hc => absurd hc hother)]
      refine Finset.sum_eq_zero fun b₁' _ => Finset.sum_eq_zero fun b₂' _ => ?_
      have hne_y : y ≠ Function.update (Function.update x g.q₁ b₁') g.q₂ b₂' := fun h => by
        apply hother; intro q h1 h2
        have := congrFun h q
        simp [Function.update_of_ne h2, Function.update_of_ne h1] at this
        exact this
      simp [hne_y]
  · intro b _ hbx; simp [hbx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma fkHalfUnit_mulVec_encState {n M : ℕ} (hn2 : 2 ≤ n)
    (gates : Fin M → TwoQubitGate n) (r : Fin (2 * M + 2)) (x : Fin n → Bool) :
    fkHalfUnit hn2 gates *ᵥ (fun c => if c = encState n M r x then (1 : ℂ) else 0) =
      if h : r.1 < 2 * M + 1 then
        let j : Fin (2 * M + 1) := ⟨r.1, h⟩
        fkCoupling M j •
          ∑ y : Fin n → Bool,
            liftTwoQubitGate (uncomputeSteps hn2 gates j) y x •
              (fun c => if c = encState n M j.succ y then (1 : ℂ) else 0)
      else 0 := by
  rw [fkHalfUnit_eq_nested_sum]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
  by_cases hr : r.1 < 2 * M + 1
  · rw [dite_eq_left hr]
    let j₀ : Fin (2 * M + 1) := ⟨r.1, hr⟩
    have hr_eq : r = j₀.castSucc := Fin.ext rfl
    rw [Finset.sum_eq_single j₀]
    · set step := uncomputeSteps hn2 gates j₀
      have hne_j : j₀.castSucc ≠ j₀.succ := fun h => by
        have := congrArg Fin.val h; simp at this
      have hinner :
          (∑ b₁' : Bool, ∑ b₂' : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
            (fkCoupling M j₀ * step.U₄ (b₁', b₂') (b₁, b₂)) •
              (threeBodyHop n M j₀.castSucc j₀.succ step.q₁ step.q₂ b₁' b₂' b₁ b₂ *ᵥ
                (fun c => if c = encState n M r x then (1 : ℂ) else 0))) =
          fkCoupling M j₀ •
            ∑ b₁' : Bool, ∑ b₂' : Bool,
              step.U₄ (b₁', b₂') (x step.q₁, x step.q₂) •
                (fun c => if c = encState n M j₀.succ
                  (Function.update (Function.update x step.q₁ b₁') step.q₂ b₂') then (1 : ℂ) else 0) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b₁' _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b₂' _ => ?_
        rw [Finset.sum_eq_single (x step.q₁)]
        · rw [Finset.sum_eq_single (x step.q₂)]
          · rw [threeBodyHop_mulVec_encState n M j₀.castSucc j₀.succ hne_j step.q₁ step.q₂ step.hlt]
            simp [hr_eq, mul_smul]
          · intro b₂ _ hb2
            rw [threeBodyHop_mulVec_encState n M j₀.castSucc j₀.succ hne_j step.q₁ step.q₂ step.hlt]
            simp [Ne.symm hb2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b₁ _ hb1
          refine Finset.sum_eq_zero fun b₂ _ => ?_
          rw [threeBodyHop_mulVec_encState n M j₀.castSucc j₀.succ hne_j step.q₁ step.q₂ step.hlt]
          simp [Ne.symm hb1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner]
      congr 1
      ext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hc : ∃ y : Fin n → Bool, c = encState n M j₀.succ y
      · rcases hc with ⟨y, rfl⟩
        have hlhs :
            (∑ b₁' : Bool, ∑ b₂' : Bool,
              step.U₄ (b₁', b₂') (x step.q₁, x step.q₂) *
                (if encState n M j₀.succ y =
                    encState n M j₀.succ (Function.update (Function.update x step.q₁ b₁') step.q₂ b₂')
                  then (1 : ℂ) else 0)) =
            (∑ b₁' : Bool, ∑ b₂' : Bool,
              step.U₄ (b₁', b₂') (x step.q₁, x step.q₂) *
                (if y = Function.update (Function.update x step.q₁ b₁') step.q₂ b₂' then (1 : ℂ) else 0)) := by
          refine Finset.sum_congr rfl fun b₁' _ => Finset.sum_congr rfl fun b₂' _ => ?_
          have hiff : encState n M j₀.succ y =
              encState n M j₀.succ (Function.update (Function.update x step.q₁ b₁') step.q₂ b₂') ↔
              y = Function.update (Function.update x step.q₁ b₁') step.q₂ b₂' :=
            ⟨fun h => (encState_inj h).2, fun h => by rw [h]⟩
          simp [hiff]
        rw [hlhs]
        have hlift := congrFun (liftTwoQubitGate_mulVec_basis step x) y
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hlift
        rw [Finset.sum_eq_single x] at hlift
        · simp only [↓reduceIte, mul_one] at hlift
          rw [hlift]
          have hjs : (⟨r.1 + 1, by omega⟩ : Fin (2 * M + 2)) = j₀.succ := rfl
          rw [Finset.sum_eq_single y]
          · simp [j₀]
          · intro y' _ hy'
            have hne : encState n M j₀.succ y ≠ encState n M j₀.succ y' :=
              fun h => hy' (encState_inj h).2.symm
            change (liftTwoQubitGate step y' x) * (if encState n M j₀.succ y = encState n M j₀.succ y' then (1 : ℂ) else 0) = 0
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hbx; simp [hbx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hc
        have h1 : ∀ b₁' b₂', c ≠ encState n M j₀.succ (Function.update (Function.update x step.q₁ b₁') step.q₂ b₂') :=
          fun b₁' b₂' => hc _
        have h2 : ∀ y' : Fin n → Bool, c ≠ encState n M j₀.succ y' := hc
        change (∑ b₁', ∑ b₂', step.U₄ (b₁', b₂') (x step.q₁, x step.q₂) *
            if c = encState n M j₀.succ (Function.update (Function.update x step.q₁ b₁') step.q₂ b₂') then (1 : ℂ) else 0) =
          ∑ y', liftTwoQubitGate step y' x * if c = encState n M j₀.succ y' then (1 : ℂ) else 0
        simp [h1, h2]
    · intro j _ hjj0
      refine Finset.sum_eq_zero fun b₁' _ => Finset.sum_eq_zero fun b₂' _ =>
        Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
      have hne_j : j.castSucc ≠ j.succ := fun h => by have := congrArg Fin.val h; simp at this
      have hne_r : r ≠ j.castSucc := fun h => hjj0 (Fin.ext (by have := congrArg Fin.val h; exact this.symm))
      rw [threeBodyHop_mulVec_encState n M j.castSucc j.succ hne_j _ _ (uncomputeSteps hn2 gates j).hlt]
      simp [hne_r]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hr]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b₁' _ => Finset.sum_eq_zero fun b₂' _ =>
      Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    have hne_j : j.castSucc ≠ j.succ := fun h => by have := congrArg Fin.val h; simp at this
    have hne_r : r ≠ j.castSucc := fun h => hr (by have := congrArg Fin.val h; simp at this; omega)
    rw [threeBodyHop_mulVec_encState n M j.castSucc j.succ hne_j _ _ (uncomputeSteps hn2 gates j).hlt]
    simp [hne_r]

private lemma fkHalfUnit_adj_mulVec_encState {n M : ℕ} (hn2 : 2 ≤ n)
    (gates : Fin M → TwoQubitGate n) (r : Fin (2 * M + 2)) (x : Fin n → Bool) :
    (fkHalfUnit hn2 gates)ᴴ *ᵥ (fun c => if c = encState n M r x then (1 : ℂ) else 0) =
      if h : 0 < r.1 then
        let j : Fin (2 * M + 1) := ⟨r.1 - 1, by omega⟩
        fkCoupling M j •
          ∑ y : Fin n → Bool,
            (liftTwoQubitGate (uncomputeSteps hn2 gates j))ᴴ y x •
              (fun c => if c = encState n M j.castSucc y then (1 : ℂ) else 0)
      else 0 := by
  rw [fkHalfUnit_eq_nested_sum]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, threeBodyHop_adjoint,
    Matrix.sum_mulVec, Matrix.smul_mulVec]
  by_cases hr : 0 < r.1
  · rw [dite_eq_left hr]
    let j₀ : Fin (2 * M + 1) := ⟨r.1 - 1, by omega⟩
    have hr_eq : r = j₀.succ := Fin.ext (by dsimp [j₀]; omega)
    rw [Finset.sum_eq_single j₀]
    · set step := uncomputeSteps hn2 gates j₀
      have hne_j : j₀.succ ≠ j₀.castSucc := fun h => by have := congrArg Fin.val h; simp at this
      have hstar_coup : star (fkCoupling M j₀) = fkCoupling M j₀ := by
        unfold fkCoupling; simp
      have hinner :
          (∑ b₁' : Bool, ∑ b₂' : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
            star (fkCoupling M j₀ * step.U₄ (b₁', b₂') (b₁, b₂)) •
              (threeBodyHop n M j₀.succ j₀.castSucc step.q₁ step.q₂ b₁ b₂ b₁' b₂' *ᵥ
                (fun c => if c = encState n M r x then (1 : ℂ) else 0))) =
          fkCoupling M j₀ •
            ∑ b₁ : Bool, ∑ b₂ : Bool,
              step.adjoint.U₄ (b₁, b₂) (x step.q₁, x step.q₂) •
                (fun c => if c = encState n M j₀.castSucc
                  (Function.update (Function.update x step.q₁ b₁) step.q₂ b₂) then (1 : ℂ) else 0) := by
        rw [Finset.sum_eq_single (x step.q₁)]
        · rw [Finset.sum_eq_single (x step.q₂)]
          · rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun b₂ _ => ?_
            rw [threeBodyHop_mulVec_encState n M j₀.succ j₀.castSucc hne_j step.q₁ step.q₂ step.hlt]
            simp only [hr_eq, true_and, ↓reduceIte, star_mul', hstar_coup, mul_comm (star (step.U₄ _ _)),
              mul_smul, TwoQubitGate.adjoint, Matrix.conjTranspose_apply]
          · intro b₂' _ hb2
            refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
            rw [threeBodyHop_mulVec_encState n M j₀.succ j₀.castSucc hne_j step.q₁ step.q₂ step.hlt]
            simp [Ne.symm hb2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b₁' _ hb1
          refine Finset.sum_eq_zero fun b₂' _ => Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
          rw [threeBodyHop_mulVec_encState n M j₀.succ j₀.castSucc hne_j step.q₁ step.q₂ step.hlt]
          simp [Ne.symm hb1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner]
      congr 1
      ext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← liftTwoQubitGate_adjoint]
      by_cases hc : ∃ y : Fin n → Bool, c = encState n M j₀.castSucc y
      · rcases hc with ⟨y, rfl⟩
        have hlhs :
            (∑ b₁ : Bool, ∑ b₂ : Bool,
              step.adjoint.U₄ (b₁, b₂) (x step.q₁, x step.q₂) *
                (if encState n M j₀.castSucc y =
                    encState n M j₀.castSucc (Function.update (Function.update x step.q₁ b₁) step.q₂ b₂)
                  then (1 : ℂ) else 0)) =
            (∑ b₁ : Bool, ∑ b₂ : Bool,
              step.adjoint.U₄ (b₁, b₂) (x step.q₁, x step.q₂) *
                (if y = Function.update (Function.update x step.q₁ b₁) step.q₂ b₂ then (1 : ℂ) else 0)) := by
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          have hiff : encState n M j₀.castSucc y =
              encState n M j₀.castSucc (Function.update (Function.update x step.q₁ b₁) step.q₂ b₂) ↔
              y = Function.update (Function.update x step.q₁ b₁) step.q₂ b₂ :=
            ⟨fun h => (encState_inj h).2, fun h => by rw [h]⟩
          simp [hiff]
        rw [hlhs]
        have hlift := congrFun (liftTwoQubitGate_mulVec_basis step.adjoint x) y
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hlift
        rw [Finset.sum_eq_single x] at hlift
        · simp only [↓reduceIte, mul_one] at hlift
          have hlift' :
              (∑ b₁ : Bool, ∑ b₂ : Bool,
                step.adjoint.U₄ (b₁, b₂) (x step.q₁, x step.q₂) *
                  if y = Function.update (Function.update x step.q₁ b₁) step.q₂ b₂ then (1 : ℂ) else 0) =
              liftTwoQubitGate step.adjoint y x := hlift
          rw [hlift']
          rw [Finset.sum_eq_single y]
          · simp [j₀]
          · intro y' _ hy'
            have hne : encState n M j₀.castSucc y ≠ encState n M j₀.castSucc y' :=
              fun h => hy' (encState_inj h).2.symm
            change (liftTwoQubitGate step.adjoint y' x) *
              (if encState n M j₀.castSucc y = encState n M j₀.castSucc y' then (1 : ℂ) else 0) = 0
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hbx; simp [hbx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hc
        have h1 : ∀ b₁ b₂, c ≠ encState n M j₀.castSucc (Function.update (Function.update x step.q₁ b₁) step.q₂ b₂) :=
          fun b₁ b₂ => hc _
        change (∑ b₁, ∑ b₂, step.adjoint.U₄ (b₁, b₂) (x step.q₁, x step.q₂) *
            if c = encState n M j₀.castSucc (Function.update (Function.update x step.q₁ b₁) step.q₂ b₂) then (1 : ℂ) else 0) =
          ∑ y', liftTwoQubitGate step.adjoint y' x * if c = encState n M j₀.castSucc y' then (1 : ℂ) else 0
        simp [h1, hc]
    · intro j _ hjj0
      refine Finset.sum_eq_zero fun b₁' _ => Finset.sum_eq_zero fun b₂' _ =>
        Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
      have hne_j : j.succ ≠ j.castSucc := fun h => by have := congrArg Fin.val h; simp at this
      have hne_r : r ≠ j.succ := fun h => hjj0 (Fin.ext (by have := congrArg Fin.val h; simp at this; dsimp [j₀]; omega))
      rw [threeBodyHop_mulVec_encState n M j.succ j.castSucc hne_j _ _ (uncomputeSteps hn2 gates j).hlt]
      simp [hne_r]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hr]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b₁' _ => Finset.sum_eq_zero fun b₂' _ =>
      Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    have hne_j : j.succ ≠ j.castSucc := fun h => by have := congrArg Fin.val h; simp at this
    have hne_r : r ≠ j.succ := fun h => hr (by have := congrArg Fin.val h; simp at this; omega)
    rw [threeBodyHop_mulVec_encState n M j.succ j.castSucc hne_j _ _ (uncomputeSteps hn2 gates j).hlt]
    simp [hne_r]


/-! ### Exact Vacuum Annihilation, Krawtchouk–Circuit Trajectory, and Unconditional Theorem 8 -/

/-- Hermitian dressed 3-body interaction unit `W_dr_unit = W_half + W_halfᴴ` on `N = 2n + 2M + 2` modes. -/
noncomputable def fkDressedUnit {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n) :
    Matrix (Fin (2 * n + (2 * M + 2)) → Bool) (Fin (2 * n + (2 * M + 2)) → Bool) ℂ :=
  fkHalfUnit hn2 gates + (fkHalfUnit hn2 gates)ᴴ

lemma fkDressedUnit_isHermitian {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n) :
    (fkDressedUnit hn2 gates).IsHermitian := by
  show (fkHalfUnit hn2 gates + (fkHalfUnit hn2 gates)ᴴ)ᴴ =
    fkHalfUnit hn2 gates + (fkHalfUnit hn2 gates)ᴴ
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  exact add_comm _ _

private lemma threeBodyHop_mulVec_false (n M : ℕ) (r_src r_dst : Fin (2 * M + 2))
    (q₁ q₂ : Fin n) (b₁' b₂' b₁ b₂ : Bool) :
    threeBodyHop n M r_src r_dst q₁ q₂ b₁' b₂' b₁ b₂ *ᵥ
      (fockBasisVec (fun _ : Fin (2 * n + (2 * M + 2)) => false)).ofLp = 0 := by
  unfold threeBodyHop
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h0 : dressedAnnihilate (modeVec (clkMode n M r_src)) *ᵥ
      (fockBasisVec (fun _ : Fin (2 * n + (2 * M + 2)) => false)).ofLp = 0 := by
    change dressedAnnihilate (modeVec (clkMode n M r_src)) *ᵥ
      (fun c => if c = (fun _ => false) then (1 : ℂ) else 0) = 0
    rw [dressedAnnihilate_modeVec, jwAnnihilate_mulVec_basis]
    simp
  rw [h0]
  simp

private lemma fkHalfUnit_mulVec_false {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n) :
    fkHalfUnit hn2 gates *ᵥ (fockBasisVec (fun _ : Fin (2 * n + (2 * M + 2)) => false)).ofLp = 0 := by
  unfold fkHalfUnit
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun idx _ => ?_
  rw [Matrix.smul_mulVec, threeBodyHop_mulVec_false, smul_zero]

private lemma fkHalfUnit_adj_mulVec_false {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n) :
    (fkHalfUnit hn2 gates)ᴴ *ᵥ (fockBasisVec (fun _ : Fin (2 * n + (2 * M + 2)) => false)).ofLp = 0 := by
  unfold fkHalfUnit
  rw [Matrix.conjTranspose_sum, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun idx _ => ?_
  rw [Matrix.conjTranspose_smul, threeBodyHop_adjoint, Matrix.smul_mulVec,
      threeBodyHop_mulVec_false, smul_zero]

lemma fkDressedUnit_mulVec_false {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n) :
    fkDressedUnit hn2 gates *ᵥ (fockBasisVec (fun _ : Fin (2 * n + (2 * M + 2)) => false)).ofLp = 0 := by
  rw [fkDressedUnit, Matrix.add_mulVec, fkHalfUnit_mulVec_false, fkHalfUnit_adj_mulVec_false, add_zero]

/-- Data-register state `|ψ_r⟩ = U_{r-1} ⋯ U_0 |0^n⟩` at clock position `r : Fin (2M + 2)`. -/
noncomputable def fkDataState {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (r : Fin (2 * M + 2)) : (Fin n → Bool) → ℂ :=
  gateProd r.1 (fun k : Fin r.1 => liftTwoQubitGate (uncomputeSteps hn2 gates ⟨k.1, by omega⟩)) *ᵥ
    (circuitInitState n).ofLp

private lemma fkDataState_zero {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n) :
    fkDataState hn2 gates 0 = (circuitInitState n).ofLp := by
  simp [fkDataState, gateProd]

private lemma fkDataState_step {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (j : Fin (2 * M + 1)) :
    liftTwoQubitGate (uncomputeSteps hn2 gates j) *ᵥ fkDataState hn2 gates j.castSucc =
      fkDataState hn2 gates j.succ := by
  unfold fkDataState
  rw [Matrix.mulVec_mulVec]
  congr 1

private lemma fkDataState_step_adj {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (j : Fin (2 * M + 1)) :
    (liftTwoQubitGate (uncomputeSteps hn2 gates j))ᴴ *ᵥ fkDataState hn2 gates j.succ =
      fkDataState hn2 gates j.castSucc := by
  rw [← fkDataState_step hn2 gates j, Matrix.mulVec_mulVec,
      liftTwoQubitGate_unitary (uncomputeSteps hn2 gates j), Matrix.one_mulVec]

/-- Exact analytical trajectory in Fock space under `H_dr = H₀_diag + g • fkDressedUnit`:
    `|Ψ(t)⟩ = ∑_{r, x} e^{-i (n+1) Δ t} v_r(g t) ψ_r(x) |encState r x⟩`. -/
noncomputable def fkTraj {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (Δ g t : ℝ) : (Fin (2 * n + (2 * M + 2)) → Bool) → ℂ :=
  ∑ r : Fin (2 * M + 2), ∑ x : Fin n → Bool,
    (Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
      krawtchoukVec (2 * M + 1) (g * t) r *
      fkDataState hn2 gates r x) •
      (fockBasisVec (encState n M r x)).ofLp

private lemma fkTraj_zero {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n) (Δ g : ℝ) :
    fkTraj hn2 gates Δ g 0 = (fockBasisVec (encState n M 0 (fun _ => false))).ofLp := by
  unfold fkTraj
  rw [Finset.sum_eq_single (0 : Fin (2 * M + 2))]
  · rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · have hkv0 : krawtchoukVec (2 * M + 1) (g * 0) 0 = 1 := by
        simp [krawtchoukVec]
      have hds0 : fkDataState hn2 gates 0 (fun _ => false) = 1 := by
        simp [fkDataState_zero, circuitInitState, fockBasisVec]
      rw [hkv0, hds0]
      simp
    · intro x _ hx
      have hds : fkDataState hn2 gates 0 x = 0 := by
        simp [fkDataState_zero, circuitInitState, fockBasisVec, hx]
      simp [hds]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    have hkv : krawtchoukVec (2 * M + 1) (g * 0) r = 0 := by
      have hne : r.val ≠ 0 := fun h => hr (Fin.ext h)
      rw [mul_zero]
      unfold krawtchoukVec
      rw [Real.sin_zero, Complex.ofReal_zero, mul_zero, zero_pow hne, mul_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hkv, mul_zero, zero_mul, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma fkTraj_apply_encState {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (Δ g t : ℝ) (r₀ : Fin (2 * M + 2)) (x₀ : Fin n → Bool) :
    fkTraj hn2 gates Δ g t (encState n M r₀ x₀) =
      Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
        krawtchoukVec (2 * M + 1) (g * t) r₀ *
        fkDataState hn2 gates r₀ x₀ := by
  unfold fkTraj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r₀]
  · rw [Finset.sum_eq_single x₀]
    · simp [fockBasisVec]
    · intro x _ hx
      have hne : encState n M r₀ x₀ ≠ encState n M r₀ x := fun h => hx (encState_inj h).2.symm
      simp [fockBasisVec, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : encState n M r₀ x₀ ≠ encState n M r x := fun h => hr (encState_inj h).1.symm
    simp [fockBasisVec, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma H0_diag_mulVec_fkTraj {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (Δ g t : ℝ) :
    Matrix.diagonal (fun cfg : Fin (2 * n + (2 * M + 2)) → Bool =>
      (fermiSeaEnergy (fun _ => Δ) cfg : ℂ)) *ᵥ fkTraj hn2 gates Δ g t =
      (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ)) • fkTraj hn2 gates Δ g t := by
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
  · subst h
    simp [fermiSeaEnergy_encState]
  · simp [h]

private lemma fkHalfUnit_mulVec_fkTraj {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (Δ g t : ℝ) :
    fkHalfUnit hn2 gates *ᵥ fkTraj hn2 gates Δ g t =
      ∑ j : Fin (2 * M + 1), ∑ y : Fin n → Bool,
        (Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
          (fkCoupling M j * krawtchoukVec (2 * M + 1) (g * t) j.castSucc) *
          fkDataState hn2 gates j.succ y) •
          (fockBasisVec (encState n M j.succ y)).ofLp := by
  unfold fkTraj
  rw [Matrix.mulVec_sum]
  rw [Fin.sum_univ_castSucc]
  have hlast :
      (∑ x : Fin n → Bool,
        fkHalfUnit hn2 gates *ᵥ
          ((Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
            krawtchoukVec (2 * M + 1) (g * t) (Fin.last (2 * M + 1)) *
            fkDataState hn2 gates (Fin.last (2 * M + 1)) x) •
            (fockBasisVec (encState n M (Fin.last (2 * M + 1)) x)).ofLp)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Matrix.mulVec_smul]
    have hfb : (fockBasisVec (encState n M (Fin.last (2 * M + 1)) x)).ofLp =
        fun c => if c = encState n M (Fin.last (2 * M + 1)) x then (1 : ℂ) else 0 := rfl
    rw [hfb, fkHalfUnit_mulVec_encState]
    have hnot : ¬ (Fin.last (2 * M + 1)).1 < 2 * M + 1 := by simp
    simp [hnot]
  rw [Matrix.mulVec_sum, hlast, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_sum]
  have hstep : ∀ x : Fin n → Bool,
      fkHalfUnit hn2 gates *ᵥ
        ((Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
          krawtchoukVec (2 * M + 1) (g * t) j.castSucc *
          fkDataState hn2 gates j.castSucc x) •
          (fockBasisVec (encState n M j.castSucc x)).ofLp) =
      ∑ y : Fin n → Bool,
        (Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
          (fkCoupling M j * krawtchoukVec (2 * M + 1) (g * t) j.castSucc) *
          (liftTwoQubitGate (uncomputeSteps hn2 gates j) y x *
            fkDataState hn2 gates j.castSucc x)) •
          (fockBasisVec (encState n M j.succ y)).ofLp := by
    intro x
    rw [Matrix.mulVec_smul]
    have hfb : (fockBasisVec (encState n M j.castSucc x)).ofLp =
        fun c => if c = encState n M j.castSucc x then (1 : ℂ) else 0 := rfl
    rw [hfb, fkHalfUnit_mulVec_encState]
    have hlt : j.castSucc.1 < 2 * M + 1 := j.2
    rw [dif_pos hlt]
    have hj_eq : (⟨j.castSucc.1, hlt⟩ : Fin (2 * M + 1)) = j := Fin.ext rfl
    simp only [hj_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, smul_smul]
    congr 1; ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hdot : ∑ x : Fin n → Bool,
      liftTwoQubitGate (uncomputeSteps hn2 gates j) y x * fkDataState hn2 gates j.castSucc x =
      fkDataState hn2 gates j.succ y := by
    rw [← fkDataState_step hn2 gates j]
    rfl
  rw [← Finset.mul_sum, hdot]

private lemma fkHalfUnit_adj_mulVec_fkTraj {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (Δ g t : ℝ) :
    (fkHalfUnit hn2 gates)ᴴ *ᵥ fkTraj hn2 gates Δ g t =
      ∑ j : Fin (2 * M + 1), ∑ y : Fin n → Bool,
        (Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
          (fkCoupling M j * krawtchoukVec (2 * M + 1) (g * t) j.succ) *
          fkDataState hn2 gates j.castSucc y) •
          (fockBasisVec (encState n M j.castSucc y)).ofLp := by
  unfold fkTraj
  rw [Matrix.mulVec_sum]
  rw [Fin.sum_univ_succ]
  have hzero :
      (∑ x : Fin n → Bool,
        (fkHalfUnit hn2 gates)ᴴ *ᵥ
          ((Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
            krawtchoukVec (2 * M + 1) (g * t) 0 *
            fkDataState hn2 gates 0 x) •
            (fockBasisVec (encState n M 0 x)).ofLp)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Matrix.mulVec_smul]
    have hfb : (fockBasisVec (encState n M 0 x)).ofLp =
        fun c => if c = encState n M 0 x then (1 : ℂ) else 0 := rfl
    rw [hfb, fkHalfUnit_adj_mulVec_encState]
    simp
  rw [Matrix.mulVec_sum, hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_sum]
  have hstep : ∀ x : Fin n → Bool,
      (fkHalfUnit hn2 gates)ᴴ *ᵥ
        ((Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
          krawtchoukVec (2 * M + 1) (g * t) j.succ *
          fkDataState hn2 gates j.succ x) •
          (fockBasisVec (encState n M j.succ x)).ofLp) =
      ∑ y : Fin n → Bool,
        (Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
          (fkCoupling M j * krawtchoukVec (2 * M + 1) (g * t) j.succ) *
          ((liftTwoQubitGate (uncomputeSteps hn2 gates j))ᴴ y x *
            fkDataState hn2 gates j.succ x)) •
          (fockBasisVec (encState n M j.castSucc y)).ofLp := by
    intro x
    rw [Matrix.mulVec_smul]
    have hfb : (fockBasisVec (encState n M j.succ x)).ofLp =
        fun c => if c = encState n M j.succ x then (1 : ℂ) else 0 := rfl
    rw [hfb, fkHalfUnit_adj_mulVec_encState]
    have hpos : 0 < j.succ.1 := Nat.succ_pos j.1
    rw [dif_pos hpos]
    have hj_eq : (⟨j.succ.1 - 1, by omega⟩ : Fin (2 * M + 1)) = j := Fin.ext (by simp)
    simp only [hj_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, smul_smul]
    congr 1; ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hdot : ∑ x : Fin n → Bool,
      (liftTwoQubitGate (uncomputeSteps hn2 gates j))ᴴ y x * fkDataState hn2 gates j.succ x =
      fkDataState hn2 gates j.castSucc y := by
    rw [← fkDataState_step_adj hn2 gates j]
    rfl
  rw [← Finset.mul_sum, hdot]

private lemma krawtchoukMatrix_mulVec_apply (M : ℕ) (v : Fin (M + 1) → ℂ) (r : Fin (M + 1)) :
    (krawtchoukMatrix M *ᵥ v) r =
      (if h : 0 < r.1 then
        ((Real.sqrt ((r.1 : ℝ) * ((M - (r.1 - 1) : ℕ) : ℝ)) : ℝ) : ℂ) * v ⟨r.1 - 1, by omega⟩
      else 0) +
      (if h : r.1 < M then
        ((Real.sqrt (((r.1 + 1 : ℕ) : ℝ) * ((M - r.1 : ℕ) : ℝ)) : ℝ) : ℂ) * v ⟨r.1 + 1, by omega⟩
      else 0) := by
  change ∑ s : Fin (M + 1), krawtchoukMatrix M r s * v s = _
  have hterm : ∀ s : Fin (M + 1),
      krawtchoukMatrix M r s * v s =
      (if s.1 + 1 = r.1 then
        ((Real.sqrt (((s.1 + 1 : ℕ) : ℝ) * ((M - s.1 : ℕ) : ℝ)) : ℝ) : ℂ) * v s
      else 0) +
      (if r.1 + 1 = s.1 then
        ((Real.sqrt (((r.1 + 1 : ℕ) : ℝ) * ((M - r.1 : ℕ) : ℝ)) : ℝ) : ℂ) * v s
      else 0) := by
    intro s
    unfold krawtchoukMatrix
    split_ifs <;> first | omega | simp only [Nat.cast_mul, zero_add, add_zero, zero_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single (⟨r.1 - 1, by omega⟩ : Fin (M + 1))]
      · have heq : (⟨r.1 - 1, by omega⟩ : Fin (M + 1)).1 + 1 = r.1 := by dsimp; omega
        rw [if_pos heq]
        congr 2; dsimp; rw [Nat.sub_add_cancel (Nat.succ_le_of_lt h)]
      · intro s _ hs
        have hne : ¬ s.1 + 1 = r.1 := fun heq => hs (Fin.ext (by dsimp; omega))
        rw [if_neg hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun s _ => ?_
      have hne : ¬ s.1 + 1 = r.1 := by omega
      simp [hne]
  · split_ifs with h
    · rw [Finset.sum_eq_single (⟨r.1 + 1, by omega⟩ : Fin (M + 1))]
      · simp
      · intro s _ hs
        have hne : ¬ r.1 + 1 = s.1 := fun heq => hs (Fin.ext (by dsimp; omega))
        rw [if_neg hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun s _ => ?_
      have hne : ¬ r.1 + 1 = s.1 := by omega
      simp [hne]

private lemma fkDressedUnit_mulVec_fkTraj {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (Δ g t : ℝ) :
    fkDressedUnit hn2 gates *ᵥ fkTraj hn2 gates Δ g t =
      ∑ r : Fin (2 * M + 2), ∑ y : Fin n → Bool,
        (Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
          (krawtchoukMatrix (2 * M + 1) *ᵥ krawtchoukVec (2 * M + 1) (g * t)) r *
          fkDataState hn2 gates r y) •
          (fockBasisVec (encState n M r y)).ofLp := by
  rw [fkDressedUnit, Matrix.add_mulVec, fkHalfUnit_mulVec_fkTraj, fkHalfUnit_adj_mulVec_fkTraj]
  have h1 :
      (∑ j : Fin (2 * M + 1), ∑ y : Fin n → Bool,
        (Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
          (fkCoupling M j * krawtchoukVec (2 * M + 1) (g * t) j.castSucc) *
          fkDataState hn2 gates j.succ y) •
          (fockBasisVec (encState n M j.succ y)).ofLp) =
      ∑ r : Fin (2 * M + 2), ∑ y : Fin n → Bool,
        (Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
          (if h : 0 < r.1 then
            ((Real.sqrt ((r.1 : ℝ) * ((2 * M + 1 - (r.1 - 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
              krawtchoukVec (2 * M + 1) (g * t) ⟨r.1 - 1, by omega⟩
          else 0) *
          fkDataState hn2 gates r y) •
          (fockBasisVec (encState n M r y)).ofLp := by
    symm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_mul, zero_smul]
    rw [Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
    have hpos : 0 < j.succ.1 := Nat.succ_pos j.1
    rw [dif_pos hpos]
    congr 1
    simp only [fkCoupling, Fin.val_succ, Nat.add_sub_cancel]
    have hidx : (⟨j.1, by omega⟩ : Fin (2 * M + 2)) = j.castSucc := Fin.ext rfl
    rw [hidx]
    push_cast; rfl
  have h2 :
      (∑ j : Fin (2 * M + 1), ∑ y : Fin n → Bool,
        (Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
          (fkCoupling M j * krawtchoukVec (2 * M + 1) (g * t) j.succ) *
          fkDataState hn2 gates j.castSucc y) •
          (fockBasisVec (encState n M j.castSucc y)).ofLp) =
      ∑ r : Fin (2 * M + 2), ∑ y : Fin n → Bool,
        (Complex.exp (-(I * (((((n + 1 : ℕ) : ℝ) * Δ : ℝ) : ℂ) * (t : ℂ)))) *
          (if h : r.1 < 2 * M + 1 then
            ((Real.sqrt (((r.1 + 1 : ℕ) : ℝ) * ((2 * M + 1 - r.1 : ℕ) : ℝ)) : ℝ) : ℂ) *
              krawtchoukVec (2 * M + 1) (g * t) ⟨r.1 + 1, by omega⟩
          else 0) *
          fkDataState hn2 gates r y) •
          (fockBasisVec (encState n M r y)).ofLp := by
    symm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_mul, zero_smul]
    rw [Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
    have hlt : j.castSucc.1 < 2 * M + 1 := j.2
    rw [dif_pos hlt]
    congr 1
    simp only [fkCoupling, Fin.val_castSucc]
    have hidx : (⟨j.1 + 1, by omega⟩ : Fin (2 * M + 2)) = j.succ := Fin.ext rfl
    rw [hidx]
    push_cast; rfl
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← add_smul, krawtchoukMatrix_mulVec_apply]
  congr 1; ring

private lemma hasDerivAt_fkTraj_coord {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (Δ g t : ℝ) (cfg : Fin (2 * n + (2 * M + 2)) → Bool) :
    let H₀_diag : Matrix (Fin (2 * n + (2 * M + 2)) → Bool) (Fin (2 * n + (2 * M + 2)) → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy (fun _ => Δ) c : ℂ))
    let H_dr := H₀_diag + (g : ℂ) • fkDressedUnit hn2 gates
    HasDerivAt (fun s : ℝ => fkTraj hn2 gates Δ g s cfg)
      ((((-I) • H_dr) *ᵥ fkTraj hn2 gates Δ g t) cfg) t := by
  intro H₀_diag H_dr
  set E_enc : ℝ := ((n + 1 : ℕ) : ℝ) * Δ
  have hphase_deriv :
      HasDerivAt (fun s : ℝ => Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))))
        ((-(I * (E_enc : ℂ))) * Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ))))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(I * ((E_enc : ℂ) * (s : ℂ)))) (-(I * (E_enc : ℂ))) t := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(I * (E_enc : ℂ)))
      convert h1 using 1
      · funext s; simp [Complex.ofRealCLM_apply]; ring
      · simp
    simpa [mul_comm] using hlin.cexp
  have hkv_deriv : ∀ r : Fin (2 * M + 2),
      HasDerivAt (fun s : ℝ => krawtchoukVec (2 * M + 1) (g * s) r)
        ((g : ℂ) * ((((-I) • krawtchoukMatrix (2 * M + 1)) *ᵥ krawtchoukVec (2 * M + 1) (g * t)) r)) t := by
    intro r
    have hmul : HasDerivAt (fun s : ℝ => g * s) g t := by
      simpa using (hasDerivAt_id t).const_mul g
    have hcomp := (hasDerivAt_krawtchoukVec_coord (2 * M + 1) (g * t) r).scomp t hmul
    exact hcomp.congr_deriv (by rw [Complex.real_smul])
  have hsum :
      HasDerivAt
        (fun s : ℝ => ∑ r : Fin (2 * M + 2), ∑ x : Fin n → Bool,
          Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))) *
            krawtchoukVec (2 * M + 1) (g * s) r *
            fkDataState hn2 gates r x *
            (fockBasisVec (encState n M r x)).ofLp cfg)
        (∑ r : Fin (2 * M + 2), ∑ x : Fin n → Bool,
          (((-(I * (E_enc : ℂ))) * Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
              krawtchoukVec (2 * M + 1) (g * t) r +
            Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
              ((g : ℂ) * ((((-I) • krawtchoukMatrix (2 * M + 1)) *ᵥ krawtchoukVec (2 * M + 1) (g * t)) r))) *
            fkDataState hn2 gates r x *
            (fockBasisVec (encState n M r x)).ofLp cfg)) t := by
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun x _ => ?_
    exact (((hphase_deriv.fun_mul (hkv_deriv r)).mul_const (fkDataState hn2 gates r x)).mul_const
      ((fockBasisVec (encState n M r x)).ofLp cfg))
  have hfun_eq : (fun s : ℝ => fkTraj hn2 gates Δ g s cfg) =
      (fun s : ℝ => ∑ r : Fin (2 * M + 2), ∑ x : Fin n → Bool,
        Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))) *
          krawtchoukVec (2 * M + 1) (g * s) r *
          fkDataState hn2 gates r x *
          (fockBasisVec (encState n M r x)).ofLp cfg) := by
    funext s
    simp only [fkTraj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E_enc]
  rw [hfun_eq]
  convert hsum using 1
  dsimp only [H_dr]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      H0_diag_mulVec_fkTraj, fkDressedUnit_mulVec_fkTraj]
  simp only [fkTraj, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
    Matrix.smul_mulVec, E_enc]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma fockEvol_mulVec_fkTraj_zero {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    (Δ g t : ℝ) :
    let H₀_diag : Matrix (Fin (2 * n + (2 * M + 2)) → Bool) (Fin (2 * n + (2 * M + 2)) → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy (fun _ => Δ) c : ℂ))
    let H_dr := H₀_diag + (g : ℂ) • fkDressedUnit hn2 gates
    fockEvol H_dr t *ᵥ (fockBasisVec (encState n M 0 (fun _ => false))).ofLp =
      fkTraj hn2 gates Δ g t := by
  intro H₀_diag H_dr
  let w : ℝ → (Fin (2 * n + (2 * M + 2)) → Bool) → ℂ := fun s =>
    NormedSpace.exp ((I * (s : ℂ)) • H_dr) *ᵥ fkTraj hn2 gates Δ g s
  have hw_deriv : ∀ s : ℝ, ∀ cfg : Fin (2 * n + (2 * M + 2)) → Bool,
      HasDerivAt (fun u : ℝ => w u cfg) 0 s := by
    intro s cfg
    have hmat_deriv : HasDerivAt (fun u : ℝ => NormedSpace.exp ((I * (u : ℂ)) • H_dr))
        (NormedSpace.exp ((I * (s : ℂ)) • H_dr) * (I • H_dr)) s := by
      have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H_dr)))
          (NormedSpace.exp ((s : ℂ) • (I • H_dr)) * (I • H_dr)) (s : ℂ) :=
        hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H_dr) (s : ℂ)
      have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
      convert h2 using 1
      · funext u; simp [smul_smul, mul_comm]
      · simp [smul_smul, mul_comm]
    have hentry : ∀ c,
        HasDerivAt (fun u : ℝ => NormedSpace.exp ((I * (u : ℂ)) • H_dr) cfg c)
          ((NormedSpace.exp ((I * (s : ℂ)) • H_dr) * (I • H_dr)) cfg c) s := fun c => by
      let ev : Matrix (Fin (2 * n + (2 * M + 2)) → Bool) (Fin (2 * n + (2 * M + 2)) → Bool) ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A => A cfg c
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      exact (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hmat_deriv
    have hsum_deriv : HasDerivAt (fun u : ℝ => ∑ c,
        NormedSpace.exp ((I * (u : ℂ)) • H_dr) cfg c * fkTraj hn2 gates Δ g u c)
        (∑ c, ((NormedSpace.exp ((I * (s : ℂ)) • H_dr) * (I • H_dr)) cfg c * fkTraj hn2 gates Δ g s c +
          NormedSpace.exp ((I * (s : ℂ)) • H_dr) cfg c * (((-I) • H_dr) *ᵥ fkTraj hn2 gates Δ g s) c)) s :=
      HasDerivAt.fun_sum fun c _ => (hentry c).fun_mul (hasDerivAt_fkTraj_coord hn2 gates Δ g s c)
    have hzero :
        (∑ c, ((NormedSpace.exp ((I * (s : ℂ)) • H_dr) * (I • H_dr)) cfg c * fkTraj hn2 gates Δ g s c +
          NormedSpace.exp ((I * (s : ℂ)) • H_dr) cfg c * (((-I) • H_dr) *ᵥ fkTraj hn2 gates Δ g s) c)) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ c, (NormedSpace.exp ((I * (s : ℂ)) • H_dr) * (I • H_dr)) cfg c * fkTraj hn2 gates Δ g s c =
          ((NormedSpace.exp ((I * (s : ℂ)) • H_dr) * (I • H_dr)) *ᵥ fkTraj hn2 gates Δ g s) cfg := rfl
      have h2 : ∑ c, NormedSpace.exp ((I * (s : ℂ)) • H_dr) cfg c * (((-I) • H_dr) *ᵥ fkTraj hn2 gates Δ g s) c =
          (NormedSpace.exp ((I * (s : ℂ)) • H_dr) *ᵥ (((-I) • H_dr) *ᵥ fkTraj hn2 gates Δ g s)) cfg := rfl
      rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
      ring
    rw [hzero] at hsum_deriv
    exact hsum_deriv
  have hw_eq : w t = w 0 := funext fun cfg =>
    is_const_of_deriv_eq_zero (fun s => (hw_deriv s cfg).differentiableAt)
      (fun s => (hw_deriv s cfg).deriv) t 0
  have hw0 : w 0 = (fockBasisVec (encState n M 0 (fun _ => false))).ofLp := by
    simp [w, fkTraj_zero]
  rw [hw0] at hw_eq
  have hinv : fockEvol H_dr t * NormedSpace.exp ((I * (t : ℂ)) • H_dr) = 1 := by
    unfold fockEvol heat
    rw [smul_neg, ← neg_smul,
        ← exp_add_commute (Commute.smul_left (Commute.smul_right (Commute.refl H_dr) _) _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  calc fockEvol H_dr t *ᵥ (fockBasisVec (encState n M 0 (fun _ => false))).ofLp
      = fockEvol H_dr t *ᵥ w t := by rw [hw_eq]
    _ = (fockEvol H_dr t * NormedSpace.exp ((I * (t : ℂ)) • H_dr)) *ᵥ fkTraj hn2 gates Δ g t := by
        simp [w, Matrix.mulVec_mulVec]
    _ = fkTraj hn2 gates Δ g t := by rw [hinv, Matrix.one_mulVec]

/-- Rank-1 matrix `|a⟩⟨b|` on Fock space. -/
private def fockRankOne {N : ℕ} (a b : Fin N → Bool) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

lemma norm_fockRankOne_le_one {N : ℕ} (a b : Fin N → Bool) :
    ‖fockRankOne a b‖ ≤ 1 := by
  have hrow : ∀ i, ∑ j, ‖fockRankOne a b i j‖ ≤ 1 := by
    intro i
    by_cases hi : i = a
    · subst hi
      rw [Finset.sum_eq_single b]
      · simp [fockRankOne]
      · intro j _ hj; simp [fockRankOne, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ => by simp [fockRankOne, hi])) (by norm_num)
  have hcol : ∀ j, ∑ i, ‖fockRankOne a b i j‖ ≤ 1 := by
    intro j
    by_cases hj : j = b
    · subst hj
      rw [Finset.sum_eq_single a]
      · simp [fockRankOne]
      · intro i _ hi; simp [fockRankOne, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun i _ => by simp [fockRankOne, hj])) (by norm_num)
  have h := schur_test_opNorm_le (fockRankOne a b) (R := 1) (C := 1) (by norm_num) (by norm_num) hrow hcol
  simpa using h

lemma fockRankOne_mulVec {N : ℕ} (a b : Fin N → Bool) (v : (Fin N → Bool) → ℂ) :
    fockRankOne a b *ᵥ v = (v b) • (fockBasisVec a).ofLp := by
  ext i
  change ∑ j, fockRankOne a b i j * v j = v b * (fockBasisVec a).ofLp i
  by_cases hi : i = a
  · subst hi
    rw [Finset.sum_eq_single b]
    · simp [fockRankOne, fockBasisVec]
    · intro j _ hj; simp [fockRankOne, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun j _ => by simp [fockRankOne, hi]]
    simp [fockBasisVec, hi]

set_option maxHeartbeats 400000 in
/-- **Theorem 8 — Complete, Unconditional BQP-Hardness Closure (Zero `herr`, Zero `hcirc_match`):**
    Given ANY concrete `M`-gate 2-qubit quantum circuit `gates : Fin M → TwoQubitGate n` on
    `n ≥ 2` qubits (`U_C = gateProd M (fun j => liftTwoQubitGate (gates j))`, exact acceptance
    probability `p_acc = circuitAcceptProb hn U_C`), ANY single-particle gap `Δ > 0`, and ANY
    bare-to-dressed unitary `U` on the `N = 2n + 2M + 2`-mode Fock space, there exist explicit
    inverse temperature `β > 0`, coupling strength `g > 0`, evolution time `T > 0`, and
    unit-norm bare observables `A_bare, B_bare` (`‖A_bare‖ ≤ 1`, `‖B_bare‖ ≤ 1`) such that
    the bare-basis equilibrium Gibbs correlator
    `G_meas_bare = Tr(ρ_β(H_bare) e^{i H_bare T} A_bare e^{-i H_bare T} B_bare)`
    of the concrete dressed 3-body Fock Hamiltonian `H_bare = U H₀ Uᴴ + U (g • W_dr_unit) Uᴴ`
    separates BQP YES (`p_acc ≥ 2/3`) from NO (`p_acc ≤ 1/3`) by `±7/30` unconditionally. -/
theorem theorem_eight_unconditional_bqp_closure
    {n M : ℕ} (hn2 : 2 ≤ n) (gates : Fin M → TwoQubitGate n)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (U : Matrix (Fin (2 * n + (2 * M + 2)) → Bool) (Fin (2 * n + (2 * M + 2)) → Bool) ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    let N := 2 * n + (2 * M + 2)
    let E : (Fin N → Bool) → ℝ := fermiSeaEnergy (fun _ : Fin N => Δ)
    let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
    ∃ (β g T : ℝ)
      (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      0 < β ∧ 0 < g ∧ 0 < T ∧ ‖A_bare‖ ≤ 1 ∧ ‖B_bare‖ ≤ 1 ∧
      let W_bare := U * ((g : ℂ) • fkDressedUnit hn2 gates) * Uᴴ
      let H_bare := U * H₀_diag * Uᴴ + W_bare
      let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
      let U_C := gateProd M (fun j => liftTwoQubitGate (gates j))
      let p_acc := circuitAcceptProb (by omega : 0 < n) U_C
      let ω₀ : ℝ := ((n + 1 : ℕ) : ℝ) * Δ
      let r := (I ^ (2 * M + 1) * Complex.exp (I * ((ω₀ : ℂ) * (T : ℂ))) * G_meas_bare).re
      (2 / 3 ≤ p_acc → r ≤ -(7 / 30)) ∧ (p_acc ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro N E H₀_diag
  set W_dr_unit := fkDressedUnit hn2 gates
  set W_bare_unit := U * W_dr_unit * Uᴴ
  set C_card : ℝ := (Fintype.card (Fin N → Bool) : ℝ)
  have hC_pos : (0 : ℝ) < 40 * (C_card + 1) := by positivity
  set β : ℝ := (Real.log (40 * (C_card + 1)) + 1) / Δ
  have hlog_nn : 0 ≤ Real.log (40 * (C_card + 1)) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ C_card := Nat.cast_nonneg _; linarith)
  have hβ_pos : 0 < β := div_pos (by linarith) hΔ
  set g : ℝ := 1 / (40 * β * (‖W_bare_unit‖ + 1))
  have hg_pos : 0 < g := by positivity
  set T : ℝ := (Real.pi / 2) / g
  have hT_pos : 0 < T := div_pos (half_pos Real.pi_pos) hg_pos
  set i₀ : Fin N → Bool := fun _ => false
  set a_fin : Fin N → Bool := encState n M (Fin.last (2 * M + 1)) (fun _ => false)
  set a_init : Fin N → Bool := encState n M 0 (fun _ => false)
  set A_dr : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fockRankOne i₀ a_fin
  set B_dr : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fockRankOne a_init i₀
  set A_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := U * A_dr * Uᴴ
  set B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := U * B_dr * Uᴴ
  have hU_norm : ‖U‖ ≤ 1 := norm_unitary_le_one U hU2
  have hUh_norm : ‖Uᴴ‖ ≤ 1 := norm_unitary_le_one Uᴴ (by simpa using hU1)
  have hA_norm : ‖A_bare‖ ≤ 1 := by
    calc ‖U * A_dr * Uᴴ‖ ≤ ‖U * A_dr‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖A_dr‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU_norm (norm_fockRankOne_le_one _ _) (norm_nonneg _) (by norm_num)) hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hB_norm : ‖B_bare‖ ≤ 1 := by
    calc ‖U * B_dr * Uᴴ‖ ≤ ‖U * B_dr‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖B_dr‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU_norm (norm_fockRankOne_le_one _ _) (norm_nonneg _) (by norm_num)) hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  refine ⟨β, g, T, A_bare, B_bare, hβ_pos, hg_pos, hT_pos, hA_norm, hB_norm, ?_⟩
  intro W_bare H_bare G_meas_bare U_C p_acc ω₀ r
  set W_dr : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • W_dr_unit
  have hWdr_herm : W_dr.IsHermitian := by
    show ((g : ℂ) • W_dr_unit)ᴴ = (g : ℂ) • W_dr_unit
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (fkDressedUnit_isHermitian hn2 gates).eq]
  have hW_herm : W_bare.IsHermitian := by
    show (U * W_dr * Uᴴ)ᴴ = U * W_dr * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hWdr_herm.eq, Matrix.mul_assoc]
  have hconj_W : Uᴴ * W_bare * U = W_dr := by
    calc Uᴴ * (U * W_dr * Uᴴ) * U
        = (Uᴴ * U) * W_dr * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = 1 * W_dr * 1 := by rw [hU2]
      _ = W_dr := by simp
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
  have hW_ann : (Uᴴ * W_bare * U) *ᵥ (fockBasisVec i₀).ofLp = 0 := by
    rw [hconj_W, Matrix.smul_mulVec, fkDressedUnit_mulVec_false, smul_zero]
  have hfs_eq : fermiSeaConfig (fun _ : Fin N => Δ) = i₀ := by
    ext p; simp [fermiSeaConfig, i₀, not_lt.mpr (le_of_lt hΔ)]
  have hgap : ∀ i : Fin N → Bool, i ≠ i₀ → E i₀ + Δ ≤ E i := by
    intro i hi
    rw [← hfs_eq] at hi ⊢
    exact fermiSea_energy_gap (fun _ : Fin N => Δ) (fun _ => by rw [abs_of_pos hΔ]) i hi
  have hEi0 : E i₀ = 0 := by
    simp [E, fermiSeaEnergy, i₀]
  have hOneNorm : ‖(1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)‖ ≤ 1 :=
    norm_unitary_le_one 1 (by simp)
  have hbase := theorem_eight_bare_basis_rwa_assembly U hU1 hU2 E i₀
    (le_of_lt hβ_pos) (by norm_num : (0 : ℝ) < 1) hgap
    W_bare A_bare B_bare hW_herm hA_norm hB_norm hW_ann
    (M := 1) (fun _ => T) (fun _ => le_of_lt hT_pos)
    (fun _ => W_dr) (fun _ => 0) (fun _ => hWdr_herm) (fun _ => Matrix.isHermitian_zero)
    (fun _ => by rw [hconj_W, add_zero])
    (fun _ => 0) (fun _ => le_refl 0)
    (fun _ a b h => absurd rfl h) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ => 1) (fun _ => hOneNorm) (fun _ => by simp) (by simp)
  -- Simplify `A_ideal` in `hbase` to `exp(-i ω₀ T) * (-i)^{2M+1} * (1 - 2 p_acc)`
  have hA_ideal_eq :
      Complex.exp (I * ((E i₀ * (∑ _ : Fin 1, T) : ℝ) : ℂ)) *
        @inner ℂ _ _ (fockBasisVec i₀)
          (Matrix.toEuclideanLin
            ((Uᴴ * A_bare * U) * gateProd 1 (fun _ => fockEvol (H₀_diag + W_dr) T) * (Uᴴ * B_bare * U))
            (fockBasisVec i₀)) =
      Complex.exp (-(I * ((ω₀ : ℂ) * (T : ℂ)))) * (-I) ^ (2 * M + 1) * ((1 - 2 * p_acc : ℝ) : ℂ) := by
    have hsum1 : (∑ _ : Fin 1, T) = T := by simp
    have hgp1 : gateProd 1 (fun _ => fockEvol (H₀_diag + W_dr) T) = fockEvol (H₀_diag + W_dr) T := by
      simp [gateProd]
    rw [hEi0, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        hconj_A, hconj_B, hgp1]
    have hact :
        Matrix.toEuclideanLin (A_dr * fockEvol (H₀_diag + W_dr) T * B_dr) (fockBasisVec i₀) =
          (fkTraj hn2 gates Δ g T a_fin) • fockBasisVec i₀ := by
      ext cfg
      change ((A_dr * fockEvol (H₀_diag + W_dr) T * B_dr) *ᵥ (fockBasisVec i₀).ofLp) cfg =
        fkTraj hn2 gates Δ g T a_fin * (fockBasisVec i₀).ofLp cfg
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hB_act : B_dr *ᵥ (fockBasisVec i₀).ofLp = (fockBasisVec a_init).ofLp := by
        rw [fockRankOne_mulVec]; simp [fockBasisVec]
      rw [hB_act, fockEvol_mulVec_fkTraj_zero hn2 gates Δ g T, fockRankOne_mulVec]
      rfl
    rw [hact, inner_smul_right]
    have hnorm1 : @inner ℂ _ _ (fockBasisVec i₀) (fockBasisVec i₀) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_fockBasisVec]; simp
    rw [hnorm1, mul_one, fkTraj_apply_encState]
    have hgT : g * T = Real.pi / 2 := mul_div_cancel₀ _ (ne_of_gt hg_pos)
    have hkv_last : krawtchoukVec (2 * M + 1) (g * T) (Fin.last (2 * M + 1)) = (-I) ^ (2 * M + 1) := by
      rw [hgT]
      simp [krawtchoukVec, Real.cos_pi_div_two, Real.sin_pi_div_two, Nat.choose_self]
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
          have h1 : (circuitInitState n) (fun _ => false) = 1 := by
            simp [circuitInitState, fockBasisVec]
          rw [h1, map_one, mul_one]
        · intro x _ hx
          have h0 : (circuitInitState n) x = 0 := by
            simp [circuitInitState, fockBasisVec, hx]
          change (M_op *ᵥ (circuitInitState n).ofLp) x * starRingEnd ℂ ((circuitInitState n) x) = 0
          rw [h0, map_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner_eq, ← hgp]
      rfl
    rw [hkv_last, hdata_last]
  dsimp only at hbase
  rw [hA_ideal_eq] at hbase
  have hsum1 : (∑ _ : Fin 1, T) = T := by simp
  simp only [hsum1, zero_div, zero_mul, mul_zero, add_zero, Finset.sum_const_zero] at hbase
  -- Bound the two remaining error terms by `1/20 + 1/20 = 1/10`
  have hW_norm : ‖W_bare‖ = g * ‖W_bare_unit‖ := by
    have hsc : W_bare = (g : ℂ) • W_bare_unit := by
      dsimp only [W_bare, W_bare_unit, W_dr_unit]
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsc, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
  have hterm1 : 2 * β * ‖W_bare‖ ≤ 1 / 20 := by
    rw [hW_norm]
    have hden : 0 < 40 * β * (‖W_bare_unit‖ + 1) := by positivity
    calc 2 * β * (g * ‖W_bare_unit‖)
        = (2 * β * ‖W_bare_unit‖) / (40 * β * (‖W_bare_unit‖ + 1)) := by
            dsimp only [g]; ring
      _ ≤ (2 * β * (‖W_bare_unit‖ + 1)) / (40 * β * (‖W_bare_unit‖ + 1)) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
            nlinarith
      _ = 1 / 20 := by
            have hne1 : β ≠ 0 := ne_of_gt hβ_pos
            have hne2 : ‖W_bare_unit‖ + 1 ≠ 0 := by positivity
            field_simp; ring
  have hterm2 : 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) ≤ 1 / 20 := by
    have hβΔ : β * Δ = Real.log (40 * (C_card + 1)) + 1 := div_mul_cancel₀ _ (ne_of_gt hΔ)
    have hexp : Real.exp (-(β * Δ)) ≤ 1 / (40 * (C_card + 1)) := by
      rw [hβΔ]
      have h1 : -(Real.log (40 * (C_card + 1)) + 1) ≤ -Real.log (40 * (C_card + 1)) := by linarith
      calc Real.exp (-(Real.log (40 * (C_card + 1)) + 1))
          ≤ Real.exp (-Real.log (40 * (C_card + 1))) := Real.exp_le_exp.mpr h1
        _ = (Real.exp (Real.log (40 * (C_card + 1))))⁻¹ := Real.exp_neg _
        _ = (40 * (C_card + 1))⁻¹ := by rw [Real.exp_log hC_pos]
        _ = 1 / (40 * (C_card + 1)) := (one_div _).symm
    have hcard_le : ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) ≤ C_card + 1 := by
      have : Fintype.card (Fin N → Bool) - 1 ≤ Fintype.card (Fin N → Bool) := Nat.sub_le _ _
      exact le_trans (Nat.cast_le.mpr this) (by linarith)
    calc 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ))
        ≤ 2 * (C_card + 1) * (1 / (40 * (C_card + 1))) := by
            refine mul_le_mul ?_ hexp (Real.exp_nonneg _) (by positivity)
            linarith
      _ = 1 / 20 := by
            have hne : C_card + 1 ≠ 0 := by positivity
            field_simp; ring
  have hδ : 2 * β * ‖W_bare‖ + 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) ≤ 1 / 10 := by
    linarith
  exact bqp_decision_gap (G_β := G_meas_bare) (M := 2 * M + 1) (ω₀ := ω₀) (t := T) (p_acc := p_acc) hbase hδ

end TheoremEightUnconditional

section TheoremSevenExplicitClosure

private lemma kron_conjTranspose {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    (Matrix.kroneckerMap (· * ·) A B)ᴴ = Matrix.kroneckerMap (· * ·) Aᴴ Bᴴ := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

private lemma fockEvol_add_time {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (s t : ℝ) :
    fockEvol H (s + t) = fockEvol H s * fockEvol H t := by
  unfold fockEvol heat
  have hadd : (I * ((s + t : ℝ) : ℂ)) • (-H) =
      (I * (s : ℂ)) • (-H) + (I * (t : ℂ)) • (-H) := by
    rw [← add_smul]; push_cast; congr 1; ring
  have hc : Commute ((I * (s : ℂ)) • (-H)) ((I * (t : ℂ)) • (-H)) :=
    (Commute.refl (-H)).smul_left _ |>.smul_right _
  rw [hadd, exp_add_commute hc]

lemma norm_kroneckerMap_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    ‖Matrix.kroneckerMap (· * ·) A B‖ ≤ ‖A‖ * ‖B‖ := by
  have hL : ‖Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ)‖ ≤ ‖A‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    change ‖Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ)) x‖ ≤ ‖A‖ * ‖x‖
    have hsq : ‖Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ)) x‖ ^ 2 ≤
        (‖A‖ * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type]
      have hcomm1 : (∑ a : α, ∑ b : β, ‖Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ)) x (a, b)‖ ^ 2) =
          ∑ b : β, ∑ a : α, ‖Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ)) x (a, b)‖ ^ 2 := Finset.sum_comm
      have hcomm2 : (∑ a : α, ∑ b : β, ‖x (a, b)‖ ^ 2) = ∑ b : β, ∑ a : α, ‖x (a, b)‖ ^ 2 := Finset.sum_comm
      rw [hcomm1, hcomm2, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      set xb : EuclideanSpace ℂ α := WithLp.toLp 2 (fun a => x (a, b))
      have hrow : ∑ a : α, ‖Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ)) x (a, b)‖ ^ 2 =
          ‖Matrix.toEuclideanLin A xb‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 2
        change ((Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ)) *ᵥ x) (a, b) = (A *ᵥ xb) a
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b]
        · simp [xb]
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrow]
      have hle := Matrix.l2_opNorm_mulVec A xb
      have hxb_sq : ‖xb‖ ^ 2 = ∑ a : α, ‖x (a, b)‖ ^ 2 := EuclideanSpace.norm_sq_eq xb
      calc ‖Matrix.toEuclideanLin A xb‖ ^ 2
          ≤ (‖A‖ * ‖xb‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ‖A‖ ^ 2 * ‖xb‖ ^ 2 := mul_pow _ _ 2
        _ = ‖A‖ ^ 2 * ∑ a : α, ‖x (a, b)‖ ^ 2 := by rw [hxb_sq]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ)) x),
      mul_nonneg (norm_nonneg A) (norm_nonneg x)]
  have hR : ‖Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B‖ ≤ ‖B‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x => ?_
    change ‖Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B) x‖ ≤ ‖B‖ * ‖x‖
    have hsq : ‖Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B) x‖ ^ 2 ≤
        (‖B‖ * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      set xa : EuclideanSpace ℂ β := WithLp.toLp 2 (fun b => x (a, b))
      have hrow : ∑ b : β, ‖Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B) x (a, b)‖ ^ 2 =
          ‖Matrix.toEuclideanLin B xa‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 2
        change ((Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B) *ᵥ x) (a, b) = (B *ᵥ xa) b
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun b' _ => by simp [xa]
        · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => by simp [Ne.symm ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrow]
      have hle := Matrix.l2_opNorm_mulVec B xa
      have hxa_sq : ‖xa‖ ^ 2 = ∑ b : β, ‖x (a, b)‖ ^ 2 := EuclideanSpace.norm_sq_eq xa
      calc ‖Matrix.toEuclideanLin B xa‖ ^ 2
          ≤ (‖B‖ * ‖xa‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ‖B‖ ^ 2 * ‖xa‖ ^ 2 := mul_pow _ _ 2
        _ = ‖B‖ ^ 2 * ∑ b : β, ‖x (a, b)‖ ^ 2 := by rw [hxa_sq]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B) x),
      mul_nonneg (norm_nonneg B) (norm_nonneg x)]
  have hfac : Matrix.kroneckerMap (· * ·) A B =
      Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ) * Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfac]
  exact le_trans (norm_mul_le _ _) (mul_le_mul hL hR (norm_nonneg _) (norm_nonneg _))

lemma fockEvol_kronecker_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (t : ℝ) :
    fockEvol (Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ)) t =
      Matrix.kroneckerMap (· * ·) (fockEvol A t) (1 : Matrix β β ℂ) := by
  have hpow : ∀ k : ℕ,
      (((I * (t : ℂ)) • (-(Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ)))) ^ k) =
      Matrix.kroneckerMap (· * ·) (((I * (t : ℂ)) • (-A)) ^ k) (1 : Matrix β β ℂ) := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Matrix.one_kronecker_one]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      have hsmul : (I * (t : ℂ)) • (-(Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ))) =
          Matrix.kroneckerMap (· * ·) ((I * (t : ℂ)) • (-A)) (1 : Matrix β β ℂ) := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
        ring
      rw [hsmul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  unfold fockEvol heat
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  let f : Matrix α α ℂ →L[ℂ] Matrix (α × β) (α × β) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => Matrix.kroneckerMap (· * ·) M (1 : Matrix β β ℂ)
        map_add' := fun M N => by ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kroneckerMap_apply, add_mul]
        map_smul' := fun c M => by ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kroneckerMap_apply]; ring }
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((I * (t : ℂ)) • (-A)) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℂ) ((I * (t : ℂ)) • (-A)))
  have hmap := f.map_tsum hsum
  change ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) •
      (((I * (t : ℂ)) • (-(Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ)))) ^ k) =
    f (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • ((I * (t : ℂ)) • (-A)) ^ k)
  rw [hmap]
  congr 1; funext k
  rw [hpow k]
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp [f, Matrix.kroneckerMap_apply]

lemma toEuclideanLin_one {α : Type*} [Fintype α] [DecidableEq α]
    (u : EuclideanSpace ℂ α) :
    Matrix.toEuclideanLin (1 : Matrix α α ℂ) u = u := by
  ext a
  change ((1 : Matrix α α ℂ) *ᵥ u) a = u a
  simp

private lemma toEuclideanLin_kronecker_tensor {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) (a : α) (b : β) :
    Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) A B)
      (WithLp.toLp 2 (fun p : α × β => u p.1 * v p.2)) (a, b) =
    Matrix.toEuclideanLin A u a * Matrix.toEuclideanLin B v b := by
  change ((Matrix.kroneckerMap (· * ·) A B) *ᵥ fun p : α × β => u p.1 * v p.2) (a, b) =
    (A *ᵥ u) a * (B *ᵥ v) b
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  ring

private lemma inner_tensor_prod_eq {α β : Type*} [Fintype α] [Fintype β]
    (u₁ u₂ : EuclideanSpace ℂ α) (v₁ v₂ : EuclideanSpace ℂ β) :
    @inner ℂ _ _ (WithLp.toLp 2 (fun p : α × β => u₁ p.1 * v₁ p.2))
      (WithLp.toLp 2 (fun p : α × β => u₂ p.1 * v₂ p.2)) =
    @inner ℂ _ _ u₁ u₂ * @inner ℂ _ _ v₁ v₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [RCLike.inner_apply, WithLp.ofLp_toLp, map_mul]
  change (u₂ a * v₂ b) * (starRingEnd ℂ (u₁ a) * starRingEnd ℂ (v₁ b)) =
    (u₂ a * starRingEnd ℂ (u₁ a)) * (v₂ b * starRingEnd ℂ (v₁ b))
  ring

private lemma toEuclideanLin_add_mat {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    Matrix.toEuclideanLin (A + B) v = Matrix.toEuclideanLin A v + Matrix.toEuclideanLin B v := by
  ext i
  change ((A + B) *ᵥ v.ofLp) i = (A *ᵥ v.ofLp) i + (B *ᵥ v.ofLp) i
  simp [Matrix.add_mulVec]

private lemma toEuclideanLin_sub_mat {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    Matrix.toEuclideanLin (A - B) v = Matrix.toEuclideanLin A v - Matrix.toEuclideanLin B v := by
  ext i
  change ((A - B) *ᵥ v.ofLp) i = (A *ᵥ v.ofLp) i - (B *ᵥ v.ofLp) i
  simp [Matrix.sub_mulVec]

/-- Helper: `1 ≤ ‖fejerWavepacket L W m₀ x₀‖` whenever `0 < L` and `0 < W`. -/
lemma fejerWavepacket_norm_ge_one {L W : ℕ} (hL : 0 < L) (hW : 0 < W)
    (m₀ : Fin L) (x₀ : ℝ) :
    1 ≤ ‖fejerWavepacket L W m₀ x₀‖ := by
  have hU := dftMatrix_unitary hL
  have hnorm_eq : ‖fejerWavepacket L W m₀ x₀‖ = ‖fejerMom L W m₀ x₀‖ := by
    unfold fejerWavepacket
    exact norm_toEuclideanLin_unitary (by simpa [Matrix.conjTranspose_conjTranspose] using hU.1) _
  rw [hnorm_eq]
  have hcoord : ‖fejerMom L W m₀ x₀ m₀‖ = 1 := by
    unfold fejerMom
    change ‖((W : ℂ)⁻¹) * ∑ a : Fin W, ∑ b : Fin W,
      if m₀.1 + b.1 = m₀.1 + a.1 then Complex.exp (-I * ((ringMomentum L m₀ * x₀ : ℝ) : ℂ)) else 0‖ = 1
    have hsum : (∑ a : Fin W, ∑ b : Fin W,
        if m₀.1 + b.1 = m₀.1 + a.1 then Complex.exp (-I * ((ringMomentum L m₀ * x₀ : ℝ) : ℂ)) else 0) =
        (W : ℂ) * Complex.exp (-I * ((ringMomentum L m₀ * x₀ : ℝ) : ℂ)) := by
      have hinner : ∀ a : Fin W,
          (∑ b : Fin W, if m₀.1 + b.1 = m₀.1 + a.1 then
              Complex.exp (-I * ((ringMomentum L m₀ * x₀ : ℝ) : ℂ)) else 0) =
            Complex.exp (-I * ((ringMomentum L m₀ * x₀ : ℝ) : ℂ)) := by
        intro a
        calc (∑ b : Fin W, if m₀.1 + b.1 = m₀.1 + a.1 then
                Complex.exp (-I * ((ringMomentum L m₀ * x₀ : ℝ) : ℂ)) else 0)
            = (if m₀.1 + a.1 = m₀.1 + a.1 then
                Complex.exp (-I * ((ringMomentum L m₀ * x₀ : ℝ) : ℂ)) else 0) :=
              Finset.sum_eq_single a
                (fun b _ hb => if_neg (fun h => hb (Fin.ext (Nat.add_left_cancel h))))
                (fun h => absurd (Finset.mem_univ _) h)
          _ = Complex.exp (-I * ((ringMomentum L m₀ * x₀ : ℝ) : ℂ)) := by simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hW)), one_mul]
    have heq : -I * ((ringMomentum L m₀ * x₀ : ℝ) : ℂ) = ((-(ringMomentum L m₀ * x₀) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hle : ‖fejerMom L W m₀ x₀ m₀‖ ≤ ‖fejerMom L W m₀ x₀‖ :=
    PiLp.norm_apply_le (fejerMom L W m₀ x₀) m₀
  linarith

/-- Unit-normalized Fejér wavepacket on `Fin L`. -/
noncomputable def fejerUnit (L W : ℕ) (m₀ : Fin L) (x₀ : ℝ) : EuclideanSpace ℂ (Fin L) :=
  ((‖fejerWavepacket L W m₀ x₀‖⁻¹ : ℝ) : ℂ) • fejerWavepacket L W m₀ x₀

lemma norm_fejerUnit {L W : ℕ} (hL : 0 < L) (hW : 0 < W) (m₀ : Fin L) (x₀ : ℝ) :
    ‖fejerUnit L W m₀ x₀‖ = 1 := by
  have hge : 1 ≤ ‖fejerWavepacket L W m₀ x₀‖ := fejerWavepacket_norm_ge_one hL hW m₀ x₀
  have hpos : 0 < ‖fejerWavepacket L W m₀ x₀‖ := lt_of_lt_of_le zero_lt_one hge
  unfold fejerUnit
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
      inv_mul_cancel₀ (ne_of_gt hpos)]

/-- Elementary chord-length lower bound on the unit circle:
    if `0 ≤ d` and `d ≤ |Δx| ≤ L - d` (`L > 0`), then
    `4 * (d / L) ≤ ‖exp(i * 2π * Δx / L) - 1‖`. -/
lemma norm_exp_sub_one_ge_of_dist {L d Δx : ℝ} (hL : 0 < L) (hd : 0 ≤ d)
    (hlo : d ≤ |Δx|) (hhi : |Δx| ≤ L - d) :
    4 * (d / L) ≤ ‖Complex.exp (I * ((2 * Real.pi * Δx / L : ℝ) : ℂ)) - 1‖ := by
  set θ : ℝ := 2 * Real.pi * Δx / L
  set u : ℝ := θ / 2
  have hchord : ‖Complex.exp (I * (θ : ℂ)) - 1‖ = 2 * |Real.sin u| := by
    have h1 : Complex.exp (I * (θ : ℂ)) - 1 =
        Complex.exp (I * (u : ℂ)) * (Complex.exp (I * (u : ℂ)) - Complex.exp (-(I * (u : ℂ)))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have ha : I * (u : ℂ) + I * (u : ℂ) = I * (θ : ℂ) := by
        dsimp only [u]; push_cast; ring
      have hb : I * (u : ℂ) + -(I * (u : ℂ)) = 0 := by ring
      rw [ha, hb, Complex.exp_zero]
    have h2 : Complex.exp (I * (u : ℂ)) - Complex.exp (-(I * (u : ℂ))) =
        2 * I * (Real.sin u : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have ha : I * (u : ℂ) = (u : ℂ) * I := mul_comm _ _
      rw [ha, neg_mul]
      have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [h2I]
      ring_nf; rw [Complex.I_sq]; ring
    rw [h1, h2, norm_mul]
    have hunit : ‖Complex.exp (I * (u : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
  rw [hchord]
  have hu_abs : |u| = Real.pi * |Δx| / L := by
    dsimp only [u, θ]
    have hrewrite : 2 * Real.pi * Δx / L / 2 = Real.pi * Δx / L := by ring
    rw [hrewrite, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
  have hpi_d : Real.pi * d / L ≤ |u| := by
    rw [hu_abs]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (le_of_lt Real.pi_pos)) (le_of_lt hL)
  have hpi_hi : |u| ≤ Real.pi - Real.pi * d / L := by
    rw [hu_abs]
    have h1 : Real.pi * |Δx| / L ≤ Real.pi * (L - d) / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (le_of_lt Real.pi_pos)) (le_of_lt hL)
    have h2 : Real.pi * (L - d) / L = Real.pi - Real.pi * d / L := by
      have hLne : L ≠ 0 := ne_of_gt hL
      field_simp [hLne]
    linarith
  have hsin_ge : 2 * (d / L) ≤ |Real.sin u| := by
    have hsin_abs : |Real.sin u| = |Real.sin (|u|)| := by
      by_cases hu : 0 ≤ u
      · rw [abs_of_nonneg hu]
      · push Not at hu; rw [abs_of_neg hu, Real.sin_neg, abs_neg]
    rw [hsin_abs]
    by_cases hhalf : |u| ≤ Real.pi / 2
    · have h1 := Real.mul_le_sin (abs_nonneg u) hhalf
      have h2 : 2 * (d / L) ≤ 2 / Real.pi * |u| := by
        have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        calc 2 * (d / L) = 2 / Real.pi * (Real.pi * d / L) := by field_simp [hpi_ne]
          _ ≤ 2 / Real.pi * |u| := mul_le_mul_of_nonneg_left hpi_d (by positivity)
      exact le_trans h2 (le_trans h1 (le_abs_self _))
    · push Not at hhalf
      have hsub_nn : 0 ≤ Real.pi - |u| := by
        have : 0 ≤ Real.pi * d / L := by positivity
        linarith
      have hsub_le : Real.pi - |u| ≤ Real.pi / 2 := by linarith
      have h1 := Real.mul_le_sin hsub_nn hsub_le
      rw [Real.sin_pi_sub] at h1
      have h2 : 2 * (d / L) ≤ 2 / Real.pi * (Real.pi - |u|) := by
        have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        calc 2 * (d / L) = 2 / Real.pi * (Real.pi * d / L) := by field_simp [hpi_ne]
          _ ≤ 2 / Real.pi * (Real.pi - |u|) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact le_trans h2 (le_trans h1 (le_abs_self _))
  linarith

/-- Auxiliary: state-level Duhamel bound `‖(fockEvol H₁ s - fockEvol H₂ s) ψ‖ ≤ s * ‖H₁ - H₂‖ * ‖ψ‖`. -/
private lemma norm_fockEvol_sub_state_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₁ H₂ : Matrix ι ι ℂ) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) {s : ℝ} (hs : 0 ≤ s)
    (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin (fockEvol H₁ s - fockEvol H₂ s) ψ‖ ≤ s * ‖H₁ - H₂‖ * ‖ψ‖ := by
  have h0_ev : fockEvol (0 : Matrix ι ι ℂ) s = 1 := by
    unfold fockEvol heat; simp
  have h : ‖Matrix.toEuclideanLin (fockEvol H₁ s - fockEvol H₂ s * fockEvol (0 : Matrix ι ι ℂ) s) ψ‖ ≤
      s * ‖H₁ - (H₂ + 0)‖ * ‖ψ‖ :=
    wavepacket_plateau_slice_bound H₁ H₂ 0 0 h₁ (by simp) (by simp) ψ hs (fun τ _ => by
      simp only [sub_zero, Matrix.one_mul, add_zero]
      rw [norm_toEuclideanLin_unitary (fockEvol_unitary_left H₂ h₂ τ)])
  simpa only [h0_ev, Matrix.mul_one, add_zero] using h

set_option maxHeartbeats 400000 in
/-- Auxiliary: single-step active plateau error bound for the unit-normalized Fejér wavepacket
    starting at any elapsed clock time `T_prev ≥ 0`. -/
private lemma active_plateau_step_bound
    {L W M : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (hL : 0 < L) (hW : 0 < W)
    (m₀ : Fin L) (hm_lo : W ≤ m₀.1 + 1) (hm_hi : m₀.1 + W ≤ L)
    (x₀ J T_prev t_j δ_min : ℝ) (hJ : 0 ≤ J) (hTprev : 0 ≤ T_prev) (htj : 0 ≤ t_j) (hδ : 0 < δ_min)
    (S : Fin M → Finset (Fin L)) (hdisj : ∀ a b : Fin M, a ≠ b → Disjoint (S a) (S b))
    (G : Fin M → Matrix D D ℂ) (hGherm : ∀ i : Fin M, (G i).IsHermitian)
    (H_bg : Matrix D D ℂ) (hBgHerm : H_bg.IsHermitian)
    (j : Fin M)
    (hsep : ∀ s ∈ Set.Icc (0 : ℝ) t_j, ∀ x : Fin L, x ∉ S j →
      δ_min ≤ ‖Complex.exp (I * ((2 * Real.pi * ((x.1 : ℝ) - x₀ - 2 * J * (T_prev + s)) / (L : ℝ) : ℝ) : ℂ)) - 1‖)
    (φ : EuclideanSpace ℂ D) (hφ : ‖φ‖ ≤ 1) :
    let H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ)
    let H_gate := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j + H_bg)
    let H_tot := H_clk + (∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)) +
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg
    let ψ_prev : EuclideanSpace ℂ (Fin L × D) :=
      Matrix.toEuclideanLin (fockEvol H_clk T_prev)
        (WithLp.toLp 2 (fun p : Fin L × D => fejerUnit L W m₀ x₀ p.1 * φ p.2))
    ‖Matrix.toEuclideanLin (fockEvol H_tot t_j - fockEvol (H_clk + H_gate) t_j) ψ_prev‖ ≤
      t_j * ‖H_tot - (H_clk + H_gate)‖ *
        (4 / ((W : ℝ) * δ_min ^ 2) +
          (J * (T_prev + t_j) / 3) * (|ringMomentum L m₀ - Real.pi / 2| + 2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3) := by
  intro H_clk H_gate H_tot ψ_prev
  set c_norm : ℝ := ‖fejerWavepacket L W m₀ x₀‖
  have hc_ge : 1 ≤ c_norm := fejerWavepacket_norm_ge_one hL hW m₀ x₀
  have hc_pos : 0 < c_norm := lt_of_lt_of_le zero_lt_one hc_ge
  have hU_dft := dftMatrix_unitary hL
  have hc_eq_mom : c_norm = ‖fejerMom L W m₀ x₀‖ := by
    dsimp only [c_norm, fejerWavepacket]
    exact norm_toEuclideanLin_unitary (by simpa [Matrix.conjTranspose_conjTranspose] using hU_dft.1) _
  -- Apply `theorem_seven_concrete_tensor_plateau_closure` shifted to `x₀' = x₀ + 2 * J * T_prev`
  -- Actually even simpler: use `duhamel_perturbation_bound_on_state` with the exact same `hclk_split`!
  -- Wait: `H_clk` commutes with `H_gate`, and `fockEvol H_clk s * ψ_prev = fockEvol H_clk (T_prev + s) (fejerUnit ⊗ φ)`!
  -- Let's scale the unnormalized vector `ψ_raw` by `c_norm⁻¹`:
  set ψ_raw_0 : EuclideanSpace ℂ (Fin L × D) :=
    WithLp.toLp 2 (fun p : Fin L × D => fejerWavepacket L W m₀ x₀ p.1 * φ p.2)
  have hscale : ψ_prev = ((c_norm⁻¹ : ℝ) : ℂ) • Matrix.toEuclideanLin (fockEvol H_clk T_prev) ψ_raw_0 := by
    dsimp only [ψ_prev]
    rw [← map_smul]
    congr 1
    ext ⟨x, d⟩
    simp [fejerUnit, c_norm, ψ_raw_0, mul_assoc]
  rw [hscale, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hc_pos))]
  -- Now bound `‖(fockEvol H_tot t_j - fockEvol (H_clk + H_gate) t_j) (fockEvol H_clk T_prev ψ_raw_0)‖`
  -- using `duhamel_state_bound`!
  have hHclk_herm : H_clk.IsHermitian := by
    show H_clkᴴ = H_clk
    have htb : (ringTightBinding L J).IsHermitian := by
      show (ringTightBinding L J)ᴴ = ringTightBinding L J
      simp only [ringTightBinding, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      have hdiag : Matrix.diagonal (star fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)) =
          Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)) := by
        ext a b; by_cases hab : a = b <;> simp [Matrix.diagonal, hab, Complex.star_def]
      rw [hdiag]
    simp only [H_clk, kron_conjTranspose, htb.eq, Matrix.conjTranspose_one]
  have hHgate_herm : H_gate.IsHermitian := by
    show H_gateᴴ = H_gate
    simp only [H_gate, kron_conjTranspose, Matrix.conjTranspose_one, ((hGherm j).add hBgHerm).eq]
  have hHbg_tot_herm : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg).IsHermitian := by
    show (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg)ᴴ = _
    simp only [kron_conjTranspose, Matrix.conjTranspose_one, hBgHerm.eq]
  have hHtot_herm : H_tot.IsHermitian := by
    show H_totᴴ = H_tot
    simp only [H_tot, Matrix.conjTranspose_add, hHclk_herm.eq, hHbg_tot_herm.eq, Matrix.conjTranspose_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : (plateauProj (S i))ᴴ = plateauProj (S i) := by
      ext a b; by_cases hab : a = b
      · subst hab; by_cases ha : a ∈ S i <;> simp [plateauProj, Matrix.conjTranspose_apply, ha]
      · simp [plateauProj, Matrix.conjTranspose_apply, hab, Ne.symm hab]
    simp only [kron_conjTranspose, hp, (hGherm i).eq]
  have hcomm_cg : H_clk * H_gate = H_gate * H_clk := by
    dsimp only [H_clk, H_gate]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one, Matrix.one_mul]
  set P_tot := Matrix.kroneckerMap (· * ·) (plateauProj (S j)) (1 : Matrix D D ℂ)
  have hloc : (H_tot - (H_clk + H_gate)) * P_tot = 0 := by
    have hP_sum : (∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)) * P_tot =
        Matrix.kroneckerMap (· * ·) (plateauProj (S j)) (G j) := by
      rw [Finset.sum_mul, Finset.sum_eq_single j]
      · simp only [P_tot, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        congr 1; ext a b
        by_cases hab : a = b
        · subst hab; by_cases ha : a ∈ S j <;> simp [plateauProj, ha]
        · simp [plateauProj, Matrix.mul_diagonal, hab]
      · intro i _ hij
        simp only [P_tot, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        have hzero : plateauProj (S i) * plateauProj (S j) = 0 := by
          ext a b
          simp only [plateauProj, Matrix.diagonal_mul_diagonal, Matrix.zero_apply]
          by_cases hab : a = b
          · subst hab
            by_cases hi : a ∈ S i
            · have hj : a ∉ S j := Finset.disjoint_left.mp (hdisj i j hij) hi
              simp [hj]
            · simp [hi]
          · simp [hab]
        rw [hzero]; ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have hbg_P : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg * P_tot =
        Matrix.kroneckerMap (· * ·) (plateauProj (S j)) H_bg := by
      simp only [P_tot, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hgate_P : H_gate * P_tot =
        Matrix.kroneckerMap (· * ·) (plateauProj (S j)) (G j) +
        Matrix.kroneckerMap (· * ·) (plateauProj (S j)) H_bg := by
      simp only [H_gate, P_tot, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
    have hsplit : H_tot - (H_clk + H_gate) =
        (∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg - H_gate := by
      dsimp only [H_tot]; abel
    rw [hsplit, Matrix.sub_mul, Matrix.add_mul, hP_sum, hbg_P, hgate_P, sub_self]
  set disp_rms_clk : ℝ := Real.sqrt (∑ m : Fin L,
    |ringMomentum L m - Real.pi / 2| ^ 6 * ‖fejerMom L W m₀ x₀ m‖ ^ 2)
  have hdisp_le : disp_rms_clk ≤
      (|ringMomentum L m₀ - Real.pi / 2| + 2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3 * c_norm := by
    rw [hc_eq_mom]
    exact fejer_disp_rms_bound hL m₀ x₀
  have hfock_clk : ∀ τ : ℝ, fockEvol H_clk τ =
      Matrix.kroneckerMap (· * ·) (fockEvol (ringTightBinding L J) τ) (1 : Matrix D D ℂ) := by
    intro τ
    have hU_tot : Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ) *
        (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ = 1 ∧
        (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ *
        Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ) = 1 := by
      constructor <;> simp only [kron_conjTranspose, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, hU_dft.1, hU_dft.2, Matrix.mul_one, Matrix.one_kronecker_one]
    have hHclk_diag : H_clk =
        (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ *
        Matrix.diagonal (fun p : Fin L × D => (tightBindingDisp J (ringMomentum L p.1) : ℂ)) *
        Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ) := by
      have hd : Matrix.diagonal (fun p : Fin L × D => (tightBindingDisp J (ringMomentum L p.1) : ℂ)) =
          Matrix.kroneckerMap (· * ·)
            (Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)))
            (1 : Matrix D D ℂ) := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩; by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
      rw [hd]; simp only [H_clk, ringTightBinding, kron_conjTranspose, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hHclk_diag]
    have h1 := fockEvol_unitary_conj (Matrix.kroneckerMap (· * ·) (dftMatrix L) (1 : Matrix D D ℂ))ᴴ
      (Matrix.diagonal (fun p : Fin L × D => (tightBindingDisp J (ringMomentum L p.1) : ℂ)))
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU_tot.2)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU_tot.1) τ
    simp only [Matrix.conjTranspose_conjTranspose] at h1
    rw [h1, fockEvol_diagonal]
    have h2 := fockEvol_unitary_conj (dftMatrix L)ᴴ
      (Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)))
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU_dft.2)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU_dft.1) τ
    simp only [Matrix.conjTranspose_conjTranspose] at h2
    rw [show ringTightBinding L J = (dftMatrix L)ᴴ *
        Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)) *
        dftMatrix L from rfl, h2, fockEvol_diagonal]
    have hd2 : Matrix.diagonal (fun p : Fin L × D =>
          Complex.exp (-I * ((τ * tightBindingDisp J (ringMomentum L p.1) : ℝ) : ℂ))) =
        Matrix.kroneckerMap (· * ·)
          (Matrix.diagonal (fun m : Fin L =>
            Complex.exp (-I * ((τ * tightBindingDisp J (ringMomentum L m) : ℝ) : ℂ))))
          (1 : Matrix D D ℂ) := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩; by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
    rw [hd2]
    simp only [kron_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hduhamel :
      ‖Matrix.toEuclideanLin (fockEvol H_tot t_j - fockEvol (H_clk + H_gate) t_j)
        (Matrix.toEuclideanLin (fockEvol H_clk T_prev) ψ_raw_0)‖ ≤
      t_j * ‖H_tot - (H_clk + H_gate)‖ *
        (4 / ((W : ℝ) * δ_min ^ 2) + (J * (T_prev + t_j) / 3) * disp_rms_clk) := by
    rw [fockEvol_add_commute H_clk H_gate hcomm_cg t_j]
    refine wavepacket_plateau_slice_bound H_tot H_clk H_gate P_tot hHtot_herm hcomm_cg hloc
      (Matrix.toEuclideanLin (fockEvol H_clk T_prev) ψ_raw_0) htj ?_
    intro s hs
    have hQ_eq : (1 : Matrix (Fin L × D) (Fin L × D) ℂ) - P_tot =
        Matrix.kroneckerMap (· * ·) (1 - plateauProj (S j)) (1 : Matrix D D ℂ) := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [P_tot, h1, h2]
    rw [hQ_eq]
    have hevol_comm :
        fockEvol (H_clk + H_gate) s * fockEvol H_clk T_prev =
        Matrix.kroneckerMap (· * ·) (fockEvol (ringTightBinding L J) (T_prev + s)) (fockEvol (G j + H_bg) s) := by
      rw [fockEvol_add_commute H_clk H_gate hcomm_cg s]
      have hg_k : fockEvol H_gate s =
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (fockEvol (G j + H_bg) s) :=
        kron_fockEvol_right (G j + H_bg) s
      rw [hg_k, hfock_clk s, hfock_clk T_prev, Matrix.mul_assoc,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, ← fockEvol_add_time, add_comm s T_prev]
    rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, hevol_comm,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    set τ : ℝ := T_prev + s
    have hτ_nn : 0 ≤ τ := add_nonneg hTprev hs.1
    have hτ_le : τ ≤ T_prev + t_j := add_le_add (le_refl T_prev) hs.2
    set φ_s : EuclideanSpace ℂ D := Matrix.toEuclideanLin (fockEvol (G j + H_bg) s) φ
    have hφs_norm : ‖φ_s‖ ≤ 1 := by
      dsimp only [φ_s]
      rw [norm_toEuclideanLin_unitary (fockEvol_unitary_left (G j + H_bg) ((hGherm j).add hBgHerm) s)]
      exact hφ
    have hvec_factor :
        Matrix.toEuclideanLin
          (Matrix.kroneckerMap (· * ·) ((1 - plateauProj (S j)) * fockEvol (ringTightBinding L J) τ)
            (fockEvol (G j + H_bg) s)) ψ_raw_0 =
        WithLp.toLp 2 (fun p : Fin L × D =>
          Matrix.toEuclideanLin ((1 - plateauProj (S j)) * fockEvol (ringTightBinding L J) τ)
            (fejerWavepacket L W m₀ x₀) p.1 * φ_s p.2) := by
      ext ⟨x, d⟩
      exact toEuclideanLin_kronecker_tensor _ _ (fejerWavepacket L W m₀ x₀) φ x d
    rw [hvec_factor, norm_kron_vec]
    have hclk_split :
        ‖Matrix.toEuclideanLin ((1 - plateauProj (S j)) * fockEvol (ringTightBinding L J) τ)
          (fejerWavepacket L W m₀ x₀)‖ ≤
        4 / ((W : ℝ) * δ_min ^ 2) + (J * (T_prev + t_j) / 3) * disp_rms_clk := by
      set A_lin := fockEvol (ringLinearized L J) τ
      set A_tb := fockEvol (ringTightBinding L J) τ
      have hdecomp :
          Matrix.toEuclideanLin ((1 - plateauProj (S j)) * A_tb) (fejerWavepacket L W m₀ x₀) =
          Matrix.toEuclideanLin ((1 - plateauProj (S j)) * A_lin) (fejerWavepacket L W m₀ x₀) +
          Matrix.toEuclideanLin ((1 - plateauProj (S j)) * (A_tb - A_lin)) (fejerWavepacket L W m₀ x₀) := by
        rw [← toEuclideanLin_add_mat, ← Matrix.mul_add, add_sub_cancel]
      rw [hdecomp]
      refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
      · exact fejer_tail_bound hL hW m₀ hm_lo hm_hi x₀ J τ δ_min hδ (S j) (hsep s hs)
      · rw [toEuclideanLin_mul_apply]
        have hPclk_norm : ‖(1 : Matrix (Fin L) (Fin L) ℂ) - plateauProj (S j)‖ ≤ 1 := by
          refine le_trans (schur_test_opNorm_le (1 - plateauProj (S j)) (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
          · intro a; rw [Finset.sum_eq_single a]
            · by_cases ha : a ∈ S j <;> simp [plateauProj, ha]
            · intro b _ hba; simp [plateauProj, Ne.symm hba]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b; rw [Finset.sum_eq_single b]
            · by_cases hb : b ∈ S j <;> simp [plateauProj, hb]
            · intro a _ hab; simp [plateauProj, hab]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hdisp_raw :
            ‖Matrix.toEuclideanLin (A_tb - A_lin) (fejerWavepacket L W m₀ x₀)‖ ≤
              (J * τ / 3) * disp_rms_clk := by
          have h := tight_binding_finite_dispersion_bound (dftMatrix L) hU_dft.1 hU_dft.2 (ringMomentum L) hJ hτ_nn (fejerWavepacket L W m₀ x₀)
          have hmom : Matrix.toEuclideanLin (dftMatrix L) (fejerWavepacket L W m₀ x₀) =
              fejerMom L W m₀ x₀ := by
            unfold fejerWavepacket
            rw [← toEuclideanLin_mul_apply, hU_dft.1, toEuclideanLin_one]
          rw [hmom] at h
          exact h
        set v_disp : EuclideanSpace ℂ (Fin L) :=
          Matrix.toEuclideanLin (A_tb - A_lin) (fejerWavepacket L W m₀ x₀)
        calc ‖Matrix.toEuclideanLin ((1 : Matrix (Fin L) (Fin L) ℂ) - plateauProj (S j)) v_disp‖
            ≤ ‖(1 : Matrix (Fin L) (Fin L) ℂ) - plateauProj (S j)‖ * ‖v_disp‖ :=
              Matrix.l2_opNorm_mulVec ((1 : Matrix (Fin L) (Fin L) ℂ) - plateauProj (S j)) v_disp
          _ ≤ 1 * ((J * τ / 3) * disp_rms_clk) :=
              mul_le_mul hPclk_norm hdisp_raw (norm_nonneg _) (by norm_num)
          _ = (J * τ / 3) * disp_rms_clk := one_mul _
          _ ≤ (J * (T_prev + t_j) / 3) * disp_rms_clk :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le hJ) (by norm_num))
                (Real.sqrt_nonneg _)
    calc ‖Matrix.toEuclideanLin ((1 - plateauProj (S j)) * fockEvol (ringTightBinding L J) τ)
            (fejerWavepacket L W m₀ x₀)‖ * ‖φ_s‖
        ≤ (4 / ((W : ℝ) * δ_min ^ 2) + (J * (T_prev + t_j) / 3) * disp_rms_clk) * 1 :=
          mul_le_mul hclk_split hφs_norm (norm_nonneg _)
            (add_nonneg (by positivity)
              (mul_nonneg (div_nonneg (mul_nonneg hJ (add_nonneg hTprev htj)) (by norm_num)) (Real.sqrt_nonneg _)))
      _ = 4 / ((W : ℝ) * δ_min ^ 2) + (J * (T_prev + t_j) / 3) * disp_rms_clk := mul_one _
  calc c_norm⁻¹ * ‖Matrix.toEuclideanLin (fockEvol H_tot t_j - fockEvol (H_clk + H_gate) t_j)
          (Matrix.toEuclideanLin (fockEvol H_clk T_prev) ψ_raw_0)‖
      ≤ c_norm⁻¹ * (t_j * ‖H_tot - (H_clk + H_gate)‖ *
          (4 / ((W : ℝ) * δ_min ^ 2) + (J * (T_prev + t_j) / 3) * disp_rms_clk)) :=
        mul_le_mul_of_nonneg_left hduhamel (inv_nonneg.mpr (le_of_lt hc_pos))
    _ = t_j * ‖H_tot - (H_clk + H_gate)‖ *
          (c_norm⁻¹ * (4 / ((W : ℝ) * δ_min ^ 2)) + (J * (T_prev + t_j) / 3) * (c_norm⁻¹ * disp_rms_clk)) := by
        ring
    _ ≤ t_j * ‖H_tot - (H_clk + H_gate)‖ *
          (4 / ((W : ℝ) * δ_min ^ 2) +
            (J * (T_prev + t_j) / 3) * (|ringMomentum L m₀ - Real.pi / 2| + 2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg htj (norm_nonneg _))
        refine add_le_add ?_ ?_
        · have hinv : c_norm⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc_ge
          calc c_norm⁻¹ * (4 / ((W : ℝ) * δ_min ^ 2))
              ≤ 1 * (4 / ((W : ℝ) * δ_min ^ 2)) :=
                mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = 4 / ((W : ℝ) * δ_min ^ 2) := one_mul _
        · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg hJ (add_nonneg hTprev htj)) (by norm_num))
          calc c_norm⁻¹ * disp_rms_clk
              ≤ c_norm⁻¹ * ((|ringMomentum L m₀ - Real.pi / 2| + 2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3 * c_norm) :=
                mul_le_mul_of_nonneg_left hdisp_le (inv_nonneg.mpr (le_of_lt hc_pos))
            _ = (|ringMomentum L m₀ - Real.pi / 2| + 2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3 * (c_norm⁻¹ * c_norm) := by
                ring
            _ = (|ringMomentum L m₀ - Real.pi / 2| + 2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3 := by
                rw [inv_mul_cancel₀ (ne_of_gt hc_pos), mul_one]

/-- Rank-1 clock projector `|ψ_clk⟩⟨ψ_clk|` on `Fin L`. -/
def clockProj {L : ℕ} (ψ_clk : EuclideanSpace ℂ (Fin L)) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun x y => ψ_clk x * starRingEnd ℂ (ψ_clk y)

/-- **Exact Trace-to-State-Expectation Identity for the `β = 0` Infinite-Temperature Correlator:**
    For any `M_op : Matrix (Fin L × D) (Fin L × D) ℂ`, `X_imp : Matrix D D ℂ`, and
    `ψ_clk : EuclideanSpace ℂ (Fin L)`:
    `Tr(M_op * (|ψ_clk⟩⟨ψ_clk| ⊗ X_imp)) = ∑ d : D, ⟨ψ_clk ⊗ e_d | M_op * (1_L ⊗ X_imp) | ψ_clk ⊗ e_d⟩`. -/
lemma trace_mul_clockProj_kronecker {L : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (M_op : Matrix (Fin L × D) (Fin L × D) ℂ) (ψ_clk : EuclideanSpace ℂ (Fin L))
    (X_imp : Matrix D D ℂ) :
    (M_op * Matrix.kroneckerMap (· * ·) (clockProj ψ_clk) X_imp).trace =
      ∑ d : D,
        let ψ_d : EuclideanSpace ℂ (Fin L × D) :=
          WithLp.toLp 2 (fun p : Fin L × D => ψ_clk p.1 * fockBasisVec d p.2)
        @inner ℂ _ _ ψ_d
          (Matrix.toEuclideanLin (M_op * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp) ψ_d) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  symm
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single d]
  · refine Finset.sum_congr rfl fun x _ => ?_
    symm
    have hfd : fockBasisVec d d = 1 := by simp [fockBasisVec]
    have hrhs :
        @inner ℂ _ _ (ψ_clk x * fockBasisVec d d)
          (Matrix.toEuclideanLin (M_op * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp)
            (WithLp.toLp 2 (fun p : Fin L × D => ψ_clk p.1 * fockBasisVec d p.2)) (x, d)) =
        (∑ x' : Fin L, ∑ d' : D,
          (M_op * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp) (x, d) (x', d') *
            (ψ_clk x' * fockBasisVec d d')) *
        starRingEnd ℂ (ψ_clk x * fockBasisVec d d) := by
      rw [RCLike.inner_apply]; congr 1
      change ((M_op * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp) *ᵥ
        (fun p : Fin L × D => ψ_clk p.1 * fockBasisVec d p.2)) (x, d) = _
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hrhs, hfd, mul_one, Finset.sum_mul]
    simp only [Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun x' _ => ?_
    symm
    rw [Finset.sum_eq_single d]
    · rw [hfd, mul_one, Matrix.mul_apply, Fintype.sum_prod_type]
      have hinner :
          (∑ x'' : Fin L, ∑ d'' : D,
            M_op (x, d) (x'', d'') * (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp (x'', d'') (x', d))) =
          ∑ d'' : D, M_op (x, d) (x', d'') * X_imp d'' d := by
        rw [Finset.sum_eq_single x']
        · refine Finset.sum_congr rfl fun d'' _ => by simp [Matrix.kroneckerMap_apply]
        · intro x'' _ hx''; refine Finset.sum_eq_zero fun d'' _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hx'']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d' _ => ?_
      simp only [clockProj, Matrix.of_apply]
      ring
    · intro d' _ hd'; simp [fockBasisVec, hd']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro d' _ hd'
    refine Finset.sum_eq_zero fun x _ => ?_
    have hfd : fockBasisVec d d' = 0 := by simp [fockBasisVec, hd']
    change _ * starRingEnd ℂ (ψ_clk x * fockBasisVec d d') = 0
    rw [hfd, mul_zero, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 600000 in
/-- **Theorem 7 — Complete Explicit Parameter Construction & `β = 0` Infinite-Temperature
    Trace Correlator Closure (Zero `hdisj`, Zero `hsep`, Zero `hparam_W`, Zero `hparam_L`):**
    Given ANY `M`-gate sequence of Hermitian generators `G : Fin M → Matrix D D ℂ` with
    durations `t : Fin M → ℝ` (`ht : ∀ j, 0 ≤ t j`), ANY unit-norm impurity observable
    `X_imp : Matrix D D ℂ` (`‖X_imp‖ ≤ 1`), and ANY target precision `ε > 0`, there exist
    explicit ring size `L > 0`, Fejér wavepacket width `W > 0`, momentum center `m₀ : Fin L`
    (`ringMomentum L m₀ = π / 2`), hopping strength `J > 0`, initial position `x₀ : ℝ`,
    total time `T ≥ 0`, and pairwise-disjoint plateaus `S : Fin M → Finset (Fin L)` such that
    the infinite-temperature (`β = 0`) normalized trace correlator
    `C_{AB}(T) = (L * |D|)⁻¹ * Tr(e^{i H_tot T} (1_L ⊗ X_imp) e^{-i H_tot T} (|ψ_clk⟩⟨ψ_clk| ⊗ X_imp))`
    approximates `L⁻¹ * |D|⁻¹ * Tr(U_circᴴ X_imp U_circ X_imp)` to additive error `≤ ε / L`
    (hence `L * C_{AB}(T)` approximates `|D|⁻¹ * Tr(U_circᴴ X_imp U_circ X_imp)` to error `≤ ε`). -/
theorem theorem_seven_explicit_beta_zero_correlator_with_bg
    {M : ℕ} {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (G : Fin M → Matrix D D ℂ) (hGherm : ∀ j : Fin M, (G j).IsHermitian)
    (H_bg : Matrix D D ℂ) (hBgHerm : H_bg.IsHermitian)
    (t : Fin M → ℝ) (ht : ∀ j : Fin M, 0 ≤ t j)
    (X_imp Y_imp : Matrix D D ℂ) (hX : ‖X_imp‖ ≤ 1) (hY : ‖Y_imp‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    let T_gates : ℝ := ∑ j : Fin M, t j
    let G_sum : ℝ := (∑ j : Fin M, ‖G j‖) + ‖H_bg‖
    let C_L : ℕ := Nat.ceil (2 * T_gates + 3 * (M : ℝ) + 4) + 1
    let B_G : ℝ := 2 * G_sum + 1
    let C_err : ℝ := (M : ℝ) * 2 * G_sum +
      T_gates * B_G * (4 * (C_L : ℝ) ^ 2 + ((T_gates + 2 * (M : ℝ)) / 3) * (Real.pi / (2 * (C_L : ℝ))) ^ 3) + 1
    let k : ℕ := max 2 (Nat.ceil (4 * C_err / ε) + 1)
    ∃ (L W : ℕ) (hL : 0 < L) (hW : 0 < W) (m₀ : Fin L) (J x₀ T : ℝ)
      (S : Fin M → Finset (Fin L)),
      0 < J ∧ 0 ≤ T ∧ (∀ i j : Fin M, i ≠ j → Disjoint (S i) (S j)) ∧
      L = 4 * C_L * k ^ 8 ∧ W = k ^ 5 ∧ J = (k : ℝ) ^ 8 ∧ T ≤ T_gates + (M : ℝ) ∧
      let H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ)
      let H_tot := H_clk + (∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg
      let ψ_clk := fejerUnit L W m₀ x₀
      let A_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp
      let B_tot := Matrix.kroneckerMap (· * ·) (clockProj ψ_clk) Y_imp
      let U_circ := gateProd M (fun j => fockEvol (G j + H_bg) (t j))
      let C_AB := (((L * Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ *
        ((fockEvol H_tot T)ᴴ * A_tot * fockEvol H_tot T * B_tot).trace
      ‖((L : ℝ) : ℂ) * C_AB -
        (((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * Y_imp).trace‖ ≤ ε := by
  set T_gates : ℝ := ∑ j : Fin M, t j
  have hTg_nn : 0 ≤ T_gates := Finset.sum_nonneg fun j _ => ht j
  set G_sum : ℝ := (∑ j : Fin M, ‖G j‖) + ‖H_bg‖
  have hGsum_nn : 0 ≤ G_sum := add_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _) (norm_nonneg _)
  set C_L : ℕ := Nat.ceil (2 * T_gates + 3 * (M : ℝ) + 4) + 1
  have hCL_pos : 0 < C_L := Nat.succ_pos _
  have hCL_ge : 2 * T_gates + 3 * (M : ℝ) + 4 ≤ (C_L : ℝ) := by
    have h1 := Nat.le_ceil (2 * T_gates + 3 * (M : ℝ) + 4)
    have h2 : (Nat.ceil (2 * T_gates + 3 * (M : ℝ) + 4) : ℝ) ≤ (C_L : ℝ) := by
      dsimp only [C_L]; push_cast; linarith
    linarith
  -- Total constant prefactor `C_err` such that total state error for scaling `k ≥ 2` is `≤ C_err / k`.
  set B_G : ℝ := 2 * G_sum + 1
  have hBG_pos : 0 < B_G := by positivity
  set C_err : ℝ :=
    (M : ℝ) * 2 * G_sum +
    T_gates * B_G * (4 * (C_L : ℝ) ^ 2 + ((T_gates + 2 * (M : ℝ)) / 3) * (Real.pi / (2 * (C_L : ℝ))) ^ 3) + 1
  have hCerr_pos : 0 < C_err := by positivity
  set k : ℕ := max 2 (Nat.ceil (4 * C_err / ε) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_pos : 0 < k := by omega
  have hk_ge_err : 4 * C_err / ε ≤ (k : ℝ) := by
    have h1 : Nat.ceil (4 * C_err / ε) + 1 ≤ k := le_max_right _ _
    have h2 := Nat.le_ceil (4 * C_err / ε)
    have h3 : (Nat.ceil (4 * C_err / ε) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_ge2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  set L : ℕ := 4 * C_L * k ^ 8
  set W : ℕ := k ^ 5
  have hL : 0 < L := by positivity
  have hW : 0 < W := by positivity
  set m₀ : Fin L := ⟨C_L * k ^ 8, by
    dsimp only [L]
    calc C_L * k ^ 8 = 1 * (C_L * k ^ 8) := (one_mul _).symm
      _ < 4 * (C_L * k ^ 8) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hCL_pos (pow_pos hk_pos 8))
      _ = 4 * C_L * k ^ 8 := (Nat.mul_assoc _ _ _).symm⟩
  have hm_lo : W ≤ m₀.1 + 1 := by
    have hpow : k ^ 5 ≤ k ^ 8 := Nat.pow_le_pow_right hk_pos (by omega)
    have h1 : k ^ 8 ≤ C_L * k ^ 8 := Nat.le_mul_of_pos_left _ hCL_pos
    dsimp only [W, m₀]; omega
  have hm_hi : m₀.1 + W ≤ L := by
    have hpow : k ^ 5 ≤ k ^ 8 := Nat.pow_le_pow_right hk_pos (by omega)
    have h1 : k ^ 8 ≤ C_L * k ^ 8 := Nat.le_mul_of_pos_left _ hCL_pos
    calc m₀.1 + W = C_L * k ^ 8 + k ^ 5 := rfl
      _ ≤ C_L * k ^ 8 + C_L * k ^ 8 := Nat.add_le_add_left (le_trans hpow h1) _
      _ ≤ 4 * (C_L * k ^ 8) := by omega
      _ = L := by dsimp only [L]; ring
  have hmom_exact : ringMomentum L m₀ = Real.pi / 2 := by
    unfold ringMomentum
    dsimp only [L, m₀]
    have hne : ((C_L : ℝ) * (k : ℝ) ^ 8) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring
  set J : ℝ := (k : ℝ) ^ 8
  have hJ_pos : 0 < J := by positivity
  set d_gap : ℝ := (k : ℝ) ^ 6
  have hd_pos : 0 < d_gap := by positivity
  set t_gap : ℝ := (2 * d_gap + 1) / (2 * J)
  have htgap_pos : 0 < t_gap := by positivity
  have htgap_le : t_gap ≤ 2 / (k : ℝ) ^ 2 := by
    dsimp only [t_gap, d_gap, J]
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have hk8 : (0 : ℝ) < 2 * (k : ℝ) ^ 8 := by positivity
    rw [div_le_div_iff₀ hk8 (by positivity)]
    nlinarith [pow_pos hk_real_pos 6]
  set x₀ : ℝ := d_gap + 1
  -- Cumulative start time of gate `j` (after `j` gaps and `j` prior gates)
  let T_start : Fin M → ℝ := fun j =>
    (∑ i : Fin j.1, t ⟨i.1, Nat.lt_trans i.2 j.2⟩) + (j.1 : ℝ) * t_gap
  have hTstart_nn : ∀ j : Fin M, 0 ≤ T_start j := fun j =>
    add_nonneg (Finset.sum_nonneg fun i _ => ht _) (mul_nonneg (Nat.cast_nonneg _) (le_of_lt htgap_pos))
  set T : ℝ := T_gates + (M : ℝ) * t_gap
  have hT_nn : 0 ≤ T := add_nonneg hTg_nn (mul_nonneg (Nat.cast_nonneg _) (le_of_lt htgap_pos))
  let S : Fin M → Finset (Fin L) := fun j =>
    Finset.univ.filter (fun x : Fin L =>
      x₀ + 2 * J * T_start j - d_gap ≤ (x.1 : ℝ) ∧
      (x.1 : ℝ) ≤ x₀ + 2 * J * (T_start j + t j) + d_gap)
  have hTstart_mono : ∀ i j : Fin M, i.1 < j.1 →
      T_start i + t i + t_gap ≤ T_start j := by
    intro i j hij
    dsimp only [T_start]
    have hsum_le : (∑ a : Fin i.1, t ⟨a.1, Nat.lt_trans a.2 i.2⟩) + t i ≤
        ∑ a : Fin j.1, t ⟨a.1, Nat.lt_trans a.2 j.2⟩ := by
      have hsub : (Finset.univ.filter (fun a : Fin j.1 => a.1 ≤ i.1)) ⊆ Finset.univ :=
        Finset.filter_subset _ _
      have h1 : ∑ a ∈ Finset.univ.filter (fun a : Fin j.1 => a.1 ≤ i.1), t ⟨a.1, Nat.lt_trans a.2 j.2⟩ ≤
          ∑ a : Fin j.1, t ⟨a.1, Nat.lt_trans a.2 j.2⟩ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => ht _
      have hsplit : ∑ a ∈ Finset.univ.filter (fun a : Fin j.1 => a.1 ≤ i.1), t ⟨a.1, Nat.lt_trans a.2 j.2⟩ =
          (∑ a : Fin i.1, t ⟨a.1, Nat.lt_trans a.2 i.2⟩) + t i := by
        have hmem : (⟨i.1, hij⟩ : Fin j.1) ∈ Finset.univ.filter (fun a : Fin j.1 => a.1 ≤ i.1) := by simp
        rw [← Finset.add_sum_erase _ _ hmem, add_comm]
        congr 1
        symm
        refine Finset.sum_bij (fun a _ => ⟨a.1, Nat.lt_trans a.2 hij⟩) ?_ ?_ ?_ ?_
        · intro a _
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => Nat.ne_of_lt a.2 (congrArg Fin.val h), Nat.le_of_lt a.2⟩
        · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
        · intro b hb
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hlt : b.1 < i.1 := Nat.lt_of_le_of_ne hb.2 (fun h => hb.1 (Fin.ext h))
          exact ⟨⟨b.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      linarith
    have hidx : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij
    nlinarith
  have hdisj : ∀ i j : Fin M, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    have h2Jtg : 2 * J * t_gap = 2 * d_gap + 1 := by
      dsimp only [t_gap]
      field_simp [ne_of_gt hJ_pos]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hm := hTstart_mono i j hlt
      have : 2 * J * (T_start i + t i) + (2 * d_gap + 1) ≤ 2 * J * T_start j := by
        nlinarith [h2Jtg]
      linarith
    · have hm := hTstart_mono j i hgt
      have : 2 * J * (T_start j + t j) + (2 * d_gap + 1) ≤ 2 * J * T_start i := by
        nlinarith [h2Jtg]
      linarith
  have hT_le : T ≤ T_gates + (M : ℝ) := by
    have ht1 : t_gap ≤ 1 := by
      have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hdiv : 2 / (k : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    dsimp only [T]; nlinarith
  refine ⟨L, W, hL, hW, m₀, J, x₀, T, S, hJ_pos, hT_nn, hdisj, rfl, rfl, rfl, hT_le, ?_⟩
  intro H_clk H_tot ψ_clk A_tot B_tot U_circ C_AB
  -- Phase separation `δ_min = 4 * d_gap / L = 1 / (C_L * k^2)`
  set δ_min : ℝ := 4 * (d_gap / (L : ℝ))
  have hδ_pos : 0 < δ_min := by positivity
  have hδ_eq : δ_min = 1 / ((C_L : ℝ) * (k : ℝ) ^ 2) := by
    dsimp only [δ_min, d_gap, L]
    have hne : (C_L : ℝ) * (k : ℝ) ^ 8 ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  have hTstart_end_le : ∀ j : Fin M, T_start j + t j ≤ T := by
    intro j
    dsimp only [T_start, T, T_gates]
    have hsub : (Finset.univ.filter (fun a : Fin M => a.1 ≤ j.1)) ⊆ Finset.univ := Finset.filter_subset _ _
    have h1 : ∑ a ∈ Finset.univ.filter (fun a : Fin M => a.1 ≤ j.1), t a ≤ ∑ a : Fin M, t a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => ht a
    have hsplit : ∑ a ∈ Finset.univ.filter (fun a : Fin M => a.1 ≤ j.1), t a =
        (∑ a : Fin j.1, t ⟨a.1, Nat.lt_trans a.2 j.2⟩) + t j := by
      have hmem : j ∈ Finset.univ.filter (fun a : Fin M => a.1 ≤ j.1) := by simp
      rw [← Finset.add_sum_erase _ _ hmem, add_comm]
      congr 1
      symm
      refine Finset.sum_bij (fun a _ => ⟨a.1, Nat.lt_trans a.2 j.2⟩) ?_ ?_ ?_ ?_
      · intro a _
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => Nat.ne_of_lt a.2 (congrArg Fin.val h), Nat.le_of_lt a.2⟩
      · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
      · intro b hb
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hlt : b.1 < j.1 := Nat.lt_of_le_of_ne hb.2 (fun h => hb.1 (Fin.ext h))
        exact ⟨⟨b.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    have hjM : (j.1 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_of_lt j.2)
    nlinarith
  have htraj_ub : x₀ + 2 * J * T + d_gap ≤ (L : ℝ) / 2 := by
    have h2Jtg : 2 * J * t_gap = 2 * d_gap + 1 := by
      dsimp only [t_gap]; field_simp [ne_of_gt hJ_pos]
    have h1 : x₀ + 2 * J * T + d_gap = 2 * J * T_gates + (M : ℝ) * (2 * d_gap + 1) + 2 * d_gap + 1 := by
      dsimp only [x₀, T]
      calc d_gap + 1 + 2 * J * (T_gates + (M : ℝ) * t_gap) + d_gap
          = 2 * J * T_gates + (M : ℝ) * (2 * J * t_gap) + 2 * d_gap + 1 := by ring
        _ = 2 * J * T_gates + (M : ℝ) * (2 * d_gap + 1) + 2 * d_gap + 1 := by rw [h2Jtg]
    rw [h1]
    have hd_le_J : d_gap ≤ J := by
      dsimp only [d_gap, J]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have h1_le_J : (1 : ℝ) ≤ J := one_le_pow₀ (by linarith)
    have hL_half : (L : ℝ) / 2 = 2 * (C_L : ℝ) * J := by
      dsimp only [L, J]; push_cast; ring
    rw [hL_half]
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsep : ∀ j : Fin M, ∀ s ∈ Set.Icc (0 : ℝ) (t j), ∀ x : Fin L, x ∉ S j →
      δ_min ≤ ‖Complex.exp (I * ((2 * Real.pi * ((x.1 : ℝ) - x₀ - 2 * J * (T_start j + s)) / (L : ℝ) : ℝ) : ℂ)) - 1‖ := by
    intro j s hs x hx
    set xc : ℝ := x₀ + 2 * J * (T_start j + s)
    have hxc_lo : d_gap ≤ xc := by
      dsimp only [xc, x₀]
      have : 0 ≤ 2 * J * (T_start j + s) := mul_nonneg (by positivity) (add_nonneg (hTstart_nn j) hs.1)
      linarith
    have hxc_hi : xc + d_gap ≤ (L : ℝ) / 2 := by
      have hts : T_start j + s ≤ T := le_trans (add_le_add (le_refl (T_start j)) hs.2) (hTstart_end_le j)
      have : xc + d_gap ≤ x₀ + 2 * J * T + d_gap := by
        dsimp only [xc]; nlinarith
      linarith
    have hx_out : (x.1 : ℝ) < x₀ + 2 * J * T_start j - d_gap ∨
        x₀ + 2 * J * (T_start j + t j) + d_gap < (x.1 : ℝ) := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hx
      exact hx
    have hdist_lo : d_gap ≤ |(x.1 : ℝ) - xc| := by
      rcases hx_out with hlt | hgt
      · have h1 : 2 * J * T_start j ≤ 2 * J * (T_start j + s) :=
          mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by positivity)
        have : xc - (x.1 : ℝ) ≥ d_gap := by dsimp only [xc]; linarith
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : 2 * J * (T_start j + s) ≤ 2 * J * (T_start j + t j) :=
          mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
        have : (x.1 : ℝ) - xc ≥ d_gap := by dsimp only [xc]; linarith
        rw [abs_of_pos (by linarith)]; linarith
    have hdist_hi : |(x.1 : ℝ) - xc| ≤ (L : ℝ) - d_gap := by
      have hx_nn : (0 : ℝ) ≤ (x.1 : ℝ) := Nat.cast_nonneg _
      have hx_lt : (x.1 : ℝ) < (L : ℝ) := Nat.cast_lt.mpr x.2
      rw [abs_le]
      constructor <;> linarith
    have hrew : (x.1 : ℝ) - x₀ - 2 * J * (T_start j + s) = (x.1 : ℝ) - xc := by
      dsimp only [xc]; ring
    rw [hrew]
    exact norm_exp_sub_one_ge_of_dist (Nat.cast_pos.mpr hL) (le_of_lt hd_pos) hdist_lo hdist_hi
  -- Norm bounds on `H_tot - H_clk` and `H_tot - (H_clk + H_gate j)`
  have hsum_norm : ‖∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)‖ ≤ ∑ i : Fin M, ‖G i‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    calc ‖Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)‖
        ≤ ‖plateauProj (S i)‖ * ‖G i‖ := norm_kroneckerMap_le _ _
      _ ≤ 1 * ‖G i‖ := mul_le_mul_of_nonneg_right (by
            refine le_trans (schur_test_opNorm_le (plateauProj (S i)) (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
            · intro a; rw [Finset.sum_eq_single a]
              · by_cases ha : a ∈ S i <;> simp [plateauProj, ha]
              · intro b _ hba; simp [plateauProj, Ne.symm hba]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b; rw [Finset.sum_eq_single b]
              · by_cases hb : b ∈ S i <;> simp [plateauProj, hb]
              · intro a _ hab; simp [plateauProj, hab]
              · intro h; exact absurd (Finset.mem_univ _) h) (norm_nonneg _)
      _ = ‖G i‖ := one_mul _
  have hV_gap_norm : ‖H_tot - H_clk‖ ≤ G_sum := by
    have hsub : H_tot - H_clk =
        (∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg := by
      dsimp only [H_tot]; abel
    have hbg_n : ‖Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg‖ ≤ ‖H_bg‖ := by
      calc ‖Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg‖
          ≤ ‖(1 : Matrix (Fin L) (Fin L) ℂ)‖ * ‖H_bg‖ := norm_kroneckerMap_le _ _
        _ ≤ 1 * ‖H_bg‖ := mul_le_mul_of_nonneg_right (norm_unitary_le_one 1 (by simp)) (norm_nonneg _)
        _ = ‖H_bg‖ := one_mul _
    rw [hsub]
    exact le_trans (norm_add_le _ _) (add_le_add hsum_norm hbg_n)
  have hV_gate_norm : ∀ j : Fin M,
      ‖H_tot - (H_clk + Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j + H_bg))‖ ≤ B_G := by
    intro j
    have hkron_add : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j + H_bg) =
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg := by
      ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
    have hsub : H_tot - (H_clk + Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j + H_bg)) =
        (∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)) -
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j) := by
      rw [hkron_add]; dsimp only [H_tot]; abel
    rw [hsub]
    have hGj_le : ‖G j‖ ≤ ∑ i : Fin M, ‖G i‖ :=
      Finset.single_le_sum (f := fun i : Fin M => ‖G i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h1G : ‖Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j)‖ ≤ ‖G j‖ := by
      calc ‖Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j)‖
          ≤ ‖(1 : Matrix (Fin L) (Fin L) ℂ)‖ * ‖G j‖ := norm_kroneckerMap_le _ _
        _ ≤ 1 * ‖G j‖ := mul_le_mul_of_nonneg_right (norm_unitary_le_one 1 (by simp)) (norm_nonneg _)
        _ = ‖G j‖ := one_mul _
    calc ‖(∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)) -
            Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j)‖
        ≤ ‖∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)‖ +
          ‖Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j)‖ :=
          norm_sub_le _ _
      _ ≤ (∑ i : Fin M, ‖G i‖) + ‖G j‖ := add_le_add hsum_norm h1G
      _ ≤ B_G := by
          have hnn : 0 ≤ ‖H_bg‖ := norm_nonneg _
          dsimp only [B_G, G_sum]; linarith
  have hHclk_herm : H_clk.IsHermitian := by
    show H_clkᴴ = H_clk
    have htb : (ringTightBinding L J).IsHermitian := by
      show (ringTightBinding L J)ᴴ = ringTightBinding L J
      simp only [ringTightBinding, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      have hdiag : Matrix.diagonal (star fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)) =
          Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ)) := by
        ext a b; by_cases hab : a = b <;> simp [Matrix.diagonal, hab, Complex.star_def]
      rw [hdiag]
    simp only [H_clk, kron_conjTranspose, htb.eq, Matrix.conjTranspose_one]
  have hHbg_tot_herm : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg).IsHermitian := by
    show (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) H_bg)ᴴ = _
    simp only [kron_conjTranspose, Matrix.conjTranspose_one, hBgHerm.eq]
  have hHtot_herm : H_tot.IsHermitian := by
    show H_totᴴ = H_tot
    simp only [H_tot, Matrix.conjTranspose_add, hHclk_herm.eq, hHbg_tot_herm.eq, Matrix.conjTranspose_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : (plateauProj (S i))ᴴ = plateauProj (S i) := by
      ext a b; by_cases hab : a = b
      · subst hab; by_cases ha : a ∈ S i <;> simp [plateauProj, Matrix.conjTranspose_apply, ha]
      · simp [plateauProj, Matrix.conjTranspose_apply, hab, Ne.symm hab]
    simp only [kron_conjTranspose, hp, (hGherm i).eq]
  -- Core state-level evolution bound on `ψ_clk ⊗ φ` for any `‖φ‖ ≤ 1`:
  -- We telescope `m` steps (`0 ≤ m ≤ M`): each step `j` consists of active gate `t j` + gap `t_gap`.
  have hstep_ind : ∀ (m : ℕ) (hm : m ≤ M) (φ : EuclideanSpace ℂ D), ‖φ‖ ≤ 1 →
      let T_m : ℝ := (∑ i : Fin m, t ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) + (m : ℝ) * t_gap
      let U_m := gateProd m (fun i : Fin m => fockEvol (G ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ + H_bg) (t ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩))
      let ψ₀ : EuclideanSpace ℂ (Fin L × D) :=
        WithLp.toLp 2 (fun p : Fin L × D => ψ_clk p.1 * φ p.2)
      ‖Matrix.toEuclideanLin
          (fockEvol H_tot T_m - fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m)
          ψ₀‖ ≤
        (m : ℝ) * (t_gap * G_sum) +
        (∑ i : Fin m, t ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) * B_G *
          (4 / ((W : ℝ) * δ_min ^ 2) + (J * T / 3) * (2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3) := by
    intro m
    induction m with
    | zero =>
      intro _ φ _
      simp [gateProd, fockEvol_zero, Matrix.one_kronecker_one]
    | succ m ih =>
      intro hm φ hφ
      have hm' : m ≤ M := Nat.le_of_succ_le hm
      let j : Fin M := ⟨m, hm⟩
      set T_m : ℝ := (∑ i : Fin m, t ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩) + (m : ℝ) * t_gap
      set U_m := gateProd m (fun i : Fin m => fockEvol (G ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩ + H_bg) (t ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩))
      set ψ₀ : EuclideanSpace ℂ (Fin L × D) :=
        WithLp.toLp 2 (fun p : Fin L × D => ψ_clk p.1 * φ p.2)
      have hTm_eq : T_m = T_start j := rfl
      have hTm_nn : 0 ≤ T_m := hTstart_nn j
      set T_succ : ℝ := (∑ i : Fin (m + 1), t ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) + ((m + 1 : ℕ) : ℝ) * t_gap
      have hTsucc_eq : T_succ = (T_m + t j) + t_gap := by
        dsimp only [T_succ, T_m, j]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        push_cast; ring
      set U_succ := gateProd (m + 1) (fun i : Fin (m + 1) => fockEvol (G ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ + H_bg) (t ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩))
      have hUsucc_eq : U_succ = fockEvol (G j + H_bg) (t j) * U_m := rfl
      set H_gate_j := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (G j + H_bg)
      have hcomm_j : H_clk * H_gate_j = H_gate_j * H_clk := by
        dsimp only [H_clk, H_gate_j]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_one, Matrix.one_mul]
      have hUm_unit : U_mᴴ * U_m = 1 := by
        have hunit : ∀ (r : ℕ) (V : Fin r → Matrix D D ℂ),
            (∀ a, (V a)ᴴ * V a = 1) → (gateProd r V)ᴴ * gateProd r V = 1 := by
          intro r V hV
          induction r with
          | zero => simp [gateProd]
          | succ r ihr =>
            change (V (Fin.last r) * gateProd r (fun k => V k.castSucc))ᴴ *
              (V (Fin.last r) * gateProd r (fun k => V k.castSucc)) = 1
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V (Fin.last r))ᴴ,
                hV (Fin.last r), Matrix.one_mul]
            exact ihr (fun k => V k.castSucc) (fun k => hV k.castSucc)
        exact hunit m _ (fun i => fockEvol_unitary_left _ ((hGherm _).add hBgHerm) _)
      set φ_m : EuclideanSpace ℂ D := Matrix.toEuclideanLin U_m φ
      have hφm_norm : ‖φ_m‖ ≤ 1 := by
        dsimp only [φ_m]
        rw [norm_toEuclideanLin_unitary hUm_unit]
        exact hφ
      have hψm_eq :
          Matrix.toEuclideanLin (fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m) ψ₀ =
          Matrix.toEuclideanLin (fockEvol H_clk T_m)
            (WithLp.toLp 2 (fun p : Fin L × D => ψ_clk p.1 * φ_m p.2)) := by
        rw [toEuclideanLin_mul_apply]
        congr 1
        ext ⟨x, d⟩
        have h := toEuclideanLin_kronecker_tensor (1 : Matrix (Fin L) (Fin L) ℂ) U_m ψ_clk φ x d
        simpa [toEuclideanLin_one, φ_m] using h
      -- Split `fockEvol H_tot T_succ - fockEvol H_clk T_succ * (1 ⊗ U_succ)` into 3 terms:
      -- (1) Gap step `t_gap`: `(fockEvol H_tot t_gap - fockEvol H_clk t_gap) * fockEvol H_tot (T_m + t j)`
      -- (2) Active gate step `t j`: `fockEvol H_clk t_gap * (fockEvol H_tot (t j) - fockEvol (H_clk + H_gate_j) (t j)) * (fockEvol H_clk T_m * (1 ⊗ U_m))`
      -- (3) Prior error propagated by `fockEvol H_tot (t_gap + t j)`:
      have hdecomp :
          fockEvol H_tot T_succ - fockEvol H_clk T_succ * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_succ =
          (fockEvol H_tot t_gap - fockEvol H_clk t_gap) *
            (fockEvol (H_clk + H_gate_j) (t j) * (fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m)) +
          fockEvol H_tot t_gap *
            ((fockEvol H_tot (t j) - fockEvol (H_clk + H_gate_j) (t j)) *
              (fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m)) +
          fockEvol H_tot (t_gap + t j) *
            (fockEvol H_tot T_m - fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m) := by
        have htot_split : fockEvol H_tot T_succ = fockEvol H_tot t_gap * (fockEvol H_tot (t j) * fockEvol H_tot T_m) := by
          rw [hTsucc_eq, add_comm (T_m + t j) t_gap, fockEvol_add_time, add_comm T_m (t j), fockEvol_add_time]
        have htot_2 : fockEvol H_tot (t_gap + t j) = fockEvol H_tot t_gap * fockEvol H_tot (t j) :=
          fockEvol_add_time H_tot t_gap (t j)
        have hclk_split :
            fockEvol H_clk T_succ * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_succ =
            fockEvol H_clk t_gap *
              (fockEvol (H_clk + H_gate_j) (t j) *
                (fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m)) := by
          rw [hTsucc_eq, add_comm (T_m + t j) t_gap, fockEvol_add_time, add_comm T_m (t j), fockEvol_add_time,
              fockEvol_add_commute H_clk H_gate_j hcomm_j (t j)]
          have hGj_evol : fockEvol H_gate_j (t j) =
              Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (fockEvol (G j + H_bg) (t j)) :=
            kron_fockEvol_right (G j + H_bg) (t j)
          have hcomm_ck : fockEvol H_gate_j (t j) * fockEvol H_clk T_m =
              fockEvol H_clk T_m * fockEvol H_gate_j (t j) := by
            have hcomm_gen : (-I * (t j : ℂ)) • H_gate_j * ((-I * (T_m : ℂ)) • H_clk) =
                (-I * (T_m : ℂ)) • H_clk * ((-I * (t j : ℂ)) • H_gate_j) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
                  hcomm_j.symm, smul_comm]
            unfold fockEvol heat
            have h1 : (I * (t j : ℂ)) • (-H_gate_j) = (-I * (t j : ℂ)) • H_gate_j := by
              rw [smul_neg, ← neg_smul]; congr 1; ring
            have h2 : (I * (T_m : ℂ)) • (-H_clk) = (-I * (T_m : ℂ)) • H_clk := by
              rw [smul_neg, ← neg_smul]; congr 1; ring
            rw [h1, h2]
            rw [← exp_add_commute hcomm_gen, add_comm, exp_add_commute hcomm_gen.symm]
          rw [hUsucc_eq]
          calc fockEvol H_clk t_gap * (fockEvol H_clk (t j) * fockEvol H_clk T_m) *
                  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (fockEvol (G j + H_bg) (t j) * U_m)
              = fockEvol H_clk t_gap * fockEvol H_clk (t j) * fockEvol H_clk T_m *
                  (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (fockEvol (G j + H_bg) (t j)) *
                    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m) := by
                rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = fockEvol H_clk t_gap * fockEvol H_clk (t j) *
                  (fockEvol H_clk T_m * fockEvol H_gate_j (t j)) *
                  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m := by
                rw [← hGj_evol]; simp only [Matrix.mul_assoc]
            _ = fockEvol H_clk t_gap * fockEvol H_clk (t j) *
                  (fockEvol H_gate_j (t j) * fockEvol H_clk T_m) *
                  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m := by
                rw [hcomm_ck]
            _ = fockEvol H_clk t_gap *
                  (fockEvol H_clk (t j) * fockEvol H_gate_j (t j) *
                    (fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m)) := by
                simp only [Matrix.mul_assoc]
        rw [htot_split, htot_2, hclk_split]
        simp only [sub_mul, mul_sub, Matrix.mul_assoc]
        abel
      dsimp only
      rw [hdecomp, toEuclideanLin_add_mat, toEuclideanLin_add_mat]
      refine le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) (le_refl _)) ?_)
      -- Term 1: gap Duhamel bound `≤ t_gap * G_sum`
      have hterm1 :
          ‖Matrix.toEuclideanLin ((fockEvol H_tot t_gap - fockEvol H_clk t_gap) *
              (fockEvol (H_clk + H_gate_j) (t j) *
                (fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m))) ψ₀‖ ≤
            t_gap * G_sum := by
        rw [toEuclideanLin_mul_apply]
        have hψ0_norm : ‖ψ₀‖ ≤ 1 := by
          have : ‖ψ₀‖ = ‖ψ_clk‖ * ‖φ‖ := norm_kron_vec ψ_clk φ
          rw [this, norm_fejerUnit hL hW m₀ x₀, one_mul]
          exact hφ
        have hunit_norm :
            ‖Matrix.toEuclideanLin
              (fockEvol (H_clk + H_gate_j) (t j) *
                (fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m)) ψ₀‖ ≤ 1 := by
          rw [toEuclideanLin_mul_apply,
              norm_toEuclideanLin_unitary (fockEvol_unitary_left _ (hHclk_herm.add (by
                show H_gate_jᴴ = H_gate_j; simp only [H_gate_j, kron_conjTranspose, Matrix.conjTranspose_one, ((hGherm j).add hBgHerm).eq])) _),
              toEuclideanLin_mul_apply,
              norm_toEuclideanLin_unitary (fockEvol_unitary_left _ hHclk_herm _)]
          have h1Um : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m)ᴴ *
              Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m = 1 := by
            rw [kron_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
                Matrix.one_mul, hUm_unit, Matrix.one_kronecker_one]
          rw [norm_toEuclideanLin_unitary h1Um]
          exact hψ0_norm
        calc ‖Matrix.toEuclideanLin (fockEvol H_tot t_gap - fockEvol H_clk t_gap) _‖
            ≤ t_gap * ‖H_tot - H_clk‖ *
              ‖Matrix.toEuclideanLin
                (fockEvol (H_clk + H_gate_j) (t j) *
                  (fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m)) ψ₀‖ :=
              norm_fockEvol_sub_state_le H_tot H_clk hHtot_herm hHclk_herm (le_of_lt htgap_pos) _
          _ ≤ (t_gap * ‖H_tot - H_clk‖) * 1 :=
              mul_le_mul_of_nonneg_left hunit_norm (mul_nonneg (le_of_lt htgap_pos) (norm_nonneg _))
          _ = t_gap * ‖H_tot - H_clk‖ := mul_one _
          _ ≤ t_gap * G_sum := mul_le_mul_of_nonneg_left hV_gap_norm (le_of_lt htgap_pos)
      -- Term 2: active plateau bound
      have hterm2 :
          ‖Matrix.toEuclideanLin (fockEvol H_tot t_gap *
              ((fockEvol H_tot (t j) - fockEvol (H_clk + H_gate_j) (t j)) *
                (fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m))) ψ₀‖ ≤
            t j * B_G * (4 / ((W : ℝ) * δ_min ^ 2) + (J * T / 3) * (2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3) := by
        rw [toEuclideanLin_mul_apply,
            norm_toEuclideanLin_unitary (fockEvol_unitary_left _ hHtot_herm _),
            toEuclideanLin_mul_apply, hψm_eq]
        have hact := active_plateau_step_bound hL hW m₀ hm_lo hm_hi x₀ J T_m (t j) δ_min
          (le_of_lt hJ_pos) hTm_nn (ht j) hδ_pos S hdisj G hGherm H_bg hBgHerm j (hsep j) φ_m hφm_norm
        rw [hmom_exact, sub_self, abs_zero, zero_add] at hact
        have hTm_le : T_m + t j ≤ T := hTstart_end_le j
        refine le_trans hact ?_
        refine mul_le_mul ?_ ?_
          (add_nonneg (by positivity)
            (mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hJ_pos) (add_nonneg hTm_nn (ht j))) (by norm_num)) (by positivity)))
          (mul_nonneg (ht j) (le_of_lt hBG_pos))
        · exact mul_le_mul_of_nonneg_left (hV_gate_norm j) (ht j)
        · refine add_le_add (le_refl _) ?_
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTm_le (le_of_lt hJ_pos)) (by norm_num))
            (by positivity)
      -- Term 3: inductive hypothesis
      have hterm3 :
          ‖Matrix.toEuclideanLin (fockEvol H_tot (t_gap + t j) *
              (fockEvol H_tot T_m - fockEvol H_clk T_m * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_m)) ψ₀‖ ≤
            (m : ℝ) * (t_gap * G_sum) +
            (∑ i : Fin m, t ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩) * B_G *
              (4 / ((W : ℝ) * δ_min ^ 2) + (J * T / 3) * (2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3) := by
        rw [toEuclideanLin_mul_apply,
            norm_toEuclideanLin_unitary (fockEvol_unitary_left _ hHtot_herm _)]
        exact ih hm' φ hφ
      have hsum_succ :
          (∑ i : Fin (m + 1), t ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) =
          (∑ i : Fin m, t ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩) + t j := by
        rw [Fin.sum_univ_castSucc]; rfl
      rw [hsum_succ]
      push_cast
      linarith
  -- Specialize `hstep_ind` to `m = M` and bound the RHS by `ε / 2`!
  have hstate_err : ∀ φ : EuclideanSpace ℂ D, ‖φ‖ ≤ 1 →
      let ψ₀ : EuclideanSpace ℂ (Fin L × D) :=
        WithLp.toLp 2 (fun p : Fin L × D => ψ_clk p.1 * φ p.2)
      ‖Matrix.toEuclideanLin
          (fockEvol H_tot T - fockEvol H_clk T * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_circ)
          ψ₀‖ ≤ ε / 2 := by
    intro φ hφ
    have hM := hstep_ind M (le_refl M) φ hφ
    have hRHS_le :
        (M : ℝ) * (t_gap * G_sum) +
        T_gates * B_G *
          (4 / ((W : ℝ) * δ_min ^ 2) + (J * T / 3) * (2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3) ≤ ε / 2 := by
      have h1 : (M : ℝ) * (t_gap * G_sum) ≤ ((M : ℝ) * 2 * G_sum) / (k : ℝ) := by
        have hk_le_k2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        calc (M : ℝ) * (t_gap * G_sum)
            ≤ (M : ℝ) * ((2 / (k : ℝ) ^ 2) * G_sum) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htgap_le hGsum_nn) (Nat.cast_nonneg _)
          _ = ((M : ℝ) * 2 * G_sum) / (k : ℝ) ^ 2 := by ring
          _ ≤ ((M : ℝ) * 2 * G_sum) / (k : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hk_real_pos hk_le_k2
      have h2 : 4 / ((W : ℝ) * δ_min ^ 2) = 4 * (C_L : ℝ) ^ 2 / (k : ℝ) := by
        rw [hδ_eq]
        dsimp only [W]
        have hne1 : (k : ℝ) ≠ 0 := ne_of_gt hk_real_pos
        have hne2 : (C_L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hCL_pos)
        push_cast
        field_simp [hne1, hne2]
      have hT_ub : T ≤ T_gates + 2 * (M : ℝ) := by
        dsimp only [T]
        have htg1 : t_gap ≤ 2 := by
          have hk2_ge : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by linarith)
          exact le_trans htgap_le (div_le_self (by norm_num) hk2_ge)
        nlinarith [Nat.cast_nonneg (α := ℝ) M]
      have h3 : (J * T / 3) * (2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3 ≤
          (((T_gates + 2 * (M : ℝ)) / 3) * (Real.pi / (2 * (C_L : ℝ))) ^ 3) / (k : ℝ) := by
        have hratio : 2 * Real.pi * (W : ℝ) / (L : ℝ) = (Real.pi / (2 * (C_L : ℝ))) / (k : ℝ) ^ 3 := by
          dsimp only [W, L]
          have hne1 : (k : ℝ) ≠ 0 := ne_of_gt hk_real_pos
          have hne2 : (C_L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hCL_pos)
          push_cast
          field_simp [hne1, hne2]
          ring
        rw [hratio, div_pow]
        have hcancel : J * ((Real.pi / (2 * (C_L : ℝ))) ^ 3 / ((k : ℝ) ^ 3) ^ 3) =
            (Real.pi / (2 * (C_L : ℝ))) ^ 3 / (k : ℝ) := by
          dsimp only [J]
          have hne1 : (k : ℝ) ≠ 0 := ne_of_gt hk_real_pos
          field_simp [hne1]
        calc (J * T / 3) * ((Real.pi / (2 * (C_L : ℝ))) ^ 3 / ((k : ℝ) ^ 3) ^ 3)
            = (T / 3) * (J * ((Real.pi / (2 * (C_L : ℝ))) ^ 3 / ((k : ℝ) ^ 3) ^ 3)) := by ring
          _ = (T / 3) * ((Real.pi / (2 * (C_L : ℝ))) ^ 3 / (k : ℝ)) := by rw [hcancel]
          _ = ((T / 3) * (Real.pi / (2 * (C_L : ℝ))) ^ 3) / (k : ℝ) := by ring
          _ ≤ (((T_gates + 2 * (M : ℝ)) / 3) * (Real.pi / (2 * (C_L : ℝ))) ^ 3) / (k : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hk_real_pos)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith
      have hsum_k :
          (M : ℝ) * (t_gap * G_sum) +
          T_gates * B_G * (4 / ((W : ℝ) * δ_min ^ 2) + (J * T / 3) * (2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3) ≤
          C_err / (k : ℝ) := by
        calc (M : ℝ) * (t_gap * G_sum) +
              T_gates * B_G * (4 / ((W : ℝ) * δ_min ^ 2) + (J * T / 3) * (2 * Real.pi * (W : ℝ) / (L : ℝ)) ^ 3)
            ≤ ((M : ℝ) * 2 * G_sum) / (k : ℝ) +
              T_gates * B_G *
                (4 * (C_L : ℝ) ^ 2 / (k : ℝ) +
                  (((T_gates + 2 * (M : ℝ)) / 3) * (Real.pi / (2 * (C_L : ℝ))) ^ 3) / (k : ℝ)) := by
              refine add_le_add h1 (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hTg_nn (le_of_lt hBG_pos)))
              rw [h2]; exact add_le_add (le_refl _) h3
          _ = ((M : ℝ) * 2 * G_sum +
                T_gates * B_G * (4 * (C_L : ℝ) ^ 2 + ((T_gates + 2 * (M : ℝ)) / 3) * (Real.pi / (2 * (C_L : ℝ))) ^ 3)) / (k : ℝ) := by
              ring
          _ ≤ C_err / (k : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hk_real_pos)
              dsimp only [C_err]; linarith
      have hCerr_eps : C_err / (k : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ hk_real_pos]
        have h4 : 4 * C_err ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk_ge_err
        linarith
      exact le_trans hsum_k hCerr_eps
    exact le_trans hM hRHS_le
  -- Now relate `L * C_AB` to `|D|⁻¹ * Tr(U_circᴴ X_imp U_circ X_imp)` via `trace_mul_clockProj_kronecker`!
  have hL_ne : ((L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL))
  have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hD_ne : ((Fintype.card D : ℕ) : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hLCAB : ((L : ℝ) : ℂ) * C_AB =
      (((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ *
        ((fockEvol H_tot T)ᴴ * A_tot * fockEvol H_tot T * B_tot).trace := by
    dsimp only [C_AB]
    have hL_ne' : (L : ℂ) ≠ 0 := by simpa using hL_ne
    have hD_ne' : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
    push_cast
    field_simp [hL_ne', hD_ne']
  rw [hLCAB, trace_mul_clockProj_kronecker]
  -- Rewrite `Tr(U_circᴴ X_imp U_circ Y_imp)` as `∑ d : D, ⟨e_d | U_circᴴ X_imp U_circ Y_imp | e_d⟩`
  have htr_circ :
      (U_circᴴ * X_imp * U_circ * Y_imp).trace =
      ∑ d : D, @inner ℂ _ _ (fockBasisVec d)
        (Matrix.toEuclideanLin (U_circᴴ * X_imp * U_circ * Y_imp) (fockBasisVec d)) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [PiLp.inner_apply, Finset.sum_eq_single d]
    · rw [RCLike.inner_apply]
      have hfd : fockBasisVec d d = 1 := by simp [fockBasisVec]
      rw [hfd, map_one, mul_one]
      change (U_circᴴ * X_imp * U_circ * Y_imp) d d =
        ((U_circᴴ * X_imp * U_circ * Y_imp) *ᵥ (fockBasisVec d).ofLp) d
      simp [Matrix.mulVec, dotProduct, fockBasisVec]
    · intro d' _ hd'; simp [fockBasisVec, hd']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr_circ, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hD_pos)]
  -- Bound each summand `d : D` by `ε` using `hstate_err` on `e_d` and `Y_imp e_d`!
  have hterm_d : ∀ d : D,
      ‖@inner ℂ _ _ (WithLp.toLp 2 (fun p : Fin L × D => ψ_clk p.1 * fockBasisVec d p.2))
          (Matrix.toEuclideanLin ((fockEvol H_tot T)ᴴ * A_tot * fockEvol H_tot T *
              Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) Y_imp)
            (WithLp.toLp 2 (fun p : Fin L × D => ψ_clk p.1 * fockBasisVec d p.2))) -
        @inner ℂ _ _ (fockBasisVec d)
          (Matrix.toEuclideanLin (U_circᴴ * X_imp * U_circ * Y_imp) (fockBasisVec d))‖ ≤ ε := by
    intro d
    set ψ_d : EuclideanSpace ℂ (Fin L × D) :=
      WithLp.toLp 2 (fun p : Fin L × D => ψ_clk p.1 * fockBasisVec d p.2)
    set φ_Xd : EuclideanSpace ℂ D := Matrix.toEuclideanLin Y_imp (fockBasisVec d)
    set ψ_Xd : EuclideanSpace ℂ (Fin L × D) :=
      WithLp.toLp 2 (fun p : Fin L × D => ψ_clk p.1 * φ_Xd p.2)
    have hfd_norm : ‖fockBasisVec d‖ ≤ 1 := le_of_eq (norm_fockBasisVec d)
    have hφXd_norm : ‖φ_Xd‖ ≤ 1 := by
      calc ‖Matrix.toEuclideanLin Y_imp (fockBasisVec d)‖
          ≤ ‖Y_imp‖ * ‖fockBasisVec d‖ := Matrix.l2_opNorm_mulVec Y_imp _
        _ ≤ 1 * 1 := mul_le_mul hY hfd_norm (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    set U_id := fockEvol H_clk T * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) U_circ
    have hUcirc_unit : U_circᴴ * U_circ = 1 := by
      have hunit : ∀ (r : ℕ) (V : Fin r → Matrix D D ℂ),
          (∀ a, (V a)ᴴ * V a = 1) → (gateProd r V)ᴴ * gateProd r V = 1 := by
        intro r V hV
        induction r with
        | zero => simp [gateProd]
        | succ r ihr =>
          change (V (Fin.last r) * gateProd r (fun k => V k.castSucc))ᴴ *
            (V (Fin.last r) * gateProd r (fun k => V k.castSucc)) = 1
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V (Fin.last r))ᴴ,
              hV (Fin.last r), Matrix.one_mul]
          exact ihr (fun k => V k.castSucc) (fun k => hV k.castSucc)
      exact hunit M _ (fun j => fockEvol_unitary_left _ ((hGherm j).add hBgHerm) _)
    have hUid_unit : U_idᴴ * U_id = 1 := by
      dsimp only [U_id]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (fockEvol H_clk T)ᴴ,
          (fockEvol_unitary_left H_clk hHclk_herm T), Matrix.one_mul, kron_conjTranspose,
          Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUcirc_unit,
          Matrix.one_kronecker_one]
    have hYtot_ψd : Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) Y_imp) ψ_d = ψ_Xd := by
      ext ⟨x, y⟩
      have h := toEuclideanLin_kronecker_tensor (1 : Matrix (Fin L) (Fin L) ℂ) Y_imp ψ_clk (fockBasisVec d) x y
      simpa [toEuclideanLin_one, ψ_d, ψ_Xd, φ_Xd] using h
    -- Ideal correlator equals `⟨e_d | U_circᴴ X_imp U_circ Y_imp | e_d⟩` since `‖ψ_clk‖ = 1`
    have hideal :
        @inner ℂ _ _ (Matrix.toEuclideanLin U_id ψ_d)
          (Matrix.toEuclideanLin A_tot (Matrix.toEuclideanLin U_id ψ_Xd)) =
        @inner ℂ _ _ (fockBasisVec d)
          (Matrix.toEuclideanLin (U_circᴴ * X_imp * U_circ * Y_imp) (fockBasisVec d)) := by
      rw [← inner_toEuclideanLin_conjTranspose_right, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
      have hconj : U_idᴴ * A_tot * U_id =
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (U_circᴴ * X_imp * U_circ) := by
        dsimp only [U_id, A_tot]
        have hcomm_clk : fockEvol H_clk T *
            Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp =
            Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp * fockEvol H_clk T := by
          dsimp only [H_clk]
          rw [fockEvol_kronecker_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
        rw [Matrix.conjTranspose_mul, kron_conjTranspose, Matrix.conjTranspose_one]
        calc (Matrix.kroneckerMap (· * ·) 1 U_circᴴ * (fockEvol H_clk T)ᴴ) *
                Matrix.kroneckerMap (· * ·) 1 X_imp *
                (fockEvol H_clk T * Matrix.kroneckerMap (· * ·) 1 U_circ)
            = Matrix.kroneckerMap (· * ·) 1 U_circᴴ *
                ((fockEvol H_clk T)ᴴ * (Matrix.kroneckerMap (· * ·) 1 X_imp * fockEvol H_clk T)) *
                Matrix.kroneckerMap (· * ·) 1 U_circ := by simp only [Matrix.mul_assoc]
          _ = Matrix.kroneckerMap (· * ·) 1 U_circᴴ *
                (((fockEvol H_clk T)ᴴ * fockEvol H_clk T) * Matrix.kroneckerMap (· * ·) 1 X_imp) *
                Matrix.kroneckerMap (· * ·) 1 U_circ := by rw [← hcomm_clk]; simp only [Matrix.mul_assoc]
          _ = Matrix.kroneckerMap (· * ·) 1 U_circᴴ *
                Matrix.kroneckerMap (· * ·) 1 X_imp *
                Matrix.kroneckerMap (· * ·) 1 U_circ := by
              rw [(fockEvol_unitary_left H_clk hHclk_herm T), Matrix.one_mul]
          _ = Matrix.kroneckerMap (· * ·) 1 (U_circᴴ * X_imp * U_circ) := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      rw [hconj]
      have hact :
          Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (U_circᴴ * X_imp * U_circ)) ψ_Xd =
          WithLp.toLp 2 (fun p : Fin L × D =>
            ψ_clk p.1 * Matrix.toEuclideanLin (U_circᴴ * X_imp * U_circ * Y_imp) (fockBasisVec d) p.2) := by
        ext ⟨x, y⟩
        have h := toEuclideanLin_kronecker_tensor (1 : Matrix (Fin L) (Fin L) ℂ) (U_circᴴ * X_imp * U_circ) ψ_clk φ_Xd x y
        simpa [toEuclideanLin_one, ψ_Xd, φ_Xd, toEuclideanLin_mul_apply] using h
      rw [hact, inner_tensor_prod_eq, inner_self_eq_norm_sq_to_K, norm_fejerUnit hL hW m₀ x₀]
      simp
    have hact_lhs :
        @inner ℂ _ _ ψ_d (Matrix.toEuclideanLin ((fockEvol H_tot T)ᴴ * A_tot * fockEvol H_tot T *
            Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) Y_imp) ψ_d) =
        @inner ℂ _ _ (Matrix.toEuclideanLin (fockEvol H_tot T) ψ_d)
          (Matrix.toEuclideanLin A_tot (Matrix.toEuclideanLin (fockEvol H_tot T) ψ_Xd)) := by
      rw [toEuclideanLin_mul_apply, hYtot_ψd, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
          inner_toEuclideanLin_conjTranspose_right]
    rw [hact_lhs, ← hideal]
    set u₁ := Matrix.toEuclideanLin (fockEvol H_tot T) ψ_d
    set u₂ := Matrix.toEuclideanLin U_id ψ_d
    set v₁ := Matrix.toEuclideanLin (fockEvol H_tot T) ψ_Xd
    set v₂ := Matrix.toEuclideanLin U_id ψ_Xd
    have hsplit_in :
        @inner ℂ _ _ u₁ (Matrix.toEuclideanLin A_tot v₁) -
          @inner ℂ _ _ u₂ (Matrix.toEuclideanLin A_tot v₂) =
        @inner ℂ _ _ (u₁ - u₂) (Matrix.toEuclideanLin A_tot v₁) +
          @inner ℂ _ _ u₂ (Matrix.toEuclideanLin A_tot (v₁ - v₂)) := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    rw [hsplit_in]
    have hA_norm : ‖A_tot‖ ≤ 1 := by
      dsimp only [A_tot]
      calc ‖Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp‖
          ≤ ‖(1 : Matrix (Fin L) (Fin L) ℂ)‖ * ‖X_imp‖ := norm_kroneckerMap_le _ _
        _ ≤ 1 * 1 := mul_le_mul (norm_unitary_le_one 1 (by simp)) hX (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hu1_err : ‖u₁ - u₂‖ ≤ ε / 2 := by
      have : u₁ - u₂ = Matrix.toEuclideanLin (fockEvol H_tot T - U_id) ψ_d := by
        dsimp only [u₁, u₂]; rw [toEuclideanLin_sub_mat]
      rw [this]; exact hstate_err (fockBasisVec d) hfd_norm
    have hv1_err : ‖v₁ - v₂‖ ≤ ε / 2 := by
      have : v₁ - v₂ = Matrix.toEuclideanLin (fockEvol H_tot T - U_id) ψ_Xd := by
        dsimp only [v₁, v₂]; rw [toEuclideanLin_sub_mat]
      rw [this]; exact hstate_err φ_Xd hφXd_norm
    have hv1_norm : ‖v₁‖ ≤ 1 := by
      dsimp only [v₁]
      rw [norm_toEuclideanLin_unitary (fockEvol_unitary_left H_tot hHtot_herm T), norm_kron_vec,
          norm_fejerUnit hL hW m₀ x₀, one_mul]
      exact hφXd_norm
    have hu2_norm : ‖u₂‖ ≤ 1 := by
      dsimp only [u₂]
      rw [norm_toEuclideanLin_unitary hUid_unit, norm_kron_vec,
          norm_fejerUnit hL hW m₀ x₀, one_mul]
      exact hfd_norm
    have h1 : ‖@inner ℂ _ _ (u₁ - u₂) (Matrix.toEuclideanLin A_tot v₁)‖ ≤ ε / 2 := by
      calc ‖@inner ℂ _ _ (u₁ - u₂) (Matrix.toEuclideanLin A_tot v₁)‖
          ≤ ‖u₁ - u₂‖ * ‖Matrix.toEuclideanLin A_tot v₁‖ := norm_inner_le_norm _ _
        _ ≤ (ε / 2) * (‖A_tot‖ * ‖v₁‖) :=
            mul_le_mul hu1_err (Matrix.l2_opNorm_mulVec A_tot v₁) (norm_nonneg _) (by linarith)
        _ ≤ (ε / 2) * (1 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hA_norm hv1_norm (norm_nonneg _) (by norm_num)) (by linarith)
        _ = ε / 2 := by ring
    have h2 : ‖@inner ℂ _ _ u₂ (Matrix.toEuclideanLin A_tot (v₁ - v₂))‖ ≤ ε / 2 := by
      calc ‖@inner ℂ _ _ u₂ (Matrix.toEuclideanLin A_tot (v₁ - v₂))‖
          ≤ ‖u₂‖ * ‖Matrix.toEuclideanLin A_tot (v₁ - v₂)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖A_tot‖ * ‖v₁ - v₂‖) :=
            mul_le_mul hu2_norm (Matrix.l2_opNorm_mulVec A_tot (v₁ - v₂)) (norm_nonneg _) (by norm_num)
        _ ≤ 1 * (1 * (ε / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hA_norm hv1_err (norm_nonneg _) (by norm_num)) (by norm_num)
        _ = ε / 2 := by ring
    linarith [norm_add_le (@inner ℂ _ _ (u₁ - u₂) (Matrix.toEuclideanLin A_tot v₁))
      (@inner ℂ _ _ u₂ (Matrix.toEuclideanLin A_tot (v₁ - v₂)))]
  calc (Fintype.card D : ℝ)⁻¹ * ‖∑ d : D, _‖
      ≤ (Fintype.card D : ℝ)⁻¹ * ∑ d : D, ε :=
        mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d _ => hterm_d d))
          (inv_nonneg.mpr (le_of_lt hD_pos))
    _ = (Fintype.card D : ℝ)⁻¹ * ((Fintype.card D : ℝ) * ε) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hD_ne, one_mul]

/-- Specialization of `theorem_seven_explicit_beta_zero_correlator_with_bg` to `H_bg = 0` and `Y_imp = X_imp`. -/
theorem theorem_seven_explicit_beta_zero_correlator_closure
    {M : ℕ} {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (G : Fin M → Matrix D D ℂ) (hGherm : ∀ j : Fin M, (G j).IsHermitian)
    (t : Fin M → ℝ) (ht : ∀ j : Fin M, 0 ≤ t j)
    (X_imp : Matrix D D ℂ) (hX : ‖X_imp‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L W : ℕ) (hL : 0 < L) (hW : 0 < W) (m₀ : Fin L) (J x₀ T : ℝ)
      (S : Fin M → Finset (Fin L)),
      0 < J ∧ 0 ≤ T ∧ (∀ i j : Fin M, i ≠ j → Disjoint (S i) (S j)) ∧
      let H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ)
      let H_tot := H_clk + ∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)
      let ψ_clk := fejerUnit L W m₀ x₀
      let A_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp
      let B_tot := Matrix.kroneckerMap (· * ·) (clockProj ψ_clk) X_imp
      let U_circ := gateProd M (fun j => fockEvol (G j) (t j))
      let C_AB := (((L * Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ *
        ((fockEvol H_tot T)ᴴ * A_tot * fockEvol H_tot T * B_tot).trace
      ‖((L : ℝ) : ℂ) * C_AB -
        (((Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ * (U_circᴴ * X_imp * U_circ * X_imp).trace‖ ≤ ε := by
  have h0 : (0 : Matrix D D ℂ).IsHermitian := by show (0 : Matrix D D ℂ)ᴴ = 0; simp
  obtain ⟨L, W, hL, hW, m₀, J, x₀, T, S, hJ, hT, hdisj, _, _, _, _, hbound⟩ :=
    theorem_seven_explicit_beta_zero_correlator_with_bg G hGherm 0 h0 t ht X_imp X_imp hX hX hε
  refine ⟨L, W, hL, hW, m₀, J, x₀, T, S, hJ, hT, hdisj, ?_⟩
  have hk0 : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) (0 : Matrix D D ℂ) = 0 := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp
  simpa [hk0] using hbound

/-- **Theorem 7 — Complete Unconditional `β = 0` DQC1 Trace-Readout Closure:**
    Specializes `theorem_seven_explicit_beta_zero_correlator_closure` to the DQC1 register
    `D = Fin 2 × D_reg`, `X_imp = pauliX ⊗ₖ 1`, and any concrete `M`-gate sequence realizing
    `gateProd M (fun j => fockEvol (G j) (t j)) = ctrlU U_reg`:
    the rescaled infinite-temperature correlator `L * C_{AB}(T)` approximates the exact
    DQC1 normalized trace `Re(Tr(U_reg) / |D_reg|)` to arbitrary additive error `≤ ε`, with
    ZERO threshold, separation, or norm assumptions. -/
theorem theorem_seven_explicit_beta_zero_dqc1_readout
    {M : ℕ} {D_reg : Type*} [Fintype D_reg] [DecidableEq D_reg] [Nonempty D_reg]
    (U_reg : Matrix D_reg D_reg ℂ)
    (G : Fin M → Matrix (Fin 2 × D_reg) (Fin 2 × D_reg) ℂ)
    (hGherm : ∀ j : Fin M, (G j).IsHermitian)
    (t : Fin M → ℝ) (ht : ∀ j : Fin M, 0 ≤ t j)
    (hctrl : gateProd M (fun j => fockEvol (G j) (t j)) = ctrlU U_reg)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L W : ℕ) (hL : 0 < L) (hW : 0 < W) (m₀ : Fin L) (J x₀ T : ℝ)
      (S : Fin M → Finset (Fin L)),
      0 < J ∧ 0 ≤ T ∧ (∀ i j : Fin M, i ≠ j → Disjoint (S i) (S j)) ∧
      let H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix (Fin 2 × D_reg) (Fin 2 × D_reg) ℂ)
      let H_tot := H_clk + ∑ i : Fin M, Matrix.kroneckerMap (· * ·) (plateauProj (S i)) (G i)
      let ψ_clk := fejerUnit L W m₀ x₀
      let X_imp : Matrix (Fin 2 × D_reg) (Fin 2 × D_reg) ℂ := Matrix.kroneckerMap (· * ·) pauliX (1 : Matrix D_reg D_reg ℂ)
      let A_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) X_imp
      let B_tot := Matrix.kroneckerMap (· * ·) (clockProj ψ_clk) X_imp
      let C_AB := (((L * Fintype.card (Fin 2 × D_reg) : ℕ) : ℝ) : ℂ)⁻¹ *
        ((fockEvol H_tot T)ᴴ * A_tot * fockEvol H_tot T * B_tot).trace
      ‖((L : ℝ) : ℂ) * C_AB - (((U_reg.trace.re / (Fintype.card D_reg : ℝ)) : ℝ) : ℂ)‖ ≤ ε := by
  set X_imp : Matrix (Fin 2 × D_reg) (Fin 2 × D_reg) ℂ := Matrix.kroneckerMap (· * ·) pauliX (1 : Matrix D_reg D_reg ℂ)
  have hX_norm : ‖X_imp‖ ≤ 1 := by
    have hunit : X_impᴴ * X_imp = 1 := by
      dsimp only [X_imp]
      rw [kron_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul]
      have hpauli : pauliXᴴ * pauliX = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hpauli, Matrix.one_kronecker_one]
    exact norm_unitary_le_one X_imp hunit
  rcases theorem_seven_explicit_beta_zero_correlator_closure G hGherm t ht X_imp hX_norm hε with
    ⟨L, W, hL, hW, m₀, J, x₀, T, S, hJ, hT, hdisj, hbound⟩
  refine ⟨L, W, hL, hW, m₀, J, x₀, T, S, hJ, hT, hdisj, ?_⟩
  dsimp only at hbound ⊢
  rw [hctrl, dqc1_ctrlU_trace_readout U_reg] at hbound
  have hcard : Fintype.card (Fin 2 × D_reg) = 2 * Fintype.card D_reg := by
    simp [Fintype.card_prod]
  have heq :
      (((Fintype.card (Fin 2 × D_reg) : ℕ) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) * U_reg.trace.re : ℂ)) =
      (((U_reg.trace.re / (Fintype.card D_reg : ℝ)) : ℝ) : ℂ) := by
    rw [hcard]
    have hne : (Fintype.card D_reg : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
    push_cast
    field_simp [hne]
  rw [heq] at hbound
  exact hbound

end TheoremSevenExplicitClosure

end ImpurityComplexity
