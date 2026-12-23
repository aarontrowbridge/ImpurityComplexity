import ImpurityComplexity.HardnessEndToEnd

/-!
# Concrete Single-Gate Operator Norms, Schur-Test RWA Bounds, and Bare-Basis Conjugation

This module discharges the concrete single-gate operator-norm, bath-drift, Schur-test
Schrieffer–Wolff, and dressed-basis unitary conjugation bounds for Theorems 7 and 8:

1. `schur_test_opNorm_le`: Schur's test in `Matrix.Norms.L2Operator`: if row L1 sums are `≤ R`
   and column L1 sums are `≤ C`, then `‖M‖ ≤ √(R * C)`.
2. `swGenerator_opNorm_le`: Applies Schur's test to `swGenerator E W_off` (`HardnessPerturbative.lean`),
   giving the Fock-dimension-independent sparse bound `‖swGenerator E W_off‖ ≤ B / Δ_min`
   whenever nonzero entries of `W_off` have detuning `|E i - E j| ≥ Δ_min` and row/col L1 norm `≤ B`.
3. `rwa_sparse_detuned_fock_error`: Closed-form, `S`-free Fock-space RWA error bound discharging
   the abstract Schrieffer–Wolff generator `S` completely from spectral detuning `Δ_min` and
   row/column L1 bound `B`.
4. `car_op_norm_le_one`, `bath_hamiltonian_norm_le`, `fast_gate_bath_drift_bound`: Concrete CAR
   operator norm bounds (`‖c‖ ≤ 1`, `‖cᴴ * c‖ ≤ 1`), Theorem 7 many-body bath norm
   `‖∑_k ω_k n_k‖ ≤ m^2 Δω`, and Duhamel fast-gate bath-drift bound
   `‖fockEvol (A + B) τ - fockEvol A τ‖ ≤ τ * ‖B‖`.
5. `fockEvol_unitary_conj` & `gibbs_unitary_conj`: Exact unitary conjugation covariance of
   `fockEvol` and `gibbs`, linking the bare orbital basis `H_quad = U * diagonal(E) * Uᴴ`
   to the dressed star-graph eigenmode basis.
6. `theorem_eight_bare_basis_rwa_assembly`: End-to-end Theorem 8 assembly directly in the
   bare orbital basis `H = U * diagonal(E) * Uᴴ + W_bare` with `S`, `hdiff_psd`, and
   `hgs_drift` all discharged simultaneously.
-/

namespace ImpurityComplexity

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Section 1: Schur's test and sparse `swGenerator` operator-norm bound -/

section SchurTest

/-- Schur's test for the `L²` operator norm on `Matrix n n ℂ`:
    if every row L1 sum is `≤ R` and every column L1 sum is `≤ C` (`0 ≤ R, C`),
    then `‖M‖ ≤ √(R * C)`. -/
theorem schur_test_opNorm_le (M : Matrix n n ℂ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ i : n, ∑ j : n, ‖M i j‖ ≤ R)
    (hcol : ∀ j : n, ∑ i : n, ‖M i j‖ ≤ C) :
    ‖M‖ ≤ Real.sqrt (R * C) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun v => ?_)
  change ‖(Matrix.toEuclideanLin M) v‖ ≤ Real.sqrt (R * C) * ‖v‖
  have hsq : ‖(Matrix.toEuclideanLin M) v‖ ^ 2 ≤ (R * C) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow_cs : ∀ i : n, ‖((Matrix.toEuclideanLin M) v) i‖ ^ 2 ≤
        (∑ j : n, ‖M i j‖) * (∑ j : n, ‖M i j‖ * ‖v j‖ ^ 2) := by
      intro i
      have h1 : ‖((Matrix.toEuclideanLin M) v) i‖ ≤ ∑ j : n, ‖M i j‖ * ‖v j‖ := by
        change ‖(M *ᵥ v.ofLp) i‖ ≤ _
        rw [Matrix.mulVec, dotProduct]
        calc ‖∑ j : n, M i j * v.ofLp j‖
            ≤ ∑ j : n, ‖M i j * v.ofLp j‖ := norm_sum_le _ _
          _ = ∑ j : n, ‖M i j‖ * ‖v j‖ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              exact norm_mul (M i j) (v.ofLp j)
      have h2 : ‖((Matrix.toEuclideanLin M) v) i‖ ^ 2 ≤ (∑ j : n, ‖M i j‖ * ‖v j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : n => Real.sqrt ‖M i j‖) (fun j : n => Real.sqrt ‖M i j‖ * ‖v j‖)
      have hlhs : ∑ j : n, Real.sqrt ‖M i j‖ * (Real.sqrt ‖M i j‖ * ‖v j‖) =
          ∑ j : n, ‖M i j‖ * ‖v j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have hrhs1 : ∑ j : n, (Real.sqrt ‖M i j‖) ^ 2 = ∑ j : n, ‖M i j‖ := by
        refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (norm_nonneg _)
      have hrhs2 : ∑ j : n, (Real.sqrt ‖M i j‖ * ‖v j‖) ^ 2 = ∑ j : n, ‖M i j‖ * ‖v j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      rw [hlhs, hrhs1, hrhs2] at hcs
      exact le_trans h2 hcs
    calc ∑ i : n, ‖((Matrix.toEuclideanLin M) v) i‖ ^ 2
        ≤ ∑ i : n, (∑ j : n, ‖M i j‖) * (∑ j : n, ‖M i j‖ * ‖v j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hrow_cs i
      _ ≤ ∑ i : n, R * (∑ j : n, ‖M i j‖ * ‖v j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (hrow i)
            (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
      _ = R * ∑ i : n, ∑ j : n, ‖M i j‖ * ‖v j‖ ^ 2 := by rw [Finset.mul_sum]
      _ = R * ∑ j : n, (∑ i : n, ‖M i j‖) * ‖v j‖ ^ 2 := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ ≤ R * ∑ j : n, C * ‖v j‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hR
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
      _ = (R * C) * ∑ j : n, ‖v j‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
  have hsq' : ‖(Matrix.toEuclideanLin M) v‖ ^ 2 ≤ (Real.sqrt (R * C) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hR hC)]
    exact hsq
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin M) v),
    mul_nonneg (Real.sqrt_nonneg (R * C)) (norm_nonneg v)]

/-- Sparse operator-norm bound for the explicit Schrieffer–Wolff generator `swGenerator E W_off`:
    if every nonzero entry of `W_off` has detuning `|E i - E j| ≥ Δ_min > 0` and
    row/column L1 norms of `W_off` are `≤ B`, then `‖swGenerator E W_off‖ ≤ B / Δ_min`. -/
theorem swGenerator_opNorm_le (E : n → ℝ) (W_off : Matrix n n ℂ) {B Δ_min : ℝ}
    (hB : 0 ≤ B) (hΔ : 0 < Δ_min)
    (hdet : ∀ i j : n, W_off i j ≠ 0 → Δ_min ≤ |E i - E j|)
    (hrow : ∀ i : n, ∑ j : n, ‖W_off i j‖ ≤ B)
    (hcol : ∀ j : n, ∑ i : n, ‖W_off i j‖ ≤ B) :
    ‖swGenerator E W_off‖ ≤ B / Δ_min := by
  have hentry : ∀ i j : n, ‖swGenerator E W_off i j‖ ≤ ‖W_off i j‖ / Δ_min := by
    intro i j
    simp only [swGenerator]
    by_cases hE : E i = E j
    · simp only [hE, ↓reduceIte, norm_zero]
      exact div_nonneg (norm_nonneg _) (le_of_lt hΔ)
    · simp only [hE, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs]
      by_cases hW : W_off i j = 0
      · simp [hW]
      · exact div_le_div_of_nonneg_left (norm_nonneg _) hΔ (hdet i j hW)
  have hrowS : ∀ i : n, ∑ j : n, ‖swGenerator E W_off i j‖ ≤ B / Δ_min := by
    intro i
    calc ∑ j : n, ‖swGenerator E W_off i j‖
        ≤ ∑ j : n, ‖W_off i j‖ / Δ_min := Finset.sum_le_sum fun j _ => hentry i j
      _ = (∑ j : n, ‖W_off i j‖) / Δ_min := (Finset.sum_div _ _ _).symm
      _ ≤ B / Δ_min := div_le_div_of_nonneg_right (hrow i) (le_of_lt hΔ)
  have hcolS : ∀ j : n, ∑ i : n, ‖swGenerator E W_off i j‖ ≤ B / Δ_min := by
    intro j
    calc ∑ i : n, ‖swGenerator E W_off i j‖
        ≤ ∑ i : n, ‖W_off i j‖ / Δ_min := Finset.sum_le_sum fun i _ => hentry i j
      _ = (∑ i : n, ‖W_off i j‖) / Δ_min := (Finset.sum_div _ _ _).symm
      _ ≤ B / Δ_min := div_le_div_of_nonneg_right (hcol j) (le_of_lt hΔ)
  have hBD : 0 ≤ B / Δ_min := div_nonneg hB (le_of_lt hΔ)
  calc ‖swGenerator E W_off‖
      ≤ Real.sqrt ((B / Δ_min) * (B / Δ_min)) := schur_test_opNorm_le _ hBD hBD hrowS hcolS
    _ = B / Δ_min := Real.sqrt_mul_self hBD

/-- **Closed-form, `S`-free Fock-space RWA bound:**
    Discharges the abstract Schrieffer–Wolff generator `S` completely from spectral detuning
    `Δ_min` and row/column L1 bound `B` on `W_off`. -/
theorem rwa_sparse_detuned_fock_error (E : n → ℝ) (W_res W_off : Matrix n n ℂ)
    (hWr : W_res.IsHermitian) (hWo : W_off.IsHermitian)
    {B Δ_min t : ℝ} (hB : 0 ≤ B) (hΔ : 0 < Δ_min) (ht : 0 ≤ t)
    (hdet : ∀ i j : n, W_off i j ≠ 0 → Δ_min ≤ |E i - E j|)
    (hrow : ∀ i : n, ∑ j : n, ‖W_off i j‖ ≤ B)
    (hcol : ∀ j : n, ∑ i : n, ‖W_off i j‖ ≤ B) :
    let H0 : Matrix n n ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    ‖fockEvol (H0 + W_res + W_off) t - fockEvol (H0 + W_res) t‖ ≤
      2 * (B / Δ_min) + t * ((B / Δ_min) * (2 * ‖W_res‖ + B)) := by
  intro H0
  have hH0 : H0.IsHermitian := by simp [H0, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  have hoff : ∀ i j : n, E i = E j → W_off i j = 0 := by
    intro i j hE
    by_contra hne
    have hd := hdet i j hne
    rw [hE, sub_self, abs_zero] at hd
    linarith
  set S := swGenerator E W_off
  have hSW : H0 * S - S * H0 = W_off := schrieffer_wolff_commutator E W_off hoff
  have hS_le : ‖S‖ ≤ B / Δ_min := swGenerator_opNorm_le E W_off hB hΔ hdet hrow hcol
  have hWo_le : ‖W_off‖ ≤ B := by
    calc ‖W_off‖ ≤ Real.sqrt (B * B) := schur_test_opNorm_le W_off hB hB hrow hcol
      _ = B := Real.sqrt_mul_self hB
  have hcomm : ‖W_res * S - S * W_res‖ ≤ 2 * ‖W_res‖ * (B / Δ_min) := by
    calc ‖W_res * S - S * W_res‖
        ≤ ‖W_res * S‖ + ‖S * W_res‖ := norm_sub_le _ _
      _ ≤ ‖W_res‖ * ‖S‖ + ‖S‖ * ‖W_res‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖W_res‖ * ‖S‖ := by ring
      _ ≤ 2 * ‖W_res‖ * (B / Δ_min) :=
          mul_le_mul_of_nonneg_left hS_le (mul_nonneg (by norm_num) (norm_nonneg _))
  have hSWo : ‖S * W_off‖ ≤ (B / Δ_min) * B := by
    calc ‖S * W_off‖ ≤ ‖S‖ * ‖W_off‖ := norm_mul_le _ _
      _ ≤ (B / Δ_min) * B := mul_le_mul hS_le hWo_le (norm_nonneg _) (div_nonneg hB (le_of_lt hΔ))
  have hbase := rwa_per_gate_fock_error H0 W_res W_off S hH0 hWr hWo hSW ht
  have hlin : ‖W_res * S - S * W_res‖ + ‖S * W_off‖ ≤ (B / Δ_min) * (2 * ‖W_res‖ + B) := by
    linarith
  have hmul : t * (‖W_res * S - S * W_res‖ + ‖S * W_off‖) ≤
      t * ((B / Δ_min) * (2 * ‖W_res‖ + B)) :=
    mul_le_mul_of_nonneg_left hlin ht
  linarith

end SchurTest

/-! ## Section 2: Concrete CAR operator norms & Theorem 7 fast-gate bath-drift bound -/

section CARAndBathDrift

private lemma inner_conjTranspose_mul_self (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    @inner ℂ _ _ v (Matrix.toEuclideanLin (Aᴴ * A) v) =
      ((‖(Matrix.toEuclideanLin A) v‖ ^ 2 : ℝ) : ℂ) := by
  have hdot : ((Matrix.toEuclideanLin (Aᴴ * A)) v).ofLp ⬝ᵥ star v.ofLp =
      ((Matrix.toEuclideanLin A) v).ofLp ⬝ᵥ star ((Matrix.toEuclideanLin A) v).ofLp := by
    change ((Aᴴ * A) *ᵥ v.ofLp) ⬝ᵥ star v.ofLp = (A *ᵥ v.ofLp) ⬝ᵥ star (A *ᵥ v.ofLp)
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    -- LHS: ∑ i, ∑ j, ∑ k, star (A k i) * A k j * v j * star (v i)
    -- RHS: ∑ k, ∑ j, ∑ i, A k j * v j * (star (A k i) * star (v i))
    trans (∑ i : n, ∑ k : n, ∑ j : n, star (A k i) * A k j * v.ofLp j * star (v.ofLp i))
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [EuclideanSpace.inner_eq_star_dotProduct, hdot,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Any fermionic annihilation operator `c` satisfying the canonical anticommutation relation
    `cᴴ * c + c * cᴴ = 1` has `L²` operator norm `‖c‖ ≤ 1` (and hence `‖cᴴ * c‖ ≤ 1`). -/
theorem car_op_norm_le_one (c : Matrix n n ℂ) (hcar : cᴴ * c + c * cᴴ = 1) :
    ‖c‖ ≤ 1 ∧ ‖cᴴ‖ ≤ 1 ∧ ‖cᴴ * c‖ ≤ 1 := by
  have hnorm_pair : ∀ v : EuclideanSpace ℂ n,
      ‖(Matrix.toEuclideanLin c) v‖ ^ 2 + ‖(Matrix.toEuclideanLin cᴴ) v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    have hinner1 := inner_conjTranspose_mul_self c v
    have hinner2 : @inner ℂ _ _ v (Matrix.toEuclideanLin (c * cᴴ) v) =
        ((‖(Matrix.toEuclideanLin cᴴ) v‖ ^ 2 : ℝ) : ℂ) := by
      have hcc : c * cᴴ = (cᴴ)ᴴ * cᴴ := by rw [Matrix.conjTranspose_conjTranspose]
      rw [hcc]
      exact inner_conjTranspose_mul_self cᴴ v
    have hsum : @inner ℂ _ _ v (Matrix.toEuclideanLin (cᴴ * c + c * cᴴ) v) =
        ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [hcar]
      have h1 : Matrix.toEuclideanLin (1 : Matrix n n ℂ) v = v := by
        ext i; simp [Matrix.toEuclideanLin]
      rw [h1, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hadd : @inner ℂ _ _ v (Matrix.toEuclideanLin (cᴴ * c + c * cᴴ) v) =
        @inner ℂ _ _ v (Matrix.toEuclideanLin (cᴴ * c) v) +
        @inner ℂ _ _ v (Matrix.toEuclideanLin (c * cᴴ) v) := by
      rw [map_add, LinearMap.add_apply, inner_add_right]
    rw [hadd, hinner1, hinner2] at hsum
    exact_mod_cast hsum
  have hc : ‖c‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
    change ‖(Matrix.toEuclideanLin c) v‖ ≤ 1 * ‖v‖
    have hsq : ‖(Matrix.toEuclideanLin c) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      nlinarith [hnorm_pair v, sq_nonneg ‖(Matrix.toEuclideanLin cᴴ) v‖]
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin c) v), norm_nonneg v]
  have hcd : ‖cᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
    change ‖(Matrix.toEuclideanLin cᴴ) v‖ ≤ 1 * ‖v‖
    have hsq : ‖(Matrix.toEuclideanLin cᴴ) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      nlinarith [hnorm_pair v, sq_nonneg ‖(Matrix.toEuclideanLin c) v‖]
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin cᴴ) v), norm_nonneg v]
  refine ⟨hc, hcd, ?_⟩
  calc ‖cᴴ * c‖ ≤ ‖cᴴ‖ * ‖c‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul hcd hc (norm_nonneg _) (by norm_num)
    _ = 1 := one_mul 1

/-- Theorem 7 many-body bath Hamiltonian norm bound:
    if `H_bath = ∑_{k=1}^m ω_k n_k` with `|ω_k| ≤ m Δω` and `‖n_k‖ ≤ 1`,
    then `‖H_bath‖ ≤ m^2 Δω`. -/
theorem bath_hamiltonian_norm_le {m : ℕ} (ω : Fin m → ℝ) (n_op : Fin m → Matrix n n ℂ)
    {Δω : ℝ} (hΔ : 0 ≤ Δω)
    (hω : ∀ k : Fin m, |ω k| ≤ (m : ℝ) * Δω)
    (hn : ∀ k : Fin m, ‖n_op k‖ ≤ 1) :
    ‖∑ k : Fin m, (ω k : ℂ) • n_op k‖ ≤ (m : ℝ) ^ 2 * Δω := by
  calc ‖∑ k : Fin m, (ω k : ℂ) • n_op k‖
      ≤ ∑ k : Fin m, ‖(ω k : ℂ) • n_op k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, ((m : ℝ) * Δω) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |ω k| * ‖n_op k‖
            ≤ ((m : ℝ) * Δω) * 1 := mul_le_mul (hω k) (hn k) (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) hΔ)
          _ = (m : ℝ) * Δω := mul_one _
    _ = (m : ℝ) * ((m : ℝ) * Δω) := by simp
    _ = (m : ℝ) ^ 2 * Δω := by ring

private lemma hasDerivAt_fockEvol_local (H : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fockEvol H r) (((-I) • H) * fockEvol H s) s := by
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • ((-I) • H)))
      (NormedSpace.exp ((s : ℂ) • ((-I) • H)) * ((-I) • H)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) ((-I) • H) (s : ℂ)
  have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  have hcomm2 : NormedSpace.exp ((-(I * (s : ℂ))) • H) * ((-I) • H) =
      ((-I) • H) * NormedSpace.exp ((-(I * (s : ℂ))) • H) := by
    have hcommH : Commute H ((-(I * (s : ℂ))) • H) := (Commute.refl H).smul_right _
    have hexpC : Commute H (NormedSpace.exp ((-(I * (s : ℂ))) • H)) := Commute.exp_right hcommH
    calc NormedSpace.exp ((-(I * (s : ℂ))) • H) * ((-I) • H)
        = (-I) • (NormedSpace.exp ((-(I * (s : ℂ))) • H) * H) := by rw [Matrix.mul_smul]
      _ = (-I) • (H * NormedSpace.exp ((-(I * (s : ℂ))) • H)) := by rw [hexpC.eq]
      _ = ((-I) • H) * NormedSpace.exp ((-(I * (s : ℂ))) • H) := by rw [Matrix.smul_mul]
  convert h2 using 1
  · funext u
    unfold fockEvol heat
    congr 1
    rw [smul_neg, ← neg_smul, smul_smul]
    congr 1; ring
  · unfold fockEvol heat
    rw [smul_neg, ← neg_smul, ← hcomm2]
    simp [smul_smul, mul_comm]

private lemma hasDerivAt_fockEvol_neg_local (H : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fockEvol H (-r)) (fockEvol H (-s) * (I • H)) s := by
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H)))
      (NormedSpace.exp ((s : ℂ) • (I • H)) * (I • H)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H) (s : ℂ)
  have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  convert h2 using 1
  · funext u
    unfold fockEvol heat
    congr 1
    rw [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg, smul_smul, mul_comm]
  · unfold fockEvol heat
    simp [smul_smul, mul_comm]

/-- Exact Duhamel perturbation bound for `fockEvol`:
    for Hermitian `A, B` and `τ ≥ 0`, `‖fockEvol (A + B) τ - fockEvol A τ‖ ≤ τ * ‖B‖`.
    Applied to Theorem 7's fast gate (`A = g • H_gate`, `B = H_bath + H_hyb`, `τ = θ / g`),
    this directly yields `(θ / g) * (‖H_bath‖ + ‖H_hyb‖)`. -/
theorem fast_gate_bath_drift_bound (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖fockEvol (A + B) τ - fockEvol A τ‖ ≤ τ * ‖B‖ := by
  let F : ℝ → Matrix n n ℂ := fun s => fockEvol A (-s) * fockEvol (A + B) s
  have hderiv : ∀ s : ℝ, HasDerivAt F (-(I : ℂ) • (fockEvol A (-s) * (B * fockEvol (A + B) s))) s := by
    intro s
    have h1 := hasDerivAt_fockEvol_neg_local A s
    have h2 := hasDerivAt_fockEvol_local (A + B) s
    have hprod := h1.mul h2
    convert hprod using 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_neg, Matrix.neg_mul, smul_add, Matrix.mul_assoc]
    abel
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      ‖-(I : ℂ) • (fockEvol A (-s) * (B * fockEvol (A + B) s))‖ ≤ ‖B‖ := by
    intro s _
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    calc ‖fockEvol A (-s) * (B * fockEvol (A + B) s)‖
        ≤ ‖fockEvol A (-s)‖ * ‖B * fockEvol (A + B) s‖ := norm_mul_le _ _
      _ ≤ ‖fockEvol A (-s)‖ * (‖B‖ * ‖fockEvol (A + B) s‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ 1 * (‖B‖ * 1) := by
          have h1 : ‖fockEvol A (-s)‖ ≤ 1 := norm_fockEvol_le_one A hA (-s)
          have h2 : ‖fockEvol (A + B) s‖ ≤ 1 := norm_fockEvol_le_one (A + B) (hA.add hB) s
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
      _ = ‖B‖ := by ring
  have hdiff0 : ‖F τ - F 0‖ ≤ ‖B‖ * ‖τ - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hderiv s).hasDerivWithinAt) hbound (convex_Icc 0 τ)
      (Set.left_mem_Icc.mpr hτ) (Set.right_mem_Icc.mpr hτ)
  have hdiff : ‖F τ - F 0‖ ≤ ‖B‖ * τ := by
    rw [sub_zero, Real.norm_of_nonneg hτ] at hdiff0
    exact hdiff0
  have hF0 : F 0 = 1 := by simp [F, fockEvol_zero]
  have hmul_eq : fockEvol (A + B) τ - fockEvol A τ = fockEvol A τ * (F τ - F 0) := by
    rw [hF0, Matrix.mul_sub, Matrix.mul_one]
    simp only [F, ← Matrix.mul_assoc]
    have hinv : fockEvol A τ * fockEvol A (-τ) = 1 := by
      rw [← fockEvol_add, add_neg_cancel, fockEvol_zero]
    rw [hinv, Matrix.one_mul]
  calc ‖fockEvol (A + B) τ - fockEvol A τ‖
      = ‖fockEvol A τ * (F τ - F 0)‖ := congrArg norm hmul_eq
    _ ≤ ‖fockEvol A τ‖ * ‖F τ - F 0‖ := norm_mul_le _ _
    _ ≤ 1 * (‖B‖ * τ) := mul_le_mul (norm_fockEvol_le_one A hA τ) hdiff
        (norm_nonneg _) (by norm_num)
    _ = τ * ‖B‖ := by ring

end CARAndBathDrift

/-! ## Section 3: Unitary conjugation covariance & Bare-basis Theorem 8 assembly -/

section BareBasisConjugation

private lemma unitary_conj_pow (U M : Matrix n n ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    ∀ k : ℕ, (U * M * Uᴴ) ^ k = U * M ^ k * Uᴴ
  | 0 => by simp [hU1]
  | k + 1 => by
    rw [pow_succ, unitary_conj_pow U M hU1 hU2 k]
    simp only [Matrix.mul_assoc]
    have hcancel : Uᴴ * (U * (M * Uᴴ)) = M * Uᴴ := by
      rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
    rw [hcancel]
    simp only [pow_succ, Matrix.mul_assoc]

private lemma exp_unitary_conj (U M : Matrix n n ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    NormedSpace.exp (U * M * Uᴴ) = U * NormedSpace.exp M * Uᴴ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  let f : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => U * X * Uᴴ
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by simp }
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • M ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using (NormedSpace.expSeries_summable (𝕂 := ℂ) M)
  have hmap := f.map_tsum hsum
  change ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (U * M * Uᴴ) ^ k =
    f (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • M ^ k)
  rw [hmap]
  congr 1; funext k
  change ((k.factorial : ℂ)⁻¹) • (U * M * Uᴴ) ^ k = U * (((k.factorial : ℂ)⁻¹) • M ^ k) * Uᴴ
  rw [unitary_conj_pow U M hU1 hU2 k]; simp

/-- Exact unitary conjugation covariance of `fockEvol`:
    `fockEvol (U * H * Uᴴ) t = U * fockEvol H t * Uᴴ`. -/
theorem fockEvol_unitary_conj (U H : Matrix n n ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (t : ℝ) :
    fockEvol (U * H * Uᴴ) t = U * fockEvol H t * Uᴴ := by
  unfold fockEvol heat
  have hsmul : (I * (t : ℂ)) • (-(U * H * Uᴴ)) = U * ((I * (t : ℂ)) • (-H)) * Uᴴ := by
    simp
  rw [hsmul, exp_unitary_conj U _ hU1 hU2]

/-- Exact unitary conjugation covariance of `gibbs`:
    `gibbs (U * H * Uᴴ) β = U * gibbs H β * Uᴴ`. -/
theorem gibbs_unitary_conj (U H : Matrix n n ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (β : ℝ) :
    gibbs (U * H * Uᴴ) β = U * gibbs H β * Uᴴ := by
  unfold gibbs partitionFn heat
  have hsmul : (β : ℂ) • (-(U * H * Uᴴ)) = U * ((β : ℂ) • (-H)) * Uᴴ := by
    simp
  rw [hsmul, exp_unitary_conj U _ hU1 hU2]
  have htr : (U * NormedSpace.exp ((β : ℂ) • (-H)) * Uᴴ).trace =
      (NormedSpace.exp ((β : ℂ) • (-H))).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  rw [htr]
  simp

private lemma norm_unitary_conj_le (U M : Matrix n n ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    ‖Uᴴ * M * U‖ ≤ ‖M‖ := by
  have hU_le : ‖U‖ ≤ 1 := norm_unitary_le_one U hU2
  have hUd_le : ‖Uᴴ‖ ≤ 1 := norm_unitary_le_one Uᴴ (by simpa [Matrix.conjTranspose_conjTranspose] using hU1)
  calc ‖Uᴴ * M * U‖
      ≤ ‖Uᴴ * M‖ * ‖U‖ := norm_mul_le _ _
    _ ≤ (‖Uᴴ‖ * ‖M‖) * ‖U‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖M‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hUd_le (norm_nonneg _)) hU_le
        (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = ‖M‖ := by ring

/-- **End-to-end Bare-Basis Theorem 8 Assembly (no abstract `S`, `hdiff_psd`, or `hgs_drift`):**
    Connects a bare-basis quadratic star-graph Hamiltonian `H_quad = U * diagonal(E) * Uᴴ`
    plus bare interaction `W_bare` directly to the dressed-basis Green's function readout,
    discharging all Schrieffer–Wolff generators via `swGenerator` + Schur's test,
    Gibbs projection via `gibbs_ground_state_psd_gap`, and Fermi-sea invariance via
    `fockEvol_eigenvec_exact`. -/
theorem theorem_eight_bare_basis_rwa_assembly [Nonempty n]
    (U : Matrix n n ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (E : n → ℝ) (i₀ : n) {β Δ Δ_min : ℝ} (hβ : 0 ≤ β) (hΔmin : 0 < Δ_min)
    (hgap : ∀ i : n, i ≠ i₀ → E i₀ + Δ ≤ E i)
    (W_bare A_bare B_bare : Matrix n n ℂ)
    (hW : W_bare.IsHermitian) (hA : ‖A_bare‖ ≤ 1) (hB : ‖B_bare‖ ≤ 1)
    (hW_ann : (Uᴴ * W_bare * U) *ᵥ (fockBasisVec i₀).ofLp = 0)
    {M : ℕ} (t : Fin M → ℝ) (ht : ∀ j, 0 ≤ t j)
    (W_res W_off : Fin M → Matrix n n ℂ)
    (hWr : ∀ j, (W_res j).IsHermitian) (hWo : ∀ j, (W_off j).IsHermitian)
    (hsplit : ∀ j, Uᴴ * W_bare * U = W_res j + W_off j)
    (B_sp : Fin M → ℝ) (hBsp : ∀ j, 0 ≤ B_sp j)
    (hdet : ∀ j (a b : n), (W_off j) a b ≠ 0 → Δ_min ≤ |E a - E b|)
    (hrow : ∀ j (a : n), ∑ b : n, ‖(W_off j) a b‖ ≤ B_sp j)
    (hcol : ∀ j (b : n), ∑ a : n, ‖(W_off j) a b‖ ≤ B_sp j)
    (Q : Fin (M + 1) → Matrix n n ℂ)
    (hQnorm : ∀ j : Fin M, ‖Q j.castSucc‖ ≤ 1)
    (hQcomm : ∀ j : Fin M,
      fockEvol (Matrix.diagonal (fun i => (E i : ℂ)) + W_res j) (t j) * Q j.castSucc =
        Q j.succ * fockEvol (Matrix.diagonal (fun i => (E i : ℂ)) + W_res j) (t j))
    (hQinit : Matrix.toEuclideanLin (Q 0)
      (Matrix.toEuclideanLin (Uᴴ * B_bare * U) (fockBasisVec i₀)) =
      Matrix.toEuclideanLin (Uᴴ * B_bare * U) (fockBasisVec i₀)) :
    let H₀_diag : Matrix n n ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let H_bare := U * H₀_diag * Uᴴ + W_bare
    let T := ∑ j : Fin M, t j
    let V : Fin M → Matrix n n ℂ := fun j => fockEvol (H₀_diag + W_res j) (t j)
    let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
    let A_ideal := Complex.exp (I * ((E i₀ * T : ℝ) : ℂ)) *
      @inner ℂ _ _ (fockBasisVec i₀)
        (Matrix.toEuclideanLin ((Uᴴ * A_bare * U) * gateProd M V * (Uᴴ * B_bare * U)) (fockBasisVec i₀))
    ‖G_meas_bare - A_ideal‖ ≤
      2 * β * ‖W_bare‖ +
      2 * ((Fintype.card n - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) +
      ∑ j : Fin M, (2 * (B_sp j / Δ_min) + t j * ((B_sp j / Δ_min) * (2 * ‖W_res j‖ + B_sp j))) := by
  intro H₀_diag H_bare T V G_meas_bare A_ideal
  set W_dr := Uᴴ * W_bare * U
  set A_dr := Uᴴ * A_bare * U
  set B_dr := Uᴴ * B_bare * U
  have hH_conj : H_bare = U * (H₀_diag + W_dr) * Uᴴ := by
    simp only [H_bare, W_dr, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have h1 : U * (Uᴴ * (W_bare * (U * Uᴴ))) = W_bare := by
      rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    rw [h1]
  have hG_eq : G_meas_bare =
      (gibbs (H₀_diag + W_dr) β *
        ((fockEvol (H₀_diag + W_dr) T)ᴴ * A_dr * fockEvol (H₀_diag + W_dr) T * B_dr)).trace := by
    simp only [G_meas_bare, hH_conj, gibbs_unitary_conj U _ hU1 hU2,
      fockEvol_unitary_conj U _ hU1 hU2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    set ρ := gibbs (H₀_diag + W_dr) β
    set E_T := fockEvol (H₀_diag + W_dr) T
    have hA_eq : A_bare = U * A_dr * Uᴴ := by
      simp only [A_dr, Matrix.mul_assoc]
      rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    have hB_eq : B_bare = U * B_dr * Uᴴ := by
      simp only [B_dr, Matrix.mul_assoc]
      rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    rw [hA_eq, hB_eq]
    have hinside :
        U * ρ * Uᴴ * (U * (E_Tᴴ * Uᴴ) * (U * A_dr * Uᴴ) * (U * E_T * Uᴴ) * (U * B_dr * Uᴴ)) =
        U * (ρ * (E_Tᴴ * A_dr * E_T * B_dr)) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      have hU2' : ∀ X : Matrix n n ℂ, Uᴴ * (U * X) = X := fun X => by
        rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
      simp only [hU2']
    rw [hinside, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  rw [hG_eq]
  have hW_dr_herm : W_dr.IsHermitian := by
    simp only [W_dr, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hW.eq, Matrix.mul_assoc]
  have hA_dr : ‖A_dr‖ ≤ 1 := le_trans (norm_unitary_conj_le U A_bare hU1 hU2) hA
  have hB_dr : ‖B_dr‖ ≤ 1 := le_trans (norm_unitary_conj_le U B_bare hU1 hU2) hB
  have hW_dr_norm : ‖W_dr‖ ≤ ‖W_bare‖ := norm_unitary_conj_le U W_bare hU1 hU2
  have hH0_herm : H₀_diag.IsHermitian := by
    simp [H₀_diag, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  set S : Fin M → Matrix n n ℂ := fun j => swGenerator E (W_off j)
  have hSW : ∀ j, H₀_diag * S j - S j * H₀_diag = W_off j := by
    intro j
    refine schrieffer_wolff_commutator E (W_off j) (fun a b hab => ?_)
    by_contra hne
    have hd := hdet j a b hne
    rw [hab, sub_self, abs_zero] at hd
    linarith
  have hdecomp : ∀ j, H₀_diag + W_dr = H₀_diag + W_res j + W_off j := by
    intro j; rw [hsplit j, add_assoc]
  have hmain := theorem_eight_rwa_fock_assembly E i₀ hβ hgap W_dr A_dr B_dr
    hW_dr_herm hA_dr hB_dr hW_ann t ht (fun _ => H₀_diag) W_res W_off S
    (fun _ => hH0_herm) hWr hWo hdecomp hSW Q hQnorm hQcomm hQinit
  have hsum_le : ∑ j : Fin M, (2 * ‖S j‖ + t j * (‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖)) ≤
      ∑ j : Fin M, (2 * (B_sp j / Δ_min) + t j * ((B_sp j / Δ_min) * (2 * ‖W_res j‖ + B_sp j))) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hSj : ‖S j‖ ≤ B_sp j / Δ_min :=
      swGenerator_opNorm_le E (W_off j) (hBsp j) hΔmin (hdet j) (hrow j) (hcol j)
    have hWoj : ‖W_off j‖ ≤ B_sp j := by
      calc ‖W_off j‖ ≤ Real.sqrt (B_sp j * B_sp j) :=
            schur_test_opNorm_le (W_off j) (hBsp j) (hBsp j) (hrow j) (hcol j)
        _ = B_sp j := Real.sqrt_mul_self (hBsp j)
    have hcomm : ‖W_res j * S j - S j * W_res j‖ ≤ 2 * ‖W_res j‖ * (B_sp j / Δ_min) := by
      calc ‖W_res j * S j - S j * W_res j‖
          ≤ ‖W_res j * S j‖ + ‖S j * W_res j‖ := norm_sub_le _ _
        _ ≤ ‖W_res j‖ * ‖S j‖ + ‖S j‖ * ‖W_res j‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖W_res j‖ * ‖S j‖ := by ring
        _ ≤ 2 * ‖W_res j‖ * (B_sp j / Δ_min) :=
            mul_le_mul_of_nonneg_left hSj (mul_nonneg (by norm_num) (norm_nonneg _))
    have hSWo : ‖S j * W_off j‖ ≤ (B_sp j / Δ_min) * B_sp j := by
      calc ‖S j * W_off j‖ ≤ ‖S j‖ * ‖W_off j‖ := norm_mul_le _ _
        _ ≤ (B_sp j / Δ_min) * B_sp j :=
            mul_le_mul hSj hWoj (norm_nonneg _) (div_nonneg (hBsp j) (le_of_lt hΔmin))
    have hlin : ‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖ ≤
        (B_sp j / Δ_min) * (2 * ‖W_res j‖ + B_sp j) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlin (ht j)
    linarith
  have hW_term : 2 * β * ‖W_dr‖ ≤ 2 * β * ‖W_bare‖ :=
    mul_le_mul_of_nonneg_left hW_dr_norm (mul_nonneg (by norm_num) hβ)
  calc ‖(gibbs (H₀_diag + W_dr) β * ((fockEvol (H₀_diag + W_dr) T)ᴴ * A_dr *
          fockEvol (H₀_diag + W_dr) T * B_dr)).trace - A_ideal‖
      ≤ 2 * β * ‖W_dr‖ + 2 * ((Fintype.card n - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) +
          ∑ j : Fin M, (2 * ‖S j‖ + t j * (‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖)) :=
        hmain
    _ ≤ 2 * β * ‖W_bare‖ + 2 * ((Fintype.card n - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) +
          ∑ j : Fin M, (2 * (B_sp j / Δ_min) + t j * ((B_sp j / Δ_min) * (2 * ‖W_res j‖ + B_sp j))) := by
        linarith

end BareBasisConjugation

end ImpurityComplexity
