import ImpurityComplexity.GibbsLipschitz
import ImpurityComplexity.HardnessAssembly
import Mathlib.Analysis.Matrix.Order

/-!
# End-to-end many-body Fock-space assembly for Theorems 7 and 8

This module closes the final many-body Fock-space assembly for Theorems 7 ($\mathsf{DQC1}$-hardness)
and 8 ($\mathsf{BQP}$-hardness) on arbitrary finite-dimensional Fock spaces `Matrix n n ℂ`:

1. `fock_circuit_composition_error`: telescoping `M`-gate Fock-space unitary product bound
   `‖(U(∑ t_j) - ∏ V_j) * P₀‖ ≤ ∑ ε_j` for a time-independent Hermitian Fock-space Hamiltonian `H`
   and unitary step operators `V_j` preserving the encoded subspace (`V_j * P_{j-1} = P_j * V_j`).
2. `normalized_trace_correlator_perturbation`: for any unitary `U, V` and contractions `A, B`,
   `‖d⁻¹ Tr(U† A U B) - d⁻¹ Tr(V† A V B)‖ ≤ 2 ‖U - V‖`.
3. `theorem_seven_fock_assembly`: end-to-end many-body Fock-space assembly for Theorem 7,
   bounding the actual infinite-temperature Fock-space correlator readout
   `(1 + Re(d⁻¹ Tr(e^{i T H} A e^{-i T H} B))) / 2` against the ideal `M`-gate `DQC1` trace
   readout by `∑ ε_j`.
4. `density_to_pure_state_trace_le`: for a trace-1 density matrix `ρ` satisfying
   `(ρ - p • |ψ⟩⟨ψ|).PosSemidef` (`‖ψ‖ = 1`, `p ≤ 1`),
   `‖((ρ - |ψ⟩⟨ψ|) * X).trace‖ ≤ 2 * (1 - p)` for every contraction `X`.
5. `theorem_eight_fock_assembly`: end-to-end many-body Fock-space assembly for Theorem 8,
   combining `gibbs_lipschitz`, `density_to_pure_state_trace_le`, and
   `fock_circuit_composition_error` to bound the actual finite-`β` equilibrium Fock-space
   Green's function `Tr(gibbs (H₀ + W) β * e^{i T H} A e^{-i T H} B)` against the ideal `M`-gate
   circuit amplitude `e^{i E₀ T} ⟨ψ, A V B ψ⟩`.
-/

namespace ImpurityComplexity

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Section 1: Fock-space unitary evolution and M-gate telescoping composition -/

section FockComposition

private lemma toEuclideanLin_ofLp (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    (Matrix.toEuclideanLin A v).ofLp = A *ᵥ v.ofLp := rfl

private lemma norm_toEuclideanLin_le (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm _ _

private lemma inner_toEuclideanLin_conjTranspose (A : Matrix n n ℂ) (v w : EuclideanSpace ℂ n) :
    @inner ℂ _ _ v (Matrix.toEuclideanLin Aᴴ w) = @inner ℂ _ _ (Matrix.toEuclideanLin A v) w := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp, dotProduct,
    Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Time evolution operator `U(t) = exp(-i t H)` on Fock space `Matrix n n ℂ`. -/
noncomputable def fockEvol (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  heat H (I * (t : ℂ))

lemma fockEvol_add (H : Matrix n n ℂ) (t₁ t₂ : ℝ) :
    fockEvol H (t₁ + t₂) = fockEvol H t₁ * fockEvol H t₂ := by
  unfold fockEvol
  rw [← heat_add]
  congr 1
  push_cast
  ring

lemma fockEvol_zero (H : Matrix n n ℂ) : fockEvol H 0 = 1 := by
  simp [fockEvol, heat_zero]

lemma fockEvol_conjTranspose (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (fockEvol H t)ᴴ = fockEvol H (-t) := by
  unfold fockEvol heat
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_neg, hH.eq]
  congr 1
  simp [Complex.conj_ofReal]

lemma fockEvol_unitary_left (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (fockEvol H t)ᴴ * fockEvol H t = 1 := by
  rw [fockEvol_conjTranspose H hH t, ← fockEvol_add, neg_add_cancel, fockEvol_zero]

lemma fockEvol_unitary_right (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    fockEvol H t * (fockEvol H t)ᴴ = 1 := by
  rw [fockEvol_conjTranspose H hH t, ← fockEvol_add, add_neg_cancel, fockEvol_zero]

lemma norm_unitary_le_one (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  change ‖Matrix.toEuclideanLin U v‖ ≤ ‖v‖
  have hsq : ‖Matrix.toEuclideanLin U v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : @inner ℂ _ _ (Matrix.toEuclideanLin U v) (Matrix.toEuclideanLin U v) =
        @inner ℂ _ _ v v := by
      rw [← inner_toEuclideanLin_conjTranspose]
      have h2 : Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U v) = v := by
        ext i
        change (Uᴴ *ᵥ (U *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      rw [h2]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (Matrix.toEuclideanLin U v), norm_nonneg v]

lemma norm_fockEvol_le_one (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    ‖fockEvol H t‖ ≤ 1 :=
  norm_unitary_le_one _ (fockEvol_unitary_left H hH t)

/-- Left-ordered product `V_{k-1} * ... * V_0` of the first `k` gate unitaries. -/
noncomputable def gateProd : (k : ℕ) → (Fin k → Matrix n n ℂ) → Matrix n n ℂ
  | 0, _ => 1
  | k + 1, V => V (Fin.last k) * gateProd k (fun i => V i.castSucc)

lemma gateProd_unitary :
    ∀ (k : ℕ) (V : Fin k → Matrix n n ℂ),
      (∀ j : Fin k, (V j)ᴴ * V j = 1) →
      (gateProd k V)ᴴ * gateProd k V = 1
  | 0, _, _ => by simp [gateProd]
  | k + 1, V, hV => by
    have ih := gateProd_unitary k (fun i => V i.castSucc) (fun i => hV i.castSucc)
    simp only [gateProd, conjTranspose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V (Fin.last k))ᴴ, hV (Fin.last k),
      Matrix.one_mul, ih]

lemma gateProd_comm :
    ∀ (k : ℕ) (V : Fin k → Matrix n n ℂ) (P : Fin (k + 1) → Matrix n n ℂ),
      (∀ j : Fin k, V j * P j.castSucc = P j.succ * V j) →
      gateProd k V * P 0 = P (Fin.last k) * gateProd k V
  | 0, _, _, _ => by simp [gateProd]
  | k + 1, V, P, hP => by
    have ih := gateProd_comm k (fun i => V i.castSucc) (fun i => P i.castSucc)
      (fun i => hP i.castSucc)
    change gateProd k (fun i => V i.castSucc) * P 0 =
      P (Fin.last k).castSucc * gateProd k (fun i => V i.castSucc) at ih
    simp only [gateProd]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
    have hlast := hP (Fin.last k)
    have hsucc : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    rw [hlast, hsucc, Matrix.mul_assoc]

/-- **Multi-gate Fock-space telescoping composition bound:**
    For a time-independent Hermitian Fock-space Hamiltonian `H`, gate durations `t : Fin M → ℝ`,
    unitary step operators `V : Fin M → Matrix n n ℂ`, and subspace projectors
    `P : Fin (M + 1) → Matrix n n ℂ` satisfying:
    - subspace preservation `V j * P j.castSucc = P j.succ * V j`, and
    - per-gate Fock-space error `‖(fockEvol H (t j) - V j) * P j.castSucc‖ ≤ ε j`,
    the full `M`-gate Fock-space evolution satisfies:
    `‖(fockEvol H (∑ j, t j) - gateProd M V) * P 0‖ ≤ ∑ j, ε j`. -/
theorem fock_circuit_composition_error (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∀ (M : ℕ) (t : Fin M → ℝ) (V : Fin M → Matrix n n ℂ)
      (P : Fin (M + 1) → Matrix n n ℂ) (ε : Fin M → ℝ),
      (∀ j : Fin M, (V j)ᴴ * V j = 1) →
      (∀ j : Fin M, V j * P j.castSucc = P j.succ * V j) →
      (∀ j : Fin M, ‖(fockEvol H (t j) - V j) * P j.castSucc‖ ≤ ε j) →
      ‖(fockEvol H (∑ j, t j) - gateProd M V) * P 0‖ ≤ ∑ j, ε j
  | 0, _, _, P, _, _, _, _ => by
    simp [gateProd, fockEvol_zero]
  | M + 1, t, V, P, ε, hVunit, hPcomm, herr => by
    let t' : Fin M → ℝ := fun j => t j.castSucc
    let V' : Fin M → Matrix n n ℂ := fun j => V j.castSucc
    let P' : Fin (M + 1) → Matrix n n ℂ := fun j => P j.castSucc
    let ε' : Fin M → ℝ := fun j => ε j.castSucc
    have ih := fock_circuit_composition_error H hH M t' V' P' ε'
      (fun j => hVunit j.castSucc)
      (fun j => hPcomm j.castSucc)
      (fun j => herr j.castSucc)
    have hPprod : gateProd M V' * P 0 = P (Fin.last M).castSucc * gateProd M V' :=
      gateProd_comm M V' P' (fun j => hPcomm j.castSucc)
    have hsum_t : ∑ j : Fin (M + 1), t j = t (Fin.last M) + ∑ j : Fin M, t' j := by
      rw [Fin.sum_univ_castSucc, add_comm]
    have hsum_ε : ∑ j : Fin (M + 1), ε j = ε (Fin.last M) + ∑ j : Fin M, ε' j := by
      rw [Fin.sum_univ_castSucc, add_comm]
    rw [hsum_t, hsum_ε, fockEvol_add]
    simp only [gateProd]
    have hteles : (fockEvol H (t (Fin.last M)) * fockEvol H (∑ j, t' j) -
          V (Fin.last M) * gateProd M V') * P 0 =
        fockEvol H (t (Fin.last M)) * ((fockEvol H (∑ j, t' j) - gateProd M V') * P 0) +
        ((fockEvol H (t (Fin.last M)) - V (Fin.last M)) * P (Fin.last M).castSucc) *
          gateProd M V' := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      rw [← hPprod]
      abel
    rw [hteles]
    have hVprod_unit : (gateProd M V')ᴴ * gateProd M V' = 1 :=
      gateProd_unitary M V' (fun j => hVunit j.castSucc)
    have hnorm_U : ‖fockEvol H (t (Fin.last M))‖ ≤ 1 := norm_fockEvol_le_one H hH _
    have hnorm_Vp : ‖gateProd M V'‖ ≤ 1 := norm_unitary_le_one _ hVprod_unit
    have hterm1 : ‖fockEvol H (t (Fin.last M)) * ((fockEvol H (∑ j, t' j) - gateProd M V') * P 0)‖ ≤
        ∑ j : Fin M, ε' j := by
      calc _ ≤ ‖fockEvol H (t (Fin.last M))‖ * ‖(fockEvol H (∑ j, t' j) - gateProd M V') * P 0‖ :=
            norm_mul_le _ _
        _ ≤ 1 * (∑ j : Fin M, ε' j) :=
            mul_le_mul hnorm_U ih (norm_nonneg _) zero_le_one
        _ = ∑ j : Fin M, ε' j := one_mul _
    have hterm2 : ‖((fockEvol H (t (Fin.last M)) - V (Fin.last M)) * P (Fin.last M).castSucc) *
        gateProd M V'‖ ≤ ε (Fin.last M) := by
      calc _ ≤ ‖(fockEvol H (t (Fin.last M)) - V (Fin.last M)) * P (Fin.last M).castSucc‖ *
              ‖gateProd M V'‖ := norm_mul_le _ _
        _ ≤ ε (Fin.last M) * 1 :=
            mul_le_mul (herr (Fin.last M)) hnorm_Vp (norm_nonneg _)
              ((norm_nonneg _).trans (herr (Fin.last M)))
        _ = ε (Fin.last M) := mul_one _
    calc ‖fockEvol H (t (Fin.last M)) * ((fockEvol H (∑ j, t' j) - gateProd M V') * P 0) +
          ((fockEvol H (t (Fin.last M)) - V (Fin.last M)) * P (Fin.last M).castSucc) *
            gateProd M V'‖
        ≤ ‖fockEvol H (t (Fin.last M)) * ((fockEvol H (∑ j, t' j) - gateProd M V') * P 0)‖ +
          ‖((fockEvol H (t (Fin.last M)) - V (Fin.last M)) * P (Fin.last M).castSucc) *
            gateProd M V'‖ := norm_add_le _ _
      _ ≤ (∑ j : Fin M, ε' j) + ε (Fin.last M) := add_le_add hterm1 hterm2
      _ = ε (Fin.last M) + ∑ j : Fin M, ε' j := add_comm _ _

end FockComposition

/-! ## Section 2: End-to-end Fock-space assembly for Theorem 7 (DQC1-hardness) -/

section TheoremSevenFock

lemma norm_trace_le_card_mul_opNorm (M : Matrix n n ℂ) :
    ‖M.trace‖ ≤ (Fintype.card n : ℝ) * ‖M‖ := by
  rw [Matrix.trace]
  calc ‖∑ i : n, M i i‖
      ≤ ∑ i : n, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : n, ‖M‖ := Finset.sum_le_sum fun i _ => norm_apply_le_l2_opNorm M i i
    _ = (Fintype.card n : ℝ) * ‖M‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Normalized-trace correlator perturbation bound:**
    For any unitary matrices `U, V` and contractions `A, B` (`‖A‖, ‖B‖ ≤ 1`) on a non-empty
    Fock space of dimension `d = Fintype.card n`,
    `‖d⁻¹ Tr(U† A U B) - d⁻¹ Tr(V† A V B)‖ ≤ 2 * ‖U - V‖`. -/
theorem normalized_trace_correlator_perturbation [Nonempty n]
    (U V A B : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖((Fintype.card n : ℂ)⁻¹) * (Uᴴ * A * U * B).trace -
      ((Fintype.card n : ℂ)⁻¹) * (Vᴴ * A * V * B).trace‖ ≤ 2 * ‖U - V‖ := by
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : ((Fintype.card n : ℂ)⁻¹) * (Uᴴ * A * U * B).trace -
      ((Fintype.card n : ℂ)⁻¹) * (Vᴴ * A * V * B).trace =
      ((Fintype.card n : ℂ)⁻¹) * ((Uᴴ * A * U * B - Vᴴ * A * V * B).trace) := by
    rw [Matrix.trace_sub, mul_sub]
  rw [h1, norm_mul, norm_inv, Complex.norm_natCast]
  have hdiff : Uᴴ * A * U * B - Vᴴ * A * V * B =
      (U - V)ᴴ * A * U * B + Vᴴ * A * (U - V) * B := by
    rw [conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hU1 : ‖U‖ ≤ 1 := norm_unitary_le_one U hU
  have hV1 : ‖Vᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact norm_unitary_le_one V hV
  have hUVH : ‖(U - V)ᴴ‖ = ‖U - V‖ := Matrix.l2_opNorm_conjTranspose _
  have hnorm_diff : ‖Uᴴ * A * U * B - Vᴴ * A * V * B‖ ≤ 2 * ‖U - V‖ := by
    rw [hdiff]
    have hleft : ‖(U - V)ᴴ * A * U * B‖ ≤ ‖U - V‖ := by
      calc ‖(U - V)ᴴ * A * U * B‖
          ≤ ‖(U - V)ᴴ * A * U‖ * ‖B‖ := norm_mul_le _ _
        _ ≤ (‖(U - V)ᴴ * A‖ * ‖U‖) * 1 :=
            mul_le_mul (norm_mul_le _ _) hB (norm_nonneg _) (by positivity)
        _ ≤ ((‖(U - V)ᴴ‖ * ‖A‖) * 1) * 1 := by
            gcongr; exact norm_mul_le _ _
        _ ≤ ((‖U - V‖ * 1) * 1) * 1 := by
            rw [hUVH]; gcongr
        _ = ‖U - V‖ := by ring
    have hright : ‖Vᴴ * A * (U - V) * B‖ ≤ ‖U - V‖ := by
      calc ‖Vᴴ * A * (U - V) * B‖
          ≤ ‖Vᴴ * A * (U - V)‖ * ‖B‖ := norm_mul_le _ _
        _ ≤ (‖Vᴴ * A‖ * ‖U - V‖) * 1 :=
            mul_le_mul (norm_mul_le _ _) hB (norm_nonneg _) (by positivity)
        _ ≤ ((‖Vᴴ‖ * ‖A‖) * ‖U - V‖) * 1 := by
            gcongr; exact norm_mul_le _ _
        _ ≤ ((1 * 1) * ‖U - V‖) * 1 := by gcongr
        _ = ‖U - V‖ := by ring
    calc ‖(U - V)ᴴ * A * U * B + Vᴴ * A * (U - V) * B‖
        ≤ ‖(U - V)ᴴ * A * U * B‖ + ‖Vᴴ * A * (U - V) * B‖ := norm_add_le _ _
      _ ≤ ‖U - V‖ + ‖U - V‖ := add_le_add hleft hright
      _ = 2 * ‖U - V‖ := by ring
  calc (Fintype.card n : ℝ)⁻¹ * ‖(Uᴴ * A * U * B - Vᴴ * A * V * B).trace‖
      ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card n : ℝ) * ‖Uᴴ * A * U * B - Vᴴ * A * V * B‖) :=
        mul_le_mul_of_nonneg_left (norm_trace_le_card_mul_opNorm _) (by positivity)
    _ = ‖Uᴴ * A * U * B - Vᴴ * A * V * B‖ := by field_simp
    _ ≤ 2 * ‖U - V‖ := hnorm_diff

/-- **Theorem 7 (End-to-end many-body Fock-space assembly):**
    For a time-independent Hermitian Fock-space Hamiltonian `H` on a non-empty Fock space `n`,
    impurity contractions `A, B` (`‖A‖, ‖B‖ ≤ 1`), and an `M`-gate unitary circuit
    `V_circ = gateProd M V` approximating `fockEvol H (∑ t_j)` with per-gate operator-norm
    errors `‖fockEvol H (t j) - V j‖ ≤ ε j`, the actual infinite-temperature Fock-space
    correlator `C(T) = d⁻¹ Tr(e^{i T H} A e^{-i T H} B)` satisfies:
    `|(1 + Re C(T)) / 2 - (1 + Re (d⁻¹ Tr(V_circ† A V_circ B))) / 2| ≤ ∑ j, ε j`. -/
theorem theorem_seven_fock_assembly [Nonempty n]
    (H A B : Matrix n n ℂ) (hH : H.IsHermitian) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {M : ℕ} (t : Fin M → ℝ) (V : Fin M → Matrix n n ℂ) (ε : Fin M → ℝ)
    (hVunit : ∀ j : Fin M, (V j)ᴴ * V j = 1)
    (herr : ∀ j : Fin M, ‖fockEvol H (t j) - V j‖ ≤ ε j) :
    let T := ∑ j : Fin M, t j
    let c_exact := ((Fintype.card n : ℂ)⁻¹) * ((fockEvol H T)ᴴ * A * fockEvol H T * B).trace
    let τ_ideal := ((Fintype.card n : ℂ)⁻¹) * ((gateProd M V)ᴴ * A * gateProd M V * B).trace
    |(1 + c_exact.re) / 2 - (1 + τ_ideal.re) / 2| ≤ ∑ j : Fin M, ε j := by
  intro T c_exact τ_ideal
  have hcomp : ‖fockEvol H T - gateProd M V‖ ≤ ∑ j : Fin M, ε j := by
    have h := fock_circuit_composition_error H hH M t V (fun _ => 1) ε hVunit
      (fun j => by simp) (fun j => by simpa using herr j)
    simpa [T] using h
  have hVprod_unit : (gateProd M V)ᴴ * gateProd M V = 1 := gateProd_unitary M V hVunit
  have hpert := normalized_trace_correlator_perturbation (fockEvol H T) (gateProd M V) A B
    (fockEvol_unitary_left H hH T) hVprod_unit hA hB
  have hre : |c_exact.re - τ_ideal.re| ≤ 2 * ∑ j : Fin M, ε j := by
    calc |c_exact.re - τ_ideal.re|
        = |(c_exact - τ_ideal).re| := by rw [Complex.sub_re]
      _ ≤ ‖c_exact - τ_ideal‖ := Complex.abs_re_le_norm _
      _ ≤ 2 * ‖fockEvol H T - gateProd M V‖ := hpert
      _ ≤ 2 * ∑ j : Fin M, ε j := mul_le_mul_of_nonneg_left hcomp (by norm_num)
  have heq : (1 + c_exact.re) / 2 - (1 + τ_ideal.re) / 2 = (c_exact.re - τ_ideal.re) / 2 := by ring
  rw [heq, abs_div, abs_two]
  linarith

end TheoremSevenFock

/-! ## Section 3: End-to-end Fock-space assembly for Theorem 8 (BQP-hardness) -/

section TheoremEightFock

/-- Rank-1 projector `P₀ = |ψ⟩⟨ψ|` for a state vector `ψ : EuclideanSpace ℂ n`. -/
def rankOneProj (ψ : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

lemma rankOneProj_trace_mul (ψ : EuclideanSpace ℂ n) (X : Matrix n n ℂ) :
    (rankOneProj ψ * X).trace = @inner ℂ _ _ ψ (Matrix.toEuclideanLin X ψ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneProj, Matrix.of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp, dotProduct, Matrix.mulVec,
    Pi.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma psd_trace_mul_le {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (X : Matrix n n ℂ) :
    ‖(ρ * X).trace‖ ≤ ρ.trace.re * ‖X‖ := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  replace hB : ρ = Bᴴ * B := hB
  subst hB
  have htr_id : ∀ Y : Matrix n n ℂ,
      (Bᴴ * B * Y).trace =
      ∑ j : n, @inner ℂ _ _ (WithLp.toLp 2 fun k => star (B j k))
        (Matrix.toEuclideanLin Y (WithLp.toLp 2 fun k => star (B j k))) := by
    intro Y
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Bᴴ, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp, dotProduct, Matrix.mulVec,
      Pi.star_apply, Finset.sum_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have htr_re : (Bᴴ * B).trace.re =
      ∑ j : n, ‖(WithLp.toLp 2 fun k => star (B j k) : EuclideanSpace ℂ n)‖ ^ 2 := by
    have h1 := htr_id 1
    rw [Matrix.mul_one] at h1
    have h2 := congrArg Complex.re h1
    rw [h2, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1v : Matrix.toEuclideanLin (1 : Matrix n n ℂ)
        (WithLp.toLp 2 fun k => star (B j k)) = WithLp.toLp 2 fun k => star (B j k) := by
      ext i; simp
    rw [h1v, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [htr_id X, htr_re, Finset.sum_mul]
  calc ‖∑ j : n, @inner ℂ _ _ (WithLp.toLp 2 fun k => star (B j k))
          (Matrix.toEuclideanLin X (WithLp.toLp 2 fun k => star (B j k)))‖
      ≤ ∑ j : n, ‖@inner ℂ _ _ (WithLp.toLp 2 fun k => star (B j k))
          (Matrix.toEuclideanLin X (WithLp.toLp 2 fun k => star (B j k)))‖ := norm_sum_le _ _
    _ ≤ ∑ j : n, ‖(WithLp.toLp 2 fun k => star (B j k) : EuclideanSpace ℂ n)‖ ^ 2 * ‖X‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        set b : EuclideanSpace ℂ n := WithLp.toLp 2 fun k => star (B j k)
        calc ‖@inner ℂ _ _ b (Matrix.toEuclideanLin X b)‖
            ≤ ‖b‖ * ‖Matrix.toEuclideanLin X b‖ := norm_inner_le_norm _ _
          _ ≤ ‖b‖ * (‖X‖ * ‖b‖) :=
              mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le X b) (norm_nonneg _)
          _ = ‖b‖ ^ 2 * ‖X‖ := by ring

/-- **Thermal-state to ground-state projector bound:**
    If `ρ` is a trace-1 density matrix (`ρ.trace = 1`) satisfying `(ρ - p • P₀).PosSemidef` for a
    normalized state `ψ` (`‖ψ‖ = 1`, `P₀ = rankOneProj ψ`, `p ≤ 1`), then for every contraction
    `X` (`‖X‖ ≤ 1`), `‖((ρ - P₀) * X).trace‖ ≤ 2 * (1 - p)`. -/
theorem density_to_pure_state_trace_le
    (ρ X : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) {p : ℝ}
    (hψ : ‖ψ‖ = 1) (hX : ‖X‖ ≤ 1) (hp1 : p ≤ 1)
    (hρ_tr : ρ.trace = 1)
    (hdiff_psd : (ρ - (p : ℂ) • rankOneProj ψ).PosSemidef) :
    ‖((ρ - rankOneProj ψ) * X).trace‖ ≤ 2 * (1 - p) := by
  have hP_tr : (rankOneProj ψ).trace = 1 := by
    have h1 := rankOneProj_trace_mul ψ 1
    rw [Matrix.mul_one] at h1
    rw [h1]
    have h2 : Matrix.toEuclideanLin (1 : Matrix n n ℂ) ψ = ψ := by
      ext i; simp
    rw [h2, inner_self_eq_norm_sq_to_K, hψ]
    simp
  have hdiff_tr : (ρ - (p : ℂ) • rankOneProj ψ).trace.re = 1 - p := by
    rw [Matrix.trace_sub, Matrix.trace_smul, hρ_tr, hP_tr]
    simp
  have h1 : ‖((ρ - (p : ℂ) • rankOneProj ψ) * X).trace‖ ≤ 1 - p := by
    calc ‖((ρ - (p : ℂ) • rankOneProj ψ) * X).trace‖
        ≤ (ρ - (p : ℂ) • rankOneProj ψ).trace.re * ‖X‖ := psd_trace_mul_le hdiff_psd X
      _ = (1 - p) * ‖X‖ := by rw [hdiff_tr]
      _ ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left hX (by linarith)
      _ = 1 - p := mul_one _
  have h2 : ‖(((p : ℂ) - 1) • (rankOneProj ψ * X)).trace‖ ≤ 1 - p := by
    rw [Matrix.trace_smul, smul_eq_mul, norm_mul, rankOneProj_trace_mul]
    have hp_norm : ‖((p : ℂ) - 1)‖ = 1 - p := by
      rw [show (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    rw [hp_norm]
    have hinner : ‖@inner ℂ _ _ ψ (Matrix.toEuclideanLin X ψ)‖ ≤ 1 := by
      calc ‖@inner ℂ _ _ ψ (Matrix.toEuclideanLin X ψ)‖
          ≤ ‖ψ‖ * ‖Matrix.toEuclideanLin X ψ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖X‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le X ψ) (norm_nonneg _)
        _ ≤ 1 * (1 * 1) := by rw [hψ]; gcongr
        _ = 1 := by ring
    calc (1 - p) * ‖@inner ℂ _ _ ψ (Matrix.toEuclideanLin X ψ)‖
        ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left hinner (by linarith)
      _ = 1 - p := mul_one _
  have hsplit : ((ρ - rankOneProj ψ) * X).trace =
      ((ρ - (p : ℂ) • rankOneProj ψ) * X).trace +
      (((p : ℂ) - 1) • (rankOneProj ψ * X)).trace := by
    rw [← Matrix.trace_add]
    congr 1
    simp only [Matrix.sub_mul, Matrix.smul_mul, sub_smul, one_smul]
    abel
  rw [hsplit]
  calc _ ≤ ‖((ρ - (p : ℂ) • rankOneProj ψ) * X).trace‖ +
          ‖(((p : ℂ) - 1) • (rankOneProj ψ * X)).trace‖ := norm_add_le _ _
    _ ≤ (1 - p) + (1 - p) := add_le_add h1 h2
    _ = 2 * (1 - p) := by ring

/-- **Theorem 8 (End-to-end many-body Fock-space assembly):**
    On any finite-dimensional Fock space `Matrix n n ℂ`, let `H = H₀ + W` be a time-independent
    Hermitian Hamiltonian (`H₀, W` Hermitian), `β ≥ 0`, `ψ` a normalized ground state of `H₀`
    (`‖ψ‖ = 1`, `P₀ = rankOneProj ψ`, thermal ground-state population `p` with
    `(gibbs H₀ β - p • P₀).PosSemidef`), `A, B` contractions (`‖A‖, ‖B‖ ≤ 1`), and
    `V_circ = gateProd M V` an `M`-gate unitary circuit on the active subspace `Q`
    (`Q 0 *ᵥ (B *ᵥ ψ) = B *ᵥ ψ`, `V j * Q j.castSucc = Q j.succ * V j`) with per-gate errors
    `‖(fockEvol H (t j) - V j) * Q j.castSucc‖ ≤ ε j`, and ground-state evolution drift
    `‖fockEvol H T *ᵥ ψ - e^{-i E₀ T} • ψ‖ ≤ ε_gs`.
    Then the actual finite-`β` equilibrium Fock-space Green's function
    `G_meas = (gibbs H β * ((fockEvol H T)ᴴ * A * fockEvol H T * B)).trace`
    approximates `A_ideal = e^{i E₀ T} * ⟨ψ, A (V_circ (B ψ))⟩` within
    `2 * β * ‖W‖ + 2 * (1 - p) + ε_gs + ∑ j, ε j`. -/
theorem theorem_eight_fock_assembly [Nonempty n]
    (H₀ W A B : Matrix n n ℂ)
    (hH₀ : H₀.IsHermitian) (hW : W.IsHermitian)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {β E₀ p ε_gs : ℝ} (hβ : 0 ≤ β) (hp1 : p ≤ 1)
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1)
    (hdiff_psd : (gibbs H₀ β - (p : ℂ) • rankOneProj ψ).PosSemidef)
    {M : ℕ} (t : Fin M → ℝ) (V : Fin M → Matrix n n ℂ)
    (Q : Fin (M + 1) → Matrix n n ℂ) (ε : Fin M → ℝ)
    (hVunit : ∀ j : Fin M, (V j)ᴴ * V j = 1)
    (hQcomm : ∀ j : Fin M, V j * Q j.castSucc = Q j.succ * V j)
    (hQinit : Matrix.toEuclideanLin (Q 0) (Matrix.toEuclideanLin B ψ) = Matrix.toEuclideanLin B ψ)
    (herr : ∀ j : Fin M, ‖(fockEvol (H₀ + W) (t j) - V j) * Q j.castSucc‖ ≤ ε j)
    (hgs_drift : ‖Matrix.toEuclideanLin (fockEvol (H₀ + W) (∑ j, t j)) ψ -
        Complex.exp (-I * (E₀ * ∑ j, t j : ℝ)) • ψ‖ ≤ ε_gs) :
    let H := H₀ + W
    let T := ∑ j : Fin M, t j
    let G_meas := (gibbs H β * ((fockEvol H T)ᴴ * A * fockEvol H T * B)).trace
    let A_ideal := Complex.exp (I * (E₀ * T : ℝ)) *
      @inner ℂ _ _ ψ (Matrix.toEuclideanLin (A * gateProd M V * B) ψ)
    ‖G_meas - A_ideal‖ ≤ 2 * β * ‖W‖ + 2 * (1 - p) + ε_gs + ∑ j : Fin M, ε j := by
  intro H T G_meas A_ideal
  have hH : H.IsHermitian := hH₀.add hW
  set U := fockEvol H T with hUdef
  set X := Uᴴ * A * U * B with hXdef
  have hU1 : ‖U‖ ≤ 1 := norm_fockEvol_le_one H hH T
  have hUH1 : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU1
  have hX1 : ‖X‖ ≤ 1 := by
    calc ‖Uᴴ * A * U * B‖
        ≤ ‖Uᴴ * A * U‖ * ‖B‖ := norm_mul_le _ _
      _ ≤ (‖Uᴴ * A‖ * ‖U‖) * 1 := mul_le_mul (norm_mul_le _ _) hB (norm_nonneg _) (by positivity)
      _ ≤ ((‖Uᴴ‖ * ‖A‖) * 1) * 1 := by gcongr; exact norm_mul_le _ _
      _ ≤ ((1 * 1) * 1) * 1 := by gcongr
      _ = 1 := by ring
  -- Step 1: Gibbs Lipschitz perturbation H₀ + W → H₀ (≤ 2 β ‖W‖)
  have hstep1 : ‖(gibbs H β * X).trace - (gibbs H₀ β * X).trace‖ ≤ 2 * β * ‖W‖ := by
    have h1 := gibbs_lipschitz H₀ W hH₀ hW hβ X hX1
    rwa [Matrix.sub_mul, Matrix.trace_sub] at h1
  -- Step 2: Thermal state gibbs H₀ β → ground-state projector P₀ = |ψ⟩⟨ψ| (≤ 2 (1 - p))
  have hgibbs_tr : (gibbs H₀ β).trace = 1 := by
    unfold gibbs
    rw [Matrix.trace_smul, smul_eq_mul]
    have hne : partitionFn H₀ β ≠ 0 := by
      have hpos := partitionFn_re_pos H₀ hH₀ β
      intro hz; rw [hz] at hpos; simp at hpos
    exact inv_mul_cancel₀ hne
  have hstep2 : ‖(gibbs H₀ β * X).trace - @inner ℂ _ _ ψ (Matrix.toEuclideanLin X ψ)‖ ≤
      2 * (1 - p) := by
    rw [← rankOneProj_trace_mul ψ X, ← Matrix.trace_sub, ← Matrix.sub_mul]
    exact density_to_pure_state_trace_le (gibbs H₀ β) X ψ hψ hX1 hp1 hgibbs_tr hdiff_psd
  -- Step 3: Ground-state evolution drift + M-gate Fock-space composition error
  have hcomp : ‖(U - gateProd M V) * Q 0‖ ≤ ∑ j : Fin M, ε j :=
    fock_circuit_composition_error H hH M t V Q ε hVunit hQcomm herr
  have hsumε_nn : 0 ≤ ∑ j : Fin M, ε j := (norm_nonneg _).trans hcomp
  have hinner_eq : @inner ℂ _ _ ψ (Matrix.toEuclideanLin X ψ) =
      @inner ℂ _ _ (Matrix.toEuclideanLin U ψ) (Matrix.toEuclideanLin (A * U * B) ψ) := by
    have hXassoc : Matrix.toEuclideanLin X ψ =
        Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin (A * U * B) ψ) := by
      ext i
      simp only [X, toEuclideanLin_ofLp, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hXassoc, inner_toEuclideanLin_conjTranspose]
  have hAideal_eq : A_ideal =
      @inner ℂ _ _ (Complex.exp (-I * (E₀ * T : ℝ)) • ψ)
        (Matrix.toEuclideanLin (A * gateProd M V * B) ψ) := by
    rw [inner_smul_left]
    simp only [A_ideal, starRingEnd_apply]
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hstep3 : ‖@inner ℂ _ _ ψ (Matrix.toEuclideanLin X ψ) - A_ideal‖ ≤
      ε_gs + ∑ j : Fin M, ε j := by
    rw [hinner_eq, hAideal_eq]
    set φ₁ := Matrix.toEuclideanLin U ψ
    set φ₂ := Complex.exp (-I * (E₀ * T : ℝ)) • ψ
    set w₁ := Matrix.toEuclideanLin (A * U * B) ψ
    set w₂ := Matrix.toEuclideanLin (A * gateProd M V * B) ψ
    have hsplit : @inner ℂ _ _ φ₁ w₁ - @inner ℂ _ _ φ₂ w₂ =
        @inner ℂ _ _ (φ₁ - φ₂) w₁ + @inner ℂ _ _ φ₂ (w₁ - w₂) := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hsplit]
    have hw1 : ‖w₁‖ ≤ 1 := by
      have hAUB : ‖A * U * B‖ ≤ 1 := by
        calc ‖A * U * B‖ ≤ ‖A * U‖ * ‖B‖ := norm_mul_le _ _
          _ ≤ (‖A‖ * ‖U‖) * 1 := mul_le_mul (norm_mul_le _ _) hB (norm_nonneg _) (by positivity)
          _ ≤ (1 * 1) * 1 := by gcongr
          _ = 1 := by ring
      calc ‖Matrix.toEuclideanLin (A * U * B) ψ‖
          ≤ ‖A * U * B‖ * ‖ψ‖ := norm_toEuclideanLin_le _ _
        _ ≤ 1 * 1 := by rw [hψ]; gcongr
        _ = 1 := one_mul 1
    have hφ2 : ‖φ₂‖ = 1 := by
      rw [norm_smul, hψ, mul_one, Complex.norm_exp]
      have hre : (-I * ((E₀ * T : ℝ) : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero]
    have hterm_gs : ‖@inner ℂ _ _ (φ₁ - φ₂) w₁‖ ≤ ε_gs := by
      calc ‖@inner ℂ _ _ (φ₁ - φ₂) w₁‖
          ≤ ‖φ₁ - φ₂‖ * ‖w₁‖ := norm_inner_le_norm _ _
        _ ≤ ε_gs * 1 := mul_le_mul hgs_drift hw1 (norm_nonneg _) ((norm_nonneg _).trans hgs_drift)
        _ = ε_gs := mul_one _
    have hdiff_w : w₁ - w₂ =
        Matrix.toEuclideanLin A (Matrix.toEuclideanLin ((U - gateProd M V) * Q 0)
          (Matrix.toEuclideanLin B ψ)) := by
      ext i
      have hQ0 : (Q 0) *ᵥ (B *ᵥ ψ.ofLp) = B *ᵥ ψ.ofLp := congrArg WithLp.ofLp hQinit
      change ((A * U * B) *ᵥ ψ.ofLp - (A * gateProd M V * B) *ᵥ ψ.ofLp) i =
        (A *ᵥ (((U - gateProd M V) * Q 0) *ᵥ (B *ᵥ ψ.ofLp))) i
      rw [← Matrix.mulVec_mulVec (B *ᵥ ψ.ofLp), hQ0, Matrix.sub_mulVec, Matrix.mulVec_sub]
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hterm_comp : ‖@inner ℂ _ _ φ₂ (w₁ - w₂)‖ ≤ ∑ j : Fin M, ε j := by
      calc ‖@inner ℂ _ _ φ₂ (w₁ - w₂)‖
          ≤ ‖φ₂‖ * ‖w₁ - w₂‖ := norm_inner_le_norm _ _
        _ = ‖w₁ - w₂‖ := by rw [hφ2, one_mul]
        _ = ‖Matrix.toEuclideanLin A (Matrix.toEuclideanLin ((U - gateProd M V) * Q 0)
              (Matrix.toEuclideanLin B ψ))‖ := by rw [hdiff_w]
        _ ≤ ‖A‖ * ‖Matrix.toEuclideanLin ((U - gateProd M V) * Q 0)
              (Matrix.toEuclideanLin B ψ)‖ := norm_toEuclideanLin_le _ _
        _ ≤ 1 * (‖(U - gateProd M V) * Q 0‖ * ‖Matrix.toEuclideanLin B ψ‖) :=
            mul_le_mul hA (norm_toEuclideanLin_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * ((∑ j : Fin M, ε j) * (‖B‖ * ‖ψ‖)) := by
            rw [one_mul, one_mul]
            exact mul_le_mul hcomp (norm_toEuclideanLin_le _ _) (norm_nonneg _) hsumε_nn
        _ ≤ 1 * ((∑ j : Fin M, ε j) * (1 * 1)) := by
            rw [hψ]; gcongr
        _ = ∑ j : Fin M, ε j := by ring
    exact (norm_add_le _ _).trans (add_le_add hterm_gs hterm_comp)
  -- Combine Steps 1, 2, 3 via triangle inequality
  have h12 : ‖G_meas - @inner ℂ _ _ ψ (Matrix.toEuclideanLin X ψ)‖ ≤
      2 * β * ‖W‖ + 2 * (1 - p) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (gibbs H₀ β * X).trace _).trans (add_le_add hstep1 hstep2)
  calc ‖G_meas - A_ideal‖
      ≤ ‖G_meas - @inner ℂ _ _ ψ (Matrix.toEuclideanLin X ψ)‖ +
        ‖@inner ℂ _ _ ψ (Matrix.toEuclideanLin X ψ) - A_ideal‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2 * β * ‖W‖ + 2 * (1 - p)) + (ε_gs + ∑ j : Fin M, ε j) := add_le_add h12 hstep3
    _ = 2 * β * ‖W‖ + 2 * (1 - p) + ε_gs + ∑ j : Fin M, ε j := by ring

end TheoremEightFock

end ImpurityComplexity
