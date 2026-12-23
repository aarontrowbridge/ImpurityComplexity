import ImpurityComplexity.HardnessClosure

/-!
# End-to-End Fixed-Impurity Star-Graph Closure for Theorem 8

This module closes the final algebraic bridge in Theorem 8:
starting from a **fixed, circuit-independent** 3-body bare impurity interaction
`fixedImpurity10` on `N_imp = 10` fixed bare orbitals (Banks A, B, C, D + even/odd clock),
coupled via an **exact** noninteracting star-graph quadratic Hamiltonian `h_quad`
(zero direct bath–bath couplings) whose single-particle eigenbasis `W` encodes an arbitrary
3-step-distinct banked universal circuit over `{H, T, T†, Xfer, CZ}` purely in the bath
energies and star-graph overlaps, we prove:

1. `exists_star_graph_channel`: Exact realization of any target dressed spectrum `ε_tilde`
   and unit overlap vector `η` by a Hermitian star-graph single-particle Hamiltonian
   with **zero** bath–bath couplings.
2. `fixedImpurity10`: The fixed, circuit-independent 10-orbital bare impurity 3-body
   interaction (Hermitian, vacuum-annihilating, explicit row/col `ℓ¹` bound).
3. `energy_shift_of_monomial`: Compositional energy-shift lemma for arbitrary products
   of dressed/bare hopping monomials.
4. `fixedImpurity10_exact_rwa_decomp`: Exact algebraic decomposition
   `fixedImpurity10 η = H_res + W_off`, where `H_res` is the exact Krawtchouk-weighted
   Feynman–Kitaev circuit Hamiltonian on the generational dual-rail subspace and every
   nonzero entry of `W_off` is detuned by at least `Δ_det` using the polynomial non-resonant
   integer assignment `exists_nonresonant_integer_assignment`.
5. `theorem_eight_fixed_impurity_star_graph_bqp_closure`: End-to-end finite-temperature
   real-time correlator BQP separation directly from `H = H_quad + g • fixedImpurity10`.
-/

namespace ImpurityComplexity

open Complex Matrix BigOperators

/-! ## Part 1: Exact Star-Graph Single-Particle Realization -/

/-- Exact star-graph realization of any target dressed spectrum `ε_tilde : Fin (m + 1) → ℝ`
    and any real unit overlap vector `η : Fin (m + 1) → ℝ` (`∑ i, (η i)^2 = 1`):
    there exists a unitary `W` and a Hermitian single-particle Hamiltonian `h_star` such that
    `h_star = W * diag(ε_tilde) * Wᴴ`, row `0` of `W` is `η`, and the `m × m` bath–bath
    submatrix of `h_star` is strictly diagonal (zero bath–bath couplings). -/
theorem exists_star_graph_channel {m : ℕ} (ε_tilde η : Fin (m + 1) → ℝ)
    (hη_unit : ∑ i : Fin (m + 1), (η i) ^ 2 = 1) :
    ∃ (W h_star : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      W * Wᴴ = 1 ∧
      Wᴴ * W = 1 ∧
      h_star.IsHermitian ∧
      h_star = W * Matrix.diagonal (fun i => (ε_tilde i : ℂ)) * Wᴴ ∧
      (∀ j : Fin (m + 1), W 0 j = (η j : ℂ)) ∧
      (∀ i j : Fin m, i ≠ j → h_star i.succ j.succ = 0) := by
  -- Step 1: Build a real orthogonal (hence complex unitary) matrix Q with row 0 equal to η.
  have hQ_exists : ∃ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      Q * Qᴴ = 1 ∧ Qᴴ * Q = 1 ∧ ∀ j : Fin (m + 1), Q 0 j = (η j : ℂ) := by
    by_cases h0 : η 0 = 1
    · refine ⟨1, by simp, by simp, fun j => ?_⟩
      by_cases hj : j = 0
      · subst hj; simp [h0]
      · have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (η i) ^ 2 = 0 := by
          have hsum := Finset.add_sum_erase Finset.univ (fun i => (η i) ^ 2) (Finset.mem_univ (0 : Fin (m + 1)))
          rw [h0] at hsum; linarith
        have hsq : (η j) ^ 2 = 0 := by
          have hle : (η j) ^ 2 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (η i) ^ 2 :=
            Finset.single_le_sum (fun i _ => sq_nonneg (η i)) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          linarith [sq_nonneg (η j)]
        have hj0 : η j = 0 := sq_eq_zero_iff.mp hsq
        simp [Matrix.one_apply, Ne.symm hj, hj0]
    · -- Householder reflection Q = I - (2 / ‖v‖²) v vᵀ for v = e_0 - η.
      have hη0_le : η 0 ≤ 1 := by
        have hsq : (η 0) ^ 2 ≤ 1 := by
          rw [← hη_unit]
          exact Finset.single_le_sum (fun i _ => sq_nonneg (η i)) (Finset.mem_univ 0)
        nlinarith
      have h1mη0_pos : 0 < 1 - η 0 := sub_pos.mpr (lt_of_le_of_ne hη0_le h0)
      let v : Fin (m + 1) → ℝ := fun i => (if i = 0 then (1 : ℝ) else 0) - η i
      have hv_norm : ∑ i : Fin (m + 1), (v i) ^ 2 = 2 * (1 - η 0) := by
        have hexp : ∀ i : Fin (m + 1), (v i) ^ 2 =
            (if i = 0 then (1 : ℝ) else 0) - 2 * (if i = 0 then η 0 else 0) + (η i) ^ 2 := by
          intro i; dsimp only [v]; split_ifs with hi
          · subst hi; ring
          · ring
        simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        linarith
      let c : ℝ := 2 / (2 * (1 - η 0))
      have hc_eq : c * (2 * (1 - η 0)) = 2 := by
        dsimp only [c]; field_simp [ne_of_gt h1mη0_pos]
      let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Matrix.of fun i j => ((if i = j then (1 : ℝ) else 0) - c * v i * v j : ℂ)
      have hQ_herm : Qᴴ = Q := by
        ext i j; simp only [Q, Matrix.conjTranspose_apply, Matrix.of_apply,
          Complex.star_def, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.conj_ofReal]
        congr 1; by_cases hij : i = j
        · subst hij; ring
        · simp [hij, Ne.symm hij]; ring
      have hQQ : Q * Q = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Q, Matrix.of_apply, Matrix.one_apply]
        have hterm : ∀ k : Fin (m + 1),
            ((if i = k then (1 : ℝ) else 0) - c * v i * v k : ℂ) *
            ((if k = j then (1 : ℝ) else 0) - c * v k * v j : ℂ) =
            ((((if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)
              - c * v i * v j * (if k = j then (1 : ℝ) else 0)
              - c * v i * v j * (if i = k then (1 : ℝ) else 0)
              + (c ^ 2 * v i * v j) * (v k) ^ 2) : ℝ) : ℂ) := by
          intro k; push_cast
          by_cases hik : i = k <;> by_cases hkj : k = j
          · subst hik; subst hkj; ring
          · subst hik; simp [hkj]; ring
          · subst hkj; simp [hik]; ring
          · simp [hik, hkj]; ring
        simp_rw [hterm, ← Complex.ofReal_sum]
        have hsum_r : ∑ k : Fin (m + 1),
            ((if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)
              - c * v i * v j * (if k = j then (1 : ℝ) else 0)
              - c * v i * v j * (if i = k then (1 : ℝ) else 0)
              + (c ^ 2 * v i * v j) * (v k) ^ 2) =
            if i = j then (1 : ℝ) else 0 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h1 : ∑ k : Fin (m + 1), (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
              if i = j then 1 else 0 := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Ne.symm hki]
            · intro h; exact absurd (Finset.mem_univ i) h
          have h2 : ∑ k : Fin (m + 1), (if k = j then (1 : ℝ) else 0) = 1 := by
            simp
          have h3 : ∑ k : Fin (m + 1), (if i = k then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Ne.symm hki]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [h1, h2, h3, hv_norm]
          have hsqc : c ^ 2 * v i * v j * (2 * (1 - η 0)) = 2 * (c * v i * v j) := by
            have : c ^ 2 * (2 * (1 - η 0)) = 2 * c := by
              calc c ^ 2 * (2 * (1 - η 0)) = c * (c * (2 * (1 - η 0))) := by ring
                _ = c * 2 := by rw [hc_eq]
                _ = 2 * c := by ring
            calc c ^ 2 * v i * v j * (2 * (1 - η 0))
                = (c ^ 2 * (2 * (1 - η 0))) * (v i * v j) := by ring
              _ = (2 * c) * (v i * v j) := by rw [this]
              _ = 2 * (c * v i * v j) := by ring
          linarith
        rw [hsum_r]; split_ifs <;> simp
      refine ⟨Q, by rw [hQ_herm]; exact hQQ, by rw [hQ_herm]; exact hQQ, fun j => ?_⟩
      simp only [Q, Matrix.of_apply]
      have hv0 : v 0 = 1 - η 0 := by simp [v]
      have hcv0 : c * v 0 = 1 := by
        rw [hv0]; dsimp only [c]; field_simp [ne_of_gt h1mη0_pos]
      have hr : (if (0 : Fin (m + 1)) = j then (1 : ℝ) else 0) - c * v 0 * v j = η j := by
        rw [hcv0, one_mul]; dsimp only [v]
        by_cases hj : j = 0
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      exact_mod_cast hr
  obtain ⟨Q, hQQh, hQhQ, hQrow0⟩ := hQ_exists
  -- Step 2: Diagonalize the m × m bath–bath submatrix B of H1 = Q * diag(ε_tilde) * Qᴴ.
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal (fun i => (ε_tilde i : ℂ))
  have hD_herm : D.IsHermitian := by
    ext i j; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  let H1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Q * D * Qᴴ
  have hH1_herm : H1.IsHermitian := by
    show (Q * D * Qᴴ)ᴴ = Q * D * Qᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hD_herm.eq, Matrix.mul_assoc]
  let B : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => H1 i.succ j.succ
  have hB_herm : B.IsHermitian := by
    ext i j; simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply]
    have := congrFun (congrFun hH1_herm.eq i.succ) j.succ
    simpa [Matrix.conjTranspose_apply] using this
  let R : Matrix (Fin m) (Fin m) ℂ := (hB_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  have hR_unit1 : R * Rᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB_herm.eigenvectorUnitary.2
  have hR_unit2 : Rᴴ * R = 1 := Matrix.mem_unitaryGroup_iff'.mp hB_herm.eigenvectorUnitary.2
  have hR_diag : Rᴴ * B * R = Matrix.diagonal (RCLike.ofReal ∘ hB_herm.eigenvalues) := by
    have hspec := hB_herm.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    have h1 : Rᴴ * B * R = Rᴴ * (R * Matrix.diagonal (RCLike.ofReal ∘ hB_herm.eigenvalues) * Rᴴ) * R := by
      dsimp only [R]; rw [← hspec]
    rw [h1]
    calc Rᴴ * (R * Matrix.diagonal (RCLike.ofReal ∘ hB_herm.eigenvalues) * Rᴴ) * R
        = (Rᴴ * R) * Matrix.diagonal (RCLike.ofReal ∘ hB_herm.eigenvalues) * (Rᴴ * R) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hB_herm.eigenvalues) := by rw [hR_unit2]; simp
  -- Step 3: Lift Rᴴ to blockDiag(1, Rᴴ) on Fin (m + 1).
  let Ublk : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun i j =>
      Fin.cases (Fin.cases (1 : ℂ) (fun _ => 0) j)
        (fun i' => Fin.cases (0 : ℂ) (fun j' => Rᴴ i' j') j) i
  have hUblk_herm : Ublkᴴ = Matrix.of fun i j =>
      Fin.cases (Fin.cases (1 : ℂ) (fun _ => 0) j)
        (fun i' => Fin.cases (0 : ℂ) (fun j' => R i' j') j) i := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Ublk, Matrix.conjTranspose_apply]
    · simp [Ublk, Matrix.conjTranspose_apply]
    · simp [Ublk, Matrix.conjTranspose_apply]
    · simp [Ublk, Matrix.conjTranspose_apply]
  have hUblk_1 : Ublk * Ublkᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hUblk_herm]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Ublk, Matrix.one_apply]
    · simp [Ublk, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
    · simp [Ublk, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
    · simp only [Ublk, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      have h := congrFun (congrFun hR_unit2 i') j'
      rw [Matrix.mul_apply] at h
      simpa [Matrix.one_apply, Fin.succ_inj] using h
  have hUblk_2 : Ublkᴴ * Ublk = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hUblk_herm]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Ublk, Matrix.one_apply]
    · simp [Ublk, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
    · simp [Ublk, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
    · simp only [Ublk, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      have h := congrFun (congrFun hR_unit1 i') j'
      rw [Matrix.mul_apply] at h
      simpa [Matrix.one_apply, Fin.succ_inj] using h
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Ublk * Q
  let h_star : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := W * D * Wᴴ
  refine ⟨W, h_star, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · -- W * Wᴴ = 1
    dsimp only [W]
    rw [Matrix.conjTranspose_mul]
    calc Ublk * Q * (Qᴴ * Ublkᴴ) = Ublk * (Q * Qᴴ) * Ublkᴴ := by simp only [Matrix.mul_assoc]
      _ = Ublk * Ublkᴴ := by rw [hQQh, Matrix.mul_one]
      _ = 1 := hUblk_1
  · -- Wᴴ * W = 1
    dsimp only [W]
    rw [Matrix.conjTranspose_mul]
    calc Qᴴ * Ublkᴴ * (Ublk * Q) = Qᴴ * (Ublkᴴ * Ublk) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * Q := by rw [hUblk_2, Matrix.mul_one]
      _ = 1 := hQhQ
  · -- h_star.IsHermitian
    show (W * D * Wᴴ)ᴴ = W * D * Wᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm.eq, Matrix.mul_assoc]
  · -- Row 0 of W equals η
    intro j
    dsimp only [W]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [Ublk, hQrow0 j]
  · -- Bath–bath submatrix of h_star is strictly diagonal
    intro i j hij
    have hstar_eq : h_star = Ublk * H1 * Ublkᴴ := by
      dsimp only [h_star, W, H1]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hstar_eq]
    have hsub : (Ublk * H1 * Ublkᴴ) i.succ j.succ = (Rᴴ * B * R) i j := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hUblk_herm]
      simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Ublk, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      rw [Matrix.mul_apply]
      congr 1
    rw [hsub, hR_diag, Matrix.diagonal_apply_ne _ hij]

/-! ## Part 2: Fixed 10-Orbital Bare Impurity 3-Body Interaction -/

/-- The **fixed, circuit-independent** 10-orbital bare impurity 3-body interaction,
    expressed in the dressed Fock basis via the 10 bare-orbital overlap rows `η : Fin 10 → Fin N → ℂ`:
    - `d1, d2` (`η 0, η 1`): Bank A dual-rail qubit orbitals
    - `d3, d4` (`η 2, η 3`): Bank B dual-rail qubit orbitals
    - `d5, d6` (`η 4, η 5`): Even / odd clock orbitals
    - `d7, d8` (`η 6, η 7`): Bank C dual-rail qubit orbitals
    - `d9, d10` (`η 8, η 9`): Bank D dual-rail qubit orbitals

    Every gate type (`H` on `A → A`, `T`/`T†` on `B → B`, `Xfer` on `A ↔ B, A ↔ C, B ↔ D`,
    and `CZ` on `A × B ↔ C × D`) has a strictly disjoint bank-transition signature, and both
    qubit factors of `opCZ` are strictly off-diagonal between disjoint banks so zero diagonal
    spectator leakage occurs. -/
noncomputable def fixedImpurity10 {N : ℕ} (η : Fin 10 → Fin N → ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let d1  := dressedAnnihilate (η 0)
  let d2  := dressedAnnihilate (η 1)
  let d3  := dressedAnnihilate (η 2)
  let d4  := dressedAnnihilate (η 3)
  let d5  := dressedAnnihilate (η 4)
  let d6  := dressedAnnihilate (η 5)
  let d7  := dressedAnnihilate (η 6)
  let d8  := dressedAnnihilate (η 7)
  let d9  := dressedAnnihilate (η 8)
  let d10 := dressedAnnihilate (η 9)
  let opH  := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (d1ᴴ * d1 - d2ᴴ * d2 + d1ᴴ * d2 + d2ᴴ * d1)
  let opT  := d3ᴴ * d3 + Complex.exp (I * (Real.pi / 4 : ℂ)) • (d4ᴴ * d4)
  let opXf := (d3ᴴ * d1 + d4ᴴ * d2 + d1ᴴ * d3 + d2ᴴ * d4) +
              (d7ᴴ * d1 + d8ᴴ * d2 + d1ᴴ * d7 + d2ᴴ * d8) +
              (d9ᴴ * d3 + d10ᴴ * d4 + d3ᴴ * d9 + d4ᴴ * d10)
  let opCZ := d7ᴴ * d1 * (d9ᴴ * d3 + d10ᴴ * d4) + d8ᴴ * d2 * (d9ᴴ * d3 - d10ᴴ * d4)
  let H_half := d6ᴴ * d5 * (opH + opT + opXf + opCZ)
  H_half + H_halfᴴ

/-- `fixedImpurity10` is Hermitian for any overlap vectors `η`. -/
theorem fixedImpurity10_isHermitian {N : ℕ} (η : Fin 10 → Fin N → ℂ) :
    (fixedImpurity10 η).IsHermitian := by
  unfold fixedImpurity10
  dsimp only
  show (_ + _ᴴ)ᴴ = _ + _ᴴ
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- Any dressed annihilation operator `dressedAnnihilate v` annihilates the empty Fock vacuum. -/
lemma dressedAnnihilate_vac {N : ℕ} (v : Fin N → ℂ) :
    dressedAnnihilate v *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
  unfold dressedAnnihilate
  ext cfg
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b = fun _ => false
  · subst hb
    have h0 : ∀ p : Fin N, jwAnnihilate p cfg (fun _ => false) = 0 := by
      intro p; unfold jwAnnihilate; simp
    simp [h0]
  · simp [fockBasisVec, hb]

/-- `fixedImpurity10` annihilates the empty Fock vacuum `|0⟩` for any overlap vectors `η`. -/
theorem fixedImpurity10_annihilates_vacuum {N : ℕ} (η : Fin 10 → Fin N → ℂ) :
    fixedImpurity10 η *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
  have hvac_mul : ∀ (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      B *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 →
      (A * B) *ᵥ (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    intro A B hB; rw [← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero]
  have hvac_hop : ∀ (α β : Fin 10),
      ((dressedAnnihilate (η α))ᴴ * dressedAnnihilate (η β)) *ᵥ
        (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 :=
    fun α β => hvac_mul _ _ (dressedAnnihilate_vac (η β))
  have hvac_adj : ∀ (X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      ((dressedAnnihilate (η 5))ᴴ * dressedAnnihilate (η 4) * X)ᴴ *ᵥ
        (fockBasisVec (fun _ : Fin N => false)).ofLp = 0 := by
    intro X
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact hvac_mul _ _ (hvac_mul _ _ (dressedAnnihilate_vac (η 5)))
  unfold fixedImpurity10
  dsimp only
  rw [Matrix.add_mulVec, hvac_adj, add_zero]
  apply hvac_mul
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hvac_hop, hvac_mul,
    smul_zero, add_zero, sub_zero]

/-! ## Part 3: Compositional Energy-Shift Lemma for Fermionic Monomials -/

/-- A single hopping operator `c_p† c_q` shifts `fermiSeaEnergy ε` by `ε p - ε q`. -/
lemma jwHop_energy_shift {N : ℕ} (ε : Fin N → ℝ) (p q : Fin N) (a b : Fin N → Bool)
    (hne : ((jwAnnihilate p)ᴴ * jwAnnihilate q) a b ≠ 0) :
    fermiSeaEnergy ε a - fermiSeaEnergy ε b = ε p - ε q := by
  rw [Matrix.mul_apply] at hne
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 : (jwAnnihilate p)ᴴ a c ≠ 0 := left_ne_zero_of_mul hc
  have h2 : jwAnnihilate q c b ≠ 0 := right_ne_zero_of_mul hc
  simp only [Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply] at h1 h2
  have ha_cond : a p = true ∧ c = Function.update a p false := by
    by_contra h; exact h1 (by simp [h])
  have hb_cond : b q = true ∧ c = Function.update b q false := by
    by_contra h; exact h2 (by simp [h])
  have hEa : fermiSeaEnergy ε a = ε p + fermiSeaEnergy ε c := by
    rw [ha_cond.2]; unfold fermiSeaEnergy
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    simp only [ha_cond.1, ↓reduceIte, Function.update_self, Bool.false_eq_true, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hEb : fermiSeaEnergy ε b = ε q + fermiSeaEnergy ε c := by
    rw [hb_cond.2]; unfold fermiSeaEnergy
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
    simp only [hb_cond.1, ↓reduceIte, Function.update_self, Bool.false_eq_true, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  linarith

/-- Product of two operators with definite energy shifts `Δ₁, Δ₂` has definite energy shift `Δ₁ + Δ₂`. -/
lemma mul_energy_shift {N : ℕ} (ε : Fin N → ℝ)
    {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {Δ₁ Δ₂ : ℝ}
    (hA : ∀ a c, A a c ≠ 0 → fermiSeaEnergy ε a - fermiSeaEnergy ε c = Δ₁)
    (hB : ∀ c b, B c b ≠ 0 → fermiSeaEnergy ε c - fermiSeaEnergy ε b = Δ₂) :
    ∀ a b, (A * B) a b ≠ 0 → fermiSeaEnergy ε a - fermiSeaEnergy ε b = Δ₁ + Δ₂ := by
  intro a b hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 := hA a c (left_ne_zero_of_mul hc)
  have h2 := hB c b (right_ne_zero_of_mul hc)
  linarith

/-- Adjoint of an operator with definite energy shift `Δ` has definite energy shift `-Δ`. -/
lemma conjTranspose_energy_shift {N : ℕ} (ε : Fin N → ℝ)
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {Δ : ℝ}
    (hA : ∀ a b, A a b ≠ 0 → fermiSeaEnergy ε a - fermiSeaEnergy ε b = Δ) :
    ∀ a b, Aᴴ a b ≠ 0 → fermiSeaEnergy ε a - fermiSeaEnergy ε b = -Δ := by
  intro a b hne
  simp only [Matrix.conjTranspose_apply, star_ne_zero] at hne
  linarith [hA b a hne]


/-! ## Part 4: Resonant / Off-Resonant Splitting on Integer-Multiple Spectra -/

/-- Exact resonant projection of a Fock-space matrix `A` with respect to spectrum `ε`:
    keeps entries `(a, b)` with `fermiSeaEnergy ε a = fermiSeaEnergy ε b` and zeros all others. -/
noncomputable def resPart {N : ℕ} (ε : Fin N → ℝ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun a b => if fermiSeaEnergy ε a = fermiSeaEnergy ε b then A a b else 0

/-- Exact off-resonant remainder of a Fock-space matrix `A` with respect to spectrum `ε`. -/
noncomputable def offResPart {N : ℕ} (ε : Fin N → ℝ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun a b => if fermiSeaEnergy ε a = fermiSeaEnergy ε b then 0 else A a b

lemma resPart_add_offResPart {N : ℕ} (ε : Fin N → ℝ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    resPart ε A + offResPart ε A = A := by
  ext a b; simp only [Matrix.add_apply, resPart, offResPart, Matrix.of_apply]
  split_ifs <;> simp

lemma resPart_add {N : ℕ} (ε : Fin N → ℝ)
    (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    resPart ε (A + B) = resPart ε A + resPart ε B := by
  ext a b; simp only [Matrix.add_apply, resPart, Matrix.of_apply]
  split_ifs <;> simp

lemma resPart_sub {N : ℕ} (ε : Fin N → ℝ)
    (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    resPart ε (A - B) = resPart ε A - resPart ε B := by
  ext a b; simp only [Matrix.sub_apply, resPart, Matrix.of_apply]
  split_ifs <;> simp

lemma resPart_smul {N : ℕ} (ε : Fin N → ℝ) (c : ℂ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    resPart ε (c • A) = c • resPart ε A := by
  ext a b; simp only [Matrix.smul_apply, smul_eq_mul, resPart, Matrix.of_apply]
  split_ifs <;> simp

lemma resPart_sum {N : ℕ} {ι : Type*} (s : Finset ι) (ε : Fin N → ℝ)
    (f : ι → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    resPart ε (∑ i ∈ s, f i) = ∑ i ∈ s, resPart ε (f i) := by
  ext a b; simp only [resPart, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

lemma resPart_conjTranspose {N : ℕ} (ε : Fin N → ℝ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    resPart ε Aᴴ = (resPart ε A)ᴴ := by
  ext a b; simp only [resPart, Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases h : fermiSeaEnergy ε a = fermiSeaEnergy ε b
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

lemma offResPart_isHermitian {N : ℕ} (ε : Fin N → ℝ)
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hA : A.IsHermitian) :
    (offResPart ε A).IsHermitian := by
  ext a b; simp only [offResPart, Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases h : fermiSeaEnergy ε a = fermiSeaEnergy ε b
  · rw [if_pos h, if_pos h.symm, star_zero]
  · have h' := congrFun (congrFun hA.eq a) b
    simp only [Matrix.conjTranspose_apply] at h'
    rw [if_neg h, if_neg (Ne.symm h), h']

lemma resPart_eq_zero_of_shift_ne {N : ℕ} (ε : Fin N → ℝ)
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {Δ : ℝ} (hΔ : Δ ≠ 0)
    (hshift : ∀ a b, A a b ≠ 0 → fermiSeaEnergy ε a - fermiSeaEnergy ε b = Δ) :
    resPart ε A = 0 := by
  ext a b; simp only [resPart, Matrix.of_apply, Matrix.zero_apply]
  split_ifs with h
  · by_contra hne
    have := hshift a b hne
    rw [h, sub_self] at this
    exact hΔ this.symm
  · rfl

lemma resPart_eq_self_of_shift_zero {N : ℕ} (ε : Fin N → ℝ)
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hshift : ∀ a b, A a b ≠ 0 → fermiSeaEnergy ε a - fermiSeaEnergy ε b = 0) :
    resPart ε A = A := by
  ext a b; simp only [resPart, Matrix.of_apply]
  split_ifs with h
  · rfl
  · symm; by_contra hne
    have := hshift a b hne
    exact h (sub_eq_zero.mp this)

/-- If every single-particle energy `ε p` is an integer multiple `k p * Δ_det` of `Δ_det > 0`,
    then every nonzero entry of `offResPart ε A` is strictly detuned by at least `Δ_det`. -/
lemma offResPart_detuned_of_int_spectrum {N : ℕ} (k : Fin N → ℤ) {Δ_det : ℝ} (hΔ : 0 < Δ_det)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
    ∀ a b, offResPart ε A a b ≠ 0 → Δ_det ≤ |fermiSeaEnergy ε a - fermiSeaEnergy ε b| := by
  intro ε a b hne
  simp only [offResPart, Matrix.of_apply] at hne
  have hneq : fermiSeaEnergy ε a ≠ fermiSeaEnergy ε b := by
    intro h; rw [if_pos h] at hne; exact hne rfl
  have hE : ∀ cfg : Fin N → Bool,
      fermiSeaEnergy ε cfg = ((∑ p : Fin N, if cfg p = true then k p else 0 : ℤ) : ℝ) * Δ_det := by
    intro cfg; unfold fermiSeaEnergy; dsimp only [ε]
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hE a, hE b] at hneq ⊢
  rw [← sub_mul]
  set da : ℤ := ∑ p : Fin N, if a p = true then k p else 0
  set db : ℤ := ∑ p : Fin N, if b p = true then k p else 0
  have hd_ne : da - db ≠ 0 := by
    intro h; apply hneq
    have : (da : ℝ) = (db : ℝ) := by exact_mod_cast (sub_eq_zero.mp h)
    rw [this]
  have habs_ge : (1 : ℝ) ≤ |((da - db : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |da - db| := Int.one_le_abs hd_ne
    exact_mod_cast h1
  rw [← Int.cast_sub, abs_mul, abs_of_pos hΔ]
  nlinarith

lemma offResPart_row_col_l1_le {N : ℕ} (ε : Fin N → ℝ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) {R : ℝ}
    (hrow : ∀ a, ∑ b, ‖A a b‖ ≤ R) (hcol : ∀ b, ∑ a, ‖A a b‖ ≤ R) :
    (∀ a, ∑ b, ‖offResPart ε A a b‖ ≤ R) ∧ (∀ b, ∑ a, ‖offResPart ε A a b‖ ≤ R) := by
  have hle : ∀ a b, ‖offResPart ε A a b‖ ≤ ‖A a b‖ := by
    intro a b; simp only [offResPart, Matrix.of_apply]
    split_ifs
    · simp [norm_nonneg]
    · exact le_rfl
  exact ⟨fun a => le_trans (Finset.sum_le_sum fun b _ => hle a b) (hrow a),
         fun b => le_trans (Finset.sum_le_sum fun a _ => hle a b) (hcol b)⟩

/-- Row and column `ℓ¹` sparsity bound for `fixedImpurity10 η` given `∑ p, ‖η α p‖ ≤ S`. -/
lemma fixedImpurity10_row_col_l1 {N : ℕ} (η : Fin 10 → Fin N → ℂ) {S : ℝ}
    (hS : 0 ≤ S) (hη : ∀ α : Fin 10, ∑ p : Fin N, ‖η α p‖ ≤ S) :
    (∀ a, ∑ b, ‖fixedImpurity10 η a b‖ ≤ 2 * S ^ 2 * (18 * S ^ 2 + 4 * S ^ 4)) ∧
    (∀ b, ∑ a, ‖fixedImpurity10 η a b‖ ≤ 2 * S ^ 2 * (18 * S ^ 2 + 4 * S ^ 4)) := by
  have hd_l1 : ∀ α : Fin 10,
      (∀ a, ∑ b, ‖dressedAnnihilate (η α) a b‖ ≤ S) ∧
      (∀ b, ∑ a, ‖dressedAnnihilate (η α) a b‖ ≤ S) := by
    intro α
    have h := dressed_op_row_col_l1 (η α) (fun p => jwAnnihilate p)
      (fun p => (jw_annihilate_row_col_l1 p).1) (fun p => (jw_annihilate_row_col_l1 p).2)
    exact ⟨fun a => le_trans (h.1 a) (hη α), fun b => le_trans (h.2 b) (hη α)⟩
  have hdh_l1 : ∀ α : Fin 10,
      (∀ a, ∑ b, ‖(dressedAnnihilate (η α))ᴴ a b‖ ≤ S) ∧
      (∀ b, ∑ a, ‖(dressedAnnihilate (η α))ᴴ a b‖ ≤ S) := by
    intro α
    refine ⟨fun a => ?_, fun b => ?_⟩
    · simpa [Matrix.conjTranspose_apply, norm_star] using (hd_l1 α).2 a
    · simpa [Matrix.conjTranspose_apply, norm_star] using (hd_l1 α).1 b
  have hhop : ∀ α β : Fin 10,
      (∀ a, ∑ b, ‖((dressedAnnihilate (η α))ᴴ * dressedAnnihilate (η β)) a b‖ ≤ S ^ 2) ∧
      (∀ b, ∑ a, ‖((dressedAnnihilate (η α))ᴴ * dressedAnnihilate (η β)) a b‖ ≤ S ^ 2) := by
    intro α β
    have h1 := row_l1_mul_le _ _ (hdh_l1 α).1 (hd_l1 β).1
    have h2 := col_l1_mul_le _ _ hS (hdh_l1 α).2 (hd_l1 β).2
    simpa [sq] using And.intro h1 h2
  have hadd : ∀ {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r1 r2 : ℝ},
      ((∀ a, ∑ b, ‖A a b‖ ≤ r1) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r1)) →
      ((∀ a, ∑ b, ‖B a b‖ ≤ r2) ∧ (∀ b, ∑ a, ‖B a b‖ ≤ r2)) →
      (∀ a, ∑ b, ‖(A + B) a b‖ ≤ r1 + r2) ∧ (∀ b, ∑ a, ‖(A + B) a b‖ ≤ r1 + r2) := by
    intro A B r1 r2 hA hB
    refine ⟨fun a => ?_, fun b => ?_⟩
    · calc ∑ b, ‖(A + B) a b‖ ≤ ∑ b, (‖A a b‖ + ‖B a b‖) :=
            Finset.sum_le_sum fun b _ => norm_add_le _ _
        _ = (∑ b, ‖A a b‖) + (∑ b, ‖B a b‖) := Finset.sum_add_distrib
        _ ≤ r1 + r2 := add_le_add (hA.1 a) (hB.1 a)
    · calc ∑ a, ‖(A + B) a b‖ ≤ ∑ a, (‖A a b‖ + ‖B a b‖) :=
            Finset.sum_le_sum fun a _ => norm_add_le _ _
        _ = (∑ a, ‖A a b‖) + (∑ a, ‖B a b‖) := Finset.sum_add_distrib
        _ ≤ r1 + r2 := add_le_add (hA.2 b) (hB.2 b)
  have hsub : ∀ {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r1 r2 : ℝ},
      ((∀ a, ∑ b, ‖A a b‖ ≤ r1) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r1)) →
      ((∀ a, ∑ b, ‖B a b‖ ≤ r2) ∧ (∀ b, ∑ a, ‖B a b‖ ≤ r2)) →
      (∀ a, ∑ b, ‖(A - B) a b‖ ≤ r1 + r2) ∧ (∀ b, ∑ a, ‖(A - B) a b‖ ≤ r1 + r2) := by
    intro A B r1 r2 hA hB
    refine ⟨fun a => ?_, fun b => ?_⟩
    · calc ∑ b, ‖(A - B) a b‖ ≤ ∑ b, (‖A a b‖ + ‖B a b‖) :=
            Finset.sum_le_sum fun b _ => norm_sub_le _ _
        _ = (∑ b, ‖A a b‖) + (∑ b, ‖B a b‖) := Finset.sum_add_distrib
        _ ≤ r1 + r2 := add_le_add (hA.1 a) (hB.1 a)
    · calc ∑ a, ‖(A - B) a b‖ ≤ ∑ a, (‖A a b‖ + ‖B a b‖) :=
            Finset.sum_le_sum fun a _ => norm_sub_le _ _
        _ = (∑ a, ‖A a b‖) + (∑ a, ‖B a b‖) := Finset.sum_add_distrib
        _ ≤ r1 + r2 := add_le_add (hA.2 b) (hB.2 b)
  have hsmul : ∀ {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {c : ℂ} {r : ℝ},
      ‖c‖ ≤ 1 →
      ((∀ a, ∑ b, ‖A a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r)) →
      (∀ a, ∑ b, ‖(c • A) a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖(c • A) a b‖ ≤ r) := by
    intro A c r hc hA
    have hr0 : 0 ≤ r := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hA.1 (fun _ => false))
    refine ⟨fun a => ?_, fun b => ?_⟩
    · calc ∑ b, ‖(c • A) a b‖ = ‖c‖ * ∑ b, ‖A a b‖ := by
            simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]
        _ ≤ 1 * r := mul_le_mul hc (hA.1 a) (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ = r := one_mul r
    · calc ∑ a, ‖(c • A) a b‖ = ‖c‖ * ∑ a, ‖A a b‖ := by
            simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]
        _ ≤ 1 * r := mul_le_mul hc (hA.2 b) (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ = r := one_mul r
  have hmul : ∀ {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r1 r2 : ℝ},
      0 ≤ r1 → 0 ≤ r2 →
      ((∀ a, ∑ b, ‖A a b‖ ≤ r1) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r1)) →
      ((∀ a, ∑ b, ‖B a b‖ ≤ r2) ∧ (∀ b, ∑ a, ‖B a b‖ ≤ r2)) →
      (∀ a, ∑ b, ‖(A * B) a b‖ ≤ r1 * r2) ∧ (∀ b, ∑ a, ‖(A * B) a b‖ ≤ r1 * r2) :=
    fun hr1 _ hA hB => ⟨row_l1_mul_le _ _ hA.1 hB.1, col_l1_mul_le _ _ hr1 hA.2 hB.2⟩
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  have hsqrt2 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    have : (1 : ℝ) ^ 2 ≤ 2 := by norm_num
    simpa using Real.sqrt_le_sqrt this
  have hexp : ‖Complex.exp (I * (Real.pi / 4 : ℂ))‖ ≤ 1 := by
    have : I * (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hopH := hsmul hsqrt2 (hadd (hadd (hsub (hhop 0 0) (hhop 1 1)) (hhop 0 1)) (hhop 1 0))
  have hopT := hadd (hhop 2 2) (hsmul hexp (hhop 3 3))
  have hopCZ := hadd
    (hmul hS2 (by positivity) (hhop 6 0) (hadd (hhop 8 2) (hhop 9 3)))
    (hmul hS2 (by positivity) (hhop 7 1) (hsub (hhop 8 2) (hhop 9 3)))
  have hopXf' : (∀ a, ∑ b, ‖(((dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 0) +
      (dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 1) +
      (dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 2) +
      (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 3)) +
      ((dressedAnnihilate (η 6))ᴴ * dressedAnnihilate (η 0) +
       (dressedAnnihilate (η 7))ᴴ * dressedAnnihilate (η 1) +
       (dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 6) +
       (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 7)) +
      ((dressedAnnihilate (η 8))ᴴ * dressedAnnihilate (η 2) +
       (dressedAnnihilate (η 9))ᴴ * dressedAnnihilate (η 3) +
       (dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 8) +
       (dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 9))) a b‖ ≤ 12 * S ^ 2) ∧
    (∀ b, ∑ a, ‖(((dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 0) +
      (dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 1) +
      (dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 2) +
      (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 3)) +
      ((dressedAnnihilate (η 6))ᴴ * dressedAnnihilate (η 0) +
       (dressedAnnihilate (η 7))ᴴ * dressedAnnihilate (η 1) +
       (dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 6) +
       (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 7)) +
      ((dressedAnnihilate (η 8))ᴴ * dressedAnnihilate (η 2) +
       (dressedAnnihilate (η 9))ᴴ * dressedAnnihilate (η 3) +
       (dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 8) +
       (dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 9))) a b‖ ≤ 12 * S ^ 2) := by
    have h := hadd (hadd
      (hadd (hadd (hadd (hhop 2 0) (hhop 3 1)) (hhop 0 2)) (hhop 1 3))
      (hadd (hadd (hadd (hhop 6 0) (hhop 7 1)) (hhop 0 6)) (hhop 1 7)))
      (hadd (hadd (hadd (hhop 8 2) (hhop 9 3)) (hhop 2 8)) (hhop 3 9))
    convert h using 3 <;> ring
  have hsum := hadd (hadd (hadd hopH hopT) hopXf') hopCZ
  have hhalf := hmul hS2 (by positivity) (hhop 5 4) hsum
  have hadj : ∀ {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r : ℝ},
      ((∀ a, ∑ b, ‖A a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r)) →
      (∀ a, ∑ b, ‖Aᴴ a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖Aᴴ a b‖ ≤ r) := by
    intro A r hA
    refine ⟨fun a => ?_, fun b => ?_⟩
    · simpa [Matrix.conjTranspose_apply, norm_star] using hA.2 a
    · simpa [Matrix.conjTranspose_apply, norm_star] using hA.1 b
  have hhalf_adj := hadj hhalf
  have htot := hadd hhalf hhalf_adj
  unfold fixedImpurity10
  refine ⟨fun a => le_trans (htot.1 a) (le_of_eq (by ring)),
          fun b => le_trans (htot.2 b) (le_of_eq (by ring))⟩


/-! ## Part 5: Banked Universal Circuits, Generational Mode Layout, and Non-Resonant Spectrum -/

/-- Four dual-rail qubit banks (each has 2 bare impurity orbitals: rail `false` and rail `true`). -/
inductive QBank | A | B | C | D deriving DecidableEq, Repr

/-- Maps each `(bank, rail)` pair to its dedicated bare impurity orbital in `Fin 10`.
    Orbitals `4` (`d5`) and `5` (`d6`) are reserved for the even and odd clock modes. -/
def bankOrb (b : QBank) (rail : Bool) : Fin 10 :=
  match b, rail with
  | .A, false => 0
  | .A, true  => 1
  | .B, false => 2
  | .B, true  => 3
  | .C, false => 6
  | .C, true  => 7
  | .D, false => 8
  | .D, true  => 9

lemma bankOrb_injective : Function.Injective (fun p : QBank × Bool => bankOrb p.1 p.2) := by
  rintro ⟨b1, r1⟩ ⟨b2, r2⟩ h
  cases b1 <;> cases r1 <;> cases b2 <;> cases r2 <;> simp [bankOrb] at h ⊢

lemma bankOrb_ne_four (b : QBank) (r : Bool) : bankOrb b r ≠ 4 := by
  cases b <;> cases r <;> decide

lemma bankOrb_ne_five (b : QBank) (r : Bool) : bankOrb b r ≠ 5 := by
  cases b <;> cases r <;> decide

/-- Allowed single-qubit bank transfer pairs in `fixedImpurity10`: `A ↔ B`, `A ↔ C`, `B ↔ D`. -/
def validXfer (src dst : QBank) : Prop :=
  (src = .A ∧ dst = .B) ∨ (src = .B ∧ dst = .A) ∨
  (src = .A ∧ dst = .C) ∨ (src = .C ∧ dst = .A) ∨
  (src = .B ∧ dst = .D) ∨ (src = .D ∧ dst = .B)

instance (src dst : QBank) : Decidable (validXfer src dst) := by
  unfold validXfer; infer_instance

/-- Universal gate set `{H, T, T†, Xfer, CZ}` supported by `fixedImpurity10`.
    On even steps `T j` applies `T` and `CZ j k` routes `A × B → C × D`;
    on odd steps `T j` applies `T†` and `CZ j k` routes `C × D → A × B`. -/
inductive BankedGate (n : ℕ)
  | H (j : Fin n)
  | T (j : Fin n)
  | Xfer (j : Fin n) (src dst : QBank)
  | CZ (j k : Fin n) (hne : j ≠ k)

/-- Whether qubit `q` is acted upon by gate `g`. -/
def BankedGate.actsOn {n : ℕ} (g : BankedGate n) (q : Fin n) : Bool :=
  match g with
  | .H j => q == j
  | .T j => q == j
  | .Xfer j _ _ => q == j
  | .CZ j k _ => q == j || q == k

/-- Target bank of qubit `q` after gate `g` on step parity `even`. -/
def BankedGate.nextBank {n : ℕ} (even : Bool) (g : BankedGate n) (cur : QBank) (q : Fin n) : QBank :=
  match g with
  | .H j => if q = j then .A else cur
  | .T j => if q = j then .B else cur
  | .Xfer j _ dst => if q = j then dst else cur
  | .CZ j k _ =>
      if q = j then (if even then .C else .A)
      else if q = k then (if even then .D else .B)
      else cur

/-- Bank-compatibility precondition of gate `g` on step parity `even` given current bank map `bk`. -/
def BankedGate.validAt {n : ℕ} (even : Bool) (g : BankedGate n) (bk : Fin n → QBank) : Prop :=
  match g with
  | .H j => bk j = .A
  | .T j => bk j = .B
  | .Xfer j src dst => bk j = src ∧ validXfer src dst
  | .CZ j k _ =>
      if even then bk j = .A ∧ bk k = .B
      else bk j = .C ∧ bk k = .D

/-- Exact `2^n × 2^n` unitary matrix of a `BankedGate n` at step parity `even`. -/
noncomputable def bankedGateMat {n : ℕ} (even : Bool) (g : BankedGate n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  match g with
  | .H j => Matrix.of fun y x =>
      if ∀ q, q ≠ j → y q = x q then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x j = true ∧ y j = true then (-1 : ℂ) else 1)
      else 0
  | .T j => Matrix.diagonal fun x =>
      if x j = false then 1
      else if even then Complex.exp (I * (Real.pi / 4 : ℂ))
      else Complex.exp (-(I * (Real.pi / 4 : ℂ)))
  | .Xfer _ _ _ => 1
  | .CZ j k _ => Matrix.diagonal fun x =>
      if x j = true ∧ x k = true then (-1 : ℂ) else 1

/-- Every `bankedGateMat even g` is unitary (`U * Uᴴ = 1` and `Uᴴ * U = 1`). -/
lemma bankedGateMat_unitary {n : ℕ} (even : Bool) (g : BankedGate n) :
    bankedGateMat even g * (bankedGateMat even g)ᴴ = 1 ∧
    (bankedGateMat even g)ᴴ * bankedGateMat even g = 1 := by
  cases g with
  | Xfer j src dst => simp [bankedGateMat]
  | CZ j k hne =>
    have h1 : bankedGateMat even (BankedGate.CZ j k hne) * (bankedGateMat even (BankedGate.CZ j k hne))ᴴ = 1 := by
      ext y x
      simp only [bankedGateMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, Pi.star_apply]
        split_ifs <;> simp
      · simp [hyx]
    have h2 : (bankedGateMat even (BankedGate.CZ j k hne))ᴴ * bankedGateMat even (BankedGate.CZ j k hne) = 1 := by
      ext y x
      simp only [bankedGateMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, Pi.star_apply]
        split_ifs <;> simp
      · simp [hyx]
    exact ⟨h1, h2⟩
  | T j =>
    have hexp1 : Complex.exp (I * (Real.pi / 4 : ℂ)) * starRingEnd ℂ (Complex.exp (I * (Real.pi / 4 : ℂ))) = 1 := by
      rw [← Complex.exp_conj]
      have hconj : starRingEnd ℂ (I * (Real.pi / 4 : ℂ)) = -(I * (Real.pi / 4 : ℂ)) := by
        simp [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hexp2 : Complex.exp (-(I * (Real.pi / 4 : ℂ))) * starRingEnd ℂ (Complex.exp (-(I * (Real.pi / 4 : ℂ)))) = 1 := by
      rw [← Complex.exp_conj]
      have hconj : starRingEnd ℂ (-(I * (Real.pi / 4 : ℂ))) = I * (Real.pi / 4 : ℂ) := by
        simp [map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h1 : bankedGateMat even (BankedGate.T j) * (bankedGateMat even (BankedGate.T j))ᴴ = 1 := by
      ext y x
      simp only [bankedGateMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, Pi.star_apply]
        cases hy : y j <;> cases even <;> simp [hy, hexp1, hexp2]
      · simp [hyx]
    have h2 : (bankedGateMat even (BankedGate.T j))ᴴ * bankedGateMat even (BankedGate.T j) = 1 := by
      ext y x
      simp only [bankedGateMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, Pi.star_apply]
        cases hy : y j <;> cases even <;> simp [hy, mul_comm, hexp1, hexp2]
      · simp [hyx]
    exact ⟨h1, h2⟩
  | H j =>
    have hH_herm : (bankedGateMat even (BankedGate.H j))ᴴ = bankedGateMat even (BankedGate.H j) := by
      ext y x; simp only [bankedGateMat, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hother : ∀ q, q ≠ j → y q = x q
      · have hother' : ∀ q, q ≠ j → x q = y q := fun q hq => (hother q hq).symm
        rw [if_pos hother', if_pos hother]
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        by_cases hy : y j = true <;> by_cases hx : x j = true <;> simp [hy, hx, mul_comm]
      · have hother' : ¬∀ q, q ≠ j → x q = y q := fun h => hother fun q hq => (h q hq).symm
        rw [if_neg hother', if_neg hother, star_zero]
    have hsq : bankedGateMat even (BankedGate.H j) * bankedGateMat even (BankedGate.H j) = 1 := by
      ext y x; rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hother : ∀ q, q ≠ j → y q = x q
      · -- Only z = Function.update x j false and z = Function.update x j true contribute
        let z0 : Fin n → Bool := Function.update x j false
        let z1 : Fin n → Bool := Function.update x j true
        have hz_ne : z0 ≠ z1 := by
          intro h; have := congrFun h j; simp [z0, z1] at this
        have hsum : ∑ z : Fin n → Bool, bankedGateMat even (BankedGate.H j) y z *
            bankedGateMat even (BankedGate.H j) z x =
            bankedGateMat even (BankedGate.H j) y z0 * bankedGateMat even (BankedGate.H j) z0 x +
            bankedGateMat even (BankedGate.H j) y z1 * bankedGateMat even (BankedGate.H j) z1 x := by
          rw [← Finset.sum_pair (f := fun z => bankedGateMat even (BankedGate.H j) y z * bankedGateMat even (BankedGate.H j) z x) hz_ne]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
          have hnot : ¬∀ q, q ≠ j → z q = x q := by
            intro hall; apply hz; simp only [Finset.mem_insert, Finset.mem_singleton]
            cases hzj : z j
            · left; ext q; by_cases hq : q = j
              · subst hq; simp [z0, hzj]
              · simp [z0, hq, hall q hq]
            · right; ext q; by_cases hq : q = j
              · subst hq; simp [z1, hzj]
              · simp [z1, hq, hall q hq]
          simp [bankedGateMat, hnot]
        rw [hsum]
        have hyz0 : ∀ q, q ≠ j → y q = z0 q := fun q hq => by simp [z0, hq, hother q hq]
        have hyz1 : ∀ q, q ≠ j → y q = z1 q := fun q hq => by simp [z1, hq, hother q hq]
        have hz0x : ∀ q, q ≠ j → z0 q = x q := fun q hq => by simp [z0, hq]
        have hz1x : ∀ q, q ≠ j → z1 q = x q := fun q hq => by simp [z1, hq]
        simp only [bankedGateMat, Matrix.of_apply, if_pos hyz0, if_pos hyz1, if_pos hz0x, if_pos hz1x]
        have hhalf : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul]
          have hr : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
            rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
          rw [hr]; push_cast; ring
        by_cases hyx : y = x
        · subst hyx; rw [if_pos rfl]
          cases hyj : y j
          · simp only [z0, z1, hyj, Function.update_self, Bool.false_eq_true, false_and,
              and_false, ↓reduceIte, mul_one]
            linear_combination 2 * hhalf
          · simp only [z0, z1, hyj, Function.update_self, Bool.false_eq_true, false_and,
              and_false, and_self, ↓reduceIte, mul_one, mul_neg]
            linear_combination 2 * hhalf
        · rw [if_neg hyx]
          have hjne : y j ≠ x j := by
            intro heq; apply hyx; ext q
            by_cases hq : q = j
            · subst hq; exact heq
            · exact hother q hq
          cases hyj : y j <;> cases hxj : x j <;> simp_all [z0, z1] <;> ring
      · have hyx : y ≠ x := fun h => hother (fun q _ => by rw [h])
        rw [if_neg hyx]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : ∀ q, q ≠ j → y q = z q
        · have h2 : ¬∀ q, q ≠ j → z q = x q := fun h => hother fun q hq => (h1 q hq).trans (h q hq)
          simp [bankedGateMat, h2]
        · simp [bankedGateMat, h1]
    exact ⟨by rw [hH_herm]; exact hsq, by rw [hH_herm]; exact hsq⟩

/-- A compiled banked universal circuit of `L` steps on `n` qubits, with bank tracking and
    3-step distinctness (`s - r ≥ 3 →` at least 3 distinct qubits advance generation between `r` and `s`). -/
structure ValidBankedCircuit (n L : ℕ) where
  initBank : Fin n → QBank
  steps : Fin L → BankedGate n
  /-- Generation counter of qubit `j` at clock step `r : Fin (L + 1)` (computed inductively). -/
  genOf : Fin (L + 1) → Fin n → Fin (L + 1)
  /-- Bank of qubit `j` at clock step `r : Fin (L + 1)`. -/
  bankOf : Fin (L + 1) → Fin n → QBank
  /-- Bank assigned to each qubit generation `(j, m)` (well-defined because each generation is used once). -/
  genBank : Fin n → Fin (L + 1) → QBank
  hgen0 : ∀ j, (genOf 0 j).val = 0
  hbank0 : ∀ j, bankOf 0 j = initBank j
  hgen_step : ∀ (r : Fin L) (j : Fin n),
    (genOf r.succ j).val = (genOf r.castSucc j).val + if (steps r).actsOn j then 1 else 0
  hbank_step : ∀ (r : Fin L) (j : Fin n),
    bankOf r.succ j = (steps r).nextBank (r.val % 2 == 0) (bankOf r.castSucc j) j
  hgenBank_eq : ∀ (r : Fin (L + 1)) (j : Fin n), genBank j (genOf r j) = bankOf r j
  hvalid : ∀ (r : Fin L), (steps r).validAt (r.val % 2 == 0) (bankOf r.castSucc)
  hthree_step : ∀ (r s : Fin (L + 1)), r.val + 3 ≤ s.val →
    3 ≤ (Finset.univ.filter fun j : Fin n => genOf r j ≠ genOf s j).card

/-- Total number of modes in the generational star-graph model:
    `2 * n * (L + 1)` qubit generational dual-rail modes + `(L + 1)` clock modes + `10` localized impurity modes. -/
def fixedImpurityModes (n L : ℕ) : ℕ := 2 * n * (L + 1) + (L + 1) + 10

/-- Qubit generational dual-rail mode index `(j, m, rail)` in `Fin (fixedImpurityModes n L)`. -/
def genQMode {n L : ℕ} (j : Fin n) (m : Fin (L + 1)) (rail : Bool) : Fin (fixedImpurityModes n L) :=
  ⟨2 * (j.val * (L + 1) + m.val) + if rail then 1 else 0, by
    unfold fixedImpurityModes
    have hj : j.val + 1 ≤ n := j.isLt
    have hm : m.val < L + 1 := m.isLt
    have hmul : j.val * (L + 1) + m.val + 1 ≤ n * (L + 1) := by
      calc j.val * (L + 1) + m.val + 1 ≤ j.val * (L + 1) + (L + 1) := Nat.add_le_add_left hm _
        _ = (j.val + 1) * (L + 1) := by ring
        _ ≤ n * (L + 1) := Nat.mul_le_mul_right (L + 1) hj
    have hmul2 : 2 * (j.val * (L + 1) + m.val) + 2 ≤ 2 * n * (L + 1) := by linarith
    cases rail <;> simp <;> omega⟩

/-- Clock mode index `r : Fin (L + 1)` in `Fin (fixedImpurityModes n L)`. -/
def genClkMode {n L : ℕ} (r : Fin (L + 1)) : Fin (fixedImpurityModes n L) :=
  ⟨2 * n * (L + 1) + r.val, by unfold fixedImpurityModes; omega⟩

/-- Localized impurity eigenmode index `α : Fin 10` in `Fin (fixedImpurityModes n L)`. -/
def genLocMode {n L : ℕ} (α : Fin 10) : Fin (fixedImpurityModes n L) :=
  ⟨2 * n * (L + 1) + (L + 1) + α.val, by unfold fixedImpurityModes; omega⟩

lemma genQMode_lt {n L : ℕ} (j : Fin n) (m : Fin (L + 1)) (rail : Bool) :
    (genQMode j m rail).val < 2 * n * (L + 1) := by
  simp only [genQMode]
  have hj := j.isLt; have hm := m.isLt
  have h1 : j.val * (L + 1) + m.val < n * (L + 1) := by nlinarith
  cases rail <;> simp <;> nlinarith

lemma genQMode_inj {n L : ℕ} {a1 a2 : Fin n} {b1 b2 : Fin (L + 1)} {r1 r2 : Bool}
    (heq : genQMode a1 b1 r1 = genQMode a2 b2 r2) : a1 = a2 ∧ b1 = b2 ∧ r1 = r2 := by
  have hv := congrArg Fin.val heq; simp only [genQMode] at hv
  have hd : a1.val * (L + 1) + b1.val = a2.val * (L + 1) + b2.val := by
    cases r1 <;> cases r2 <;> simp at hv <;> omega
  have ha : a1 = a2 := by
    apply Fin.ext
    have hq1 : (a1.val * (L + 1) + b1.val) / (L + 1) = a1.val := by
      rw [mul_comm a1.val (L + 1), Nat.mul_add_div (Nat.succ_pos L), Nat.div_eq_of_lt b1.isLt, add_zero]
    have hq2 : (a2.val * (L + 1) + b2.val) / (L + 1) = a2.val := by
      rw [mul_comm a2.val (L + 1), Nat.mul_add_div (Nat.succ_pos L), Nat.div_eq_of_lt b2.isLt, add_zero]
    rw [← hq1, ← hq2, hd]
  subst ha
  have hb : b1 = b2 := Fin.ext (by omega)
  subst hb
  have hr' : r1 = r2 := by cases r1 <;> cases r2 <;> simp at hv ⊢
  exact ⟨rfl, rfl, hr'⟩


/-- Generational Fock basis state `|encGenState C r x⟩`:
    qubit `j` occupies `genQMode j (C.genOf r j) (x j)`, clock occupies `genClkMode r`,
    localized modes are empty. -/
def encGenState {n L : ℕ} (C : ValidBankedCircuit n L)
    (r : Fin (L + 1)) (x : Fin n → Bool) : Fin (fixedImpurityModes n L) → Bool :=
  fun p =>
    if h1 : p.val < 2 * n * (L + 1) then
      let qIdx := (p.val / 2) / (L + 1)
      let mIdx := (p.val / 2) % (L + 1)
      let rail := p.val % 2 == 1
      if hq : qIdx < n then
        (C.genOf r ⟨qIdx, hq⟩).val == mIdx && x ⟨qIdx, hq⟩ == rail
      else false
    else
      p == genClkMode r

lemma encGenState_genQMode {n L : ℕ} (C : ValidBankedCircuit n L)
    (r : Fin (L + 1)) (x : Fin n → Bool) (j : Fin n) (m : Fin (L + 1)) (rail : Bool) :
    encGenState C r x (genQMode j m rail) = (C.genOf r j == m && x j == rail) := by
  have hlt := genQMode_lt j m rail
  unfold encGenState; rw [dif_pos hlt]
  have hdiv2 : (genQMode j m rail).val / 2 = j.val * (L + 1) + m.val := by
    simp only [genQMode]; cases rail <;> simp <;> omega
  have hq : ((genQMode j m rail).val / 2) / (L + 1) = j.val := by
    rw [hdiv2, mul_comm j.val (L + 1), Nat.mul_add_div (Nat.succ_pos L), Nat.div_eq_of_lt m.isLt, add_zero]
  have hm : ((genQMode j m rail).val / 2) % (L + 1) = m.val := by
    rw [hdiv2, mul_comm j.val (L + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
  have hr : ((genQMode j m rail).val % 2 == 1) = rail := by
    simp only [genQMode]; cases rail <;> simp <;> omega
  have hqn : ((genQMode j m rail).val / 2) / (L + 1) < n := by rw [hq]; exact j.isLt
  rw [dif_pos hqn]
  have hj_eq : (⟨((genQMode j m rail).val / 2) / (L + 1), hqn⟩ : Fin n) = j := Fin.ext hq
  rw [hj_eq, hm, hr]
  cases h1 : (C.genOf r j == m) <;> cases h2 : (x j == rail) <;> simp_all [Fin.ext_iff]

lemma encGenState_genClkMode {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (x : Fin n → Bool) :
    encGenState C r x (genClkMode s) = (s == r) := by
  unfold encGenState
  have hge : ¬ (genClkMode (n := n) (L := L) s).val < 2 * n * (L + 1) := by
    dsimp only [genClkMode]; omega
  rw [dif_neg hge]
  by_cases h : s = r
  · subst h; simp
  · have hne : genClkMode (n := n) (L := L) s ≠ genClkMode r := by
      intro heq; apply h; apply Fin.ext; have := congrArg Fin.val heq; dsimp only [genClkMode] at this; omega
    simp [h, hne]

lemma encGenState_genLocMode {n L : ℕ} (C : ValidBankedCircuit n L)
    (r : Fin (L + 1)) (x : Fin n → Bool) (α : Fin 10) :
    encGenState C r x (genLocMode α) = false := by
  unfold encGenState
  have hge : ¬ (genLocMode (n := n) (L := L) α).val < 2 * n * (L + 1) := by
    dsimp only [genLocMode]; omega
  rw [dif_neg hge]
  have hne : genLocMode (n := n) (L := L) α ≠ genClkMode r := by
    intro heq; have := congrArg Fin.val heq; dsimp only [genLocMode, genClkMode] at this; omega
  simp [hne]

/-! ## Part 6: Dressed Hopping Expansion & Polynomial Non-Resonant Integer Spectrum -/

lemma dressedHop_expand {N : ℕ} (u v : Fin N → ℂ) :
    (dressedAnnihilate u)ᴴ * dressedAnnihilate v =
    ∑ p : Fin N, ∑ q : Fin N, (star (u p) * v q) • ((jwAnnihilate p)ᴴ * jwAnnihilate q) := by
  unfold dressedAnnihilate
  rw [Matrix.conjTranspose_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma resPart_twoBody {N : ℕ} (ε : Fin N → ℝ) (u1 v1 u2 v2 : Fin N → ℂ) :
    resPart ε (((dressedAnnihilate u1)ᴴ * dressedAnnihilate v1) *
      ((dressedAnnihilate u2)ᴴ * dressedAnnihilate v2)) =
    ∑ p1 : Fin N, ∑ q1 : Fin N, ∑ p2 : Fin N, ∑ q2 : Fin N,
      if (ε p1 - ε q1) + (ε p2 - ε q2) = 0 then
        ((star (u1 p1) * v1 q1) * (star (u2 p2) * v2 q2)) •
          (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * ((jwAnnihilate p2)ᴴ * jwAnnihilate q2))
      else 0 := by
  rw [dressedHop_expand u1 v1, dressedHop_expand u2 v2]
  rw [Finset.sum_mul, resPart_sum]; refine Finset.sum_congr rfl fun p1 _ => ?_
  rw [Finset.sum_mul, resPart_sum]; refine Finset.sum_congr rfl fun q1 _ => ?_
  rw [Finset.mul_sum, resPart_sum]; refine Finset.sum_congr rfl fun p2 _ => ?_
  rw [Finset.mul_sum, resPart_sum]; refine Finset.sum_congr rfl fun q2 _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, resPart_smul]
  have hsh := mul_energy_shift ε (jwHop_energy_shift ε p1 q1) (jwHop_energy_shift ε p2 q2)
  by_cases h0 : (ε p1 - ε q1) + (ε p2 - ε q2) = 0
  · rw [if_pos h0, resPart_eq_self_of_shift_zero ε (h0 ▸ hsh)]
  · rw [if_neg h0, resPart_eq_zero_of_shift_ne ε h0 hsh, smul_zero]

lemma resPart_threeBody {N : ℕ} (ε : Fin N → ℝ) (u1 v1 u2 v2 u3 v3 : Fin N → ℂ) :
    resPart ε (((dressedAnnihilate u1)ᴴ * dressedAnnihilate v1) *
      (((dressedAnnihilate u2)ᴴ * dressedAnnihilate v2) *
        ((dressedAnnihilate u3)ᴴ * dressedAnnihilate v3))) =
    ∑ p1 : Fin N, ∑ q1 : Fin N, ∑ p2 : Fin N, ∑ q2 : Fin N, ∑ p3 : Fin N, ∑ q3 : Fin N,
      if (ε p1 - ε q1) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 then
        ((star (u1 p1) * v1 q1) * ((star (u2 p2) * v2 q2) * (star (u3 p3) * v3 q3))) •
          (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) *
            (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)))
      else 0 := by
  rw [dressedHop_expand u1 v1, dressedHop_expand u2 v2, dressedHop_expand u3 v3]
  rw [Finset.sum_mul, resPart_sum]; refine Finset.sum_congr rfl fun p1 _ => ?_
  rw [Finset.sum_mul, resPart_sum]; refine Finset.sum_congr rfl fun q1 _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, resPart_sum]; refine Finset.sum_congr rfl fun p2 _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, resPart_sum]; refine Finset.sum_congr rfl fun q2 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, resPart_sum]; refine Finset.sum_congr rfl fun p3 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, resPart_sum]; refine Finset.sum_congr rfl fun q3 _ => ?_
  have h23 : ((star (u2 p2) * v2 q2) • ((jwAnnihilate p2)ᴴ * jwAnnihilate q2)) *
      ((star (u3 p3) * v3 q3) • ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)) =
      ((star (u2 p2) * v2 q2) * (star (u3 p3) * v3 q3)) •
        (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h23, Matrix.smul_mul, Matrix.mul_smul, smul_smul, resPart_smul]
  have hsh23 := mul_energy_shift ε (jwHop_energy_shift ε p2 q2) (jwHop_energy_shift ε p3 q3)
  have hsh := mul_energy_shift ε (jwHop_energy_shift ε p1 q1) hsh23
  by_cases h0 : (ε p1 - ε q1) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0
  · rw [if_pos h0, resPart_eq_self_of_shift_zero ε (h0 ▸ hsh)]
  · rw [if_neg h0, resPart_eq_zero_of_shift_ne ε h0 hsh, smul_zero]

/-- Number of independent integer frequency variables: `n * (L + 1)` qubit-generation variables
    plus `10` localized-mode variables. -/
def numIndepVars (n L : ℕ) : ℕ := n * (L + 1) + 10

def qVar {n L : ℕ} (j : Fin n) (m : Fin (L + 1)) : Fin (numIndepVars n L) :=
  ⟨j.val * (L + 1) + m.val, by
    unfold numIndepVars
    have hj : j.val + 1 ≤ n := j.isLt; have hm := m.isLt
    have h1 : j.val * (L + 1) + m.val < (j.val + 1) * (L + 1) := by nlinarith
    have h2 : (j.val + 1) * (L + 1) ≤ n * (L + 1) := Nat.mul_le_mul_right _ hj
    linarith⟩

def locVar {n L : ℕ} (α : Fin 10) : Fin (numIndepVars n L) :=
  ⟨n * (L + 1) + α.val, by unfold numIndepVars; omega⟩

lemma qVar_ne_locVar {n L : ℕ} (j : Fin n) (m : Fin (L + 1)) (α : Fin 10) :
    qVar j m ≠ locVar α := by
  intro h; have := congrArg Fin.val h; simp only [qVar, locVar] at this
  have hj : j.val + 1 ≤ n := j.isLt; have hm := m.isLt
  have h1 : j.val * (L + 1) + m.val < (j.val + 1) * (L + 1) := by nlinarith
  have h2 : (j.val + 1) * (L + 1) ≤ n * (L + 1) := Nat.mul_le_mul_right _ hj
  linarith

lemma qVar_injective {n L : ℕ} : Function.Injective (fun p : Fin n × Fin (L + 1) => qVar p.1 p.2) := by
  rintro ⟨j1, m1⟩ ⟨j2, m2⟩ h
  have hv := congrArg Fin.val h; simp only [qVar] at hv
  have hj : j1 = j2 := by
    apply Fin.ext
    have hq1 : (j1.val * (L + 1) + m1.val) / (L + 1) = j1.val := by
      rw [mul_comm j1.val (L + 1), Nat.mul_add_div (Nat.succ_pos L), Nat.div_eq_of_lt m1.isLt, add_zero]
    have hq2 : (j2.val * (L + 1) + m2.val) / (L + 1) = j2.val := by
      rw [mul_comm j2.val (L + 1), Nat.mul_add_div (Nat.succ_pos L), Nat.div_eq_of_lt m2.isLt, add_zero]
    rw [← hq1, ← hq2, hv]
  subst hj; exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hv))

lemma locVar_injective {n L : ℕ} : Function.Injective (@locVar n L) := by
  intro α β h; apply Fin.ext; have := congrArg Fin.val h; simp only [locVar] at this; omega

def unitVec {M : ℕ} (i : Fin M) : Fin M → ℤ := fun k => if k = i then 1 else 0

/-- Clock linear form: `-∑_{j} e_{qVar j (C.genOf r j)}` so that every encoded basis state
    `encGenState C r x` has total formal energy `0` (constant shell energy `K_shell`). -/
def clkLinForm {n L : ℕ} (C : ValidBankedCircuit n L) (r : Fin (L + 1)) :
    Fin (numIndepVars n L) → ℤ :=
  fun i => - ∑ j : Fin n, unitVec (qVar j (C.genOf r j)) i

/-- Formal integer linear form for every eigenmode `p : Fin (fixedImpurityModes n L)`. -/
def modeLinForm {n L : ℕ} (C : ValidBankedCircuit n L) (p : Fin (fixedImpurityModes n L)) :
    Fin (numIndepVars n L) → ℤ :=
  if h1 : p.val < 2 * n * (L + 1) then
    let qIdx := (p.val / 2) / (L + 1)
    let mIdx := (p.val / 2) % (L + 1)
    if hq : qIdx < n then
      unitVec (qVar ⟨qIdx, hq⟩ ⟨mIdx, Nat.mod_lt _ (Nat.succ_pos L)⟩)
    else 0
  else if h2 : p.val < 2 * n * (L + 1) + (L + 1) then
    clkLinForm C ⟨p.val - 2 * n * (L + 1), by omega⟩
  else
    unitVec (locVar ⟨p.val - (2 * n * (L + 1) + (L + 1)), by
      have hp : p.val < 2 * n * (L + 1) + (L + 1) + 10 := p.isLt; omega⟩)

lemma modeLinForm_genQMode {n L : ℕ} (C : ValidBankedCircuit n L)
    (j : Fin n) (m : Fin (L + 1)) (rail : Bool) :
    modeLinForm C (genQMode j m rail) = unitVec (qVar j m) := by
  have hlt := genQMode_lt j m rail
  unfold modeLinForm; rw [dif_pos hlt]
  have hdiv2 : (genQMode j m rail).val / 2 = j.val * (L + 1) + m.val := by
    simp only [genQMode]; cases rail <;> simp <;> omega
  have hq : ((genQMode j m rail).val / 2) / (L + 1) = j.val := by
    rw [hdiv2, mul_comm j.val (L + 1), Nat.mul_add_div (Nat.succ_pos L), Nat.div_eq_of_lt m.isLt, add_zero]
  have hm : ((genQMode j m rail).val / 2) % (L + 1) = m.val := by
    rw [hdiv2, mul_comm j.val (L + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
  have hqn : ((genQMode j m rail).val / 2) / (L + 1) < n := by rw [hq]; exact j.isLt
  rw [dif_pos hqn]
  have hj_eq : (⟨((genQMode j m rail).val / 2) / (L + 1), hqn⟩ : Fin n) = j := Fin.ext hq
  have hm_eq : (⟨((genQMode j m rail).val / 2) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ : Fin (L + 1)) = m :=
    Fin.ext hm
  rw [hj_eq, hm_eq]

lemma modeLinForm_genClkMode {n L : ℕ} (C : ValidBankedCircuit n L) (r : Fin (L + 1)) :
    modeLinForm C (genClkMode r) = clkLinForm C r := by
  unfold modeLinForm
  have hge : ¬ (genClkMode (n := n) (L := L) r).val < 2 * n * (L + 1) := by
    dsimp only [genClkMode]; omega
  have hlt : (genClkMode (n := n) (L := L) r).val < 2 * n * (L + 1) + (L + 1) := by
    dsimp only [genClkMode]; omega
  rw [dif_neg hge, dif_pos hlt]
  congr 1; apply Fin.ext; dsimp only [genClkMode]; omega

lemma modeLinForm_genLocMode {n L : ℕ} (C : ValidBankedCircuit n L) (α : Fin 10) :
    modeLinForm C (genLocMode α) = unitVec (locVar α) := by
  unfold modeLinForm
  have hge1 : ¬ (genLocMode (n := n) (L := L) α).val < 2 * n * (L + 1) := by
    dsimp only [genLocMode]; omega
  have hge2 : ¬ (genLocMode (n := n) (L := L) α).val < 2 * n * (L + 1) + (L + 1) := by
    dsimp only [genLocMode]; omega
  rw [dif_neg hge1, dif_neg hge2]
  congr 2; apply Fin.ext; dsimp only [genLocMode]; omega

lemma clkLinForm_apply_qVar {n L : ℕ} (C : ValidBankedCircuit n L)
    (r : Fin (L + 1)) (j : Fin n) (m : Fin (L + 1)) :
    clkLinForm C r (qVar j m) = if m = C.genOf r j then -1 else 0 := by
  unfold clkLinForm
  have hsum : ∑ l : Fin n, unitVec (qVar l (C.genOf r l)) (qVar j m) =
      if m = C.genOf r j then 1 else 0 := by
    rw [Finset.sum_eq_single j]
    · unfold unitVec
      by_cases hm : m = C.genOf r j
      · subst hm; simp
      · have hne : qVar j m ≠ qVar j (C.genOf r j) := fun h =>
          hm ((Prod.ext_iff.mp (@qVar_injective n L (j, m) (j, C.genOf r j) h)).2)
        simp [hm, hne]
    · intro l _ hlj; unfold unitVec
      have hne : qVar j m ≠ qVar l (C.genOf r l) := fun h =>
        hlj ((Prod.ext_iff.mp (@qVar_injective n L (j, m) (l, C.genOf r l) h)).1).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum]; split_ifs <;> ring

lemma clkLinForm_sub_apply_qVar {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (j : Fin n) (m : Fin (L + 1)) :
    clkLinForm C s (qVar j m) - clkLinForm C r (qVar j m) =
    (if m = C.genOf r j then 1 else 0) - (if m = C.genOf s j then 1 else 0) := by
  rw [clkLinForm_apply_qVar, clkLinForm_apply_qVar]; split_ifs <;> ring

lemma clkLinForm_sub_apply_locVar {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (α : Fin 10) :
    clkLinForm C s (locVar α) - clkLinForm C r (locVar α) = 0 := by
  have h0 : ∀ t : Fin (L + 1), clkLinForm C t (locVar α) = 0 := by
    intro t; unfold clkLinForm
    have : ∑ j : Fin n, unitVec (qVar j (C.genOf t j)) (locVar α) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold unitVec; simp [(qVar_ne_locVar j (C.genOf t j) α).symm]
    rw [this, neg_zero]
  rw [h0 s, h0 r, sub_self]

lemma clkLinForm_sub_support_ge_six {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (hdist : r.val + 3 ≤ s.val ∨ s.val + 3 ≤ r.val) :
    6 ≤ (Finset.univ.filter fun i : Fin (numIndepVars n L) =>
      clkLinForm C s i - clkLinForm C r i ≠ 0).card := by
  let J := Finset.univ.filter fun j : Fin n => C.genOf r j ≠ C.genOf s j
  have hJ : 3 ≤ J.card := by
    rcases hdist with h1 | h2
    · exact C.hthree_step r s h1
    · have h := C.hthree_step s r h2
      have heq : (Finset.univ.filter fun j : Fin n => C.genOf s j ≠ C.genOf r j) = J := by
        ext j; simp [J, ne_comm]
      rwa [heq] at h
  let S1 := J.image fun j => qVar j (C.genOf r j)
  let S2 := J.image fun j => qVar j (C.genOf s j)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_image] at hi1 hi2
    obtain ⟨j1, hj1, rfl⟩ := hi1
    obtain ⟨j2, _, heq⟩ := hi2
    have hp := @qVar_injective n L (j2, C.genOf s j2) (j1, C.genOf r j1) heq
    have hjeq : j2 = j1 := (Prod.ext_iff.mp hp).1
    subst hjeq
    exact (Finset.mem_filter.mp hj1).2 (Prod.ext_iff.mp hp).2.symm
  have hc1 : S1.card = J.card := Finset.card_image_of_injective J fun j1 j2 h =>
    (Prod.ext_iff.mp (@qVar_injective n L (j1, _) (j2, _) h)).1
  have hc2 : S2.card = J.card := Finset.card_image_of_injective J fun j1 j2 h =>
    (Prod.ext_iff.mp (@qVar_injective n L (j1, _) (j2, _) h)).1
  have hsub : S1 ∪ S2 ⊆ Finset.univ.filter fun i => clkLinForm C s i - clkLinForm C r i ≠ 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hi with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
      have hne := (Finset.mem_filter.mp hj).2
      rw [clkLinForm_sub_apply_qVar, if_pos rfl, if_neg hne]; norm_num
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
      have hne := (Finset.mem_filter.mp hj).2
      rw [clkLinForm_sub_apply_qVar, if_neg hne.symm, if_pos rfl]; norm_num
  have hcard : (S1 ∪ S2).card = 2 * J.card := by
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]; ring
  calc 6 ≤ 2 * J.card := by omega
    _ = (S1 ∪ S2).card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

lemma add_four_unitVec_ne_zero {M : ℕ} {u : Fin M → ℤ}
    (hcard : 6 ≤ (Finset.univ.filter fun i : Fin M => u i ≠ 0).card)
    (a b c d : Fin M) :
    ∃ i : Fin M, u i + (unitVec a i - unitVec b i) + (unitVec c i - unitVec d i) ≠ 0 := by
  let S := Finset.univ.filter fun i : Fin M => u i ≠ 0
  let T : Finset (Fin M) := {a, b, c, d}
  have hT : T.card ≤ 4 := by
    calc T.card ≤ ({b, c, d} : Finset (Fin M)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({c, d} : Finset (Fin M)).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ ((({d} : Finset (Fin M)).card + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
      _ = 4 := by simp
  have hne : (S \ T).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
    have h3 : 6 ≤ S.card := hcard
    omega
  obtain ⟨i, hi⟩ := hne
  rw [Finset.mem_sdiff] at hi
  have hui : u i ≠ 0 := (Finset.mem_filter.mp hi.1).2
  have hnotT : i ∉ T := hi.2
  simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotT
  refine ⟨i, ?_⟩
  unfold unitVec
  rw [if_neg hnotT.1, if_neg hnotT.2.1, if_neg hnotT.2.2.1, if_neg hnotT.2.2.2]
  simpa using hui

lemma add_two_unitVec_ne_zero {M : ℕ} {u : Fin M → ℤ}
    (hcard : 4 ≤ (Finset.univ.filter fun i : Fin M => u i ≠ 0).card)
    (a b : Fin M) :
    ∃ i : Fin M, u i + (unitVec a i - unitVec b i) ≠ 0 := by
  let S := Finset.univ.filter fun i : Fin M => u i ≠ 0
  let T : Finset (Fin M) := {a, b}
  have hT : T.card ≤ 2 := by
    calc T.card ≤ ({b} : Finset (Fin M)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  have hne : (S \ T).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
    have h3 : 4 ≤ S.card := hcard
    omega
  obtain ⟨i, hi⟩ := hne
  rw [Finset.mem_sdiff] at hi
  have hui : u i ≠ 0 := (Finset.mem_filter.mp hi.1).2
  have hnotT : i ∉ T := hi.2
  simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotT
  refine ⟨i, ?_⟩
  unfold unitVec
  rw [if_neg hnotT.1, if_neg hnotT.2]
  simpa using hui

/-- **Polynomial Non-Resonant Integer Energy Assignment for `fixedImpurity10`**:
    Using `exists_nonresonant_integer_assignment` from `KrawtchoukSidon.lean`, there exist
    positive integer frequencies `k : Fin (fixedImpurityModes n L) → ℕ` and a constant shell
    integer `K_shell` such that:
    1. Every mode has `1 ≤ k p` (so all dressed energies `ε p = k p * Δ_det > 0`, making the
       Fock vacuum the unique ground state with Fermi-sea gap `≥ Δ_det`).
    2. Every encoded basis state `encGenState C r x` has the EXACT SAME total integer energy
       `∑ p, if encGenState C r x p then k p else 0 = K_shell`.
    3. Any 2-body or 3-body frequency combination vanishes over `ℤ` IF AND ONLY IF its formal
       linear form vanishes identically on all `numIndepVars n L` independent variables! -/
theorem exists_nonresonant_circuit_int_energies {n L : ℕ} (C : ValidBankedCircuit n L) :
    ∃ (k : Fin (fixedImpurityModes n L) → ℕ) (K_shell : ℕ),
      (∀ p, 1 ≤ k p ∧ k p ≤ 1 + 2 * numIndepVars n L * ((fixedImpurityModes n L) ^ 4 + (fixedImpurityModes n L) ^ 6 + 1)) ∧
      (∀ r x, (∑ p : Fin (fixedImpurityModes n L), if encGenState C r x p then k p else 0) = K_shell) ∧
      (∀ p1 q1 p2 q2,
        ((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) = 0 ↔
        ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
             (modeLinForm C p2 i - modeLinForm C q2 i) = 0) ∧
      (∀ p1 q1 p2 q2 p3 q3,
        ((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) = 0 ↔
        ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
             ((modeLinForm C p2 i - modeLinForm C q2 i) +
              (modeLinForm C p3 i - modeLinForm C q3 i)) = 0) := by
  -- Build the finite list of all nonzero 2-body and 3-body difference linear forms
  let D2 : Finset (Fin (numIndepVars n L) → ℤ) :=
    (Finset.univ.product (Finset.univ.product (Finset.univ.product Finset.univ))).image
      (fun t : Fin (fixedImpurityModes n L) × Fin (fixedImpurityModes n L) ×
               Fin (fixedImpurityModes n L) × Fin (fixedImpurityModes n L) =>
        fun i => (modeLinForm C t.1 i - modeLinForm C t.2.1 i) +
                 (modeLinForm C t.2.2.1 i - modeLinForm C t.2.2.2 i))
  let D3 : Finset (Fin (numIndepVars n L) → ℤ) :=
    (Finset.univ.product (Finset.univ.product (Finset.univ.product
      (Finset.univ.product (Finset.univ.product Finset.univ))))).image
      (fun t : Fin (fixedImpurityModes n L) × Fin (fixedImpurityModes n L) ×
               Fin (fixedImpurityModes n L) × Fin (fixedImpurityModes n L) ×
               Fin (fixedImpurityModes n L) × Fin (fixedImpurityModes n L) =>
        fun i => (modeLinForm C t.1 i - modeLinForm C t.2.1 i) +
                 ((modeLinForm C t.2.2.1 i - modeLinForm C t.2.2.2.1 i) +
                  (modeLinForm C t.2.2.2.2.1 i - modeLinForm C t.2.2.2.2.2 i)))
  let F : Finset (Fin (numIndepVars n L) → ℤ) := (D2 ∪ D3).filter (fun c => c ≠ 0)
  have hF : ∀ c ∈ F, ∃ i : Fin (numIndepVars n L), c i ≠ 0 := by
    intro c hc; by_contra h; push_neg at h; exact (Finset.mem_filter.mp hc).2 (funext h)
  -- Get non-resonant integer assignment a : Fin (numIndepVars n L) → ℕ
  obtain ⟨a, ha_pos, ha_nonres⟩ := exists_nonresonant_integer_assignment (numIndepVars n L) F hF
  -- Choose shift M large enough that M + ∑ i, modeLinForm C p i * a i ≥ 1 for every p
  let rawE : Fin (fixedImpurityModes n L) → ℤ := fun p =>
    ∑ i : Fin (numIndepVars n L), modeLinForm C p i * (a i : ℤ)
  let M : ℕ := 1 + ∑ i : Fin (numIndepVars n L), a i
  have hraw_ge : ∀ p : Fin (fixedImpurityModes n L), (1 : ℤ) ≤ (M : ℤ) + rawE p := by
    intro p
    have habs : ∀ i : Fin (numIndepVars n L), -(a i : ℤ) ≤ modeLinForm C p i * (a i : ℤ) := by
      intro i
      have hai : (0 : ℤ) ≤ (a i : ℤ) := Nat.cast_nonneg _
      have hge : (-1 : ℤ) ≤ modeLinForm C p i := by
        unfold modeLinForm
        by_cases h1 : p.val < 2 * n * (L + 1)
        · rw [dif_pos h1]
          by_cases hq : (p.val / 2) / (L + 1) < n
          · rw [dif_pos hq]; unfold unitVec; split_ifs <;> omega
          · rw [dif_neg hq]; norm_num
        · rw [dif_neg h1]
          by_cases h2 : p.val < 2 * n * (L + 1) + (L + 1)
          · rw [dif_pos h2]; unfold clkLinForm
            let r' : Fin (L + 1) := ⟨p.val - 2 * n * (L + 1), by omega⟩
            have hsum_le : ∑ j : Fin n, unitVec (qVar j (C.genOf r' j)) i ≤ 1 := by
              by_cases hex : ∃ j : Fin n, i = qVar j (C.genOf r' j)
              · obtain ⟨j0, hj0⟩ := hex
                rw [Finset.sum_eq_single j0]
                · unfold unitVec; simp [hj0]
                · intro j _ hjj0; unfold unitVec
                  have hne : i ≠ qVar j (C.genOf r' j) := by
                    rw [hj0]; intro heq
                    exact hjj0 ((Prod.ext_iff.mp (@qVar_injective n L (j0, C.genOf r' j0) (j, C.genOf r' j) heq)).1).symm
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ j0) h
              · push_neg at hex
                have : ∑ j : Fin n, unitVec (qVar j (C.genOf r' j)) i = 0 := by
                  refine Finset.sum_eq_zero fun j _ => ?_; unfold unitVec; simp [hex j]
                omega
            have : - ∑ j : Fin n, unitVec (qVar j (C.genOf r' j)) i ≥ -1 := by linarith
            exact this
          · rw [dif_neg h2]; unfold unitVec; split_ifs <;> omega
      nlinarith
    have hsum : -(∑ i : Fin (numIndepVars n L), (a i : ℤ)) ≤ rawE p := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => habs i
    have hM : (M : ℤ) = 1 + ∑ i : Fin (numIndepVars n L), (a i : ℤ) := by
      dsimp only [M]; push_cast; rfl
    linarith
  let k : Fin (fixedImpurityModes n L) → ℕ := fun p => ((M : ℤ) + rawE p).toNat
  have hk_cast : ∀ p, (k p : ℤ) = (M : ℤ) + rawE p := fun p =>
    Int.toNat_of_nonneg (by linarith [hraw_ge p])
  refine ⟨k, (n + 1) * M, ?_, ?_, ?_, ?_⟩
  · intro p
    have hge := hraw_ge p
    have hcast := hk_cast p
    refine ⟨by omega, ?_⟩
    have hF_le : F.card ≤ (fixedImpurityModes n L) ^ 4 + (fixedImpurityModes n L) ^ 6 := by
      calc F.card ≤ (D2 ∪ D3).card := Finset.card_filter_le _ _
        _ ≤ D2.card + D3.card := Finset.card_union_le _ _
        _ ≤ (fixedImpurityModes n L) ^ 4 + (fixedImpurityModes n L) ^ 6 := by
          have hD2 : D2.card ≤ (fixedImpurityModes n L) ^ 4 := by
            calc D2.card ≤ (Finset.univ.product (Finset.univ.product (Finset.univ.product (Finset.univ : Finset (Fin (fixedImpurityModes n L)))))).card :=
                  Finset.card_image_le
              _ = (fixedImpurityModes n L) ^ 4 := by simp [pow_succ, mul_assoc]
          have hD3 : D3.card ≤ (fixedImpurityModes n L) ^ 6 := by
            calc D3.card ≤ (Finset.univ.product (Finset.univ.product (Finset.univ.product (Finset.univ.product (Finset.univ.product (Finset.univ : Finset (Fin (fixedImpurityModes n L)))))))).card :=
                  Finset.card_image_le
              _ = (fixedImpurityModes n L) ^ 6 := by simp [pow_succ, mul_assoc]
          omega
    have hsum_a : ∑ i : Fin (numIndepVars n L), a i ≤
        numIndepVars n L * ((fixedImpurityModes n L) ^ 4 + (fixedImpurityModes n L) ^ 6 + 1) := by
      calc ∑ i : Fin (numIndepVars n L), a i
          ≤ ∑ _i : Fin (numIndepVars n L), (F.card + 1) := Finset.sum_le_sum fun i _ => (ha_pos i).2
        _ = numIndepVars n L * (F.card + 1) := by simp
        _ ≤ numIndepVars n L * ((fixedImpurityModes n L) ^ 4 + (fixedImpurityModes n L) ^ 6 + 1) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_right hF_le 1)
    have hraw_le : rawE p ≤ ∑ i : Fin (numIndepVars n L), (a i : ℤ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hai : (0 : ℤ) ≤ (a i : ℤ) := Nat.cast_nonneg _
      have hle1 : modeLinForm C p i ≤ 1 := by
        unfold modeLinForm
        by_cases h1 : p.val < 2 * n * (L + 1)
        · rw [dif_pos h1]; by_cases hq : (p.val / 2) / (L + 1) < n
          · rw [dif_pos hq]; unfold unitVec; split_ifs <;> omega
          · rw [dif_neg hq]; norm_num
        · rw [dif_neg h1]; by_cases h2 : p.val < 2 * n * (L + 1) + (L + 1)
          · rw [dif_pos h2]; unfold clkLinForm
            have hnn : (0 : ℤ) ≤ ∑ j : Fin n, unitVec (qVar j (C.genOf ⟨p.val - 2 * n * (L + 1), by omega⟩ j)) i :=
              Finset.sum_nonneg fun j _ => by unfold unitVec; split_ifs <;> omega
            linarith
          · rw [dif_neg h2]; unfold unitVec; split_ifs <;> omega
      nlinarith
    have hM_cast : (M : ℤ) = 1 + ∑ i : Fin (numIndepVars n L), (a i : ℤ) := by dsimp [M]; push_cast; rfl
    have hsum_cast : (∑ i : Fin (numIndepVars n L), (a i : ℤ)) = ((∑ i : Fin (numIndepVars n L), a i : ℕ) : ℤ) := by
      push_cast; rfl
    have hk_le_sum : k p ≤ 1 + 2 * (∑ i : Fin (numIndepVars n L), a i) := by omega
    calc k p ≤ 1 + 2 * (∑ i : Fin (numIndepVars n L), a i) := hk_le_sum
      _ ≤ 1 + 2 * (numIndepVars n L * ((fixedImpurityModes n L) ^ 4 + (fixedImpurityModes n L) ^ 6 + 1)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsum_a) 1
      _ = 1 + 2 * numIndepVars n L * ((fixedImpurityModes n L) ^ 4 + (fixedImpurityModes n L) ^ 6 + 1) := by ring
  · intro r x
    -- Prove ∑ p, if encGenState C r x p then (k p : ℤ) else 0 = ((n + 1) * M : ℤ)
    suffices hZ : (∑ p : Fin (fixedImpurityModes n L), if encGenState C r x p then (k p : ℤ) else 0) =
        (((n + 1) * M : ℕ) : ℤ) by
      exact Int.ofNat.inj (by simpa [Nat.cast_sum] using hZ)
    -- Split sum into qubit modes (< 2*n*(L+1)) and non-qubit modes
    have hocc : (Finset.univ.filter fun p : Fin (fixedImpurityModes n L) => encGenState C r x p = true) =
        insert (genClkMode r) (Finset.univ.image fun j : Fin n => genQMode j (C.genOf r j) (x j)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hp
        by_cases h1 : p.val < 2 * n * (L + 1)
        · right
          have hq : (p.val / 2) / (L + 1) < n := Nat.div_lt_of_lt_mul (by
            have : p.val / 2 < n * (L + 1) := Nat.div_lt_of_lt_mul (by linarith); linarith)
          let j : Fin n := ⟨(p.val / 2) / (L + 1), hq⟩
          refine ⟨j, ?_⟩
          unfold encGenState at hp; rw [dif_pos h1, dif_pos hq] at hp
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          apply Fin.ext; simp only [genQMode, j]
          have hdiv := Nat.div_add_mod (p.val / 2) (L + 1)
          have hmul : (p.val / 2 / (L + 1)) * (L + 1) + (C.genOf r j).val = p.val / 2 := by
            rw [hp.1, mul_comm]; exact hdiv
          rw [hmul]
          have h2 : p.val % 2 = 0 ∨ p.val % 2 = 1 := by omega
          rcases h2 with h0' | h1'
          · have hxf : x j = false := by rw [hp.2]; simp [h0']
            rw [hxf]; simp; omega
          · have hxt : x j = true := by rw [hp.2]; simp [h1']
            rw [hxt]; simp; omega
        · left
          unfold encGenState at hp; rw [dif_neg h1] at hp
          exact eq_of_beq hp
      · rintro (rfl | ⟨j, _, rfl⟩)
        · rw [encGenState_genClkMode]; simp
        · rw [encGenState_genQMode]; simp
    rw [← Finset.sum_filter, hocc]
    have hnotmem : genClkMode r ∉ Finset.univ.image (fun j : Fin n => genQMode j (C.genOf r j) (x j)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j heq; have hval := congrArg Fin.val heq; have hlt := genQMode_lt j (C.genOf r j) (x j)
      simp only [genClkMode] at hval; omega
    rw [Finset.sum_insert hnotmem]
    have hinj : Set.InjOn (fun j : Fin n => genQMode j (C.genOf r j) (x j)) (Finset.univ : Finset (Fin n)) := by
      intro j1 _ j2 _ heq; exact (genQMode_inj heq).1
    rw [Finset.sum_image hinj]
    simp_rw [hk_cast, rawE, modeLinForm_genClkMode, modeLinForm_genQMode]
    have hq_sum : ∑ j : Fin n, ((M : ℤ) + ∑ i : Fin (numIndepVars n L), unitVec (qVar j (C.genOf r j)) i * (a i : ℤ)) =
        (n : ℤ) * (M : ℤ) + ∑ j : Fin n, (a (qVar j (C.genOf r j)) : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (qVar j (C.genOf r j))]
      · unfold unitVec; simp
      · intro i _ hi; unfold unitVec; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hclk_sum : ∑ i : Fin (numIndepVars n L), clkLinForm C r i * (a i : ℤ) =
        - ∑ j : Fin n, (a (qVar j (C.genOf r j)) : ℤ) := by
      unfold clkLinForm
      simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (qVar j (C.genOf r j))]
      · unfold unitVec; simp
      · intro i _ hi; unfold unitVec; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hq_sum, hclk_sum]; push_cast; ring
  · intro p1 q1 p2 q2
    have hdiff : ((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) =
        ∑ i : Fin (numIndepVars n L),
          ((modeLinForm C p1 i - modeLinForm C q1 i) +
           (modeLinForm C p2 i - modeLinForm C q2 i)) * (a i : ℤ) := by
      simp_rw [hk_cast, rawE]
      have : ∀ x y z w : ℤ, ((M : ℤ) + x - ((M : ℤ) + y)) + ((M : ℤ) + z - ((M : ℤ) + w)) =
          (x - y) + (z - w) := by intros; ring
      rw [this, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    constructor
    · intro h0
      by_contra hne
      let c : Fin (numIndepVars n L) → ℤ := fun i =>
        (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i)
      have hc_ne : c ≠ 0 := by intro h; apply hne; intro i; exact congrFun h i
      have hc_mem : c ∈ F := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_union_left _ ?_, hc_ne⟩
        rw [Finset.mem_image]
        exact ⟨(p1, q1, p2, q2), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩, rfl⟩
      exact ha_nonres c hc_mem h0
    · intro h0; refine Finset.sum_eq_zero fun i _ => ?_; rw [h0 i, zero_mul]
  · intro p1 q1 p2 q2 p3 q3
    have hdiff : ((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) =
        ∑ i : Fin (numIndepVars n L),
          ((modeLinForm C p1 i - modeLinForm C q1 i) +
           ((modeLinForm C p2 i - modeLinForm C q2 i) +
            (modeLinForm C p3 i - modeLinForm C q3 i))) * (a i : ℤ) := by
      simp_rw [hk_cast, rawE]
      have : ∀ x1 y1 x2 y2 x3 y3 : ℤ,
          ((M : ℤ) + x1 - ((M : ℤ) + y1)) + (((M : ℤ) + x2 - ((M : ℤ) + y2)) + ((M : ℤ) + x3 - ((M : ℤ) + y3))) =
          (x1 - y1) + ((x2 - y2) + (x3 - y3)) := by intros; ring
      rw [this, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    constructor
    · intro h0
      by_contra hne
      let c : Fin (numIndepVars n L) → ℤ := fun i =>
        (modeLinForm C p1 i - modeLinForm C q1 i) +
        ((modeLinForm C p2 i - modeLinForm C q2 i) + (modeLinForm C p3 i - modeLinForm C q3 i))
      have hc_ne : c ≠ 0 := by intro h; apply hne; intro i; exact congrFun h i
      have hc_mem : c ∈ F := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_union_right _ ?_, hc_ne⟩
        rw [Finset.mem_image]
        exact ⟨(p1, q1, p2, q2, p3, q3),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩⟩⟩, rfl⟩
      exact ha_nonres c hc_mem h0
    · intro h0; refine Finset.sum_eq_zero fun i _ => ?_; rw [h0 i, zero_mul]

/-! ## Part 7A: Disjoint 10-Channel Star-Graph Realization & Circuit-Encoded Overlaps -/

/-- **10-Channel Disjoint Star-Graph Realization Theorem**:
    Given `N` dressed energies `ε : Fin N → ℝ`, a channel partition `chan : Fin N → Fin 10`,
    and 10 unit overlap vectors `η : Fin 10 → Fin N → ℝ` supported strictly on their respective
    channels (`chan p ≠ α → η α p = 0`), there exists a Hermitian `N × N` single-particle
    Hamiltonian `h_quad` and a unitary eigenbasis `W` (`Wᴴ * W = 1`, `W * diag(ε) * Wᴴ = h_quad`)
    such that:
    1. The 10 impurity rows `W (impIdx α)` equal `(η α : ℂ)` (for an explicit injection `impIdx : Fin 10 → Fin N`),
    2. **Zero bath–bath couplings**: for any two distinct bath modes `i ≠ j` not in the range of `impIdx`,
       `h_quad i j = 0`, and even the 10 impurity modes have zero inter-impurity couplings `h_quad (impIdx α) (impIdx β) = 0`
       for `α ≠ β`. -/
theorem exists_disjoint_star_graph_channels {N : ℕ}
    (ε : Fin N → ℝ) (chan : Fin N → Fin 10)
    (η : Fin 10 → Fin N → ℝ)
    (hsupp : ∀ α p, chan p ≠ α → η α p = 0)
    (hunit : ∀ α, ∑ p : Fin N, (η α p) ^ 2 = 1)
    (hnonempty : ∀ α, ∃ p : Fin N, chan p = α) :
    ∃ (impIdx : Fin 10 → Fin N) (W : Matrix (Fin N) (Fin N) ℂ) (h_quad : Matrix (Fin N) (Fin N) ℂ),
      Function.Injective impIdx ∧
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      h_quad = W * Matrix.diagonal (fun p => (ε p : ℂ)) * Wᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W (impIdx α) p = (η α p : ℂ)) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β, j ≠ impIdx β) → h_quad i j = 0) ∧
      (∀ α β : Fin 10, α ≠ β → h_quad (impIdx α) (impIdx β) = 0) := by
  let S : Fin 10 → Finset (Fin N) := fun α => Finset.univ.filter fun p => chan p = α
  have hS_pos : ∀ α, 0 < (S α).card := fun α => by
    obtain ⟨p, hp⟩ := hnonempty α
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let m : Fin 10 → ℕ := fun α => (S α).card - 1
  have hm_eq : ∀ α, m α + 1 = (S α).card := fun α => Nat.sub_add_cancel (hS_pos α)
  have hbij : ∀ α, Nonempty (Fin (m α + 1) ≃ {p : Fin N // p ∈ S α}) := fun α =>
    ⟨(Fintype.equivFinOfCardEq (by simp [hm_eq α])).symm⟩
  let e : ∀ α : Fin 10, Fin (m α + 1) ≃ {p : Fin N // p ∈ S α} := fun α => Classical.choice (hbij α)
  have he_chan : ∀ α (k : Fin (m α + 1)), chan (e α k).1 = α := fun α k =>
    (Finset.mem_filter.mp (e α k).2).2
  have hchan_star : ∀ α : Fin 10,
      ∃ (Wα : Matrix (Fin (m α + 1)) (Fin (m α + 1)) ℂ) (hα : Matrix (Fin (m α + 1)) (Fin (m α + 1)) ℂ),
        Wα * Wαᴴ = 1 ∧ Wαᴴ * Wα = 1 ∧
        hα = Wα * Matrix.diagonal (fun k => (ε (e α k).1 : ℂ)) * Wαᴴ ∧
        (∀ k, Wα 0 k = (η α (e α k).1 : ℂ)) ∧
        (∀ i j : Fin (m α), i ≠ j → hα i.succ j.succ = 0) := by
    intro α
    have hunitα : ∑ k : Fin (m α + 1), (η α (e α k).1) ^ 2 = 1 := by
      have h1 : ∑ k : Fin (m α + 1), (η α (e α k).1) ^ 2 = ∑ p : {p : Fin N // p ∈ S α}, (η α p.1) ^ 2 :=
        Equiv.sum_comp (e α) (fun p : {p : Fin N // p ∈ S α} => (η α p.1) ^ 2)
      have h2 : ∑ p : {p : Fin N // p ∈ S α}, (η α p.1) ^ 2 = ∑ p ∈ S α, (η α p) ^ 2 :=
        Finset.sum_coe_sort (S α) (fun p => (η α p) ^ 2)
      rw [h1, h2, ← hunit α]
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      have hne : chan p ≠ α := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
      simp [hsupp α p hne]
    obtain ⟨Wα, hα, hW2, hW1, _, hdiag, hrow0, hbath0⟩ :=
      exists_star_graph_channel (fun k => ε (e α k).1) (fun k => η α (e α k).1) hunitα
    exact ⟨Wα, hα, hW2, hW1, hdiag, hrow0, hbath0⟩
  choose Wα hα hW2 hW1 hdiag hrow0 hbath0 using hchan_star
  let W : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j =>
    ∑ α : Fin 10,
      if hi : i ∈ S α then
        if hj : j ∈ S α then Wα α ((e α).symm ⟨i, hi⟩) ((e α).symm ⟨j, hj⟩) else 0
      else 0
  have hW_block : ∀ α (k1 k2 : Fin (m α + 1)), W (e α k1).1 (e α k2).1 = Wα α k1 k2 := by
    intro α k1 k2
    dsimp only [W, Matrix.of_apply]
    rw [Finset.sum_eq_single α]
    · rw [dif_pos (e α k1).2, dif_pos (e α k2).2]; simp
    · intro β _ hβα
      have hnot : (e α k1).1 ∉ S β := by
        intro h; exact hβα ((Finset.mem_filter.mp h).2.symm.trans (he_chan α k1))
      rw [dif_neg hnot]
    · intro h; exact absurd (Finset.mem_univ α) h
  have hW_off : ∀ i j : Fin N, chan i ≠ chan j → W i j = 0 := by
    intro i j hne
    dsimp only [W, Matrix.of_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hi : i ∈ S α
    · rw [dif_pos hi]
      have hj : j ∉ S α := fun h => hne ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp h).2.symm)
      rw [dif_neg hj]
    · rw [dif_neg hi]
  have hsum_split : ∀ (α : Fin 10) (f : Fin N → ℂ),
      (∀ p, chan p ≠ α → f p = 0) →
      ∑ p : Fin N, f p = ∑ k : Fin (m α + 1), f (e α k).1 := by
    intro α f hf
    have h1 : ∑ p : Fin N, f p = ∑ p ∈ S α, f p := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hf p (fun h =>
        hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩))
    rw [h1, ← Finset.sum_coe_sort (S α) f, ← Equiv.sum_comp (e α) (fun p : {p : Fin N // p ∈ S α} => f p.1)]
  have hWHW : Wᴴ * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    by_cases hch : chan i = chan j
    · let α := chan i
      have hiS : i ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hjS : j ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hch.symm⟩
      let ki := (e α).symm ⟨i, hiS⟩
      let kj := (e α).symm ⟨j, hjS⟩
      have hi_eq : i = (e α ki).1 := by simp [ki]
      have hj_eq : j = (e α kj).1 := by simp [kj]
      rw [hsum_split α _ (fun p hp => by rw [hW_off p i hp, star_zero, zero_mul])]
      have hterm : ∀ k : Fin (m α + 1), star (W (e α k).1 i) * W (e α k).1 j =
          star (Wα α k ki) * Wα α k kj := fun k => by rw [hi_eq, hj_eq, hW_block, hW_block]
      simp_rw [hterm]
      have hmul : ∑ k : Fin (m α + 1), star (Wα α k ki) * Wα α k kj = ((Wα α)ᴴ * Wα α) ki kj := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hmul, hW1 α, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [ki, kj]
      · have hne : ki ≠ kj := fun h => hij (by rw [hi_eq, hj_eq, h])
        simp [hij, hne]
    · have hij : i ≠ j := fun h => hch (congrArg chan h)
      rw [if_neg hij]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hpi : chan p = chan i
      · rw [hW_off p j (by rw [hpi]; exact hch), mul_zero]
      · rw [hW_off p i hpi, star_zero, zero_mul]
  have hWWH : W * Wᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    by_cases hch : chan i = chan j
    · let α := chan i
      have hiS : i ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hjS : j ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hch.symm⟩
      let ki := (e α).symm ⟨i, hiS⟩
      let kj := (e α).symm ⟨j, hjS⟩
      have hi_eq : i = (e α ki).1 := by simp [ki]
      have hj_eq : j = (e α kj).1 := by simp [kj]
      rw [hsum_split α _ (fun p hp => by rw [hW_off i p (Ne.symm hp), zero_mul])]
      have hterm : ∀ k : Fin (m α + 1), W i (e α k).1 * star (W j (e α k).1) =
          Wα α ki k * star (Wα α kj k) := fun k => by rw [hi_eq, hj_eq, hW_block, hW_block]
      simp_rw [hterm]
      have hmul : ∑ k : Fin (m α + 1), Wα α ki k * star (Wα α kj k) = (Wα α * (Wα α)ᴴ) ki kj := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hmul, hW2 α, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [ki, kj]
      · have hne : ki ≠ kj := fun h => hij (by rw [hi_eq, hj_eq, h])
        simp [hij, hne]
    · have hij : i ≠ j := fun h => hch (congrArg chan h)
      rw [if_neg hij]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hpi : chan i = chan p
      · rw [hW_off j p (by rw [← hpi]; exact Ne.symm hch), star_zero, mul_zero]
      · rw [hW_off i p hpi, zero_mul]
  let h_quad : Matrix (Fin N) (Fin N) ℂ := W * Matrix.diagonal (fun p => (ε p : ℂ)) * Wᴴ
  have hh_herm : h_quad.IsHermitian := by
    show h_quadᴴ = h_quad
    dsimp only [h_quad]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hdiag_star : Matrix.diagonal (star fun p => (ε p : ℂ)) = Matrix.diagonal (fun p => (ε p : ℂ)) := by
      ext i j; simp [Matrix.diagonal_apply]
    rw [hdiag_star]
  have hh_block : ∀ α (k1 k2 : Fin (m α + 1)), h_quad (e α k1).1 (e α k2).1 = hα α k1 k2 := by
    intro α k1 k2
    dsimp only [h_quad]
    rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [hsum_split α _ (fun p hp => by
      rw [hW_off (e α k1).1 p (by rw [he_chan]; exact Ne.symm hp), zero_mul, zero_mul])]
    have hterm : ∀ k : Fin (m α + 1), W (e α k1).1 (e α k).1 * (ε (e α k).1 : ℂ) * star (W (e α k2).1 (e α k).1) =
        Wα α k1 k * (ε (e α k).1 : ℂ) * star (Wα α k2 k) := fun k => by rw [hW_block, hW_block]
    simp_rw [hterm]
    rw [hdiag α, Matrix.mul_apply]; simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have hh_off : ∀ i j : Fin N, chan i ≠ chan j → h_quad i j = 0 := by
    intro i j hch
    dsimp only [h_quad]
    rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hpi : chan i = chan p
    · rw [hW_off j p (by rw [← hpi]; exact Ne.symm hch), star_zero, mul_zero]
    · rw [hW_off i p hpi, zero_mul, zero_mul]
  let impIdx : Fin 10 → Fin N := fun α => (e α 0).1
  have himp_inj : Function.Injective impIdx := fun α β h => by
    have := congrArg chan h; rwa [he_chan, he_chan] at this
  refine ⟨impIdx, W, h_quad, himp_inj, hWHW, hWWH, rfl, hh_herm, ?_, ?_, ?_⟩
  · intro α p
    by_cases hch : chan p = α
    · have hpS : p ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hch⟩
      let kp := (e α).symm ⟨p, hpS⟩
      have hp_eq : p = (e α kp).1 := by simp [kp]
      dsimp only [impIdx]; rw [hp_eq, hW_block, hrow0 α]
    · rw [hW_off (impIdx α) p (by rw [he_chan]; exact Ne.symm hch), hsupp α p hch]; simp
  · intro i j hij hi_bath hj_bath
    by_cases hch : chan i = chan j
    · let α := chan i
      have hiS : i ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hjS : j ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hch.symm⟩
      let ki := (e α).symm ⟨i, hiS⟩
      let kj := (e α).symm ⟨j, hjS⟩
      have hi_eq : i = (e α ki).1 := by simp [ki]
      have hj_eq : j = (e α kj).1 := by simp [kj]
      have hli0 : ki ≠ 0 := by intro h; apply hi_bath α; rw [hi_eq, h]
      have hlj0 : kj ≠ 0 := by intro h; apply hj_bath α; rw [hj_eq, h]
      obtain ⟨ki', hki⟩ := Fin.eq_succ_of_ne_zero hli0
      obtain ⟨kj', hkj⟩ := Fin.eq_succ_of_ne_zero hlj0
      have hne_k : ki' ≠ kj' := fun h => hij (by rw [hi_eq, hj_eq, hki, hkj, h])
      rw [hi_eq, hj_eq, hki, hkj, hh_block, hbath0 α ki' kj' hne_k]
    · exact hh_off i j hch
  · intro α β hαβ
    exact hh_off (impIdx α) (impIdx β) (by rw [he_chan, he_chan]; exact hαβ)

/-- Uniform qubit overlap amplitude `qubitEta n L = 1 / √(8 * n * (L + 1) + 4) > 0`. -/
noncomputable def qubitEta (n L : ℕ) : ℝ :=
  1 / Real.sqrt ((8 * n * (L + 1) + 4 : ℕ) : ℝ)

lemma qubitEta_pos (n L : ℕ) : 0 < qubitEta n L := by
  unfold qubitEta; positivity

/-- Effective qubit overlap factor `stepAlpha η g` contributed by gate `g` (`η^2` for 1-qubit gates,
    `η^4` for 2-qubit `CZ`). -/
noncomputable def stepAlpha {n : ℕ} (η : ℝ) (g : BankedGate n) : ℝ :=
  match g with
  | .CZ _ _ _ => η ^ 4
  | _ => η ^ 2

lemma stepAlpha_pos {n : ℕ} {η : ℝ} (hη : 0 < η) (g : BankedGate n) : 0 < stepAlpha η g := by
  cases g <;> simp [stepAlpha] <;> positivity

/-- Unnormalized clock overlaps `clkEtaRaw C r` defined recursively so that every step `r → r+1`
    produces the exact Krawtchouk hopping amplitude `√((r+1)*(L-r))`. -/
noncomputable def clkEtaRaw {n L : ℕ} (C : ValidBankedCircuit n L) : Fin (L + 1) → ℝ :=
  fun r => Nat.rec (1 : ℝ)
    (fun m prev =>
      if hm : m < L then
        Real.sqrt (((m + 1 : ℕ) : ℝ) * ((L - m : ℕ) : ℝ)) / (prev * stepAlpha (qubitEta n L) (C.steps ⟨m, hm⟩))
      else 1)
    r.val

lemma clkEtaRaw_pos {n L : ℕ} (C : ValidBankedCircuit n L) (r : Fin (L + 1)) :
    0 < clkEtaRaw C r := by
  rcases r with ⟨v, hv⟩
  induction v with
  | zero => dsimp [clkEtaRaw]; norm_num
  | succ m ih =>
    dsimp [clkEtaRaw]
    have hm : m < L := by omega
    rw [dif_pos hm]
    have hprev : 0 < clkEtaRaw C ⟨m, by omega⟩ := ih (by omega)
    have hnum : 0 < Real.sqrt (((m + 1 : ℕ) : ℝ) * ((L - m : ℕ) : ℝ)) := by
      apply Real.sqrt_pos.mpr; apply mul_pos <;> exact_mod_cast (by omega : 0 < _)
    have hden : 0 < clkEtaRaw C ⟨m, by omega⟩ * stepAlpha (qubitEta n L) (C.steps ⟨m, hm⟩) :=
      mul_pos hprev (stepAlpha_pos (qubitEta_pos n L) _)
    exact div_pos hnum hden

lemma clkEtaRaw_sq_sum_pos {n L : ℕ} (C : ValidBankedCircuit n L) :
    0 < ∑ r : Fin (L + 1), (clkEtaRaw C r) ^ 2 := by
  have h0 : 0 < (clkEtaRaw C 0) ^ 2 := sq_pos_of_pos (clkEtaRaw_pos C 0)
  have hle : (clkEtaRaw C 0) ^ 2 ≤ ∑ r : Fin (L + 1), (clkEtaRaw C r) ^ 2 :=
    Finset.single_le_sum (fun r _ => sq_nonneg (clkEtaRaw C r)) (Finset.mem_univ 0)
  linarith

/-- Normalized clock overlaps `clkEta C r` with `∑ r, (clkEta C r)^2 = 1/4`. -/
noncomputable def clkEta {n L : ℕ} (C : ValidBankedCircuit n L) (r : Fin (L + 1)) : ℝ :=
  clkEtaRaw C r / (2 * Real.sqrt (∑ s : Fin (L + 1), (clkEtaRaw C s) ^ 2))

/-- Effective Krawtchouk coupling scale `effKrawtchoukScale C = 1 / (4 * ∑ s, clkEtaRaw^2) > 0`. -/
noncomputable def effKrawtchoukScale {n L : ℕ} (C : ValidBankedCircuit n L) : ℝ :=
  1 / (4 * ∑ s : Fin (L + 1), (clkEtaRaw C s) ^ 2)

lemma effKrawtchoukScale_pos {n L : ℕ} (C : ValidBankedCircuit n L) :
    0 < effKrawtchoukScale C := by
  unfold effKrawtchoukScale
  have := clkEtaRaw_sq_sum_pos C; positivity

lemma clkEta_step_prod {n L : ℕ} (C : ValidBankedCircuit n L) (r : Fin L) :
    clkEta C r.succ * clkEta C r.castSucc * stepAlpha (qubitEta n L) (C.steps r) =
    effKrawtchoukScale C * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) := by
  have hsum_pos := clkEtaRaw_sq_sum_pos C
  have hraw_pos := clkEtaRaw_pos C r.castSucc
  have halpha_pos := stepAlpha_pos (qubitEta_pos n L) (C.steps r)
  have hrec : clkEtaRaw C r.succ =
      Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) /
        (clkEtaRaw C r.castSucc * stepAlpha (qubitEta n L) (C.steps r)) := by
    dsimp only [clkEtaRaw, Fin.val_succ, Fin.val_castSucc]
    rw [dif_pos r.isLt]
  unfold clkEta effKrawtchoukScale
  have hsq : Real.sqrt (∑ s : Fin (L + 1), (clkEtaRaw C s) ^ 2) ^ 2 =
      ∑ s : Fin (L + 1), (clkEtaRaw C s) ^ 2 := Real.sq_sqrt (le_of_lt hsum_pos)
  have hden_ne : Real.sqrt (∑ s : Fin (L + 1), (clkEtaRaw C s) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hsum_pos)
  rw [hrec]
  have h1 : clkEtaRaw C r.castSucc ≠ 0 := ne_of_gt hraw_pos
  have h2 : stepAlpha (qubitEta n L) (C.steps r) ≠ 0 := ne_of_gt halpha_pos
  field_simp [h1, h2, hden_ne]
  rw [hsq]; ring

/-- Channel assignment `modeChan C p : Fin 10` partitioning all `fixedImpurityModes n L` modes
    into 10 strictly disjoint star-graph channels. -/
def modeChan {n L : ℕ} (C : ValidBankedCircuit n L) (p : Fin (fixedImpurityModes n L)) : Fin 10 :=
  if h1 : p.val < 2 * n * (L + 1) then
    let qIdx := (p.val / 2) / (L + 1)
    let mIdx := (p.val / 2) % (L + 1)
    let rail := p.val % 2 == 1
    if hq : qIdx < n then
      bankOrb (C.genBank ⟨qIdx, hq⟩ ⟨mIdx, Nat.mod_lt _ (Nat.succ_pos L)⟩) rail
    else 0
  else if h2 : p.val < 2 * n * (L + 1) + (L + 1) then
    if (p.val - 2 * n * (L + 1)) % 2 == 0 then 4 else 5
  else
    ⟨p.val - (2 * n * (L + 1) + (L + 1)), by
      have hp : p.val < 2 * n * (L + 1) + (L + 1) + 10 := p.isLt; omega⟩

lemma modeChan_genQMode {n L : ℕ} (C : ValidBankedCircuit n L)
    (j : Fin n) (m : Fin (L + 1)) (rail : Bool) :
    modeChan C (genQMode j m rail) = bankOrb (C.genBank j m) rail := by
  have hlt := genQMode_lt j m rail
  unfold modeChan; rw [dif_pos hlt]
  have hdiv2 : (genQMode j m rail).val / 2 = j.val * (L + 1) + m.val := by
    simp only [genQMode]; cases rail <;> simp <;> omega
  have hq : ((genQMode j m rail).val / 2) / (L + 1) = j.val := by
    rw [hdiv2, mul_comm j.val (L + 1), Nat.mul_add_div (Nat.succ_pos L), Nat.div_eq_of_lt m.isLt, add_zero]
  have hm : ((genQMode j m rail).val / 2) % (L + 1) = m.val := by
    rw [hdiv2, mul_comm j.val (L + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
  have hr : ((genQMode j m rail).val % 2 == 1) = rail := by
    simp only [genQMode]; cases rail <;> simp <;> omega
  have hqn : ((genQMode j m rail).val / 2) / (L + 1) < n := by rw [hq]; exact j.isLt
  rw [dif_pos hqn]
  have hj_eq : (⟨((genQMode j m rail).val / 2) / (L + 1), hqn⟩ : Fin n) = j := Fin.ext hq
  have hm_eq : (⟨((genQMode j m rail).val / 2) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ : Fin (L + 1)) = m :=
    Fin.ext hm
  rw [hj_eq, hm_eq, hr]

lemma modeChan_genClkMode {n L : ℕ} (C : ValidBankedCircuit n L) (r : Fin (L + 1)) :
    modeChan C (genClkMode r) = if r.val % 2 == 0 then 4 else 5 := by
  unfold modeChan
  have hge : ¬ (genClkMode (n := n) (L := L) r).val < 2 * n * (L + 1) := by
    dsimp only [genClkMode]; omega
  have hlt : (genClkMode (n := n) (L := L) r).val < 2 * n * (L + 1) + (L + 1) := by
    dsimp only [genClkMode]; omega
  rw [dif_neg hge, dif_pos hlt]
  have : (genClkMode (n := n) (L := L) r).val - 2 * n * (L + 1) = r.val := by
    dsimp only [genClkMode]; omega
  rw [this]

lemma modeChan_genLocMode {n L : ℕ} (C : ValidBankedCircuit n L) (α : Fin 10) :
    modeChan C (genLocMode α) = α := by
  unfold modeChan
  have hge1 : ¬ (genLocMode (n := n) (L := L) α).val < 2 * n * (L + 1) := by
    dsimp only [genLocMode]; omega
  have hge2 : ¬ (genLocMode (n := n) (L := L) α).val < 2 * n * (L + 1) + (L + 1) := by
    dsimp only [genLocMode]; omega
  rw [dif_neg hge1, dif_neg hge2]
  apply Fin.ext; dsimp only [genLocMode]; omega

/-- Bath overlap component `bathEta C α p` on all non-localized modes. -/
noncomputable def bathEta {n L : ℕ} (C : ValidBankedCircuit n L) (α : Fin 10)
    (p : Fin (fixedImpurityModes n L)) : ℝ :=
  if modeChan C p = α then
    if p.val < 2 * n * (L + 1) then qubitEta n L
    else if h2 : p.val < 2 * n * (L + 1) + (L + 1) then
      clkEta C ⟨p.val - 2 * n * (L + 1), by omega⟩
    else 0
  else 0

lemma bathEta_sq_sum_le_quarter {n L : ℕ} (C : ValidBankedCircuit n L) (α : Fin 10) :
    ∑ p : Fin (fixedImpurityModes n L), (bathEta C α p) ^ 2 ≤ 1 / 4 := by
  by_cases hclk : α = 4 ∨ α = 5
  · -- Clock channel: only clock modes contribute, and ∑_r clkEta^2 = 1/4
    have hq_zero : ∀ p : Fin (fixedImpurityModes n L),
        p.val < 2 * n * (L + 1) → bathEta C α p = 0 := by
      intro p hp
      unfold bathEta
      have hne : modeChan C p ≠ α := by
        unfold modeChan; rw [dif_pos hp]
        by_cases hq : (p.val / 2) / (L + 1) < n
        · rw [dif_pos hq]; cases C.genBank ⟨(p.val / 2) / (L + 1), hq⟩ ⟨(p.val / 2) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ <;> cases (p.val % 2 == 1) <;> rcases hclk with rfl | rfl <;> decide
        · rw [dif_neg hq]; rcases hclk with rfl | rfl <;> decide
      simp [hne]
    have hle_clk : ∑ p : Fin (fixedImpurityModes n L), (bathEta C α p) ^ 2 ≤
        ∑ r : Fin (L + 1), (clkEta C r) ^ 2 := by
      calc ∑ p : Fin (fixedImpurityModes n L), (bathEta C α p) ^ 2
          = ∑ p ∈ Finset.univ.image (genClkMode (n := n) (L := L)), (bathEta C α p) ^ 2 := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
            by_cases h1 : p.val < 2 * n * (L + 1)
            · simp [hq_zero p h1]
            · by_cases h2 : p.val < 2 * n * (L + 1) + (L + 1)
              · exfalso; apply hp; rw [Finset.mem_image]
                refine ⟨⟨p.val - 2 * n * (L + 1), by omega⟩, Finset.mem_univ _, ?_⟩
                apply Fin.ext; dsimp only [genClkMode]; omega
              · unfold bathEta; simp [h1, h2]
        _ = ∑ r : Fin (L + 1), (bathEta C α (genClkMode r)) ^ 2 := by
            refine Finset.sum_image fun r1 _ r2 _ heq => ?_
            apply Fin.ext; have := congrArg Fin.val heq; dsimp only [genClkMode] at this; omega
        _ ≤ ∑ r : Fin (L + 1), (clkEta C r) ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            unfold bathEta
            have hge : ¬ (genClkMode (n := n) (L := L) r).val < 2 * n * (L + 1) := by
              dsimp only [genClkMode]; omega
            have hlt : (genClkMode (n := n) (L := L) r).val < 2 * n * (L + 1) + (L + 1) := by
              dsimp only [genClkMode]; omega
            by_cases hch : modeChan C (genClkMode r) = α
            · rw [if_pos hch, if_neg hge, dif_pos hlt]
              have hr_eq : (⟨(genClkMode (n := n) (L := L) r).val - 2 * n * (L + 1), by omega⟩ : Fin (L + 1)) = r := by
                apply Fin.ext; dsimp only [genClkMode]; omega
              rw [hr_eq]
            · rw [if_neg hch]; rw [zero_pow two_ne_zero]; exact sq_nonneg _
    have hclk_sum : ∑ r : Fin (L + 1), (clkEta C r) ^ 2 = 1 / 4 := by
      unfold clkEta
      have hpos := clkEtaRaw_sq_sum_pos C
      simp_rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hpos), ← Finset.sum_div]
      have hne : ∑ s : Fin (L + 1), (clkEtaRaw C s) ^ 2 ≠ 0 := ne_of_gt hpos
      field_simp [hne]; norm_num
    linarith
  · -- Qubit channel: at most 2*n*(L+1) modes contribute (qubitEta n L)^2 ≤ 1/4
    have hle_q : ∑ p : Fin (fixedImpurityModes n L), (bathEta C α p) ^ 2 ≤
        ∑ p : Fin (fixedImpurityModes n L), if p.val < 2 * n * (L + 1) then (qubitEta n L) ^ 2 else 0 := by
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases h1 : p.val < 2 * n * (L + 1)
      · rw [if_pos h1]; unfold bathEta; split_ifs <;> simp [sq_nonneg]
      · rw [if_neg h1]; unfold bathEta
        by_cases h2 : p.val < 2 * n * (L + 1) + (L + 1)
        · have hne : modeChan C p ≠ α := by
            unfold modeChan; rw [dif_neg h1, dif_pos h2]
            split_ifs <;> intro h <;> exact hclk (by simp [h.symm])
          simp [hne]
        · simp [h1, h2]
    have hcard : (Finset.univ.filter fun p : Fin (fixedImpurityModes n L) => p.val < 2 * n * (L + 1)).card ≤
        2 * n * (L + 1) := by
      let f : Fin (2 * n * (L + 1)) → Fin (fixedImpurityModes n L) := fun k =>
        ⟨k.val, by unfold fixedImpurityModes; omega⟩
      have hsub : (Finset.univ.filter fun p : Fin (fixedImpurityModes n L) => p.val < 2 * n * (L + 1)) ⊆
          Finset.univ.image f := by
        intro p hp; rw [Finset.mem_image]
        exact ⟨⟨p.val, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      calc _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (2 * n * (L + 1)))).card := Finset.card_image_le
        _ = 2 * n * (L + 1) := by simp
    have hsum_eq : (∑ p : Fin (fixedImpurityModes n L), if p.val < 2 * n * (L + 1) then (qubitEta n L) ^ 2 else 0) =
        ((Finset.univ.filter fun p : Fin (fixedImpurityModes n L) => p.val < 2 * n * (L + 1)).card : ℝ) *
          (qubitEta n L) ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq] at hle_q
    have hq_sq : (qubitEta n L) ^ 2 = 1 / ((8 * n * (L + 1) + 4 : ℕ) : ℝ) := by
      unfold qubitEta; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hcardR : ((Finset.univ.filter fun p : Fin (fixedImpurityModes n L) => p.val < 2 * n * (L + 1)).card : ℝ) ≤
        ((2 * n * (L + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    have hden_pos : (0 : ℝ) < ((8 * n * (L + 1) + 4 : ℕ) : ℝ) := by positivity
    calc ∑ p, (bathEta C α p) ^ 2
        ≤ ((2 * n * (L + 1) : ℕ) : ℝ) * (qubitEta n L) ^ 2 := by
          nlinarith [sq_nonneg (qubitEta n L)]
      _ = ((2 * n * (L + 1) : ℕ) : ℝ) / ((8 * n * (L + 1) + 4 : ℕ) : ℝ) := by
          rw [hq_sq]; ring
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
          push_cast; linarith

/-- Complete unit overlap vectors `circuitEta C : Fin 10 → Fin (fixedImpurityModes n L) → ℝ`,
    combining `bathEta C α` with the normalizing weight `√(1 - ∑ bathEta^2)` on `genLocMode α`. -/
noncomputable def circuitEta {n L : ℕ} (C : ValidBankedCircuit n L) (α : Fin 10)
    (p : Fin (fixedImpurityModes n L)) : ℝ :=
  if p = genLocMode α then
    Real.sqrt (1 - ∑ q : Fin (fixedImpurityModes n L), (bathEta C α q) ^ 2)
  else
    bathEta C α p

noncomputable def circuitEtaC {n L : ℕ} (C : ValidBankedCircuit n L) (α : Fin 10)
    (p : Fin (fixedImpurityModes n L)) : ℂ :=
  (circuitEta C α p : ℂ)

lemma circuitEta_supp {n L : ℕ} (C : ValidBankedCircuit n L) (α : Fin 10)
    (p : Fin (fixedImpurityModes n L)) (h : modeChan C p ≠ α) :
    circuitEta C α p = 0 := by
  unfold circuitEta
  have hne : p ≠ genLocMode α := fun heq => h (by rw [heq, modeChan_genLocMode])
  rw [if_neg hne]; unfold bathEta; rw [if_neg h]

lemma circuitEta_unit {n L : ℕ} (C : ValidBankedCircuit n L) (α : Fin 10) :
    ∑ p : Fin (fixedImpurityModes n L), (circuitEta C α p) ^ 2 = 1 := by
  have hle := bathEta_sq_sum_le_quarter C α
  have hloc0 : bathEta C α (genLocMode α) = 0 := by
    unfold bathEta
    have h1 : ¬ (genLocMode (n := n) (L := L) α).val < 2 * n * (L + 1) := by
      dsimp only [genLocMode]; omega
    have h2 : ¬ (genLocMode (n := n) (L := L) α).val < 2 * n * (L + 1) + (L + 1) := by
      dsimp only [genLocMode]; omega
    simp [h1, h2]
  have hsplit : ∑ p : Fin (fixedImpurityModes n L), (circuitEta C α p) ^ 2 =
      (circuitEta C α (genLocMode α)) ^ 2 +
      ∑ p ∈ Finset.univ.erase (genLocMode α), (bathEta C α p) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (genLocMode α))]
    congr 1; refine Finset.sum_congr rfl fun p hp => ?_
    unfold circuitEta; rw [if_neg (Finset.ne_of_mem_erase hp)]
  rw [hsplit]
  have hrest : ∑ p ∈ Finset.univ.erase (genLocMode α), (bathEta C α p) ^ 2 =
      ∑ p : Fin (fixedImpurityModes n L), (bathEta C α p) ^ 2 := by
    have := Finset.add_sum_erase Finset.univ (fun p => (bathEta C α p) ^ 2) (Finset.mem_univ (genLocMode α))
    rw [hloc0, zero_pow two_ne_zero, zero_add] at this; exact this
  rw [hrest]; unfold circuitEta; rw [if_pos rfl, Real.sq_sqrt (by linarith)]; ring

lemma circuitEta_genQMode {n L : ℕ} (C : ValidBankedCircuit n L) (α : Fin 10)
    (j : Fin n) (m : Fin (L + 1)) (rail : Bool) :
    circuitEta C α (genQMode j m rail) =
    if bankOrb (C.genBank j m) rail = α then qubitEta n L else 0 := by
  have hne : genQMode j m rail ≠ genLocMode α := by
    intro h; have h1 := congrArg Fin.val h; have h2 := genQMode_lt j m rail
    simp only [genLocMode] at h1; omega
  unfold circuitEta; rw [if_neg hne]; unfold bathEta
  rw [modeChan_genQMode, if_pos (genQMode_lt j m rail)]

lemma circuitEta_genClkMode {n L : ℕ} (C : ValidBankedCircuit n L) (α : Fin 10)
    (r : Fin (L + 1)) :
    circuitEta C α (genClkMode r) =
    if (if r.val % 2 == 0 then (4 : Fin 10) else 5) = α then clkEta C r else 0 := by
  have hne : genClkMode (n := n) (L := L) r ≠ genLocMode α := by
    intro h; have := congrArg Fin.val h; dsimp only [genClkMode, genLocMode] at this; omega
  unfold circuitEta; rw [if_neg hne]; unfold bathEta
  rw [modeChan_genClkMode]
  have hge : ¬ (genClkMode (n := n) (L := L) r).val < 2 * n * (L + 1) := by
    dsimp only [genClkMode]; omega
  have hlt : (genClkMode (n := n) (L := L) r).val < 2 * n * (L + 1) + (L + 1) := by
    dsimp only [genClkMode]; omega
  by_cases h : (if r.val % 2 == 0 then (4 : Fin 10) else 5) = α
  · rw [if_pos h, if_neg hge, dif_pos hlt, if_pos h]
    congr 1; apply Fin.ext; dsimp only [genClkMode]; omega
  · rw [if_neg h, if_neg h]

/-! ## Part 7B: Jordan–Wigner Hopping Sign & 2-Body Resonant Uniqueness -/

lemma jwHop_mulVec_of_false {N : ℕ} (p q : Fin N) (b : Fin N → Bool) (hbq : b q = false) :
    ((jwAnnihilate p)ᴴ * jwAnnihilate q) *ᵥ (fockBasisVec b).ofLp = 0 := by
  rw [← Matrix.mulVec_mulVec]
  have h0 : jwAnnihilate q *ᵥ (fockBasisVec b).ofLp = 0 := by
    ext a
    simp only [Matrix.mulVec, dotProduct, jwAnnihilate, Matrix.of_apply, fockBasisVec,
      WithLp.ofLp_toLp, Pi.zero_apply]
    rw [Finset.sum_eq_single b]
    · simp [hbq]
    · intro c _ hcb; simp [hcb]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [h0, Matrix.mulVec_zero]

lemma jwHop_mulVec_zero_sign {N : ℕ} (p q : Fin N) (b : Fin N → Bool)
    (hbq : b q = true) (hbp : p ≠ q → b p = false)
    (hbetween : ∀ k : Fin N, (p < k ∧ k < q) ∨ (q < k ∧ k < p) → b k = false) :
    ((jwAnnihilate p)ᴴ * jwAnnihilate q) *ᵥ (fockBasisVec b).ofLp =
    (fockBasisVec (Function.update (Function.update b q false) p true)).ofLp := by
  let b' := Function.update b q false
  let a_star := Function.update b' p true
  have hsign_eq : jwSign p b' = jwSign q b := by
    unfold jwSign
    congr 1
    have hset : (Finset.univ.filter fun k : Fin N => k < p ∧ b' k = true) =
        (Finset.univ.filter fun k : Fin N => k < q ∧ b k = true) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hkq : k = q
      · subst hkq; simp [b', Function.update_self]
      · rw [show b' k = b k from Function.update_of_ne hkq _ _]
        constructor
        · rintro ⟨hkp, hbk⟩
          refine ⟨?_, hbk⟩
          by_contra hge
          have hqk : q < k := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hkq)
          have := hbetween k (Or.inr ⟨hqk, hkp⟩); rw [this] at hbk; cases hbk
        · rintro ⟨hkq', hbk⟩
          refine ⟨?_, hbk⟩
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hpk
          · have hpq : p ≠ q := ne_of_lt hkq'
            have := hbp hpq; rw [this] at hbk; cases hbk
          · have := hbetween k (Or.inl ⟨hpk, hkq'⟩); rw [this] at hbk; cases hbk
    rw [hset]
  have h1 : jwAnnihilate q *ᵥ (fockBasisVec b).ofLp = (jwSign q b : ℂ) • (fockBasisVec b').ofLp := by
    ext c
    simp only [Matrix.mulVec, dotProduct, jwAnnihilate, Matrix.of_apply, fockBasisVec,
      WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · simp only [hbq, true_and, ↓reduceIte, mul_one, b']
      by_cases hcb : c = Function.update b q false
      · subst hcb; simp
      · simp [hcb]
    · intro d _ hdb; simp [hdb]
    · intro h; exact absurd (Finset.mem_univ b) h
  have h2 : (jwAnnihilate p)ᴴ *ᵥ (fockBasisVec b').ofLp = (jwSign p b' : ℂ) • (fockBasisVec a_star).ofLp := by
    ext c
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply,
      fockBasisVec, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b']
    · simp only [↓reduceIte, mul_one]
      by_cases hca : c = a_star
      · subst hca
        have hcp : a_star p = true := Function.update_self p true b'
        have hup : b' = Function.update a_star p false := by
          funext k
          by_cases hkp : k = p
          · rw [hkp, Function.update_self]; dsimp only [b']
            by_cases hpq : p = q
            · subst hpq; simp [Function.update_self]
            · rw [Function.update_of_ne hpq]; exact hbp hpq
          · simp [a_star, Function.update_of_ne hkp]
        rw [if_pos ⟨hcp, hup⟩, if_pos rfl, mul_one]
        have hsig_eq : jwSign p a_star = jwSign p b' := by
          unfold jwSign; congr 2; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hkp, hbk⟩; exact ⟨hkp, by dsimp only [a_star] at hbk; rwa [Function.update_of_ne (ne_of_lt hkp)] at hbk⟩
          · rintro ⟨hkp, hbk⟩; exact ⟨hkp, by dsimp only [a_star]; rw [Function.update_of_ne (ne_of_lt hkp)]; exact hbk⟩
        rw [hsig_eq]; unfold jwSign; simp
      · rw [if_neg hca, mul_zero]
        by_cases hcond : c p = true ∧ b' = Function.update c p false
        · exfalso; apply hca; funext k
          by_cases hkp : k = p
          · subst hkp; simp [a_star, hcond.1]
          · have := congrFun hcond.2 k; simp [a_star, Function.update_of_ne hkp] at this ⊢; exact this.symm
        · simp [hcond]
    · intro d _ hdb; simp [hdb]
    · intro h; exact absurd (Finset.mem_univ b') h
  rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h2, smul_smul, hsign_eq]
  have hsq : (jwSign q b : ℂ) * (jwSign q b : ℂ) = 1 := by
    unfold jwSign; push_cast; rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hsq, one_smul]

lemma genOf_step_ne_iff {n L : ℕ} (C : ValidBankedCircuit n L) (r : Fin L) (j : Fin n) :
    C.genOf r.castSucc j ≠ C.genOf r.succ j ↔ (C.steps r).actsOn j = true := by
  have h := C.hgen_step r j
  constructor
  · intro hne
    by_contra hfalse
    have hf : (C.steps r).actsOn j = false := Bool.eq_false_iff.mpr hfalse
    rw [hf] at h; simp at h
    exact hne (Fin.ext h.symm)
  · intro htrue heq
    rw [htrue, heq] at h; simp at h

lemma clkLinForm_step_CZ_support_ge_four {n L : ℕ} (C : ValidBankedCircuit n L)
    (r : Fin L) (q1 q2 : Fin n) (hqne : q1 ≠ q2) (hstep : C.steps r = .CZ q1 q2 hqne) :
    4 ≤ (Finset.univ.filter fun i : Fin (numIndepVars n L) =>
      clkLinForm C r.succ i - clkLinForm C r.castSucc i ≠ 0).card := by
  have h1 : C.genOf r.castSucc q1 ≠ C.genOf r.succ q1 :=
    (genOf_step_ne_iff C r q1).mpr (by rw [hstep]; simp [BankedGate.actsOn])
  have h2 : C.genOf r.castSucc q2 ≠ C.genOf r.succ q2 :=
    (genOf_step_ne_iff C r q2).mpr (by rw [hstep]; simp [BankedGate.actsOn])
  let S : Finset (Fin (numIndepVars n L)) :=
    {qVar q1 (C.genOf r.castSucc q1), qVar q1 (C.genOf r.succ q1),
     qVar q2 (C.genOf r.castSucc q2), qVar q2 (C.genOf r.succ q2)}
  have hne : ∀ (a1 a2 : Fin n) (b1 b2 : Fin (L + 1)),
      (a1 ≠ a2 ∨ b1 ≠ b2) → qVar a1 b1 ≠ qVar a2 b2 := by
    intro a1 a2 b1 b2 h heq
    have hp := @qVar_injective n L (a1, b1) (a2, b2) heq
    rcases h with ha | hb
    · exact ha (Prod.ext_iff.mp hp).1
    · exact hb (Prod.ext_iff.mp hp).2
  have hcard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne _ _ _ _ (Or.inr h2)]
    · simp [hne _ _ _ _ (Or.inl hqne)]
    · simp [hne _ _ _ _ (Or.inr h1), hne _ _ _ _ (Or.inl hqne)]
  have hsub : S ⊆ Finset.univ.filter fun i => clkLinForm C r.succ i - clkLinForm C r.castSucc i ≠ 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rw [clkLinForm_sub_apply_qVar, if_pos rfl, if_neg h1]; norm_num
    · rw [clkLinForm_sub_apply_qVar, if_neg h1.symm, if_pos rfl]; norm_num
    · rw [clkLinForm_sub_apply_qVar, if_pos rfl, if_neg h2]; norm_num
    · rw [clkLinForm_sub_apply_qVar, if_neg h2.symm, if_pos rfl]; norm_num
  calc 4 = S.card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

/-- **2-Body Resonant Uniqueness Theorem**:
    If `r, s` have opposite parity, `p2` is not a clock mode, and the 2-body linear form vanishes,
    then `|s - r| = 1`, `p2 = genQMode j (C.genOf s j) rail_out`, `j` changes generation between
    `r` and `s`, and every `k ≠ j` has `C.genOf r k = C.genOf s k` (so the step is NOT a `CZ`). -/
lemma resonant_2body_unique {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (hpar : r.val % 2 ≠ s.val % 2)
    (j : Fin n) (p2 : Fin (fixedImpurityModes n L))
    (hp2_not_clk : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5)
    (h0 : ∀ i, (clkLinForm C s i - clkLinForm C r i) +
      (modeLinForm C p2 i - unitVec (qVar j (C.genOf r j)) i) = 0) :
    (s.val = r.val + 1 ∨ r.val = s.val + 1) ∧
    (∃ rail_out : Bool, p2 = genQMode j (C.genOf s j) rail_out) ∧
    (C.genOf r j ≠ C.genOf s j) ∧
    (∀ k : Fin n, k ≠ j → C.genOf r k = C.genOf s k) := by
  have hp2_lt : p2.val < 2 * n * (L + 1) := by
    by_contra hge
    by_cases h2 : p2.val < 2 * n * (L + 1) + (L + 1)
    · have hmc : modeChan C p2 = 4 ∨ modeChan C p2 = 5 := by
        unfold modeChan; rw [dif_neg hge, dif_pos h2]
        split_ifs
        · left; rfl
        · right; rfl
      rcases hmc with h4 | h5
      · exact hp2_not_clk.1 h4
      · exact hp2_not_clk.2 h5
    · have hge2 : 2 * n * (L + 1) + (L + 1) ≤ p2.val := Nat.le_of_not_lt h2
      let α : Fin 10 := ⟨p2.val - (2 * n * (L + 1) + (L + 1)), by
        have hp : p2.val < 2 * n * (L + 1) + (L + 1) + 10 := p2.isLt; omega⟩
      have hp_eq : p2 = genLocMode α := by apply Fin.ext; simp only [genLocMode, α]; omega
      have hloc := h0 (locVar α)
      rw [clkLinForm_sub_apply_locVar, hp_eq, modeLinForm_genLocMode] at hloc
      unfold unitVec at hloc; simp [(qVar_ne_locVar _ _ α).symm] at hloc
  have hq : (p2.val / 2) / (L + 1) < n := Nat.div_lt_of_lt_mul (by
    have : p2.val / 2 < n * (L + 1) := Nat.div_lt_of_lt_mul (by linarith); linarith)
  obtain ⟨j2, m2, rail_out, hp2_eq⟩ : ∃ j2 m2 rail_out, p2 = genQMode j2 m2 rail_out := by
    refine ⟨⟨(p2.val / 2) / (L + 1), hq⟩, ⟨(p2.val / 2) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩,
            p2.val % 2 == 1, ?_⟩
    apply Fin.ext; simp only [genQMode]
    have hdiv := Nat.div_add_mod (p2.val / 2) (L + 1)
    have hmul : (p2.val / 2 / (L + 1)) * (L + 1) + p2.val / 2 % (L + 1) = p2.val / 2 := by
      rw [mul_comm]; exact hdiv
    rw [hmul]; have h2 : p2.val % 2 = 0 ∨ p2.val % 2 = 1 := by omega
    rcases h2 with h0' | h1'
    · simp [h0']; omega
    · simp [h1']; omega
  rw [hp2_eq, modeLinForm_genQMode] at h0
  have hadj : s.val = r.val + 1 ∨ r.val = s.val + 1 := by
    by_contra hnot
    have hdist : r.val + 3 ≤ s.val ∨ s.val + 3 ≤ r.val := by
      have h1 : s.val ≠ r.val + 1 := fun h => hnot (Or.inl h)
      have h2 : r.val ≠ s.val + 1 := fun h => hnot (Or.inr h)
      have h3 : r.val % 2 ≠ s.val % 2 := hpar
      clear *- h1 h2 h3; omega
    have h6 := clkLinForm_sub_support_ge_six C r s hdist
    have h4 : 4 ≤ (Finset.univ.filter fun i : Fin (numIndepVars n L) =>
        clkLinForm C s i - clkLinForm C r i ≠ 0).card := by omega
    obtain ⟨i, hi⟩ := add_two_unitVec_ne_zero (u := fun i => clkLinForm C s i - clkLinForm C r i) h4
      (qVar j2 m2) (qVar j (C.genOf r j))
    exact hi (h0 i)
  have h1q : ∀ k : Fin n, C.genOf r k ≠ C.genOf s k → k = j := by
    intro k hk_ch
    by_contra hkj
    have hneq1 : qVar k (C.genOf r k) ≠ qVar j (C.genOf r j) := fun h =>
      hkj (Prod.ext_iff.mp (@qVar_injective n L (k, _) (j, _) h)).1
    have hneq2 : qVar k (C.genOf s k) ≠ qVar j (C.genOf r j) := fun h =>
      hkj (Prod.ext_iff.mp (@qVar_injective n L (k, _) (j, _) h)).1
    have hkr := h0 (qVar k (C.genOf r k))
    have hks := h0 (qVar k (C.genOf s k))
    rw [clkLinForm_sub_apply_qVar, if_pos rfl, if_neg hk_ch] at hkr
    rw [clkLinForm_sub_apply_qVar, if_neg hk_ch.symm, if_pos rfl] at hks
    unfold unitVec at hkr hks
    rw [if_neg hneq1] at hkr; rw [if_neg hneq2] at hks
    have h_eq : qVar k (C.genOf s k) = qVar j2 m2 := by
      by_contra hne; rw [if_neg hne] at hks; norm_num at hks
    have h_ne : qVar k (C.genOf r k) ≠ qVar j2 m2 := by
      rw [← h_eq]; intro h
      exact hk_ch (Prod.ext_iff.mp (@qVar_injective n L (k, _) (k, _) h)).2
    rw [if_neg h_ne] at hkr; norm_num at hkr
  have hj_ch : C.genOf r j ≠ C.genOf s j := by
    rcases hadj with hs | hr
    · let r' : Fin L := ⟨r.val, by omega⟩
      have hr_eq : r = r'.castSucc := Fin.ext rfl
      have hs_eq : s = r'.succ := Fin.ext hs
      rw [hr_eq, hs_eq] at h1q ⊢
      cases hg : C.steps r' with
      | H q =>
        have hq_ch := (genOf_step_ne_iff C r' q).mpr (by rw [hg]; simp [BankedGate.actsOn])
        have hqj := h1q q hq_ch; rwa [← hqj]
      | T q =>
        have hq_ch := (genOf_step_ne_iff C r' q).mpr (by rw [hg]; simp [BankedGate.actsOn])
        have hqj := h1q q hq_ch; rwa [← hqj]
      | Xfer q _ _ =>
        have hq_ch := (genOf_step_ne_iff C r' q).mpr (by rw [hg]; simp [BankedGate.actsOn])
        have hqj := h1q q hq_ch; rwa [← hqj]
      | CZ q1 q2 hqne =>
        have h4 := clkLinForm_step_CZ_support_ge_four C r' q1 q2 hqne hg
        obtain ⟨i, hi⟩ := add_two_unitVec_ne_zero (u := fun i => clkLinForm C r'.succ i - clkLinForm C r'.castSucc i) h4
          (qVar j2 m2) (qVar j (C.genOf r j))
        exfalso; apply hi; rw [← hr_eq, ← hs_eq]; exact h0 i
    · let s' : Fin L := ⟨s.val, by omega⟩
      have hs_eq : s = s'.castSucc := Fin.ext rfl
      have hr_eq : r = s'.succ := Fin.ext hr
      rw [hr_eq, hs_eq] at h1q ⊢
      cases hg : C.steps s' with
      | H q =>
        have hq_ch := ((genOf_step_ne_iff C s' q).mpr (by rw [hg]; simp [BankedGate.actsOn])).symm
        have hqj := h1q q hq_ch; rwa [← hqj]
      | T q =>
        have hq_ch := ((genOf_step_ne_iff C s' q).mpr (by rw [hg]; simp [BankedGate.actsOn])).symm
        have hqj := h1q q hq_ch; rwa [← hqj]
      | Xfer q _ _ =>
        have hq_ch := ((genOf_step_ne_iff C s' q).mpr (by rw [hg]; simp [BankedGate.actsOn])).symm
        have hqj := h1q q hq_ch; rwa [← hqj]
      | CZ q1 q2 hqne =>
        have h4 := clkLinForm_step_CZ_support_ge_four C s' q1 q2 hqne hg
        have h4' : 4 ≤ (Finset.univ.filter fun i : Fin (numIndepVars n L) =>
            clkLinForm C s'.castSucc i - clkLinForm C s'.succ i ≠ 0).card := by
          have heq : (Finset.univ.filter fun i : Fin (numIndepVars n L) =>
              clkLinForm C s'.castSucc i - clkLinForm C s'.succ i ≠ 0) =
              (Finset.univ.filter fun i : Fin (numIndepVars n L) =>
              clkLinForm C s'.succ i - clkLinForm C s'.castSucc i ≠ 0) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor <;> intro h h' <;> apply h <;> linarith
          rwa [heq]
        obtain ⟨i, hi⟩ := add_two_unitVec_ne_zero (u := fun i => clkLinForm C s'.castSucc i - clkLinForm C s'.succ i) h4'
          (qVar j2 m2) (qVar j (C.genOf r j))
        exfalso; apply hi; rw [← hr_eq, ← hs_eq]; exact h0 i
  have hjs : qVar j (C.genOf s j) = qVar j2 m2 := by
    have h1 := h0 (qVar j (C.genOf s j))
    rw [clkLinForm_sub_apply_qVar, if_neg hj_ch.symm, if_pos rfl] at h1
    unfold unitVec at h1
    have hne : qVar j (C.genOf s j) ≠ qVar j (C.genOf r j) := fun h =>
      hj_ch (Prod.ext_iff.mp (@qVar_injective n L (j, _) (j, _) h)).2.symm
    rw [if_neg hne] at h1
    by_contra hne2; rw [if_neg hne2] at h1; norm_num at h1
  have hp_eq := @qVar_injective n L (j, C.genOf s j) (j2, m2) hjs
  have hj2 : j2 = j := (Prod.ext_iff.mp hp_eq).1.symm
  have hm2 : m2 = C.genOf s j := (Prod.ext_iff.mp hp_eq).2.symm
  refine ⟨hadj, ⟨rail_out, by rw [hp2_eq, hj2, hm2]⟩, hj_ch, ?_⟩
  intro k hkj; by_contra hne; exact hkj (h1q k hne)


/-! ## Part 7C: 3-Body Resonant Uniqueness (Forward `A×B → C×D` & Reverse `C×D → A×B`) -/

/-- **Unified 3-Body Resonant Uniqueness Theorem**:
    Covers both `opCZ` (`rev = false`: `A×B → C×D`) and `opCZᴴ` (`rev = true`: `C×D → A×B`). -/
lemma resonant_3body_unique_gen {n L : ℕ} (C : ValidBankedCircuit n L) (rev : Bool)
    (r s : Fin (L + 1)) (hpar : r.val % 2 ≠ s.val % 2)
    (j k : Fin n) (hjk : j ≠ k)
    (hbank_j : C.bankOf r j = if rev then .C else .A)
    (hbank_k : C.bankOf r k = if rev then .D else .B)
    (p2 p3 : Fin (fixedImpurityModes n L))
    (hp2_tgt : modeChan C p2 = (if rev then (0 : Fin 10) else 6) ∨ modeChan C p2 = (if rev then (1 : Fin 10) else 7))
    (hp3_tgt : modeChan C p3 = (if rev then (2 : Fin 10) else 8) ∨ modeChan C p3 = (if rev then (3 : Fin 10) else 9))
    (h0 : ∀ i, (clkLinForm C s i - clkLinForm C r i) +
      ((modeLinForm C p2 i - unitVec (qVar j (C.genOf r j)) i) +
       (modeLinForm C p3 i - unitVec (qVar k (C.genOf r k)) i)) = 0) :
    (s.val = r.val + 1 ∨ r.val = s.val + 1) ∧
    (∃ rail2 : Bool, p2 = genQMode j (C.genOf s j) rail2) ∧
    (∃ rail3 : Bool, p3 = genQMode k (C.genOf s k) rail3) ∧
    (C.genOf r j ≠ C.genOf s j) ∧ (C.genOf r k ≠ C.genOf s k) ∧
    (∀ l : Fin n, l ≠ j → l ≠ k → C.genOf r l = C.genOf s l) := by
  have hp2_not_clk : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5 := by
    cases rev <;> rcases hp2_tgt with h | h <;> rw [h] <;> decide
  have hp3_not_clk : modeChan C p3 ≠ 4 ∧ modeChan C p3 ≠ 5 := by
    cases rev <;> rcases hp3_tgt with h | h <;> rw [h] <;> decide
  have hp23_chan_ne : modeChan C p2 ≠ modeChan C p3 := by
    cases rev <;> rcases hp2_tgt with h2 | h2 <;> rcases hp3_tgt with h3 | h3 <;> rw [h2, h3] <;> decide
  have hnot_loc : ∀ (p q : Fin (fixedImpurityModes n L)),
      (modeChan C p ≠ 4 ∧ modeChan C p ≠ 5) →
      modeChan C p ≠ modeChan C q →
      (∀ i, (clkLinForm C s i - clkLinForm C r i) +
        ((modeLinForm C p i - unitVec (qVar j (C.genOf r j)) i) +
         (modeLinForm C q i - unitVec (qVar k (C.genOf r k)) i)) = 0) →
      p.val < 2 * n * (L + 1) := by
    intro p q hp_nc hpq_c h0'
    by_contra hge
    by_cases h2 : p.val < 2 * n * (L + 1) + (L + 1)
    · have hmc : modeChan C p = 4 ∨ modeChan C p = 5 := by
        unfold modeChan; rw [dif_neg hge, dif_pos h2]; split_ifs
        · left; rfl
        · right; rfl
      rcases hmc with h4 | h5
      · exact hp_nc.1 h4
      · exact hp_nc.2 h5
    · have hge2 : 2 * n * (L + 1) + (L + 1) ≤ p.val := Nat.le_of_not_lt h2
      let α : Fin 10 := ⟨p.val - (2 * n * (L + 1) + (L + 1)), by
        have hp : p.val < 2 * n * (L + 1) + (L + 1) + 10 := p.isLt; omega⟩
      have hp_eq : p = genLocMode α := by apply Fin.ext; simp only [genLocMode, α]; omega
      have hq_loc0 : modeLinForm C q (locVar α) = 0 := by
        by_cases hq1 : q.val < 2 * n * (L + 1)
        · unfold modeLinForm; rw [dif_pos hq1]
          have hq' : (q.val / 2) / (L + 1) < n := Nat.div_lt_of_lt_mul (by
            have : q.val / 2 < n * (L + 1) := Nat.div_lt_of_lt_mul (by linarith); linarith)
          rw [dif_pos hq']; unfold unitVec; simp [(qVar_ne_locVar _ _ α).symm]
        · by_cases hq2 : q.val < 2 * n * (L + 1) + (L + 1)
          · unfold modeLinForm; rw [dif_neg hq1, dif_pos hq2]
            unfold clkLinForm; rw [neg_eq_zero]; refine Finset.sum_eq_zero fun l _ => ?_
            unfold unitVec; simp [(qVar_ne_locVar _ _ α).symm]
          · have hqge2 : 2 * n * (L + 1) + (L + 1) ≤ q.val := Nat.le_of_not_lt hq2
            let β : Fin 10 := ⟨q.val - (2 * n * (L + 1) + (L + 1)), by
              have hq : q.val < 2 * n * (L + 1) + (L + 1) + 10 := q.isLt; omega⟩
            have hq_eq : q = genLocMode β := by apply Fin.ext; simp only [genLocMode, β]; omega
            have hαβ : α ≠ β := fun h => hpq_c (by rw [hp_eq, hq_eq, modeChan_genLocMode, modeChan_genLocMode, h])
            rw [hq_eq, modeLinForm_genLocMode]; unfold unitVec
            have : locVar (n := n) (L := L) α ≠ locVar β := fun h => hαβ (locVar_injective h)
            simp [this]
      have hloc := h0' (locVar α)
      rw [clkLinForm_sub_apply_locVar, hp_eq, modeLinForm_genLocMode, hq_loc0] at hloc
      unfold unitVec at hloc; simp [(qVar_ne_locVar _ _ α).symm] at hloc
  have hp2_lt : p2.val < 2 * n * (L + 1) := hnot_loc p2 p3 hp2_not_clk hp23_chan_ne h0
  have hp3_lt : p3.val < 2 * n * (L + 1) := hnot_loc p3 p2 hp3_not_clk hp23_chan_ne.symm (fun i => by
    have := h0 i; linarith)
  have hdecomp : ∀ p : Fin (fixedImpurityModes n L), p.val < 2 * n * (L + 1) →
      ∃ j' m' rail', p = genQMode j' m' rail' := by
    intro p hp
    have hq : (p.val / 2) / (L + 1) < n := Nat.div_lt_of_lt_mul (by
      have : p.val / 2 < n * (L + 1) := Nat.div_lt_of_lt_mul (by linarith); linarith)
    refine ⟨⟨(p.val / 2) / (L + 1), hq⟩, ⟨(p.val / 2) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩,
            p.val % 2 == 1, ?_⟩
    apply Fin.ext; simp only [genQMode]
    have hdiv := Nat.div_add_mod (p.val / 2) (L + 1)
    have hmul : (p.val / 2 / (L + 1)) * (L + 1) + p.val / 2 % (L + 1) = p.val / 2 := by
      rw [mul_comm]; exact hdiv
    rw [hmul]; have h2 : p.val % 2 = 0 ∨ p.val % 2 = 1 := by omega
    rcases h2 with h0' | h1'
    · simp [h0']; omega
    · simp [h1']; omega
  obtain ⟨j2, m2, rail2, hp2_eq⟩ := hdecomp p2 hp2_lt
  obtain ⟨j3, m3, rail3, hp3_eq⟩ := hdecomp p3 hp3_lt
  rw [hp2_eq, hp3_eq, modeLinForm_genQMode, modeLinForm_genQMode] at h0
  have hbank_2 : C.genBank j2 m2 = if rev then .A else .C := by
    rw [hp2_eq, modeChan_genQMode] at hp2_tgt
    cases rev <;> cases hb : C.genBank j2 m2 <;> cases rail2 <;> simp [hb, bankOrb] at hp2_tgt ⊢
  have hbank_3 : C.genBank j3 m3 = if rev then .B else .D := by
    rw [hp3_eq, modeChan_genQMode] at hp3_tgt
    cases rev <;> cases hb : C.genBank j3 m3 <;> cases rail3 <;> simp [hb, bankOrb] at hp3_tgt ⊢
  have hbank_jr : C.genBank j (C.genOf r j) = if rev then .C else .A := by rw [C.hgenBank_eq, hbank_j]
  have hbank_kr : C.genBank k (C.genOf r k) = if rev then .D else .B := by rw [C.hgenBank_eq, hbank_k]
  have hv_ne : ∀ (a1 a2 : Fin n) (b1 b2 : Fin (L + 1)),
      C.genBank a1 b1 ≠ C.genBank a2 b2 → qVar a1 b1 ≠ qVar a2 b2 := by
    intro a1 a2 b1 b2 hne heq
    have hp := @qVar_injective n L (a1, b1) (a2, b2) heq
    have ha : a1 = a2 := (Prod.ext_iff.mp hp).1
    have hb : b1 = b2 := (Prod.ext_iff.mp hp).2
    subst ha; subst hb; exact hne rfl
  have h23 : qVar j2 m2 ≠ qVar j3 m3 := hv_ne _ _ _ _ (by rw [hbank_2, hbank_3]; cases rev <;> decide)
  have h2j : qVar j2 m2 ≠ qVar j (C.genOf r j) := hv_ne _ _ _ _ (by rw [hbank_2, hbank_jr]; cases rev <;> decide)
  have h2k : qVar j2 m2 ≠ qVar k (C.genOf r k) := hv_ne _ _ _ _ (by rw [hbank_2, hbank_kr]; cases rev <;> decide)
  have h3j : qVar j3 m3 ≠ qVar j (C.genOf r j) := hv_ne _ _ _ _ (by rw [hbank_3, hbank_jr]; cases rev <;> decide)
  have h3k : qVar j3 m3 ≠ qVar k (C.genOf r k) := hv_ne _ _ _ _ (by rw [hbank_3, hbank_kr]; cases rev <;> decide)
  have hjk_v : qVar j (C.genOf r j) ≠ qVar k (C.genOf r k) := hv_ne _ _ _ _ (by rw [hbank_jr, hbank_kr]; cases rev <;> decide)
  have hadj : s.val = r.val + 1 ∨ r.val = s.val + 1 := by
    by_contra hnot
    have hdist : r.val + 3 ≤ s.val ∨ s.val + 3 ≤ r.val := by
      have h1 : s.val ≠ r.val + 1 := fun h => hnot (Or.inl h)
      have h2 : r.val ≠ s.val + 1 := fun h => hnot (Or.inr h)
      have h3 : r.val % 2 ≠ s.val % 2 := hpar
      clear *- h1 h2 h3; omega
    have h6 := clkLinForm_sub_support_ge_six C r s hdist
    obtain ⟨i, hi⟩ := add_four_unitVec_ne_zero (u := fun i => clkLinForm C s i - clkLinForm C r i) h6
      (qVar j2 m2) (qVar j (C.genOf r j)) (qVar j3 m3) (qVar k (C.genOf r k))
    exact hi (by have := h0 i; linarith)
  have hj_ch : C.genOf r j ≠ C.genOf s j := by
    have h1 := h0 (qVar j (C.genOf r j))
    rw [clkLinForm_sub_apply_qVar, if_pos rfl] at h1; unfold unitVec at h1
    rw [if_neg h2j.symm, if_pos rfl, if_neg h3j.symm, if_neg hjk_v] at h1
    intro heq; rw [if_pos heq] at h1; norm_num at h1
  have hk_ch : C.genOf r k ≠ C.genOf s k := by
    have h1 := h0 (qVar k (C.genOf r k))
    rw [clkLinForm_sub_apply_qVar, if_pos rfl] at h1; unfold unitVec at h1
    rw [if_neg h2k.symm, if_neg hjk_v.symm, if_neg h3k.symm, if_pos rfl] at h1
    intro heq; rw [if_pos heq] at h1; norm_num at h1
  have hm2_s : m2 = C.genOf s j2 := by
    have h1 := h0 (qVar j2 m2)
    rw [clkLinForm_sub_apply_qVar] at h1; unfold unitVec at h1
    rw [if_pos rfl, if_neg h2j, if_neg h23, if_neg h2k] at h1
    by_contra hne; rw [if_neg hne] at h1
    by_cases hr' : m2 = C.genOf r j2 <;> simp [hr'] at h1
  have hm3_s : m3 = C.genOf s j3 := by
    have h1 := h0 (qVar j3 m3)
    rw [clkLinForm_sub_apply_qVar] at h1; unfold unitVec at h1
    rw [if_neg h23.symm, if_neg h3j, if_pos rfl, if_neg h3k] at h1
    by_contra hne; rw [if_neg hne] at h1
    by_cases hr' : m3 = C.genOf r j3 <;> simp [hr'] at h1
  have hother : ∀ l : Fin n, l ≠ j → l ≠ k → C.genOf r l = C.genOf s l := by
    intro l hlj hlk
    rcases hadj with hs | hr
    · let r' : Fin L := ⟨r.val, by omega⟩
      have hr_eq : r = r'.castSucc := Fin.ext rfl
      have hs_eq : s = r'.succ := Fin.ext hs
      rw [hr_eq, hs_eq] at hj_ch hk_ch ⊢
      have hj_act := (genOf_step_ne_iff C r' j).mp hj_ch
      have hk_act := (genOf_step_ne_iff C r' k).mp hk_ch
      by_contra hne
      have hl_act := (genOf_step_ne_iff C r' l).mp hne
      cases hg : C.steps r' with
      | H q => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact hjk (hj_act.trans hk_act.symm)
      | T q => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact hjk (hj_act.trans hk_act.symm)
      | Xfer q _ _ => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact hjk (hj_act.trans hk_act.symm)
      | CZ q1 q2 _ =>
        simp [hg, BankedGate.actsOn] at hj_act hk_act hl_act
        rcases hj_act with rfl | rfl <;> rcases hk_act with rfl | rfl <;>
          rcases hl_act with rfl | rfl <;> first | exact hjk rfl | exact hlj rfl | exact hlk rfl
    · let s' : Fin L := ⟨s.val, by omega⟩
      have hs_eq : s = s'.castSucc := Fin.ext rfl
      have hr_eq : r = s'.succ := Fin.ext hr
      rw [hr_eq, hs_eq] at hj_ch hk_ch ⊢
      have hj_act := (genOf_step_ne_iff C s' j).mp hj_ch.symm
      have hk_act := (genOf_step_ne_iff C s' k).mp hk_ch.symm
      by_contra hne
      have hl_act := (genOf_step_ne_iff C s' l).mp (Ne.symm hne)
      cases hg : C.steps s' with
      | H q => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact hjk (hj_act.trans hk_act.symm)
      | T q => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact hjk (hj_act.trans hk_act.symm)
      | Xfer q _ _ => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact hjk (hj_act.trans hk_act.symm)
      | CZ q1 q2 _ =>
        simp [hg, BankedGate.actsOn] at hj_act hk_act hl_act
        rcases hj_act with rfl | rfl <;> rcases hk_act with rfl | rfl <;>
          rcases hl_act with rfl | rfl <;> first | exact hjk rfl | exact hlj rfl | exact hlk rfl
  have hj2_ch : C.genOf r j2 ≠ C.genOf s j2 := by
    have h1 := h0 (qVar j2 m2)
    rw [clkLinForm_sub_apply_qVar] at h1; unfold unitVec at h1
    rw [if_pos rfl, if_neg h2j, if_neg h23, if_neg h2k, hm2_s, if_pos rfl] at h1
    intro heq; rw [if_pos heq.symm] at h1; norm_num at h1
  have hj3_ch : C.genOf r j3 ≠ C.genOf s j3 := by
    have h1 := h0 (qVar j3 m3)
    rw [clkLinForm_sub_apply_qVar] at h1; unfold unitVec at h1
    rw [if_neg h23.symm, if_neg h3j, if_pos rfl, if_neg h3k, hm3_s, if_pos rfl] at h1
    intro heq; rw [if_pos heq.symm] at h1; norm_num at h1
  have hj2_jk : j2 = j ∨ j2 = k := by
    by_contra hnot; push_neg at hnot; exact hj2_ch (hother j2 hnot.1 hnot.2)
  have hj3_jk : j3 = j ∨ j3 = k := by
    by_contra hnot; push_neg at hnot; exact hj3_ch (hother j3 hnot.1 hnot.2)
  have hbank_s : C.bankOf s j = (if rev then .A else .C) ∧ C.bankOf s k = (if rev then .B else .D) := by
    rcases hadj with hs | hr
    · let r' : Fin L := ⟨r.val, by omega⟩
      have hr_eq : r = r'.castSucc := Fin.ext rfl
      have hs_eq : s = r'.succ := Fin.ext hs
      rw [hr_eq] at hj_ch hk_ch hbank_j hbank_k; rw [hs_eq] at hj_ch hk_ch ⊢
      have hj_act := (genOf_step_ne_iff C r' j).mp hj_ch
      have hk_act := (genOf_step_ne_iff C r' k).mp hk_ch
      have hval := C.hvalid r'
      have hbj := C.hbank_step r' j
      have hbk := C.hbank_step r' k
      cases hg : C.steps r' with
      | H q => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact absurd (hj_act.trans hk_act.symm) hjk
      | T q => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact absurd (hj_act.trans hk_act.symm) hjk
      | Xfer q _ _ => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact absurd (hj_act.trans hk_act.symm) hjk
      | CZ q1 q2 hqne =>
        rw [hg] at hj_act hk_act hval hbj hbk
        simp [BankedGate.actsOn] at hj_act hk_act
        cases rev <;> cases hpar' : (r'.val % 2 == 0) <;> simp [BankedGate.validAt, hpar'] at hval
        all_goals
          rcases hj_act with rfl | rfl
          · rcases hk_act with rfl | rfl
            · exact absurd rfl hjk
            · first
              | (simp [hbank_j] at hval; done)
              | (simp [BankedGate.nextBank, hpar', hqne.symm] at hbj hbk ⊢; exact ⟨hbj, hbk⟩)
          · simp [hbank_j] at hval
    · let s' : Fin L := ⟨s.val, by omega⟩
      have hs_eq : s = s'.castSucc := Fin.ext rfl
      have hr_eq : r = s'.succ := Fin.ext hr
      rw [hr_eq] at hj_ch hk_ch hbank_j hbank_k; rw [hs_eq] at hj_ch hk_ch ⊢
      have hj_act := (genOf_step_ne_iff C s' j).mp hj_ch.symm
      have hk_act := (genOf_step_ne_iff C s' k).mp hk_ch.symm
      have hval := C.hvalid s'
      have hbj := C.hbank_step s' j
      have hbk := C.hbank_step s' k
      cases hg : C.steps s' with
      | H q => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact absurd (hj_act.trans hk_act.symm) hjk
      | T q => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact absurd (hj_act.trans hk_act.symm) hjk
      | Xfer q _ _ => simp [hg, BankedGate.actsOn] at hj_act hk_act; exact absurd (hj_act.trans hk_act.symm) hjk
      | CZ q1 q2 hqne =>
        rw [hg] at hj_act hk_act hval hbj hbk
        simp [BankedGate.actsOn] at hj_act hk_act
        cases rev <;> cases hpar' : (s'.val % 2 == 0) <;> simp [BankedGate.validAt, hpar'] at hval
        all_goals
          rcases hj_act with rfl | rfl
          · rcases hk_act with rfl | rfl
            · exact absurd rfl hjk
            · first
              | exact hval
              | (simp [BankedGate.nextBank, hpar', hbank_j] at hbj)
          · simp [BankedGate.nextBank, hpar', hqne.symm, hbank_j] at hbj
  have hj2_eq : j2 = j := by
    rcases hj2_jk with rfl | rfl
    · rfl
    · rw [hm2_s, C.hgenBank_eq, hbank_s.2] at hbank_2; cases rev <;> cases hbank_2
  have hj3_eq : j3 = k := by
    rcases hj3_jk with rfl | rfl
    · rw [hm3_s, C.hgenBank_eq, hbank_s.1] at hbank_3; cases rev <;> cases hbank_3
    · rfl
  refine ⟨hadj, ⟨rail2, by rw [hp2_eq, hm2_s, hj2_eq]⟩, ⟨rail3, by rw [hp3_eq, hm3_s, hj3_eq]⟩,
    hj_ch, hk_ch, hother⟩

/-! ## Part 7D: Exact Jordan–Wigner Hopping & Resonant Monomial Evaluation on `encGenState` -/

lemma encGenState_update_1qubit {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (x : Fin n → Bool) (j : Fin n) (rail_out : Bool)
    (hother : ∀ l : Fin n, l ≠ j → C.genOf r l = C.genOf s l) :
    Function.update
      (Function.update
        (Function.update
          (Function.update (encGenState C r x) (genQMode j (C.genOf r j) (x j)) false)
          (genQMode j (C.genOf s j) rail_out) true)
        (genClkMode r) false)
      (genClkMode s) true =
    encGenState C s (Function.update x j rail_out) := by
  funext p
  by_cases hp1 : p.val < 2 * n * (L + 1)
  · have hp_ne_r : p ≠ genClkMode r := by intro h; rw [h] at hp1; dsimp only [genClkMode] at hp1; omega
    have hp_ne_s : p ≠ genClkMode s := by intro h; rw [h] at hp1; dsimp only [genClkMode] at hp1; omega
    rw [Function.update_of_ne hp_ne_s, Function.update_of_ne hp_ne_r]
    have hq : (p.val / 2) / (L + 1) < n := Nat.div_lt_of_lt_mul (by
      have : p.val / 2 < n * (L + 1) := Nat.div_lt_of_lt_mul (by linarith); linarith)
    obtain ⟨j', m', rail', hp_eq⟩ : ∃ j' m' rail', p = genQMode j' m' rail' := by
      refine ⟨⟨(p.val / 2) / (L + 1), hq⟩, ⟨(p.val / 2) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩,
              p.val % 2 == 1, ?_⟩
      apply Fin.ext; simp only [genQMode]
      have hdiv := Nat.div_add_mod (p.val / 2) (L + 1)
      have hmul : (p.val / 2 / (L + 1)) * (L + 1) + p.val / 2 % (L + 1) = p.val / 2 := by
        rw [mul_comm]; exact hdiv
      rw [hmul]; have h2 : p.val % 2 = 0 ∨ p.val % 2 = 1 := by omega
      rcases h2 with h0' | h1'
      · simp [h0']; omega
      · simp [h1']; omega
    rw [hp_eq, encGenState_genQMode]
    by_cases hp_s : genQMode j' m' rail' = genQMode j (C.genOf s j) rail_out
    · rw [hp_s, Function.update_self]
      obtain ⟨rfl, rfl, rfl⟩ := genQMode_inj hp_s; simp [Function.update_self]
    · rw [Function.update_of_ne hp_s]
      by_cases hp_r : genQMode j' m' rail' = genQMode j (C.genOf r j) (x j)
      · rw [hp_r, Function.update_self]
        obtain ⟨rfl, rfl, rfl⟩ := genQMode_inj hp_r
        symm; simp only [Function.update_self, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_contra hnot; push_neg at hnot; exact hp_s (by rw [hnot.1, hnot.2])
      · rw [Function.update_of_ne hp_r, encGenState_genQMode]
        by_cases hj' : j' = j
        · subst hj'
          have hL : (C.genOf r j' == m' && x j' == rail') = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_contra hnot; push_neg at hnot; exact hp_r (by rw [hnot.1, hnot.2])
          have hR : (C.genOf s j' == m' && Function.update x j' rail_out j' == rail') = false := by
            simp only [Function.update_self, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_contra hnot; push_neg at hnot; exact hp_s (by rw [hnot.1, hnot.2])
          rw [hL, hR]
        · rw [Function.update_of_ne hj', hother j' hj']
  · have hp_ne_qr : p ≠ genQMode j (C.genOf r j) (x j) := by
      intro h; rw [h] at hp1; exact hp1 (genQMode_lt j (C.genOf r j) (x j))
    have hp_ne_qs : p ≠ genQMode j (C.genOf s j) rail_out := by
      intro h; rw [h] at hp1; exact hp1 (genQMode_lt j (C.genOf s j) rail_out)
    by_cases hp_s : p = genClkMode s
    · rw [hp_s, Function.update_self, encGenState_genClkMode]; simp
    · rw [Function.update_of_ne hp_s]
      by_cases hp_r : p = genClkMode r
      · rw [hp_r, Function.update_self, encGenState_genClkMode]
        simp [show r ≠ s from fun h => hp_s (by rw [hp_r, h])]
      · rw [Function.update_of_ne hp_r, Function.update_of_ne hp_ne_qs, Function.update_of_ne hp_ne_qr]
        unfold encGenState; simp [hp1, hp_r, hp_s]

lemma encGenState_update_2qubit {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (x : Fin n → Bool) (j k : Fin n) (_hjk : j ≠ k)
    (hother : ∀ l : Fin n, l ≠ j → l ≠ k → C.genOf r l = C.genOf s l) :
    Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update (encGenState C r x) (genQMode k (C.genOf r k) (x k)) false)
              (genQMode k (C.genOf s k) (x k)) true)
            (genQMode j (C.genOf r j) (x j)) false)
          (genQMode j (C.genOf s j) (x j)) true)
        (genClkMode r) false)
      (genClkMode s) true =
    encGenState C s x := by
  funext p
  by_cases hp1 : p.val < 2 * n * (L + 1)
  · have hp_ne_r : p ≠ genClkMode r := by intro h; rw [h] at hp1; dsimp only [genClkMode] at hp1; omega
    have hp_ne_s : p ≠ genClkMode s := by intro h; rw [h] at hp1; dsimp only [genClkMode] at hp1; omega
    rw [Function.update_of_ne hp_ne_s, Function.update_of_ne hp_ne_r]
    have hq : (p.val / 2) / (L + 1) < n := Nat.div_lt_of_lt_mul (by
      have : p.val / 2 < n * (L + 1) := Nat.div_lt_of_lt_mul (by linarith); linarith)
    obtain ⟨j', m', rail', hp_eq⟩ : ∃ j' m' rail', p = genQMode j' m' rail' := by
      refine ⟨⟨(p.val / 2) / (L + 1), hq⟩, ⟨(p.val / 2) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩,
              p.val % 2 == 1, ?_⟩
      apply Fin.ext; simp only [genQMode]
      have hdiv := Nat.div_add_mod (p.val / 2) (L + 1)
      have hmul : (p.val / 2 / (L + 1)) * (L + 1) + p.val / 2 % (L + 1) = p.val / 2 := by
        rw [mul_comm]; exact hdiv
      rw [hmul]; have h2 : p.val % 2 = 0 ∨ p.val % 2 = 1 := by omega
      rcases h2 with h0' | h1'
      · simp [h0']; omega
      · simp [h1']; omega
    rw [hp_eq, encGenState_genQMode]
    by_cases hjs : genQMode j' m' rail' = genQMode j (C.genOf s j) (x j)
    · rw [hjs, Function.update_self]
      obtain ⟨rfl, rfl, rfl⟩ := genQMode_inj hjs; simp
    · rw [Function.update_of_ne hjs]
      by_cases hjr : genQMode j' m' rail' = genQMode j (C.genOf r j) (x j)
      · rw [hjr, Function.update_self]
        obtain ⟨rfl, rfl, rfl⟩ := genQMode_inj hjr
        symm; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_contra hnot; push_neg at hnot; exact hjs (by rw [hnot.1])
      · rw [Function.update_of_ne hjr]
        by_cases hks : genQMode j' m' rail' = genQMode k (C.genOf s k) (x k)
        · rw [hks, Function.update_self]
          obtain ⟨rfl, rfl, rfl⟩ := genQMode_inj hks; simp
        · rw [Function.update_of_ne hks]
          by_cases hkr : genQMode j' m' rail' = genQMode k (C.genOf r k) (x k)
          · rw [hkr, Function.update_self]
            obtain ⟨rfl, rfl, rfl⟩ := genQMode_inj hkr
            symm; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_contra hnot; push_neg at hnot; exact hks (by rw [hnot.1])
          · rw [Function.update_of_ne hkr, encGenState_genQMode]
            by_cases hj' : j' = j
            · subst hj'
              have hL : (C.genOf r j' == m' && x j' == rail') = false := by
                simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                by_contra hnot; push_neg at hnot; exact hjr (by rw [hnot.1, hnot.2])
              have hR : (C.genOf s j' == m' && x j' == rail') = false := by
                simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                by_contra hnot; push_neg at hnot; exact hjs (by rw [hnot.1, hnot.2])
              rw [hL, hR]
            · by_cases hk' : j' = k
              · subst hk'
                have hL : (C.genOf r j' == m' && x j' == rail') = false := by
                  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                  by_contra hnot; push_neg at hnot; exact hkr (by rw [hnot.1, hnot.2])
                have hR : (C.genOf s j' == m' && x j' == rail') = false := by
                  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                  by_contra hnot; push_neg at hnot; exact hks (by rw [hnot.1, hnot.2])
                rw [hL, hR]
              · rw [hother j' hj' hk']
  · have hp_ne_q : ∀ (a : Fin n) (b : Fin (L + 1)) (rl : Bool), p ≠ genQMode a b rl := by
      intro a b rl h; rw [h] at hp1; exact hp1 (genQMode_lt a b rl)
    by_cases hp_s : p = genClkMode s
    · rw [hp_s, Function.update_self, encGenState_genClkMode]; simp
    · rw [Function.update_of_ne hp_s]
      by_cases hp_r : p = genClkMode r
      · rw [hp_r, Function.update_self, encGenState_genClkMode]
        simp [show r ≠ s from fun h => hp_s (by rw [hp_r, h])]
      · rw [Function.update_of_ne hp_r, Function.update_of_ne (hp_ne_q _ _ _),
            Function.update_of_ne (hp_ne_q _ _ _), Function.update_of_ne (hp_ne_q _ _ _),
            Function.update_of_ne (hp_ne_q _ _ _)]
        unfold encGenState; simp [hp1, hp_r, hp_s]

lemma encGenState_false_between_same_qubit {n L : ℕ} (C : ValidBankedCircuit n L)
    (r : Fin (L + 1)) (x : Fin n → Bool) (j : Fin n)
    (m1 m2 : Fin (L + 1)) (rail1 rail2 : Bool)
    (hm2 : m2 = C.genOf r j) (hr2 : rail2 = x j)
    (p : Fin (fixedImpurityModes n L))
    (hbet : (genQMode j m1 rail1 < p ∧ p < genQMode j m2 rail2) ∨
            (genQMode j m2 rail2 < p ∧ p < genQMode j m1 rail1)) :
    encGenState C r x p = false := by
  have hlo : 2 * (j.val * (L + 1)) ≤ p.val := by
    rcases hbet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Fin.lt_def, genQMode] at h1 <;> omega
  have hhi : p.val < 2 * ((j.val + 1) * (L + 1)) := by
    have hm1 := m1.isLt; have hm2' := m2.isLt
    rcases hbet with ⟨_, h2⟩ | ⟨_, h2⟩
    · simp only [Fin.lt_def, genQMode] at h2
      have : 2 * (j.val * (L + 1) + m2.val) + (if rail2 then 1 else 0) < 2 * ((j.val + 1) * (L + 1)) := by
        cases rail2 <;> simp <;> nlinarith
      omega
    · simp only [Fin.lt_def, genQMode] at h2
      have : 2 * (j.val * (L + 1) + m1.val) + (if rail1 then 1 else 0) < 2 * ((j.val + 1) * (L + 1)) := by
        cases rail1 <;> simp <;> nlinarith
      omega
  have hp_lt : p.val < 2 * n * (L + 1) := by have hj := j.isLt; nlinarith
  have hq : (p.val / 2) / (L + 1) = j.val := by
    have h1 : j.val * (L + 1) ≤ p.val / 2 := by omega
    have h2 : p.val / 2 < (j.val + 1) * (L + 1) := by omega
    have hle : j.val ≤ (p.val / 2) / (L + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos L)).mpr h1
    have hlt : (p.val / 2) / (L + 1) < j.val + 1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos L)).mpr h2
    omega
  have hp_ne : p ≠ genQMode j m2 rail2 := by
    rcases hbet with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ne_of_lt h2
    · exact ne_of_gt h1
  unfold encGenState; rw [dif_pos hp_lt]
  have hqn : (p.val / 2) / (L + 1) < n := by rw [hq]; exact j.isLt
  rw [dif_pos hqn]
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  by_contra hnot; push_neg at hnot
  apply hp_ne; apply Fin.ext; simp only [genQMode]
  have hj_eq : (⟨(p.val / 2) / (L + 1), hqn⟩ : Fin n) = j := Fin.ext hq
  rw [hj_eq, ← hm2, ← hr2] at hnot
  have hdiv := Nat.div_add_mod (p.val / 2) (L + 1)
  have hmul : j.val * (L + 1) + m2.val = p.val / 2 := by
    rw [← hq, hnot.1, mul_comm]; exact hdiv
  rw [hmul]
  have hr_eq : (p.val % 2 == 1) = rail2 := hnot.2.symm
  cases rail2 <;> simp at hr_eq ⊢ <;> omega

lemma encGenState_false_between_clk {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (x : Fin n → Bool)
    (p : Fin (fixedImpurityModes n L))
    (hbet : (genClkMode s < p ∧ p < genClkMode r) ∨ (genClkMode r < p ∧ p < genClkMode s)) :
    encGenState C r x p = false := by
  have hp_ge : 2 * n * (L + 1) ≤ p.val := by
    rcases hbet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Fin.lt_def, genClkMode] at h1 <;> omega
  have hp_ne : p ≠ genClkMode r := by
    rcases hbet with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ne_of_lt h2
    · exact ne_of_gt h1
  unfold encGenState; rw [dif_neg (not_lt.mpr hp_ge)]; simp [hp_ne]

lemma jwHop_2body_encGenState {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (x : Fin n → Bool) (j : Fin n) (rail_out : Bool)
    (hrs : r ≠ s) (hj_ne : C.genOf r j ≠ C.genOf s j)
    (hother : ∀ l : Fin n, l ≠ j → C.genOf r l = C.genOf s l) :
    (((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)) *
     ((jwAnnihilate (genQMode j (C.genOf s j) rail_out))ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j)))) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
    (fockBasisVec (encGenState C s (Function.update x j rail_out))).ofLp := by
  rw [← Matrix.mulVec_mulVec]
  have hq_hop : ((jwAnnihilate (genQMode j (C.genOf s j) rail_out))ᴴ *
      jwAnnihilate (genQMode j (C.genOf r j) (x j))) *ᵥ (fockBasisVec (encGenState C r x)).ofLp =
      (fockBasisVec (Function.update (Function.update (encGenState C r x)
        (genQMode j (C.genOf r j) (x j)) false) (genQMode j (C.genOf s j) rail_out) true)).ofLp := by
    apply jwHop_mulVec_zero_sign
    · rw [encGenState_genQMode]; simp
    · intro _; rw [encGenState_genQMode]; simp [hj_ne]
    · intro k hbet; exact encGenState_false_between_same_qubit C r x j _ _ _ _ rfl rfl k hbet
  rw [hq_hop, ← encGenState_update_1qubit C r s x j rail_out hother]
  apply jwHop_mulVec_zero_sign
  · have hne1 : genClkMode (n := n) (L := L) r ≠ genQMode j (C.genOf s j) rail_out := by
      intro h; have h1 := congrArg Fin.val h; have h2 := genQMode_lt j (C.genOf s j) rail_out
      simp only [genClkMode] at h1; omega
    have hne2 : genClkMode (n := n) (L := L) r ≠ genQMode j (C.genOf r j) (x j) := by
      intro h; have h1 := congrArg Fin.val h; have h2 := genQMode_lt j (C.genOf r j) (x j)
      simp only [genClkMode] at h1; omega
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2, encGenState_genClkMode]; simp
  · intro _
    have hne1 : genClkMode (n := n) (L := L) s ≠ genQMode j (C.genOf s j) rail_out := by
      intro h; have h1 := congrArg Fin.val h; have h2 := genQMode_lt j (C.genOf s j) rail_out
      simp only [genClkMode] at h1; omega
    have hne2 : genClkMode (n := n) (L := L) s ≠ genQMode j (C.genOf r j) (x j) := by
      intro h; have h1 := congrArg Fin.val h; have h2 := genQMode_lt j (C.genOf r j) (x j)
      simp only [genClkMode] at h1; omega
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2, encGenState_genClkMode]; simp [hrs.symm]
  · intro k hbet
    have hk_ge : 2 * n * (L + 1) ≤ k.val := by
      rcases hbet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Fin.lt_def, genClkMode] at h1 <;> omega
    have hne1 : k ≠ genQMode j (C.genOf s j) rail_out := by
      intro h; rw [h] at hk_ge; have := genQMode_lt j (C.genOf s j) rail_out; omega
    have hne2 : k ≠ genQMode j (C.genOf r j) (x j) := by
      intro h; rw [h] at hk_ge; have := genQMode_lt j (C.genOf r j) (x j); omega
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
    exact encGenState_false_between_clk C r s x k hbet

lemma jwHop_2body_right_encGenState {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (x : Fin n → Bool) (j : Fin n) (rail_out : Bool)
    (hrs : r ≠ s) (hj_ne : C.genOf r j ≠ C.genOf s j)
    (hother : ∀ l : Fin n, l ≠ j → C.genOf r l = C.genOf s l) :
    (((jwAnnihilate (genQMode j (C.genOf s j) rail_out))ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j))) *
     ((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r))) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
    (fockBasisVec (encGenState C s (Function.update x j rail_out))).ofLp := by
  rw [← Matrix.mulVec_mulVec]
  have hclk_hop : ((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
      (fockBasisVec (Function.update (Function.update (encGenState C r x)
        (genClkMode r) false) (genClkMode s) true)).ofLp := by
    apply jwHop_mulVec_zero_sign
    · rw [encGenState_genClkMode]; simp
    · intro _; rw [encGenState_genClkMode]; simp [hrs.symm]
    · intro k hbet; exact encGenState_false_between_clk C r s x k hbet
  rw [hclk_hop]
  have hq_ne_c : ∀ (a : Fin n) (b : Fin (L + 1)) (rl : Bool) (t : Fin (L + 1)),
      genQMode a b rl ≠ genClkMode t := by
    intro a b rl t h; have h1 := congrArg Fin.val h; have h2 := genQMode_lt a b rl
    simp only [genClkMode] at h1; omega
  have hcomm : Function.update (Function.update
        (Function.update (Function.update (encGenState C r x) (genClkMode r) false) (genClkMode s) true)
        (genQMode j (C.genOf r j) (x j)) false) (genQMode j (C.genOf s j) rail_out) true =
      encGenState C s (Function.update x j rail_out) := by
    rw [← encGenState_update_1qubit C r s x j rail_out hother]
    funext p
    by_cases h1 : p = genQMode j (C.genOf s j) rail_out
    · subst h1; simp [hq_ne_c]
    · rw [Function.update_of_ne h1]
      by_cases h2 : p = genQMode j (C.genOf r j) (x j)
      · subst h2; simp [hq_ne_c, h1]
      · rw [Function.update_of_ne h2]
        by_cases h3 : p = genClkMode s
        · subst h3; simp
        · rw [Function.update_of_ne h3]
          by_cases h4 : p = genClkMode r
          · subst h4; simp [h3]
          · simp [h1, h2, h3, h4]
  rw [← hcomm]
  apply jwHop_mulVec_zero_sign
  · rw [Function.update_of_ne (hq_ne_c _ _ _ _), Function.update_of_ne (hq_ne_c _ _ _ _),
        encGenState_genQMode]; simp
  · intro _
    rw [Function.update_of_ne (hq_ne_c _ _ _ _), Function.update_of_ne (hq_ne_c _ _ _ _),
        encGenState_genQMode]; simp [hj_ne]
  · intro k hbet
    have hk_lt : k.val < 2 * n * (L + 1) := by
      have h1 := genQMode_lt j (C.genOf s j) rail_out
      have h2 := genQMode_lt j (C.genOf r j) (x j)
      rcases hbet with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> simp only [Fin.lt_def] at hlt <;> omega
    have hne1 : k ≠ genClkMode s := by intro h; rw [h] at hk_lt; dsimp only [genClkMode] at hk_lt; omega
    have hne2 : k ≠ genClkMode r := by intro h; rw [h] at hk_lt; dsimp only [genClkMode] at hk_lt; omega
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
    exact encGenState_false_between_same_qubit C r x j _ _ _ _ rfl rfl k hbet

lemma jwHop_3body_encGenState {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (x : Fin n → Bool) (j k : Fin n) (hjk : j ≠ k)
    (hrs : r ≠ s) (hj_ne : C.genOf r j ≠ C.genOf s j) (hk_ne : C.genOf r k ≠ C.genOf s k)
    (hother : ∀ l : Fin n, l ≠ j → l ≠ k → C.genOf r l = C.genOf s l) :
    (((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)) *
     (((jwAnnihilate (genQMode j (C.genOf s j) (x j)))ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j))) *
      ((jwAnnihilate (genQMode k (C.genOf s k) (x k)))ᴴ * jwAnnihilate (genQMode k (C.genOf r k) (x k))))) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
    (fockBasisVec (encGenState C s x)).ofLp := by
  rw [← Matrix.mulVec_mulVec]
  have hinner : (((jwAnnihilate (genQMode j (C.genOf s j) (x j)))ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j))) *
      ((jwAnnihilate (genQMode k (C.genOf s k) (x k)))ᴴ * jwAnnihilate (genQMode k (C.genOf r k) (x k)))) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
      ((jwAnnihilate (genQMode j (C.genOf s j) (x j)))ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j))) *ᵥ
      (((jwAnnihilate (genQMode k (C.genOf s k) (x k)))ᴴ * jwAnnihilate (genQMode k (C.genOf r k) (x k))) *ᵥ
        (fockBasisVec (encGenState C r x)).ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
  rw [hinner]
  have hq_disj : ∀ (a1 a2 : Fin n) (b1 b2 : Fin (L + 1)) (r1 r2 : Bool),
      a1 ≠ a2 → genQMode a1 b1 r1 ≠ genQMode a2 b2 r2 := fun _ _ _ _ _ _ hne heq => hne (genQMode_inj heq).1
  have hk_hop : ((jwAnnihilate (genQMode k (C.genOf s k) (x k)))ᴴ *
      jwAnnihilate (genQMode k (C.genOf r k) (x k))) *ᵥ (fockBasisVec (encGenState C r x)).ofLp =
      (fockBasisVec (Function.update (Function.update (encGenState C r x)
        (genQMode k (C.genOf r k) (x k)) false) (genQMode k (C.genOf s k) (x k)) true)).ofLp := by
    apply jwHop_mulVec_zero_sign
    · rw [encGenState_genQMode]; simp
    · intro _; rw [encGenState_genQMode]; simp [hk_ne]
    · intro p hbet; exact encGenState_false_between_same_qubit C r x k _ _ _ _ rfl rfl p hbet
  rw [hk_hop]
  have hj_hop : ((jwAnnihilate (genQMode j (C.genOf s j) (x j)))ᴴ *
      jwAnnihilate (genQMode j (C.genOf r j) (x j))) *ᵥ
      (fockBasisVec (Function.update (Function.update (encGenState C r x)
        (genQMode k (C.genOf r k) (x k)) false) (genQMode k (C.genOf s k) (x k)) true)).ofLp =
      (fockBasisVec (Function.update (Function.update
        (Function.update (Function.update (encGenState C r x)
          (genQMode k (C.genOf r k) (x k)) false) (genQMode k (C.genOf s k) (x k)) true)
        (genQMode j (C.genOf r j) (x j)) false) (genQMode j (C.genOf s j) (x j)) true)).ofLp := by
    apply jwHop_mulVec_zero_sign
    · rw [Function.update_of_ne (hq_disj _ _ _ _ _ _ hjk),
          Function.update_of_ne (hq_disj _ _ _ _ _ _ hjk), encGenState_genQMode]; simp
    · intro _
      rw [Function.update_of_ne (hq_disj _ _ _ _ _ _ hjk),
          Function.update_of_ne (hq_disj _ _ _ _ _ _ hjk), encGenState_genQMode]; simp [hj_ne]
    · intro p hbet
      have hp_lo : 2 * (j.val * (L + 1)) ≤ p.val := by
        rcases hbet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Fin.lt_def, genQMode] at h1 <;> omega
      have hp_hi : p.val < 2 * ((j.val + 1) * (L + 1)) := by
        have h1 := (C.genOf s j).isLt; have h2 := (C.genOf r j).isLt
        rcases hbet with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> simp only [Fin.lt_def, genQMode] at hlt
        · have : 2 * (j.val * (L + 1) + (C.genOf r j).val) + (if x j then 1 else 0) < 2 * ((j.val + 1) * (L + 1)) := by
            cases x j <;> simp <;> nlinarith
          omega
        · have : 2 * (j.val * (L + 1) + (C.genOf s j).val) + (if x j then 1 else 0) < 2 * ((j.val + 1) * (L + 1)) := by
            cases x j <;> simp <;> nlinarith
          omega
      have hp_ne_k : ∀ (m : Fin (L + 1)) (rl : Bool), p ≠ genQMode k m rl := by
        intro m rl heq; rw [heq] at hp_lo hp_hi; simp only [genQMode] at hp_lo hp_hi
        have hm := m.isLt
        have h2 : j.val * (L + 1) ≤ k.val * (L + 1) + m.val := by cases rl <;> simp at hp_lo <;> omega
        have h3 : k.val * (L + 1) + m.val < (j.val + 1) * (L + 1) := by cases rl <;> simp at hp_hi <;> omega
        have hlt_kj : ¬ k.val < j.val := by intro h; nlinarith
        have hlt_jk : ¬ j.val < k.val := by intro h; nlinarith
        exact hjk (Fin.ext (by omega))
      rw [Function.update_of_ne (hp_ne_k _ _), Function.update_of_ne (hp_ne_k _ _)]
      exact encGenState_false_between_same_qubit C r x j _ _ _ _ rfl rfl p hbet
  rw [hj_hop, ← encGenState_update_2qubit C r s x j k hjk hother]
  apply jwHop_mulVec_zero_sign
  · have hc_ne : ∀ (a : Fin n) (b : Fin (L + 1)) (rl : Bool), genClkMode r ≠ genQMode a b rl := by
      intro a b rl h; have h1 := congrArg Fin.val h; have h2 := genQMode_lt a b rl
      simp only [genClkMode] at h1; omega
    rw [Function.update_of_ne (hc_ne _ _ _), Function.update_of_ne (hc_ne _ _ _),
        Function.update_of_ne (hc_ne _ _ _), Function.update_of_ne (hc_ne _ _ _),
        encGenState_genClkMode]; simp
  · intro _
    have hc_ne : ∀ (a : Fin n) (b : Fin (L + 1)) (rl : Bool), genClkMode s ≠ genQMode a b rl := by
      intro a b rl h; have h1 := congrArg Fin.val h; have h2 := genQMode_lt a b rl
      simp only [genClkMode] at h1; omega
    rw [Function.update_of_ne (hc_ne _ _ _), Function.update_of_ne (hc_ne _ _ _),
        Function.update_of_ne (hc_ne _ _ _), Function.update_of_ne (hc_ne _ _ _),
        encGenState_genClkMode]; simp [hrs.symm]
  · intro p hbet
    have hp_ge : 2 * n * (L + 1) ≤ p.val := by
      rcases hbet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Fin.lt_def, genClkMode] at h1 <;> omega
    have hp_ne : ∀ (a : Fin n) (b : Fin (L + 1)) (rl : Bool), p ≠ genQMode a b rl := by
      intro a b rl h; rw [h] at hp_ge; have := genQMode_lt a b rl; omega
    rw [Function.update_of_ne (hp_ne _ _ _), Function.update_of_ne (hp_ne _ _ _),
        Function.update_of_ne (hp_ne _ _ _), Function.update_of_ne (hp_ne _ _ _)]
    exact encGenState_false_between_clk C r s x p hbet

lemma jwHop_3body_right_encGenState {n L : ℕ} (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (x : Fin n → Bool) (j k : Fin n) (hjk : j ≠ k)
    (hrs : r ≠ s) (hj_ne : C.genOf r j ≠ C.genOf s j) (hk_ne : C.genOf r k ≠ C.genOf s k)
    (hother : ∀ l : Fin n, l ≠ j → l ≠ k → C.genOf r l = C.genOf s l) :
    (((jwAnnihilate (genQMode k (C.genOf s k) (x k)))ᴴ * jwAnnihilate (genQMode k (C.genOf r k) (x k))) *
     (((jwAnnihilate (genQMode j (C.genOf s j) (x j)))ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j))) *
      ((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)))) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
    (fockBasisVec (encGenState C s x)).ofLp := by
  rw [← Matrix.mulVec_mulVec]
  have hinner : (((jwAnnihilate (genQMode j (C.genOf s j) (x j)))ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j))) *
      ((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r))) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
      ((jwAnnihilate (genQMode j (C.genOf s j) (x j)))ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j))) *ᵥ
      (((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)) *ᵥ
        (fockBasisVec (encGenState C r x)).ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
  rw [hinner]
  have hq_disj : ∀ (a1 a2 : Fin n) (b1 b2 : Fin (L + 1)) (r1 r2 : Bool),
      a1 ≠ a2 → genQMode a1 b1 r1 ≠ genQMode a2 b2 r2 := fun _ _ _ _ _ _ hne heq => hne (genQMode_inj heq).1
  have hq_ne_c : ∀ (a : Fin n) (b : Fin (L + 1)) (rl : Bool) (t : Fin (L + 1)),
      genQMode a b rl ≠ genClkMode t := by
    intro a b rl t h; have h1 := congrArg Fin.val h; have h2 := genQMode_lt a b rl
    simp only [genClkMode] at h1; omega
  have hclk_hop : ((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
      (fockBasisVec (Function.update (Function.update (encGenState C r x)
        (genClkMode r) false) (genClkMode s) true)).ofLp := by
    apply jwHop_mulVec_zero_sign
    · rw [encGenState_genClkMode]; simp
    · intro _; rw [encGenState_genClkMode]; simp [hrs.symm]
    · intro p hbet; exact encGenState_false_between_clk C r s x p hbet
  rw [hclk_hop]
  have hj_hop : ((jwAnnihilate (genQMode j (C.genOf s j) (x j)))ᴴ *
      jwAnnihilate (genQMode j (C.genOf r j) (x j))) *ᵥ
      (fockBasisVec (Function.update (Function.update (encGenState C r x)
        (genClkMode r) false) (genClkMode s) true)).ofLp =
      (fockBasisVec (Function.update (Function.update
        (Function.update (Function.update (encGenState C r x)
          (genClkMode r) false) (genClkMode s) true)
        (genQMode j (C.genOf r j) (x j)) false) (genQMode j (C.genOf s j) (x j)) true)).ofLp := by
    apply jwHop_mulVec_zero_sign
    · rw [Function.update_of_ne (hq_ne_c _ _ _ _), Function.update_of_ne (hq_ne_c _ _ _ _),
          encGenState_genQMode]; simp
    · intro _
      rw [Function.update_of_ne (hq_ne_c _ _ _ _), Function.update_of_ne (hq_ne_c _ _ _ _),
          encGenState_genQMode]; simp [hj_ne]
    · intro p hbet
      have hp_lt : p.val < 2 * n * (L + 1) := by
        have h1 := genQMode_lt j (C.genOf s j) (x j); have h2 := genQMode_lt j (C.genOf r j) (x j)
        rcases hbet with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> simp only [Fin.lt_def] at hlt <;> omega
      have hne1 : p ≠ genClkMode s := by intro h; rw [h] at hp_lt; dsimp only [genClkMode] at hp_lt; omega
      have hne2 : p ≠ genClkMode r := by intro h; rw [h] at hp_lt; dsimp only [genClkMode] at hp_lt; omega
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
      exact encGenState_false_between_same_qubit C r x j _ _ _ _ rfl rfl p hbet
  rw [hj_hop]
  have hcomm : Function.update (Function.update
        (Function.update (Function.update
          (Function.update (Function.update (encGenState C r x) (genClkMode r) false) (genClkMode s) true)
          (genQMode j (C.genOf r j) (x j)) false) (genQMode j (C.genOf s j) (x j)) true)
        (genQMode k (C.genOf r k) (x k)) false) (genQMode k (C.genOf s k) (x k)) true =
      encGenState C s x := by
    rw [← encGenState_update_2qubit C r s x j k hjk hother]
    funext p
    by_cases h1 : p = genQMode k (C.genOf s k) (x k)
    · subst h1; simp [hq_ne_c, hq_disj _ _ _ _ _ _ hjk.symm]
    · rw [Function.update_of_ne h1]
      by_cases h2 : p = genQMode k (C.genOf r k) (x k)
      · subst h2; simp [hq_ne_c, hq_disj _ _ _ _ _ _ hjk.symm, h1]
      · rw [Function.update_of_ne h2]
        by_cases h3 : p = genQMode j (C.genOf s j) (x j)
        · subst h3; simp [hq_ne_c]
        · rw [Function.update_of_ne h3]
          by_cases h4 : p = genQMode j (C.genOf r j) (x j)
          · subst h4; simp [hq_ne_c, h3]
          · rw [Function.update_of_ne h4]
            by_cases h5 : p = genClkMode s
            · subst h5; simp
            · rw [Function.update_of_ne h5]
              by_cases h6 : p = genClkMode r
              · subst h6; simp [h5]
              · simp [h1, h2, h3, h4, h5, h6]
  rw [← hcomm]
  apply jwHop_mulVec_zero_sign
  · rw [Function.update_of_ne (hq_disj _ _ _ _ _ _ hjk.symm),
        Function.update_of_ne (hq_disj _ _ _ _ _ _ hjk.symm),
        Function.update_of_ne (hq_ne_c _ _ _ _), Function.update_of_ne (hq_ne_c _ _ _ _),
        encGenState_genQMode]; simp
  · intro _
    rw [Function.update_of_ne (hq_disj _ _ _ _ _ _ hjk.symm),
        Function.update_of_ne (hq_disj _ _ _ _ _ _ hjk.symm),
        Function.update_of_ne (hq_ne_c _ _ _ _), Function.update_of_ne (hq_ne_c _ _ _ _),
        encGenState_genQMode]; simp [hk_ne]
  · intro p hbet
    have hp_lo : 2 * (k.val * (L + 1)) ≤ p.val := by
      rcases hbet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Fin.lt_def, genQMode] at h1 <;> omega
    have hp_hi : p.val < 2 * ((k.val + 1) * (L + 1)) := by
      have h1 := (C.genOf s k).isLt; have h2 := (C.genOf r k).isLt
      rcases hbet with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> simp only [Fin.lt_def, genQMode] at hlt
      · have : 2 * (k.val * (L + 1) + (C.genOf r k).val) + (if x k then 1 else 0) < 2 * ((k.val + 1) * (L + 1)) := by
          cases x k <;> simp <;> nlinarith
        omega
      · have : 2 * (k.val * (L + 1) + (C.genOf s k).val) + (if x k then 1 else 0) < 2 * ((k.val + 1) * (L + 1)) := by
          cases x k <;> simp <;> nlinarith
        omega
    have hp_lt : p.val < 2 * n * (L + 1) := by have hk := k.isLt; nlinarith
    have hp_ne_c : ∀ t, p ≠ genClkMode t := by intro t h; rw [h] at hp_lt; dsimp only [genClkMode] at hp_lt; omega
    have hp_ne_j : ∀ (m : Fin (L + 1)) (rl : Bool), p ≠ genQMode j m rl := by
      intro m rl heq; rw [heq] at hp_lo hp_hi; simp only [genQMode] at hp_lo hp_hi
      have hm := m.isLt
      have h2 : k.val * (L + 1) ≤ j.val * (L + 1) + m.val := by cases rl <;> simp at hp_lo <;> omega
      have h3 : j.val * (L + 1) + m.val < (k.val + 1) * (L + 1) := by cases rl <;> simp at hp_hi <;> omega
      have hlt_jk : ¬ j.val < k.val := by intro h; nlinarith
      have hlt_kj : ¬ k.val < j.val := by intro h; nlinarith
      exact hjk (Fin.ext (by omega))
    rw [Function.update_of_ne (hp_ne_j _ _), Function.update_of_ne (hp_ne_j _ _),
        Function.update_of_ne (hp_ne_c _), Function.update_of_ne (hp_ne_c _)]
    exact encGenState_false_between_same_qubit C r x k _ _ _ _ rfl rfl p hbet

/-- Contribution of a single resonant 2-body monomial `(d_{α1}ᴴ d_{β1})(d_{α2}ᴴ d_{β2})` for a fixed
    adjacent clock transition `r → s`. -/
noncomputable def twoBodyStepTerm {n L : ℕ} (C : ValidBankedCircuit n L)
    (α2 β2 : Fin 10) (r s : Fin (L + 1)) (x : Fin n → Bool) :
    (Fin (fixedImpurityModes n L) → Bool) → ℂ :=
  ∑ j : Fin n, ∑ rail_out : Bool,
    if C.genOf r j ≠ C.genOf s j ∧
       (∀ l : Fin n, l ≠ j → C.genOf r l = C.genOf s l) ∧
       bankOrb (C.bankOf r j) (x j) = β2 ∧
       bankOrb (C.bankOf s j) rail_out = α2
    then ((clkEta C s * clkEta C r * (qubitEta n L) ^ 2 : ℝ) : ℂ) •
      (fockBasisVec (encGenState C s (Function.update x j rail_out))).ofLp
    else 0

lemma bankOrb_ne_clk (b : QBank) (rl : Bool) : bankOrb b rl ≠ 4 ∧ bankOrb b rl ≠ 5 := by
  cases b <;> cases rl <;> decide

/-- Helper: if `circuitEta C β p ≠ 0` and `encGenState C r x p = true` and `β ∈ {4, 5}`,
    then `p = genClkMode r` and `(if r.val % 2 == 0 then 4 else 5) = β`. -/
lemma clk_annihilate_unique {n L : ℕ} (C : ValidBankedCircuit n L)
    (β : Fin 10) (hβ : β = 4 ∨ β = 5)
    (r : Fin (L + 1)) (x : Fin n → Bool) (q : Fin (fixedImpurityModes n L))
    (heta : circuitEta C β q ≠ 0) (hocc : encGenState C r x q = true) :
    q = genClkMode r ∧ (if r.val % 2 == 0 then (4 : Fin 10) else 5) = β := by
  have hch : modeChan C q = β := by
    by_contra hne; exact heta (circuitEta_supp C β q hne)
  have hge : ¬ q.val < 2 * n * (L + 1) := by
    intro hlt
    unfold modeChan at hch; rw [dif_pos hlt] at hch
    by_cases hq : (q.val / 2) / (L + 1) < n
    · rw [dif_pos hq] at hch
      rcases hβ with rfl | rfl
      · exact (bankOrb_ne_clk _ _).1 hch
      · exact (bankOrb_ne_clk _ _).2 hch
    · rw [dif_neg hq] at hch; rcases hβ with rfl | rfl <;> simp at hch
  unfold encGenState at hocc; rw [dif_neg hge] at hocc
  have hq_eq : q = genClkMode r := eq_of_beq hocc
  refine ⟨hq_eq, ?_⟩
  rw [hq_eq, modeChan_genClkMode] at hch; exact hch

/-- Helper: if `circuitEta C α p ≠ 0` and `α ∈ {4, 5}` and `p` is not `genLocMode α`,
    then `p = genClkMode s` with `(if s.val % 2 == 0 then 4 else 5) = α`. -/
lemma clk_create_cases {n L : ℕ} (C : ValidBankedCircuit n L)
    (α : Fin 10) (hα : α = 4 ∨ α = 5) (p : Fin (fixedImpurityModes n L))
    (heta : circuitEta C α p ≠ 0) :
    p = genLocMode α ∨
    ∃ s : Fin (L + 1), p = genClkMode s ∧ (if s.val % 2 == 0 then (4 : Fin 10) else 5) = α := by
  by_cases hloc : p = genLocMode α
  · exact Or.inl hloc
  · right
    have hch : modeChan C p = α := by
      by_contra hne; exact heta (circuitEta_supp C α p hne)
    have hge : ¬ p.val < 2 * n * (L + 1) := by
      intro hlt; unfold modeChan at hch; rw [dif_pos hlt] at hch
      by_cases hq : (p.val / 2) / (L + 1) < n
      · rw [dif_pos hq] at hch
        rcases hα with rfl | rfl
        · exact (bankOrb_ne_clk _ _).1 hch
        · exact (bankOrb_ne_clk _ _).2 hch
      · rw [dif_neg hq] at hch; rcases hα with rfl | rfl <;> simp at hch
    by_cases h2 : p.val < 2 * n * (L + 1) + (L + 1)
    · let s : Fin (L + 1) := ⟨p.val - 2 * n * (L + 1), by omega⟩
      have hp_eq : p = genClkMode s := by apply Fin.ext; simp only [genClkMode, s]; omega
      refine ⟨s, hp_eq, ?_⟩
      rw [hp_eq, modeChan_genClkMode] at hch; exact hch
    · exfalso; apply hloc
      let γ : Fin 10 := ⟨p.val - (2 * n * (L + 1) + (L + 1)), by
        have hp := p.isLt; unfold fixedImpurityModes at hp; omega⟩
      have hp_eq : p = genLocMode γ := by apply Fin.ext; simp only [genLocMode, γ]; omega
      rw [hp_eq, modeChan_genLocMode] at hch; rw [hp_eq, hch]

/-- Helper: if `circuitEta C β q ≠ 0` and `encGenState C r x q = true` and `β ∉ {4, 5}`,
    then `q = genQMode j (C.genOf r j) (x j)` with `bankOrb (C.bankOf r j) (x j) = β`. -/
lemma qubit_annihilate_unique {n L : ℕ} (C : ValidBankedCircuit n L)
    (β : Fin 10) (hβ : β ≠ 4 ∧ β ≠ 5)
    (r : Fin (L + 1)) (x : Fin n → Bool) (q : Fin (fixedImpurityModes n L))
    (heta : circuitEta C β q ≠ 0) (hocc : encGenState C r x q = true) :
    ∃ j : Fin n, q = genQMode j (C.genOf r j) (x j) ∧ bankOrb (C.bankOf r j) (x j) = β := by
  have hch : modeChan C q = β := by
    by_contra hne; exact heta (circuitEta_supp C β q hne)
  have hlt : q.val < 2 * n * (L + 1) := by
    by_contra hge
    unfold encGenState at hocc; rw [dif_neg hge] at hocc
    have hq_eq : q = genClkMode r := eq_of_beq hocc
    rw [hq_eq, modeChan_genClkMode] at hch
    split_ifs at hch
    · exact hβ.1 hch.symm
    · exact hβ.2 hch.symm
  have hq : (q.val / 2) / (L + 1) < n := Nat.div_lt_of_lt_mul (by
    have : q.val / 2 < n * (L + 1) := Nat.div_lt_of_lt_mul (by linarith); linarith)
  let j : Fin n := ⟨(q.val / 2) / (L + 1), hq⟩
  unfold encGenState at hocc; rw [dif_pos hlt, dif_pos hq] at hocc
  simp only [Bool.and_eq_true, beq_iff_eq] at hocc
  have hq_eq : q = genQMode j (C.genOf r j) (x j) := by
    apply Fin.ext; simp only [genQMode, j]
    have hdiv := Nat.div_add_mod (q.val / 2) (L + 1)
    have hmul : (q.val / 2 / (L + 1)) * (L + 1) + (C.genOf r j).val = q.val / 2 := by
      rw [hocc.1, mul_comm]; exact hdiv
    rw [hmul]
    have h2 : q.val % 2 = 0 ∨ q.val % 2 = 1 := by omega
    rcases h2 with h0' | h1'
    · have hxf : x j = false := by rw [hocc.2]; simp [h0']
      rw [hxf]; simp; omega
    · have hxt : x j = true := by rw [hocc.2]; simp [h1']
      rw [hxt]; simp; omega
  refine ⟨j, hq_eq, ?_⟩
  rw [hq_eq, modeChan_genQMode, C.hgenBank_eq] at hch; exact hch

/-- Helper: `genLocMode α1` cannot satisfy a 2-body resonance with `genClkMode r` and `genQMode j (C.genOf r j) _`. -/
lemma locMode_clk_not_res2 {n L : ℕ} (C : ValidBankedCircuit n L)
    (α1 : Fin 10) (hα1 : α1 = 4 ∨ α1 = 5)
    (r : Fin (L + 1)) (j : Fin n) (p2 : Fin (fixedImpurityModes n L))
    (hp2_nc : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5) :
    ¬ ∀ i, (modeLinForm C (genLocMode α1) i - clkLinForm C r i) +
           (modeLinForm C p2 i - unitVec (qVar j (C.genOf r j)) i) = 0 := by
  intro h0
  have hloc := h0 (locVar α1)
  have hclk0 : clkLinForm C r (locVar α1) = 0 := by
    unfold clkLinForm; rw [neg_eq_zero]; refine Finset.sum_eq_zero fun l _ => ?_
    unfold unitVec; simp [(qVar_ne_locVar _ _ α1).symm]
  have hp2_0 : modeLinForm C p2 (locVar α1) = 0 := by
    by_cases h1 : p2.val < 2 * n * (L + 1)
    · unfold modeLinForm; rw [dif_pos h1]
      have hq : (p2.val / 2) / (L + 1) < n := Nat.div_lt_of_lt_mul (by
        have : p2.val / 2 < n * (L + 1) := Nat.div_lt_of_lt_mul (by linarith); linarith)
      rw [dif_pos hq]; unfold unitVec; simp [(qVar_ne_locVar _ _ α1).symm]
    · by_cases h2 : p2.val < 2 * n * (L + 1) + (L + 1)
      · unfold modeLinForm; rw [dif_neg h1, dif_pos h2]
        unfold clkLinForm; rw [neg_eq_zero]; refine Finset.sum_eq_zero fun l _ => ?_
        unfold unitVec; simp [(qVar_ne_locVar _ _ α1).symm]
      · let γ : Fin 10 := ⟨p2.val - (2 * n * (L + 1) + (L + 1)), by
          have hp := p2.isLt; unfold fixedImpurityModes at hp; omega⟩
        have hp_eq : p2 = genLocMode γ := by apply Fin.ext; simp only [genLocMode, γ]; omega
        have hγα : γ ≠ α1 := by
          intro h; rw [hp_eq, h, modeChan_genLocMode] at hp2_nc
          rcases hα1 with rfl | rfl
          · exact hp2_nc.1 rfl
          · exact hp2_nc.2 rfl
        rw [hp_eq, modeLinForm_genLocMode]; unfold unitVec
        have : locVar (n := n) (L := L) α1 ≠ locVar γ := fun h => hγα (locVar_injective h).symm
        simp [this]
  rw [modeLinForm_genLocMode, hclk0, hp2_0] at hloc
  unfold unitVec at hloc; simp [(qVar_ne_locVar _ _ α1).symm] at hloc

/-- **Exact 2-Body Resonant Monomial Action (Clock on Left)** on `|encGenState C r x⟩`. -/
lemma resPart_twoBody_encGenState {n L : ℕ} (C : ValidBankedCircuit n L)
    (k : Fin (fixedImpurityModes n L) → ℕ)
    (hk_2 : ∀ p1 q1 p2 q2,
      ((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i) = 0)
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (α1 β1 α2 β2 : Fin 10)
    (hclk_ch : (α1 = 5 ∧ β1 = 4) ∨ (α1 = 4 ∧ β1 = 5))
    (hα2 : α2 ≠ 4 ∧ α2 ≠ 5) (hβ2 : β2 ≠ 4 ∧ β2 ≠ 5)
    (r : Fin (L + 1)) (x : Fin n → Bool) :
    resPart (fun p => (k p : ℝ) * Δ_det)
      (((dressedAnnihilate (circuitEtaC C α1))ᴴ * dressedAnnihilate (circuitEtaC C β1)) *
       ((dressedAnnihilate (circuitEtaC C α2))ᴴ * dressedAnnihilate (circuitEtaC C β2))) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
    if (if r.val % 2 == 0 then (4 : Fin 10) else 5) = β1 then
      (if hr : r.val < L then twoBodyStepTerm C α2 β2 r ⟨r.val + 1, by omega⟩ x else 0) +
      (if hr : 0 < r.val then twoBodyStepTerm C α2 β2 r ⟨r.val - 1, by omega⟩ x else 0)
    else 0 := by
  set ε : Fin (fixedImpurityModes n L) → ℝ := fun p => (k p : ℝ) * Δ_det
  have hres_iff : ∀ p1 q1 p2 q2,
      (ε p1 - ε q1) + (ε p2 - ε q2) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i) = 0 := by
    intro p1 q1 p2 q2
    rw [← hk_2 p1 q1 p2 q2]
    have hmul : (ε p1 - ε q1) + (ε p2 - ε q2) = ((((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) : ℤ) : ℝ) * Δ_det := by
      dsimp only [ε]; push_cast; ring
    rw [hmul, mul_eq_zero, or_iff_left (ne_of_gt hΔ), Int.cast_eq_zero]
  have hα1_clk : α1 = 4 ∨ α1 = 5 := by rcases hclk_ch with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hβ1_clk : β1 = 4 ∨ β1 = 5 := by rcases hclk_ch with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hα1_ne_β1 : α1 ≠ β1 := by rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rw [resPart_twoBody]
  simp only [Matrix.sum_mulVec]
  -- Collapse q1 to genClkMode r (or 0 if r has wrong parity)
  by_cases hr_par : (if r.val % 2 == 0 then (4 : Fin 10) else 5) = β1
  · rw [if_pos hr_par]
    -- Helper: any term with q1 ≠ genClkMode r vanishes
    have hq1_zero : ∀ p1 q1 p2 q2, q1 ≠ genClkMode r →
        (if (ε p1 - ε q1) + (ε p2 - ε q2) = 0 then
          ((star (circuitEtaC C α1 p1) * circuitEtaC C β1 q1) *
           (star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2)) •
          (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * ((jwAnnihilate p2)ᴴ * jwAnnihilate q2))
        else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp = 0 := by
      intro p1 q1 p2 q2 hq1_ne
      split_ifs with h0
      · rw [Matrix.smul_mulVec]
        by_cases heta : circuitEta C β1 q1 = 0
        · simp [circuitEtaC, heta]
        · by_cases hocc : encGenState C r x q1 = true
          · exact absurd (clk_annihilate_unique C β1 hβ1_clk r x q1 heta hocc).1 hq1_ne
          · have hocc_f : encGenState C r x q1 = false := Bool.eq_false_iff.mpr hocc
            -- Wait: q2 acts first! If q2 is occupied, check if q2 = q1 (impossible since β2 ≠ β1)
            by_cases heta2 : circuitEta C β2 q2 = 0
            · simp [circuitEtaC, heta2]
            · by_cases hocc2 : encGenState C r x q2 = true
              · obtain ⟨j, rfl, _⟩ := qubit_annihilate_unique C β2 hβ2 r x q2 heta2 hocc2
                by_cases heta_p2 : circuitEta C α2 p2 = 0
                · simp [circuitEtaC, heta_p2]
                · have hp2_nc : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5 := by
                    have hch : modeChan C p2 = α2 := by by_contra h; exact heta_p2 (circuitEta_supp C α2 p2 h)
                    rw [hch]; exact hα2
                  have hq1_ch : modeChan C q1 = β1 := by by_contra h; exact heta (circuitEta_supp C β1 q1 h)
                  have hq1_ne_p2 : q1 ≠ p2 := by
                    intro h; rw [h] at hq1_ch; rcases hβ1_clk with rfl | rfl
                    · exact hp2_nc.1 hq1_ch
                    · exact hp2_nc.2 hq1_ch
                  have hq1_ne_q2 : q1 ≠ genQMode j (C.genOf r j) (x j) := by
                    intro h; rw [h, modeChan_genQMode] at hq1_ch
                    rcases hβ1_clk with rfl | rfl
                    · exact (bankOrb_ne_clk _ _).1 hq1_ch
                    · exact (bankOrb_ne_clk _ _).2 hq1_ch
                  -- Apply jwAnnihilate q1 after jwHop p2 q2: q1 is still false!
                  have hann : ((jwAnnihilate p1)ᴴ * jwAnnihilate q1 *
                      ((jwAnnihilate p2)ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j)))) *ᵥ
                      (fockBasisVec (encGenState C r x)).ofLp = 0 := by
                    rw [← Matrix.mulVec_mulVec]
                    -- Compute ((jwAnnihilate p2)ᴴ * jwAnnihilate q2) *ᵥ |b⟩: either 0 or ±|update (update b q2 false) p2 true⟩
                    ext a; rw [Matrix.mulVec, dotProduct]; simp only [Pi.zero_apply]
                    refine Finset.sum_eq_zero fun b _ => ?_
                    by_cases hb : (((jwAnnihilate p2)ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j))) *ᵥ
                        (fockBasisVec (encGenState C r x)).ofLp) b = 0
                    · change _ * (((jwAnnihilate p2)ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j))) *ᵥ (fockBasisVec (encGenState C r x)).ofLp) b = 0
                      rw [hb, mul_zero]
                    · have hbq1 : b q1 = false := by
                        simp only [Matrix.mulVec, dotProduct, fockBasisVec, WithLp.ofLp_toLp,
                          Matrix.mul_apply, Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply] at hb
                        rw [Finset.sum_eq_single (encGenState C r x)] at hb
                        · simp only [↓reduceIte, mul_one] at hb
                          obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
                          have h1 : c = Function.update b p2 false := by
                            by_contra hne; simp [hne] at hc
                          have h2 : c = Function.update (encGenState C r x) (genQMode j (C.genOf r j) (x j)) false := by
                            by_contra hne; simp [hne] at hc
                          have := congrFun (h1.symm.trans h2) q1
                          rwa [Function.update_of_ne hq1_ne_p2, Function.update_of_ne hq1_ne_q2, hocc_f] at this
                        · intro d _ hne; simp [hne]
                        · intro h; exact absurd (Finset.mem_univ _) h
                      have h0' := congrFun (jwHop_mulVec_of_false p1 q1 b hbq1) a
                      simp only [Matrix.mulVec, dotProduct, fockBasisVec, WithLp.ofLp_toLp, Pi.zero_apply] at h0'
                      rw [Finset.sum_eq_single b] at h0'
                      · simp only [↓reduceIte, mul_one] at h0'; rw [h0', zero_mul]
                      · intro d _ hne; simp [hne]
                      · intro h; exact absurd (Finset.mem_univ _) h
                  rw [hann, smul_zero]
              · rw [← Matrix.mulVec_mulVec, jwHop_mulVec_of_false p2 q2 _ (Bool.eq_false_iff.mpr hocc2),
                    Matrix.mulVec_zero, smul_zero]
      · simp only [Matrix.zero_mulVec]
    -- Now reduce the 4-fold sum to s ∈ {r+1, r-1} and (j, rail_out)
    have hsum_q1 : ∀ p1,
        ∑ q1 : Fin (fixedImpurityModes n L), ∑ p2 : Fin (fixedImpurityModes n L), ∑ q2 : Fin (fixedImpurityModes n L),
          (if (ε p1 - ε q1) + (ε p2 - ε q2) = 0 then
            ((star (circuitEtaC C α1 p1) * circuitEtaC C β1 q1) *
             (star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2)) •
            (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * ((jwAnnihilate p2)ᴴ * jwAnnihilate q2))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp =
        ∑ p2 : Fin (fixedImpurityModes n L), ∑ q2 : Fin (fixedImpurityModes n L),
          (if (ε p1 - ε (genClkMode r)) + (ε p2 - ε q2) = 0 then
            ((star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r)) *
             (star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2)) •
            (((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r)) * ((jwAnnihilate p2)ᴴ * jwAnnihilate q2))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp := by
      intro p1
      rw [Finset.sum_eq_single (genClkMode r)]
      · intro q1 _ hq1_ne
        refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ => hq1_zero p1 q1 p2 q2 hq1_ne
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_q1]
    -- Collapse p1: only genClkMode s with s = r+1 or s = r-1 can contribute!
    have hp1_only_adj : ∀ p1 : Fin (fixedImpurityModes n L),
        (∀ hr : r.val < L, p1 ≠ genClkMode ⟨r.val + 1, by omega⟩) →
        (∀ hr : 0 < r.val, p1 ≠ genClkMode ⟨r.val - 1, by omega⟩) →
        ∑ p2 : Fin (fixedImpurityModes n L), ∑ q2 : Fin (fixedImpurityModes n L),
          (if (ε p1 - ε (genClkMode r)) + (ε p2 - ε q2) = 0 then
            ((star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r)) *
             (star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2)) •
            (((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r)) * ((jwAnnihilate p2)ᴴ * jwAnnihilate q2))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp = 0 := by
      intro p1 hne_succ hne_pred
      refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ => ?_
      split_ifs with h0
      · rw [Matrix.smul_mulVec]
        by_cases heta_p1 : circuitEta C α1 p1 = 0
        · simp [circuitEtaC, heta_p1]
        · by_cases heta_p2 : circuitEta C α2 p2 = 0
          · simp [circuitEtaC, heta_p2]
          · by_cases heta_q2 : circuitEta C β2 q2 = 0
            · simp [circuitEtaC, heta_q2]
            · by_cases hocc2 : encGenState C r x q2 = true
              · exfalso
                obtain ⟨j, rfl, _⟩ := qubit_annihilate_unique C β2 hβ2 r x q2 heta_q2 hocc2
                have hp2_nc : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5 := by
                  have hch : modeChan C p2 = α2 := by by_contra h; exact heta_p2 (circuitEta_supp C α2 p2 h)
                  rw [hch]; exact hα2
                have hlin := (hres_iff p1 (genClkMode r) p2 (genQMode j (C.genOf r j) (x j))).mp h0
                simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
                rcases clk_create_cases C α1 hα1_clk p1 heta_p1 with rfl | ⟨s, rfl, hs_par⟩
                · exact locMode_clk_not_res2 C α1 hα1_clk r j p2 hp2_nc hlin
                · simp_rw [modeLinForm_genClkMode] at hlin
                  have hpar : r.val % 2 ≠ s.val % 2 := by
                    intro heq; apply hα1_ne_β1
                    rw [← hs_par, ← hr_par, heq]
                  obtain ⟨hadj, _, _, _⟩ := resonant_2body_unique C r s hpar j p2 hp2_nc hlin
                  rcases hadj with hs | hr
                  · have hlt : r.val < L := by omega
                    exact hne_succ hlt (by congr 1; exact Fin.ext hs)
                  · have hgt : 0 < r.val := by omega
                    exact hne_pred hgt (by congr 1; apply Fin.ext; dsimp only; omega)
              · rw [← Matrix.mulVec_mulVec, jwHop_mulVec_of_false p2 q2 _ (Bool.eq_false_iff.mpr hocc2),
                    Matrix.mulVec_zero, smul_zero]
      · simp
    -- Evaluate for any adjacent s (r+1 or r-1): inner sum over p2, q2 equals twoBodyStepTerm C α2 β2 r s x!
    have hadj_eval : ∀ (s : Fin (L + 1)), (s.val = r.val + 1 ∨ r.val = s.val + 1) →
        ∑ p2 : Fin (fixedImpurityModes n L), ∑ q2 : Fin (fixedImpurityModes n L),
          (if (ε (genClkMode s) - ε (genClkMode r)) + (ε p2 - ε q2) = 0 then
            ((star (circuitEtaC C α1 (genClkMode s)) * circuitEtaC C β1 (genClkMode r)) *
             (star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2)) •
            (((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)) *
             ((jwAnnihilate p2)ᴴ * jwAnnihilate q2))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp =
        twoBodyStepTerm C α2 β2 r s x := by
      intro s hadj
      have hpar : r.val % 2 ≠ s.val % 2 := by omega
      have hrs : r ≠ s := fun h => hpar (by rw [h])
      have hs_par : (if s.val % 2 == 0 then (4 : Fin 10) else 5) = α1 := by
        have h1 : (r.val % 2 == 0) = true ∨ (r.val % 2 == 0) = false := Bool.eq_false_or_eq_true _
        rcases h1 with hr0 | hr1
        · have hs1 : (s.val % 2 == 0) = false := by simp at hr0 ⊢; omega
          rw [hr0] at hr_par; simp at hr_par; rw [hs1]; simp
          rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · cases hr_par
        · have hs0 : (s.val % 2 == 0) = true := by simp at hr1 ⊢; omega
          rw [hr1] at hr_par; simp at hr_par; rw [hs0]; simp
          rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · cases hr_par
          · rfl
      -- Swap sum order: ∑ q2, ∑ p2
      rw [Finset.sum_comm]
      -- Collapse q2 to {genQMode j (C.genOf r j) (x j) | j : Fin n}
      let fQ : Fin n → Fin (fixedImpurityModes n L) := fun j => genQMode j (C.genOf r j) (x j)
      have hfQ_inj : Set.InjOn fQ (Finset.univ : Finset (Fin n)) := fun j1 _ j2 _ h => (genQMode_inj h).1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fQ))]
      · rw [Finset.sum_image hfQ_inj]
        unfold twoBodyStepTerm
        refine Finset.sum_congr rfl fun j _ => ?_
        -- Collapse p2 to {genQMode j (C.genOf s j) rail_out | rail_out : Bool}
        let fP : Bool → Fin (fixedImpurityModes n L) := fun rl => genQMode j (C.genOf s j) rl
        have hfP_inj : Set.InjOn fP (Finset.univ : Finset Bool) := fun r1 _ r2 _ h => (genQMode_inj h).2.2
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fP))]
        · rw [Finset.sum_image hfP_inj]
          refine Finset.sum_congr rfl fun rail_out _ => ?_
          dsimp only [fQ, fP]
          -- Check resonance condition & overlap values
          by_cases hcond : C.genOf r j ≠ C.genOf s j ∧
              (∀ l : Fin n, l ≠ j → C.genOf r l = C.genOf s l) ∧
              bankOrb (C.bankOf r j) (x j) = β2 ∧
              bankOrb (C.bankOf s j) rail_out = α2
          · obtain ⟨hj_ne, hother, hbr, hbs⟩ := hcond
            have hlin0 : ∀ i, (modeLinForm C (genClkMode s) i - modeLinForm C (genClkMode r) i) +
                (modeLinForm C (genQMode j (C.genOf s j) rail_out) i -
                 modeLinForm C (genQMode j (C.genOf r j) (x j)) i) = 0 := by
              intro i
              rw [modeLinForm_genClkMode, modeLinForm_genClkMode, modeLinForm_genQMode, modeLinForm_genQMode]
              unfold clkLinForm
              have hdiff : (- ∑ l : Fin n, unitVec (qVar l (C.genOf s l)) i) -
                  (- ∑ l : Fin n, unitVec (qVar l (C.genOf r l)) i) =
                  ∑ l : Fin n, (unitVec (qVar l (C.genOf r l)) i - unitVec (qVar l (C.genOf s l)) i) := by
                rw [Finset.sum_sub_distrib]; ring
              rw [hdiff, Finset.sum_eq_single j]
              · ring
              · intro l _ hlj; rw [hother l hlj, sub_self]
              · intro h; exact absurd (Finset.mem_univ j) h
            rw [if_pos ((hres_iff _ _ _ _).mpr hlin0), if_pos ⟨hj_ne, hother, hbr, hbs⟩, Matrix.smul_mulVec]
            rw [jwHop_2body_encGenState C r s x j rail_out hrs hj_ne hother]
            congr 1
            simp only [circuitEtaC, circuitEta_genClkMode, circuitEta_genQMode,
              hs_par, hr_par, C.hgenBank_eq, hbr, hbs, ↓reduceIte, star_def, Complex.conj_ofReal]
            push_cast; ring
          · rw [if_neg hcond]
            split_ifs with h0
            · rw [Matrix.smul_mulVec]
              by_cases hbr : bankOrb (C.bankOf r j) (x j) = β2
              · by_cases hbs : bankOrb (C.bankOf s j) rail_out = α2
                · exfalso
                  have hlin := (hres_iff _ _ _ _).mp h0
                  simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
                  have hp2_nc : modeChan C (genQMode j (C.genOf s j) rail_out) ≠ 4 ∧
                      modeChan C (genQMode j (C.genOf s j) rail_out) ≠ 5 := by
                    rw [modeChan_genQMode, C.hgenBank_eq, hbs]; exact hα2
                  have hlin' : ∀ i, (clkLinForm C s i - clkLinForm C r i) +
                      (modeLinForm C (genQMode j (C.genOf s j) rail_out) i -
                       unitVec (qVar j (C.genOf r j)) i) = 0 := by
                    intro i; rw [modeLinForm_genQMode]; exact hlin i
                  obtain ⟨_, _, hj_ne, hother⟩ := resonant_2body_unique C r s hpar j _ hp2_nc hlin'
                  exact hcond ⟨hj_ne, hother, hbr, hbs⟩
                · simp [circuitEtaC, circuitEta_genQMode, C.hgenBank_eq, hbs]
              · simp [circuitEtaC, circuitEta_genQMode, C.hgenBank_eq, hbr]
            · simp
        · intro p2 _ hp2_not
          split_ifs with h0
          · rw [Matrix.smul_mulVec]
            by_cases heta_p2 : circuitEta C α2 p2 = 0
            · simp [circuitEtaC, heta_p2]
            · exfalso
              have hp2_nc : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5 := by
                have hch : modeChan C p2 = α2 := by by_contra h; exact heta_p2 (circuitEta_supp C α2 p2 h)
                rw [hch]; exact hα2
              have hlin := (hres_iff _ _ _ _).mp h0
              dsimp only [fQ] at hlin
              simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
              obtain ⟨_, ⟨rl, rfl⟩, _, _⟩ := resonant_2body_unique C r s hpar j p2 hp2_nc hlin
              exact hp2_not (Finset.mem_image.mpr ⟨rl, Finset.mem_univ rl, rfl⟩)
          · simp
      · intro q2 _ hq2_not
        refine Finset.sum_eq_zero fun p2 _ => ?_
        split_ifs with h0
        · rw [Matrix.smul_mulVec]
          by_cases heta_q2 : circuitEta C β2 q2 = 0
          · simp [circuitEtaC, heta_q2]
          · by_cases hocc2 : encGenState C r x q2 = true
            · exfalso
              obtain ⟨j, rfl, _⟩ := qubit_annihilate_unique C β2 hβ2 r x q2 heta_q2 hocc2
              exact hq2_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
            · rw [← Matrix.mulVec_mulVec, jwHop_mulVec_of_false p2 q2 _ (Bool.eq_false_iff.mpr hocc2),
                  Matrix.mulVec_zero, smul_zero]
        · simp
    -- Finally split the outer sum over p1 into {genClkMode (r+1), genClkMode (r-1)}!
    by_cases hlt : r.val < L
    · by_cases hgt : 0 < r.val
      · let s1 : Fin (L + 1) := ⟨r.val + 1, by omega⟩
        let s2 : Fin (L + 1) := ⟨r.val - 1, by omega⟩
        have hne12 : genClkMode (n := n) (L := L) s1 ≠ genClkMode s2 := by
          intro h; have := congrArg Fin.val h; dsimp only [genClkMode, s1, s2] at this; omega
        rw [← Finset.sum_subset (Finset.subset_univ ({genClkMode s1, genClkMode s2} : Finset _))]
        · rw [Finset.sum_pair hne12, dif_pos hlt, dif_pos hgt]
          rw [hadj_eval s1 (Or.inl rfl), hadj_eval s2 (Or.inr (by dsimp [s2]; omega))]
        · intro p1 _ hp1_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp1_not
          exact hp1_only_adj p1 (fun _ => hp1_not.1) (fun _ => hp1_not.2)
      · let s1 : Fin (L + 1) := ⟨r.val + 1, by omega⟩
        rw [Finset.sum_eq_single (genClkMode s1)]
        · rw [dif_pos hlt, dif_neg hgt, add_zero, hadj_eval s1 (Or.inl rfl)]
        · intro p1 _ hp1_ne
          exact hp1_only_adj p1 (fun _ => hp1_ne) (fun h => absurd h hgt)
        · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hgt : 0 < r.val
      · let s2 : Fin (L + 1) := ⟨r.val - 1, by omega⟩
        rw [Finset.sum_eq_single (genClkMode s2)]
        · rw [dif_neg hlt, dif_pos hgt, zero_add, hadj_eval s2 (Or.inr (by dsimp [s2]; omega))]
        · intro p1 _ hp1_ne
          exact hp1_only_adj p1 (fun h => absurd h hlt) (fun _ => hp1_ne)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hlt, dif_neg hgt, add_zero]
        refine Finset.sum_eq_zero fun p1 _ => hp1_only_adj p1 (fun h => absurd h hlt) (fun h => absurd h hgt)
  · rw [if_neg hr_par]
    -- Every term has q1 = genClkMode r with wrong parity → 0!
    refine Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun q1 _ =>
      Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ => ?_
    split_ifs with h0
    · rw [Matrix.smul_mulVec]
      by_cases heta : circuitEta C β1 q1 = 0
      · simp [circuitEtaC, heta]
      · by_cases hocc : encGenState C r x q1 = true
        · exact absurd (clk_annihilate_unique C β1 hβ1_clk r x q1 heta hocc).2 hr_par
        · have hocc_f : encGenState C r x q1 = false := Bool.eq_false_iff.mpr hocc
          by_cases heta2 : circuitEta C β2 q2 = 0
          · simp [circuitEtaC, heta2]
          · by_cases hocc2 : encGenState C r x q2 = true
            · obtain ⟨j, rfl, _⟩ := qubit_annihilate_unique C β2 hβ2 r x q2 heta2 hocc2
              by_cases heta_p2 : circuitEta C α2 p2 = 0
              · simp [circuitEtaC, heta_p2]
              · have hp2_nc : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5 := by
                  have hch : modeChan C p2 = α2 := by by_contra h; exact heta_p2 (circuitEta_supp C α2 p2 h)
                  rw [hch]; exact hα2
                have hq1_ch : modeChan C q1 = β1 := by by_contra h; exact heta (circuitEta_supp C β1 q1 h)
                have hq1_ne_p2 : q1 ≠ p2 := by
                  intro h; rw [h] at hq1_ch; rcases hβ1_clk with rfl | rfl
                  · exact hp2_nc.1 hq1_ch
                  · exact hp2_nc.2 hq1_ch
                have hq1_ne_q2 : q1 ≠ genQMode j (C.genOf r j) (x j) := by
                  intro h; rw [h, modeChan_genQMode] at hq1_ch
                  rcases hβ1_clk with rfl | rfl
                  · exact (bankOrb_ne_clk _ _).1 hq1_ch
                  · exact (bankOrb_ne_clk _ _).2 hq1_ch
                have hann : ((jwAnnihilate p1)ᴴ * jwAnnihilate q1 *
                    ((jwAnnihilate p2)ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j)))) *ᵥ
                    (fockBasisVec (encGenState C r x)).ofLp = 0 := by
                  rw [← Matrix.mulVec_mulVec]
                  ext a; rw [Matrix.mulVec, dotProduct]; simp only [Pi.zero_apply]
                  refine Finset.sum_eq_zero fun b _ => ?_
                  by_cases hb : (((jwAnnihilate p2)ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j))) *ᵥ
                      (fockBasisVec (encGenState C r x)).ofLp) b = 0
                  · change _ * (((jwAnnihilate p2)ᴴ * jwAnnihilate (genQMode j (C.genOf r j) (x j))) *ᵥ (fockBasisVec (encGenState C r x)).ofLp) b = 0
                    rw [hb, mul_zero]
                  · have hbq1 : b q1 = false := by
                      simp only [Matrix.mulVec, dotProduct, fockBasisVec, WithLp.ofLp_toLp,
                        Matrix.mul_apply, Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply] at hb
                      rw [Finset.sum_eq_single (encGenState C r x)] at hb
                      · simp only [↓reduceIte, mul_one] at hb
                        obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
                        have h1 : c = Function.update b p2 false := by by_contra hne; simp [hne] at hc
                        have h2 : c = Function.update (encGenState C r x) (genQMode j (C.genOf r j) (x j)) false := by
                          by_contra hne; simp [hne] at hc
                        have := congrFun (h1.symm.trans h2) q1
                        rwa [Function.update_of_ne hq1_ne_p2, Function.update_of_ne hq1_ne_q2, hocc_f] at this
                      · intro d _ hne; simp [hne]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    have h0' := congrFun (jwHop_mulVec_of_false p1 q1 b hbq1) a
                    simp only [Matrix.mulVec, dotProduct, fockBasisVec, WithLp.ofLp_toLp, Pi.zero_apply] at h0'
                    rw [Finset.sum_eq_single b] at h0'
                    · simp only [↓reduceIte, mul_one] at h0'; rw [h0', zero_mul]
                    · intro d _ hne; simp [hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                rw [hann, smul_zero]
            · rw [← Matrix.mulVec_mulVec, jwHop_mulVec_of_false p2 q2 _ (Bool.eq_false_iff.mpr hocc2),
                  Matrix.mulVec_zero, smul_zero]
    · simp


/-- Helper: if `M |b0⟩` is supported only on states `b` with `b q1 = false`,
    then `(c_{p1}† c_{q1}) M |b0⟩ = 0`. -/
lemma jwHop_mulVec_of_false_after {N : ℕ} (p1 q1 : Fin N)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (b0 : Fin N → Bool)
    (hkeep : ∀ b, (M *ᵥ (fockBasisVec b0).ofLp) b ≠ 0 → b q1 = false) :
    (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * M) *ᵥ (fockBasisVec b0).ofLp = 0 := by
  rw [← Matrix.mulVec_mulVec]
  ext a; rw [Matrix.mulVec, dotProduct]; simp only [Pi.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : (M *ᵥ (fockBasisVec b0).ofLp) b = 0
  · change _ * (M *ᵥ (fockBasisVec b0).ofLp) b = 0; rw [hb, mul_zero]
  · have hbq1 : b q1 = false := hkeep b hb
    have h0' := congrFun (jwHop_mulVec_of_false p1 q1 b hbq1) a
    simp only [Matrix.mulVec, dotProduct, fockBasisVec, WithLp.ofLp_toLp, Pi.zero_apply] at h0'
    rw [Finset.sum_eq_single b] at h0'
    · simp only [↓reduceIte, mul_one] at h0'; rw [h0', zero_mul]
    · intro d _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: a hopping operator `c_p† c_q` preserves `b r = false` whenever `r ≠ p` and `r ≠ q`. -/
lemma jwHop_support_keep_false {N : ℕ} (p q r : Fin N) (hrp : r ≠ p) (hrq : r ≠ q)
    (v : (Fin N → Bool) → ℂ) (hv : ∀ b, v b ≠ 0 → b r = false)
    (a : Fin N → Bool) (ha : (((jwAnnihilate p)ᴴ * jwAnnihilate q) *ᵥ v) a ≠ 0) :
    a r = false := by
  rw [Matrix.mulVec, dotProduct] at ha
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have h1 : ((jwAnnihilate p)ᴴ * jwAnnihilate q) a b ≠ 0 := left_ne_zero_of_mul hb
  have h2 : v b ≠ 0 := right_ne_zero_of_mul hb
  have hbr : b r = false := hv b h2
  rw [Matrix.mul_apply] at h1
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  simp only [Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply] at hc
  have hc1 : c = Function.update a p false := by by_contra hne; simp [hne] at hc
  have hc2 : c = Function.update b q false := by by_contra hne; simp [hne] at hc
  have := congrFun (hc1.symm.trans hc2) r
  rwa [Function.update_of_ne hrp, Function.update_of_ne hrq, hbr] at this

/-- Helper: `(fockBasisVec b0).ofLp b ≠ 0` implies `b = b0`. -/
lemma fockBasisVec_support {N : ℕ} (b0 b : Fin N → Bool)
    (h : (fockBasisVec b0).ofLp b ≠ 0) : b = b0 := by
  by_contra hne; simp [fockBasisVec, hne] at h

/-- **Exact 2-Body Resonant Monomial Action (Clock on Right)** on `|encGenState C r x⟩`. -/
lemma resPart_twoBody_right_encGenState {n L : ℕ} (C : ValidBankedCircuit n L)
    (k : Fin (fixedImpurityModes n L) → ℕ)
    (hk_2 : ∀ p1 q1 p2 q2,
      ((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i) = 0)
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (α1 β1 α2 β2 : Fin 10)
    (hclk_ch : (α1 = 5 ∧ β1 = 4) ∨ (α1 = 4 ∧ β1 = 5))
    (hα2 : α2 ≠ 4 ∧ α2 ≠ 5) (hβ2 : β2 ≠ 4 ∧ β2 ≠ 5)
    (r : Fin (L + 1)) (x : Fin n → Bool) :
    resPart (fun p => (k p : ℝ) * Δ_det)
      (((dressedAnnihilate (circuitEtaC C α2))ᴴ * dressedAnnihilate (circuitEtaC C β2)) *
       ((dressedAnnihilate (circuitEtaC C α1))ᴴ * dressedAnnihilate (circuitEtaC C β1))) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
    if (if r.val % 2 == 0 then (4 : Fin 10) else 5) = β1 then
      (if hr : r.val < L then twoBodyStepTerm C α2 β2 r ⟨r.val + 1, by omega⟩ x else 0) +
      (if hr : 0 < r.val then twoBodyStepTerm C α2 β2 r ⟨r.val - 1, by omega⟩ x else 0)
    else 0 := by
  set ε : Fin (fixedImpurityModes n L) → ℝ := fun p => (k p : ℝ) * Δ_det
  have hres_iff : ∀ p1 q1 p2 q2,
      (ε p2 - ε q2) + (ε p1 - ε q1) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i) = 0 := by
    intro p1 q1 p2 q2
    rw [add_comm, ← hk_2 p1 q1 p2 q2]
    have hmul : (ε p1 - ε q1) + (ε p2 - ε q2) = ((((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) : ℤ) : ℝ) * Δ_det := by
      dsimp only [ε]; push_cast; ring
    rw [hmul, mul_eq_zero, or_iff_left (ne_of_gt hΔ), Int.cast_eq_zero]
  have hα1_clk : α1 = 4 ∨ α1 = 5 := by rcases hclk_ch with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hβ1_clk : β1 = 4 ∨ β1 = 5 := by rcases hclk_ch with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hα1_ne_β1 : α1 ≠ β1 := by rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rw [resPart_twoBody]
  simp only [Matrix.sum_mulVec]
  -- Helper: if q2 is not occupied in encGenState C r x, the term vanishes (since q2 ≠ p1, q1)
  have hq2_false_zero : ∀ p2 q2 p1 q1,
      circuitEta C α1 p1 ≠ 0 → circuitEta C β1 q1 ≠ 0 → circuitEta C β2 q2 ≠ 0 →
      encGenState C r x q2 = false →
      (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1)) *ᵥ
        (fockBasisVec (encGenState C r x)).ofLp = 0 := by
    intro p2 q2 p1 q1 hp1 hq1 hq2 hocc_f
    have hch_p1 : modeChan C p1 = α1 := by by_contra h; exact hp1 (circuitEta_supp C α1 p1 h)
    have hch_q1 : modeChan C q1 = β1 := by by_contra h; exact hq1 (circuitEta_supp C β1 q1 h)
    have hch_q2 : modeChan C q2 = β2 := by by_contra h; exact hq2 (circuitEta_supp C β2 q2 h)
    have hq2_ne_p1 : q2 ≠ p1 := by
      intro h; rw [h, hch_p1] at hch_q2; rcases hα1_clk with rfl | rfl
      · exact hβ2.1 hch_q2.symm
      · exact hβ2.2 hch_q2.symm
    have hq2_ne_q1 : q2 ≠ q1 := by
      intro h; rw [h, hch_q1] at hch_q2; rcases hβ1_clk with rfl | rfl
      · exact hβ2.1 hch_q2.symm
      · exact hβ2.2 hch_q2.symm
    apply jwHop_mulVec_of_false_after
    intro b hb
    exact jwHop_support_keep_false p1 q1 q2 hq2_ne_p1 hq2_ne_q1 _
      (fun d hd => by rw [fockBasisVec_support _ _ hd]; exact hocc_f) b hb
  by_cases hr_par : (if r.val % 2 == 0 then (4 : Fin 10) else 5) = β1
  · rw [if_pos hr_par]
    -- Collapse q1 to genClkMode r directly (q1 acts first on the right!)
    have hsum_q1 : ∀ p2 q2 p1,
        ∑ q1 : Fin (fixedImpurityModes n L),
          (if (ε p2 - ε q2) + (ε p1 - ε q1) = 0 then
            ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
             (star (circuitEtaC C α1 p1) * circuitEtaC C β1 q1)) •
            (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp =
        (if (ε p2 - ε q2) + (ε p1 - ε (genClkMode r)) = 0 then
          ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
           (star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r))) •
          (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r)))
        else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp := by
      intro p2 q2 p1
      rw [Finset.sum_eq_single (genClkMode r)]
      · intro q1 _ hq1_ne
        split_ifs with h0
        · rw [Matrix.smul_mulVec]
          by_cases heta : circuitEta C β1 q1 = 0
          · simp [circuitEtaC, heta]
          · by_cases hocc : encGenState C r x q1 = true
            · exact absurd (clk_annihilate_unique C β1 hβ1_clk r x q1 heta hocc).1 hq1_ne
            · rw [← Matrix.mulVec_mulVec, jwHop_mulVec_of_false p1 q1 _ (Bool.eq_false_iff.mpr hocc),
                  Matrix.mulVec_zero, smul_zero]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_q1]
    -- Move p1 to the outermost sum!
    rw [Finset.sum_comm]
    have hswap2 : ∀ q2 : Fin (fixedImpurityModes n L),
        (∑ p2 : Fin (fixedImpurityModes n L), ∑ p1 : Fin (fixedImpurityModes n L),
          (if (ε p2 - ε q2) + (ε p1 - ε (genClkMode r)) = 0 then
            ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
             (star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r))) •
            (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r)))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp) =
        ∑ p1 : Fin (fixedImpurityModes n L), ∑ p2 : Fin (fixedImpurityModes n L),
          (if (ε p2 - ε q2) + (ε p1 - ε (genClkMode r)) = 0 then
            ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
             (star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r))) •
            (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r)))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp := fun _ => Finset.sum_comm
    simp_rw [hswap2]
    -- Wait: after moving p1 out, outer sum is ∑ p1, ∑ p2, ∑ q2 (or ∑ p1, ∑ q2, ∑ p2).
    -- Let's collapse p1 to {genClkMode (r+1), genClkMode (r-1)}!
    have hp1_only_adj : ∀ p1 : Fin (fixedImpurityModes n L),
        (∀ hr : r.val < L, p1 ≠ genClkMode ⟨r.val + 1, by omega⟩) →
        (∀ hr : 0 < r.val, p1 ≠ genClkMode ⟨r.val - 1, by omega⟩) →
        ∑ q2 : Fin (fixedImpurityModes n L), ∑ p2 : Fin (fixedImpurityModes n L),
          (if (ε p2 - ε q2) + (ε p1 - ε (genClkMode r)) = 0 then
            ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
             (star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r))) •
            (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r)))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp = 0 := by
      intro p1 hne_succ hne_pred
      refine Finset.sum_eq_zero fun q2 _ => Finset.sum_eq_zero fun p2 _ => ?_
      split_ifs with h0
      · rw [Matrix.smul_mulVec]
        by_cases heta_p1 : circuitEta C α1 p1 = 0
        · simp [circuitEtaC, heta_p1]
        · by_cases heta_q1 : circuitEta C β1 (genClkMode r) = 0
          · simp [circuitEtaC, heta_q1]
          · by_cases heta_p2 : circuitEta C α2 p2 = 0
            · simp [circuitEtaC, heta_p2]
            · by_cases heta_q2 : circuitEta C β2 q2 = 0
              · simp [circuitEtaC, heta_q2]
              · by_cases hocc2 : encGenState C r x q2 = true
                · exfalso
                  obtain ⟨j, rfl, _⟩ := qubit_annihilate_unique C β2 hβ2 r x q2 heta_q2 hocc2
                  have hp2_nc : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5 := by
                    have hch : modeChan C p2 = α2 := by by_contra h; exact heta_p2 (circuitEta_supp C α2 p2 h)
                    rw [hch]; exact hα2
                  have hlin := (hres_iff p1 (genClkMode r) p2 (genQMode j (C.genOf r j) (x j))).mp h0
                  simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
                  rcases clk_create_cases C α1 hα1_clk p1 heta_p1 with rfl | ⟨s, rfl, hs_par⟩
                  · exact locMode_clk_not_res2 C α1 hα1_clk r j p2 hp2_nc hlin
                  · simp_rw [modeLinForm_genClkMode] at hlin
                    have hpar : r.val % 2 ≠ s.val % 2 := by
                      intro heq; apply hα1_ne_β1; rw [← hs_par, ← hr_par, heq]
                    obtain ⟨hadj, _, _, _⟩ := resonant_2body_unique C r s hpar j p2 hp2_nc hlin
                    rcases hadj with hs | hr
                    · exact hne_succ (by omega) (by congr 1; apply Fin.ext; exact hs)
                    · exact hne_pred (by omega) (by congr 1; apply Fin.ext; dsimp only; omega)
                · rw [hq2_false_zero p2 q2 p1 (genClkMode r) heta_p1 heta_q1 heta_q2 (Bool.eq_false_iff.mpr hocc2), smul_zero]
      · simp
    have hadj_eval : ∀ (s : Fin (L + 1)), (s.val = r.val + 1 ∨ r.val = s.val + 1) →
        ∑ q2 : Fin (fixedImpurityModes n L), ∑ p2 : Fin (fixedImpurityModes n L),
          (if (ε p2 - ε q2) + (ε (genClkMode s) - ε (genClkMode r)) = 0 then
            ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
             (star (circuitEtaC C α1 (genClkMode s)) * circuitEtaC C β1 (genClkMode r))) •
            (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) *
             ((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp =
        twoBodyStepTerm C α2 β2 r s x := by
      intro s hadj
      have hpar : r.val % 2 ≠ s.val % 2 := by rcases hadj with h | h <;> omega
      have hrs : r ≠ s := fun h => hpar (by rw [h])
      have hs_par : (if s.val % 2 == 0 then (4 : Fin 10) else 5) = α1 := by
        have h1 : (r.val % 2 == 0) = true ∨ (r.val % 2 == 0) = false := Bool.eq_false_or_eq_true _
        rcases h1 with hr0 | hr1
        · have hs1 : (s.val % 2 == 0) = false := by simp at hr0 ⊢; omega
          rw [hr0] at hr_par; simp at hr_par; rw [hs1]; simp
          rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · cases hr_par
        · have hs0 : (s.val % 2 == 0) = true := by simp at hr1 ⊢; omega
          rw [hr1] at hr_par; simp at hr_par; rw [hs0]; simp
          rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · cases hr_par
          · rfl
      let fQ : Fin n → Fin (fixedImpurityModes n L) := fun j => genQMode j (C.genOf r j) (x j)
      have hfQ_inj : Set.InjOn fQ (Finset.univ : Finset (Fin n)) := fun j1 _ j2 _ h => (genQMode_inj h).1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fQ))]
      · rw [Finset.sum_image hfQ_inj]
        unfold twoBodyStepTerm
        refine Finset.sum_congr rfl fun j _ => ?_
        let fP : Bool → Fin (fixedImpurityModes n L) := fun rl => genQMode j (C.genOf s j) rl
        have hfP_inj : Set.InjOn fP (Finset.univ : Finset Bool) := fun r1 _ r2 _ h => (genQMode_inj h).2.2
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fP))]
        · rw [Finset.sum_image hfP_inj]
          refine Finset.sum_congr rfl fun rail_out _ => ?_
          dsimp only [fQ, fP]
          by_cases hcond : C.genOf r j ≠ C.genOf s j ∧
              (∀ l : Fin n, l ≠ j → C.genOf r l = C.genOf s l) ∧
              bankOrb (C.bankOf r j) (x j) = β2 ∧
              bankOrb (C.bankOf s j) rail_out = α2
          · obtain ⟨hj_ne, hother, hbr, hbs⟩ := hcond
            have hlin0 : ∀ i, (modeLinForm C (genClkMode s) i - modeLinForm C (genClkMode r) i) +
                (modeLinForm C (genQMode j (C.genOf s j) rail_out) i -
                 modeLinForm C (genQMode j (C.genOf r j) (x j)) i) = 0 := by
              intro i
              rw [modeLinForm_genClkMode, modeLinForm_genClkMode, modeLinForm_genQMode, modeLinForm_genQMode]
              unfold clkLinForm
              have hdiff : (- ∑ l : Fin n, unitVec (qVar l (C.genOf s l)) i) -
                  (- ∑ l : Fin n, unitVec (qVar l (C.genOf r l)) i) =
                  ∑ l : Fin n, (unitVec (qVar l (C.genOf r l)) i - unitVec (qVar l (C.genOf s l)) i) := by
                rw [Finset.sum_sub_distrib]; ring
              rw [hdiff, Finset.sum_eq_single j]
              · ring
              · intro l _ hlj; rw [hother l hlj, sub_self]
              · intro h; exact absurd (Finset.mem_univ j) h
            rw [if_pos ((hres_iff _ _ _ _).mpr hlin0), if_pos ⟨hj_ne, hother, hbr, hbs⟩, Matrix.smul_mulVec]
            rw [jwHop_2body_right_encGenState C r s x j rail_out hrs hj_ne hother]
            congr 1
            simp only [circuitEtaC, circuitEta_genClkMode, circuitEta_genQMode,
              hs_par, hr_par, C.hgenBank_eq, hbr, hbs, ↓reduceIte, star_def, Complex.conj_ofReal]
            push_cast; ring
          · rw [if_neg hcond]
            split_ifs with h0
            · rw [Matrix.smul_mulVec]
              by_cases hbr : bankOrb (C.bankOf r j) (x j) = β2
              · by_cases hbs : bankOrb (C.bankOf s j) rail_out = α2
                · exfalso
                  have hlin := (hres_iff _ _ _ _).mp h0
                  simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
                  have hp2_nc : modeChan C (genQMode j (C.genOf s j) rail_out) ≠ 4 ∧
                      modeChan C (genQMode j (C.genOf s j) rail_out) ≠ 5 := by
                    rw [modeChan_genQMode, C.hgenBank_eq, hbs]; exact hα2
                  have hlin' : ∀ i, (clkLinForm C s i - clkLinForm C r i) +
                      (modeLinForm C (genQMode j (C.genOf s j) rail_out) i -
                       unitVec (qVar j (C.genOf r j)) i) = 0 := by
                    intro i; rw [modeLinForm_genQMode]; exact hlin i
                  obtain ⟨_, _, hj_ne, hother⟩ := resonant_2body_unique C r s hpar j _ hp2_nc hlin'
                  exact hcond ⟨hj_ne, hother, hbr, hbs⟩
                · simp [circuitEtaC, circuitEta_genQMode, C.hgenBank_eq, hbs]
              · simp [circuitEtaC, circuitEta_genQMode, C.hgenBank_eq, hbr]
            · simp
        · intro p2 _ hp2_not
          split_ifs with h0
          · rw [Matrix.smul_mulVec]
            by_cases heta_p2 : circuitEta C α2 p2 = 0
            · simp [circuitEtaC, heta_p2]
            · exfalso
              have hp2_nc : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5 := by
                have hch : modeChan C p2 = α2 := by by_contra h; exact heta_p2 (circuitEta_supp C α2 p2 h)
                rw [hch]; exact hα2
              have hlin := (hres_iff _ _ _ _).mp h0
              dsimp only [fQ] at hlin
              simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
              obtain ⟨_, ⟨rl, rfl⟩, _, _⟩ := resonant_2body_unique C r s hpar j p2 hp2_nc hlin
              exact hp2_not (Finset.mem_image.mpr ⟨rl, Finset.mem_univ rl, rfl⟩)
          · simp
      · intro q2 _ hq2_not
        refine Finset.sum_eq_zero fun p2 _ => ?_
        split_ifs with h0
        · rw [Matrix.smul_mulVec]
          by_cases heta_p1 : circuitEta C α1 (genClkMode s) = 0
          · simp [circuitEtaC, heta_p1]
          · by_cases heta_q1 : circuitEta C β1 (genClkMode r) = 0
            · simp [circuitEtaC, heta_q1]
            · by_cases heta_q2 : circuitEta C β2 q2 = 0
              · simp [circuitEtaC, heta_q2]
              · by_cases hocc2 : encGenState C r x q2 = true
                · exfalso
                  obtain ⟨j, rfl, _⟩ := qubit_annihilate_unique C β2 hβ2 r x q2 heta_q2 hocc2
                  exact hq2_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
                · rw [hq2_false_zero p2 q2 (genClkMode s) (genClkMode r) heta_p1 heta_q1 heta_q2
                      (Bool.eq_false_iff.mpr hocc2), smul_zero]
        · simp
    -- Split outer sum over p1 into {genClkMode (r+1), genClkMode (r-1)}
    -- Note: after sum_comm, let's check the exact sum order: ∑ x_1, ∑ x_2, ∑ x_3
    -- Originally ∑ p2, ∑ q2, ∑ p1; first sum_comm gave ∑ q2, ∑ p2, ∑ p1;
    -- Wait: let's just commute explicitly so we are 100% sure of order:
    have hreord : (∑ q2 : Fin (fixedImpurityModes n L), ∑ p1 : Fin (fixedImpurityModes n L),
        ∑ p2 : Fin (fixedImpurityModes n L),
          (if (ε p2 - ε q2) + (ε p1 - ε (genClkMode r)) = 0 then
            ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
             (star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r))) •
            (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r)))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp) =
        ∑ p1 : Fin (fixedImpurityModes n L), ∑ q2 : Fin (fixedImpurityModes n L),
          ∑ p2 : Fin (fixedImpurityModes n L),
          (if (ε p2 - ε q2) + (ε p1 - ε (genClkMode r)) = 0 then
            ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
             (star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r))) •
            (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r)))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp := Finset.sum_comm
    rw [hreord]
    by_cases hlt : r.val < L
    · by_cases hgt : 0 < r.val
      · let s1 : Fin (L + 1) := ⟨r.val + 1, by omega⟩
        let s2 : Fin (L + 1) := ⟨r.val - 1, by omega⟩
        have hne12 : genClkMode (n := n) (L := L) s1 ≠ genClkMode s2 := by
          intro h; have := congrArg Fin.val h; dsimp only [genClkMode, s1, s2] at this; omega
        rw [← Finset.sum_subset (Finset.subset_univ ({genClkMode s1, genClkMode s2} : Finset _))]
        · rw [Finset.sum_pair hne12, dif_pos hlt, dif_pos hgt]
          rw [hadj_eval s1 (Or.inl rfl), hadj_eval s2 (Or.inr (by dsimp [s2]; omega))]
        · intro p1 _ hp1_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp1_not
          exact hp1_only_adj p1 (fun _ => hp1_not.1) (fun _ => hp1_not.2)
      · let s1 : Fin (L + 1) := ⟨r.val + 1, by omega⟩
        rw [Finset.sum_eq_single (genClkMode s1)]
        · rw [dif_pos hlt, dif_neg hgt, add_zero, hadj_eval s1 (Or.inl rfl)]
        · intro p1 _ hp1_ne; exact hp1_only_adj p1 (fun _ => hp1_ne) (fun h => absurd h hgt)
        · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hgt : 0 < r.val
      · let s2 : Fin (L + 1) := ⟨r.val - 1, by omega⟩
        rw [Finset.sum_eq_single (genClkMode s2)]
        · rw [dif_neg hlt, dif_pos hgt, zero_add, hadj_eval s2 (Or.inr (by dsimp [s2]; omega))]
        · intro p1 _ hp1_ne; exact hp1_only_adj p1 (fun h => absurd h hlt) (fun _ => hp1_ne)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hlt, dif_neg hgt, add_zero]
        refine Finset.sum_eq_zero fun p1 _ => hp1_only_adj p1 (fun h => absurd h hlt) (fun h => absurd h hgt)
  · rw [if_neg hr_par]
    refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ =>
      Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun q1 _ => ?_
    split_ifs with h0
    · rw [Matrix.smul_mulVec]
      by_cases heta : circuitEta C β1 q1 = 0
      · simp [circuitEtaC, heta]
      · by_cases hocc : encGenState C r x q1 = true
        · exact absurd (clk_annihilate_unique C β1 hβ1_clk r x q1 heta hocc).2 hr_par
        · rw [← Matrix.mulVec_mulVec, jwHop_mulVec_of_false p1 q1 _ (Bool.eq_false_iff.mpr hocc),
              Matrix.mulVec_zero, smul_zero]
    · simp

/-- Exact 3-body step term for `r → s` on `|encGenState C r x⟩` (used by `opCZ` and `opCZᴴ`). -/
noncomputable def threeBodyStepTerm {n L : ℕ} (C : ValidBankedCircuit n L)
    (α2 β2 α3 β3 : Fin 10) (r s : Fin (L + 1)) (x : Fin n → Bool) :
    (Fin (fixedImpurityModes n L) → Bool) → ℂ :=
  ∑ j : Fin n, ∑ k : Fin n,
    if j ≠ k ∧
       C.genOf r j ≠ C.genOf s j ∧
       C.genOf r k ≠ C.genOf s k ∧
       (∀ l : Fin n, l ≠ j → l ≠ k → C.genOf r l = C.genOf s l) ∧
       bankOrb (C.bankOf r j) (x j) = β2 ∧
       bankOrb (C.bankOf s j) (x j) = α2 ∧
       bankOrb (C.bankOf r k) (x k) = β3 ∧
       bankOrb (C.bankOf s k) (x k) = α3 then
      ((clkEta C s * clkEta C r * (qubitEta n L) ^ 4 : ℝ) : ℂ) •
      (fockBasisVec (encGenState C s x)).ofLp
    else 0

/-- Helper: `genLocMode α1` cannot satisfy a 3-body resonance with `genClkMode r` and two qubit modes. -/
lemma locMode_clk_not_res3 {n L : ℕ} (C : ValidBankedCircuit n L)
    (α1 : Fin 10) (hα1 : α1 = 4 ∨ α1 = 5)
    (r : Fin (L + 1)) (j k : Fin n) (p2 p3 : Fin (fixedImpurityModes n L))
    (hp2_nc : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5)
    (hp3_nc : modeChan C p3 ≠ 4 ∧ modeChan C p3 ≠ 5) :
    ¬ ∀ i, (modeLinForm C (genLocMode α1) i - clkLinForm C r i) +
           ((modeLinForm C p2 i - unitVec (qVar j (C.genOf r j)) i) +
            (modeLinForm C p3 i - unitVec (qVar k (C.genOf r k)) i)) = 0 := by
  intro h0
  have hloc := h0 (locVar α1)
  have hclk0 : clkLinForm C r (locVar α1) = 0 := by
    unfold clkLinForm; rw [neg_eq_zero]; refine Finset.sum_eq_zero fun l _ => ?_
    unfold unitVec; simp [(qVar_ne_locVar _ _ α1).symm]
  have hnc0 : ∀ p : Fin (fixedImpurityModes n L), (modeChan C p ≠ 4 ∧ modeChan C p ≠ 5) →
      modeLinForm C p (locVar α1) = 0 := by
    intro p hp_nc
    by_cases h1 : p.val < 2 * n * (L + 1)
    · unfold modeLinForm; rw [dif_pos h1]
      have hq : (p.val / 2) / (L + 1) < n := Nat.div_lt_of_lt_mul (by
        have : p.val / 2 < n * (L + 1) := Nat.div_lt_of_lt_mul (by linarith); linarith)
      rw [dif_pos hq]; unfold unitVec; simp [(qVar_ne_locVar _ _ α1).symm]
    · by_cases h2 : p.val < 2 * n * (L + 1) + (L + 1)
      · unfold modeLinForm; rw [dif_neg h1, dif_pos h2]
        unfold clkLinForm; rw [neg_eq_zero]; refine Finset.sum_eq_zero fun l _ => ?_
        unfold unitVec; simp [(qVar_ne_locVar _ _ α1).symm]
      · let γ : Fin 10 := ⟨p.val - (2 * n * (L + 1) + (L + 1)), by
          have hp := p.isLt; unfold fixedImpurityModes at hp; omega⟩
        have hp_eq : p = genLocMode γ := by apply Fin.ext; simp only [genLocMode, γ]; omega
        have hγα : γ ≠ α1 := by
          intro h; rw [hp_eq, h, modeChan_genLocMode] at hp_nc
          rcases hα1 with rfl | rfl
          · exact hp_nc.1 rfl
          · exact hp_nc.2 rfl
        rw [hp_eq, modeLinForm_genLocMode]; unfold unitVec
        have : locVar (n := n) (L := L) α1 ≠ locVar γ := fun h => hγα (locVar_injective h).symm
        simp [this]
  rw [modeLinForm_genLocMode, hclk0, hnc0 p2 hp2_nc, hnc0 p3 hp3_nc] at hloc
  unfold unitVec at hloc; simp [(qVar_ne_locVar _ _ α1).symm] at hloc


/-- **Exact 3-Body Resonant Monomial Action (Forward `opCZ`, Clock on Left)** on `|encGenState C r x⟩`. -/
lemma resPart_threeBody_encGenState {n L : ℕ} (C : ValidBankedCircuit n L)
    (k : Fin (fixedImpurityModes n L) → ℕ)
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      ((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
        ((modeLinForm C p2 i - modeLinForm C q2 i) + (modeLinForm C p3 i - modeLinForm C q3 i)) = 0)
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (α1 β1 α2 β2 α3 β3 : Fin 10)
    (hclk_ch : (α1 = 5 ∧ β1 = 4) ∨ (α1 = 4 ∧ β1 = 5))
    (hα2 : α2 = 6 ∨ α2 = 7) (hβ2 : β2 = 0 ∨ β2 = 1)
    (hα3 : α3 = 8 ∨ α3 = 9) (hβ3 : β3 = 2 ∨ β3 = 3)
    (hrail2 : ∀ b1 b2 rl1 rl2, bankOrb b1 rl1 = β2 → bankOrb b2 rl2 = α2 → rl2 = rl1)
    (hrail3 : ∀ b1 b2 rl1 rl2, bankOrb b1 rl1 = β3 → bankOrb b2 rl2 = α3 → rl2 = rl1)
    (r : Fin (L + 1)) (x : Fin n → Bool) :
    resPart (fun p => (k p : ℝ) * Δ_det)
      (((dressedAnnihilate (circuitEtaC C α1))ᴴ * dressedAnnihilate (circuitEtaC C β1)) *
       (((dressedAnnihilate (circuitEtaC C α2))ᴴ * dressedAnnihilate (circuitEtaC C β2)) *
        ((dressedAnnihilate (circuitEtaC C α3))ᴴ * dressedAnnihilate (circuitEtaC C β3)))) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
    if (if r.val % 2 == 0 then (4 : Fin 10) else 5) = β1 then
      (if hr : r.val < L then threeBodyStepTerm C α2 β2 α3 β3 r ⟨r.val + 1, by omega⟩ x else 0) +
      (if hr : 0 < r.val then threeBodyStepTerm C α2 β2 α3 β3 r ⟨r.val - 1, by omega⟩ x else 0)
    else 0 := by
  set ε : Fin (fixedImpurityModes n L) → ℝ := fun p => (k p : ℝ) * Δ_det
  have hres_iff : ∀ p1 q1 p2 q2 p3 q3,
      (ε p1 - ε q1) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
        ((modeLinForm C p2 i - modeLinForm C q2 i) + (modeLinForm C p3 i - modeLinForm C q3 i)) = 0 := by
    intro p1 q1 p2 q2 p3 q3
    rw [← hk_3 p1 q1 p2 q2 p3 q3]
    have hmul : (ε p1 - ε q1) + ((ε p2 - ε q2) + (ε p3 - ε q3)) =
        ((((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) : ℤ) : ℝ) * Δ_det := by
      dsimp only [ε]; push_cast; ring
    rw [hmul, mul_eq_zero, or_iff_left (ne_of_gt hΔ), Int.cast_eq_zero]
  have hα1_clk : α1 = 4 ∨ α1 = 5 := by rcases hclk_ch with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hβ1_clk : β1 = 4 ∨ β1 = 5 := by rcases hclk_ch with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hα1_ne_β1 : α1 ≠ β1 := by rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hα2_nc : α2 ≠ 4 ∧ α2 ≠ 5 := by rcases hα2 with rfl | rfl <;> decide
  have hβ2_nc : β2 ≠ 4 ∧ β2 ≠ 5 := by rcases hβ2 with rfl | rfl <;> decide
  have hα3_nc : α3 ≠ 4 ∧ α3 ≠ 5 := by rcases hα3 with rfl | rfl <;> decide
  have hβ3_nc : β3 ≠ 4 ∧ β3 ≠ 5 := by rcases hβ3 with rfl | rfl <;> decide
  have hbankA : ∀ b rl, bankOrb b rl = β2 → b = .A := by
    intro b rl h; cases b <;> cases rl <;> rcases hβ2 with rfl | rfl <;> simp [bankOrb] at h ⊢ <;> cases h
  have hbankB : ∀ b rl, bankOrb b rl = β3 → b = .B := by
    intro b rl h; cases b <;> cases rl <;> rcases hβ3 with rfl | rfl <;> simp [bankOrb] at h ⊢ <;> cases h
  have hmode_ne : ∀ (u v : Fin (fixedImpurityModes n L)) (cu cv : Fin 10),
      circuitEta C cu u ≠ 0 → circuitEta C cv v ≠ 0 → cu ≠ cv → u ≠ v := by
    intro u v cu cv hu hv hne heq
    have h1 : modeChan C u = cu := by by_contra h; exact hu (circuitEta_supp C cu u h)
    have h2 : modeChan C v = cv := by by_contra h; exact hv (circuitEta_supp C cv v h)
    rw [heq, h2] at h1; exact hne h1.symm
  -- Helper: any term with q3, q2, or q1 unoccupied in encGenState C r x vanishes
  have hterm_zero_of_unocc : ∀ p1 q1 p2 q2 p3 q3,
      circuitEta C α1 p1 ≠ 0 → circuitEta C β1 q1 ≠ 0 →
      circuitEta C α2 p2 ≠ 0 → circuitEta C β2 q2 ≠ 0 →
      circuitEta C α3 p3 ≠ 0 → circuitEta C β3 q3 ≠ 0 →
      (encGenState C r x q1 = false ∨ encGenState C r x q2 = false ∨ encGenState C r x q3 = false) →
      (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) *
       (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3))) *ᵥ
        (fockBasisVec (encGenState C r x)).ofLp = 0 := by
    intro p1 q1 p2 q2 p3 q3 hp1 hq1 hp2 hq2 hp3 hq3 hunocc
    rcases hunocc with hf1 | hf2 | hf3
    · apply jwHop_mulVec_of_false_after
      intro b hb
      rw [← Matrix.mulVec_mulVec] at hb
      have hq1_ne_p2 : q1 ≠ p2 := hmode_ne _ _ β1 α2 hq1 hp2 (by rcases hβ1_clk with rfl | rfl <;> rcases hα2 with rfl | rfl <;> decide)
      have hq1_ne_q2 : q1 ≠ q2 := hmode_ne _ _ β1 β2 hq1 hq2 (by rcases hβ1_clk with rfl | rfl <;> rcases hβ2 with rfl | rfl <;> decide)
      have hq1_ne_p3 : q1 ≠ p3 := hmode_ne _ _ β1 α3 hq1 hp3 (by rcases hβ1_clk with rfl | rfl <;> rcases hα3 with rfl | rfl <;> decide)
      have hq1_ne_q3 : q1 ≠ q3 := hmode_ne _ _ β1 β3 hq1 hq3 (by rcases hβ1_clk with rfl | rfl <;> rcases hβ3 with rfl | rfl <;> decide)
      exact jwHop_support_keep_false p2 q2 q1 hq1_ne_p2 hq1_ne_q2 _
        (fun c hc => jwHop_support_keep_false p3 q3 q1 hq1_ne_p3 hq1_ne_q3 _
          (fun d hd => by rw [fockBasisVec_support _ _ hd]; exact hf1) c hc) b hb
    · rw [← Matrix.mulVec_mulVec]
      have hq2_ne_p3 : q2 ≠ p3 := hmode_ne _ _ β2 α3 hq2 hp3 (by rcases hβ2 with rfl | rfl <;> rcases hα3 with rfl | rfl <;> decide)
      have hq2_ne_q3 : q2 ≠ q3 := hmode_ne _ _ β2 β3 hq2 hq3 (by rcases hβ2 with rfl | rfl <;> rcases hβ3 with rfl | rfl <;> decide)
      have h23 : (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)) *ᵥ
          (fockBasisVec (encGenState C r x)).ofLp = 0 := by
        apply jwHop_mulVec_of_false_after
        intro b hb
        exact jwHop_support_keep_false p3 q3 q2 hq2_ne_p3 hq2_ne_q3 _
          (fun d hd => by rw [fockBasisVec_support _ _ hd]; exact hf2) b hb
      rw [h23, Matrix.mulVec_zero]
    · have h23 : (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)) *ᵥ (fockBasisVec (encGenState C r x)).ofLp = 0 := by rw [← Matrix.mulVec_mulVec, jwHop_mulVec_of_false p3 q3 _ hf3, Matrix.mulVec_zero]
      rw [← Matrix.mulVec_mulVec, h23, Matrix.mulVec_zero]
  rw [resPart_threeBody]
  simp only [Matrix.sum_mulVec]
  by_cases hr_par : (if r.val % 2 == 0 then (4 : Fin 10) else 5) = β1
  · rw [if_pos hr_par]
    -- Collapse q1 to genClkMode r
    have hsum_q1 : ∀ p1,
        (∑ q1, ∑ p2, ∑ q2, ∑ p3, ∑ q3,
          (if (ε p1 - ε q1) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 then
            ((star (circuitEtaC C α1 p1) * circuitEtaC C β1 q1) *
             ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
              (star (circuitEtaC C α3 p3) * circuitEtaC C β3 q3))) •
            (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) *
             (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp) =
        ∑ p2, ∑ q2, ∑ p3, ∑ q3,
          (if (ε p1 - ε (genClkMode r)) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 then
            ((star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r)) *
             ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
              (star (circuitEtaC C α3 p3) * circuitEtaC C β3 q3))) •
            (((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r)) *
             (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp := by
      intro p1
      rw [Finset.sum_eq_single (genClkMode r)]
      · intro q1 _ hq1_ne
        refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ =>
          Finset.sum_eq_zero fun p3 _ => Finset.sum_eq_zero fun q3 _ => ?_
        split_ifs with h0
        · rw [Matrix.smul_mulVec]
          by_cases hp1 : circuitEta C α1 p1 = 0; · simp [circuitEtaC, hp1]
          by_cases hq1 : circuitEta C β1 q1 = 0; · simp [circuitEtaC, hq1]
          by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
          by_cases hq2 : circuitEta C β2 q2 = 0; · simp [circuitEtaC, hq2]
          by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
          by_cases hq3 : circuitEta C β3 q3 = 0; · simp [circuitEtaC, hq3]
          by_cases hocc1 : encGenState C r x q1 = true
          · exact absurd (clk_annihilate_unique C β1 hβ1_clk r x q1 hq1 hocc1).1 hq1_ne
          · rw [hterm_zero_of_unocc p1 q1 p2 q2 p3 q3 hp1 hq1 hp2 hq2 hp3 hq3 (Or.inl (Bool.eq_false_iff.mpr hocc1)), smul_zero]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_q1]
    -- Collapse p1 to {genClkMode (r+1), genClkMode (r-1)}
    have hp1_only_adj : ∀ p1 : Fin (fixedImpurityModes n L),
        (∀ hr : r.val < L, p1 ≠ genClkMode ⟨r.val + 1, by omega⟩) →
        (∀ hr : 0 < r.val, p1 ≠ genClkMode ⟨r.val - 1, by omega⟩) →
        (∑ p2, ∑ q2, ∑ p3, ∑ q3,
          (if (ε p1 - ε (genClkMode r)) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 then
            ((star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r)) *
             ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
              (star (circuitEtaC C α3 p3) * circuitEtaC C β3 q3))) •
            (((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r)) *
             (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp) = 0 := by
      intro p1 hne_succ hne_pred
      refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ =>
        Finset.sum_eq_zero fun p3 _ => Finset.sum_eq_zero fun q3 _ => ?_
      split_ifs with h0
      · rw [Matrix.smul_mulVec]
        by_cases hp1 : circuitEta C α1 p1 = 0; · simp [circuitEtaC, hp1]
        by_cases hq1 : circuitEta C β1 (genClkMode r) = 0; · simp [circuitEtaC, hq1]
        by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
        by_cases hq2 : circuitEta C β2 q2 = 0; · simp [circuitEtaC, hq2]
        by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
        by_cases hq3 : circuitEta C β3 q3 = 0; · simp [circuitEtaC, hq3]
        by_cases hocc2 : encGenState C r x q2 = true
        · by_cases hocc3 : encGenState C r x q3 = true
          · exfalso
            obtain ⟨j, rfl, hbj⟩ := qubit_annihilate_unique C β2 hβ2_nc r x q2 hq2 hocc2
            obtain ⟨k_idx, rfl, hbk⟩ := qubit_annihilate_unique C β3 hβ3_nc r x q3 hq3 hocc3
            have hbjA : C.bankOf r j = .A := hbankA _ _ hbj
            have hbkB : C.bankOf r k_idx = .B := hbankB _ _ hbk
            have hjk : j ≠ k_idx := by intro h; rw [h, hbkB] at hbjA; cases hbjA
            have hp2_ch : modeChan C p2 = α2 := by by_contra h; exact hp2 (circuitEta_supp C α2 p2 h)
            have hp3_ch : modeChan C p3 = α3 := by by_contra h; exact hp3 (circuitEta_supp C α3 p3 h)
            have hp2_nc : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5 := by rw [hp2_ch]; exact hα2_nc
            have hp3_nc : modeChan C p3 ≠ 4 ∧ modeChan C p3 ≠ 5 := by rw [hp3_ch]; exact hα3_nc
            have hlin := (hres_iff p1 (genClkMode r) p2 _ p3 _).mp h0
            simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
            rcases clk_create_cases C α1 hα1_clk p1 hp1 with rfl | ⟨s, rfl, hs_par⟩
            · exact locMode_clk_not_res3 C α1 hα1_clk r j k_idx p2 p3 hp2_nc hp3_nc hlin
            · simp_rw [modeLinForm_genClkMode] at hlin
              have hpar : r.val % 2 ≠ s.val % 2 := by intro heq; apply hα1_ne_β1; rw [← hs_par, ← hr_par, heq]
              obtain ⟨hadj, _, _, _, _, _⟩ := resonant_3body_unique_gen C false r s hpar j k_idx hjk
                (by simp [hbjA]) (by simp [hbkB]) p2 p3 (by simp [hp2_ch]; exact hα2) (by simp [hp3_ch]; exact hα3) hlin
              rcases hadj with hs | hr
              · exact hne_succ (by omega) (by congr 1; apply Fin.ext; exact hs)
              · exact hne_pred (by omega) (by congr 1; apply Fin.ext; dsimp only; omega)
          · rw [hterm_zero_of_unocc p1 (genClkMode r) p2 q2 p3 q3 hp1 hq1 hp2 hq2 hp3 hq3
                (Or.inr (Or.inr (Bool.eq_false_iff.mpr hocc3))), smul_zero]
        · rw [hterm_zero_of_unocc p1 (genClkMode r) p2 q2 p3 q3 hp1 hq1 hp2 hq2 hp3 hq3
              (Or.inr (Or.inl (Bool.eq_false_iff.mpr hocc2))), smul_zero]
      · simp
    -- Evaluate for any adjacent s: inner 4-fold sum equals threeBodyStepTerm C α2 β2 α3 β3 r s x
    have hadj_eval : ∀ (s : Fin (L + 1)), (s.val = r.val + 1 ∨ r.val = s.val + 1) →
        (∑ p2, ∑ q2, ∑ p3, ∑ q3,
          (if (ε (genClkMode s) - ε (genClkMode r)) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 then
            ((star (circuitEtaC C α1 (genClkMode s)) * circuitEtaC C β1 (genClkMode r)) *
             ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
              (star (circuitEtaC C α3 p3) * circuitEtaC C β3 q3))) •
            (((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)) *
             (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp) =
        threeBodyStepTerm C α2 β2 α3 β3 r s x := by
      intro s hadj
      have hpar : r.val % 2 ≠ s.val % 2 := by rcases hadj with h | h <;> omega
      have hrs : r ≠ s := fun h => hpar (by rw [h])
      have hs_par : (if s.val % 2 == 0 then (4 : Fin 10) else 5) = α1 := by
        have h1 : (r.val % 2 == 0) = true ∨ (r.val % 2 == 0) = false := Bool.eq_false_or_eq_true _
        rcases h1 with hr0 | hr1
        · have hs1 : (s.val % 2 == 0) = false := by simp at hr0 ⊢; omega
          rw [hr0] at hr_par; simp at hr_par; rw [hs1]; simp
          rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · cases hr_par
        · have hs0 : (s.val % 2 == 0) = true := by simp at hr1 ⊢; omega
          rw [hr1] at hr_par; simp at hr_par; rw [hs0]; simp
          rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · cases hr_par
          · rfl
      -- Reorder sums to ∑ q2, ∑ q3, ∑ p2, ∑ p3
      rw [Finset.sum_comm]
      have hsw1 : ∀ q2 : Fin (fixedImpurityModes n L),
          (∑ p2, ∑ p3, ∑ q3,
            (if (ε (genClkMode s) - ε (genClkMode r)) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 then
              ((star (circuitEtaC C α1 (genClkMode s)) * circuitEtaC C β1 (genClkMode r)) *
               ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
                (star (circuitEtaC C α3 p3) * circuitEtaC C β3 q3))) •
              (((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)) *
               (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)))
            else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp) =
          ∑ q3, ∑ p2, ∑ p3,
            (if (ε (genClkMode s) - ε (genClkMode r)) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 then
              ((star (circuitEtaC C α1 (genClkMode s)) * circuitEtaC C β1 (genClkMode r)) *
               ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
                (star (circuitEtaC C α3 p3) * circuitEtaC C β3 q3))) •
              (((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)) *
               (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)))
            else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp := by
        intro q2
        trans (∑ p2, ∑ q3, ∑ p3,
            (if (ε (genClkMode s) - ε (genClkMode r)) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 then
              ((star (circuitEtaC C α1 (genClkMode s)) * circuitEtaC C β1 (genClkMode r)) *
               ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
                (star (circuitEtaC C α3 p3) * circuitEtaC C β3 q3))) •
              (((jwAnnihilate (genClkMode s))ᴴ * jwAnnihilate (genClkMode r)) *
               (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)))
            else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp)
        · exact Finset.sum_congr rfl fun p2 _ => Finset.sum_comm
        · exact Finset.sum_comm
      simp_rw [hsw1]
      -- Collapse q2 to {genQMode j (C.genOf r j) (x j)}
      let fQ : Fin n → Fin (fixedImpurityModes n L) := fun j => genQMode j (C.genOf r j) (x j)
      have hfQ_inj : Set.InjOn fQ (Finset.univ : Finset (Fin n)) := fun j1 _ j2 _ h => (genQMode_inj h).1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fQ))]
      · rw [Finset.sum_image hfQ_inj]
        unfold threeBodyStepTerm
        refine Finset.sum_congr rfl fun j _ => ?_
        -- Collapse q3 to {genQMode k_idx (C.genOf r k_idx) (x k_idx)}
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fQ))]
        · rw [Finset.sum_image hfQ_inj]
          refine Finset.sum_congr rfl fun k_idx _ => ?_
          dsimp only [fQ]
          -- Collapse p2 to genQMode j (C.genOf s j) (x j), p3 to genQMode k_idx (C.genOf s k_idx) (x k_idx)
          by_cases hcond : j ≠ k_idx ∧
              C.genOf r j ≠ C.genOf s j ∧
              C.genOf r k_idx ≠ C.genOf s k_idx ∧
              (∀ l : Fin n, l ≠ j → l ≠ k_idx → C.genOf r l = C.genOf s l) ∧
              bankOrb (C.bankOf r j) (x j) = β2 ∧
              bankOrb (C.bankOf s j) (x j) = α2 ∧
              bankOrb (C.bankOf r k_idx) (x k_idx) = β3 ∧
              bankOrb (C.bankOf s k_idx) (x k_idx) = α3
          · obtain ⟨hjk, hj_ne, hk_ne, hother, hbrj, hbsj, hbrk, hbsk⟩ := hcond
            rw [if_pos ⟨hjk, hj_ne, hk_ne, hother, hbrj, hbsj, hbrk, hbsk⟩]
            rw [Finset.sum_eq_single (genQMode j (C.genOf s j) (x j))]
            · rw [Finset.sum_eq_single (genQMode k_idx (C.genOf s k_idx) (x k_idx))]
              · have hlin0 : ∀ i, (modeLinForm C (genClkMode s) i - modeLinForm C (genClkMode r) i) +
                    ((modeLinForm C (genQMode j (C.genOf s j) (x j)) i - modeLinForm C (genQMode j (C.genOf r j) (x j)) i) +
                     (modeLinForm C (genQMode k_idx (C.genOf s k_idx) (x k_idx)) i - modeLinForm C (genQMode k_idx (C.genOf r k_idx) (x k_idx)) i)) = 0 := by
                  intro i
                  simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode]; unfold clkLinForm
                  have hdiff : (- ∑ l : Fin n, unitVec (qVar l (C.genOf s l)) i) -
                      (- ∑ l : Fin n, unitVec (qVar l (C.genOf r l)) i) =
                      ∑ l : Fin n, (unitVec (qVar l (C.genOf r l)) i - unitVec (qVar l (C.genOf s l)) i) := by
                    rw [Finset.sum_sub_distrib]; ring
                  rw [hdiff, ← Finset.sum_subset (Finset.subset_univ ({j, k_idx} : Finset (Fin n)))]
                  · rw [Finset.sum_pair hjk]; ring
                  · intro l _ hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                    rw [hother l hl.1 hl.2, sub_self]
                rw [if_pos ((hres_iff _ _ _ _ _ _).mpr hlin0), Matrix.smul_mulVec]
                rw [jwHop_3body_encGenState C r s x j k_idx hjk hrs hj_ne hk_ne hother]
                congr 1
                simp only [circuitEtaC, circuitEta_genClkMode, circuitEta_genQMode,
                  hs_par, hr_par, C.hgenBank_eq, hbrj, hbsj, hbrk, hbsk, ↓reduceIte, star_def, Complex.conj_ofReal]
                push_cast; ring
              · intro p3 _ hp3_ne
                split_ifs with h0
                · rw [Matrix.smul_mulVec]
                  by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
                  exfalso
                  have hp3_ch : modeChan C p3 = α3 := by by_contra h; exact hp3 (circuitEta_supp C α3 p3 h)
                  have hp2_ch : modeChan C (genQMode j (C.genOf s j) (x j)) = α2 := by
                    rw [modeChan_genQMode, C.hgenBank_eq, hbsj]
                  have hlin := (hres_iff _ _ _ _ _ _).mp h0
                  simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
                  have hlin' : ∀ i, (clkLinForm C s i - clkLinForm C r i) +
                      ((modeLinForm C (genQMode j (C.genOf s j) (x j)) i - unitVec (qVar j (C.genOf r j)) i) +
                       (modeLinForm C p3 i - unitVec (qVar k_idx (C.genOf r k_idx)) i)) = 0 := by
                    intro i; rw [modeLinForm_genQMode]; exact hlin i
                  obtain ⟨_, _, ⟨rl3, rfl⟩, _, _, _⟩ := resonant_3body_unique_gen C false r s hpar j k_idx hjk
                    (by simp [hbankA _ _ hbrj]) (by simp [hbankB _ _ hbrk]) _ p3
                    (by simp [hp2_ch]; exact hα2) (by simp [hp3_ch]; exact hα3) hlin'
                  rw [modeChan_genQMode, C.hgenBank_eq] at hp3_ch
                  exact hp3_ne (by rw [hrail3 _ _ _ _ hbrk hp3_ch])
                · simp
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro p2 _ hp2_ne
              refine Finset.sum_eq_zero fun p3 _ => ?_
              split_ifs with h0
              · rw [Matrix.smul_mulVec]
                by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
                by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
                exfalso
                have hp2_ch : modeChan C p2 = α2 := by by_contra h; exact hp2 (circuitEta_supp C α2 p2 h)
                have hp3_ch : modeChan C p3 = α3 := by by_contra h; exact hp3 (circuitEta_supp C α3 p3 h)
                have hlin := (hres_iff _ _ _ _ _ _).mp h0
                simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
                obtain ⟨_, ⟨rl2, rfl⟩, _, _, _, _⟩ := resonant_3body_unique_gen C false r s hpar j k_idx hjk
                  (by simp [hbankA _ _ hbrj]) (by simp [hbankB _ _ hbrk]) p2 p3
                  (by simp [hp2_ch]; exact hα2) (by simp [hp3_ch]; exact hα3) hlin
                rw [modeChan_genQMode, C.hgenBank_eq] at hp2_ch
                exact hp2_ne (by rw [hrail2 _ _ _ _ hbrj hp2_ch])
              · simp
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => ?_
            split_ifs with h0
            · rw [Matrix.smul_mulVec]
              by_cases hbrj : bankOrb (C.bankOf r j) (x j) = β2
              · by_cases hbrk : bankOrb (C.bankOf r k_idx) (x k_idx) = β3
                · by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
                  by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
                  exfalso
                  have hbjA : C.bankOf r j = .A := hbankA _ _ hbrj
                  have hbkB : C.bankOf r k_idx = .B := hbankB _ _ hbrk
                  have hjk : j ≠ k_idx := by intro h; rw [h, hbkB] at hbjA; cases hbjA
                  have hp2_ch : modeChan C p2 = α2 := by by_contra h; exact hp2 (circuitEta_supp C α2 p2 h)
                  have hp3_ch : modeChan C p3 = α3 := by by_contra h; exact hp3 (circuitEta_supp C α3 p3 h)
                  have hlin := (hres_iff _ _ _ _ _ _).mp h0
                  simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
                  obtain ⟨_, ⟨rl2, rfl⟩, ⟨rl3, rfl⟩, hj_ne, hk_ne, hother⟩ := resonant_3body_unique_gen C false r s hpar j k_idx hjk
                    (by simp [hbjA]) (by simp [hbkB]) p2 p3
                    (by simp [hp2_ch]; exact hα2) (by simp [hp3_ch]; exact hα3) hlin
                  rw [modeChan_genQMode, C.hgenBank_eq] at hp2_ch hp3_ch
                  have hrl2 := hrail2 _ _ _ _ hbrj hp2_ch
                  have hrl3 := hrail3 _ _ _ _ hbrk hp3_ch
                  rw [hrl2] at hp2_ch; rw [hrl3] at hp3_ch
                  exact hcond ⟨hjk, hj_ne, hk_ne, hother, hbrj, hp2_ch, hbrk, hp3_ch⟩
                · simp [circuitEtaC, circuitEta_genQMode, C.hgenBank_eq, hbrk]
              · simp [circuitEtaC, circuitEta_genQMode, C.hgenBank_eq, hbrj]
            · simp
        · intro q3 _ hq3_not
          refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => ?_
          split_ifs with h0
          · rw [Matrix.smul_mulVec]
            by_cases hp1 : circuitEta C α1 (genClkMode s) = 0; · simp [circuitEtaC, hp1]
            by_cases hq1 : circuitEta C β1 (genClkMode r) = 0; · simp [circuitEtaC, hq1]
            by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
            by_cases hq2 : circuitEta C β2 (fQ j) = 0; · simp [circuitEtaC, hq2]
            by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
            by_cases hq3 : circuitEta C β3 q3 = 0; · simp [circuitEtaC, hq3]
            by_cases hocc3 : encGenState C r x q3 = true
            · exfalso
              obtain ⟨k_idx, rfl, _⟩ := qubit_annihilate_unique C β3 hβ3_nc r x q3 hq3 hocc3
              exact hq3_not (Finset.mem_image.mpr ⟨k_idx, Finset.mem_univ k_idx, rfl⟩)
            · rw [hterm_zero_of_unocc _ _ _ _ _ _ hp1 hq1 hp2 hq2 hp3 hq3 (Or.inr (Or.inr (Bool.eq_false_iff.mpr hocc3))), smul_zero]
          · simp
      · intro q2 _ hq2_not
        refine Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => ?_
        split_ifs with h0
        · rw [Matrix.smul_mulVec]
          by_cases hp1 : circuitEta C α1 (genClkMode s) = 0; · simp [circuitEtaC, hp1]
          by_cases hq1 : circuitEta C β1 (genClkMode r) = 0; · simp [circuitEtaC, hq1]
          by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
          by_cases hq2 : circuitEta C β2 q2 = 0; · simp [circuitEtaC, hq2]
          by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
          by_cases hq3 : circuitEta C β3 q3 = 0; · simp [circuitEtaC, hq3]
          by_cases hocc2 : encGenState C r x q2 = true
          · exfalso
            obtain ⟨j, rfl, _⟩ := qubit_annihilate_unique C β2 hβ2_nc r x q2 hq2 hocc2
            exact hq2_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
          · rw [hterm_zero_of_unocc _ _ _ _ _ _ hp1 hq1 hp2 hq2 hp3 hq3 (Or.inr (Or.inl (Bool.eq_false_iff.mpr hocc2))), smul_zero]
        · simp
    -- Split outer sum over p1 into {genClkMode (r+1), genClkMode (r-1)}
    by_cases hlt : r.val < L
    · by_cases hgt : 0 < r.val
      · let s1 : Fin (L + 1) := ⟨r.val + 1, by omega⟩
        let s2 : Fin (L + 1) := ⟨r.val - 1, by omega⟩
        have hne12 : genClkMode (n := n) (L := L) s1 ≠ genClkMode s2 := by
          intro h; have := congrArg Fin.val h; dsimp only [genClkMode, s1, s2] at this; omega
        rw [← Finset.sum_subset (Finset.subset_univ ({genClkMode s1, genClkMode s2} : Finset _))]
        · rw [Finset.sum_pair hne12, dif_pos hlt, dif_pos hgt]
          rw [hadj_eval s1 (Or.inl rfl), hadj_eval s2 (Or.inr (by dsimp [s2]; omega))]
        · intro p1 _ hp1_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp1_not
          exact hp1_only_adj p1 (fun _ => hp1_not.1) (fun _ => hp1_not.2)
      · let s1 : Fin (L + 1) := ⟨r.val + 1, by omega⟩
        rw [Finset.sum_eq_single (genClkMode s1)]
        · rw [dif_pos hlt, dif_neg hgt, add_zero, hadj_eval s1 (Or.inl rfl)]
        · intro p1 _ hp1_ne; exact hp1_only_adj p1 (fun _ => hp1_ne) (fun h => absurd h hgt)
        · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hgt : 0 < r.val
      · let s2 : Fin (L + 1) := ⟨r.val - 1, by omega⟩
        rw [Finset.sum_eq_single (genClkMode s2)]
        · rw [dif_neg hlt, dif_pos hgt, zero_add, hadj_eval s2 (Or.inr (by dsimp [s2]; omega))]
        · intro p1 _ hp1_ne; exact hp1_only_adj p1 (fun h => absurd h hlt) (fun _ => hp1_ne)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hlt, dif_neg hgt, add_zero]
        refine Finset.sum_eq_zero fun p1 _ => hp1_only_adj p1 (fun h => absurd h hlt) (fun h => absurd h hgt)
  · rw [if_neg hr_par]
    refine Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun q1 _ =>
      Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ =>
      Finset.sum_eq_zero fun p3 _ => Finset.sum_eq_zero fun q3 _ => ?_
    split_ifs with h0
    · rw [Matrix.smul_mulVec]
      by_cases hp1 : circuitEta C α1 p1 = 0; · simp [circuitEtaC, hp1]
      by_cases hq1 : circuitEta C β1 q1 = 0; · simp [circuitEtaC, hq1]
      by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
      by_cases hq2 : circuitEta C β2 q2 = 0; · simp [circuitEtaC, hq2]
      by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
      by_cases hq3 : circuitEta C β3 q3 = 0; · simp [circuitEtaC, hq3]
      by_cases hocc1 : encGenState C r x q1 = true
      · exact absurd (clk_annihilate_unique C β1 hβ1_clk r x q1 hq1 hocc1).2 hr_par
      · rw [hterm_zero_of_unocc p1 q1 p2 q2 p3 q3 hp1 hq1 hp2 hq2 hp3 hq3 (Or.inl (Bool.eq_false_iff.mpr hocc1)), smul_zero]
    · simp

/-- **Exact 3-Body Resonant Monomial Action (Reverse `opCZᴴ`, Clock on Right)** on `|encGenState C r x⟩`. -/
lemma resPart_threeBody_right_encGenState {n L : ℕ} (C : ValidBankedCircuit n L)
    (k : Fin (fixedImpurityModes n L) → ℕ)
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      ((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
        ((modeLinForm C p2 i - modeLinForm C q2 i) + (modeLinForm C p3 i - modeLinForm C q3 i)) = 0)
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (α1 β1 α2 β2 α3 β3 : Fin 10)
    (hclk_ch : (α1 = 5 ∧ β1 = 4) ∨ (α1 = 4 ∧ β1 = 5))
    (hα2 : α2 = 0 ∨ α2 = 1) (hβ2 : β2 = 6 ∨ β2 = 7)
    (hα3 : α3 = 2 ∨ α3 = 3) (hβ3 : β3 = 8 ∨ β3 = 9)
    (hrail2 : ∀ b1 b2 rl1 rl2, bankOrb b1 rl1 = β2 → bankOrb b2 rl2 = α2 → rl2 = rl1)
    (hrail3 : ∀ b1 b2 rl1 rl2, bankOrb b1 rl1 = β3 → bankOrb b2 rl2 = α3 → rl2 = rl1)
    (r : Fin (L + 1)) (x : Fin n → Bool) :
    resPart (fun p => (k p : ℝ) * Δ_det)
      (((dressedAnnihilate (circuitEtaC C α3))ᴴ * dressedAnnihilate (circuitEtaC C β3)) *
       (((dressedAnnihilate (circuitEtaC C α2))ᴴ * dressedAnnihilate (circuitEtaC C β2)) *
        ((dressedAnnihilate (circuitEtaC C α1))ᴴ * dressedAnnihilate (circuitEtaC C β1)))) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
    if (if r.val % 2 == 0 then (4 : Fin 10) else 5) = β1 then
      (if hr : r.val < L then threeBodyStepTerm C α2 β2 α3 β3 r ⟨r.val + 1, by omega⟩ x else 0) +
      (if hr : 0 < r.val then threeBodyStepTerm C α2 β2 α3 β3 r ⟨r.val - 1, by omega⟩ x else 0)
    else 0 := by
  set ε : Fin (fixedImpurityModes n L) → ℝ := fun p => (k p : ℝ) * Δ_det
  have hres_iff : ∀ p1 q1 p2 q2 p3 q3,
      (ε p3 - ε q3) + ((ε p2 - ε q2) + (ε p1 - ε q1)) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
        ((modeLinForm C p2 i - modeLinForm C q2 i) + (modeLinForm C p3 i - modeLinForm C q3 i)) = 0 := by
    intro p1 q1 p2 q2 p3 q3
    have hre : (ε p3 - ε q3) + ((ε p2 - ε q2) + (ε p1 - ε q1)) =
        (ε p1 - ε q1) + ((ε p2 - ε q2) + (ε p3 - ε q3)) := by ring
    rw [hre, ← hk_3 p1 q1 p2 q2 p3 q3]
    have hmul : (ε p1 - ε q1) + ((ε p2 - ε q2) + (ε p3 - ε q3)) =
        ((((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) : ℤ) : ℝ) * Δ_det := by
      dsimp only [ε]; push_cast; ring
    rw [hmul, mul_eq_zero, or_iff_left (ne_of_gt hΔ), Int.cast_eq_zero]
  have hα1_clk : α1 = 4 ∨ α1 = 5 := by rcases hclk_ch with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hβ1_clk : β1 = 4 ∨ β1 = 5 := by rcases hclk_ch with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hα1_ne_β1 : α1 ≠ β1 := by rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hα2_nc : α2 ≠ 4 ∧ α2 ≠ 5 := by rcases hα2 with rfl | rfl <;> decide
  have hβ2_nc : β2 ≠ 4 ∧ β2 ≠ 5 := by rcases hβ2 with rfl | rfl <;> decide
  have hα3_nc : α3 ≠ 4 ∧ α3 ≠ 5 := by rcases hα3 with rfl | rfl <;> decide
  have hβ3_nc : β3 ≠ 4 ∧ β3 ≠ 5 := by rcases hβ3 with rfl | rfl <;> decide
  have hbankC : ∀ b rl, bankOrb b rl = β2 → b = .C := by
    intro b rl h; cases b <;> cases rl <;> rcases hβ2 with rfl | rfl <;> simp [bankOrb] at h ⊢ <;> cases h
  have hbankD : ∀ b rl, bankOrb b rl = β3 → b = .D := by
    intro b rl h; cases b <;> cases rl <;> rcases hβ3 with rfl | rfl <;> simp [bankOrb] at h ⊢ <;> cases h
  have hmode_ne : ∀ (u v : Fin (fixedImpurityModes n L)) (cu cv : Fin 10),
      circuitEta C cu u ≠ 0 → circuitEta C cv v ≠ 0 → cu ≠ cv → u ≠ v := by
    intro u v cu cv hu hv hne heq
    have h1 : modeChan C u = cu := by by_contra h; exact hu (circuitEta_supp C cu u h)
    have h2 : modeChan C v = cv := by by_contra h; exact hv (circuitEta_supp C cv v h)
    rw [heq, h2] at h1; exact hne h1.symm
  have hterm_zero_of_unocc : ∀ p1 q1 p2 q2 p3 q3,
      circuitEta C α1 p1 ≠ 0 → circuitEta C β1 q1 ≠ 0 →
      circuitEta C α2 p2 ≠ 0 → circuitEta C β2 q2 ≠ 0 →
      circuitEta C α3 p3 ≠ 0 → circuitEta C β3 q3 ≠ 0 →
      (encGenState C r x q1 = false ∨ encGenState C r x q2 = false ∨ encGenState C r x q3 = false) →
      (((jwAnnihilate p3)ᴴ * jwAnnihilate q3) *
       (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1))) *ᵥ
        (fockBasisVec (encGenState C r x)).ofLp = 0 := by
    intro p1 q1 p2 q2 p3 q3 hp1 hq1 hp2 hq2 hp3 hq3 hunocc
    rcases hunocc with hf1 | hf2 | hf3
    · have h21 : (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1)) *ᵥ (fockBasisVec (encGenState C r x)).ofLp = 0 := by rw [← Matrix.mulVec_mulVec, jwHop_mulVec_of_false p1 q1 _ hf1, Matrix.mulVec_zero]
      rw [← Matrix.mulVec_mulVec, h21, Matrix.mulVec_zero]
    · rw [← Matrix.mulVec_mulVec]
      have hq2_ne_p1 : q2 ≠ p1 := hmode_ne _ _ β2 α1 hq2 hp1 (by rcases hβ2 with rfl | rfl <;> rcases hα1_clk with rfl | rfl <;> decide)
      have hq2_ne_q1 : q2 ≠ q1 := hmode_ne _ _ β2 β1 hq2 hq1 (by rcases hβ2 with rfl | rfl <;> rcases hβ1_clk with rfl | rfl <;> decide)
      have h21 : (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1)) *ᵥ
          (fockBasisVec (encGenState C r x)).ofLp = 0 := by
        apply jwHop_mulVec_of_false_after
        intro b hb
        exact jwHop_support_keep_false p1 q1 q2 hq2_ne_p1 hq2_ne_q1 _
          (fun d hd => by rw [fockBasisVec_support _ _ hd]; exact hf2) b hb
      rw [h21, Matrix.mulVec_zero]
    · apply jwHop_mulVec_of_false_after
      intro b hb
      rw [← Matrix.mulVec_mulVec] at hb
      have hq3_ne_p2 : q3 ≠ p2 := hmode_ne _ _ β3 α2 hq3 hp2 (by rcases hβ3 with rfl | rfl <;> rcases hα2 with rfl | rfl <;> decide)
      have hq3_ne_q2 : q3 ≠ q2 := hmode_ne _ _ β3 β2 hq3 hq2 (by rcases hβ3 with rfl | rfl <;> rcases hβ2 with rfl | rfl <;> decide)
      have hq3_ne_p1 : q3 ≠ p1 := hmode_ne _ _ β3 α1 hq3 hp1 (by rcases hβ3 with rfl | rfl <;> rcases hα1_clk with rfl | rfl <;> decide)
      have hq3_ne_q1 : q3 ≠ q1 := hmode_ne _ _ β3 β1 hq3 hq1 (by rcases hβ3 with rfl | rfl <;> rcases hβ1_clk with rfl | rfl <;> decide)
      exact jwHop_support_keep_false p2 q2 q3 hq3_ne_p2 hq3_ne_q2 _
        (fun c hc => jwHop_support_keep_false p1 q1 q3 hq3_ne_p1 hq3_ne_q1 _
          (fun d hd => by rw [fockBasisVec_support _ _ hd]; exact hf3) c hc) b hb
  rw [resPart_threeBody]
  simp only [Matrix.sum_mulVec]
  by_cases hr_par : (if r.val % 2 == 0 then (4 : Fin 10) else 5) = β1
  · rw [if_pos hr_par]
    -- Collapse q1 (innermost) to genClkMode r
    have hsum_q1 : ∀ p3 q3 p2 q2 p1,
        (∑ q1,
          (if (ε p3 - ε q3) + ((ε p2 - ε q2) + (ε p1 - ε q1)) = 0 then
            ((star (circuitEtaC C α3 p3) * circuitEtaC C β3 q3) *
             ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
              (star (circuitEtaC C α1 p1) * circuitEtaC C β1 q1))) •
            (((jwAnnihilate p3)ᴴ * jwAnnihilate q3) *
             (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1)))
          else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp) =
        (if (ε p3 - ε q3) + ((ε p2 - ε q2) + (ε p1 - ε (genClkMode r))) = 0 then
          ((star (circuitEtaC C α3 p3) * circuitEtaC C β3 q3) *
           ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
            (star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r)))) •
          (((jwAnnihilate p3)ᴴ * jwAnnihilate q3) *
           (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r))))
        else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp := by
      intro p3 q3 p2 q2 p1
      rw [Finset.sum_eq_single (genClkMode r)]
      · intro q1 _ hq1_ne
        split_ifs with h0
        · rw [Matrix.smul_mulVec]
          by_cases hq1 : circuitEta C β1 q1 = 0; · simp [circuitEtaC, hq1]
          by_cases hocc1 : encGenState C r x q1 = true
          · exact absurd (clk_annihilate_unique C β1 hβ1_clk r x q1 hq1 hocc1).1 hq1_ne
          · have h21 : (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1)) *ᵥ (fockBasisVec (encGenState C r x)).ofLp = 0 := by rw [← Matrix.mulVec_mulVec, jwHop_mulVec_of_false p1 q1 _ (Bool.eq_false_iff.mpr hocc1), Matrix.mulVec_zero]
            rw [← Matrix.mulVec_mulVec, h21, Matrix.mulVec_zero, smul_zero]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_q1]
    -- Reorder ∑ p3, ∑ q3, ∑ p2, ∑ q2, ∑ p1 -> ∑ p1, ∑ q2, ∑ q3, ∑ p2, ∑ p3
    let F : Fin (fixedImpurityModes n L) → Fin (fixedImpurityModes n L) → Fin (fixedImpurityModes n L) →
        Fin (fixedImpurityModes n L) → Fin (fixedImpurityModes n L) → (Fin (fixedImpurityModes n L) → Bool) → ℂ :=
      fun p1 q2 q3 p2 p3 =>
        (if (ε p3 - ε q3) + ((ε p2 - ε q2) + (ε p1 - ε (genClkMode r))) = 0 then
          ((star (circuitEtaC C α3 p3) * circuitEtaC C β3 q3) *
           ((star (circuitEtaC C α2 p2) * circuitEtaC C β2 q2) *
            (star (circuitEtaC C α1 p1) * circuitEtaC C β1 (genClkMode r)))) •
          (((jwAnnihilate p3)ᴴ * jwAnnihilate q3) *
           (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate (genClkMode r))))
        else 0) *ᵥ (fockBasisVec (encGenState C r x)).ofLp
    have hreord : (∑ p3, ∑ q3, ∑ p2, ∑ q2, ∑ p1, F p1 q2 q3 p2 p3) =
        ∑ p1, ∑ q2, ∑ q3, ∑ p2, ∑ p3, F p1 q2 q3 p2 p3 := by
      have s1 : (∑ p3, ∑ q3, ∑ p2, ∑ q2, ∑ p1, F p1 q2 q3 p2 p3) =
          ∑ p3, ∑ q3, ∑ p2, ∑ p1, ∑ q2, F p1 q2 q3 p2 p3 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have s2 : (∑ p3, ∑ q3, ∑ p2, ∑ p1, ∑ q2, F p1 q2 q3 p2 p3) =
          ∑ p3, ∑ q3, ∑ p1, ∑ p2, ∑ q2, F p1 q2 q3 p2 p3 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have s3 : (∑ p3, ∑ q3, ∑ p1, ∑ p2, ∑ q2, F p1 q2 q3 p2 p3) =
          ∑ p3, ∑ p1, ∑ q3, ∑ p2, ∑ q2, F p1 q2 q3 p2 p3 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have s4 : (∑ p3, ∑ p1, ∑ q3, ∑ p2, ∑ q2, F p1 q2 q3 p2 p3) =
          ∑ p1, ∑ p3, ∑ q3, ∑ p2, ∑ q2, F p1 q2 q3 p2 p3 := Finset.sum_comm
      have s5 : (∑ p1, ∑ p3, ∑ q3, ∑ p2, ∑ q2, F p1 q2 q3 p2 p3) =
          ∑ p1, ∑ q3, ∑ p3, ∑ p2, ∑ q2, F p1 q2 q3 p2 p3 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have s6 : (∑ p1, ∑ q3, ∑ p3, ∑ p2, ∑ q2, F p1 q2 q3 p2 p3) =
          ∑ p1, ∑ q3, ∑ p3, ∑ q2, ∑ p2, F p1 q2 q3 p2 p3 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have s7 : (∑ p1, ∑ q3, ∑ p3, ∑ q2, ∑ p2, F p1 q2 q3 p2 p3) =
          ∑ p1, ∑ q3, ∑ q2, ∑ p3, ∑ p2, F p1 q2 q3 p2 p3 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have s8 : (∑ p1, ∑ q3, ∑ q2, ∑ p3, ∑ p2, F p1 q2 q3 p2 p3) =
          ∑ p1, ∑ q2, ∑ q3, ∑ p3, ∑ p2, F p1 q2 q3 p2 p3 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have s9 : (∑ p1, ∑ q2, ∑ q3, ∑ p3, ∑ p2, F p1 q2 q3 p2 p3) =
          ∑ p1, ∑ q2, ∑ q3, ∑ p2, ∑ p3, F p1 q2 q3 p2 p3 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9)))))))
    change (∑ p3, ∑ q3, ∑ p2, ∑ q2, ∑ p1, F p1 q2 q3 p2 p3) = _
    rw [hreord]
    have hp1_only_adj : ∀ p1 : Fin (fixedImpurityModes n L),
        (∀ hr : r.val < L, p1 ≠ genClkMode ⟨r.val + 1, by omega⟩) →
        (∀ hr : 0 < r.val, p1 ≠ genClkMode ⟨r.val - 1, by omega⟩) →
        ∑ q2, ∑ q3, ∑ p2, ∑ p3, F p1 q2 q3 p2 p3 = 0 := by
      intro p1 hne_succ hne_pred
      refine Finset.sum_eq_zero fun q2 _ => Finset.sum_eq_zero fun q3 _ =>
        Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => ?_
      dsimp only [F]
      split_ifs with h0
      · rw [Matrix.smul_mulVec]
        by_cases hp1 : circuitEta C α1 p1 = 0; · simp [circuitEtaC, hp1]
        by_cases hq1 : circuitEta C β1 (genClkMode r) = 0; · simp [circuitEtaC, hq1]
        by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
        by_cases hq2 : circuitEta C β2 q2 = 0; · simp [circuitEtaC, hq2]
        by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
        by_cases hq3 : circuitEta C β3 q3 = 0; · simp [circuitEtaC, hq3]
        by_cases hocc2 : encGenState C r x q2 = true
        · by_cases hocc3 : encGenState C r x q3 = true
          · exfalso
            obtain ⟨j, rfl, hbj⟩ := qubit_annihilate_unique C β2 hβ2_nc r x q2 hq2 hocc2
            obtain ⟨k_idx, rfl, hbk⟩ := qubit_annihilate_unique C β3 hβ3_nc r x q3 hq3 hocc3
            have hbjC : C.bankOf r j = .C := hbankC _ _ hbj
            have hbkD : C.bankOf r k_idx = .D := hbankD _ _ hbk
            have hjk : j ≠ k_idx := by intro h; rw [h, hbkD] at hbjC; cases hbjC
            have hp2_ch : modeChan C p2 = α2 := by by_contra h; exact hp2 (circuitEta_supp C α2 p2 h)
            have hp3_ch : modeChan C p3 = α3 := by by_contra h; exact hp3 (circuitEta_supp C α3 p3 h)
            have hp2_nc : modeChan C p2 ≠ 4 ∧ modeChan C p2 ≠ 5 := by rw [hp2_ch]; exact hα2_nc
            have hp3_nc : modeChan C p3 ≠ 4 ∧ modeChan C p3 ≠ 5 := by rw [hp3_ch]; exact hα3_nc
            have hlin := (hres_iff p1 (genClkMode r) p2 _ p3 _).mp h0
            simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
            rcases clk_create_cases C α1 hα1_clk p1 hp1 with rfl | ⟨s, rfl, hs_par⟩
            · exact locMode_clk_not_res3 C α1 hα1_clk r j k_idx p2 p3 hp2_nc hp3_nc hlin
            · simp_rw [modeLinForm_genClkMode] at hlin
              have hpar : r.val % 2 ≠ s.val % 2 := by intro heq; apply hα1_ne_β1; rw [← hs_par, ← hr_par, heq]
              obtain ⟨hadj, _, _, _, _, _⟩ := resonant_3body_unique_gen C true r s hpar j k_idx hjk
                (by simp [hbjC]) (by simp [hbkD]) p2 p3 (by simp [hp2_ch]; exact hα2) (by simp [hp3_ch]; exact hα3) hlin
              rcases hadj with hs | hr
              · exact hne_succ (by omega) (by congr 1; apply Fin.ext; exact hs)
              · exact hne_pred (by omega) (by congr 1; apply Fin.ext; dsimp only; omega)
          · rw [hterm_zero_of_unocc p1 (genClkMode r) p2 q2 p3 q3 hp1 hq1 hp2 hq2 hp3 hq3
                (Or.inr (Or.inr (Bool.eq_false_iff.mpr hocc3))), smul_zero]
        · rw [hterm_zero_of_unocc p1 (genClkMode r) p2 q2 p3 q3 hp1 hq1 hp2 hq2 hp3 hq3
              (Or.inr (Or.inl (Bool.eq_false_iff.mpr hocc2))), smul_zero]
      · simp
    have hadj_eval : ∀ (s : Fin (L + 1)), (s.val = r.val + 1 ∨ r.val = s.val + 1) →
        ∑ q2, ∑ q3, ∑ p2, ∑ p3, F (genClkMode s) q2 q3 p2 p3 =
        threeBodyStepTerm C α2 β2 α3 β3 r s x := by
      intro s hadj
      have hpar : r.val % 2 ≠ s.val % 2 := by rcases hadj with h | h <;> omega
      have hrs : r ≠ s := fun h => hpar (by rw [h])
      have hs_par : (if s.val % 2 == 0 then (4 : Fin 10) else 5) = α1 := by
        have h1 : (r.val % 2 == 0) = true ∨ (r.val % 2 == 0) = false := Bool.eq_false_or_eq_true _
        rcases h1 with hr0 | hr1
        · have hs1 : (s.val % 2 == 0) = false := by simp at hr0 ⊢; omega
          rw [hr0] at hr_par; simp at hr_par; rw [hs1]; simp
          rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · cases hr_par
        · have hs0 : (s.val % 2 == 0) = true := by simp at hr1 ⊢; omega
          rw [hr1] at hr_par; simp at hr_par; rw [hs0]; simp
          rcases hclk_ch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · cases hr_par
          · rfl
      let fQ : Fin n → Fin (fixedImpurityModes n L) := fun j => genQMode j (C.genOf r j) (x j)
      have hfQ_inj : Set.InjOn fQ (Finset.univ : Finset (Fin n)) := fun j1 _ j2 _ h => (genQMode_inj h).1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fQ))]
      · rw [Finset.sum_image hfQ_inj]
        unfold threeBodyStepTerm
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fQ))]
        · rw [Finset.sum_image hfQ_inj]
          refine Finset.sum_congr rfl fun k_idx _ => ?_
          dsimp only [fQ]
          by_cases hcond : j ≠ k_idx ∧
              C.genOf r j ≠ C.genOf s j ∧
              C.genOf r k_idx ≠ C.genOf s k_idx ∧
              (∀ l : Fin n, l ≠ j → l ≠ k_idx → C.genOf r l = C.genOf s l) ∧
              bankOrb (C.bankOf r j) (x j) = β2 ∧
              bankOrb (C.bankOf s j) (x j) = α2 ∧
              bankOrb (C.bankOf r k_idx) (x k_idx) = β3 ∧
              bankOrb (C.bankOf s k_idx) (x k_idx) = α3
          · obtain ⟨hjk, hj_ne, hk_ne, hother, hbrj, hbsj, hbrk, hbsk⟩ := hcond
            rw [if_pos ⟨hjk, hj_ne, hk_ne, hother, hbrj, hbsj, hbrk, hbsk⟩]
            rw [Finset.sum_eq_single (genQMode j (C.genOf s j) (x j))]
            · rw [Finset.sum_eq_single (genQMode k_idx (C.genOf s k_idx) (x k_idx))]
              · dsimp only [F]
                have hlin0 : ∀ i, (modeLinForm C (genClkMode s) i - modeLinForm C (genClkMode r) i) +
                    ((modeLinForm C (genQMode j (C.genOf s j) (x j)) i - modeLinForm C (genQMode j (C.genOf r j) (x j)) i) +
                     (modeLinForm C (genQMode k_idx (C.genOf s k_idx) (x k_idx)) i - modeLinForm C (genQMode k_idx (C.genOf r k_idx) (x k_idx)) i)) = 0 := by
                  intro i
                  simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode]; unfold clkLinForm
                  have hdiff : (- ∑ l : Fin n, unitVec (qVar l (C.genOf s l)) i) -
                      (- ∑ l : Fin n, unitVec (qVar l (C.genOf r l)) i) =
                      ∑ l : Fin n, (unitVec (qVar l (C.genOf r l)) i - unitVec (qVar l (C.genOf s l)) i) := by
                    rw [Finset.sum_sub_distrib]; ring
                  rw [hdiff, ← Finset.sum_subset (Finset.subset_univ ({j, k_idx} : Finset (Fin n)))]
                  · rw [Finset.sum_pair hjk]; ring
                  · intro l _ hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                    rw [hother l hl.1 hl.2, sub_self]
                rw [if_pos ((hres_iff _ _ _ _ _ _).mpr hlin0), Matrix.smul_mulVec]
                rw [jwHop_3body_right_encGenState C r s x j k_idx hjk hrs hj_ne hk_ne hother]
                congr 1
                simp only [circuitEtaC, circuitEta_genClkMode, circuitEta_genQMode,
                  hs_par, hr_par, C.hgenBank_eq, hbrj, hbsj, hbrk, hbsk, ↓reduceIte, star_def, Complex.conj_ofReal]
                push_cast; ring
              · intro p3 _ hp3_ne
                dsimp only [F]; split_ifs with h0
                · rw [Matrix.smul_mulVec]
                  by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
                  exfalso
                  have hp3_ch : modeChan C p3 = α3 := by by_contra h; exact hp3 (circuitEta_supp C α3 p3 h)
                  have hp2_ch : modeChan C (genQMode j (C.genOf s j) (x j)) = α2 := by
                    rw [modeChan_genQMode, C.hgenBank_eq, hbsj]
                  have hlin := (hres_iff _ _ _ _ _ _).mp h0
                  simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
                  have hlin' : ∀ i, (clkLinForm C s i - clkLinForm C r i) +
                      ((modeLinForm C (genQMode j (C.genOf s j) (x j)) i - unitVec (qVar j (C.genOf r j)) i) +
                       (modeLinForm C p3 i - unitVec (qVar k_idx (C.genOf r k_idx)) i)) = 0 := by
                    intro i; rw [modeLinForm_genQMode]; exact hlin i
                  obtain ⟨_, _, ⟨rl3, rfl⟩, _, _, _⟩ := resonant_3body_unique_gen C true r s hpar j k_idx hjk
                    (by simp [hbankC _ _ hbrj]) (by simp [hbankD _ _ hbrk]) _ p3
                    (by simp [hp2_ch]; exact hα2) (by simp [hp3_ch]; exact hα3) hlin'
                  rw [modeChan_genQMode, C.hgenBank_eq] at hp3_ch
                  exact hp3_ne (by rw [hrail3 _ _ _ _ hbrk hp3_ch])
                · simp
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro p2 _ hp2_ne
              refine Finset.sum_eq_zero fun p3 _ => ?_
              dsimp only [F]; split_ifs with h0
              · rw [Matrix.smul_mulVec]
                by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
                by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
                exfalso
                have hp2_ch : modeChan C p2 = α2 := by by_contra h; exact hp2 (circuitEta_supp C α2 p2 h)
                have hp3_ch : modeChan C p3 = α3 := by by_contra h; exact hp3 (circuitEta_supp C α3 p3 h)
                have hlin := (hres_iff _ _ _ _ _ _).mp h0
                simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
                obtain ⟨_, ⟨rl2, rfl⟩, _, _, _, _⟩ := resonant_3body_unique_gen C true r s hpar j k_idx hjk
                  (by simp [hbankC _ _ hbrj]) (by simp [hbankD _ _ hbrk]) p2 p3
                  (by simp [hp2_ch]; exact hα2) (by simp [hp3_ch]; exact hα3) hlin
                rw [modeChan_genQMode, C.hgenBank_eq] at hp2_ch
                exact hp2_ne (by rw [hrail2 _ _ _ _ hbrj hp2_ch])
              · simp
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => ?_
            dsimp only [F]; split_ifs with h0
            · rw [Matrix.smul_mulVec]
              by_cases hbrj : bankOrb (C.bankOf r j) (x j) = β2
              · by_cases hbrk : bankOrb (C.bankOf r k_idx) (x k_idx) = β3
                · by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
                  by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
                  exfalso
                  have hbjC : C.bankOf r j = .C := hbankC _ _ hbrj
                  have hbkD : C.bankOf r k_idx = .D := hbankD _ _ hbrk
                  have hjk : j ≠ k_idx := by intro h; rw [h, hbkD] at hbjC; cases hbjC
                  have hp2_ch : modeChan C p2 = α2 := by by_contra h; exact hp2 (circuitEta_supp C α2 p2 h)
                  have hp3_ch : modeChan C p3 = α3 := by by_contra h; exact hp3 (circuitEta_supp C α3 p3 h)
                  have hlin := (hres_iff _ _ _ _ _ _).mp h0
                  simp_rw [modeLinForm_genClkMode, modeLinForm_genQMode] at hlin
                  obtain ⟨_, ⟨rl2, rfl⟩, ⟨rl3, rfl⟩, hj_ne, hk_ne, hother⟩ := resonant_3body_unique_gen C true r s hpar j k_idx hjk
                    (by simp [hbjC]) (by simp [hbkD]) p2 p3
                    (by simp [hp2_ch]; exact hα2) (by simp [hp3_ch]; exact hα3) hlin
                  rw [modeChan_genQMode, C.hgenBank_eq] at hp2_ch hp3_ch
                  have hrl2 := hrail2 _ _ _ _ hbrj hp2_ch
                  have hrl3 := hrail3 _ _ _ _ hbrk hp3_ch
                  rw [hrl2] at hp2_ch; rw [hrl3] at hp3_ch
                  exact hcond ⟨hjk, hj_ne, hk_ne, hother, hbrj, hp2_ch, hbrk, hp3_ch⟩
                · simp [circuitEtaC, circuitEta_genQMode, C.hgenBank_eq, hbrk]
              · simp [circuitEtaC, circuitEta_genQMode, C.hgenBank_eq, hbrj]
            · simp
        · intro q3 _ hq3_not
          refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => ?_
          dsimp only [F]; split_ifs with h0
          · rw [Matrix.smul_mulVec]
            by_cases hp1 : circuitEta C α1 (genClkMode s) = 0; · simp [circuitEtaC, hp1]
            by_cases hq1 : circuitEta C β1 (genClkMode r) = 0; · simp [circuitEtaC, hq1]
            by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
            by_cases hq2 : circuitEta C β2 (fQ j) = 0; · simp [circuitEtaC, hq2]
            by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
            by_cases hq3 : circuitEta C β3 q3 = 0; · simp [circuitEtaC, hq3]
            by_cases hocc3 : encGenState C r x q3 = true
            · exfalso
              obtain ⟨k_idx, rfl, _⟩ := qubit_annihilate_unique C β3 hβ3_nc r x q3 hq3 hocc3
              exact hq3_not (Finset.mem_image.mpr ⟨k_idx, Finset.mem_univ k_idx, rfl⟩)
            · rw [hterm_zero_of_unocc _ _ _ _ _ _ hp1 hq1 hp2 hq2 hp3 hq3 (Or.inr (Or.inr (Bool.eq_false_iff.mpr hocc3))), smul_zero]
          · simp
      · intro q2 _ hq2_not
        refine Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => ?_
        dsimp only [F]; split_ifs with h0
        · rw [Matrix.smul_mulVec]
          by_cases hp1 : circuitEta C α1 (genClkMode s) = 0; · simp [circuitEtaC, hp1]
          by_cases hq1 : circuitEta C β1 (genClkMode r) = 0; · simp [circuitEtaC, hq1]
          by_cases hp2 : circuitEta C α2 p2 = 0; · simp [circuitEtaC, hp2]
          by_cases hq2 : circuitEta C β2 q2 = 0; · simp [circuitEtaC, hq2]
          by_cases hp3 : circuitEta C α3 p3 = 0; · simp [circuitEtaC, hp3]
          by_cases hq3 : circuitEta C β3 q3 = 0; · simp [circuitEtaC, hq3]
          by_cases hocc2 : encGenState C r x q2 = true
          · exfalso
            obtain ⟨j, rfl, _⟩ := qubit_annihilate_unique C β2 hβ2_nc r x q2 hq2 hocc2
            exact hq2_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
          · rw [hterm_zero_of_unocc _ _ _ _ _ _ hp1 hq1 hp2 hq2 hp3 hq3 (Or.inr (Or.inl (Bool.eq_false_iff.mpr hocc2))), smul_zero]
        · simp
    by_cases hlt : r.val < L
    · by_cases hgt : 0 < r.val
      · let s1 : Fin (L + 1) := ⟨r.val + 1, by omega⟩
        let s2 : Fin (L + 1) := ⟨r.val - 1, by omega⟩
        have hne12 : genClkMode (n := n) (L := L) s1 ≠ genClkMode s2 := by
          intro h; have := congrArg Fin.val h; dsimp only [genClkMode, s1, s2] at this; omega
        rw [← Finset.sum_subset (Finset.subset_univ ({genClkMode s1, genClkMode s2} : Finset _))]
        · rw [Finset.sum_pair hne12, dif_pos hlt, dif_pos hgt]
          rw [hadj_eval s1 (Or.inl rfl), hadj_eval s2 (Or.inr (by dsimp [s2]; omega))]
        · intro p1 _ hp1_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp1_not
          exact hp1_only_adj p1 (fun _ => hp1_not.1) (fun _ => hp1_not.2)
      · let s1 : Fin (L + 1) := ⟨r.val + 1, by omega⟩
        rw [Finset.sum_eq_single (genClkMode s1)]
        · rw [dif_pos hlt, dif_neg hgt, add_zero, hadj_eval s1 (Or.inl rfl)]
        · intro p1 _ hp1_ne; exact hp1_only_adj p1 (fun _ => hp1_ne) (fun h => absurd h hgt)
        · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hgt : 0 < r.val
      · let s2 : Fin (L + 1) := ⟨r.val - 1, by omega⟩
        rw [Finset.sum_eq_single (genClkMode s2)]
        · rw [dif_neg hlt, dif_pos hgt, zero_add, hadj_eval s2 (Or.inr (by dsimp [s2]; omega))]
        · intro p1 _ hp1_ne; exact hp1_only_adj p1 (fun h => absurd h hlt) (fun _ => hp1_ne)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hlt, dif_neg hgt, add_zero]
        refine Finset.sum_eq_zero fun p1 _ => hp1_only_adj p1 (fun h => absurd h hlt) (fun h => absurd h hgt)
  · rw [if_neg hr_par]
    refine Finset.sum_eq_zero fun p3 _ => Finset.sum_eq_zero fun q3 _ =>
      Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ =>
      Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun q1 _ => ?_
    split_ifs with h0
    · rw [Matrix.smul_mulVec]
      by_cases hq1 : circuitEta C β1 q1 = 0; · simp [circuitEtaC, hq1]
      by_cases hocc1 : encGenState C r x q1 = true
      · exact absurd (clk_annihilate_unique C β1 hβ1_clk r x q1 hq1 hocc1).2 hr_par
      · have h21 : (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1)) *ᵥ (fockBasisVec (encGenState C r x)).ofLp = 0 := by rw [← Matrix.mulVec_mulVec, jwHop_mulVec_of_false p1 q1 _ (Bool.eq_false_iff.mpr hocc1), Matrix.mulVec_zero]
        rw [← Matrix.mulVec_mulVec, h21, Matrix.mulVec_zero, smul_zero]
    · simp


/-! ## Part 7E: Exact Resonant Action of `fixedImpurity10` on `|encGenState C r x⟩` -/

/-- Exact `2^n × 2^n` gate unitary of step `r : Fin L`. -/
noncomputable def stepGateMat {n L : ℕ} (C : ValidBankedCircuit n L) (r : Fin L) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  bankedGateMat (r.val % 2 == 0) (C.steps r)

/-- Sum of all 22 resonant monomial step terms for a single `(r, s)` transition,
    for `even = true` (`H_half`) or `even = false` (`H_halfᴴ`). -/
noncomputable def evalFixedHalf {n L : ℕ} (even : Bool) (C : ValidBankedCircuit n L)
    (r s : Fin (L + 1)) (x : Fin n → Bool) : (Fin (fixedImpurityModes n L) → Bool) → ℂ :=
  let hH := ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (twoBodyStepTerm C 0 0 r s x - twoBodyStepTerm C 1 1 r s x +
     twoBodyStepTerm C 0 1 r s x + twoBodyStepTerm C 1 0 r s x)
  let tPhase : ℂ := if even then Complex.exp (I * (Real.pi / 4 : ℂ)) else Complex.exp (-(I * (Real.pi / 4 : ℂ)))
  let hT := twoBodyStepTerm C 2 2 r s x + tPhase • twoBodyStepTerm C 3 3 r s x
  let hXf :=
    (twoBodyStepTerm C 2 0 r s x + twoBodyStepTerm C 3 1 r s x +
     twoBodyStepTerm C 0 2 r s x + twoBodyStepTerm C 1 3 r s x) +
    (twoBodyStepTerm C 6 0 r s x + twoBodyStepTerm C 7 1 r s x +
     twoBodyStepTerm C 0 6 r s x + twoBodyStepTerm C 1 7 r s x) +
    (twoBodyStepTerm C 8 2 r s x + twoBodyStepTerm C 9 3 r s x +
     twoBodyStepTerm C 2 8 r s x + twoBodyStepTerm C 3 9 r s x)
  let hCZ :=
    if even then
      (threeBodyStepTerm C 6 0 8 2 r s x + threeBodyStepTerm C 6 0 9 3 r s x) +
      (threeBodyStepTerm C 7 1 8 2 r s x - threeBodyStepTerm C 7 1 9 3 r s x)
    else
      (threeBodyStepTerm C 0 6 2 8 r s x + threeBodyStepTerm C 0 6 3 9 r s x) +
      (threeBodyStepTerm C 1 7 2 8 r s x - threeBodyStepTerm C 1 7 3 9 r s x)
  hH + hT + hXf + hCZ

lemma twoBodyStepTerm_eq_zero_of_two_changed {n L : ℕ} (C : ValidBankedCircuit n L)
    (α β : Fin 10) (r s : Fin (L + 1)) (x : Fin n → Bool)
    (j k : Fin n) (hjk : j ≠ k)
    (hj : C.genOf r j ≠ C.genOf s j) (hk : C.genOf r k ≠ C.genOf s k) :
    twoBodyStepTerm C α β r s x = 0 := by
  unfold twoBodyStepTerm
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun rl _ => ?_
  split_ifs with h
  · exfalso
    by_cases hlj : l = j
    · subst hlj; exact hk (h.2.1 k hjk.symm)
    · exact hj (h.2.1 j (Ne.symm hlj))
  · rfl

lemma threeBodyStepTerm_eq_zero_of_one_changed {n L : ℕ} (C : ValidBankedCircuit n L)
    (α2 β2 α3 β3 : Fin 10) (r s : Fin (L + 1)) (x : Fin n → Bool)
    (j : Fin n) (hother : ∀ l : Fin n, l ≠ j → C.genOf r l = C.genOf s l) :
    threeBodyStepTerm C α2 β2 α3 β3 r s x = 0 := by
  unfold threeBodyStepTerm
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · exfalso
    by_cases haj : a = j
    · subst haj; exact h.2.2.1 (hother b h.1.symm)
    · exact h.2.1 (hother a haj)
  · rfl

lemma twoBodyStepTerm_of_one_changed {n L : ℕ} (C : ValidBankedCircuit n L)
    (α β : Fin 10) (r s : Fin (L + 1)) (x : Fin n → Bool)
    (j : Fin n) (hj : C.genOf r j ≠ C.genOf s j)
    (hother : ∀ l : Fin n, l ≠ j → C.genOf r l = C.genOf s l) :
    twoBodyStepTerm C α β r s x =
    (if bankOrb (C.bankOf r j) (x j) = β ∧ bankOrb (C.bankOf s j) false = α then
      ((clkEta C s * clkEta C r * (qubitEta n L) ^ 2 : ℝ) : ℂ) •
      (fockBasisVec (encGenState C s (Function.update x j false))).ofLp else 0) +
    (if bankOrb (C.bankOf r j) (x j) = β ∧ bankOrb (C.bankOf s j) true = α then
      ((clkEta C s * clkEta C r * (qubitEta n L) ^ 2 : ℝ) : ℂ) •
      (fockBasisVec (encGenState C s (Function.update x j true))).ofLp else 0) := by
  unfold twoBodyStepTerm
  rw [Finset.sum_eq_single j]
  · rw [Fintype.sum_bool, add_comm]
    congr 1
    · by_cases h : bankOrb (C.bankOf r j) (x j) = β ∧ bankOrb (C.bankOf s j) false = α
      · rw [if_pos ⟨hj, hother, h.1, h.2⟩, if_pos h]
      · rw [if_neg (fun hc => h ⟨hc.2.2.1, hc.2.2.2⟩), if_neg h]
    · by_cases h : bankOrb (C.bankOf r j) (x j) = β ∧ bankOrb (C.bankOf s j) true = α
      · rw [if_pos ⟨hj, hother, h.1, h.2⟩, if_pos h]
      · rw [if_neg (fun hc => h ⟨hc.2.2.1, hc.2.2.2⟩), if_neg h]
  · intro l _ hlj
    refine Finset.sum_eq_zero fun rl _ => ?_
    rw [if_neg (fun hc => hc.1 (hother l hlj))]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma threeBodyStepTerm_of_two_changed {n L : ℕ} (C : ValidBankedCircuit n L)
    (α2 β2 α3 β3 : Fin 10) (r s : Fin (L + 1)) (x : Fin n → Bool)
    (j k : Fin n) (hjk : j ≠ k)
    (hj : C.genOf r j ≠ C.genOf s j) (hk : C.genOf r k ≠ C.genOf s k)
    (hother : ∀ l : Fin n, l ≠ j → l ≠ k → C.genOf r l = C.genOf s l)
    (hdisj : C.bankOf r j ≠ C.bankOf r k)
    (hβ2_ne_k : bankOrb (C.bankOf r k) (x k) ≠ β2) :
    threeBodyStepTerm C α2 β2 α3 β3 r s x =
    if bankOrb (C.bankOf r j) (x j) = β2 ∧ bankOrb (C.bankOf s j) (x j) = α2 ∧
       bankOrb (C.bankOf r k) (x k) = β3 ∧ bankOrb (C.bankOf s k) (x k) = α3 then
      ((clkEta C s * clkEta C r * (qubitEta n L) ^ 4 : ℝ) : ℂ) •
      (fockBasisVec (encGenState C s x)).ofLp
    else 0 := by
  unfold threeBodyStepTerm
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · by_cases h : bankOrb (C.bankOf r j) (x j) = β2 ∧ bankOrb (C.bankOf s j) (x j) = α2 ∧
          bankOrb (C.bankOf r k) (x k) = β3 ∧ bankOrb (C.bankOf s k) (x k) = α3
      · rw [if_pos ⟨hjk, hj, hk, hother, h.1, h.2.1, h.2.2.1, h.2.2.2⟩, if_pos h]
      · rw [if_neg (fun hc => h ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩), if_neg h]
    · intro b _ hbk
      rw [if_neg]; intro hc
      exact hc.2.2.1 (hother b hc.1.symm hbk)
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro a _ haj
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]; intro hc
    by_cases hak : a = k
    · subst hak; exact hβ2_ne_k hc.2.2.2.2.1
    · exact hc.2.1 (hother a haj hak)
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Single-step evaluation of `evalFixedHalf` for both forward (`r'.castSucc → r'.succ`)
    and backward (`r'.succ → r'.castSucc`) transitions! -/
lemma evalFixedHalf_step {n L : ℕ} (C : ValidBankedCircuit n L)
    (r' : Fin L) (fwd : Bool) (x : Fin n → Bool) :
    let r : Fin (L + 1) := if fwd then r'.castSucc else r'.succ
    let s : Fin (L + 1) := if fwd then r'.succ else r'.castSucc
    evalFixedHalf (r.val % 2 == 0) C r s x =
    ((effKrawtchoukScale C * Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((L - r'.val : ℕ) : ℝ)) : ℝ) : ℂ) •
      ∑ y : Fin n → Bool,
        (if fwd then stepGateMat C r' else (stepGateMat C r')ᴴ) y x •
        (fockBasisVec (encGenState C s y)).ofLp := by
  intro r s
  have hclk_comm : clkEta C s * clkEta C r = clkEta C r'.succ * clkEta C r'.castSucc := by
    cases fwd <;> simp [r, s, mul_comm]
  have hprod := clkEta_step_prod C r'
  have hval := C.hvalid r'
  have hgen := C.hgen_step r'
  have hbk := C.hbank_step r'
  -- Helper: genOf r l vs genOf s l
  have hgen_diff : ∀ l : Fin n, C.genOf r l ≠ C.genOf s l ↔ (C.steps r').actsOn l = true := by
    intro l
    have h1 := hgen l
    cases fwd <;> simp only [r, s, ↓reduceIte, Bool.false_eq_true]
    · constructor
      · intro hne; by_contra hact
        have hf : (C.steps r').actsOn l = false := Bool.eq_false_iff.mpr hact
        rw [hf] at h1; simp at h1; exact hne (Fin.ext h1)
      · intro hact heq; rw [hact] at h1; simp at h1
        have := congrArg Fin.val heq; omega
    · constructor
      · intro hne; by_contra hact
        have hf : (C.steps r').actsOn l = false := Bool.eq_false_iff.mpr hact
        rw [hf] at h1; simp at h1; exact hne (Fin.ext h1.symm)
      · intro hact heq; rw [hact] at h1; simp at h1
        have := congrArg Fin.val heq; omega
  cases hg : C.steps r' with
  | H j =>
    have hj_ne : C.genOf r j ≠ C.genOf s j := (hgen_diff j).mpr (by simp [hg, BankedGate.actsOn])
    have hother : ∀ l : Fin n, l ≠ j → C.genOf r l = C.genOf s l := by
      intro l hlj; by_contra hne
      have := (hgen_diff l).mp hne; simp [hg, BankedGate.actsOn, hlj] at this
    have hbrj : C.bankOf r j = .A := by
      rw [hg] at hval; simp only [BankedGate.validAt] at hval
      cases fwd <;> simp only [r, ↓reduceIte, Bool.false_eq_true]
      · rw [hbk j, hg]; simp [BankedGate.nextBank]
      · exact hval
    have hbsj : C.bankOf s j = .A := by
      rw [hg] at hval; simp only [BankedGate.validAt] at hval
      cases fwd <;> simp only [s, ↓reduceIte, Bool.false_eq_true]
      · exact hval
      · rw [hbk j, hg]; simp [BankedGate.nextBank]
    have hamp : clkEta C s * clkEta C r * (qubitEta n L) ^ 2 =
        effKrawtchoukScale C * Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((L - r'.val : ℕ) : ℝ)) := by
      rw [hclk_comm]; rw [hg] at hprod; simpa [stepAlpha] using hprod
    unfold evalFixedHalf
    simp only [threeBodyStepTerm_eq_zero_of_one_changed C _ _ _ _ r s x j hother,
      twoBodyStepTerm_of_one_changed C _ _ r s x j hj_ne hother, hbrj, hbsj, hamp]
    -- Collapse RHS sum over y to {update x j false, update x j true}
    let fY : Bool → (Fin n → Bool) := fun b => Function.update x j b
    have hfY_inj : Set.InjOn fY (Finset.univ : Finset Bool) := by
      intro b1 _ b2 _ h; have := congrFun h j; simpa [fY] using this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fY))]
    · rw [Finset.sum_image hfY_inj, Fintype.sum_bool, add_comm]
      dsimp only [fY]
      -- Case on x j and fwd (H is Hermitian!)
      have hH_mat : ∀ (b : Bool),
          (if fwd then stepGateMat C r' else (stepGateMat C r')ᴴ) (Function.update x j b) x =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x j = true ∧ b = true then (-1 : ℂ) else 1) := by
        intro b
        cases fwd <;> simp only [stepGateMat, hg, bankedGateMat, Matrix.conjTranspose_apply,
          Matrix.of_apply, ↓reduceIte, Bool.false_eq_true]
        · have hall : ∀ q, q ≠ j → x q = Function.update x j b q := fun q hq => (Function.update_of_ne hq b x).symm
          rw [if_pos hall]; simp only [Function.update_self, star_mul', Complex.star_def, Complex.conj_ofReal]
          cases x j <;> cases b <;> simp
        · have hall : ∀ q, q ≠ j → Function.update x j b q = x q := fun q hq => Function.update_of_ne hq b x
          rw [if_pos hall]; simp only [Function.update_self]
      rw [hH_mat false, hH_mat true]
      cases hx : x j <;> simp [bankOrb, smul_add, smul_smul, mul_comm, add_comm, sub_eq_add_neg]
    · intro y _ hy
      have hne : ¬ ∀ q, q ≠ j → y q = x q := by
        intro hall; apply hy; rw [Finset.mem_image]
        refine ⟨y j, Finset.mem_univ _, ?_⟩
        funext q; by_cases hqj : q = j
        · subst hqj; simp [fY]
        · simp [fY, hqj, hall q hqj]
      have hne' : ¬ ∀ q, q ≠ j → x q = y q := fun h => hne fun q hq => (h q hq).symm
      cases fwd <;> simp [stepGateMat, hg, bankedGateMat, hne, hne']
  | T j =>
    have hj_ne : C.genOf r j ≠ C.genOf s j := (hgen_diff j).mpr (by simp [hg, BankedGate.actsOn])
    have hother : ∀ l : Fin n, l ≠ j → C.genOf r l = C.genOf s l := by
      intro l hlj; by_contra hne
      have := (hgen_diff l).mp hne; simp [hg, BankedGate.actsOn, hlj] at this
    have hbrj : C.bankOf r j = .B := by
      rw [hg] at hval; simp only [BankedGate.validAt] at hval
      cases fwd <;> simp only [r, ↓reduceIte, Bool.false_eq_true]
      · rw [hbk j, hg]; simp [BankedGate.nextBank]
      · exact hval
    have hbsj : C.bankOf s j = .B := by
      rw [hg] at hval; simp only [BankedGate.validAt] at hval
      cases fwd <;> simp only [s, ↓reduceIte, Bool.false_eq_true]
      · exact hval
      · rw [hbk j, hg]; simp [BankedGate.nextBank]
    have hamp : clkEta C s * clkEta C r * (qubitEta n L) ^ 2 =
        effKrawtchoukScale C * Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((L - r'.val : ℕ) : ℝ)) := by
      rw [hclk_comm]; rw [hg] at hprod; simpa [stepAlpha] using hprod
    unfold evalFixedHalf
    simp only [threeBodyStepTerm_eq_zero_of_one_changed C _ _ _ _ r s x j hother,
      twoBodyStepTerm_of_one_changed C _ _ r s x j hj_ne hother, hbrj, hbsj, hamp]
    rw [Finset.sum_eq_single x]
    · have hT_diag : (if fwd then stepGateMat C r' else (stepGateMat C r')ᴴ) x x =
          if x j = false then 1
          else if (r.val % 2 == 0) = true then Complex.exp (I * (Real.pi / 4 : ℂ))
          else Complex.exp (-(I * (Real.pi / 4 : ℂ))) := by
        have hstar1 : star (Complex.exp (I * (Real.pi / 4 : ℂ))) = Complex.exp (-(I * (Real.pi / 4 : ℂ))) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1; simp [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
        have hstar2 : star (Complex.exp (-(I * (Real.pi / 4 : ℂ)))) = Complex.exp (I * (Real.pi / 4 : ℂ)) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1; simp [map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
        cases fwd <;> simp only [r, stepGateMat, hg, bankedGateMat, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_apply_eq, Pi.star_apply, ↓reduceIte, Bool.false_eq_true]
        · have hpar : ((r'.succ.val % 2 == 0) = true) ↔ ¬ ((r'.val % 2 == 0) = true) := by
            simp only [Fin.val_succ, beq_iff_eq]; omega
          cases hx : x j
          · simp
          · by_cases hev : (r'.val % 2 == 0) = true
            · have hevN : r'.val % 2 = 0 := by simpa using hev
              have hoddN : (r'.val + 1) % 2 ≠ 0 := by omega
              simp [hev, hevN, hoddN, hstar1]
            · have hevN : r'.val % 2 ≠ 0 := by simpa using hev
              have hev2N : (r'.val + 1) % 2 = 0 := by omega
              simp [hev, hevN, hev2N, hstar2]
        · simp [Fin.val_castSucc]
      rw [hT_diag]
      cases hx : x j
      · have hupd : Function.update x j false = x := by funext q; by_cases h : q = j <;> simp [h, hx]
        simp [bankOrb, hupd]
      · have hupd : Function.update x j true = x := by funext q; by_cases h : q = j <;> simp [h, hx]
        simp [bankOrb, hupd, smul_smul, mul_comm]
    · intro y _ hyx
      cases fwd <;> simp [stepGateMat, hg, bankedGateMat, hyx, hyx.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  | Xfer j src dst =>
    have hj_ne : C.genOf r j ≠ C.genOf s j := (hgen_diff j).mpr (by simp [hg, BankedGate.actsOn])
    have hother : ∀ l : Fin n, l ≠ j → C.genOf r l = C.genOf s l := by
      intro l hlj; by_contra hne
      have := (hgen_diff l).mp hne; simp [hg, BankedGate.actsOn, hlj] at this
    rw [hg] at hval; simp only [BankedGate.validAt] at hval
    have hbrs : (C.bankOf r j = src ∧ C.bankOf s j = dst) ∨ (C.bankOf r j = dst ∧ C.bankOf s j = src) := by
      cases fwd <;> simp only [r, s, ↓reduceIte, Bool.false_eq_true]
      · right; exact ⟨by rw [hbk j, hg]; simp [BankedGate.nextBank], hval.1⟩
      · left; exact ⟨hval.1, by rw [hbk j, hg]; simp [BankedGate.nextBank]⟩
    have hamp : clkEta C s * clkEta C r * (qubitEta n L) ^ 2 =
        effKrawtchoukScale C * Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((L - r'.val : ℕ) : ℝ)) := by
      rw [hclk_comm]; rw [hg] at hprod; simpa [stepAlpha] using hprod
    unfold evalFixedHalf
    simp only [threeBodyStepTerm_eq_zero_of_one_changed C _ _ _ _ r s x j hother,
      twoBodyStepTerm_of_one_changed C _ _ r s x j hj_ne hother, hamp]
    rw [Finset.sum_eq_single x]
    · have h1 : (if fwd then stepGateMat C r' else (stepGateMat C r')ᴴ) x x = 1 := by
        cases fwd <;> simp [stepGateMat, hg, bankedGateMat]
      rw [h1, one_smul]
      rcases hval.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hbrs with ⟨hbrj, hbsj⟩ | ⟨hbrj, hbsj⟩ <;> rw [hbrj, hbsj] <;>
        cases hx : x j <;>
        (have hupd : Function.update x j (x j) = x := Function.update_eq_self j x;
         try rw [hx] at hupd;
         simp [bankOrb, hupd])
    · intro y _ hyx
      cases fwd <;> simp [stepGateMat, hg, bankedGateMat, hyx, hyx.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  | CZ j k hjk =>
    have hj_ne : C.genOf r j ≠ C.genOf s j := (hgen_diff j).mpr (by simp [hg, BankedGate.actsOn])
    have hk_ne : C.genOf r k ≠ C.genOf s k := (hgen_diff k).mpr (by simp [hg, BankedGate.actsOn])
    have hother : ∀ l : Fin n, l ≠ j → l ≠ k → C.genOf r l = C.genOf s l := by
      intro l hlj hlk; by_contra hne
      have := (hgen_diff l).mp hne; simp [hg, BankedGate.actsOn, hlj, hlk] at this
    have hamp : clkEta C s * clkEta C r * (qubitEta n L) ^ 4 =
        effKrawtchoukScale C * Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((L - r'.val : ℕ) : ℝ)) := by
      rw [hclk_comm]; rw [hg] at hprod; simpa [stepAlpha] using hprod
    rw [hg] at hval; simp only [BankedGate.validAt] at hval
    -- Determine banks of (j, k) at r and s depending on parity of r!
    have hbanks :
        ((r.val % 2 == 0) = true → C.bankOf r j = .A ∧ C.bankOf r k = .B ∧ C.bankOf s j = .C ∧ C.bankOf s k = .D) ∧
        ((r.val % 2 == 0) = false → C.bankOf r j = .C ∧ C.bankOf r k = .D ∧ C.bankOf s j = .A ∧ C.bankOf s k = .B) := by
      cases fwd <;> simp only [r, s, ↓reduceIte, Bool.false_eq_true]
      · constructor
        · intro hev
          have hodd : (r'.val % 2 == 0) = false := by
            simp only [Fin.val_succ, beq_iff_eq] at hev; simp only [beq_eq_false_iff_ne]; omega
          rw [hodd] at hval; simp only [Bool.false_eq_true, ↓reduceIte] at hval
          refine ⟨?_, ?_, hval.1, hval.2⟩
          · rw [hbk j, hg]; simp [BankedGate.nextBank, hodd]
          · rw [hbk k, hg]; simp [BankedGate.nextBank, hjk.symm, hodd]
        · intro hodd
          have hev : (r'.val % 2 == 0) = true := by
            simp only [Fin.val_succ, beq_eq_false_iff_ne] at hodd; simp only [beq_iff_eq]; omega
          rw [hev] at hval; simp only [↓reduceIte] at hval
          refine ⟨?_, ?_, hval.1, hval.2⟩
          · rw [hbk j, hg]; simp [BankedGate.nextBank, hev]
          · rw [hbk k, hg]; simp [BankedGate.nextBank, hjk.symm, hev]
      · constructor
        · intro hev
          simp only [Fin.val_castSucc] at hev
          rw [hev] at hval; simp only [↓reduceIte] at hval
          refine ⟨hval.1, hval.2, ?_, ?_⟩
          · rw [hbk j, hg]; simp [BankedGate.nextBank, hev]
          · rw [hbk k, hg]; simp [BankedGate.nextBank, hjk.symm, hev]
        · intro hodd
          simp only [Fin.val_castSucc] at hodd
          rw [hodd] at hval; simp only [Bool.false_eq_true, ↓reduceIte] at hval
          refine ⟨hval.1, hval.2, ?_, ?_⟩
          · rw [hbk j, hg]; simp [BankedGate.nextBank, hodd]
          · rw [hbk k, hg]; simp [BankedGate.nextBank, hjk.symm, hodd]
    unfold evalFixedHalf
    simp only [twoBodyStepTerm_eq_zero_of_two_changed C _ _ r s x j k hjk hj_ne hk_ne]
    rw [Finset.sum_eq_single x]
    · have hCZ_diag : (if fwd then stepGateMat C r' else (stepGateMat C r')ᴴ) x x =
          if x j = true ∧ x k = true then (-1 : ℂ) else 1 := by
        cases fwd <;> simp only [stepGateMat, hg, bankedGateMat, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_apply_eq, Pi.star_apply, ↓reduceIte, Bool.false_eq_true]
        · split_ifs <;> simp
      rw [hCZ_diag]
      cases hpar : (r.val % 2 == 0)
      · obtain ⟨hbrj, hbrk, hbsj, hbsk⟩ := hbanks.2 hpar
        have hdisj : C.bankOf r j ≠ C.bankOf r k := by rw [hbrj, hbrk]; decide
        have hne6 : bankOrb (C.bankOf r k) (x k) ≠ 6 := by rw [hbrk]; cases x k <;> decide
        have hne7 : bankOrb (C.bankOf r k) (x k) ≠ 7 := by rw [hbrk]; cases x k <;> decide
        have h3_06_28 := threeBodyStepTerm_of_two_changed C 0 6 2 8 r s x j k hjk hj_ne hk_ne hother hdisj hne6
        have h3_06_39 := threeBodyStepTerm_of_two_changed C 0 6 3 9 r s x j k hjk hj_ne hk_ne hother hdisj hne6
        have h3_17_28 := threeBodyStepTerm_of_two_changed C 1 7 2 8 r s x j k hjk hj_ne hk_ne hother hdisj hne7
        have h3_17_39 := threeBodyStepTerm_of_two_changed C 1 7 3 9 r s x j k hjk hj_ne hk_ne hother hdisj hne7
        simp only [Bool.false_eq_true, ↓reduceIte, h3_06_28, h3_06_39, h3_17_28, h3_17_39,
          hbrj, hbrk, hbsj, hbsk, hamp]
        cases x j <;> cases x k <;> simp [bankOrb, smul_neg]
      · obtain ⟨hbrj, hbrk, hbsj, hbsk⟩ := hbanks.1 hpar
        have hdisj : C.bankOf r j ≠ C.bankOf r k := by rw [hbrj, hbrk]; decide
        have hne0 : bankOrb (C.bankOf r k) (x k) ≠ 0 := by rw [hbrk]; cases x k <;> decide
        have hne1 : bankOrb (C.bankOf r k) (x k) ≠ 1 := by rw [hbrk]; cases x k <;> decide
        have h3_60_82 := threeBodyStepTerm_of_two_changed C 6 0 8 2 r s x j k hjk hj_ne hk_ne hother hdisj hne0
        have h3_60_93 := threeBodyStepTerm_of_two_changed C 6 0 9 3 r s x j k hjk hj_ne hk_ne hother hdisj hne0
        have h3_71_82 := threeBodyStepTerm_of_two_changed C 7 1 8 2 r s x j k hjk hj_ne hk_ne hother hdisj hne1
        have h3_71_93 := threeBodyStepTerm_of_two_changed C 7 1 9 3 r s x j k hjk hj_ne hk_ne hother hdisj hne1
        simp only [↓reduceIte, h3_60_82, h3_60_93, h3_71_82, h3_71_93,
          hbrj, hbrk, hbsj, hbsk, hamp]
        cases x j <;> cases x k <;> simp [bankOrb, smul_neg]
    · intro y _ hyx
      cases fwd <;> simp [stepGateMat, hg, bankedGateMat, hyx, hyx.symm]
    · intro h; exact absurd (Finset.mem_univ x) h

/-- **Main Resonant Circuit Action Theorem**:
    The resonant part `resPart ε (fixedImpurity10 (circuitEtaC C))` of the **fixed,
    circuit-independent** 10-orbital bare impurity interaction acts **identically** as the
    Krawtchouk-weighted Feynman–Kitaev circuit Hamiltonian of `C` on every encoded basis state
    `|encGenState C r x⟩`! -/
theorem resPart_fixedImpurity10_mulVec_encGenState {n L : ℕ} (C : ValidBankedCircuit n L)
    (k : Fin (fixedImpurityModes n L) → ℕ)
    (hk_2 : ∀ p1 q1 p2 q2,
      ((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i) = 0)
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      ((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
        ((modeLinForm C p2 i - modeLinForm C q2 i) + (modeLinForm C p3 i - modeLinForm C q3 i)) = 0)
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (r : Fin (L + 1)) (x : Fin n → Bool) :
    resPart (fun p => (k p : ℝ) * Δ_det) (fixedImpurity10 (circuitEtaC C)) *ᵥ
      (fockBasisVec (encGenState C r x)).ofLp =
    (if hr : r.val < L then
      ((effKrawtchoukScale C * Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
        ∑ y : Fin n → Bool, stepGateMat C ⟨r.val, hr⟩ y x •
          (fockBasisVec (encGenState C ⟨r.val + 1, by omega⟩ y)).ofLp
     else 0) +
    (if hr : 0 < r.val then
      ((effKrawtchoukScale C * Real.sqrt (((r.val : ℕ) : ℝ) * ((L - (r.val - 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
        ∑ y : Fin n → Bool, (stepGateMat C ⟨r.val - 1, by omega⟩)ᴴ y x •
          (fockBasisVec (encGenState C ⟨r.val - 1, by omega⟩ y)).ofLp
     else 0) := by
  set ε : Fin (fixedImpurityModes n L) → ℝ := fun p => (k p : ℝ) * Δ_det
  -- Step 1: Expand fixedImpurity10 (circuitEtaC C) into monomials and apply our 4 monomial lemmas!
  have h2L := fun (α2 β2 : Fin 10) (hα2 : α2 ≠ 4 ∧ α2 ≠ 5) (hβ2 : β2 ≠ 4 ∧ β2 ≠ 5) =>
    resPart_twoBody_encGenState C k hk_2 Δ_det hΔ 5 4 α2 β2 (Or.inl ⟨rfl, rfl⟩) hα2 hβ2 r x
  have h2R := fun (α2 β2 : Fin 10) (hα2 : α2 ≠ 4 ∧ α2 ≠ 5) (hβ2 : β2 ≠ 4 ∧ β2 ≠ 5) =>
    resPart_twoBody_right_encGenState C k hk_2 Δ_det hΔ 4 5 α2 β2 (Or.inr ⟨rfl, rfl⟩) hα2 hβ2 r x
  have h3L := fun (α2 β2 α3 β3 : Fin 10) (hα2 : α2 = 6 ∨ α2 = 7) (hβ2 : β2 = 0 ∨ β2 = 1)
      (hα3 : α3 = 8 ∨ α3 = 9) (hβ3 : β3 = 2 ∨ β3 = 3)
      (hr2 : ∀ b1 b2 rl1 rl2, bankOrb b1 rl1 = β2 → bankOrb b2 rl2 = α2 → rl2 = rl1)
      (hr3 : ∀ b1 b2 rl1 rl2, bankOrb b1 rl1 = β3 → bankOrb b2 rl2 = α3 → rl2 = rl1) =>
    resPart_threeBody_encGenState C k hk_3 Δ_det hΔ 5 4 α2 β2 α3 β3 (Or.inl ⟨rfl, rfl⟩)
      hα2 hβ2 hα3 hβ3 hr2 hr3 r x
  have h3R := fun (α2 β2 α3 β3 : Fin 10) (hα2 : α2 = 0 ∨ α2 = 1) (hβ2 : β2 = 6 ∨ β2 = 7)
      (hα3 : α3 = 2 ∨ α3 = 3) (hβ3 : β3 = 8 ∨ β3 = 9)
      (hr2 : ∀ b1 b2 rl1 rl2, bankOrb b1 rl1 = β2 → bankOrb b2 rl2 = α2 → rl2 = rl1)
      (hr3 : ∀ b1 b2 rl1 rl2, bankOrb b1 rl1 = β3 → bankOrb b2 rl2 = α3 → rl2 = rl1) =>
    resPart_threeBody_right_encGenState C k hk_3 Δ_det hΔ 4 5 α2 β2 α3 β3 (Or.inr ⟨rfl, rfl⟩)
      hα2 hβ2 hα3 hβ3 hr2 hr3 r x
  have hstar_exp : star (Complex.exp (I * (Real.pi / 4 : ℂ))) = Complex.exp (-(I * (Real.pi / 4 : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  -- Algebraic expansion of fixedImpurity10 into H_half and H_halfᴴ monomials
  have hsplit : resPart ε (fixedImpurity10 (circuitEtaC C)) *ᵥ (fockBasisVec (encGenState C r x)).ofLp =
      (if hr : r.val < L then evalFixedHalf (r.val % 2 == 0) C r ⟨r.val + 1, by omega⟩ x else 0) +
      (if hr : 0 < r.val then evalFixedHalf (r.val % 2 == 0) C r ⟨r.val - 1, by omega⟩ x else 0) := by
    unfold fixedImpurity10
    dsimp only
    -- Distribute conjTranspose, mul, add, sub, smul, resPart, and mulVec
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      resPart_add, resPart_sub, resPart_smul,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hstar_exp]
    -- Re-associate products so each monomial matches h2L, h2R, h3L, h3R
    have hassoc2 : ∀ (A B C1 D : Matrix (Fin (fixedImpurityModes n L) → Bool) (Fin (fixedImpurityModes n L) → Bool) ℂ),
        A * (B * (C1 * D)) = (A * B) * (C1 * D) := fun _ _ _ _ => by simp only [Matrix.mul_assoc]
    have hassoc3_fix : ∀ (A B C1 D E F : Matrix (Fin (fixedImpurityModes n L) → Bool) (Fin (fixedImpurityModes n L) → Bool) ℂ),
        ((A * B) * (C1 * D)) * (E * F) = (A * B) * ((C1 * D) * (E * F)) := fun _ _ _ _ _ _ => Matrix.mul_assoc _ _ _
    simp only [hassoc2]; simp only [hassoc3_fix]
    -- Apply h2L, h2R, h3L, h3R to every monomial!
    rw [
      -- H_half (18 two-body + 4 three-body)
      h2L 0 0 (by decide) (by decide), h2L 1 1 (by decide) (by decide),
      h2L 0 1 (by decide) (by decide), h2L 1 0 (by decide) (by decide),
      h2L 2 2 (by decide) (by decide), h2L 3 3 (by decide) (by decide),
      h2L 2 0 (by decide) (by decide), h2L 3 1 (by decide) (by decide),
      h2L 0 2 (by decide) (by decide), h2L 1 3 (by decide) (by decide),
      h2L 6 0 (by decide) (by decide), h2L 7 1 (by decide) (by decide),
      h2L 0 6 (by decide) (by decide), h2L 1 7 (by decide) (by decide),
      h2L 8 2 (by decide) (by decide), h2L 9 3 (by decide) (by decide),
      h2L 2 8 (by decide) (by decide), h2L 3 9 (by decide) (by decide),
      h3L 6 0 8 2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢),
      h3L 6 0 9 3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢),
      h3L 7 1 8 2 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢),
      h3L 7 1 9 3 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢),
      -- H_halfᴴ (18 two-body + 4 three-body)
      h2R 0 0 (by decide) (by decide), h2R 1 1 (by decide) (by decide),
      h2R 1 0 (by decide) (by decide), h2R 0 1 (by decide) (by decide),
      h2R 2 2 (by decide) (by decide), h2R 3 3 (by decide) (by decide),
      h2R 0 2 (by decide) (by decide), h2R 1 3 (by decide) (by decide),
      h2R 2 0 (by decide) (by decide), h2R 3 1 (by decide) (by decide),
      h2R 0 6 (by decide) (by decide), h2R 1 7 (by decide) (by decide),
      h2R 6 0 (by decide) (by decide), h2R 7 1 (by decide) (by decide),
      h2R 2 8 (by decide) (by decide), h2R 3 9 (by decide) (by decide),
      h2R 8 2 (by decide) (by decide), h2R 9 3 (by decide) (by decide),
      h3R 0 6 2 8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢),
      h3R 0 6 3 9 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢),
      h3R 1 7 2 8 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢),
      h3R 1 7 3 9 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢)
        (fun b1 b2 r1 r2 h1 h2 => by cases b1 <;> cases b2 <;> cases r1 <;> cases r2 <;> simp [bankOrb] at h1 h2 ⊢)]
    have h45 : ((4 : Fin 10) = 5) = False := by decide
    have h54 : ((5 : Fin 10) = 4) = False := by decide
    have hstar_s2 : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    -- Case on parity of r and whether r.val < L, 0 < r.val
    cases hpar : (r.val % 2 == 0) <;> simp only [↓reduceIte, Bool.false_eq_true,
      h45, h54, hstar_s2, evalFixedHalf, smul_zero, add_zero, zero_add, sub_zero]
    · by_cases hlt : r.val < L <;> by_cases hgt : 0 < r.val <;>
        simp only [dif_pos, dif_neg, hlt, hgt, not_false_eq_true, smul_add, smul_sub, smul_zero, add_zero, zero_add, sub_zero] <;>
        (funext σ; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring)
    · by_cases hlt : r.val < L <;> by_cases hgt : 0 < r.val <;>
        simp only [dif_pos, dif_neg, hlt, hgt, not_false_eq_true, smul_add, smul_sub, smul_zero, add_zero, zero_add, sub_zero] <;>
        (funext σ; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring)
  rw [hsplit]
  congr 1
  · by_cases hlt : r.val < L
    · rw [dif_pos hlt, dif_pos hlt]
      have hfwd := evalFixedHalf_step C ⟨r.val, hlt⟩ true x
      simpa only [Fin.castSucc_mk, Fin.succ_mk, ↓reduceIte] using hfwd
    · rw [dif_neg hlt, dif_neg hlt]
  · by_cases hgt : 0 < r.val
    · rw [dif_pos hgt, dif_pos hgt]
      have hbwd := evalFixedHalf_step C ⟨r.val - 1, by omega⟩ false x
      have hsucc : (⟨r.val - 1, by omega⟩ : Fin L).succ = r := by apply Fin.ext; simp; omega
      have hsub1 : (r.val - 1) + 1 = r.val := by omega
      simpa only [hsucc, Fin.castSucc_mk, hsub1, Bool.false_eq_true, ↓reduceIte] using hbwd
    · rw [dif_neg hgt, dif_neg hgt]


/-! ## Part 8: End-to-End Fixed-Impurity Star-Graph BQP-Hardness Closure with Explicit Polynomial Bounds -/

section Part8
open scoped Matrix.Norms.L2Operator

/-- Cumulative circuit unitary `circuitPrefixU C r = U_{r-1} ⋯ U_0` on `n` qubits. -/
noncomputable def circuitPrefixU {n L : ℕ} (C : ValidBankedCircuit n L) :
    Fin (L + 1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun r => Nat.rec (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (fun m prev => if hm : m < L then stepGateMat C ⟨m, hm⟩ * prev else prev)
    r.val

lemma circuitPrefixU_zero {n L : ℕ} (C : ValidBankedCircuit n L) :
    circuitPrefixU C 0 = 1 := rfl

lemma circuitPrefixU_step {n L : ℕ} (C : ValidBankedCircuit n L) (r : Fin L) :
    stepGateMat C r * circuitPrefixU C r.castSucc = circuitPrefixU C r.succ := by
  dsimp only [circuitPrefixU, Fin.val_succ, Fin.val_castSucc]
  rw [dif_pos r.isLt]

lemma stepGateMat_unitary {n L : ℕ} (C : ValidBankedCircuit n L) (r : Fin L) :
    stepGateMat C r * (stepGateMat C r)ᴴ = 1 ∧ (stepGateMat C r)ᴴ * stepGateMat C r = 1 :=
  bankedGateMat_unitary (r.val % 2 == 0) (C.steps r)

lemma circuitPrefixU_step_adj {n L : ℕ} (C : ValidBankedCircuit n L) (r : Fin L) :
    (stepGateMat C r)ᴴ * circuitPrefixU C r.succ = circuitPrefixU C r.castSucc := by
  rw [← circuitPrefixU_step C r, ← Matrix.mul_assoc, (stepGateMat_unitary C r).2, Matrix.one_mul]

/-- Data-register amplitude `fixedDataState C r x0 x = (circuitPrefixU C r) x x0`. -/
noncomputable def fixedDataState {n L : ℕ} (C : ValidBankedCircuit n L)
    (r : Fin (L + 1)) (x0 x : Fin n → Bool) : ℂ :=
  circuitPrefixU C r x x0

lemma fixedDataState_zero {n L : ℕ} (C : ValidBankedCircuit n L) (x0 x : Fin n → Bool) :
    fixedDataState C 0 x0 x = (fockBasisVec x0).ofLp x := by
  simp only [fixedDataState, circuitPrefixU_zero, Matrix.one_apply, fockBasisVec]

lemma fixedDataState_step_fwd {n L : ℕ} (C : ValidBankedCircuit n L)
    (r : Fin L) (x0 y : Fin n → Bool) :
    ∑ x : Fin n → Bool, stepGateMat C r y x * fixedDataState C r.castSucc x0 x =
      fixedDataState C r.succ x0 y := by
  have h := congrFun (congrFun (circuitPrefixU_step C r) y) x0
  simpa only [Matrix.mul_apply, fixedDataState] using h

lemma fixedDataState_step_bwd {n L : ℕ} (C : ValidBankedCircuit n L)
    (r : Fin L) (x0 y : Fin n → Bool) :
    ∑ x : Fin n → Bool, (stepGateMat C r)ᴴ y x * fixedDataState C r.succ x0 x =
      fixedDataState C r.castSucc x0 y := by
  have h := congrFun (congrFun (circuitPrefixU_step_adj C r) y) x0
  simpa only [Matrix.mul_apply, fixedDataState] using h

/-- `encGenState` is injective in `(r, x)`. -/
lemma encGenState_injective {n L : ℕ} (C : ValidBankedCircuit n L)
    {r1 r2 : Fin (L + 1)} {x1 x2 : Fin n → Bool}
    (h : encGenState C r1 x1 = encGenState C r2 x2) :
    r1 = r2 ∧ x1 = x2 := by
  have hr : r1 = r2 := by
    have hclk := congrFun h (genClkMode r1)
    rw [encGenState_genClkMode, encGenState_genClkMode] at hclk
    simp only [beq_self_eq_true] at hclk
    exact beq_iff_eq.mp hclk.symm
  subst hr
  refine ⟨rfl, funext fun j => ?_⟩
  have hq := congrFun h (genQMode j (C.genOf r1 j) (x1 j))
  rw [encGenState_genQMode, encGenState_genQMode] at hq
  simp only [beq_self_eq_true, Bool.true_and] at hq
  exact (beq_iff_eq.mp hq.symm).symm

/-- Integer energy `k (genQMode j m rail)` is independent of the dual-rail bit `rail`. -/
lemma k_genQMode_indep_rail {n L : ℕ} (C : ValidBankedCircuit n L)
    (k : Fin (fixedImpurityModes n L) → ℕ)
    (hk_2 : ∀ p1 q1 p2 q2,
      ((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i) = 0)
    (j : Fin n) (m : Fin (L + 1)) (rail1 rail2 : Bool) :
    k (genQMode j m rail1) = k (genQMode j m rail2) := by
  have h0 : ((k (genClkMode 0) : ℤ) - k (genClkMode 0)) +
      ((k (genQMode j m rail1) : ℤ) - k (genQMode j m rail2)) = 0 := by
    rw [hk_2]
    intro i
    rw [modeLinForm_genQMode, modeLinForm_genQMode]
    ring
  omega

/-- Every encoded generational state `encGenState C r x` has the **exact same** unperturbed
    Fock energy `E_enc = fermiSeaEnergy ε (encGenState C 0 (fun _ => false))`. -/
lemma fermiSeaEnergy_encGenState_const {n L : ℕ} (C : ValidBankedCircuit n L)
    (k : Fin (fixedImpurityModes n L) → ℕ)
    (hk_2 : ∀ p1 q1 p2 q2,
      ((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i) = 0)
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      ((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
        ((modeLinForm C p2 i - modeLinForm C q2 i) + (modeLinForm C p3 i - modeLinForm C q3 i)) = 0)
    (Δ_det : ℝ) (r : Fin (L + 1)) (x : Fin n → Bool) :
    fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encGenState C r x) =
      fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encGenState C 0 (fun _ => false)) := by
  -- Express fermiSeaEnergy as (k(clk r) + ∑ j, k(q_j(r))) * Δ_det
  have hsum_eq : ∀ (s : Fin (L + 1)) (y : Fin n → Bool),
      fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (encGenState C s y) =
      (((k (genClkMode s) : ℤ) + ∑ j : Fin n, (k (genQMode j (C.genOf s j) false) : ℤ) : ℤ) : ℝ) * Δ_det := by
    intro s y
    unfold fermiSeaEnergy
    have hfactor : ∑ p : Fin (fixedImpurityModes n L), (if encGenState C s y p then (k p : ℝ) * Δ_det else 0) =
        (∑ p : Fin (fixedImpurityModes n L), if encGenState C s y p then (k p : ℝ) else 0) * Δ_det := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [hfactor]
    congr 1
    -- Split sum over p into {genClkMode s} and {genQMode j (C.genOf s j) (y j) | j}
    have hclk_mem : genClkMode (n := n) (L := L) s ∈ (Finset.univ : Finset (Fin (fixedImpurityModes n L))) :=
      Finset.mem_univ _
    have hq_inj : Function.Injective (fun j : Fin n => genQMode (n := n) (L := L) j (C.genOf s j) (y j)) := by
      intro j1 j2 heq
      have h1 := congrArg Fin.val heq
      dsimp only [genQMode] at h1
      have hdiv : (j1.val * (L + 1) + (C.genOf s j1).val) = (j2.val * (L + 1) + (C.genOf s j2).val) := by
        cases hy1 : y j1 <;> cases hy2 : y j2 <;> simp [hy1, hy2] at h1 <;> omega
      have hq1 : (j1.val * (L + 1) + (C.genOf s j1).val) / (L + 1) = j1.val := by
        rw [mul_comm, Nat.mul_add_div (Nat.succ_pos L), Nat.div_eq_of_lt (C.genOf s j1).isLt, add_zero]
      have hq2 : (j2.val * (L + 1) + (C.genOf s j2).val) / (L + 1) = j2.val := by
        rw [mul_comm, Nat.mul_add_div (Nat.succ_pos L), Nat.div_eq_of_lt (C.genOf s j2).isLt, add_zero]
      apply Fin.ext; rw [← hq1, ← hq2, hdiv]
    let S_q : Finset (Fin (fixedImpurityModes n L)) :=
      Finset.univ.image (fun j : Fin n => genQMode j (C.genOf s j) (y j))
    have hclk_notin : genClkMode (n := n) (L := L) s ∉ S_q := by
      simp only [S_q, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j heq
      have h1 := congrArg Fin.val heq
      have hlt := genQMode_lt (n := n) (L := L) j (C.genOf s j) (y j)
      dsimp only [genClkMode] at h1; omega
    have hsupp : ∀ p : Fin (fixedImpurityModes n L),
        p ∉ insert (genClkMode s) S_q → (if encGenState C s y p then (k p : ℝ) else 0) = 0 := by
      intro p hp
      simp only [Finset.mem_insert, S_q, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hp
      by_cases hocc : encGenState C s y p = true
      · exfalso
        by_cases hlt : p.val < 2 * n * (L + 1)
        · have hj_lt : (p.val / 2) / (L + 1) < n := by
            have hlt2 : p.val < 2 * (n * (L + 1)) := by linarith [hlt]
            have hdiv2 : p.val / 2 < n * (L + 1) := by omega
            exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos L)).mpr hdiv2
          let j : Fin n := ⟨(p.val / 2) / (L + 1), hj_lt⟩
          let m : Fin (L + 1) := ⟨(p.val / 2) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩
          let rl : Bool := decide (p.val % 2 = 1)
          have hp_eq : p = genQMode j m rl := by
            apply Fin.ext; dsimp only [genQMode, j, m, rl]
            have hdm : (p.val / 2) / (L + 1) * (L + 1) + (p.val / 2) % (L + 1) = p.val / 2 := by
              rw [mul_comm]; exact Nat.div_add_mod (p.val / 2) (L + 1)
            have hdm2 := Nat.div_add_mod p.val 2
            by_cases hmod : p.val % 2 = 1 <;> simp [hmod] <;> omega
          rw [hp_eq, encGenState_genQMode] at hocc
          simp only [Bool.and_eq_true, beq_iff_eq] at hocc
          have hgoal : genQMode j (C.genOf s j) (y j) = p := by
            rw [hocc.1, hocc.2]; exact hp_eq.symm
          exact hp.2 j hgoal
        · unfold encGenState at hocc; rw [dif_neg hlt] at hocc
          exact hp.1 (by simpa using hocc)
      · simp [hocc]
    rw [← Finset.sum_subset (Finset.subset_univ (insert (genClkMode s) S_q)) (fun p _ hp => hsupp p hp)]
    rw [Finset.sum_insert hclk_notin, encGenState_genClkMode, beq_self_eq_true, if_pos rfl]
    rw [Finset.sum_image (fun j1 _ j2 _ h => hq_inj h)]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [encGenState_genQMode, beq_self_eq_true, beq_self_eq_true, Bool.and_self, if_pos rfl]
    rw [k_genQMode_indep_rail C k hk_2 j (C.genOf s j) (y j) false]
  rw [hsum_eq r x, hsum_eq 0 (fun _ => false)]
  congr 1; congr 1
  -- Prove integer sum is constant across s by induction on s.val
  rcases r with ⟨rv, hrv⟩
  induction rv with
  | zero => rfl
  | succ m ih =>
    have hm : m < L := by omega
    rw [← ih (by omega)]
    let s : Fin L := ⟨m, hm⟩
    change (k (genClkMode s.succ) : ℤ) + ∑ j : Fin n, (k (genQMode j (C.genOf s.succ j) false) : ℤ) =
      (k (genClkMode s.castSucc) : ℤ) + ∑ j : Fin n, (k (genQMode j (C.genOf s.castSucc j) false) : ℤ)
    -- Step s changes either 1 qubit (H, T, Xfer) or 2 qubits (CZ)
    rcases hst : C.steps s with ⟨j⟩ | ⟨j⟩ | ⟨j, src, dst⟩ | ⟨j, l, hjl⟩
    · -- H j: only qubit j changes
      have hother : ∀ q : Fin n, q ≠ j → C.genOf s.succ q = C.genOf s.castSucc q := by
        intro q hq; exact (not_ne_iff.mp fun hne => by have := (genOf_step_ne_iff C s q).mp hne.symm; simp [hst, BankedGate.actsOn, hq] at this)
      have h2 : ((k (genClkMode s.succ) : ℤ) - k (genClkMode s.castSucc)) +
          ((k (genQMode j (C.genOf s.succ j) false) : ℤ) - k (genQMode j (C.genOf s.castSucc j) false)) = 0 := by
        rw [hk_2]; intro i
        rw [modeLinForm_genClkMode, modeLinForm_genClkMode, modeLinForm_genQMode, modeLinForm_genQMode]
        unfold clkLinForm
        have hsum_diff : (∑ q : Fin n, unitVec (qVar q (C.genOf s.castSucc q)) i) -
            (∑ q : Fin n, unitVec (qVar q (C.genOf s.succ q)) i) =
            unitVec (qVar j (C.genOf s.castSucc j)) i - unitVec (qVar j (C.genOf s.succ j)) i := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · intro q _ hq; rw [hother q hq, sub_self]
          · intro h; exact absurd (Finset.mem_univ j) h
        linarith
      have hsum_k : (∑ q : Fin n, (k (genQMode q (C.genOf s.succ q) false) : ℤ)) -
          (∑ q : Fin n, (k (genQMode q (C.genOf s.castSucc q) false) : ℤ)) =
          (k (genQMode j (C.genOf s.succ j) false) : ℤ) - k (genQMode j (C.genOf s.castSucc j) false) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · intro q _ hq; rw [hother q hq, sub_self]
        · intro h; exact absurd (Finset.mem_univ j) h
      linarith
    · -- T j: only qubit j changes
      have hother : ∀ q : Fin n, q ≠ j → C.genOf s.succ q = C.genOf s.castSucc q := by
        intro q hq; exact (not_ne_iff.mp fun hne => by have := (genOf_step_ne_iff C s q).mp hne.symm; simp [hst, BankedGate.actsOn, hq] at this)
      have h2 : ((k (genClkMode s.succ) : ℤ) - k (genClkMode s.castSucc)) +
          ((k (genQMode j (C.genOf s.succ j) false) : ℤ) - k (genQMode j (C.genOf s.castSucc j) false)) = 0 := by
        rw [hk_2]; intro i
        rw [modeLinForm_genClkMode, modeLinForm_genClkMode, modeLinForm_genQMode, modeLinForm_genQMode]
        unfold clkLinForm
        have hsum_diff : (∑ q : Fin n, unitVec (qVar q (C.genOf s.castSucc q)) i) -
            (∑ q : Fin n, unitVec (qVar q (C.genOf s.succ q)) i) =
            unitVec (qVar j (C.genOf s.castSucc j)) i - unitVec (qVar j (C.genOf s.succ j)) i := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · intro q _ hq; rw [hother q hq, sub_self]
          · intro h; exact absurd (Finset.mem_univ j) h
        linarith
      have hsum_k : (∑ q : Fin n, (k (genQMode q (C.genOf s.succ q) false) : ℤ)) -
          (∑ q : Fin n, (k (genQMode q (C.genOf s.castSucc q) false) : ℤ)) =
          (k (genQMode j (C.genOf s.succ j) false) : ℤ) - k (genQMode j (C.genOf s.castSucc j) false) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · intro q _ hq; rw [hother q hq, sub_self]
        · intro h; exact absurd (Finset.mem_univ j) h
      linarith
    · -- Xfer j src dst: only qubit j changes
      have hother : ∀ q : Fin n, q ≠ j → C.genOf s.succ q = C.genOf s.castSucc q := by
        intro q hq; exact (not_ne_iff.mp fun hne => by have := (genOf_step_ne_iff C s q).mp hne.symm; simp [hst, BankedGate.actsOn, hq] at this)
      have h2 : ((k (genClkMode s.succ) : ℤ) - k (genClkMode s.castSucc)) +
          ((k (genQMode j (C.genOf s.succ j) false) : ℤ) - k (genQMode j (C.genOf s.castSucc j) false)) = 0 := by
        rw [hk_2]; intro i
        rw [modeLinForm_genClkMode, modeLinForm_genClkMode, modeLinForm_genQMode, modeLinForm_genQMode]
        unfold clkLinForm
        have hsum_diff : (∑ q : Fin n, unitVec (qVar q (C.genOf s.castSucc q)) i) -
            (∑ q : Fin n, unitVec (qVar q (C.genOf s.succ q)) i) =
            unitVec (qVar j (C.genOf s.castSucc j)) i - unitVec (qVar j (C.genOf s.succ j)) i := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · intro q _ hq; rw [hother q hq, sub_self]
          · intro h; exact absurd (Finset.mem_univ j) h
        linarith
      have hsum_k : (∑ q : Fin n, (k (genQMode q (C.genOf s.succ q) false) : ℤ)) -
          (∑ q : Fin n, (k (genQMode q (C.genOf s.castSucc q) false) : ℤ)) =
          (k (genQMode j (C.genOf s.succ j) false) : ℤ) - k (genQMode j (C.genOf s.castSucc j) false) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · intro q _ hq; rw [hother q hq, sub_self]
        · intro h; exact absurd (Finset.mem_univ j) h
      linarith
    · -- CZ j l hjl: only qubits j and l change
      have hother : ∀ q : Fin n, q ≠ j → q ≠ l → C.genOf s.succ q = C.genOf s.castSucc q := by
        intro q hqj hql; exact (not_ne_iff.mp fun hne => by have := (genOf_step_ne_iff C s q).mp hne.symm; simp [hst, BankedGate.actsOn, hqj, hql] at this)
      have h3 : ((k (genClkMode s.succ) : ℤ) - k (genClkMode s.castSucc)) +
          (((k (genQMode j (C.genOf s.succ j) false) : ℤ) - k (genQMode j (C.genOf s.castSucc j) false)) +
           ((k (genQMode l (C.genOf s.succ l) false) : ℤ) - k (genQMode l (C.genOf s.castSucc l) false))) = 0 := by
        rw [hk_3]; intro i
        rw [modeLinForm_genClkMode, modeLinForm_genClkMode,
            modeLinForm_genQMode, modeLinForm_genQMode, modeLinForm_genQMode, modeLinForm_genQMode]
        unfold clkLinForm
        have hsum_diff : (∑ q : Fin n, unitVec (qVar q (C.genOf s.castSucc q)) i) -
            (∑ q : Fin n, unitVec (qVar q (C.genOf s.succ q)) i) =
            (unitVec (qVar j (C.genOf s.castSucc j)) i - unitVec (qVar j (C.genOf s.succ j)) i) +
            (unitVec (qVar l (C.genOf s.castSucc l)) i - unitVec (qVar l (C.genOf s.succ l)) i) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({j, l} : Finset (Fin n)))]
          · rw [Finset.sum_pair hjl]
          · intro q _ hq
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
            rw [hother q hq.1 hq.2, sub_self]
        linarith
      have hsum_k : (∑ q : Fin n, (k (genQMode q (C.genOf s.succ q) false) : ℤ)) -
          (∑ q : Fin n, (k (genQMode q (C.genOf s.castSucc q) false) : ℤ)) =
          ((k (genQMode j (C.genOf s.succ j) false) : ℤ) - k (genQMode j (C.genOf s.castSucc j) false)) +
          ((k (genQMode l (C.genOf s.succ l) false) : ℤ) - k (genQMode l (C.genOf s.castSucc l) false)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({j, l} : Finset (Fin n)))]
        · rw [Finset.sum_pair hjl]
        · intro q _ hq
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          rw [hother q hq.1 hq.2, sub_self]
      linarith

/-- Exact Krawtchouk-weighted circuit trajectory in the generational dual-rail subspace. -/
noncomputable def fixedTraj {n L : ℕ} (C : ValidBankedCircuit n L)
    (E_enc ω_eff t : ℝ) (x0 : Fin n → Bool) :
    (Fin (fixedImpurityModes n L) → Bool) → ℂ :=
  ∑ r : Fin (L + 1), ∑ x : Fin n → Bool,
    (Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
      krawtchoukVec L (ω_eff * t) r *
      fixedDataState C r x0 x) •
    (fockBasisVec (encGenState C r x)).ofLp

private lemma fixedTraj_zero {n L : ℕ} (C : ValidBankedCircuit n L)
    (E_enc ω_eff : ℝ) (x0 : Fin n → Bool) :
    fixedTraj C E_enc ω_eff 0 x0 = (fockBasisVec (encGenState C 0 x0)).ofLp := by
  unfold fixedTraj
  rw [Finset.sum_eq_single (0 : Fin (L + 1))]
  · rw [Finset.sum_eq_single x0]
    · simp [krawtchoukVec, fixedDataState_zero, fockBasisVec]
    · intro x _ hx
      simp [fixedDataState_zero, fockBasisVec, hx]
    · intro h; exact absurd (Finset.mem_univ x0) h
  · intro r _ hr
    have hk0 : krawtchoukVec L 0 r = 0 := by
      have hne : r.val ≠ 0 := fun h => hr (Fin.ext h)
      simp [krawtchoukVec, Real.sin_zero, Complex.ofReal_zero, zero_pow hne]
    simp [hk0]
  · intro h; exact absurd (Finset.mem_univ 0) h

lemma fixedTraj_apply_encGenState {n L : ℕ} (C : ValidBankedCircuit n L)
    (E_enc ω_eff t : ℝ) (x0 : Fin n → Bool) (r : Fin (L + 1)) (y : Fin n → Bool) :
    fixedTraj C E_enc ω_eff t x0 (encGenState C r y) =
      Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
        krawtchoukVec L (ω_eff * t) r *
        fixedDataState C r x0 y := by
  unfold fixedTraj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single y]
    · simp [fockBasisVec]
    · intro x _ hxy
      have hne : encGenState C r y ≠ encGenState C r x := fun h => hxy (encGenState_injective C h).2.symm
      simp [fockBasisVec, hne]
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro r' _ hrr'
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : encGenState C r y ≠ encGenState C r' x := fun h => hrr' (encGenState_injective C h).1.symm
    simp [fockBasisVec, hne]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma H0_diag_mulVec_fixedTraj {n L : ℕ} (C : ValidBankedCircuit n L)
    (k : Fin (fixedImpurityModes n L) → ℕ)
    (hk_2 : ∀ p1 q1 p2 q2,
      ((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i) = 0)
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      ((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
        ((modeLinForm C p2 i - modeLinForm C q2 i) + (modeLinForm C p3 i - modeLinForm C q3 i)) = 0)
    (Δ_det ω_eff t : ℝ) (x0 : Fin n → Bool) :
    let ε : Fin (fixedImpurityModes n L) → ℝ := fun p => (k p : ℝ) * Δ_det
    let E_enc : ℝ := fermiSeaEnergy ε (encGenState C 0 (fun _ => false))
    let H₀_diag : Matrix (Fin (fixedImpurityModes n L) → Bool) (Fin (fixedImpurityModes n L) → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
    H₀_diag *ᵥ fixedTraj C E_enc ω_eff t x0 = (E_enc : ℂ) • fixedTraj C E_enc ω_eff t x0 := by
  intro ε E_enc H₀_diag
  ext cfg
  simp only [H₀_diag, Matrix.mulVec_diagonal, fixedTraj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hcfg : cfg = encGenState C r x
  · subst hcfg
    rw [fermiSeaEnergy_encGenState_const C k hk_2 hk_3 Δ_det r x]
  · simp [fockBasisVec, hcfg]

private lemma krawtchoukMatrix_mulVec_apply_fixed (L : ℕ) (v : Fin (L + 1) → ℂ) (r : Fin (L + 1)) :
    (krawtchoukMatrix L *ᵥ v) r =
      (if hr : 0 < r.val then
        (Real.sqrt (((r.val : ℕ) : ℝ) * ((L - (r.val - 1) : ℕ) : ℝ)) : ℂ) *
          v ⟨r.val - 1, by omega⟩
       else 0) +
      (if hr : r.val < L then
        (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) : ℂ) *
          v ⟨r.val + 1, by omega⟩
       else 0) := by
  change ∑ j : Fin (L + 1), krawtchoukMatrix L r j * v j = _
  have hzero : ∀ j : Fin (L + 1),
      j.val + 1 ≠ r.val → r.val + 1 ≠ j.val → krawtchoukMatrix L r j * v j = 0 := by
    intro j h1 h2
    have h1' : ¬ (r.val = j.val + 1) := fun h => h1 h.symm
    have h2' : ¬ (j.val = r.val + 1) := fun h => h2 h.symm
    simp [krawtchoukMatrix, h1', h2']
  by_cases h0 : 0 < r.val <;> by_cases hL : r.val < L
  · let jl : Fin (L + 1) := ⟨r.val - 1, by omega⟩
    let jr : Fin (L + 1) := ⟨r.val + 1, by omega⟩
    have hne : jl ≠ jr := fun h => by have := congrArg Fin.val h; dsimp [jl, jr] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({jl, jr} : Finset (Fin (L + 1))))]
    · rw [Finset.sum_pair hne, dif_pos h0, dif_pos hL]
      have h1 : krawtchoukMatrix L r jl = (Real.sqrt (((r.val : ℕ) : ℝ) * ((L - (r.val - 1) : ℕ) : ℝ)) : ℂ) := by
        have hlt1 : ¬ (jl.val = r.val + 1) := by dsimp [jl]; omega
        have heq1 : r.val = jl.val + 1 := by dsimp [jl]; omega
        simp only [krawtchoukMatrix, Matrix.of_apply, hlt1, ↓reduceIte, heq1]
        rw [if_neg (by omega)]; simp only [Nat.add_sub_cancel]; push_cast; rfl
      have h2 : krawtchoukMatrix L r jr = (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) : ℂ) := by
        have heq2 : jr.val = r.val + 1 := rfl
        simp only [krawtchoukMatrix, Matrix.of_apply, heq2, ↓reduceIte]
        push_cast; rfl
      rw [h1, h2]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hzero j (fun h => hj.1 (Fin.ext (by dsimp [jl]; omega)))
        (fun h => hj.2 (Fin.ext (by dsimp [jr]; omega)))
  · let jl : Fin (L + 1) := ⟨r.val - 1, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({jl} : Finset (Fin (L + 1))))]
    · rw [Finset.sum_singleton, dif_pos h0, dif_neg hL, add_zero]
      have h1 : krawtchoukMatrix L r jl = (Real.sqrt (((r.val : ℕ) : ℝ) * ((L - (r.val - 1) : ℕ) : ℝ)) : ℂ) := by
        have hlt1 : ¬ (jl.val = r.val + 1) := by dsimp [jl]; omega
        have heq1 : r.val = jl.val + 1 := by dsimp [jl]; omega
        simp only [krawtchoukMatrix, Matrix.of_apply, hlt1, ↓reduceIte, heq1]
        rw [if_neg (by omega)]; simp only [Nat.add_sub_cancel]; push_cast; rfl
      rw [h1]
    · intro j _ hj
      simp only [Finset.mem_singleton] at hj
      exact hzero j (fun h => hj (Fin.ext (by dsimp [jl]; omega))) (fun h => by omega)
  · let jr : Fin (L + 1) := ⟨r.val + 1, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({jr} : Finset (Fin (L + 1))))]
    · rw [Finset.sum_singleton, dif_neg h0, dif_pos hL, zero_add]
      have h2 : krawtchoukMatrix L r jr = (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) : ℂ) := by
        have heq2 : jr.val = r.val + 1 := rfl
        simp only [krawtchoukMatrix, Matrix.of_apply, heq2, ↓reduceIte]
        push_cast; rfl
      rw [h2]
    · intro j _ hj
      simp only [Finset.mem_singleton] at hj
      exact hzero j (fun h => by omega) (fun h => hj (Fin.ext (by dsimp [jr]; omega)))
  · rw [dif_neg h0, dif_neg hL, add_zero]
    exact Finset.sum_eq_zero fun j _ => hzero j (fun h => by omega) (fun h => by omega)

private lemma resPart_fixedImpurity10_mulVec_fixedTraj {n L : ℕ} (C : ValidBankedCircuit n L)
    (k : Fin (fixedImpurityModes n L) → ℕ)
    (hk_2 : ∀ p1 q1 p2 q2,
      ((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i) = 0)
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      ((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
        ((modeLinForm C p2 i - modeLinForm C q2 i) + (modeLinForm C p3 i - modeLinForm C q3 i)) = 0)
    (Δ_det : ℝ) (hΔ : 0 < Δ_det) (E_enc ω_eff t : ℝ) (x0 : Fin n → Bool) :
    resPart (fun p => (k p : ℝ) * Δ_det) (fixedImpurity10 (circuitEtaC C)) *ᵥ
      fixedTraj C E_enc ω_eff t x0 =
    ∑ r : Fin (L + 1), ∑ y : Fin n → Bool,
      ((effKrawtchoukScale C : ℂ) *
        Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
        (krawtchoukMatrix L *ᵥ krawtchoukVec L (ω_eff * t)) r *
        fixedDataState C r x0 y) •
      (fockBasisVec (encGenState C r y)).ofLp := by
  set W_res := resPart (fun p => (k p : ℝ) * Δ_det) (fixedImpurity10 (circuitEtaC C))
  set ph : ℂ := Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ))))
  set kv : Fin (L + 1) → ℂ := krawtchoukVec L (ω_eff * t)
  set sc : ℂ := (effKrawtchoukScale C : ℂ)
  -- Expand W_res *ᵥ fixedTraj linearly using resPart_fixedImpurity10_mulVec_encGenState
  have hlin : W_res *ᵥ fixedTraj C E_enc ω_eff t x0 =
      ∑ r : Fin (L + 1), ∑ x : Fin n → Bool,
        (ph * kv r * fixedDataState C r x0 x) •
          (W_res *ᵥ (fockBasisVec (encGenState C r x)).ofLp) := by
    unfold fixedTraj
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec_smul]
  rw [hlin]
  have hact : ∀ r x, W_res *ᵥ (fockBasisVec (encGenState C r x)).ofLp =
      (if hr : r.val < L then
        (sc * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) : ℂ)) •
          ∑ y : Fin n → Bool, stepGateMat C ⟨r.val, hr⟩ y x •
            (fockBasisVec (encGenState C ⟨r.val + 1, by omega⟩ y)).ofLp
       else 0) +
      (if hr : 0 < r.val then
        (sc * (Real.sqrt (((r.val : ℕ) : ℝ) * ((L - (r.val - 1) : ℕ) : ℝ)) : ℂ)) •
          ∑ y : Fin n → Bool, (stepGateMat C ⟨r.val - 1, by omega⟩)ᴴ y x •
            (fockBasisVec (encGenState C ⟨r.val - 1, by omega⟩ y)).ofLp
       else 0) := by
    intro r x
    simpa only [W_res, sc, Complex.ofReal_mul] using
      resPart_fixedImpurity10_mulVec_encGenState C k hk_2 hk_3 Δ_det hΔ r x
  simp_rw [hact, smul_add, Finset.sum_add_distrib]
  -- Simplify the forward sum (r → r + 1)
  have hfwd : (∑ r : Fin (L + 1), ∑ x : Fin n → Bool,
      (ph * kv r * fixedDataState C r x0 x) •
        if hr : r.val < L then
          (sc * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) : ℂ)) •
            ∑ y : Fin n → Bool, stepGateMat C ⟨r.val, hr⟩ y x •
              (fockBasisVec (encGenState C ⟨r.val + 1, by omega⟩ y)).ofLp
        else 0) =
      ∑ r : Fin (L + 1), ∑ y : Fin n → Bool,
        (if hr : 0 < r.val then
          sc * ph * ((Real.sqrt (((r.val : ℕ) : ℝ) * ((L - (r.val - 1) : ℕ) : ℝ)) : ℂ) *
            kv ⟨r.val - 1, by omega⟩) * fixedDataState C r x0 y
         else 0) • (fockBasisVec (encGenState C r y)).ofLp := by
    -- Reindex LHS over Fin L via castSucc, and RHS over Fin L via succ
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ x : Fin n → Bool,
        (ph * kv (Fin.last L) * fixedDataState C (Fin.last L) x0 x) •
          if hr : (Fin.last L).val < L then
            (sc * (Real.sqrt ((((Fin.last L).val + 1 : ℕ) : ℝ) * ((L - (Fin.last L).val : ℕ) : ℝ)) : ℂ)) •
              ∑ y : Fin n → Bool, stepGateMat C ⟨(Fin.last L).val, hr⟩ y x •
                (fockBasisVec (encGenState C ⟨(Fin.last L).val + 1, by omega⟩ y)).ofLp
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [dif_neg (by simp), smul_zero]
    rw [hlast, add_zero]
    rw [Fin.sum_univ_succ]
    have hzero0 : (∑ y : Fin n → Bool,
        (if hr : 0 < (0 : Fin (L + 1)).val then
          sc * ph * ((Real.sqrt ((((0 : Fin (L + 1)).val : ℕ) : ℝ) * ((L - ((0 : Fin (L + 1)).val - 1) : ℕ) : ℝ)) : ℂ) *
            kv ⟨(0 : Fin (L + 1)).val - 1, by omega⟩) * fixedDataState C 0 x0 y
         else 0) • (fockBasisVec (encGenState C 0 y)).ofLp) = 0 := by
      refine Finset.sum_eq_zero fun y _ => by simp
    rw [hzero0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_lt : j.castSucc.val < L := j.isLt
    have hj_gt : 0 < j.succ.val := by simp
    simp_rw [dif_pos hj_lt, dif_pos hj_gt, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsucc_eq : (⟨j.castSucc.val + 1, by omega⟩ : Fin (L + 1)) = j.succ := by
      apply Fin.ext; simp
    have hcast_eq : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = j.castSucc := by
      apply Fin.ext; simp
    have hfin_eq : (⟨j.castSucc.val, hj_lt⟩ : Fin L) = j := by
      apply Fin.ext; simp
    simp_rw [hsucc_eq, hcast_eq, hfin_eq, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
    rw [← Finset.sum_smul]
    congr 1
    rw [← fixedDataState_step_fwd C j x0 y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  -- Simplify the backward sum (r → r - 1)
  have hbwd : (∑ r : Fin (L + 1), ∑ x : Fin n → Bool,
      (ph * kv r * fixedDataState C r x0 x) •
        if hr : 0 < r.val then
          (sc * (Real.sqrt (((r.val : ℕ) : ℝ) * ((L - (r.val - 1) : ℕ) : ℝ)) : ℂ)) •
            ∑ y : Fin n → Bool, (stepGateMat C ⟨r.val - 1, by omega⟩)ᴴ y x •
              (fockBasisVec (encGenState C ⟨r.val - 1, by omega⟩ y)).ofLp
        else 0) =
      ∑ r : Fin (L + 1), ∑ y : Fin n → Bool,
        (if hr : r.val < L then
          sc * ph * ((Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) : ℂ) *
            kv ⟨r.val + 1, by omega⟩) * fixedDataState C r x0 y
         else 0) • (fockBasisVec (encGenState C r y)).ofLp := by
    rw [Fin.sum_univ_succ]
    have hzero0 : (∑ x : Fin n → Bool,
        (ph * kv 0 * fixedDataState C 0 x0 x) •
          if hr : 0 < (0 : Fin (L + 1)).val then
            (sc * (Real.sqrt ((((0 : Fin (L + 1)).val : ℕ) : ℝ) * ((L - ((0 : Fin (L + 1)).val - 1) : ℕ) : ℝ)) : ℂ)) •
              ∑ y : Fin n → Bool, (stepGateMat C ⟨(0 : Fin (L + 1)).val - 1, by omega⟩)ᴴ y x •
                (fockBasisVec (encGenState C ⟨(0 : Fin (L + 1)).val - 1, by omega⟩ y)).ofLp
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => by simp
    rw [hzero0, zero_add]
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ y : Fin n → Bool,
        (if hr : (Fin.last L).val < L then
          sc * ph * ((Real.sqrt ((((Fin.last L).val + 1 : ℕ) : ℝ) * ((L - (Fin.last L).val : ℕ) : ℝ)) : ℂ) *
            kv ⟨(Fin.last L).val + 1, by omega⟩) * fixedDataState C (Fin.last L) x0 y
         else 0) • (fockBasisVec (encGenState C (Fin.last L) y)).ofLp) = 0 := by
      refine Finset.sum_eq_zero fun y _ => by simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_gt : 0 < j.succ.val := by simp
    have hj_lt : j.castSucc.val < L := j.isLt
    simp_rw [dif_pos hj_gt, dif_pos hj_lt, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcast_eq : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = j.castSucc := by
      apply Fin.ext; simp
    have hsucc_eq : (⟨j.castSucc.val + 1, by omega⟩ : Fin (L + 1)) = j.succ := by
      apply Fin.ext; simp
    have hfin_eq : (⟨j.succ.val - 1, by omega⟩ : Fin L) = j := by
      apply Fin.ext; simp
    simp_rw [hcast_eq, hsucc_eq, hfin_eq, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
    rw [← Finset.sum_smul]
    congr 1
    rw [← fixedDataState_step_bwd C j x0 y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hfwd, hbwd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← add_smul, krawtchoukMatrix_mulVec_apply_fixed L kv r]
  congr 1
  by_cases h0 : 0 < r.val <;> by_cases hL : r.val < L <;>
    simp only [dif_pos, dif_neg, h0, hL, not_false_eq_true] <;> ring

private lemma hasDerivAt_fixedTraj_coord {n L : ℕ} (C : ValidBankedCircuit n L)
    (k : Fin (fixedImpurityModes n L) → ℕ)
    (hk_2 : ∀ p1 q1 p2 q2,
      ((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i) = 0)
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      ((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
        ((modeLinForm C p2 i - modeLinForm C q2 i) + (modeLinForm C p3 i - modeLinForm C q3 i)) = 0)
    (Δ_det : ℝ) (hΔ : 0 < Δ_det) (g t : ℝ) (x0 : Fin n → Bool)
    (cfg : Fin (fixedImpurityModes n L) → Bool) :
    let ε : Fin (fixedImpurityModes n L) → ℝ := fun p => (k p : ℝ) * Δ_det
    let E_enc : ℝ := fermiSeaEnergy ε (encGenState C 0 (fun _ => false))
    let H₀_diag : Matrix (Fin (fixedImpurityModes n L) → Bool) (Fin (fixedImpurityModes n L) → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
    let H_res := H₀_diag + (g : ℂ) • resPart ε (fixedImpurity10 (circuitEtaC C))
    HasDerivAt (fun s : ℝ => fixedTraj C E_enc (g * effKrawtchoukScale C) s x0 cfg)
      ((((-I) • H_res) *ᵥ fixedTraj C E_enc (g * effKrawtchoukScale C) t x0) cfg) t := by
  intro ε E_enc H₀_diag H_res
  set ω_eff : ℝ := g * effKrawtchoukScale C
  have hphase_deriv :
      HasDerivAt (fun s : ℝ => Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))))
        ((-(I * (E_enc : ℂ))) * Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ))))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(I * ((E_enc : ℂ) * (s : ℂ)))) (-(I * (E_enc : ℂ))) t := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(I * (E_enc : ℂ)))
      convert h1 using 1
      · funext s; simp [Complex.ofRealCLM_apply]; ring
      · simp
    simpa [mul_comm] using hlin.cexp
  have hkv_deriv : ∀ r : Fin (L + 1),
      HasDerivAt (fun s : ℝ => krawtchoukVec L (ω_eff * s) r)
        ((ω_eff : ℂ) * ((((-I) • krawtchoukMatrix L) *ᵥ krawtchoukVec L (ω_eff * t)) r)) t := by
    intro r
    have hmul : HasDerivAt (fun s : ℝ => ω_eff * s) ω_eff t := by
      simpa using (hasDerivAt_id t).const_mul ω_eff
    have hcomp := (hasDerivAt_krawtchoukVec_coord L (ω_eff * t) r).scomp t hmul
    exact hcomp.congr_deriv (by rw [Complex.real_smul])
  have hsum :
      HasDerivAt
        (fun s : ℝ => ∑ r : Fin (L + 1), ∑ x : Fin n → Bool,
          Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))) *
            krawtchoukVec L (ω_eff * s) r *
            fixedDataState C r x0 x *
            (fockBasisVec (encGenState C r x)).ofLp cfg)
        (∑ r : Fin (L + 1), ∑ x : Fin n → Bool,
          (((-(I * (E_enc : ℂ))) * Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
              krawtchoukVec L (ω_eff * t) r +
            Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
              ((ω_eff : ℂ) * ((((-I) • krawtchoukMatrix L) *ᵥ krawtchoukVec L (ω_eff * t)) r))) *
            fixedDataState C r x0 x *
            (fockBasisVec (encGenState C r x)).ofLp cfg)) t := by
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun x _ => ?_
    exact (((hphase_deriv.fun_mul (hkv_deriv r)).mul_const (fixedDataState C r x0 x)).mul_const
      ((fockBasisVec (encGenState C r x)).ofLp cfg))
  have hfun_eq : (fun s : ℝ => fixedTraj C E_enc ω_eff s x0 cfg) =
      (fun s : ℝ => ∑ r : Fin (L + 1), ∑ x : Fin n → Bool,
        Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))) *
          krawtchoukVec L (ω_eff * s) r *
          fixedDataState C r x0 x *
          (fockBasisVec (encGenState C r x)).ofLp cfg) := by
    funext s
    simp only [fixedTraj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun_eq]
  convert hsum using 1
  dsimp only [H_res]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      H0_diag_mulVec_fixedTraj C k hk_2 hk_3 Δ_det ω_eff t x0,
      resPart_fixedImpurity10_mulVec_fixedTraj C k hk_2 hk_3 Δ_det hΔ E_enc ω_eff t x0]
  simp only [fixedTraj, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
    Matrix.smul_mulVec, ω_eff, Complex.ofReal_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Exact real-time evolution under the resonant fixed-impurity Hamiltonian
    `H_res = H₀_diag + g • resPart ε (fixedImpurity10 (circuitEtaC C))` starting from
    `|encGenState C 0 x0⟩`. -/
lemma fockEvol_resPart_fixedImpurity10_mulVec_init {n L : ℕ} (C : ValidBankedCircuit n L)
    (k : Fin (fixedImpurityModes n L) → ℕ)
    (hk_2 : ∀ p1 q1 p2 q2,
      ((k p1 : ℤ) - k q1) + ((k p2 : ℤ) - k q2) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) + (modeLinForm C p2 i - modeLinForm C q2 i) = 0)
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      ((k p1 : ℤ) - k q1) + (((k p2 : ℤ) - k q2) + ((k p3 : ℤ) - k q3)) = 0 ↔
      ∀ i, (modeLinForm C p1 i - modeLinForm C q1 i) +
        ((modeLinForm C p2 i - modeLinForm C q2 i) + (modeLinForm C p3 i - modeLinForm C q3 i)) = 0)
    (Δ_det : ℝ) (hΔ : 0 < Δ_det) (g t : ℝ) (x0 : Fin n → Bool) :
    let ε : Fin (fixedImpurityModes n L) → ℝ := fun p => (k p : ℝ) * Δ_det
    let E_enc : ℝ := fermiSeaEnergy ε (encGenState C 0 (fun _ => false))
    let H₀_diag : Matrix (Fin (fixedImpurityModes n L) → Bool) (Fin (fixedImpurityModes n L) → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
    let H_res := H₀_diag + (g : ℂ) • resPart ε (fixedImpurity10 (circuitEtaC C))
    fockEvol H_res t *ᵥ (fockBasisVec (encGenState C 0 x0)).ofLp =
      fixedTraj C E_enc (g * effKrawtchoukScale C) t x0 := by
  intro ε E_enc H₀_diag H_res
  let w : ℝ → (Fin (fixedImpurityModes n L) → Bool) → ℂ := fun s =>
    NormedSpace.exp ((I * (s : ℂ)) • H_res) *ᵥ fixedTraj C E_enc (g * effKrawtchoukScale C) s x0
  have hw_deriv : ∀ s : ℝ, ∀ cfg : Fin (fixedImpurityModes n L) → Bool,
      HasDerivAt (fun u : ℝ => w u cfg) 0 s := by
    intro s cfg
    have hmat_deriv : HasDerivAt (fun u : ℝ => NormedSpace.exp ((I * (u : ℂ)) • H_res))
        (NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) s := by
      have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H_res)))
          (NormedSpace.exp ((s : ℂ) • (I • H_res)) * (I • H_res)) (s : ℂ) :=
        hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H_res) (s : ℂ)
      have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
      convert h2 using 1
      · funext u; simp [smul_smul, mul_comm]
      · simp [smul_smul, mul_comm]
    have hentry : ∀ c,
        HasDerivAt (fun u : ℝ => NormedSpace.exp ((I * (u : ℂ)) • H_res) cfg c)
          ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c) s := fun c => by
      let ev : Matrix (Fin (fixedImpurityModes n L) → Bool) (Fin (fixedImpurityModes n L) → Bool) ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A => A cfg c
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      exact (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hmat_deriv
    have hsum_deriv : HasDerivAt (fun u : ℝ => ∑ c,
        NormedSpace.exp ((I * (u : ℂ)) • H_res) cfg c *
          fixedTraj C E_enc (g * effKrawtchoukScale C) u x0 c)
        (∑ c, ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c *
            fixedTraj C E_enc (g * effKrawtchoukScale C) s x0 c +
          NormedSpace.exp ((I * (s : ℂ)) • H_res) cfg c *
            ((((-I) • H_res) *ᵥ fixedTraj C E_enc (g * effKrawtchoukScale C) s x0) c))) s :=
      HasDerivAt.fun_sum fun c _ => (hentry c).fun_mul
        (hasDerivAt_fixedTraj_coord C k hk_2 hk_3 Δ_det hΔ g s x0 c)
    have hzero :
        (∑ c, ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c *
            fixedTraj C E_enc (g * effKrawtchoukScale C) s x0 c +
          NormedSpace.exp ((I * (s : ℂ)) • H_res) cfg c *
            ((((-I) • H_res) *ᵥ fixedTraj C E_enc (g * effKrawtchoukScale C) s x0) c))) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ c, (NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c *
            fixedTraj C E_enc (g * effKrawtchoukScale C) s x0 c =
          ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) *ᵥ
            fixedTraj C E_enc (g * effKrawtchoukScale C) s x0) cfg := rfl
      have h2 : ∑ c, NormedSpace.exp ((I * (s : ℂ)) • H_res) cfg c *
            ((((-I) • H_res) *ᵥ fixedTraj C E_enc (g * effKrawtchoukScale C) s x0) c) =
          (NormedSpace.exp ((I * (s : ℂ)) • H_res) *ᵥ
            (((-I) • H_res) *ᵥ fixedTraj C E_enc (g * effKrawtchoukScale C) s x0)) cfg := rfl
      rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
      ring
    rw [hzero] at hsum_deriv
    exact hsum_deriv
  have hw_eq : w t = w 0 := funext fun cfg =>
    is_const_of_deriv_eq_zero (fun s => (hw_deriv s cfg).differentiableAt)
      (fun s => (hw_deriv s cfg).deriv) t 0
  have hw0 : w 0 = (fockBasisVec (encGenState C 0 x0)).ofLp := by
    simp [w, fixedTraj_zero]
  rw [hw0] at hw_eq
  have hinv : fockEvol H_res t * NormedSpace.exp ((I * (t : ℂ)) • H_res) = 1 := by
    unfold fockEvol heat
    rw [smul_neg, ← neg_smul,
        ← exp_add_commute (Commute.smul_left (Commute.smul_right (Commute.refl H_res) _) _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  calc fockEvol H_res t *ᵥ (fockBasisVec (encGenState C 0 x0)).ofLp
      = fockEvol H_res t *ᵥ w t := by rw [hw_eq]
    _ = (fockEvol H_res t * NormedSpace.exp ((I * (t : ℂ)) • H_res)) *ᵥ
          fixedTraj C E_enc (g * effKrawtchoukScale C) t x0 := by
        simp [w, Matrix.mulVec_mulVec]
    _ = fixedTraj C E_enc (g * effKrawtchoukScale C) t x0 := by rw [hinv, Matrix.one_mulVec]

/-- Local rank-1 operator `|a⟩⟨b|` on Fock space. -/
private def fixedRankOne {N : ℕ} (a b : Fin N → Bool) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

private lemma norm_fixedRankOne_le_one {N : ℕ} (a b : Fin N → Bool) :
    ‖fixedRankOne a b‖ ≤ 1 := by
  have hrow : ∀ i, ∑ j, ‖fixedRankOne a b i j‖ ≤ 1 := by
    intro i; by_cases hi : i = a
    · subst hi; rw [Finset.sum_eq_single b]
      · simp [fixedRankOne]
      · intro j _ hj; simp [fixedRankOne, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ => by simp [fixedRankOne, hi])) (by norm_num)
  have hcol : ∀ j, ∑ i, ‖fixedRankOne a b i j‖ ≤ 1 := by
    intro j; by_cases hj : j = b
    · subst hj; rw [Finset.sum_eq_single a]
      · simp [fixedRankOne]
      · intro i _ hi; simp [fixedRankOne, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun i _ => by simp [fixedRankOne, hj])) (by norm_num)
  simpa using schur_test_opNorm_le (fixedRankOne a b) (R := 1) (C := 1) (by norm_num) (by norm_num) hrow hcol

private lemma fixedRankOne_mulVec {N : ℕ} (a b : Fin N → Bool) (v : (Fin N → Bool) → ℂ) :
    fixedRankOne a b *ᵥ v = (v b) • (fockBasisVec a).ofLp := by
  ext i
  change ∑ j, fixedRankOne a b i j * v j = v b * (fockBasisVec a).ofLp i
  by_cases hi : i = a
  · subst hi; rw [Finset.sum_eq_single b]
    · simp [fixedRankOne, fockBasisVec]
    · intro j _ hj; simp [fixedRankOne, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun j _ => by simp [fixedRankOne, hi]]; simp [fockBasisVec, hi]

private lemma resPart_isHermitian {N : ℕ} (ε : Fin N → ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hM : M.IsHermitian) :
    (resPart ε M).IsHermitian := by
  ext a b
  change star (resPart ε M b a) = resPart ε M a b
  simp only [resPart, Matrix.of_apply]
  by_cases h : fermiSeaEnergy ε b = fermiSeaEnergy ε a
  · rw [if_pos h, if_pos h.symm]
    have := congrFun (congrFun hM.eq a) b
    simpa [Matrix.conjTranspose_apply] using this
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

private lemma resPart_norm_le {N : ℕ} (ε : Fin N → ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (a b : Fin N → Bool) :
    ‖resPart ε M a b‖ ≤ ‖M a b‖ := by
  simp only [resPart, Matrix.of_apply]
  split_ifs
  · exact le_refl _
  · simp

private lemma offResPart_norm_le {N : ℕ} (ε : Fin N → ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (a b : Fin N → Bool) :
    ‖offResPart ε M a b‖ ≤ ‖M a b‖ := by
  simp only [offResPart, Matrix.of_apply]
  split_ifs
  · simp
  · exact le_refl _

set_option maxHeartbeats 600000 in
/-- **End-to-End Fixed-Impurity Star-Graph Closure (Arbitrary Precision `η_err`, Explicit Bounds)**:
    For ANY `ValidBankedCircuit n L` `C`, ANY initial/final computational basis strings `x0, y0`,
    ANY detuning scale `Δ_det > 0`, ANY target accuracy `0 < η_err ≤ 1`, and ANY Fock unitary `U`:
    1. There exist integer dressed energies `k : Fin N → ℕ` with explicit polynomial upper bound
       `1 ≤ k p ≤ 1 + 2 * numIndepVars n L * (N^4 + N^6 + 1)`, setting `ε p = k p * Δ_det`.
    2. There exists an **exact 10-channel disjoint star-graph single-particle Hamiltonian `h_quad`**
       with **zero** bath–bath couplings and **zero** inter-impurity couplings whose eigenbasis `W`
       has spectrum `ε` and exact impurity–bath overlaps `circuitEta C`.
    3. For the **fixed, circuit-independent** 10-orbital bare impurity interaction
       `fixedImpurity10 (circuitEtaC C)`, there exist explicit `β > 0`, `g > 0`, `T > 0` and
       unit-norm bare observables `A_bare, B_bare` (`‖A_bare‖ ≤ 1`, `‖B_bare‖ ≤ 1`) with explicit
       bounds:
       - `β ≤ (N + 4 + Real.log (1 / η_err)) / Δ_det` (strictly linear in `N = 2n(L+1) + (L+1) + 10`)
       - `1 / g = (2 / η_err) * (56 * β + 56 / Δ_det + 4000 / (Δ_det * effKrawtchoukScale C))`
       - `T = (Real.pi / 2) / (g * effKrawtchoukScale C)`
       such that the bare-basis equilibrium Gibbs correlator
       `G_meas_bare = Tr(ρ_β(H_bare) e^{i H_bare T} A_bare e^{-i H_bare T} B_bare)`
       approximates `e^{-i E_enc T} (-i)^L (U_C y0 x0)` to within `η_err` unconditionally. -/
theorem theorem_eight_fixed_impurity_star_graph_closure
    {n L : ℕ} (C : ValidBankedCircuit n L)
    (x0 y0 : Fin n → Bool)
    {Δ_det η_err : ℝ} (hΔ : 0 < Δ_det) (hη_pos : 0 < η_err) (hη_le : η_err ≤ 1)
    (U : Matrix (Fin (fixedImpurityModes n L) → Bool) (Fin (fixedImpurityModes n L) → Bool) ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    let N := fixedImpurityModes n L
    ∃ (k : Fin N → ℕ)
      (impIdx : Fin 10 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (β g T : ℝ)
      (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      (∀ p, 1 ≤ k p ∧ k p ≤ 1 + 2 * numIndepVars n L * (N ^ 4 + N ^ 6 + 1)) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W_sp (impIdx α) p = circuitEtaC C α p) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β_, j ≠ impIdx β_) → h_quad i j = 0) ∧
      (∀ α β_ : Fin 10, α ≠ β_ → h_quad (impIdx α) (impIdx β_) = 0) ∧
      0 < β ∧ β ≤ ((N : ℝ) + 4 + Real.log (1 / η_err)) / Δ_det ∧
      let B_0 : ℝ := 2 * (N : ℝ) * (18 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
      0 < g ∧ 1 / g = (2 / η_err) * (2 * B_0 * β + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScale C)) ∧
      0 < T ∧ T = (Real.pi / 2) / (g * effKrawtchoukScale C) ∧
      ‖A_bare‖ ≤ 1 ∧ ‖B_bare‖ ≤ 1 ∧
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
      let W_bare := U * ((g : ℂ) • fixedImpurity10 (circuitEtaC C)) * Uᴴ
      let H_bare := U * H₀_diag * Uᴴ + W_bare
      let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
      let E_enc : ℝ := E (encGenState C 0 (fun _ => false))
      ‖G_meas_bare -
        Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ L *
          circuitPrefixU C (Fin.last L) y0 x0‖ ≤ η_err := by
  intro N
  -- 1. Polynomial non-resonant integer energies
  obtain ⟨k, _K_shell, hk_bnd, _hK_shell, hk_2, hk_3⟩ := exists_nonresonant_circuit_int_energies C
  have hk_pos : ∀ p, 1 ≤ k p := fun p => (hk_bnd p).1
  have hk_poly : ∀ p, k p ≤ 1 + 2 * numIndepVars n L * (N ^ 4 + N ^ 6 + 1) := fun p => (hk_bnd p).2
  set ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
  -- 2. Exact 10-channel disjoint star-graph single-particle Hamiltonian
  obtain ⟨impIdx, W_sp, h_quad, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta, hbb_zero, hii_zero⟩ :=
    exists_disjoint_star_graph_channels ε (modeChan C) (circuitEta C) (circuitEta_supp C)
      (circuitEta_unit C) (fun α => ⟨genLocMode α, by simp [modeChan_genLocMode]⟩)
  -- 3. Explicit β, g, T and observables
  set C_card : ℝ := (Fintype.card (Fin N → Bool) : ℝ)
  have hC_card_eq : C_card = (2 : ℝ) ^ N := by
    simp only [C_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rfl
  have hC_pos : (0 : ℝ) < 6 * (C_card + 1) / η_err := by positivity
  set β : ℝ := (Real.log (6 * (C_card + 1) / η_err) + 1) / Δ_det
  have hlog_nn : 0 ≤ Real.log (6 * (C_card + 1) / η_err) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hη_pos]
    have h1 : (0 : ℝ) ≤ C_card := Nat.cast_nonneg _
    nlinarith
  have hβ_pos : 0 < β := div_pos (by linarith) hΔ
  have hβ_le : β ≤ ((N : ℝ) + 4 + Real.log (1 / η_err)) / Δ_det := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hΔ)
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have h6_le : 6 * (C_card + 1) / η_err ≤ 12 * (2 : ℝ) ^ N * (1 / η_err) := by
      rw [hC_card_eq, div_eq_mul_inv, one_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    have hlog_le : Real.log (6 * (C_card + 1) / η_err) ≤
        Real.log 12 + (N : ℝ) * Real.log 2 + Real.log (1 / η_err) := by
      calc Real.log (6 * (C_card + 1) / η_err)
          ≤ Real.log (12 * (2 : ℝ) ^ N * (1 / η_err)) :=
            Real.log_le_log hC_pos h6_le
        _ = Real.log (12 * (2 : ℝ) ^ N) + Real.log (1 / η_err) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log 12 + Real.log ((2 : ℝ) ^ N) + Real.log (1 / η_err) := by
            rw [Real.log_mul (by norm_num) (by positivity)]
        _ = Real.log 12 + (N : ℝ) * Real.log 2 + Real.log (1 / η_err) := by
            rw [Real.log_pow]
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog12_le : Real.log 12 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at h3
      -- 2^3 = 8 < 12, use (5/2)^3 = 125/8 = 15.625 > 12 via 1 + 1 + 1/2 ≤ exp 1!
      have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have he3 : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
      rw [← Real.exp_nat_mul] at he3
      norm_num at he3 ⊢; linarith
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    nlinarith
  set effSc : ℝ := effKrawtchoukScale C
  have heff_pos : 0 < effSc := effKrawtchoukScale_pos C
  set B_0 : ℝ := 2 * (N : ℝ) * (18 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by dsimp [N, fixedImpurityModes]; omega
    exact_mod_cast this
  have hB0_pos : 0 < B_0 := by positivity
  set D_g : ℝ := 2 * B_0 * β + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)
  have hDg_pos : 0 < D_g := by positivity
  set g : ℝ := (η_err / 2) / D_g
  have hg_pos : 0 < g := div_pos (half_pos hη_pos) hDg_pos
  have hinv_g : 1 / g = (2 / η_err) * D_g := by
    dsimp only [g]; field_simp
  set T : ℝ := (Real.pi / 2) / (g * effSc)
  have hT_pos : 0 < T := div_pos (half_pos Real.pi_pos) (mul_pos hg_pos heff_pos)
  set i₀ : Fin N → Bool := fun _ => false
  set a_init : Fin N → Bool := encGenState C 0 x0
  set a_fin : Fin N → Bool := encGenState C (Fin.last L) y0
  set A_dr : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fixedRankOne i₀ a_fin
  set B_dr : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fixedRankOne a_init i₀
  set A_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := U * A_dr * Uᴴ
  set B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := U * B_dr * Uᴴ
  have hU_norm : ‖U‖ ≤ 1 := norm_unitary_le_one U hU2
  have hUh_norm : ‖Uᴴ‖ ≤ 1 := norm_unitary_le_one Uᴴ (by simpa using hU1)
  have hA_norm : ‖A_bare‖ ≤ 1 := by
    calc ‖U * A_dr * Uᴴ‖ ≤ ‖U * A_dr‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖A_dr‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU_norm (norm_fixedRankOne_le_one _ _) (norm_nonneg _) (by norm_num))
          hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hB_norm : ‖B_bare‖ ≤ 1 := by
    calc ‖U * B_dr * Uᴴ‖ ≤ ‖U * B_dr‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖B_dr‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU_norm (norm_fixedRankOne_le_one _ _) (norm_nonneg _) (by norm_num))
          hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  refine ⟨k, impIdx, W_sp, h_quad, β, g, T, A_bare, B_bare,
    fun p => ⟨hk_pos p, hk_poly p⟩, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm,
    fun α p => by simpa [circuitEtaC] using hWsp_eta α p, hbb_zero, hii_zero,
    hβ_pos, hβ_le, hg_pos, hinv_g, hT_pos, rfl, hA_norm, hB_norm, ?_⟩
  intro E H₀_diag W_bare H_bare G_meas_bare E_enc
  -- 4. Set up W_dr = W_res + W_off and verify hypotheses of theorem_eight_bare_basis_rwa_assembly
  set W0 := fixedImpurity10 (circuitEtaC C)
  set W_dr : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • W0
  set W_res : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • resPart ε W0
  set W_off : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • offResPart ε W0
  have hW0_herm : W0.IsHermitian := fixedImpurity10_isHermitian (circuitEtaC C)
  have hWdr_herm : W_dr.IsHermitian := by
    show ((g : ℂ) • W0)ᴴ = (g : ℂ) • W0
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hW0_herm.eq]
  have hW_herm : W_bare.IsHermitian := by
    show (U * W_dr * Uᴴ)ᴴ = U * W_dr * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hWdr_herm.eq, Matrix.mul_assoc]
  have hWres_herm : W_res.IsHermitian := by
    show ((g : ℂ) • resPart ε W0)ᴴ = (g : ℂ) • resPart ε W0
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (resPart_isHermitian ε W0 hW0_herm).eq]
  have hWoff_herm : W_off.IsHermitian := by
    show ((g : ℂ) • offResPart ε W0)ᴴ = (g : ℂ) • offResPart ε W0
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (offResPart_isHermitian ε hW0_herm).eq]
  have hconj_W : Uᴴ * W_bare * U = W_dr := by
    calc Uᴴ * (U * W_dr * Uᴴ) * U = (Uᴴ * U) * W_dr * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = W_dr := by rw [hU2]; simp
  have hconj_A : Uᴴ * A_bare * U = A_dr := by
    calc Uᴴ * (U * A_dr * Uᴴ) * U = (Uᴴ * U) * A_dr * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = A_dr := by rw [hU2]; simp
  have hconj_B : Uᴴ * B_bare * U = B_dr := by
    calc Uᴴ * (U * B_dr * Uᴴ) * U = (Uᴴ * U) * B_dr * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = B_dr := by rw [hU2]; simp
  have hW_ann : (Uᴴ * W_bare * U) *ᵥ (fockBasisVec i₀).ofLp = 0 := by
    rw [hconj_W, Matrix.smul_mulVec, fixedImpurity10_annihilates_vacuum, smul_zero]
  have hsplit_W : Uᴴ * W_bare * U = W_res + W_off := by
    rw [hconj_W]; dsimp only [W_dr, W_res, W_off]; rw [← smul_add, resPart_add_offResPart]
  -- Row/col L1 bounds on W0, W_res, W_off via Cauchy-Schwarz (∑ ‖η α p‖ ≤ √N) and Schur test
  have hη_l1_le : ∀ α : Fin 10, ∑ p : Fin N, ‖circuitEtaC C α p‖ ≤ Real.sqrt (N : ℝ) := by
    intro α
    have hcs : (∑ p : Fin N, ‖circuitEtaC C α p‖) ^ 2 ≤
        ((Finset.univ : Finset (Fin N)).card : ℝ) * ∑ p : Fin N, ‖circuitEtaC C α p‖ ^ 2 := by
      simpa [nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin N)) (fun _ => (1 : ℝ)) (fun p => ‖circuitEtaC C α p‖)
    have hsq1 : ∑ p : Fin N, ‖circuitEtaC C α p‖ ^ 2 = 1 := by
      have h1 := circuitEta_unit C α
      have h2 : ∑ p : Fin N, ‖circuitEtaC C α p‖ ^ 2 = ∑ p : Fin N, (circuitEta C α p) ^ 2 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [circuitEtaC, Complex.norm_real, sq_abs]
      rw [h2, h1]
    have hcs' : (∑ p : Fin N, ‖circuitEtaC C α p‖) ^ 2 ≤ (N : ℝ) := by
      simpa [hsq1, Finset.card_univ, Fintype.card_fin] using hcs
    have hnn : 0 ≤ ∑ p : Fin N, ‖circuitEtaC C α p‖ := Finset.sum_nonneg fun p _ => norm_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs'
  have hW0_l1_raw := fixedImpurity10_row_col_l1 (circuitEtaC C) (Real.sqrt_nonneg (N : ℝ)) hη_l1_le
  have hB0_eq : 2 * (Real.sqrt (N : ℝ)) ^ 2 * (18 * (Real.sqrt (N : ℝ)) ^ 2 + 4 * (Real.sqrt (N : ℝ)) ^ 4) = B_0 := by
    have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_pos)
    have h4 : (Real.sqrt (N : ℝ)) ^ 4 = (N : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
    rw [hsq, h4]
  have hW0_l1 : (∀ a, ∑ b, ‖W0 a b‖ ≤ B_0) ∧ (∀ b, ∑ a, ‖W0 a b‖ ≤ B_0) := by
    rw [← hB0_eq]; exact hW0_l1_raw
  have hW0_norm : ‖W0‖ ≤ B_0 := by
    have h := schur_test_opNorm_le W0 (R := B_0) (C := B_0) (le_of_lt hB0_pos) (le_of_lt hB0_pos) hW0_l1.1 hW0_l1.2
    simpa [Real.sqrt_mul_self (le_of_lt hB0_pos)] using h
  have hWbare_norm : ‖W_bare‖ ≤ B_0 * g := by
    calc ‖U * ((g : ℂ) • W0) * Uᴴ‖
        ≤ ‖U * ((g : ℂ) • W0)‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖(g : ℂ) • W0‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * (g * B_0)) * 1 := by
          refine mul_le_mul (mul_le_mul hU_norm ?_ (norm_nonneg _) (by norm_num)) hUh_norm (norm_nonneg _) (by positivity)
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
          exact mul_le_mul_of_nonneg_left hW0_norm (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWres_row : ∀ a, ∑ b, ‖W_res a b‖ ≤ B_0 * g := fun a => by
    calc ∑ b, ‖W_res a b‖
        = ∑ b, g * ‖resPart ε W0 a b‖ := by
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [W_res, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ = g * ∑ b, ‖resPart ε W0 a b‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ g * ∑ b, ‖W0 a b‖ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun b _ => resPart_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.1 a) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWres_col : ∀ b, ∑ a, ‖W_res a b‖ ≤ B_0 * g := fun b => by
    calc ∑ a, ‖W_res a b‖
        = ∑ a, g * ‖resPart ε W0 a b‖ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [W_res, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ = g * ∑ a, ‖resPart ε W0 a b‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ g * ∑ a, ‖W0 a b‖ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => resPart_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.2 b) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWres_norm : ‖W_res‖ ≤ B_0 * g := by
    have h := schur_test_opNorm_le W_res (R := B_0 * g) (C := B_0 * g) (by positivity) (by positivity) hWres_row hWres_col
    simpa [Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ B_0 * g)] using h
  have hWoff_row : ∀ a, ∑ b, ‖W_off a b‖ ≤ B_0 * g := fun a => by
    calc ∑ b, ‖W_off a b‖
        = ∑ b, g * ‖offResPart ε W0 a b‖ := by
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [W_off, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ = g * ∑ b, ‖offResPart ε W0 a b‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ g * ∑ b, ‖W0 a b‖ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun b _ => offResPart_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.1 a) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWoff_col : ∀ b, ∑ a, ‖W_off a b‖ ≤ B_0 * g := fun b => by
    calc ∑ a, ‖W_off a b‖
        = ∑ a, g * ‖offResPart ε W0 a b‖ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [W_off, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ = g * ∑ a, ‖offResPart ε W0 a b‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ g * ∑ a, ‖W0 a b‖ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => offResPart_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.2 b) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWoff_det : ∀ a b, W_off a b ≠ 0 → Δ_det ≤ |E a - E b| := by
    intro a b hab
    have hab0 : offResPart ε W0 a b ≠ 0 := by
      intro h0; exact hab (by simp [W_off, h0])
    exact offResPart_detuned_of_int_spectrum (fun p => (k p : ℤ)) hΔ W0 a b hab0
  -- Fermi sea energy gap
  have hε_ge : ∀ p : Fin N, Δ_det ≤ ε p := fun p => by
    have h1 : (1 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hk_pos p
    dsimp only [ε]; nlinarith
  have hfs_eq : fermiSeaConfig ε = i₀ := by
    ext p; simp [fermiSeaConfig, i₀, not_lt.mpr (le_trans (le_of_lt hΔ) (hε_ge p))]
  have hgap : ∀ i : Fin N → Bool, i ≠ i₀ → E i₀ + Δ_det ≤ E i := by
    intro i hi
    rw [← hfs_eq] at hi ⊢
    exact fermiSea_energy_gap ε (fun p => by rw [abs_of_pos (lt_of_lt_of_le hΔ (hε_ge p))]; exact hε_ge p) i hi
  have hEi0 : E i₀ = 0 := by simp [E, fermiSeaEnergy, i₀]
  have hOneNorm : ‖(1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)‖ ≤ 1 :=
    norm_unitary_le_one 1 (by simp)
  -- Apply theorem_eight_bare_basis_rwa_assembly
  have hbase := theorem_eight_bare_basis_rwa_assembly U hU1 hU2 E i₀
    (le_of_lt hβ_pos) hΔ hgap
    W_bare A_bare B_bare hW_herm hA_norm hB_norm hW_ann
    (M := 1) (fun _ => T) (fun _ => le_of_lt hT_pos)
    (fun _ => W_res) (fun _ => W_off) (fun _ => hWres_herm) (fun _ => hWoff_herm)
    (fun _ => hsplit_W)
    (fun _ => B_0 * g) (fun _ => by positivity)
    (fun _ a b h => hWoff_det a b h) (fun _ a => hWoff_row a) (fun _ b => hWoff_col b)
    (fun _ => 1) (fun _ => hOneNorm) (fun _ => by simp) (by simp)
  -- Identify A_ideal via fockEvol_resPart_fixedImpurity10_mulVec_init
  have hA_ideal_eq :
      Complex.exp (I * ((E i₀ * (∑ _ : Fin 1, T) : ℝ) : ℂ)) *
        @inner ℂ _ _ (fockBasisVec i₀)
          (Matrix.toEuclideanLin
            ((Uᴴ * A_bare * U) * gateProd 1 (fun _ => fockEvol (H₀_diag + W_res) T) * (Uᴴ * B_bare * U))
            (fockBasisVec i₀)) =
      Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ L *
        circuitPrefixU C (Fin.last L) y0 x0 := by
    have hgp1 : gateProd 1 (fun _ => fockEvol (H₀_diag + W_res) T) = fockEvol (H₀_diag + W_res) T := by
      simp [gateProd]
    rw [hEi0, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        hconj_A, hconj_B, hgp1]
    have hact :
        Matrix.toEuclideanLin (A_dr * fockEvol (H₀_diag + W_res) T * B_dr) (fockBasisVec i₀) =
          (fixedTraj C E_enc (g * effSc) T x0 a_fin) • fockBasisVec i₀ := by
      ext cfg
      change ((A_dr * fockEvol (H₀_diag + W_res) T * B_dr) *ᵥ (fockBasisVec i₀).ofLp) cfg =
        fixedTraj C E_enc (g * effSc) T x0 a_fin * (fockBasisVec i₀).ofLp cfg
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hB_act : B_dr *ᵥ (fockBasisVec i₀).ofLp = (fockBasisVec a_init).ofLp := by
        rw [fixedRankOne_mulVec]; simp [fockBasisVec]
      rw [hB_act, fockEvol_resPart_fixedImpurity10_mulVec_init C k hk_2 hk_3 Δ_det hΔ g T x0,
          fixedRankOne_mulVec]
      rfl
    rw [hact, inner_smul_right]
    have hnorm1 : @inner ℂ _ _ (fockBasisVec i₀) (fockBasisVec i₀) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_fockBasisVec]; simp
    rw [hnorm1, mul_one, fixedTraj_apply_encGenState]
    have hgT : g * effSc * T = Real.pi / 2 := mul_div_cancel₀ _ (ne_of_gt (mul_pos hg_pos heff_pos))
    have hkv_last : krawtchoukVec L (g * effSc * T) (Fin.last L) = (-I) ^ L := by
      rw [hgT]
      simp [krawtchoukVec, Real.cos_pi_div_two, Real.sin_pi_div_two, Nat.choose_self]
    rw [hkv_last]; rfl
  dsimp only at hbase
  rw [hA_ideal_eq] at hbase
  have hsum1 : (∑ _ : Fin 1, T) = T := by simp
  simp only [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at hbase
  -- Bound the three error terms by η_err / 3 + η_err / 2 ≤ η_err
  have hterm2 : 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ_det)) ≤ η_err / 3 := by
    have hβΔ : β * Δ_det = Real.log (6 * (C_card + 1) / η_err) + 1 := div_mul_cancel₀ _ (ne_of_gt hΔ)
    have hexp : Real.exp (-(β * Δ_det)) ≤ 1 / (6 * (C_card + 1) / η_err) := by
      rw [hβΔ, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hC_pos]
      have he : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      have hpos : (0 : ℝ) ≤ (6 * (C_card + 1) / η_err)⁻¹ := by positivity
      calc (6 * (C_card + 1) / η_err)⁻¹ * Real.exp (-1)
          ≤ (6 * (C_card + 1) / η_err)⁻¹ * 1 := mul_le_mul_of_nonneg_left he hpos
        _ = 1 / (6 * (C_card + 1) / η_err) := by rw [mul_one, one_div]
    have hcard_le : ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) ≤ C_card + 1 := by
      have h1 : ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) ≤ (Fintype.card (Fin N → Bool) : ℝ) := by
        exact_mod_cast Nat.sub_le (Fintype.card (Fin N → Bool)) 1
      dsimp only [C_card]; linarith
    calc 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ_det))
        ≤ 2 * (C_card + 1) * (1 / (6 * (C_card + 1) / η_err)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hcard_le (by norm_num)) hexp
            (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = η_err / 3 := by
          have hne : C_card + 1 ≠ 0 := by positivity
          field_simp; ring
  have hterm13 :
      2 * β * ‖W_bare‖ +
      (2 * (B_0 * g / Δ_det) + T * (B_0 * g / Δ_det * (2 * ‖W_res‖ + B_0 * g))) ≤ η_err / 2 := by
    have h1 : 2 * β * ‖W_bare‖ ≤ 2 * B_0 * β * g := by
      calc 2 * β * ‖W_bare‖ ≤ 2 * β * (B_0 * g) := mul_le_mul_of_nonneg_left hWbare_norm (by positivity)
        _ = 2 * B_0 * β * g := by ring
    have h3 : T * (B_0 * g / Δ_det * (2 * ‖W_res‖ + B_0 * g)) ≤ ((3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)) * g := by
      have hTg : T * g = (Real.pi / 2) / effSc := by
        dsimp only [T]; field_simp
      have hinner : 2 * ‖W_res‖ + B_0 * g ≤ 3 * B_0 * g := by linarith
      calc T * (B_0 * g / Δ_det * (2 * ‖W_res‖ + B_0 * g))
          ≤ T * (B_0 * g / Δ_det * (3 * B_0 * g)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by positivity)) (le_of_lt hT_pos)
        _ = (T * g) * (3 * B_0 ^ 2 / Δ_det) * g := by ring
        _ = ((Real.pi / 2) / effSc) * (3 * B_0 ^ 2 / Δ_det) * g := by rw [hTg]
        _ = ((3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)) * g := by ring
    have hsum_Dg : 2 * B_0 * β * g + (2 * (B_0 * g / Δ_det) + ((3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)) * g) = D_g * g := by
      dsimp only [D_g]; ring
    have hDg_g : D_g * g = η_err / 2 := mul_div_cancel₀ _ (ne_of_gt hDg_pos)
    linarith
  linarith

/-- **BQP YES/NO Separation Corollary for the Fixed-Impurity Star-Graph Model**:
    Setting `η_err = 1 / 10` and `y0 = x0` in `theorem_eight_fixed_impurity_star_graph_closure`
    yields purely polynomial bounds `β ≤ (N + 7) / Δ_det`, explicit `1 / g` and `T`, and
    unconditional `±7/30` BQP decision-gap separation whenever
    `circuitPrefixU C (Fin.last L) x0 x0 = 1 - 2 * p_acc`. -/
theorem theorem_eight_fixed_impurity_star_graph_bqp_closure
    {n L : ℕ} (C : ValidBankedCircuit n L)
    (x0 : Fin n → Bool) (p_acc : ℝ)
    (hamp : circuitPrefixU C (Fin.last L) x0 x0 = ((1 - 2 * p_acc : ℝ) : ℂ))
    {Δ_det : ℝ} (hΔ : 0 < Δ_det)
    (U : Matrix (Fin (fixedImpurityModes n L) → Bool) (Fin (fixedImpurityModes n L) → Bool) ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    let N := fixedImpurityModes n L
    ∃ (k : Fin N → ℕ)
      (impIdx : Fin 10 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (β g T : ℝ)
      (A_bare B_bare : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      (∀ p, 1 ≤ k p ∧ k p ≤ 1 + 2 * numIndepVars n L * (N ^ 4 + N ^ 6 + 1)) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W_sp (impIdx α) p = circuitEtaC C α p) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β_, j ≠ impIdx β_) → h_quad i j = 0) ∧
      (∀ α β_ : Fin 10, α ≠ β_ → h_quad (impIdx α) (impIdx β_) = 0) ∧
      0 < β ∧ β ≤ ((N : ℝ) + 7) / Δ_det ∧
      let B_0 : ℝ := 2 * (N : ℝ) * (18 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
      0 < g ∧ 1 / g = 20 * (2 * B_0 * β + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScale C)) ∧
      0 < T ∧ T = (Real.pi / 2) / (g * effKrawtchoukScale C) ∧
      ‖A_bare‖ ≤ 1 ∧ ‖B_bare‖ ≤ 1 ∧
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
      let W_bare := U * ((g : ℂ) • fixedImpurity10 (circuitEtaC C)) * Uᴴ
      let H_bare := U * H₀_diag * Uᴴ + W_bare
      let G_meas_bare := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * A_bare * fockEvol H_bare T * B_bare)).trace
      let E_enc : ℝ := E (encGenState C 0 (fun _ => false))
      let r := (I ^ L * Complex.exp (I * ((E_enc : ℂ) * (T : ℂ))) * G_meas_bare).re
      (2 / 3 ≤ p_acc → r ≤ -(7 / 30)) ∧ (p_acc ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro N
  obtain ⟨k, impIdx, W_sp, h_quad, β, g, T, A_bare, B_bare,
    hk, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta, hbb_zero, hii_zero,
    hβ_pos, hβ_le, hg_pos, hinv_g, hT_pos, hT_eq, hA_norm, hB_norm, herr⟩ :=
    theorem_eight_fixed_impurity_star_graph_closure C x0 x0 hΔ (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (1 / 10 : ℝ) ≤ 1) U hU1 hU2
  have hlog10 : Real.log (1 / (1 / 10 : ℝ)) ≤ 3 := by
    rw [one_div_one_div, Real.log_le_iff_le_exp (by norm_num)]
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have he3 : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
    rw [← Real.exp_nat_mul] at he3
    norm_num at he3 ⊢; linarith
  have hβ_le' : β ≤ ((N : ℝ) + 7) / Δ_det := by
    calc β ≤ ((N : ℝ) + 4 + Real.log (1 / (1 / 10 : ℝ))) / Δ_det := hβ_le
      _ ≤ ((N : ℝ) + 7) / Δ_det := div_le_div_of_nonneg_right (by linarith) (le_of_lt hΔ)
  have hinv_g' : 1 / g = 20 * (2 * (2 * (N : ℝ) * (18 * (N : ℝ) + 4 * (N : ℝ) ^ 2)) * β + 2 * (2 * (N : ℝ) * (18 * (N : ℝ) + 4 * (N : ℝ) ^ 2)) / Δ_det + (3 * Real.pi / 2) * (2 * (N : ℝ) * (18 * (N : ℝ) + 4 * (N : ℝ) ^ 2)) ^ 2 / (Δ_det * effKrawtchoukScale C)) := by
    rw [hinv_g]; ring
  refine ⟨k, impIdx, W_sp, h_quad, β, g, T, A_bare, B_bare,
    hk, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta, hbb_zero, hii_zero,
    hβ_pos, hβ_le', hg_pos, hinv_g', hT_pos, hT_eq, hA_norm, hB_norm, ?_⟩
  intro E H₀_diag W_bare H_bare G_meas_bare E_enc r
  dsimp only at herr
  rw [hamp] at herr
  -- Multiply by unit-modulus phase I^L * exp(i E_enc T)
  set ph : ℂ := I ^ L * Complex.exp (I * ((E_enc : ℂ) * (T : ℂ)))
  have hph_norm : ‖ph‖ = 1 := by
    dsimp only [ph]
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have : I * ((E_enc : ℂ) * (T : ℂ)) = ((E_enc * T : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hph_cancel : ph * (Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ L) = 1 := by
    dsimp only [ph]
    have hI : I ^ L * (-I) ^ L = 1 := by
      rw [← mul_pow]; norm_num
    have hexp : Complex.exp (I * ((E_enc : ℂ) * (T : ℂ))) *
        Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc I ^ L * Complex.exp (I * ((E_enc : ℂ) * (T : ℂ))) *
          (Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ L)
        = (I ^ L * (-I) ^ L) *
          (Complex.exp (I * ((E_enc : ℂ) * (T : ℂ))) *
            Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ))))) := by ring
      _ = 1 := by rw [hI, hexp, mul_one]
  have hre_err : |r - (1 - 2 * p_acc)| ≤ 1 / 10 := by
    have h1 : ph * G_meas_bare - ((1 - 2 * p_acc : ℝ) : ℂ) =
        ph * (G_meas_bare - Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ L *
          ((1 - 2 * p_acc : ℝ) : ℂ)) := by
      rw [mul_sub, ← mul_assoc, hph_cancel, one_mul]
    have h2 : |r - (1 - 2 * p_acc)| = |(ph * G_meas_bare - ((1 - 2 * p_acc : ℝ) : ℂ)).re| := by
      simp [r, ph]
    rw [h2]
    calc |(ph * G_meas_bare - ((1 - 2 * p_acc : ℝ) : ℂ)).re|
        ≤ ‖ph * G_meas_bare - ((1 - 2 * p_acc : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖ph‖ * ‖G_meas_bare - Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ L *
            ((1 - 2 * p_acc : ℝ) : ℂ)‖ := by rw [h1, norm_mul]
      _ ≤ 1 / 10 := by rw [hph_norm, one_mul]; exact herr
  have habs := abs_le.mp hre_err
  constructor
  · intro hp; linarith
  · intro hp; linarith

/-- Helper indicator for 2-qubit `CZ` steps (`1` for `CZ`, `0` for 1-qubit `H`, `T`, `Xfer`). -/
def isCZStep {n : ℕ} (g : BankedGate n) : ℤ :=
  match g with
  | .CZ _ _ _ => 1
  | _ => 0

/-- Running even–odd `CZ` parity imbalance over the first `k` step pairs `(2j, 2j+1)`. -/
def czImbalance {n L : ℕ} (C : ValidBankedCircuit n L) (k : ℕ) : ℤ :=
  ∑ j : Fin k,
    if hj : 2 * j.val + 1 < L then
      isCZStep (C.steps ⟨2 * j.val, by omega⟩) - isCZStep (C.steps ⟨2 * j.val + 1, hj⟩)
    else 0

/-- **Explicit Polynomial Bound on `1 / effKrawtchoukScale C` for Balanced Circuits**:
    Whenever the even–odd `CZ` parity imbalance satisfies `|czImbalance C k| ≤ 1` for every
    prefix `2k ≤ L` (trivially achieved for any circuit by inserting at most one identity `Xfer`
    between same-parity `CZ` gates), `1 / effKrawtchoukScale C` is bounded by an explicit
    polynomial `4 * (L + 1)^4 * (8 * n * (L + 1) + 4)^6` in `(n, L)`.
    Combined with `theorem_eight_fixed_impurity_star_graph_bqp_closure`, this gives explicit
    polynomial upper bounds on `k p`, `ε p`, `β`, `1 / g`, and `T` purely in `(n, L, 1 / Δ_det)`. -/
theorem effKrawtchoukScale_inv_poly_of_balanced {n L : ℕ} (C : ValidBankedCircuit n L)
    (hbal : ∀ k : ℕ, 2 * k ≤ L → |czImbalance C k| ≤ 1) :
    1 / effKrawtchoukScale C ≤
      4 * ((L + 1 : ℕ) : ℝ) ^ 4 * ((8 * n * (L + 1) + 4 : ℕ) : ℝ) ^ 6 := by
  set M : ℝ := ((8 * n * (L + 1) + 4 : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  have hM_ge1 : (1 : ℝ) ≤ M := by
    show (1 : ℝ) ≤ ((8 * n * (L + 1) + 4 : ℕ) : ℝ)
    exact_mod_cast (by omega : 1 ≤ 8 * n * (L + 1) + 4)
  have hη2 : (qubitEta n L) ^ 2 = M⁻¹ := by
    unfold qubitEta; rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt hM_pos)]
  have hstep_sq : ∀ r : Fin L,
      (stepAlpha (qubitEta n L) (C.steps r)) ^ 2 = M ^ (-(2 * (1 + isCZStep (C.steps r)))) := by
    intro r
    cases h : C.steps r <;> simp only [stepAlpha, isCZStep]
    · rw [← pow_mul, show 2 * 2 = 2 * 2 from rfl, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
    · rw [← pow_mul, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
    · rw [← pow_mul, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
    · rw [← pow_mul, show 4 * 2 = 2 * 4 from rfl, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
  -- Exact closed form for (clkEtaRaw C (2k))^2 via two-step recursion
  have heven_rec : ∀ (k : ℕ) (hk : 2 * k ≤ L),
      (clkEtaRaw C ⟨2 * k, by omega⟩) ^ 2 =
        (∏ j : Fin k,
          (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
          (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) *
        M ^ (-(2 * czImbalance C k)) := by
    intro k hk
    induction k with
    | zero => simp [clkEtaRaw, czImbalance]
    | succ k ih =>
      have hk_prev : 2 * k ≤ L := by omega
      have h2k_lt : 2 * k < L := by omega
      have h2k1_lt : 2 * k + 1 < L := by omega
      have hstep1 : clkEtaRaw C ⟨2 * k + 1, by omega⟩ =
          Real.sqrt (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) /
            (clkEtaRaw C ⟨2 * k, by omega⟩ * stepAlpha (qubitEta n L) (C.steps ⟨2 * k, h2k_lt⟩)) := by
        dsimp only [clkEtaRaw]; rw [dif_pos h2k_lt]
      have hstep2 : clkEtaRaw C ⟨2 * (k + 1), by omega⟩ =
          Real.sqrt (((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) /
            (clkEtaRaw C ⟨2 * k + 1, by omega⟩ * stepAlpha (qubitEta n L) (C.steps ⟨2 * k + 1, h2k1_lt⟩)) := by
        have heq : (⟨2 * (k + 1), by omega⟩ : Fin (L + 1)) = ⟨(2 * k + 1) + 1, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [heq]; dsimp only [clkEtaRaw]; rw [dif_pos h2k1_lt]
      have hsq2 : (clkEtaRaw C ⟨2 * (k + 1), by omega⟩) ^ 2 =
          ((((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) /
            (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ))) *
          ((stepAlpha (qubitEta n L) (C.steps ⟨2 * k, h2k_lt⟩)) ^ 2 /
            (stepAlpha (qubitEta n L) (C.steps ⟨2 * k + 1, h2k1_lt⟩)) ^ 2) *
          (clkEtaRaw C ⟨2 * k, by omega⟩) ^ 2 := by
        rw [hstep2, div_pow, Real.sq_sqrt (by positivity), mul_pow, hstep1, div_pow,
            Real.sq_sqrt (by positivity), mul_pow]
        have h1 : (clkEtaRaw C ⟨2 * k, by omega⟩) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (clkEtaRaw_pos C _))
        have h2 : (stepAlpha (qubitEta n L) (C.steps ⟨2 * k, h2k_lt⟩)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (ne_of_gt (stepAlpha_pos (qubitEta_pos n L) _))
        have h3 : (stepAlpha (qubitEta n L) (C.steps ⟨2 * k + 1, h2k1_lt⟩)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (ne_of_gt (stepAlpha_pos (qubitEta_pos n L) _))
        have h4 : (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) ≠ 0 := by
          have h4a : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h4b : ((L - 2 * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : L - 2 * k ≠ 0)
          exact mul_ne_zero h4a h4b
        field_simp
      rw [hsq2, ih hk_prev, hstep_sq ⟨2 * k, h2k_lt⟩, hstep_sq ⟨2 * k + 1, h2k1_lt⟩,
          ← zpow_sub₀ (ne_of_gt hM_pos), Fin.prod_univ_castSucc]
      have himb : czImbalance C (k + 1) = czImbalance C k +
          (isCZStep (C.steps ⟨2 * k, h2k_lt⟩) - isCZStep (C.steps ⟨2 * k + 1, h2k1_lt⟩)) := by
        unfold czImbalance
        rw [Fin.sum_univ_castSucc]
        simp [Fin.last, h2k1_lt]
      have hpow_rhs : M ^ (-(2 * czImbalance C (k + 1))) =
          M ^ (-(2 * czImbalance C k)) *
          M ^ (-(2 * (isCZStep (C.steps ⟨2 * k, h2k_lt⟩) - isCZStep (C.steps ⟨2 * k + 1, h2k1_lt⟩)))) := by
        rw [himb, mul_add, neg_add, zpow_add₀ (ne_of_gt hM_pos)]
      have hexp_eq : -(2 * (1 + isCZStep (C.steps ⟨2 * k, h2k_lt⟩))) -
          -(2 * (1 + isCZStep (C.steps ⟨2 * k + 1, h2k1_lt⟩))) =
          -(2 * (isCZStep (C.steps ⟨2 * k, h2k_lt⟩) - isCZStep (C.steps ⟨2 * k + 1, h2k1_lt⟩))) := by ring
      rw [hpow_rhs, hexp_eq]
      simp only [Fin.val_last, Fin.val_castSucc]
      ring
  -- Bound the two-step Krawtchouk ratio product in [1/(L+1), L+1] by induction on k
  have hprod_upper : ∀ (k : ℕ) (hk : 2 * k ≤ L),
      (∏ j : Fin k,
        (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
        (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      have hprev := ih (by omega)
      have hfactor : (((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) /
          (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) ≤
          ((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((L - 2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 2 * k)
        rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) hpos1]
        have hle1 : ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * (k + 1) + 1)
        have hle2 : ((L - (2 * k + 1) : ℕ) : ℝ) ≤ ((L - 2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : L - (2 * k + 1) ≤ L - 2 * k)
        have hnn1 : (0 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by positivity
        have hnn2 : (0 : ℝ) ≤ ((L - (2 * k + 1) : ℕ) : ℝ) := by positivity
        have hprod : ((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ) ≤
            ((2 * (k + 1) + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ) := mul_le_mul hle1 hle2 hnn2 (by positivity)
        nlinarith
      have hnn : 0 ≤ ∏ j : Fin k,
          (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
          (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ)) :=
        Finset.prod_nonneg fun j _ => by positivity
      calc (∏ j : Fin k,
              (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
              (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) *
            ((((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) /
              (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)))
          ≤ ((2 * k + 1 : ℕ) : ℝ) * (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) :=
            mul_le_mul hprev hfactor (by positivity) (by positivity)
        _ = ((2 * (k + 1) + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ (by positivity)
  have hprod_lower : ∀ (k : ℕ) (hk : 2 * k ≤ L),
      ((L - 2 * k + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) ≤
      (∏ j : Fin k,
        (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
        (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) := by
    intro k hk
    induction k with
    | zero => simp; rw [div_self (by positivity)]
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      have hprev := ih (by omega)
      have hfactor : ((L - 2 * (k + 1) + 1 : ℕ) : ℝ) / ((L - 2 * k + 1 : ℕ) : ℝ) ≤
          (((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) /
          (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) := by
        have hpos1 : (0 : ℝ) < ((L - 2 * k + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ) := by
          apply mul_pos <;> exact_mod_cast (by omega : 0 < _)
        rw [div_le_div_iff₀ hpos1 hpos2]
        have h1 : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
        have h2 : ((L - 2 * (k + 1) + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ) ≤
            ((L - (2 * k + 1) : ℕ) : ℝ) * ((L - 2 * k + 1 : ℕ) : ℝ) := by
          have ha : L - 2 * (k + 1) + 1 = L - (2 * k + 1) := by omega
          rw [ha]
          have hb : ((L - 2 * k : ℕ) : ℝ) ≤ ((L - 2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L - 2 * k ≤ L - 2 * k + 1)
          exact mul_le_mul_of_nonneg_left hb (by positivity)
        have hprod : ((L - 2 * (k + 1) + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) ≤
            (((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) * ((L - 2 * k + 1 : ℕ) : ℝ) := by
          calc ((L - 2 * (k + 1) + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ))
              = ((2 * k + 1 : ℕ) : ℝ) * (((L - 2 * (k + 1) + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) := by ring
            _ ≤ ((2 * k + 2 : ℕ) : ℝ) * (((L - (2 * k + 1) : ℕ) : ℝ) * ((L - 2 * k + 1 : ℕ) : ℝ)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) * ((L - 2 * k + 1 : ℕ) : ℝ) := by ring
        exact hprod
      calc ((L - 2 * (k + 1) + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
          = (((L - 2 * k + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) *
            (((L - 2 * (k + 1) + 1 : ℕ) : ℝ) / ((L - 2 * k + 1 : ℕ) : ℝ)) := by
            have hne : ((L - 2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ (∏ j : Fin k,
              (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
              (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) *
            ((((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) /
              (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ))) :=
            mul_le_mul hprev hfactor (by positivity)
              (Finset.prod_nonneg fun j _ => by positivity)
  -- Bound M^(-(2 * czImbalance C k)) in [M^(-2), M^2]
  have hM_zpow_bounds : ∀ (k : ℕ) (hk : 2 * k ≤ L),
      M ^ (-2 : ℤ) ≤ M ^ (-(2 * czImbalance C k)) ∧ M ^ (-(2 * czImbalance C k)) ≤ M ^ (2 : ℤ) := by
    intro k hk
    have h1 := abs_le.mp (hbal k hk)
    constructor
    · exact zpow_le_zpow_right₀ hM_ge1 (by omega)
    · exact zpow_le_zpow_right₀ hM_ge1 (by omega)
  -- Bound every (clkEtaRaw C r)^2 ≤ (L+1)^3 * M^6
  have hterm_le : ∀ r : Fin (L + 1),
      (clkEtaRaw C r) ^ 2 ≤ ((L + 1 : ℕ) : ℝ) ^ 3 * M ^ 6 := by
    intro r
    by_cases heven : r.val % 2 = 0
    · let k := r.val / 2
      have hr_eq : r = ⟨2 * k, by omega⟩ := by apply Fin.ext; dsimp [k]; omega
      rw [hr_eq, heven_rec k (by omega)]
      have hp_le : (∏ j : Fin k,
          (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
          (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) ≤ ((L + 1 : ℕ) : ℝ) :=
        le_trans (hprod_upper k (by omega)) (by exact_mod_cast (by omega : 2 * k + 1 ≤ L + 1))
      have hL1_ge1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L + 1)
      calc (∏ j : Fin k,
              (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
              (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) * M ^ (-(2 * czImbalance C k))
          ≤ ((L + 1 : ℕ) : ℝ) * M ^ (2 : ℤ) :=
            mul_le_mul hp_le (hM_zpow_bounds k (by omega)).2 (by positivity) (by positivity)
        _ = ((L + 1 : ℕ) : ℝ) * M ^ 2 := by norm_cast
        _ ≤ ((L + 1 : ℕ) : ℝ) ^ 3 * M ^ 6 := by
            have hL3 : ((L + 1 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ 3 := by
              calc ((L + 1 : ℕ) : ℝ) = ((L + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ ((L + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_right₀ hL1_ge1 (by norm_num)
            have hM6 : M ^ 2 ≤ M ^ 6 := pow_le_pow_right₀ hM_ge1 (by norm_num)
            exact mul_le_mul hL3 hM6 (by positivity) (by positivity)
    · let k := r.val / 2
      have h2k_lt : 2 * k < L := by omega
      have hr_eq : r = ⟨2 * k + 1, by omega⟩ := by apply Fin.ext; dsimp [k]; omega
      rw [hr_eq]
      have hstep1 : clkEtaRaw C ⟨2 * k + 1, by omega⟩ =
          Real.sqrt (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) /
            (clkEtaRaw C ⟨2 * k, by omega⟩ * stepAlpha (qubitEta n L) (C.steps ⟨2 * k, h2k_lt⟩)) := by
        dsimp only [clkEtaRaw]; rw [dif_pos h2k_lt]
      rw [hstep1, div_pow, Real.sq_sqrt (by positivity), mul_pow, heven_rec k (by omega), hstep_sq ⟨2 * k, h2k_lt⟩]
      have hnum_le : (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) ≤ ((L + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : ((2 * k + 1 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ L + 1)
        have h2 : ((L - 2 * k : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L - 2 * k ≤ L + 1)
        nlinarith
      have hprod_ge : (1 : ℝ) / ((L + 1 : ℕ) : ℝ) ≤
          ∏ j : Fin k,
            (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
            (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ)) := by
        refine le_trans ?_ (hprod_lower k (by omega))
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (by omega : 1 ≤ L - 2 * k + 1)
      have hstep_ge : M ^ (-4 : ℤ) ≤ M ^ (-(2 * (1 + isCZStep (C.steps ⟨2 * k, h2k_lt⟩)))) := by
        apply zpow_le_zpow_right₀ hM_ge1
        cases C.steps ⟨2 * k, h2k_lt⟩ <;> simp [isCZStep]
      have hden_ge : (1 / ((L + 1 : ℕ) : ℝ)) * M ^ (-6 : ℤ) ≤
          (∏ j : Fin k,
            (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
            (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) *
          M ^ (-(2 * czImbalance C k)) * M ^ (-(2 * (1 + isCZStep (C.steps ⟨2 * k, h2k_lt⟩)))) := by
        have h1 : (1 / ((L + 1 : ℕ) : ℝ)) * M ^ (-2 : ℤ) ≤
            (∏ j : Fin k,
              (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
              (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) * M ^ (-(2 * czImbalance C k)) :=
          mul_le_mul hprod_ge (hM_zpow_bounds k (by omega)).1 (by positivity)
            (Finset.prod_nonneg fun j _ => by positivity)
        calc (1 / ((L + 1 : ℕ) : ℝ)) * M ^ (-6 : ℤ)
            = ((1 / ((L + 1 : ℕ) : ℝ)) * M ^ (-2 : ℤ)) * M ^ (-4 : ℤ) := by
              rw [mul_assoc, ← zpow_add₀ (ne_of_gt hM_pos)]; norm_num
          _ ≤ ((∏ j : Fin k,
                (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
                (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) * M ^ (-(2 * czImbalance C k))) *
              M ^ (-(2 * (1 + isCZStep (C.steps ⟨2 * k, h2k_lt⟩)))) :=
              mul_le_mul h1 hstep_ge (by positivity) (by positivity)
      calc (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) /
            ((∏ j : Fin k,
              (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
              (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) *
            M ^ (-(2 * czImbalance C k)) * M ^ (-(2 * (1 + isCZStep (C.steps ⟨2 * k, h2k_lt⟩)))))
          ≤ ((L + 1 : ℕ) : ℝ) ^ 2 / ((1 / ((L + 1 : ℕ) : ℝ)) * M ^ (-6 : ℤ)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = ((L + 1 : ℕ) : ℝ) ^ 3 * M ^ 6 := by
            have h6 : M ^ (-6 : ℤ) = (M ^ 6)⁻¹ := by
              rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
            rw [h6]; field_simp
  -- Sum over Fin (L + 1)
  unfold effKrawtchoukScale
  rw [one_div_one_div]
  calc 4 * ∑ r : Fin (L + 1), (clkEtaRaw C r) ^ 2
      ≤ 4 * ∑ _r : Fin (L + 1), (((L + 1 : ℕ) : ℝ) ^ 3 * M ^ 6) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hterm_le r) (by norm_num)
    _ = 4 * ((L + 1 : ℕ) : ℝ) ^ 4 * M ^ 6 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Part8

end ImpurityComplexity
