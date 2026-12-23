import ImpurityComplexity.HardnessBulletproof

/-!
# Theorem 7: Fermionic Orbital Encoding of the Ring Clock and Clean Qubit

This module closes Item 5 of the v10 verification checklist for Theorem 7
(`thm:dqc1hard` in Section 7.1):

In `theorem_seven_universal_pauli_poly_closure`, the ring clock (`Fin L`) and the
clean qubit (`Fin 2`) are represented as abstract finite registers tensored with the
`(4 + 2n)`-mode bus+bath Fock space. Here we eliminate those abstract registers
completely by embedding `Fin L × Fin 2` into the **strictly fermion-parity-even**
subspace of `2 * (c + 1)` spinless fermionic modes (`c + 1` spinful orbitals, where
`c = Nat.clog 2 L = ⌈log₂ L⌉`) via the pair encoding `0 ↦ |00⟩`, `1 ↦ |11⟩`
matching Section 7.1 of the paper:

- **Total impurity modes**: `N_imp = 2 * c + 6 = 2 * N_orb`, i.e.,
  `N_orb = Nat.clog 2 L + 3 = O(log L)` spinful impurity orbitals
  (`c` clock orbitals + `1` clean-qubit orbital + `2` bus orbitals).
- **Total system modes**: `N_tot = 2 * (c + 1) + (4 + 2 * n) = N_imp + 2 * n`.
- **Exact Jordan–Wigner hybridization and bath**: `H_hyb_ferm` and `H_bath_ferm`
  are the genuine strictly quadratic fermionic hopping and diagonal bath operators
  on `Fin N_tot → Bool`, factoring identically as `1 ⊗ H_hyb` and `1 ⊗ H_bath`
  because bilinear products cancel the Jordan–Wigner parity string identically on
  the entire Fock space.
- **Strictly impurity-local, Hermitian, fermion-parity-even `H_imp_ferm`, `A_ferm`, `B_ferm`**:
  - Act strictly on the first `N_imp = 2 * c + 6` impurity modes (`isImpurityLocal`).
  - Commute with both the impurity fermion parity operator `impFermionParity` and
    the total fermion parity operator `fermionParityMat`, and vanish identically on
    odd-parity clock+clean Fock states.
  - Commute with every bath annihilation and creation operator `jwAnnihilate (fermBathMode ...)`.
  - Preserve operator norm identically (`‖H_imp_ferm‖ = ‖H_imp‖`), with explicit
    polynomial norm bound `‖H_imp_ferm‖ ≤ poly(n, M, ∑ θ_r, 1/ε)` and `‖A_ferm‖, ‖B_ferm‖ ≤ 1`.
- **Exact `β = 0` trace correlator preservation**:
  The unnormalized trace correlator on `Fin N_tot → Bool` equals the abstract one
  identically (zero extra error), giving the normalized `β = 0` correlator readout
  `‖2^(N_imp - 1) * C_AB_ferm - Re(Tr(U_bath * P_{bus=0})) / 4^n‖ ≤ ε`
  with `2^(N_imp - 1) = 2^(2c + 5) < 128 * L^2 = poly(n, M, ∑ θ_r, 1/ε)`.
- **Concrete nonvacuous witness**: `theorem_seven_fermionic_nonvacuous_witness`
  instantiates `theorem_seven_fermionic_orbital_closure` on a 2-qubit entangling
  `X ⊗ Z` circuit at `θ = π/4`, `ε = 1/10`.
-/

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
open Complex

namespace ImpurityComplexity

set_option maxHeartbeats 800000

/-! ### Part 1: Fermionic Mode Layout, Canonical Fock Splitting, and Parity Operators -/

/-- Number of spinless fermionic modes encoding the ring clock (`2c`) and clean qubit (`2`). -/
abbrev fermClockCleanModes (c : ℕ) : ℕ := 2 * (c + 1)

/-- Number of spinless impurity modes (`2c` clock + `2` clean qubit + `4` bus = `2(c + 3)`). -/
abbrev fermImpModes (c : ℕ) : ℕ := 2 * c + 6

/-- Total number of spinless fermionic modes (`N_imp + 2n = 2(c + 1) + (4 + 2n)`). -/
abbrev fermTotModes (c n : ℕ) : ℕ := 2 * (c + 1) + (4 + 2 * n)

lemma fermTotModes_eq_imp_add_bath (c n : ℕ) :
    fermTotModes c n = fermImpModes c + 2 * n := by
  unfold fermTotModes fermImpModes; omega

lemma fermImpModes_eq_two_mul_orb (c : ℕ) :
    fermImpModes c = 2 * (c + 3) := by
  unfold fermImpModes; omega

/-- Bus mode `(α, s)` inside the full `fermTotModes c n`-mode fermionic register. -/
def fermBusMode (c n : ℕ) (α s : Fin 2) : Fin (fermTotModes c n) :=
  ⟨2 * (c + 1) + (busMode n α s).1, by
    unfold fermTotModes busMode; omega⟩

/-- Bath mode `(j, s)` inside the full `fermTotModes c n`-mode fermionic register. -/
def fermBathMode (c n : ℕ) (j : Fin n) (s : Fin 2) : Fin (fermTotModes c n) :=
  ⟨2 * (c + 1) + (bathMode n j s).1, by
    unfold fermTotModes bathMode; omega⟩

/-- Right-shift embedding `Fin N₂ → Fin (N₁ + N₂)` placing modes after the first `N₁` modes. -/
def fockShiftRight (N₁ N₂ : ℕ) (p : Fin N₂) : Fin (N₁ + N₂) :=
  ⟨N₁ + p.1, by omega⟩

/-- Left-shift embedding `Fin N₁ → Fin (N₁ + N₂)` placing modes in the first `N₁` modes. -/
def fockShiftLeft (N₁ N₂ : ℕ) (p : Fin N₁) : Fin (N₁ + N₂) :=
  ⟨p.1, by omega⟩

/-- Canonical equivalence splitting a `(N₁ + N₂)`-mode Fock configuration into its
    first `N₁` modes and remaining `N₂` modes. -/
def fockSplitEquiv (N₁ N₂ : ℕ) :
    (Fin (N₁ + N₂) → Bool) ≃ (Fin N₁ → Bool) × (Fin N₂ → Bool) where
  toFun cfg := (fun i => cfg ⟨i.1, by omega⟩, fun j => cfg ⟨N₁ + j.1, by omega⟩)
  invFun p k := if h : k.1 < N₁ then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - N₁, by omega⟩
  left_inv cfg := by
    funext k
    by_cases h : k.1 < N₁
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hk : N₁ + (k.1 - N₁) = k.1 := by omega
      exact congrArg cfg (Fin.ext hk)
  right_inv p := by
    ext i
    · have hi : i.1 < N₁ := i.2
      simp only [hi, ↓reduceDIte]
    · have hj : ¬(N₁ + i.1 < N₁) := by omega
      simp only [hj, ↓reduceDIte]
      have hsub : N₁ + i.1 - N₁ = i.1 := by omega
      exact congrArg p.2 (Fin.ext hsub)

/-- Canonical equivalence splitting the full `fermTotModes c n` register into the
    `fermImpModes c = 2c + 6` impurity modes and the `2n` bath modes. -/
def fockImpBathEquiv (c n : ℕ) :
    (Fin (fermTotModes c n) → Bool) ≃ (Fin (fermImpModes c) → Bool) × (Fin (2 * n) → Bool) where
  toFun cfg := (fun i => cfg ⟨i.1, by unfold fermTotModes fermImpModes at *; omega⟩,
    fun j => cfg ⟨fermImpModes c + j.1, by unfold fermTotModes fermImpModes at *; omega⟩)
  invFun p k :=
    if h : k.1 < fermImpModes c then p.1 ⟨k.1, h⟩
    else p.2 ⟨k.1 - fermImpModes c, by unfold fermTotModes fermImpModes at *; omega⟩
  left_inv cfg := by
    funext k
    by_cases h : k.1 < fermImpModes c
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hk : fermImpModes c + (k.1 - fermImpModes c) = k.1 := by omega
      exact congrArg cfg (Fin.ext hk)
  right_inv p := by
    ext i
    · have hi : i.1 < fermImpModes c := i.2
      simp only [hi, ↓reduceDIte]
    · have hj : ¬(fermImpModes c + i.1 < fermImpModes c) := by omega
      simp only [hj, ↓reduceDIte]
      have hsub : fermImpModes c + i.1 - fermImpModes c = i.1 := by omega
      exact congrArg p.2 (Fin.ext hsub)

/-- Embed the tensor product `M₁ ⊗ M₂` into `Matrix (Fin (N₁ + N₂) → Bool) _ ℂ`
    via `fockSplitEquiv N₁ N₂`. -/
def fockEmbedKron {N₁ N₂ : ℕ}
    (M₁ : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ)
    (M₂ : Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ) :
    Matrix (Fin (N₁ + N₂) → Bool) (Fin (N₁ + N₂) → Bool) ℂ :=
  Matrix.reindex (fockSplitEquiv N₁ N₂).symm (fockSplitEquiv N₁ N₂).symm
    (Matrix.kroneckerMap (· * ·) M₁ M₂)

/-- Lift an impurity-only operator on the `fermImpModes c = 2c + 6` impurity modes
    to the full `fermTotModes c n` Fock space (acting as identity on the `2n` bath modes). -/
def fockImpLift (c n : ℕ)
    (O_imp : Matrix (Fin (fermImpModes c) → Bool) (Fin (fermImpModes c) → Bool) ℂ) :
    Matrix (Fin (fermTotModes c n) → Bool) (Fin (fermTotModes c n) → Bool) ℂ :=
  Matrix.reindex (fockImpBathEquiv c n).symm (fockImpBathEquiv c n).symm
    (Matrix.kroneckerMap (· * ·) O_imp (1 : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ))

/-- Predicate asserting that an operator on `Fin (fermTotModes c n) → Bool` is strictly
    impurity-local, acting only on the `fermImpModes c = 2c + 6` impurity modes
    (`c + 3` spinful orbitals) and identically on the `2n` bath modes. -/
def isImpurityLocal (c n : ℕ)
    (O : Matrix (Fin (fermTotModes c n) → Bool) (Fin (fermTotModes c n) → Bool) ℂ) : Prop :=
  ∃ O_imp : Matrix (Fin (fermImpModes c) → Bool) (Fin (fermImpModes c) → Bool) ℂ,
    O = fockImpLift c n O_imp

/-- Fermion parity eigenvalue `(-1)^{∑_{p ∈ S} n_p}` on a mode subset `S ⊆ Fin N`. -/
def subFermionParityVal {N : ℕ} (S : Finset (Fin N)) (cfg : Fin N → Bool) : ℂ :=
  (-1 : ℂ) ^ (S.filter (fun p : Fin N => cfg p = true)).card

/-- Fermion parity operator `∏_{p ∈ S} (1 - 2 n_p)` on a mode subset `S ⊆ Fin N`. -/
def subFermionParityMat {N : ℕ} (S : Finset (Fin N)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal (subFermionParityVal S)

/-- Total fermion parity eigenvalue `(-1)^{∑_p n_p}` on `Fin N → Bool`. -/
def fermionParityVal {N : ℕ} (cfg : Fin N → Bool) : ℂ :=
  subFermionParityVal Finset.univ cfg

/-- Total fermion parity operator `(-1)^{\hat N}` on `Fin N → Bool`. -/
def fermionParityMat (N : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  subFermionParityMat (Finset.univ : Finset (Fin N))

/-- Impurity mode subset `{m : Fin (fermTotModes c n) | m < fermImpModes c}`. -/
def fermImpModeSet (c n : ℕ) : Finset (Fin (fermTotModes c n)) :=
  Finset.univ.filter (fun m : Fin (fermTotModes c n) => m.1 < fermImpModes c)

/-- Impurity fermion parity operator `(-1)^{\hat N_{\mathrm{imp}}}` acting on the
    `fermImpModes c = 2c + 6` impurity modes. -/
def impFermionParity (c n : ℕ) :
    Matrix (Fin (fermTotModes c n) → Bool) (Fin (fermTotModes c n) → Bool) ℂ :=
  subFermionParityMat (fermImpModeSet c n)

/-- Clock+clean-qubit fermion parity operator `(-1)^{\hat N_{\mathrm{clk}+q_0}}`
    acting on the first `2 * (c + 1)` modes. -/
def clockCleanFermionParity (c n : ℕ) :
    Matrix (Fin (fermTotModes c n) → Bool) (Fin (fermTotModes c n) → Bool) ℂ :=
  fockEmbedKron (fermionParityMat (2 * (c + 1)))
    (1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)

/-! ### Part 2: Algebraic Properties of `fockEmbedKron`, `fockImpLift`, and Fermion Parity -/

lemma fockEmbedKron_apply {N₁ N₂ : ℕ}
    (M₁ : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ)
    (M₂ : Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ)
    (a b : Fin (N₁ + N₂) → Bool) :
    fockEmbedKron M₁ M₂ a b =
      M₁ (fockSplitEquiv N₁ N₂ a).1 (fockSplitEquiv N₁ N₂ b).1 *
      M₂ (fockSplitEquiv N₁ N₂ a).2 (fockSplitEquiv N₁ N₂ b).2 := by
  rfl

private lemma matrix_reindex_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp e.symm (fun k => A (e.symm i) k * B k (e.symm j)))

lemma fockEmbedKron_mul {N₁ N₂ : ℕ}
    (A₁ B₁ : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ)
    (A₂ B₂ : Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ) :
    fockEmbedKron A₁ A₂ * fockEmbedKron B₁ B₂ = fockEmbedKron (A₁ * B₁) (A₂ * B₂) := by
  unfold fockEmbedKron
  rw [matrix_reindex_mul, ← Matrix.mul_kronecker_mul]

lemma fockEmbedKron_conjTranspose {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ)
    (A₂ : Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ) :
    (fockEmbedKron A₁ A₂)ᴴ = fockEmbedKron A₁ᴴ A₂ᴴ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, fockEmbedKron_apply, star_mul']

lemma fockEmbedKron_one_one (N₁ N₂ : ℕ) :
    fockEmbedKron (1 : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ)
      (1 : Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ) = 1 := by
  ext a b
  simp only [fockEmbedKron_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : fockSplitEquiv N₁ N₂ a ≠ fockSplitEquiv N₁ N₂ b :=
      fun h => hab ((fockSplitEquiv N₁ N₂).injective h)
    by_cases h1 : (fockSplitEquiv N₁ N₂ a).1 = (fockSplitEquiv N₁ N₂ b).1
    · have h2 : (fockSplitEquiv N₁ N₂ a).2 ≠ (fockSplitEquiv N₁ N₂ b).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      simp [hab, h1, h2]
    · simp [hab, h1]

lemma fockEmbedKron_add_left {N₁ N₂ : ℕ}
    (A₁ B₁ : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ)
    (A₂ : Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ) :
    fockEmbedKron (A₁ + B₁) A₂ = fockEmbedKron A₁ A₂ + fockEmbedKron B₁ A₂ := by
  ext a b; simp [fockEmbedKron_apply, add_mul]

lemma fockEmbedKron_add_right {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ)
    (A₂ B₂ : Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ) :
    fockEmbedKron A₁ (A₂ + B₂) = fockEmbedKron A₁ A₂ + fockEmbedKron A₁ B₂ := by
  ext a b; simp [fockEmbedKron_apply, mul_add]

lemma fockEmbedKron_sub_right {N₁ N₂ : ℕ}
    (A₁ : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ)
    (A₂ B₂ : Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ) :
    fockEmbedKron A₁ (A₂ - B₂) = fockEmbedKron A₁ A₂ - fockEmbedKron A₁ B₂ := by
  ext a b; simp [fockEmbedKron_apply, mul_sub]

lemma fockEmbedKron_smul_right {N₁ N₂ : ℕ} (z : ℂ)
    (A₁ : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ)
    (A₂ : Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ) :
    fockEmbedKron A₁ (z • A₂) = z • fockEmbedKron A₁ A₂ := by
  ext a b; simp [fockEmbedKron_apply]; ring

lemma fockEmbedKron_sum_right {N₁ N₂ : ℕ} {ι : Type*} (s : Finset ι)
    (A₁ : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ)
    (f : ι → Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ) :
    fockEmbedKron A₁ (∑ i ∈ s, f i) = ∑ i ∈ s, fockEmbedKron A₁ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext a b; simp [fockEmbedKron_apply]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, fockEmbedKron_add_right, ih]

lemma subFermionParityVal_sq {N : ℕ} (S : Finset (Fin N)) (cfg : Fin N → Bool) :
    subFermionParityVal S cfg * subFermionParityVal S cfg = 1 := by
  unfold subFermionParityVal
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma star_subFermionParityVal {N : ℕ} (S : Finset (Fin N)) (cfg : Fin N → Bool) :
    star (subFermionParityVal S cfg) = subFermionParityVal S cfg := by
  unfold subFermionParityVal
  simp

lemma subFermionParityMat_isHermitian {N : ℕ} (S : Finset (Fin N)) :
    (subFermionParityMat S).IsHermitian := by
  ext a b
  simp only [subFermionParityMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hab : b = a
  · subst hab; simp [star_subFermionParityVal]
  · simp [hab, Ne.symm hab]

lemma subFermionParityMat_sq {N : ℕ} (S : Finset (Fin N)) :
    subFermionParityMat S * subFermionParityMat S = 1 := by
  unfold subFermionParityMat
  rw [Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab; simp [subFermionParityVal_sq]
  · simp [hab]

lemma fermionParityMat_isHermitian (N : ℕ) : (fermionParityMat N).IsHermitian :=
  subFermionParityMat_isHermitian Finset.univ

lemma fermionParityMat_sq (N : ℕ) : fermionParityMat N * fermionParityMat N = 1 :=
  subFermionParityMat_sq Finset.univ

lemma fermionParityMat_split (N₁ N₂ : ℕ) :
    fermionParityMat (N₁ + N₂) =
      fockEmbedKron (fermionParityMat N₁) (fermionParityMat N₂) := by
  ext a b
  simp only [fermionParityMat, subFermionParityMat, fockEmbedKron_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, subFermionParityVal]
    rw [← pow_add]
    congr 1
    let e : Fin N₁ ⊕ Fin N₂ ≃ Fin (N₁ + N₂) := finSumFinEquiv
    have hcard :
        (Finset.univ.filter (fun p : Fin (N₁ + N₂) => a p = true)).card =
        (Finset.univ.filter (fun i : Fin N₁ => (fockSplitEquiv N₁ N₂ a).1 i = true)).card +
        (Finset.univ.filter (fun j : Fin N₂ => (fockSplitEquiv N₁ N₂ a).2 j = true)).card := by
      have h1 : (Finset.univ.filter (fun p : Fin (N₁ + N₂) => a p = true)).card =
          (Finset.univ.filter (fun x : Fin N₁ ⊕ Fin N₂ => a (e x) = true)).card := by
        refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          simpa using hp
        · intro p₁ _ p₂ _ h; exact e.symm.injective h
        · intro x hx
          refine ⟨e x, ?_, e.symm_apply_apply x⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx
      rw [h1]
      have hdisj : Disjoint
          ((Finset.univ.filter (fun i : Fin N₁ => a (e (Sum.inl i)) = true)).map
            ⟨Sum.inl, Sum.inl_injective⟩)
          ((Finset.univ.filter (fun j : Fin N₂ => a (e (Sum.inr j)) = true)).map
            ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk] at hx₁ hx₂
        obtain ⟨i, _, rfl⟩ := hx₁
        obtain ⟨j, _, h⟩ := hx₂
        cases h
      have hunion :
          Finset.univ.filter (fun x : Fin N₁ ⊕ Fin N₂ => a (e x) = true) =
          (Finset.univ.filter (fun i : Fin N₁ => a (e (Sum.inl i)) = true)).map
            ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ.filter (fun j : Fin N₂ => a (e (Sum.inr j)) = true)).map
            ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x
        cases x with
        | inl i => simp
        | inr j => simp
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      rfl
    exact hcard
  · have hne : fockSplitEquiv N₁ N₂ a ≠ fockSplitEquiv N₁ N₂ b :=
      fun h => hab ((fockSplitEquiv N₁ N₂).injective h)
    by_cases h1 : (fockSplitEquiv N₁ N₂ a).1 = (fockSplitEquiv N₁ N₂ b).1
    · have h2 : (fockSplitEquiv N₁ N₂ a).2 ≠ (fockSplitEquiv N₁ N₂ b).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      simp [hab, h1, h2]
    · simp [hab, h1]

lemma impFermionParity_eq_fockImpLift (c n : ℕ) :
    impFermionParity c n = fockImpLift c n (fermionParityMat (fermImpModes c)) := by
  ext a b
  simp only [impFermionParity, subFermionParityMat, fockImpLift, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, Matrix.kroneckerMap_apply,
    fermionParityMat, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mul_one, subFermionParityVal]
    congr 1
    refine Finset.card_bij (fun p hp => ⟨p.1, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [fermImpModeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2
    · intro p₁ _ p₂ _ h
      exact Fin.ext (by simpa [Fin.ext_iff] using h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.1, by unfold fermTotModes fermImpModes at *; omega⟩, ?_, Fin.ext rfl⟩
      simp only [fermImpModeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i.2, hi⟩
  · have hne : fockImpBathEquiv c n a ≠ fockImpBathEquiv c n b :=
      fun h => hab ((fockImpBathEquiv c n).injective h)
    by_cases h1 : (fockImpBathEquiv c n a).1 = (fockImpBathEquiv c n b).1
    · have h2 : (fockImpBathEquiv c n a).2 ≠ (fockImpBathEquiv c n b).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      simp [hab, h1, h2]
    · simp [hab, h1]

/-- Anticommutation of `jwAnnihilate p` with `subFermionParityMat S` when `p ∈ S`. -/
lemma subFermionParityMat_mul_jwAnnihilate_mem {N : ℕ} (S : Finset (Fin N))
    {p : Fin N} (hp : p ∈ S) :
    subFermionParityMat S * jwAnnihilate p = -(jwAnnihilate p * subFermionParityMat S) := by
  ext a b
  simp only [subFermionParityMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    jwAnnihilate, Matrix.of_apply]
  by_cases hc : b p = true ∧ a = Function.update b p false
  · obtain ⟨hbp, rfl⟩ := hc
    simp only [hbp, true_and, ↓reduceIte]
    have hfilt : S.filter (fun q : Fin N => Function.update b p false q = true) =
        (S.filter (fun q : Fin N => b q = true)).erase p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]
    have hmem : p ∈ S.filter (fun q : Fin N => b q = true) :=
      Finset.mem_filter.mpr ⟨hp, hbp⟩
    have hcard : (S.filter (fun q : Fin N => b q = true)).card =
        (S.filter (fun q : Fin N => Function.update b p false q = true)).card + 1 := by
      rw [hfilt, Finset.card_erase_add_one hmem]
    have hval : subFermionParityVal S b = -subFermionParityVal S (Function.update b p false) := by
      unfold subFermionParityVal
      rw [hcard, pow_succ]
      ring
    rw [hval]; ring
  · simp [hc]

/-- Commutation of `jwAnnihilate p` with `subFermionParityMat S` when `p ∉ S`. -/
lemma subFermionParityMat_mul_jwAnnihilate_notMem {N : ℕ} (S : Finset (Fin N))
    {p : Fin N} (hp : p ∉ S) :
    subFermionParityMat S * jwAnnihilate p = jwAnnihilate p * subFermionParityMat S := by
  ext a b
  simp only [subFermionParityMat, Matrix.diagonal_mul, Matrix.mul_diagonal,
    jwAnnihilate, Matrix.of_apply]
  by_cases hc : b p = true ∧ a = Function.update b p false
  · obtain ⟨hbp, rfl⟩ := hc
    simp only [hbp, true_and, ↓reduceIte]
    have hfilt : S.filter (fun q : Fin N => Function.update b p false q = true) =
        S.filter (fun q : Fin N => b q = true) := by
      refine Finset.filter_congr fun q hq => ?_
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      simp [Function.update_of_ne hqp]
    have hval : subFermionParityVal S (Function.update b p false) = subFermionParityVal S b := by
      unfold subFermionParityVal; rw [hfilt]
    rw [hval]; ring
  · simp [hc]

lemma subFermionParityMat_mul_jwCreate_mem {N : ℕ} (S : Finset (Fin N))
    {p : Fin N} (hp : p ∈ S) :
    subFermionParityMat S * (jwAnnihilate p)ᴴ = -((jwAnnihilate p)ᴴ * subFermionParityMat S) := by
  have h := congrArg Matrix.conjTranspose (subFermionParityMat_mul_jwAnnihilate_mem S hp)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
    (subFermionParityMat_isHermitian S).eq] at h
  calc subFermionParityMat S * (jwAnnihilate p)ᴴ
      = -(-(subFermionParityMat S * (jwAnnihilate p)ᴴ)) := (neg_neg _).symm
    _ = -((jwAnnihilate p)ᴴ * subFermionParityMat S) := by rw [← h]

lemma subFermionParityMat_mul_jwCreate_notMem {N : ℕ} (S : Finset (Fin N))
    {p : Fin N} (hp : p ∉ S) :
    subFermionParityMat S * (jwAnnihilate p)ᴴ = (jwAnnihilate p)ᴴ * subFermionParityMat S := by
  have h := congrArg Matrix.conjTranspose (subFermionParityMat_mul_jwAnnihilate_notMem S hp)
  simp only [Matrix.conjTranspose_mul, (subFermionParityMat_isHermitian S).eq] at h
  exact h.symm

lemma subFermionParityMat_mul_jwGamma1_mem {N : ℕ} (S : Finset (Fin N))
    {p : Fin N} (hp : p ∈ S) :
    subFermionParityMat S * jwGamma1 p = -(jwGamma1 p * subFermionParityMat S) := by
  unfold jwGamma1
  rw [Matrix.mul_add, Matrix.add_mul,
    subFermionParityMat_mul_jwAnnihilate_mem S hp,
    subFermionParityMat_mul_jwCreate_mem S hp, neg_add]

lemma subFermionParityMat_mul_jwGamma2_mem {N : ℕ} (S : Finset (Fin N))
    {p : Fin N} (hp : p ∈ S) :
    subFermionParityMat S * jwGamma2 p = -(jwGamma2 p * subFermionParityMat S) := by
  unfold jwGamma2
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    subFermionParityMat_mul_jwCreate_mem S hp,
    subFermionParityMat_mul_jwAnnihilate_mem S hp]
  rw [← smul_neg]; congr 1; abel

lemma subFermionParityMat_comm_jwNum {N : ℕ} (S : Finset (Fin N)) (p : Fin N) :
    subFermionParityMat S * jwNum p = jwNum p * subFermionParityMat S := by
  rw [jwNum_eq_diagonal p]
  unfold subFermionParityMat
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext cfg; ring

lemma subFermionParityMat_comm_jwHop_mem {N : ℕ} (S : Finset (Fin N))
    {p q : Fin N} (hp : p ∈ S) (hq : q ∈ S) :
    subFermionParityMat S * jwHop p q = jwHop p q * subFermionParityMat S := by
  unfold jwHop
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · calc subFermionParityMat S * ((jwAnnihilate p)ᴴ * jwAnnihilate q)
        = (subFermionParityMat S * (jwAnnihilate p)ᴴ) * jwAnnihilate q := (Matrix.mul_assoc _ _ _).symm
      _ = -((jwAnnihilate p)ᴴ * (subFermionParityMat S * jwAnnihilate q)) := by
          rw [subFermionParityMat_mul_jwCreate_mem S hp]; simp [Matrix.mul_assoc]
      _ = ((jwAnnihilate p)ᴴ * jwAnnihilate q) * subFermionParityMat S := by
          rw [subFermionParityMat_mul_jwAnnihilate_mem S hq]; simp [Matrix.mul_assoc]
  · calc subFermionParityMat S * ((jwAnnihilate q)ᴴ * jwAnnihilate p)
        = (subFermionParityMat S * (jwAnnihilate q)ᴴ) * jwAnnihilate p := (Matrix.mul_assoc _ _ _).symm
      _ = -((jwAnnihilate q)ᴴ * (subFermionParityMat S * jwAnnihilate p)) := by
          rw [subFermionParityMat_mul_jwCreate_mem S hq]; simp [Matrix.mul_assoc]
      _ = ((jwAnnihilate q)ᴴ * jwAnnihilate p) * subFermionParityMat S := by
          rw [subFermionParityMat_mul_jwAnnihilate_mem S hp]; simp [Matrix.mul_assoc]

/-! ### Part 3: Exact Jordan–Wigner Factorization under `fockSplitEquiv` -/

/-- Shifting a mode right by `N₁` factors `jwAnnihilate` exactly as `P_{N₁} ⊗ jwAnnihilate p`. -/
theorem jwAnnihilate_shiftRight_eq_fockEmbedKron (N₁ N₂ : ℕ) (p : Fin N₂) :
    jwAnnihilate (fockShiftRight N₁ N₂ p) =
      fockEmbedKron (fermionParityMat N₁) (jwAnnihilate p) := by
  ext a b
  simp only [jwAnnihilate, Matrix.of_apply, fockEmbedKron_apply, fermionParityMat,
    subFermionParityMat, Matrix.diagonal_apply]
  have hcond :
      (b (fockShiftRight N₁ N₂ p) = true ∧ a = Function.update b (fockShiftRight N₁ N₂ p) false) ↔
      ((fockSplitEquiv N₁ N₂ a).1 = (fockSplitEquiv N₁ N₂ b).1 ∧
       (fockSplitEquiv N₁ N₂ b).2 p = true ∧
       (fockSplitEquiv N₁ N₂ a).2 = Function.update (fockSplitEquiv N₁ N₂ b).2 p false) := by
    constructor
    · rintro ⟨hbp, rfl⟩
      refine ⟨?_, hbp, ?_⟩
      · funext i
        have hne : (⟨i.1, by omega⟩ : Fin (N₁ + N₂)) ≠ fockShiftRight N₁ N₂ p := by
          intro h; have := congrArg Fin.val h; simp [fockShiftRight] at this; omega
        exact Function.update_of_ne hne false b
      · funext j
        by_cases hjp : j = p
        · subst hjp; simp [fockSplitEquiv, fockShiftRight]
        · have hne : (⟨N₁ + j.1, by omega⟩ : Fin (N₁ + N₂)) ≠ fockShiftRight N₁ N₂ p := by
            intro h; apply hjp; exact Fin.ext (by have := congrArg Fin.val h; simp [fockShiftRight] at this; omega)
          simpa [fockSplitEquiv, Function.update_of_ne hjp] using Function.update_of_ne hne false b
    · rintro ⟨h1, hbp, h2⟩
      refine ⟨hbp, ?_⟩
      funext k
      by_cases hk : k.1 < N₁
      · have hne : k ≠ fockShiftRight N₁ N₂ p := by
          intro h; have := congrArg Fin.val h; simp [fockShiftRight] at this; omega
        rw [Function.update_of_ne hne]
        exact congrFun h1 ⟨k.1, hk⟩
      · let j : Fin N₂ := ⟨k.1 - N₁, by omega⟩
        have hkj : (⟨N₁ + j.1, by omega⟩ : Fin (N₁ + N₂)) = k := Fin.ext (by dsimp [j]; omega)
        have h2j := congrFun h2 j
        by_cases hjp : j = p
        · have hkeq : k = fockShiftRight N₁ N₂ p := by
            apply Fin.ext
            have hv : j.1 = p.1 := congrArg Fin.val hjp
            dsimp only [j, fockShiftRight] at hv ⊢
            omega
          subst hkeq
          have h2p : a (fockShiftRight N₁ N₂ p) = false := by
            simpa [fockSplitEquiv, fockShiftRight, hjp] using h2j
          simpa using h2p
        · have hne : k ≠ fockShiftRight N₁ N₂ p := by
            intro h; apply hjp; exact Fin.ext (by have := congrArg Fin.val h; dsimp [j, fockShiftRight] at *; omega)
          rw [Function.update_of_ne hne]
          simpa [fockSplitEquiv, hkj, Function.update_of_ne hjp] using h2j
  by_cases hc : b (fockShiftRight N₁ N₂ p) = true ∧ a = Function.update b (fockShiftRight N₁ N₂ p) false
  · obtain ⟨h1, hbp, h2⟩ := hcond.mp hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hbp, h2⟩)]
    unfold jwSign subFermionParityVal
    rw [← pow_add]
    congr 1
    let e₁ : Fin N₁ ↪ Fin (N₁ + N₂) :=
      ⟨fun i : Fin N₁ => (⟨i.1, by omega⟩ : Fin (N₁ + N₂)),
       fun i₁ i₂ h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
    let e₂ : Fin N₂ ↪ Fin (N₁ + N₂) :=
      ⟨fun j : Fin N₂ => fockShiftRight N₁ N₂ j,
       fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; simp [fockShiftRight] at this; omega)⟩
    let S₁ := (Finset.univ.filter (fun i : Fin N₁ => (fockSplitEquiv N₁ N₂ a).1 i = true)).map e₁
    let S₂ := (Finset.univ.filter (fun j : Fin N₂ => j < p ∧ (fockSplitEquiv N₁ N₂ b).2 j = true)).map e₂
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [S₁, S₂, Finset.mem_map, Finset.mem_filter] at hx₁ hx₂
      obtain ⟨i, _, rfl⟩ := hx₁
      obtain ⟨j, _, h⟩ := hx₂
      have hval : (e₂ j).1 = (e₁ i).1 := congrArg Fin.val h
      change N₁ + j.1 = i.1 at hval
      omega
    have hunion :
        Finset.univ.filter (fun q : Fin (N₁ + N₂) => q < fockShiftRight N₁ N₂ p ∧ b q = true) =
        S₁ ∪ S₂ := by
      ext q
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hqlt, hbq⟩
        by_cases hq : q.1 < N₁
        · left
          refine ⟨⟨q.1, hq⟩, ?_, Fin.ext rfl⟩
          rw [h1]; exact hbq
        · right
          refine ⟨⟨q.1 - N₁, by omega⟩, ⟨?_, ?_⟩, Fin.ext (by change N₁ + (q.1 - N₁) = q.1; omega)⟩
          · change q.1 - N₁ < p.1
            have : q.1 < N₁ + p.1 := hqlt
            omega
          · change b ⟨N₁ + (q.1 - N₁), by omega⟩ = true
            have hqeq : (⟨N₁ + (q.1 - N₁), by omega⟩ : Fin (N₁ + N₂)) = q := Fin.ext (by dsimp only; omega)
            rw [hqeq]; exact hbq
      · rintro (⟨i, hi, rfl⟩ | ⟨j, ⟨hjlt, hbj⟩, rfl⟩)
        · refine ⟨?_, ?_⟩
          · change i.1 < N₁ + p.1; omega
          · rw [h1] at hi; exact hi
        · refine ⟨?_, hbj⟩
          change N₁ + j.1 < N₁ + p.1
          have : j.1 < p.1 := hjlt
          omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  · simp only [hc, ↓reduceIte]
    have hnot := mt hcond.mpr hc
    by_cases h1 : (fockSplitEquiv N₁ N₂ a).1 = (fockSplitEquiv N₁ N₂ b).1
    · have h2 : ¬((fockSplitEquiv N₁ N₂ b).2 p = true ∧
          (fockSplitEquiv N₁ N₂ a).2 = Function.update (fockSplitEquiv N₁ N₂ b).2 p false) :=
        fun h2 => hnot ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- Shifting a mode left into the first `N₁` modes factors `jwAnnihilate` as `jwAnnihilate p ⊗ 1`. -/
theorem jwAnnihilate_shiftLeft_eq_fockEmbedKron (N₁ N₂ : ℕ) (p : Fin N₁) :
    jwAnnihilate (fockShiftLeft N₁ N₂ p) =
      fockEmbedKron (jwAnnihilate p) (1 : Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ) := by
  ext a b
  simp only [jwAnnihilate, Matrix.of_apply, fockEmbedKron_apply, Matrix.one_apply]
  have hcond :
      (b (fockShiftLeft N₁ N₂ p) = true ∧ a = Function.update b (fockShiftLeft N₁ N₂ p) false) ↔
      (((fockSplitEquiv N₁ N₂ b).1 p = true ∧
        (fockSplitEquiv N₁ N₂ a).1 = Function.update (fockSplitEquiv N₁ N₂ b).1 p false) ∧
       (fockSplitEquiv N₁ N₂ a).2 = (fockSplitEquiv N₁ N₂ b).2) := by
    constructor
    · rintro ⟨hbp, rfl⟩
      refine ⟨⟨hbp, ?_⟩, ?_⟩
      · funext i
        by_cases hip : i = p
        · subst hip; simp [fockSplitEquiv, fockShiftLeft]
        · have hne : (⟨i.1, by omega⟩ : Fin (N₁ + N₂)) ≠ fockShiftLeft N₁ N₂ p := by
            intro h; apply hip; exact Fin.ext (by have := congrArg Fin.val h; simp [fockShiftLeft] at this; omega)
          simpa [fockSplitEquiv, Function.update_of_ne hip] using Function.update_of_ne hne false b
      · funext j
        have hne : (⟨N₁ + j.1, by omega⟩ : Fin (N₁ + N₂)) ≠ fockShiftLeft N₁ N₂ p := by
          intro h; have := congrArg Fin.val h; simp [fockShiftLeft] at this; omega
        exact Function.update_of_ne hne false b
    · rintro ⟨⟨hbp, h1⟩, h2⟩
      refine ⟨hbp, ?_⟩
      funext k
      by_cases hk : k.1 < N₁
      · let i : Fin N₁ := ⟨k.1, hk⟩
        have h1i := congrFun h1 i
        by_cases hip : i = p
        · have hkeq : k = fockShiftLeft N₁ N₂ p := Fin.ext (by have := congrArg Fin.val hip; simpa [i, fockShiftLeft] using this)
          subst hkeq
          have h1p : a (fockShiftLeft N₁ N₂ p) = false := by
            simpa [fockSplitEquiv, fockShiftLeft, hip] using h1i
          simpa using h1p
        · have hne : k ≠ fockShiftLeft N₁ N₂ p := by
            intro h; apply hip; exact Fin.ext (by have := congrArg Fin.val h; dsimp [i, fockShiftLeft] at *; omega)
          rw [Function.update_of_ne hne]
          simpa [fockSplitEquiv, i, Function.update_of_ne hip] using h1i
      · have hne : k ≠ fockShiftLeft N₁ N₂ p := by
          intro h; have := congrArg Fin.val h; simp [fockShiftLeft] at this; omega
        rw [Function.update_of_ne hne]
        have h2j := congrFun h2 ⟨k.1 - N₁, by omega⟩
        have hkj : (⟨N₁ + (k.1 - N₁), by omega⟩ : Fin (N₁ + N₂)) = k := Fin.ext (by dsimp only; omega)
        simpa [fockSplitEquiv, hkj] using h2j
  by_cases hc : b (fockShiftLeft N₁ N₂ p) = true ∧ a = Function.update b (fockShiftLeft N₁ N₂ p) false
  · obtain ⟨⟨hbp, h1⟩, h2⟩ := hcond.mp hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true ⟨hbp, h1⟩),
      ite_eq_left_of_eq_true _ _ (eq_true h2), mul_one]
    unfold jwSign
    congr 1
    refine Finset.card_bij (fun q hq => ⟨q.1, by
        have hlt : q.1 < p.1 := (Finset.mem_filter.mp hq).2.1
        omega⟩) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨hq.1, hq.2⟩
    · intro q₁ _ q₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨fockShiftLeft N₁ N₂ i, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi.1, hi.2⟩
  · simp only [hc, ↓reduceIte]
    have hnot := mt hcond.mpr hc
    by_cases h2 : (fockSplitEquiv N₁ N₂ a).2 = (fockSplitEquiv N₁ N₂ b).2
    · have h1 : ¬((fockSplitEquiv N₁ N₂ b).1 p = true ∧
          (fockSplitEquiv N₁ N₂ a).1 = Function.update (fockSplitEquiv N₁ N₂ b).1 p false) :=
        fun h1 => hnot ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h2]

theorem jwNum_shiftRight_eq_fockEmbedKron (N₁ N₂ : ℕ) (p : Fin N₂) :
    jwNum (fockShiftRight N₁ N₂ p) =
      fockEmbedKron (1 : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ) (jwNum p) := by
  unfold jwNum
  rw [jwAnnihilate_shiftRight_eq_fockEmbedKron, fockEmbedKron_conjTranspose, fockEmbedKron_mul,
    (fermionParityMat_isHermitian N₁).eq, fermionParityMat_sq]

theorem jwHop_shiftRight_eq_fockEmbedKron (N₁ N₂ : ℕ) (p q : Fin N₂) :
    jwHop (fockShiftRight N₁ N₂ p) (fockShiftRight N₁ N₂ q) =
      fockEmbedKron (1 : Matrix (Fin N₁ → Bool) (Fin N₁ → Bool) ℂ) (jwHop p q) := by
  unfold jwHop
  rw [jwAnnihilate_shiftRight_eq_fockEmbedKron, jwAnnihilate_shiftRight_eq_fockEmbedKron,
    fockEmbedKron_conjTranspose, fockEmbedKron_conjTranspose,
    fockEmbedKron_mul, fockEmbedKron_mul,
    (fermionParityMat_isHermitian N₁).eq, fermionParityMat_sq, ← fockEmbedKron_add_right]

/-- Any bilinear product on `Fin N₁` (such as `jwNum` or `jwGamma_a * jwGamma_b`) lifted via
    `fockShiftLeft` acts trivially on the right `N₂` modes. -/
lemma jwNum_shiftLeft_eq_fockEmbedKron (N₁ N₂ : ℕ) (p : Fin N₁) :
    jwNum (fockShiftLeft N₁ N₂ p) =
      fockEmbedKron (jwNum p) (1 : Matrix (Fin N₂ → Bool) (Fin N₂ → Bool) ℂ) := by
  unfold jwNum
  rw [jwAnnihilate_shiftLeft_eq_fockEmbedKron, fockEmbedKron_conjTranspose, fockEmbedKron_mul,
    Matrix.conjTranspose_one, Matrix.one_mul]

/-- Genuine strictly quadratic bath Hamiltonian on the full `fermTotModes c n` Fock space. -/
def H_bath_ferm (c n : ℕ) (Δω : ℝ) :
    Matrix (Fin (fermTotModes c n) → Bool) (Fin (fermTotModes c n) → Bool) ℂ :=
  ∑ j : Fin n, ∑ s : Fin 2,
    (((j.1 + 1 : ℕ) : ℝ) * Δω : ℂ) • jwNum (fermBathMode c n j s)

/-- Genuine strictly quadratic bus-to-bath hybridization on the full `fermTotModes c n` Fock space. -/
def H_hyb_ferm (c n : ℕ) (V : ℝ) :
    Matrix (Fin (fermTotModes c n) → Bool) (Fin (fermTotModes c n) → Bool) ℂ :=
  ∑ α : Fin 2, ∑ j : Fin n, ∑ s : Fin 2,
    (V : ℂ) • jwHop (fermBusMode c n α s) (fermBathMode c n j s)

theorem H_bath_ferm_eq_fockEmbedKron (c n : ℕ) (Δω : ℝ) :
    H_bath_ferm c n Δω =
      fockEmbedKron (1 : Matrix (Fin (2 * (c + 1)) → Bool) (Fin (2 * (c + 1)) → Bool) ℂ)
        (H_bath n Δω) := by
  unfold H_bath_ferm H_bath
  rw [fockEmbedKron_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fockEmbedKron_sum_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fockEmbedKron_smul_right]
  congr 1
  exact jwNum_shiftRight_eq_fockEmbedKron (2 * (c + 1)) (4 + 2 * n) (bathMode n j s)

theorem H_hyb_ferm_eq_fockEmbedKron (c n : ℕ) (V : ℝ) :
    H_hyb_ferm c n V =
      fockEmbedKron (1 : Matrix (Fin (2 * (c + 1)) → Bool) (Fin (2 * (c + 1)) → Bool) ℂ)
        (H_hyb n V) := by
  unfold H_hyb_ferm H_hyb
  rw [fockEmbedKron_sum_right]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [fockEmbedKron_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fockEmbedKron_sum_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fockEmbedKron_smul_right]
  congr 1
  exact jwHop_shiftRight_eq_fockEmbedKron (2 * (c + 1)) (4 + 2 * n) (busMode n α s) (bathMode n j s)

lemma H_bath_ferm_isHermitian (c n : ℕ) (Δω : ℝ) : (H_bath_ferm c n Δω).IsHermitian := by
  rw [H_bath_ferm_eq_fockEmbedKron]
  show (fockEmbedKron _ _ )ᴴ = _
  rw [fockEmbedKron_conjTranspose, Matrix.conjTranspose_one, (H_bath_isHermitian n Δω).eq]

lemma H_hyb_ferm_isHermitian (c n : ℕ) (V : ℝ) : (H_hyb_ferm c n V).IsHermitian := by
  rw [H_hyb_ferm_eq_fockEmbedKron]
  show (fockEmbedKron _ _)ᴴ = _
  rw [fockEmbedKron_conjTranspose, Matrix.conjTranspose_one, (H_hyb_isHermitian n V).eq]

lemma H_bath_ferm_comm_parity (c n : ℕ) (Δω : ℝ) :
    fermionParityMat (fermTotModes c n) * H_bath_ferm c n Δω =
      H_bath_ferm c n Δω * fermionParityMat (fermTotModes c n) := by
  unfold H_bath_ferm fermionParityMat
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  rw [subFermionParityMat_comm_jwNum]

lemma H_hyb_ferm_comm_parity (c n : ℕ) (V : ℝ) :
    fermionParityMat (fermTotModes c n) * H_hyb_ferm c n V =
      H_hyb_ferm c n V * fermionParityMat (fermTotModes c n) := by
  unfold H_hyb_ferm fermionParityMat
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  rw [subFermionParityMat_comm_jwHop_mem _ (Finset.mem_univ _) (Finset.mem_univ _)]

/-- **Physical bath-commutation theorem**: every strictly impurity-local, impurity-parity-even
    operator commutes with EVERY bath fermionic annihilation and creation operator. -/
theorem isImpurityLocal_even_comm_bathAnnihilate (c n : ℕ)
    (O : Matrix (Fin (fermTotModes c n) → Bool) (Fin (fermTotModes c n) → Bool) ℂ)
    (hloc : isImpurityLocal c n O)
    (heven : impFermionParity c n * O = O * impFermionParity c n)
    (j : Fin n) (s : Fin 2) :
    O * jwAnnihilate (fermBathMode c n j s) = jwAnnihilate (fermBathMode c n j s) * O ∧
    O * (jwAnnihilate (fermBathMode c n j s))ᴴ = (jwAnnihilate (fermBathMode c n j s))ᴴ * O := by
  obtain ⟨O_imp, rfl⟩ := hloc
  -- Rewrite via `fockImpBathEquiv`: `fockImpLift c n O_imp` is `O_imp ⊗ 1` and
  -- `jwAnnihilate (fermBathMode c n j s)` is `fermionParityMat (fermImpModes c) ⊗ jwAnnihilate ⟨2*j + s⟩`.
  have hO_even : fermionParityMat (fermImpModes c) * O_imp = O_imp * fermionParityMat (fermImpModes c) := by
    rw [impFermionParity_eq_fockImpLift] at heven
    unfold fockImpLift at heven
    rw [matrix_reindex_mul, matrix_reindex_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul] at heven
    ext a b
    have hpt := congrFun (congrFun heven ((fockImpBathEquiv c n).symm (a, fun _ => false)))
      ((fockImpBathEquiv c n).symm (b, fun _ => false))
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte,
      mul_one] at hpt
    exact hpt
  let p_bath : Fin (2 * n) := ⟨2 * j.1 + s.1, by omega⟩
  have hbath_eq :
      jwAnnihilate (fermBathMode c n j s) =
        Matrix.reindex (fockImpBathEquiv c n).symm (fockImpBathEquiv c n).symm
          (Matrix.kroneckerMap (· * ·) (fermionParityMat (fermImpModes c)) (jwAnnihilate p_bath)) := by
    ext a b
    have hsplit_eq : ∀ cfg : Fin (fermTotModes c n) → Bool,
        fockImpBathEquiv c n cfg =
          fockSplitEquiv (fermImpModes c) (2 * n)
            (cfg ∘ Fin.cast (fermTotModes_eq_imp_add_bath c n).symm) := by
      intro cfg; ext i <;> rfl
    have hshift :
        jwAnnihilate (fermBathMode c n j s) a b =
          jwAnnihilate (fockShiftRight (fermImpModes c) (2 * n) p_bath)
            (a ∘ Fin.cast (fermTotModes_eq_imp_add_bath c n).symm)
            (b ∘ Fin.cast (fermTotModes_eq_imp_add_bath c n).symm) := by
      unfold jwAnnihilate
      simp only [Matrix.of_apply, Function.comp_apply]
      have hidx : Fin.cast (fermTotModes_eq_imp_add_bath c n).symm
          (fockShiftRight (fermImpModes c) (2 * n) p_bath) = fermBathMode c n j s := by
        apply Fin.ext
        simp only [Fin.val_cast, fockShiftRight, p_bath, fermBathMode, fermImpModes, bathMode]
        omega
      have hb_eq : b (Fin.cast (fermTotModes_eq_imp_add_bath c n).symm
          (fockShiftRight (fermImpModes c) (2 * n) p_bath)) = b (fermBathMode c n j s) :=
        congrArg b hidx
      have hupd :
          (a = Function.update b (fermBathMode c n j s) false) ↔
          (a ∘ Fin.cast (fermTotModes_eq_imp_add_bath c n).symm =
            Function.update (b ∘ Fin.cast (fermTotModes_eq_imp_add_bath c n).symm)
              (fockShiftRight (fermImpModes c) (2 * n) p_bath) false) := by
        constructor
        · intro ha; funext k
          by_cases hk : k = fockShiftRight (fermImpModes c) (2 * n) p_bath
          · subst hk; simp [Function.comp_apply, hidx, ha]
          · have hk' : Fin.cast (fermTotModes_eq_imp_add_bath c n).symm k ≠ fermBathMode c n j s := by
              intro h; apply hk; apply Fin.ext
              have := congrArg Fin.val h
              simp only [Fin.val_cast, fermBathMode, bathMode, fockShiftRight, p_bath, fermImpModes] at this ⊢
              omega
            simp [Function.comp_apply, Function.update_of_ne hk, Function.update_of_ne hk', ha]
        · intro ha; funext k
          let k' : Fin (fermImpModes c + 2 * n) := Fin.cast (fermTotModes_eq_imp_add_bath c n) k
          have hkk : Fin.cast (fermTotModes_eq_imp_add_bath c n).symm k' = k := Fin.ext rfl
          have hpt := congrFun ha k'
          by_cases hk : k = fermBathMode c n j s
          · subst hk
            have hk' : k' = fockShiftRight (fermImpModes c) (2 * n) p_bath := by
              apply Fin.ext
              simp only [k', Fin.val_cast, fermBathMode, bathMode, fockShiftRight, p_bath, fermImpModes]
              omega
            simpa [Function.comp_apply, hkk, hk', hidx] using hpt
          · have hk' : k' ≠ fockShiftRight (fermImpModes c) (2 * n) p_bath := by
              intro h; apply hk; rw [← hkk, h, hidx]
            simpa [Function.comp_apply, hkk, Function.update_of_ne hk, Function.update_of_ne hk'] using hpt
      by_cases hc : b (fermBathMode c n j s) = true ∧ a = Function.update b (fermBathMode c n j s) false
      · have hc' : b (Fin.cast (fermTotModes_eq_imp_add_bath c n).symm
              (fockShiftRight (fermImpModes c) (2 * n) p_bath)) = true ∧
            a ∘ Fin.cast (fermTotModes_eq_imp_add_bath c n).symm =
              Function.update (b ∘ Fin.cast (fermTotModes_eq_imp_add_bath c n).symm)
                (fockShiftRight (fermImpModes c) (2 * n) p_bath) false :=
          ⟨by rw [hb_eq]; exact hc.1, hupd.mp hc.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc')]
        unfold jwSign
        congr 1
        refine Finset.card_bij (fun q _ => Fin.cast (fermTotModes_eq_imp_add_bath c n) q) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          refine ⟨?_, hq.2⟩
          change q.1 < fermImpModes c + p_bath.1
          have hqlt : q.1 < 2 * (c + 1) + (4 + 2 * j.1 + s.1) := hq.1
          simp only [fermImpModes, p_bath]; omega
        · intro q₁ _ q₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
        · intro q' hq'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
          refine ⟨Fin.cast (fermTotModes_eq_imp_add_bath c n).symm q', ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, hq'.2⟩
          change q'.1 < 2 * (c + 1) + (4 + 2 * j.1 + s.1)
          have hqlt : q'.1 < fermImpModes c + p_bath.1 := hq'.1
          simp only [fermImpModes, p_bath] at hqlt; omega
      · have hc' : ¬(b (Fin.cast (fermTotModes_eq_imp_add_bath c n).symm
              (fockShiftRight (fermImpModes c) (2 * n) p_bath)) = true ∧
            a ∘ Fin.cast (fermTotModes_eq_imp_add_bath c n).symm =
              Function.update (b ∘ Fin.cast (fermTotModes_eq_imp_add_bath c n).symm)
                (fockShiftRight (fermImpModes c) (2 * n) p_bath) false) :=
          fun h => hc ⟨by rw [← hb_eq]; exact h.1, hupd.mpr h.2⟩
        simp only [hc, hc', ↓reduceIte]
    rw [hshift, jwAnnihilate_shiftRight_eq_fockEmbedKron]
    simp only [fockEmbedKron_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.kroneckerMap_apply, hsplit_eq]
  have hcomm_ann : fockImpLift c n O_imp * jwAnnihilate (fermBathMode c n j s) =
      jwAnnihilate (fermBathMode c n j s) * fockImpLift c n O_imp := by
    rw [hbath_eq]
    unfold fockImpLift
    rw [matrix_reindex_mul, matrix_reindex_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hO_even]
  have hcomm_cr : fockImpLift c n O_imp * (jwAnnihilate (fermBathMode c n j s))ᴴ =
      (jwAnnihilate (fermBathMode c n j s))ᴴ * fockImpLift c n O_imp := by
    rw [hbath_eq]
    unfold fockImpLift
    have hconj :
        (Matrix.reindex (fockImpBathEquiv c n).symm (fockImpBathEquiv c n).symm
          (Matrix.kroneckerMap (· * ·) (fermionParityMat (fermImpModes c)) (jwAnnihilate p_bath)))ᴴ =
        Matrix.reindex (fockImpBathEquiv c n).symm (fockImpBathEquiv c n).symm
          (Matrix.kroneckerMap (· * ·) (fermionParityMat (fermImpModes c)) (jwAnnihilate p_bath)ᴴ) := by
      ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Matrix.kroneckerMap_apply, star_mul']
      have hp := congrFun (congrFun (fermionParityMat_isHermitian (fermImpModes c)).eq
        (fockImpBathEquiv c n a).1) (fockImpBathEquiv c n b).1
      simp only [Matrix.conjTranspose_apply] at hp
      rw [hp]
    rw [hconj, matrix_reindex_mul, matrix_reindex_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hO_even]
  exact ⟨hcomm_ann, hcomm_cr⟩

/-! ### Part 4: Pair Encoding of `Fin L × Fin 2` into the Even-Parity Subspace of `2(c + 1)` Modes -/

/-- Pair encoding of the ring clock `x : Fin L` and clean qubit `q : Fin 2` into
    `2 * (c + 1)` fermionic modes (`c + 1` spinful orbitals), mapping each bit
    `0 ↦ |00⟩`, `1 ↦ |11⟩`. -/
def pairEncode {L : ℕ} (c : ℕ) (x : Fin L) (q : Fin 2) : Fin (2 * (c + 1)) → Bool :=
  fun m => if m.1 / 2 < c then Nat.testBit x.1 (m.1 / 2) else decide (q.1 = 1)

/-- Injectivity of `pairEncode c` whenever `L ≤ 2 ^ c` (e.g., `c = Nat.clog 2 L`). -/
theorem pairEncode_injective {L c : ℕ} (hLc : L ≤ 2 ^ c) :
    Function.Injective (fun y : Fin L × Fin 2 => pairEncode c y.1 y.2) := by
  rintro ⟨x₁, q₁⟩ ⟨x₂, q₂⟩ h
  have hq : q₁ = q₂ := by
    have hpt := congrFun h ⟨2 * c, by omega⟩
    have hdiv : (2 * c) / 2 = c := by omega
    simp only [pairEncode, hdiv, lt_self_iff_false, ↓reduceIte] at hpt
    fin_cases q₁ <;> fin_cases q₂ <;> simp_all
  have hx : x₁ = x₂ := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < c
    · have hpt := congrFun h ⟨2 * k, by omega⟩
      have hdiv : (2 * k) / 2 = k := by omega
      simpa [pairEncode, hdiv, hk] using hpt
    · have hck : c ≤ k := le_of_not_gt hk
      have h2 : 2 ^ c ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hck
      have hx1 : x₁.1 < 2 ^ k := lt_of_lt_of_le x₁.2 (le_trans hLc h2)
      have hx2 : x₂.1 < 2 ^ k := lt_of_lt_of_le x₂.2 (le_trans hLc h2)
      rw [Nat.testBit_lt_two_pow hx1, Nat.testBit_lt_two_pow hx2]
  exact Prod.ext hx hq

/-- Every pair-encoded Fock configuration has strictly **even** fermion number. -/
theorem pairEncode_even_card {L c : ℕ} (x : Fin L) (q : Fin 2) :
    Even (Finset.univ.filter (fun m : Fin (2 * (c + 1)) => pairEncode c x q m = true)).card := by
  let f : Fin (c + 1) → Bool := fun p => if p.1 < c then Nat.testBit x.1 p.1 else decide (q.1 = 1)
  let e : Fin (c + 1) × Fin 2 ≃ Fin (2 * (c + 1)) :=
    { toFun := fun ps => ⟨2 * ps.1.1 + ps.2.1, by omega⟩
      invFun := fun m => (⟨m.1 / 2, by omega⟩, ⟨m.1 % 2, by omega⟩)
      left_inv := fun ⟨p, s⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun m => Fin.ext (by dsimp; omega) }
  have hcard :
      (Finset.univ.filter (fun m : Fin (2 * (c + 1)) => pairEncode c x q m = true)).card =
      ((Finset.univ.filter (fun p : Fin (c + 1) => f p = true)) ×ˢ (Finset.univ : Finset (Fin 2))).card := by
    refine Finset.card_bij (fun m _ => e.symm m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hm ⊢
      exact hm
    · intro m₁ _ m₂ _ h; exact e.symm.injective h
    · intro ps hps
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hps
      refine ⟨e ps, ?_, e.symm_apply_apply ps⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdiv : (e ps).1 / 2 = ps.1.1 := by dsimp [e]; omega
      simpa [pairEncode, hdiv, f] using hps
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact ⟨(Finset.univ.filter (fun p : Fin (c + 1) => f p = true)).card, by ring⟩

/-- Every pair-encoded Fock configuration has fermion parity eigenvalue `+1`. -/
theorem fermionParityVal_pairEncode {L c : ℕ} (x : Fin L) (q : Fin 2) :
    fermionParityVal (pairEncode c x q) = 1 := by
  unfold fermionParityVal subFermionParityVal
  exact (pairEncode_even_card x q).neg_one_pow

/-- Explicit isometric embedding matrix `V : Fin L × Fin 2 → (Fin (2 * (c + 1)) → Bool)`
    mapping `(x, q)` to the even-parity Fock basis state `|pairEncode c x q⟩`. -/
def pairEmbedMat (L c : ℕ) :
    Matrix (Fin (2 * (c + 1)) → Bool) (Fin L × Fin 2) ℂ :=
  Matrix.of fun cfg y => if cfg = pairEncode c y.1 y.2 then 1 else 0

/-- `pairEmbedMat L c` is an isometry (`Vᴴ * V = 1`) whenever `L ≤ 2 ^ c`. -/
theorem pairEmbedMat_isometry {L c : ℕ} (hLc : L ≤ 2 ^ c) :
    (pairEmbedMat L c)ᴴ * pairEmbedMat L c = 1 := by
  ext y₁ y₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (pairEncode c y₂.1 y₂.2)]
  · simp only [pairEmbedMat, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, mul_one]
    by_cases h : y₁ = y₂
    · subst h; simp
    · have hne : pairEncode c y₂.1 y₂.2 ≠ pairEncode c y₁.1 y₁.2 :=
        fun heq => h ((pairEncode_injective hLc heq).symm)
      simp [h, hne]
  · intro cfg _ hne
    simp [pairEmbedMat, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every column of `pairEmbedMat L c` is a `+1` eigenstate of `fermionParityMat (2 * (c + 1))`. -/
theorem fermionParityMat_mul_pairEmbedMat (L c : ℕ) :
    fermionParityMat (2 * (c + 1)) * pairEmbedMat L c = pairEmbedMat L c := by
  ext cfg y
  simp only [fermionParityMat, subFermionParityMat, Matrix.diagonal_mul, pairEmbedMat, Matrix.of_apply]
  by_cases h : cfg = pairEncode c y.1 y.2
  · subst h
    have hp : subFermionParityVal Finset.univ (pairEncode c y.1 y.2) = 1 :=
      fermionParityVal_pairEncode y.1 y.2
    simp [hp]
  · simp [h]

/-- Conjugating any operator `M` on `Fin L × Fin 2` by `pairEmbedMat L c` produces an operator
    supported strictly inside the even-parity sector (`P * (V M Vᴴ) = V M Vᴴ = (V M Vᴴ) * P`). -/
theorem pairEmbedMat_conj_even_sector (L c : ℕ)
    (M : Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℂ) :
    let P := fermionParityMat (2 * (c + 1))
    let V := pairEmbedMat L c
    P * (V * M * Vᴴ) = V * M * Vᴴ ∧ (V * M * Vᴴ) * P = V * M * Vᴴ := by
  intro P V
  have hPV : P * V = V := fermionParityMat_mul_pairEmbedMat L c
  have hVP : Vᴴ * P = Vᴴ := by
    have h := congrArg Matrix.conjTranspose hPV
    rw [Matrix.conjTranspose_mul] at h
    have hP : Pᴴ = P := (fermionParityMat_isHermitian (2 * (c + 1))).eq
    rwa [hP] at h
  constructor
  · calc P * (V * M * Vᴴ) = (P * V) * M * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * M * Vᴴ := by rw [hPV]
  · calc (V * M * Vᴴ) * P = V * M * (Vᴴ * P) := by simp only [Matrix.mul_assoc]
      _ = V * M * Vᴴ := by rw [hVP]

/-- Any operator `V * M * Vᴴ` vanishes identically on every odd-parity configuration. -/
theorem pairEmbedMat_conj_vanishes_odd (L c : ℕ)
    (M : Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℂ)
    (cfg₁ cfg₂ : Fin (2 * (c + 1)) → Bool)
    (hodd : fermionParityVal cfg₁ = -1 ∨ fermionParityVal cfg₂ = -1) :
    (pairEmbedMat L c * M * (pairEmbedMat L c)ᴴ) cfg₁ cfg₂ = 0 := by
  obtain ⟨hL, hR⟩ := pairEmbedMat_conj_even_sector L c M
  rcases hodd with h1 | h2
  · have hpt := congrFun (congrFun hL cfg₁) cfg₂
    simp only [fermionParityMat, subFermionParityMat, Matrix.diagonal_mul] at hpt
    change fermionParityVal cfg₁ * (pairEmbedMat L c * M * (pairEmbedMat L c)ᴴ) cfg₁ cfg₂ =
      (pairEmbedMat L c * M * (pairEmbedMat L c)ᴴ) cfg₁ cfg₂ at hpt
    rw [h1, neg_one_mul] at hpt
    have hadd : (2 : ℂ) * (pairEmbedMat L c * M * (pairEmbedMat L c)ᴴ) cfg₁ cfg₂ = 0 := by
      linear_combination -hpt
    exact (mul_eq_zero.mp hadd).resolve_left (by norm_num)
  · have hpt := congrFun (congrFun hR cfg₁) cfg₂
    simp only [fermionParityMat, subFermionParityMat, Matrix.mul_diagonal] at hpt
    change (pairEmbedMat L c * M * (pairEmbedMat L c)ᴴ) cfg₁ cfg₂ * fermionParityVal cfg₂ =
      (pairEmbedMat L c * M * (pairEmbedMat L c)ᴴ) cfg₁ cfg₂ at hpt
    rw [h2, mul_neg_one] at hpt
    have hadd : (2 : ℂ) * (pairEmbedMat L c * M * (pairEmbedMat L c)ᴴ) cfg₁ cfg₂ = 0 := by
      linear_combination -hpt
    exact (mul_eq_zero.mp hadd).resolve_left (by norm_num)

/-! ### Part 5: Full Fermionic Embedding Isometry, Operator Norms, and Exact Correlator Preservation -/

/-- Full basis-state encoding of `Fin L × (Fin 2 × (Fin (4 + 2n) → Bool))` into the
    pure fermionic Fock space `Fin (fermTotModes c n) → Bool`. -/
def fullFermEncode {L : ℕ} (c n : ℕ)
    (y : Fin L × (Fin 2 × (Fin (4 + 2 * n) → Bool))) : Fin (fermTotModes c n) → Bool :=
  (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n)).symm (pairEncode c y.1 y.2.1, y.2.2)

lemma fullFermEncode_injective {L c n : ℕ} (hLc : L ≤ 2 ^ c) :
    Function.Injective (fullFermEncode (L := L) c n) := by
  rintro ⟨x₁, q₁, bb₁⟩ ⟨x₂, q₂, bb₂⟩ h
  have hpair := (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n)).symm.injective h
  have h1 : pairEncode c x₁ q₁ = pairEncode c x₂ q₂ := congrArg Prod.fst hpair
  have h2 : bb₁ = bb₂ := congrArg Prod.snd hpair
  have hxq : (x₁, q₁) = (x₂, q₂) := pairEncode_injective hLc h1
  rcases Prod.mk.inj hxq with ⟨rfl, rfl⟩
  subst h2; rfl

/-- Full fermionic embedding isometry `W` from `Fin L × (Fin 2 × (Fin (4 + 2n) → Bool))`
    into `Fin (fermTotModes c n) → Bool` acting as `pairEmbedMat L c` on clock+clean
    and identity on the `4 + 2n` bus+bath modes. -/
def fermFullEmbed (L c n : ℕ) :
    Matrix (Fin (fermTotModes c n) → Bool) (Fin L × (Fin 2 × (Fin (4 + 2 * n) → Bool))) ℂ :=
  Matrix.of fun cfg y => if cfg = fullFermEncode c n y then 1 else 0

/-- `fermFullEmbed L c n` is an exact isometry (`Wᴴ * W = 1`) whenever `L ≤ 2 ^ c`. -/
theorem fermFullEmbed_isometry {L c n : ℕ} (hLc : L ≤ 2 ^ c) :
    (fermFullEmbed L c n)ᴴ * fermFullEmbed L c n = 1 := by
  ext y₁ y₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (fullFermEncode c n y₂)]
  · simp only [fermFullEmbed, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, mul_one]
    by_cases h : y₁ = y₂
    · subst h; simp
    · have hne : fullFermEncode c n y₂ ≠ fullFermEncode c n y₁ :=
        fun heq => h ((fullFermEncode_injective hLc heq).symm)
      simp [h, hne]
  · intro cfg _ hne; simp [fermFullEmbed, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conjugating any tensor product `A ⊗ (B ⊗ C)` by `fermFullEmbed L c n` yields
    `fockEmbedKron (V * (A ⊗ B) * Vᴴ) C`. -/
theorem fermFullEmbed_conj_kron (L c n : ℕ)
    (A : Matrix (Fin L) (Fin L) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ)
    (C : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ) :
    fermFullEmbed L c n *
      Matrix.kroneckerMap (· * ·) A (Matrix.kroneckerMap (· * ·) B C) *
      (fermFullEmbed L c n)ᴴ =
    fockEmbedKron
      (pairEmbedMat L c * Matrix.kroneckerMap (· * ·) A B * (pairEmbedMat L c)ᴴ) C := by
  ext cfg₁ cfg₂
  set p₁ := fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) cfg₁
  set p₂ := fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) cfg₂
  have hcfg_iff : ∀ (cfg : Fin (fermTotModes c n) → Bool)
      (y : Fin L × (Fin 2 × (Fin (4 + 2 * n) → Bool))),
      cfg = fullFermEncode c n y ↔
        (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) cfg).1 = pairEncode c y.1 y.2.1 ∧
        (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) cfg).2 = y.2.2 := by
    intro cfg y
    unfold fullFermEncode
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
  simp only [fockEmbedKron_apply, Matrix.mul_apply, fermFullEmbed, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.kroneckerMap_apply, pairEmbedMat]
  -- Collapse the `bb` sums on LHS to `p₁.2` and `p₂.2`
  have hLHS :
      ∑ y₂ : Fin L × (Fin 2 × (Fin (4 + 2 * n) → Bool)),
        (∑ y₁ : Fin L × (Fin 2 × (Fin (4 + 2 * n) → Bool)),
          (if cfg₁ = fullFermEncode c n y₁ then (1 : ℂ) else 0) *
            (A y₁.1 y₂.1 * (B y₁.2.1 y₂.2.1 * C y₁.2.2 y₂.2.2))) *
        star (if cfg₂ = fullFermEncode c n y₂ then (1 : ℂ) else 0) =
      (∑ x₂ : Fin L, ∑ q₂ : Fin 2,
        (∑ x₁ : Fin L, ∑ q₁ : Fin 2,
          (if p₁.1 = pairEncode c x₁ q₁ then (1 : ℂ) else 0) * (A x₁ x₂ * B q₁ q₂)) *
        star (if p₂.1 = pairEncode c x₂ q₂ then (1 : ℂ) else 0)) * C p₁.2 p₂.2 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_eq_single p₂.2]
    · have h2 : cfg₂ = fullFermEncode c n (x₂, q₂, p₂.2) ↔ p₂.1 = pairEncode c x₂ q₂ := by
        rw [hcfg_iff]; simp [p₂]
      simp only [h2]
      have hinner :
          ∑ x₁ : Fin L, ∑ q₁ : Fin 2, ∑ bb₁ : Fin (4 + 2 * n) → Bool,
            (if cfg₁ = fullFermEncode c n (x₁, q₁, bb₁) then (1 : ℂ) else 0) *
              (A x₁ x₂ * (B q₁ q₂ * C bb₁ p₂.2)) =
          (∑ x₁ : Fin L, ∑ q₁ : Fin 2,
            (if p₁.1 = pairEncode c x₁ q₁ then (1 : ℂ) else 0) * (A x₁ x₂ * B q₁ q₂)) *
            C p₁.2 p₂.2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_eq_single p₁.2]
        · have h1 : cfg₁ = fullFermEncode c n (x₁, q₁, p₁.2) ↔ p₁.1 = pairEncode c x₁ q₁ := by
            rw [hcfg_iff]; simp [p₁]
          simp only [h1]; ring
        · intro bb₁ _ hbb₁
          have hnot : cfg₁ ≠ fullFermEncode c n (x₁, q₁, bb₁) := by
            rw [ne_eq, hcfg_iff]; rintro ⟨_, h⟩; exact hbb₁ h.symm
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner]; ring
    · intro bb₂ _ hbb₂
      have hnot : cfg₂ ≠ fullFermEncode c n (x₂, q₂, bb₂) := by
        rw [ne_eq, hcfg_iff]; rintro ⟨_, h⟩; exact hbb₂ h.symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hLHS]
  simp only [Fintype.sum_prod_type, p₁, p₂]

/-- Intertwining identity `fockEmbedKron 1 C * W = W * (1 ⊗ (1 ⊗ C))` for every
    bus+bath operator `C`. -/
theorem fockEmbedKron_one_mul_fermFullEmbed (L c n : ℕ)
    (C : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ) :
    fockEmbedKron (1 : Matrix (Fin (2 * (c + 1)) → Bool) (Fin (2 * (c + 1)) → Bool) ℂ) C *
      fermFullEmbed L c n =
    fermFullEmbed L c n *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) C) := by
  ext cfg y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (fullFermEncode c n y)]
  · rw [Finset.sum_eq_single (y.1, y.2.1, (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) cfg).2)]
    · simp only [fockEmbedKron_apply, fermFullEmbed, Matrix.of_apply, Matrix.one_apply,
        Matrix.kroneckerMap_apply, ↓reduceIte, mul_one]
      have hfe : fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) (fullFermEncode c n y) =
          (pairEncode c y.1 y.2.1, y.2.2) :=
        (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n)).apply_symm_apply _
      have hcfg : cfg = fullFermEncode c n (y.1, y.2.1, (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) cfg).2) ↔
          (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) cfg).1 = pairEncode c y.1 y.2.1 := by
        unfold fullFermEncode
        rw [Equiv.eq_symm_apply, Prod.ext_iff]
        simp
      simp only [hfe, hcfg]
      split_ifs <;> simp
    · intro y' _ hy'
      simp only [fermFullEmbed, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h1 : y'.1 = y.1 ∧ y'.2.1 = y.2.1
      · have hne : cfg ≠ fullFermEncode c n y' := by
          intro heq
          apply hy'
          have hp := congrArg (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n)) heq
          unfold fullFermEncode at hp
          rw [Equiv.apply_symm_apply] at hp
          exact Prod.ext h1.1 (Prod.ext h1.2 (congrArg Prod.snd hp).symm)
        simp [hne]
      · by_cases hx : y'.1 = y.1
        · have hq : y'.2.1 ≠ y.2.1 := fun hq => h1 ⟨hx, hq⟩
          simp [hx, hq]
        · simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro cfg' _ hne
    simp [fermFullEmbed, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Rectangular adjoint identity `⟨Wᴴ u, v⟩ = ⟨u, W v⟩` on Euclidean space. -/
private lemma inner_toEuclideanLin_adj_rect {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℂ) (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    @inner ℂ _ _ (Matrix.toEuclideanLin Wᴴ u) v = @inner ℂ _ _ u (Matrix.toEuclideanLin W v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  change ∑ j : n, v.ofLp j * starRingEnd ℂ ((Wᴴ *ᵥ u.ofLp) j) =
    ∑ i : m, (W *ᵥ v.ofLp) i * starRingEnd ℂ (u.ofLp i)
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    Matrix.conjTranspose_apply, Complex.star_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Rectangular isometry preserves Euclidean vector norm. -/
private lemma norm_toEuclideanLin_isometry {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) (v : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin W v‖ = ‖v‖ := by
  have hsq : ‖Matrix.toEuclideanLin W v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : @inner ℂ _ _ (Matrix.toEuclideanLin W v) (Matrix.toEuclideanLin W v) =
        @inner ℂ _ _ v v := by
      rw [← inner_toEuclideanLin_adj_rect W (Matrix.toEuclideanLin W v) v]
      have h2 : Matrix.toEuclideanLin Wᴴ (Matrix.toEuclideanLin W v) = v := by
        ext i
        change (Wᴴ *ᵥ (W *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
      rw [h2]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (Matrix.toEuclideanLin W v), norm_nonneg v]

/-- Adjoint of an isometry is a contraction on Euclidean space (`‖Wᴴ u‖ ≤ ‖u‖`). -/
private lemma norm_toEuclideanLin_isometry_adj_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) (u : EuclideanSpace ℂ m) :
    ‖Matrix.toEuclideanLin Wᴴ u‖ ≤ ‖u‖ := by
  set v : EuclideanSpace ℂ n := Matrix.toEuclideanLin Wᴴ u
  have hadj : @inner ℂ _ _ v v = @inner ℂ _ _ u (Matrix.toEuclideanLin W v) :=
    inner_toEuclideanLin_adj_rect W u v
  have hsq : ‖v‖ ^ 2 ≤ ‖u‖ * ‖v‖ := by
    have h1 : (‖v‖ ^ 2 : ℝ) = ‖@inner ℂ _ _ v v‖ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [h1, hadj]
    calc ‖@inner ℂ _ _ u (Matrix.toEuclideanLin W v)‖
        ≤ ‖u‖ * ‖Matrix.toEuclideanLin W v‖ := norm_inner_le_norm u _
      _ = ‖u‖ * ‖v‖ := by rw [norm_toEuclideanLin_isometry W hW v]
  by_cases hv : ‖v‖ = 0
  · rw [hv]; exact norm_nonneg u
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    nlinarith

/-- Conjugation by any rectangular isometry `W` (`Wᴴ * W = 1`) preserves `L2` operator norm
    identically: `‖W * M * Wᴴ‖ = ‖M‖`. -/
theorem norm_isometry_conj_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) (M : Matrix n n ℂ) :
    ‖W * M * Wᴴ‖ = ‖M‖ := by
  have hle : ‖W * M * Wᴴ‖ ≤ ‖M‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun u => ?_
    change ‖Matrix.toEuclideanLin (W * M * Wᴴ) u‖ ≤ ‖M‖ * ‖u‖
    have hcomp : Matrix.toEuclideanLin (W * M * Wᴴ) u =
        Matrix.toEuclideanLin W (Matrix.toEuclideanLin M (Matrix.toEuclideanLin Wᴴ u)) := by
      ext i
      change ((W * M * Wᴴ) *ᵥ u.ofLp) i = (W *ᵥ (M *ᵥ (Wᴴ *ᵥ u.ofLp))) i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hcomp, norm_toEuclideanLin_isometry W hW]
    have hM : ‖Matrix.toEuclideanLin M (Matrix.toEuclideanLin Wᴴ u)‖ ≤
        ‖M‖ * ‖Matrix.toEuclideanLin Wᴴ u‖ := by
      simpa [Matrix.l2_opNorm_def] using
        ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin M).toContinuousLinearMap
          (Matrix.toEuclideanLin Wᴴ u)
    exact le_trans hM (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_isometry_adj_le W hW u) (norm_nonneg M))
  have hge : ‖M‖ ≤ ‖W * M * Wᴴ‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (W * M * Wᴴ)) fun v => ?_
    change ‖Matrix.toEuclideanLin M v‖ ≤ ‖W * M * Wᴴ‖ * ‖v‖
    have hcomp : Matrix.toEuclideanLin W (Matrix.toEuclideanLin M v) =
        Matrix.toEuclideanLin (W * M * Wᴴ) (Matrix.toEuclideanLin W v) := by
      ext i
      change (W *ᵥ (M *ᵥ v.ofLp)) i = ((W * M * Wᴴ) *ᵥ (W *ᵥ v.ofLp)) i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        hW, Matrix.mul_one]
    rw [← norm_toEuclideanLin_isometry W hW (Matrix.toEuclideanLin M v), hcomp]
    have hWMW : ‖Matrix.toEuclideanLin (W * M * Wᴴ) (Matrix.toEuclideanLin W v)‖ ≤
        ‖W * M * Wᴴ‖ * ‖Matrix.toEuclideanLin W v‖ := by
      simpa [Matrix.l2_opNorm_def] using
        ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (W * M * Wᴴ)).toContinuousLinearMap
          (Matrix.toEuclideanLin W v)
    simpa [norm_toEuclideanLin_isometry W hW v] using hWMW
  exact le_antisymm hle hge

/-- Intertwining of matrix exponentials `fockEvol`: if `H₁ * W = W * H₂`, then
    `fockEvol H₁ t * W = W * fockEvol H₂ t` for all `t : ℝ`. -/
theorem fockEvol_intertwine {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (H₁ : Matrix m m ℂ) (H₂ : Matrix n n ℂ) (W : Matrix m n ℂ)
    (h : H₁ * W = W * H₂) (t : ℝ) :
    fockEvol H₁ t * W = W * fockEvol H₂ t := by
  let F : ℝ → Matrix m n ℂ := fun s => fockEvol H₁ (-s) * W * fockEvol H₂ s
  have hconst_entry : ∀ (i : m) (j : n), F t i j = F 0 i j := by
    intro i j
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r => F r i j) 0 s := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ => fockEvol H₁ (-r)) (fockEvol H₁ (-s) * (I • H₁)) s := by
        have ha : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H₁)))
            (NormedSpace.exp ((s : ℂ) • (I • H₁)) * (I • H₁)) (s : ℂ) :=
          hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H₁) (s : ℂ)
        have hb := ha.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
        convert hb using 1
        · funext u; unfold fockEvol heat; congr 1
          rw [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg, smul_smul, mul_comm]
        · unfold fockEvol heat; simp [smul_smul, mul_comm]
      have h2 : HasDerivAt (fun r : ℝ => fockEvol H₂ r) (((-I) • H₂) * fockEvol H₂ s) s := by
        have ha : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • ((-I) • H₂)))
            (NormedSpace.exp ((s : ℂ) • ((-I) • H₂)) * ((-I) • H₂)) (s : ℂ) :=
          hasDerivAt_exp_smul_const (𝕂 := ℂ) ((-I) • H₂) (s : ℂ)
        have hb := ha.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
        have hcomm2 : NormedSpace.exp ((-(I * (s : ℂ))) • H₂) * ((-I) • H₂) =
            ((-I) • H₂) * NormedSpace.exp ((-(I * (s : ℂ))) • H₂) := by
          have hcommH : Commute H₂ ((-(I * (s : ℂ))) • H₂) := (Commute.refl H₂).smul_right _
          have hexpC : Commute H₂ (NormedSpace.exp ((-(I * (s : ℂ))) • H₂)) := Commute.exp_right hcommH
          calc NormedSpace.exp ((-(I * (s : ℂ))) • H₂) * ((-I) • H₂)
              = (-I) • (NormedSpace.exp ((-(I * (s : ℂ))) • H₂) * H₂) := by rw [Matrix.mul_smul]
            _ = (-I) • (H₂ * NormedSpace.exp ((-(I * (s : ℂ))) • H₂)) := by rw [hexpC.eq]
            _ = ((-I) • H₂) * NormedSpace.exp ((-(I * (s : ℂ))) • H₂) := by rw [Matrix.smul_mul]
        convert hb using 1
        · funext u; unfold fockEvol heat; congr 1; rw [smul_neg, ← neg_smul, smul_smul]; congr 1; ring
        · unfold fockEvol heat; rw [smul_neg, ← neg_smul, ← hcomm2]; simp [smul_smul, mul_comm]
      have h1e : ∀ k : m, HasDerivAt (fun r => fockEvol H₁ (-r) i k) ((fockEvol H₁ (-s) * (I • H₁)) i k) s := by
        intro k
        let evL : Matrix m m ℂ →ₗ[ℂ] ℂ :=
          { toFun := fun M => M i k
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact ((LinearMap.toContinuousLinearMap evL).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1
      have h2e : ∀ l : n, HasDerivAt (fun r => fockEvol H₂ r l j) ((((-I) • H₂) * fockEvol H₂ s) l j) s := by
        intro l
        let evL : Matrix n n ℂ →ₗ[ℂ] ℂ :=
          { toFun := fun M => M l j
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact ((LinearMap.toContinuousLinearMap evL).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h2
      have hterm : ∀ (l : n) (k : m),
          HasDerivAt (fun r => fockEvol H₁ (-r) i k * W k l * fockEvol H₂ r l j)
            (((fockEvol H₁ (-s) * (I • H₁)) i k * W k l) * fockEvol H₂ s l j +
             (fockEvol H₁ (-s) i k * W k l) * (((-I) • H₂) * fockEvol H₂ s) l j) s := by
        intro l k
        exact ((h1e k).mul_const (W k l)).mul (h2e l)
      have hsum : HasDerivAt
          (fun r => ∑ l : n, ∑ k : m, fockEvol H₁ (-r) i k * W k l * fockEvol H₂ r l j)
          (∑ l : n, ∑ k : m,
            (((fockEvol H₁ (-s) * (I • H₁)) i k * W k l) * fockEvol H₂ s l j +
             (fockEvol H₁ (-s) i k * W k l) * (((-I) • H₂) * fockEvol H₂ s) l j)) s :=
        HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun k _ => hterm l k
      have hfun_eq : (fun r => F r i j) =
          (fun r => ∑ l : n, ∑ k : m, fockEvol H₁ (-r) i k * W k l * fockEvol H₂ r l j) := by
        funext r
        simp only [F, Matrix.mul_apply, Finset.sum_mul]
      have hderiv_zero :
          (∑ l : n, ∑ k : m,
            (((fockEvol H₁ (-s) * (I • H₁)) i k * W k l) * fockEvol H₂ s l j +
             (fockEvol H₁ (-s) i k * W k l) * (((-I) • H₂) * fockEvol H₂ s) l j)) = 0 := by
        have hmat_zero :
            ((fockEvol H₁ (-s) * (I • H₁)) * W * fockEvol H₂ s +
             fockEvol H₁ (-s) * W * (((-I) • H₂) * fockEvol H₂ s)) i j = 0 := by
          have hz : (fockEvol H₁ (-s) * (I • H₁)) * W * fockEvol H₂ s +
              fockEvol H₁ (-s) * W * (((-I) • H₂) * fockEvol H₂ s) = 0 := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, neg_smul, Matrix.mul_neg, Matrix.neg_mul,
              Matrix.mul_assoc, h]
            abel
          rw [hz]; rfl
        rw [← hmat_zero]
        simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_add_distrib]
      rw [hfun_eq, ← hderiv_zero]
      exact hsum
    exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
  have hconst : F t = F 0 := by ext i j; exact hconst_entry i j
  have hF0 : F 0 = W := by
    simp [F, fockEvol_zero]
  rw [hF0] at hconst
  calc fockEvol H₁ t * W = fockEvol H₁ t * F t := by rw [hconst]
    _ = (fockEvol H₁ t * fockEvol H₁ (-t)) * (W * fockEvol H₂ t) := by
        simp only [F, Matrix.mul_assoc]
    _ = W * fockEvol H₂ t := by
        rw [← fockEvol_add, add_neg_cancel, fockEvol_zero, Matrix.one_mul]

/-- **Exact trace-correlator preservation under isometric embedding**:
    If `Wᴴ * W = 1`, `H₁, H₂` are Hermitian, and `H₁ * W = W * H₂`, then conjugating
    `A` and `B` by `W` preserves the exact unnormalized two-point trace correlator
    with ZERO error. -/
theorem isometry_trace_correlator_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℂ) (hW : Wᴴ * W = 1)
    (H₁ : Matrix m m ℂ) (H₂ : Matrix n n ℂ)
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hinter : H₁ * W = W * H₂)
    (A B : Matrix n n ℂ) (T : ℝ) :
    ((fockEvol H₁ T)ᴴ * (W * A * Wᴴ) * fockEvol H₁ T * (W * B * Wᴴ)).trace =
      ((fockEvol H₂ T)ᴴ * A * fockEvol H₂ T * B).trace := by
  have hU : fockEvol H₁ T * W = W * fockEvol H₂ T := fockEvol_intertwine H₁ H₂ W hinter T
  have hinter' : Wᴴ * H₁ = H₂ * Wᴴ := by
    have h := congrArg Matrix.conjTranspose hinter
    simpa [Matrix.conjTranspose_mul, hH₁.eq, hH₂.eq] using h
  have hUh : (fockEvol H₁ T)ᴴ * W = W * (fockEvol H₂ T)ᴴ := by
    have h1 : fockEvol H₁ (-T) * W = W * fockEvol H₂ (-T) :=
      fockEvol_intertwine H₁ H₂ W hinter (-T)
    have hadj₁ : (fockEvol H₁ T)ᴴ = fockEvol H₁ (-T) := by
      have hunit := fockEvol_unitary_left H₁ hH₁ T
      calc (fockEvol H₁ T)ᴴ = (fockEvol H₁ T)ᴴ * 1 := (Matrix.mul_one _).symm
        _ = (fockEvol H₁ T)ᴴ * (fockEvol H₁ T * fockEvol H₁ (-T)) := by
            rw [← fockEvol_add, add_neg_cancel, fockEvol_zero]
        _ = ((fockEvol H₁ T)ᴴ * fockEvol H₁ T) * fockEvol H₁ (-T) := (Matrix.mul_assoc _ _ _).symm
        _ = fockEvol H₁ (-T) := by rw [hunit, Matrix.one_mul]
    have hadj₂ : (fockEvol H₂ T)ᴴ = fockEvol H₂ (-T) := by
      have hunit := fockEvol_unitary_left H₂ hH₂ T
      calc (fockEvol H₂ T)ᴴ = (fockEvol H₂ T)ᴴ * 1 := (Matrix.mul_one _).symm
        _ = (fockEvol H₂ T)ᴴ * (fockEvol H₂ T * fockEvol H₂ (-T)) := by
            rw [← fockEvol_add, add_neg_cancel, fockEvol_zero]
        _ = ((fockEvol H₂ T)ᴴ * fockEvol H₂ T) * fockEvol H₂ (-T) := (Matrix.mul_assoc _ _ _).symm
        _ = fockEvol H₂ (-T) := by rw [hunit, Matrix.one_mul]
    rw [hadj₁, hadj₂]; exact h1
  have hU_left : Wᴴ * fockEvol H₁ T = fockEvol H₂ T * Wᴴ := by
    have h := congrArg Matrix.conjTranspose hUh
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have hmat :
      (fockEvol H₁ T)ᴴ * (W * A * Wᴴ) * fockEvol H₁ T * (W * B * Wᴴ) =
      W * ((fockEvol H₂ T)ᴴ * A * fockEvol H₂ T * B) * Wᴴ := by
    calc (fockEvol H₁ T)ᴴ * (W * A * Wᴴ) * fockEvol H₁ T * (W * B * Wᴴ)
        = ((fockEvol H₁ T)ᴴ * W) * A * (Wᴴ * fockEvol H₁ T) * W * B * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (W * (fockEvol H₂ T)ᴴ) * A * (fockEvol H₂ T * Wᴴ) * W * B * Wᴴ := by
          rw [hUh, hU_left]
      _ = W * (fockEvol H₂ T)ᴴ * A * fockEvol H₂ T * (Wᴴ * W) * B * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * ((fockEvol H₂ T)ᴴ * A * fockEvol H₂ T * B) * Wᴴ := by
          rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmat, Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]

/-! ### Part 6: Impurity Locality & Parity-Evenness of the Encoded Theorem 7 Operators -/

/-- Helper: any operator on `Fin (4 + 2n) → Bool` of the form `fockEmbedKron O_bus 1` (acting
    only on the `4` bus modes) combined with any clock+clean operator `O_cc` is strictly
    impurity-local on `fermImpModes c = 2c + 6` modes. -/
private lemma isImpurityLocal_of_busLocal (c n : ℕ)
    (O_cc : Matrix (Fin (2 * (c + 1)) → Bool) (Fin (2 * (c + 1)) → Bool) ℂ)
    (O_bus : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) :
    isImpurityLocal c n
      (fockEmbedKron O_cc
        (fockEmbedKron O_bus (1 : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ))) := by
  let e_imp : (Fin (fermImpModes c) → Bool) ≃ (Fin (2 * (c + 1)) → Bool) × (Fin 4 → Bool) :=
    { toFun := fun cfg =>
        (fun i => cfg ⟨i.1, by unfold fermImpModes; omega⟩,
         fun j => cfg ⟨2 * (c + 1) + j.1, by unfold fermImpModes; omega⟩)
      invFun := fun p k =>
        if h : k.1 < 2 * (c + 1) then p.1 ⟨k.1, h⟩
        else p.2 ⟨k.1 - 2 * (c + 1), by unfold fermImpModes at *; omega⟩
      left_inv := fun cfg => by
        funext k; by_cases h : k.1 < 2 * (c + 1)
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          exact congrArg cfg (Fin.ext (by dsimp only; omega))
      right_inv := fun p => by
        ext i
        · have hi : i.1 < 2 * (c + 1) := i.2; simp only [hi, ↓reduceDIte]
        · have hj : ¬(2 * (c + 1) + i.1 < 2 * (c + 1)) := by omega
          simp only [hj, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
  let O_imp : Matrix (Fin (fermImpModes c) → Bool) (Fin (fermImpModes c) → Bool) ℂ :=
    Matrix.reindex e_imp.symm e_imp.symm (Matrix.kroneckerMap (· * ·) O_cc O_bus)
  refine ⟨O_imp, ?_⟩
  ext a b
  simp only [fockEmbedKron_apply, fockImpLift, O_imp, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hcc_a : (e_imp (fockImpBathEquiv c n a).1).1 = (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) a).1 := by
    funext i; rfl
  have hcc_b : (e_imp (fockImpBathEquiv c n b).1).1 = (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) b).1 := by
    funext i; rfl
  have hbus_a : (e_imp (fockImpBathEquiv c n a).1).2 =
      (fockSplitEquiv 4 (2 * n) (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) a).2).1 := by
    funext j; rfl
  have hbus_b : (e_imp (fockImpBathEquiv c n b).1).2 =
      (fockSplitEquiv 4 (2 * n) (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) b).2).1 := by
    funext j; rfl
  have hbath_a : (fockImpBathEquiv c n a).2 =
      (fockSplitEquiv 4 (2 * n) (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) a).2).2 := by
    funext k
    change a ⟨fermImpModes c + k.1, _⟩ = a ⟨2 * (c + 1) + (4 + k.1), _⟩
    exact congrArg a (Fin.ext (by dsimp only [fermImpModes]; omega))
  have hbath_b : (fockImpBathEquiv c n b).2 =
      (fockSplitEquiv 4 (2 * n) (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) b).2).2 := by
    funext k
    change b ⟨fermImpModes c + k.1, _⟩ = b ⟨2 * (c + 1) + (4 + k.1), _⟩
    exact congrArg b (Fin.ext (by dsimp only [fermImpModes]; omega))
  rw [hcc_a, hcc_b, hbus_a, hbus_b, hbath_a, hbath_b, mul_assoc]

private lemma isImpurityLocal_add {c n : ℕ}
    {O₁ O₂ : Matrix (Fin (fermTotModes c n) → Bool) (Fin (fermTotModes c n) → Bool) ℂ}
    (h₁ : isImpurityLocal c n O₁) (h₂ : isImpurityLocal c n O₂) :
    isImpurityLocal c n (O₁ + O₂) := by
  obtain ⟨A₁, rfl⟩ := h₁
  obtain ⟨A₂, rfl⟩ := h₂
  refine ⟨A₁ + A₂, ?_⟩
  ext a b; simp [fockImpLift, Matrix.kroneckerMap_apply, add_mul]

private lemma isImpurityLocal_smul {c n : ℕ} (z : ℂ)
    {O : Matrix (Fin (fermTotModes c n) → Bool) (Fin (fermTotModes c n) → Bool) ℂ}
    (h : isImpurityLocal c n O) :
    isImpurityLocal c n (z • O) := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨z • A, ?_⟩
  ext a b; simp [fockImpLift, Matrix.kroneckerMap_apply]; ring

private lemma isImpurityLocal_sum {c n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin (fermTotModes c n) → Bool) (Fin (fermTotModes c n) → Bool) ℂ)
    (hf : ∀ i ∈ s, isImpurityLocal c n (f i)) :
    isImpurityLocal c n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    ext a b; simp [fockImpLift]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact isImpurityLocal_add (hf x (Finset.mem_insert_self x s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma H_tune_busLocal (n : ℕ) (Δω : ℝ) (j : Fin 2 → Fin n) :
    ∃ O_bus : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ,
      H_tune n Δω j =
        fockEmbedKron O_bus (1 : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ) := by
  refine ⟨∑ α : Fin 2, ∑ s : Fin 2,
      ((((j α).1 + 1 : ℕ) : ℝ) * Δω : ℂ) • jwNum (⟨2 * α.1 + s.1, by omega⟩ : Fin 4), ?_⟩
  unfold H_tune
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ),
      fockEmbedKron (∑ i ∈ s, g i) (1 : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ) =
      ∑ i ∈ s, fockEmbedKron (g i) (1 : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ) := by
    intro ι s g
    classical
    induction s using Finset.induction_on with
    | empty => ext a b; simp [fockEmbedKron_apply]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, fockEmbedKron_add_left, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsmul : ∀ (z : ℂ) (M : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ),
      fockEmbedKron (z • M) (1 : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ) =
      z • fockEmbedKron M 1 := by
    intro z M; ext a b; simp [fockEmbedKron_apply]; ring
  rw [hsmul]
  congr 1
  exact jwNum_shiftLeft_eq_fockEmbedKron 4 (2 * n) ⟨2 * α.1 + s.1, by omega⟩

private lemma busPauli2QMat_busLocal (n : ℕ) (g : BusPauli2Q) :
    ∃ O_bus : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ,
      busPauli2QMat n g =
        fockEmbedKron O_bus (1 : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ) := by
  have h1q : ∀ (α : Fin 2) (p : BusPauli1Q),
      ∃ O_bus : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ,
        busPauli1QMat n α p =
          fockEmbedKron O_bus (1 : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ) := by
    intro α p
    let m0 : Fin 4 := ⟨2 * α.1 + 0, by omega⟩
    let m1 : Fin 4 := ⟨2 * α.1 + 1, by omega⟩
    have hg1 : ∀ m : Fin 4,
        jwGamma1 (fockShiftLeft 4 (2 * n) m) = fockEmbedKron (jwGamma1 m) 1 := by
      intro m; unfold jwGamma1
      rw [jwAnnihilate_shiftLeft_eq_fockEmbedKron, fockEmbedKron_conjTranspose,
        Matrix.conjTranspose_one, ← fockEmbedKron_add_left]
    have hg2 : ∀ m : Fin 4,
        jwGamma2 (fockShiftLeft 4 (2 * n) m) = fockEmbedKron (jwGamma2 m) 1 := by
      intro m; unfold jwGamma2
      rw [jwAnnihilate_shiftLeft_eq_fockEmbedKron, fockEmbedKron_conjTranspose,
        Matrix.conjTranspose_one]
      ext a b; simp [fockEmbedKron_apply]; ring
    cases p
    · exact ⟨1, (fockEmbedKron_one_one 4 (2 * n)).symm⟩
    · refine ⟨jwBusPauliX m0 m1, ?_⟩
      unfold busPauli1QMat jwBusPauliX
      change (-I) • (jwGamma1 (fockShiftLeft 4 (2 * n) m0) * jwGamma2 (fockShiftLeft 4 (2 * n) m1)) = _
      rw [hg1 m0, hg2 m1, fockEmbedKron_mul, Matrix.one_mul]
      ext a b; simp [fockEmbedKron_apply]; ring
    · refine ⟨jwBusPauliY m0 m1, ?_⟩
      unfold busPauli1QMat jwBusPauliY
      change I • (jwGamma2 (fockShiftLeft 4 (2 * n) m1) * jwGamma2 (fockShiftLeft 4 (2 * n) m0)) = _
      rw [hg2 m1, hg2 m0, fockEmbedKron_mul, Matrix.one_mul]
      ext a b; simp [fockEmbedKron_apply]; ring
    · refine ⟨jwBusPauliZ m0, ?_⟩
      unfold busPauli1QMat jwBusPauliZ
      change 1 - (2 : ℂ) • jwNum (fockShiftLeft 4 (2 * n) m0) = _
      rw [jwNum_shiftLeft_eq_fockEmbedKron, ← fockEmbedKron_one_one 4 (2 * n)]
      ext a b; simp [fockEmbedKron_apply]; ring
  obtain ⟨O0, h0⟩ := h1q 0 g.1
  obtain ⟨O1, h1⟩ := h1q 1 g.2
  refine ⟨O0 * O1, ?_⟩
  unfold busPauli2QMat
  rw [h0, h1, fockEmbedKron_mul, Matrix.one_mul]

private lemma P_bus0_busLocal (n : ℕ) :
    ∃ O_bus : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ,
      P_bus0 n = fockEmbedKron O_bus (1 : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ) := by
  refine ⟨Matrix.diagonal (fun cfg : Fin 4 → Bool => if ∀ m : Fin 4, cfg m = false then (1 : ℂ) else 0), ?_⟩
  ext a b
  simp only [P_bus0, fockEmbedKron_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mul_one]
    have hiff : (∀ α s : Fin 2, a (busMode n α s) = false) ↔
        (∀ m : Fin 4, (fockSplitEquiv 4 (2 * n) a).1 m = false) := by
      constructor
      · intro h m
        have := h ⟨m.1 / 2, by omega⟩ ⟨m.1 % 2, by omega⟩
        have hidx : busMode n ⟨m.1 / 2, by omega⟩ ⟨m.1 % 2, by omega⟩ = ⟨m.1, by omega⟩ :=
          Fin.ext (by simp [busMode]; omega)
        rwa [hidx] at this
      · intro h α s
        exact h ⟨2 * α.1 + s.1, by omega⟩
    by_cases h : ∀ α s : Fin 2, a (busMode n α s) = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
    · have hnot : ¬∀ m : Fin 4, (fockSplitEquiv 4 (2 * n) a).1 m = false :=
        fun h' => h (hiff.mpr h')
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  · have hne : fockSplitEquiv 4 (2 * n) a ≠ fockSplitEquiv 4 (2 * n) b :=
      fun h => hab ((fockSplitEquiv 4 (2 * n)).injective h)
    by_cases h1 : (fockSplitEquiv 4 (2 * n) a).1 = (fockSplitEquiv 4 (2 * n) b).1
    · have h2 : (fockSplitEquiv 4 (2 * n) a).2 ≠ (fockSplitEquiv 4 (2 * n) b).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      simp [hab, h1, h2]
    · simp [hab, h1]

/-- Bus fermion parity subset `{m : Fin (4 + 2n) | m < 4}`. -/
private def busModeSubset (n : ℕ) : Finset (Fin (4 + 2 * n)) :=
  Finset.univ.filter (fun m : Fin (4 + 2 * n) => m.1 < 4)

private lemma impFermionParity_eq_fockEmbedKron (c n : ℕ) :
    impFermionParity c n =
      fockEmbedKron (fermionParityMat (2 * (c + 1))) (subFermionParityMat (busModeSubset n)) := by
  ext a b
  simp only [impFermionParity, subFermionParityMat, fockEmbedKron_apply, fermionParityMat,
    Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, subFermionParityVal]
    rw [← pow_add]
    congr 1
    let e₁ : Fin (2 * (c + 1)) ↪ Fin (fermTotModes c n) :=
      ⟨fun i : Fin (2 * (c + 1)) => (⟨i.1, by dsimp only [fermTotModes]; omega⟩ : Fin (fermTotModes c n)),
       fun i₁ i₂ h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
    let e₂ : Fin (4 + 2 * n) ↪ Fin (fermTotModes c n) :=
      ⟨fun j : Fin (4 + 2 * n) => fockShiftRight (2 * (c + 1)) (4 + 2 * n) j,
       fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; simp [fockShiftRight] at this; omega)⟩
    let S₁ := (Finset.univ.filter (fun i : Fin (2 * (c + 1)) =>
        (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) a).1 i = true)).map e₁
    let S₂ := ((busModeSubset n).filter (fun j : Fin (4 + 2 * n) =>
        (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) a).2 j = true)).map e₂
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [S₁, S₂, Finset.mem_map, Finset.mem_filter] at hx₁ hx₂
      obtain ⟨i, _, rfl⟩ := hx₁
      obtain ⟨j, _, h⟩ := hx₂
      have hval : (e₂ j).1 = (e₁ i).1 := congrArg Fin.val h
      change 2 * (c + 1) + j.1 = i.1 at hval
      omega
    have hunion :
        (fermImpModeSet c n).filter (fun m : Fin (fermTotModes c n) => a m = true) = S₁ ∪ S₂ := by
      ext m
      simp only [S₁, S₂, fermImpModeSet, busModeSubset, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hmlt, ham⟩
        by_cases h : m.1 < 2 * (c + 1)
        · left; exact ⟨⟨m.1, h⟩, ham, Fin.ext rfl⟩
        · right
          have hmlt' : m.1 < 2 * c + 6 := hmlt
          refine ⟨⟨m.1 - 2 * (c + 1), by omega⟩,
            ⟨?_, ?_⟩, Fin.ext (by change 2 * (c + 1) + (m.1 - 2 * (c + 1)) = m.1; omega)⟩
          · dsimp only; omega
          · change a ⟨2 * (c + 1) + (m.1 - 2 * (c + 1)), _⟩ = true
            have hm : (⟨2 * (c + 1) + (m.1 - 2 * (c + 1)), by dsimp only [fermTotModes]; omega⟩ :
              Fin (fermTotModes c n)) = m := Fin.ext (by dsimp only; omega)
            rw [hm]; exact ham
      · rintro (⟨i, hi, rfl⟩ | ⟨j, ⟨hj, haj⟩, rfl⟩)
        · exact ⟨by change i.1 < 2 * c + 6; omega, hi⟩
        · exact ⟨by change 2 * (c + 1) + j.1 < 2 * c + 6; omega, haj⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  · have hne : fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) a ≠
        fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) b :=
      fun h => hab ((fockSplitEquiv (2 * (c + 1)) (4 + 2 * n)).injective h)
    by_cases h1 : (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) a).1 =
        (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) b).1
    · have h2 : (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) a).2 ≠
          (fockSplitEquiv (2 * (c + 1)) (4 + 2 * n) b).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      simp [hab, h1, h2]
    · simp [hab, h1]

private lemma busPauli2QMat_comm_subParity (n : ℕ) (S : Finset (Fin (4 + 2 * n)))
    (hS : ∀ α s : Fin 2, busMode n α s ∈ S) (g : BusPauli2Q) :
    subFermionParityMat S * busPauli2QMat n g = busPauli2QMat n g * subFermionParityMat S := by
  have h1q : ∀ (α : Fin 2) (p : BusPauli1Q),
      subFermionParityMat S * busPauli1QMat n α p = busPauli1QMat n α p * subFermionParityMat S := by
    intro α p
    have hm0 : busMode n α 0 ∈ S := hS α 0
    have hm1 : busMode n α 1 ∈ S := hS α 1
    cases p
    · simp [busPauli1QMat]
    · unfold busPauli1QMat jwBusPauliX
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc subFermionParityMat S * (jwGamma1 (busMode n α 0) * jwGamma2 (busMode n α 1))
          = (subFermionParityMat S * jwGamma1 (busMode n α 0)) * jwGamma2 (busMode n α 1) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = -(jwGamma1 (busMode n α 0) * (subFermionParityMat S * jwGamma2 (busMode n α 1))) := by
            rw [subFermionParityMat_mul_jwGamma1_mem S hm0]; simp [Matrix.mul_assoc]
        _ = (jwGamma1 (busMode n α 0) * jwGamma2 (busMode n α 1)) * subFermionParityMat S := by
            rw [subFermionParityMat_mul_jwGamma2_mem S hm1]; simp [Matrix.mul_assoc]
    · unfold busPauli1QMat jwBusPauliY
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc subFermionParityMat S * (jwGamma2 (busMode n α 1) * jwGamma2 (busMode n α 0))
          = (subFermionParityMat S * jwGamma2 (busMode n α 1)) * jwGamma2 (busMode n α 0) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = -(jwGamma2 (busMode n α 1) * (subFermionParityMat S * jwGamma2 (busMode n α 0))) := by
            rw [subFermionParityMat_mul_jwGamma2_mem S hm1]; simp [Matrix.mul_assoc]
        _ = (jwGamma2 (busMode n α 1) * jwGamma2 (busMode n α 0)) * subFermionParityMat S := by
            rw [subFermionParityMat_mul_jwGamma2_mem S hm0]; simp [Matrix.mul_assoc]
    · unfold busPauli1QMat jwBusPauliZ
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul, subFermionParityMat_comm_jwNum]
  unfold busPauli2QMat
  calc subFermionParityMat S * (busPauli1QMat n 0 g.1 * busPauli1QMat n 1 g.2)
      = (subFermionParityMat S * busPauli1QMat n 0 g.1) * busPauli1QMat n 1 g.2 :=
        (Matrix.mul_assoc _ _ _).symm
    _ = busPauli1QMat n 0 g.1 * (subFermionParityMat S * busPauli1QMat n 1 g.2) := by
        rw [h1q 0 g.1, Matrix.mul_assoc]
    _ = (busPauli1QMat n 0 g.1 * busPauli1QMat n 1 g.2) * subFermionParityMat S := by
        rw [h1q 1 g.2, Matrix.mul_assoc]

private lemma H_tune_comm_subParity (n : ℕ) (S : Finset (Fin (4 + 2 * n)))
    (Δω : ℝ) (j : Fin 2 → Fin n) :
    subFermionParityMat S * H_tune n Δω j = H_tune n Δω j * subFermionParityMat S := by
  unfold H_tune
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun s _ => ?_
  rw [subFermionParityMat_comm_jwNum]

private lemma P_bus0_comm_subParity (n : ℕ) (S : Finset (Fin (4 + 2 * n))) :
    subFermionParityMat S * P_bus0 n = P_bus0 n * subFermionParityMat S := by
  unfold subFermionParityMat P_bus0
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext cfg; ring

private lemma norm_ringTightBinding_le {L : ℕ} (hL : 0 < L) {J : ℝ} (hJ : 0 ≤ J) :
    ‖ringTightBinding L J‖ ≤ 2 * J := by
  have hU := dftMatrix_unitary hL
  have hUn : ‖dftMatrix L‖ ≤ 1 := norm_unitary_le_one (dftMatrix L) hU.2
  have hUhn : ‖(dftMatrix L)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUn
  have hdiag : ‖Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ))‖ ≤ 2 * J := by
    refine le_trans (schur_test_opNorm_le _ (R := 2 * J) (C := 2 * J) (by linarith) (by linarith) ?_ ?_) ?_
    · intro a
      rw [Finset.sum_eq_single a]
      · simp only [Matrix.diagonal_apply, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
          tightBindingDisp]
        have hcos : |Real.cos (ringMomentum L a)| ≤ 1 := Real.abs_cos_le_one _
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg hJ]
        nlinarith
      · intro b _ hba; simp [Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b
      rw [Finset.sum_eq_single b]
      · simp only [Matrix.diagonal_apply, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
          tightBindingDisp]
        have hcos : |Real.cos (ringMomentum L b)| ≤ 1 := Real.abs_cos_le_one _
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg hJ]
        nlinarith
      · intro a _ hab; simp [hab]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Real.sqrt_mul_self (by linarith)]
  unfold ringTightBinding
  calc ‖(dftMatrix L)ᴴ * Matrix.diagonal (fun m => (tightBindingDisp J (ringMomentum L m) : ℂ)) * dftMatrix L‖
      ≤ ‖(dftMatrix L)ᴴ * Matrix.diagonal (fun m => (tightBindingDisp J (ringMomentum L m) : ℂ))‖ * ‖dftMatrix L‖ :=
        norm_mul_le _ _
    _ ≤ (‖(dftMatrix L)ᴴ‖ * ‖Matrix.diagonal (fun m => (tightBindingDisp J (ringMomentum L m) : ℂ))‖) * ‖dftMatrix L‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * (2 * J)) * 1 :=
        mul_le_mul (mul_le_mul hUhn hdiag (norm_nonneg _) (by norm_num)) hUn (norm_nonneg _) (by positivity)
    _ = 2 * J := by ring

private lemma norm_plateauProj_le {L : ℕ} (S : Finset (Fin L)) :
    ‖plateauProj S‖ ≤ 1 := by
  refine le_trans (schur_test_opNorm_le (plateauProj S) (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
  · intro a; rw [Finset.sum_eq_single a]
    · simp only [plateauProj, Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> norm_num
    · intro b _ hba; simp [plateauProj, Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b; rw [Finset.sum_eq_single b]
    · simp only [plateauProj, Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> norm_num
    · intro a _ hab; simp [plateauProj, hab]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma norm_clockProj_le_of_norm_eq_one {L : ℕ}
    (ψ : EuclideanSpace ℂ (Fin L)) (hψ : ‖ψ‖ = 1) :
    ‖clockProj ψ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  change ‖Matrix.toEuclideanLin (clockProj ψ) v‖ ≤ ‖v‖
  have hact : Matrix.toEuclideanLin (clockProj ψ) v = (@inner ℂ _ _ ψ v) • ψ := by
    ext x
    change (clockProj ψ *ᵥ v.ofLp) x = (@inner ℂ _ _ ψ v) * ψ.ofLp x
    simp only [clockProj, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hact, norm_smul, hψ, mul_one]
  simpa [hψ] using norm_inner_le_norm ψ v

private lemma pow_clog_two_lt_two_mul {L : ℕ} (hL : 0 < L) :
    2 ^ Nat.clog 2 L < 2 * L := by
  by_cases h1 : L = 1
  · subst h1; norm_num
  · have h2 : 2 ≤ L := by omega
    have hc_pos : 0 < Nat.clog 2 L := by
      have hne : Nat.clog 2 L ≠ 0 := by
        intro h0
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) L
        rw [h0, pow_zero] at hle
        omega
      omega
    have hpred : 2 ^ (Nat.clog 2 L - 1) < L := by
      have hlt : Nat.clog 2 L - 1 < Nat.clog 2 L := by omega
      exact (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hlt
    have hpow : 2 ^ Nat.clog 2 L = 2 * 2 ^ (Nat.clog 2 L - 1) := by
      conv_lhs => rw [show Nat.clog 2 L = (Nat.clog 2 L - 1) + 1 by omega, pow_succ]
      ring
    omega

/-! ### Part 7: Top-Level Theorem 7 Fermionic Orbital Closure & Concrete Nonvacuous Witness -/

/-- **Theorem 7 — Complete Fermionic Orbital Closure (Zero Abstract Registers, Strictly Parity-Even):**
    For ANY `M`-gate circuit over the universal 2-qubit Pauli generator set `BusPauli2Q` on `n` bath
    qubits and ANY additive precision `ε > 0`, there exist explicit polynomially bounded parameters
    `(m_Δ, g, L, c, W, J, T)` and strictly time-independent, Hermitian, **strictly impurity-local**,
    **strictly fermion-parity-even** operators `H_imp_ferm`, `A_ferm`, `B_ferm` acting on the
    pure `N_tot`-mode fermionic Fock space `Fin (fermTotModes c n) → Bool` (with **ZERO** abstract
    `Fin L` or `Fin 2` registers left in the final Hamiltonian or observables!) such that:
    1. **Logarithmic orbital count**: `c = Nat.clog 2 L`, `N_orb = c + 3 = ⌈log₂ L⌉ + 3 = O(log L)`
       spinful impurity orbitals (`N_imp = 2 * N_orb = 2c + 6` spinless impurity modes,
       `N_tot = N_imp + 2n`), with `L ≤ 2^c < 2L` and explicit polynomial rescaling factor
       `2^(N_imp - 1) = 2^(2c + 5) < 128 * L^2`.
    2. **Genuine fermionic impurity model**: `H_tot_ferm = H_imp_ferm + H_hyb_ferm c n 1 + H_bath_ferm c n Δω`,
       where `H_hyb_ferm` is strictly quadratic bus–bath hopping and `H_bath_ferm` is diagonal free bath.
    3. **Strict impurity locality & bath commutation**: `H_imp_ferm`, `A_ferm`, and `B_ferm` act
       strictly on the `N_imp = 2c + 6` impurity modes (`isImpurityLocal`), and `H_imp_ferm` commutes
       with every bath annihilation and creation operator `jwAnnihilate (fermBathMode c n k s)` and
       `(jwAnnihilate (fermBathMode c n k s))ᴴ`.
    4. **Strict fermion-parity-evenness**: `H_imp_ferm`, `A_ferm`, and `B_ferm` commute with both
       `impFermionParity c n` and `fermionParityMat (fermTotModes c n)`, and `H_imp_ferm` is supported
       strictly in the even-parity clock+clean sector (`clockCleanFermionParity c n * H_imp_ferm = H_imp_ferm`).
    5. **Explicit polynomial norm and parameter bounds**: `‖H_imp_ferm‖ ≤ 2 * k_ub^8 + G_sum_ub`,
       `‖A_ferm‖ ≤ 1`, `‖B_ferm‖ ≤ 1`, and explicit polynomial upper bounds on `m_Δ, g, L, W, J, T`.
    6. **Exact `β = 0` normalized trace correlator readout** on the `2^(N_tot)`-dimensional Fock space:
       `‖2^(N_imp - 1) * C_AB_ferm - Re(Tr(U_bath * P_{bus=0})) / 4^n‖ ≤ ε`. -/
theorem theorem_seven_fermionic_orbital_closure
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
    ∃ (m_Δ : ℕ) (g : ℝ) (L c W : ℕ) (J T : ℝ)
      (H_imp_ferm A_ferm B_ferm :
        Matrix (Fin (fermTotModes c n) → Bool) (Fin (fermTotModes c n) → Bool) ℂ),
      -- 1. Logarithmic orbital count and polynomial parameter bounds:
      0 < m_Δ ∧ 0 < g ∧ 0 < L ∧ 0 < W ∧ 0 < J ∧ 0 ≤ T ∧
      c = Nat.clog 2 L ∧ L ≤ 2 ^ c ∧ 2 ^ c < 2 * L ∧
      fermImpModes c = 2 * (c + 3) ∧
      fermTotModes c n = fermImpModes c + 2 * n ∧
      2 ^ (fermImpModes c - 1) < 128 * L ^ 2 ∧
      m_Δ = m_Δ_ub ∧ g ≤ g_ub ∧
      L ≤ 4 * C_L_ub * k_ub ^ 8 ∧ W ≤ k_ub ^ 5 ∧ J ≤ (k_ub : ℝ) ^ 8 ∧
      T ≤ T_gates_ub + (3 * M : ℝ) ∧
      -- 2. Hermiticity, strict impurity locality, strict fermion-parity-evenness, and norm bounds:
      H_imp_ferm.IsHermitian ∧ A_ferm.IsHermitian ∧ B_ferm.IsHermitian ∧
      isImpurityLocal c n H_imp_ferm ∧
      isImpurityLocal c n A_ferm ∧
      isImpurityLocal c n B_ferm ∧
      impFermionParity c n * H_imp_ferm = H_imp_ferm * impFermionParity c n ∧
      fermionParityMat (fermTotModes c n) * H_imp_ferm =
        H_imp_ferm * fermionParityMat (fermTotModes c n) ∧
      clockCleanFermionParity c n * H_imp_ferm = H_imp_ferm ∧
      H_imp_ferm * clockCleanFermionParity c n = H_imp_ferm ∧
      impFermionParity c n * A_ferm = A_ferm * impFermionParity c n ∧
      impFermionParity c n * B_ferm = B_ferm * impFermionParity c n ∧
      (∀ (k : Fin n) (s : Fin 2),
        H_imp_ferm * jwAnnihilate (fermBathMode c n k s) =
          jwAnnihilate (fermBathMode c n k s) * H_imp_ferm ∧
        H_imp_ferm * (jwAnnihilate (fermBathMode c n k s))ᴴ =
          (jwAnnihilate (fermBathMode c n k s))ᴴ * H_imp_ferm) ∧
      ‖H_imp_ferm‖ ≤ 2 * (k_ub : ℝ) ^ 8 + G_sum_ub ∧
      ‖A_ferm‖ ≤ 1 ∧ ‖B_ferm‖ ≤ 1 ∧
      -- 3. Pure fermionic Fock-space Hamiltonian and β = 0 DQC1 correlator bound:
      let Δω : ℝ := 4 * (m_Δ : ℝ)
      let H_tot_ferm := H_imp_ferm + H_hyb_ferm c n 1 + H_bath_ferm c n Δω
      H_tot_ferm.IsHermitian ∧
      fermionParityMat (fermTotModes c n) * H_tot_ferm =
        H_tot_ferm * fermionParityMat (fermTotModes c n) ∧
      let C_AB_ferm : ℂ := (((2 ^ fermTotModes c n : ℕ) : ℝ) : ℂ)⁻¹ *
        ((fockEvol H_tot_ferm T)ᴴ * A_ferm * fockEvol H_tot_ferm T * B_ferm).trace
      let U_bath := gateProd M (fun r =>
        fockEvol ((busBathSwap n (j r))ᴴ * h_bus r * busBathSwap n (j r)) (θ r))
      ‖((2 ^ (fermImpModes c - 1) : ℕ) : ℂ) * C_AB_ferm -
        ((((U_bath * P_bus0 n).trace.re / (4 : ℝ) ^ n : ℝ) : ℂ))‖ ≤ ε := by
  intro h_bus η_step C_rwa m_Δ_ub Δω_ub B_sw Θ_sum g_ub T_gates_ub G_sum_ub C_L_ub B_G_ub C_err_ub k_ub
  obtain ⟨m_Δ, g, L, W, hL, hW, m₀, J, x₀, T, S,
    hm_pos, hg_pos, hJ_pos, hT_nn, hm_eq, hg_le, hL_ub, hW_ub, hJ_ub, hT_ub, _hdisj, hcorr⟩ :=
    theorem_seven_universal_pauli_poly_closure n M hM j hj gates θ hθ hε
  dsimp only at hcorr
  set c : ℕ := Nat.clog 2 L
  have hLc : L ≤ 2 ^ c := Nat.le_pow_clog (by norm_num : 1 < 2) L
  have hc_lt : 2 ^ c < 2 * L := pow_clog_two_lt_two_mul hL
  have hdim_bound : 2 ^ (fermImpModes c - 1) < 128 * L ^ 2 := by
    have hexp : fermImpModes c - 1 = 2 * c + 5 := by unfold fermImpModes; omega
    rw [hexp, pow_add, pow_mul]
    have hsq : (2 ^ c) ^ 2 < (2 * L) ^ 2 := Nat.pow_lt_pow_left hc_lt (by norm_num)
    have hsq' : (2 ^ 2) ^ c = (2 ^ c) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hsq']
    calc (2 ^ c) ^ 2 * 2 ^ 5 < (2 * L) ^ 2 * 32 := Nat.mul_lt_mul_of_pos_right hsq (by norm_num)
      _ = 128 * L ^ 2 := by ring
  set Δω : ℝ := 4 * (m_Δ : ℝ)
  set D := Fin 2 × (Fin (4 + 2 * n) → Bool)
  set P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  set G_imp : Fin (3 * M) → Matrix D D ℂ := fun k =>
    let r : Fin M := ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    if k.1 % 3 = 1 then
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r)) +
      Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus r)
    else
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_tune n Δω (j r))
  set H_clk := Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix D D ℂ)
  set H_imp := H_clk + ∑ k : Fin (3 * M), Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)
  set H_hyb_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_hyb n 1))
  set H_bath_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (H_bath n Δω))
  set H_tot := H_imp + H_hyb_tot + H_bath_tot
  set ψ_clk := fejerUnit L W m₀ x₀
  set A_tot := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ)
    (Matrix.kroneckerMap (· * ·) pauliX (1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ))
  set B_tot := Matrix.kroneckerMap (· * ·) (clockProj ψ_clk)
    (Matrix.kroneckerMap (· * ·) pauliX (P_bus0 n))
  set W_emb := fermFullEmbed L c n
  have hW_iso : W_embᴴ * W_emb = 1 := fermFullEmbed_isometry hLc
  set H_imp_ferm := W_emb * H_imp * W_embᴴ
  set A_ferm := W_emb * A_tot * W_embᴴ
  set B_ferm := W_emb * B_tot * W_embᴴ
  -- Explicit factored forms for `H_imp_ferm`, `A_ferm`, `B_ferm`:
  have hH_clk_eq : H_clk =
      Matrix.kroneckerMap (· * ·) (ringTightBinding L J)
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)) := by
    rw [Matrix.one_kronecker_one]
  have hA_ferm_eq : A_ferm =
      fockEmbedKron
        (pairEmbedMat L c * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin L) (Fin L) ℂ) pauliX *
          (pairEmbedMat L c)ᴴ)
        (1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ) :=
    fermFullEmbed_conj_kron L c n 1 pauliX 1
  have hB_ferm_eq : B_ferm =
      fockEmbedKron
        (pairEmbedMat L c * Matrix.kroneckerMap (· * ·) (clockProj ψ_clk) pauliX *
          (pairEmbedMat L c)ᴴ)
        (P_bus0 n) :=
    fermFullEmbed_conj_kron L c n (clockProj ψ_clk) pauliX (P_bus0 n)
  -- Express `H_imp_ferm` as a sum of `fockEmbedKron (V * M * Vᴴ) C` terms:
  have hH_imp_ferm_eq :
      H_imp_ferm =
        fockEmbedKron
          (pairEmbedMat L c *
            Matrix.kroneckerMap (· * ·) (ringTightBinding L J) (1 : Matrix (Fin 2) (Fin 2) ℂ) *
            (pairEmbedMat L c)ᴴ)
          (1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ) +
        ∑ k : Fin (3 * M),
          let r : Fin M := ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
          if k.1 % 3 = 1 then
            fockEmbedKron
              (pairEmbedMat L c *
                Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (1 : Matrix (Fin 2) (Fin 2) ℂ) *
                (pairEmbedMat L c)ᴴ)
              (H_tune n Δω (j r)) +
            fockEmbedKron
              (pairEmbedMat L c *
                Matrix.kroneckerMap (· * ·) (plateauProj (S k)) P1 *
                (pairEmbedMat L c)ᴴ)
              ((g : ℂ) • h_bus r)
          else
            fockEmbedKron
              (pairEmbedMat L c *
                Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (1 : Matrix (Fin 2) (Fin 2) ℂ) *
                (pairEmbedMat L c)ᴴ)
              (H_tune n Δω (j r)) := by
    dsimp only [H_imp_ferm, H_imp]
    rw [Matrix.mul_add, Matrix.add_mul, hH_clk_eq, fermFullEmbed_conj_kron,
      Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [G_imp]
    split_ifs
    · have hadd :
          Matrix.kroneckerMap (· * ·) (plateauProj (S k))
            (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
              (H_tune n Δω (j ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)) +
             Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)) =
          Matrix.kroneckerMap (· * ·) (plateauProj (S k))
            (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ)
              (H_tune n Δω (j ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩))) +
          Matrix.kroneckerMap (· * ·) (plateauProj (S k))
            (Matrix.kroneckerMap (· * ·) P1 ((g : ℂ) • h_bus ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)) := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
      rw [hadd, Matrix.mul_add, Matrix.add_mul, fermFullEmbed_conj_kron, fermFullEmbed_conj_kron]
    · exact fermFullEmbed_conj_kron L c n _ _ _
  -- Hermiticity of `H_imp`, `H_tot`, `A_tot`, `B_tot` and their fermionic images:
  have hP1_herm : P1.IsHermitian := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [P1]
  have hpauliX_herm : pauliX.IsHermitian := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [pauliX]
  have hring_herm : (ringTightBinding L J).IsHermitian := by
    show (ringTightBinding L J)ᴴ = ringTightBinding L J
    unfold ringTightBinding
    have hdiag : (Matrix.diagonal (fun m : Fin L => (tightBindingDisp J (ringMomentum L m) : ℂ))).IsHermitian := by
      ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hab : b = a
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hdiag.eq, Matrix.mul_assoc]
  have hplat_herm : ∀ k : Fin (3 * M), (plateauProj (S k)).IsHermitian := by
    intro k; ext a b; simp only [plateauProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hab : b = a
    · subst hab; split_ifs <;> simp
    · simp [hab, Ne.symm hab]
  have hclkProj_herm : (clockProj ψ_clk).IsHermitian := by
    ext a b; simp [clockProj, mul_comm]
  have hPbus0_herm : (P_bus0 n).IsHermitian := by
    ext a b; simp only [P_bus0, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hab : b = a
    · subst hab; split_ifs <;> simp
    · simp [hab, Ne.symm hab]
  have hkron_herm : ∀ {α β : Type} [Fintype α] [Fintype β]
      (X : Matrix α α ℂ) (Y : Matrix β β ℂ),
      X.IsHermitian → Y.IsHermitian → (Matrix.kroneckerMap (· * ·) X Y).IsHermitian := by
    intro α β _ _ X Y hX hY
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    have hx := congrFun (congrFun hX.eq a1) b1
    have hy := congrFun (congrFun hY.eq a2) b2
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul'] at hx hy ⊢
    rw [hx, hy, mul_comm]
  have hGimp_herm : ∀ k : Fin (3 * M), (G_imp k).IsHermitian := by
    intro k; dsimp only [G_imp]; split_ifs
    · apply Matrix.IsHermitian.add
      · exact hkron_herm _ _ Matrix.isHermitian_one (H_tune_isHermitian n Δω _)
      · refine hkron_herm _ _ hP1_herm ?_
        show ((g : ℂ) • h_bus _ )ᴴ = _
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (busPauli2QMat_isHermitian n _).eq]
    · exact hkron_herm _ _ Matrix.isHermitian_one (H_tune_isHermitian n Δω _)
  have hH_imp_herm : H_imp.IsHermitian := by
    apply Matrix.IsHermitian.add
    · exact hkron_herm _ _ hring_herm Matrix.isHermitian_one
    · show (∑ k : Fin (3 * M), Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ => (hkron_herm _ _ (hplat_herm k) (hGimp_herm k)).eq
  have hH_hyb_tot_herm : H_hyb_tot.IsHermitian :=
    hkron_herm _ _ Matrix.isHermitian_one (hkron_herm _ _ Matrix.isHermitian_one (H_hyb_isHermitian n 1))
  have hH_bath_tot_herm : H_bath_tot.IsHermitian :=
    hkron_herm _ _ Matrix.isHermitian_one (hkron_herm _ _ Matrix.isHermitian_one (H_bath_isHermitian n Δω))
  have hH_tot_herm : H_tot.IsHermitian := (hH_imp_herm.add hH_hyb_tot_herm).add hH_bath_tot_herm
  have hA_tot_herm : A_tot.IsHermitian :=
    hkron_herm _ _ Matrix.isHermitian_one (hkron_herm _ _ hpauliX_herm Matrix.isHermitian_one)
  have hB_tot_herm : B_tot.IsHermitian :=
    hkron_herm _ _ hclkProj_herm (hkron_herm _ _ hpauliX_herm hPbus0_herm)
  have hconj_herm : ∀ (M_op : Matrix (Fin L × D) (Fin L × D) ℂ), M_op.IsHermitian →
      (W_emb * M_op * W_embᴴ).IsHermitian := by
    intro M_op hM_op
    show (W_emb * M_op * W_embᴴ)ᴴ = W_emb * M_op * W_embᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hM_op.eq, Matrix.mul_assoc]
  have hH_imp_ferm_herm : H_imp_ferm.IsHermitian := hconj_herm H_imp hH_imp_herm
  have hA_ferm_herm : A_ferm.IsHermitian := hconj_herm A_tot hA_tot_herm
  have hB_ferm_herm : B_ferm.IsHermitian := hconj_herm B_tot hB_tot_herm
  -- Strict impurity locality of `H_imp_ferm`, `A_ferm`, `B_ferm`:
  have hA_loc : isImpurityLocal c n A_ferm := by
    rw [hA_ferm_eq, ← fockEmbedKron_one_one 4 (2 * n)]
    exact isImpurityLocal_of_busLocal c n _ 1
  have hB_loc : isImpurityLocal c n B_ferm := by
    obtain ⟨O_bus, hObus⟩ := P_bus0_busLocal n
    rw [hB_ferm_eq, hObus]
    exact isImpurityLocal_of_busLocal c n _ O_bus
  have hH_imp_loc : isImpurityLocal c n H_imp_ferm := by
    rw [hH_imp_ferm_eq]
    apply isImpurityLocal_add
    · rw [← fockEmbedKron_one_one 4 (2 * n)]
      exact isImpurityLocal_of_busLocal c n _ 1
    · refine isImpurityLocal_sum Finset.univ _ fun k _ => ?_
      dsimp only
      split_ifs
      · apply isImpurityLocal_add
        · obtain ⟨O_bus, hObus⟩ := H_tune_busLocal n Δω (j ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)
          rw [hObus]
          exact isImpurityLocal_of_busLocal c n _ O_bus
        · obtain ⟨O_bus, hObus⟩ := busPauli2QMat_busLocal n (gates ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)
          dsimp only [h_bus]
          rw [fockEmbedKron_smul_right, hObus]
          exact isImpurityLocal_smul _ (isImpurityLocal_of_busLocal c n _ O_bus)
      · obtain ⟨O_bus, hObus⟩ := H_tune_busLocal n Δω (j ⟨k.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩)
        rw [hObus]
        exact isImpurityLocal_of_busLocal c n _ O_bus
  -- Strict fermion-parity-evenness (clock+clean sector, impurity parity, total parity):
  have hcc_even_term : ∀ (M_cc : Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℂ)
      (C : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ),
      clockCleanFermionParity c n * fockEmbedKron (pairEmbedMat L c * M_cc * (pairEmbedMat L c)ᴴ) C =
        fockEmbedKron (pairEmbedMat L c * M_cc * (pairEmbedMat L c)ᴴ) C ∧
      fockEmbedKron (pairEmbedMat L c * M_cc * (pairEmbedMat L c)ᴴ) C * clockCleanFermionParity c n =
        fockEmbedKron (pairEmbedMat L c * M_cc * (pairEmbedMat L c)ᴴ) C := by
    intro M_cc C
    obtain ⟨hL_p, hR_p⟩ := pairEmbedMat_conj_even_sector L c M_cc
    unfold clockCleanFermionParity
    constructor
    · rw [fockEmbedKron_mul, hL_p, Matrix.one_mul]
    · rw [fockEmbedKron_mul, hR_p, Matrix.mul_one]
  have hH_imp_cc_L : clockCleanFermionParity c n * H_imp_ferm = H_imp_ferm := by
    rw [hH_imp_ferm_eq, Matrix.mul_add, (hcc_even_term _ _).1, Matrix.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    dsimp only
    by_cases hk : k.1 % 3 = 1
    · simp only [hk, ↓reduceIte, Matrix.mul_add, (hcc_even_term _ _).1]
    · simp only [hk, ↓reduceIte, (hcc_even_term _ _).1]
  have hH_imp_cc_R : H_imp_ferm * clockCleanFermionParity c n = H_imp_ferm := by
    rw [hH_imp_ferm_eq, Matrix.add_mul, (hcc_even_term _ _).2, Matrix.sum_mul]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    dsimp only
    by_cases hk : k.1 % 3 = 1
    · simp only [hk, ↓reduceIte, Matrix.add_mul, (hcc_even_term _ _).2]
    · simp only [hk, ↓reduceIte, (hcc_even_term _ _).2]
  have hsub_comm_term : ∀ (S_bb : Finset (Fin (4 + 2 * n)))
      (M_cc : Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℂ)
      (C : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ),
      subFermionParityMat S_bb * C = C * subFermionParityMat S_bb →
      fockEmbedKron (fermionParityMat (2 * (c + 1))) (subFermionParityMat S_bb) *
        fockEmbedKron (pairEmbedMat L c * M_cc * (pairEmbedMat L c)ᴴ) C =
      fockEmbedKron (pairEmbedMat L c * M_cc * (pairEmbedMat L c)ᴴ) C *
        fockEmbedKron (fermionParityMat (2 * (c + 1))) (subFermionParityMat S_bb) := by
    intro S_bb M_cc C hC
    obtain ⟨hL_p, hR_p⟩ := pairEmbedMat_conj_even_sector L c M_cc
    rw [fockEmbedKron_mul, fockEmbedKron_mul, hL_p, hR_p, hC]
  have hH_imp_sub_comm : ∀ (S_bb : Finset (Fin (4 + 2 * n))),
      (∀ α s : Fin 2, busMode n α s ∈ S_bb) →
      fockEmbedKron (fermionParityMat (2 * (c + 1))) (subFermionParityMat S_bb) * H_imp_ferm =
      H_imp_ferm * fockEmbedKron (fermionParityMat (2 * (c + 1))) (subFermionParityMat S_bb) := by
    intro S_bb hS_bb
    rw [hH_imp_ferm_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine congrArg₂ (· + ·) (hsub_comm_term S_bb _ 1 (by simp)) (Finset.sum_congr rfl fun k _ => ?_)
    dsimp only
    by_cases hk : k.1 % 3 = 1
    · simp only [hk, ↓reduceIte, Matrix.mul_add, Matrix.add_mul]
      refine congrArg₂ (· + ·)
        (hsub_comm_term S_bb _ _ (H_tune_comm_subParity n S_bb Δω _))
        (hsub_comm_term S_bb _ _ (by
          rw [Matrix.mul_smul, Matrix.smul_mul, busPauli2QMat_comm_subParity n S_bb hS_bb]))
    · simp only [hk, ↓reduceIte]
      exact hsub_comm_term S_bb _ _ (H_tune_comm_subParity n S_bb Δω _)
  have hbus_in_sub : ∀ α s : Fin 2, busMode n α s ∈ busModeSubset n := by
    intro α s
    simp only [busModeSubset, Finset.mem_filter, Finset.mem_univ, true_and, busMode]
    omega
  have hH_imp_imp_par : impFermionParity c n * H_imp_ferm = H_imp_ferm * impFermionParity c n := by
    rw [impFermionParity_eq_fockEmbedKron]
    exact hH_imp_sub_comm (busModeSubset n) hbus_in_sub
  have hH_imp_tot_par : fermionParityMat (fermTotModes c n) * H_imp_ferm =
      H_imp_ferm * fermionParityMat (fermTotModes c n) := by
    rw [fermionParityMat_split (2 * (c + 1)) (4 + 2 * n)]
    exact hH_imp_sub_comm Finset.univ (fun _ _ => Finset.mem_univ _)
  have hA_imp_par : impFermionParity c n * A_ferm = A_ferm * impFermionParity c n := by
    rw [impFermionParity_eq_fockEmbedKron, hA_ferm_eq]
    exact hsub_comm_term (busModeSubset n) _ 1 (by simp)
  have hB_imp_par : impFermionParity c n * B_ferm = B_ferm * impFermionParity c n := by
    rw [impFermionParity_eq_fockEmbedKron, hB_ferm_eq]
    exact hsub_comm_term (busModeSubset n) _ (P_bus0 n) (P_bus0_comm_subParity n _)
  have hH_imp_bath_comm : ∀ (k : Fin n) (s : Fin 2),
      H_imp_ferm * jwAnnihilate (fermBathMode c n k s) =
        jwAnnihilate (fermBathMode c n k s) * H_imp_ferm ∧
      H_imp_ferm * (jwAnnihilate (fermBathMode c n k s))ᴴ =
        (jwAnnihilate (fermBathMode c n k s))ᴴ * H_imp_ferm :=
    fun k s => isImpurityLocal_even_comm_bathAnnihilate c n H_imp_ferm hH_imp_loc hH_imp_imp_par k s
  -- Norm bounds for `H_imp_ferm`, `A_ferm`, `B_ferm`:
  have hpauliX_norm : ‖pauliX‖ ≤ 1 :=
    norm_unitary_le_one pauliX
      (by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two])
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
  have hA_norm : ‖A_ferm‖ ≤ 1 := by
    rw [norm_isometry_conj_eq W_emb hW_iso A_tot]
    have hX : ‖Matrix.kroneckerMap (· * ·) pauliX
        (1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)‖ ≤ 1 := by
      calc _ ≤ ‖pauliX‖ * ‖(1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)‖ :=
            norm_kroneckerMap_le _ _
        _ ≤ 1 * 1 := mul_le_mul hpauliX_norm (norm_unitary_le_one 1 (by simp)) (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    calc ‖A_tot‖ ≤ ‖(1 : Matrix (Fin L) (Fin L) ℂ)‖ *
          ‖Matrix.kroneckerMap (· * ·) pauliX
            (1 : Matrix (Fin (4 + 2 * n) → Bool) (Fin (4 + 2 * n) → Bool) ℂ)‖ := norm_kroneckerMap_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_unitary_le_one 1 (by simp)) hX (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hB_norm : ‖B_ferm‖ ≤ 1 := by
    rw [norm_isometry_conj_eq W_emb hW_iso B_tot]
    have hY : ‖Matrix.kroneckerMap (· * ·) pauliX (P_bus0 n)‖ ≤ 1 := by
      calc _ ≤ ‖pauliX‖ * ‖P_bus0 n‖ := norm_kroneckerMap_le _ _
        _ ≤ 1 * 1 := mul_le_mul hpauliX_norm hPbus0_norm (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have hclkP : ‖clockProj ψ_clk‖ ≤ 1 :=
      norm_clockProj_le_of_norm_eq_one ψ_clk (norm_fejerUnit hL hW m₀ x₀)
    calc ‖B_tot‖ ≤ ‖clockProj ψ_clk‖ * ‖Matrix.kroneckerMap (· * ·) pauliX (P_bus0 n)‖ :=
          norm_kroneckerMap_le _ _
      _ ≤ 1 * 1 := mul_le_mul hclkP hY (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hH_imp_norm : ‖H_imp_ferm‖ ≤ 2 * (k_ub : ℝ) ^ 8 + G_sum_ub := by
    rw [norm_isometry_conj_eq W_emb hW_iso H_imp]
    have hΔ_eq : Δω = Δω_ub := by dsimp only [Δω, Δω_ub]; rw [hm_eq]
    have hΔ_nn : 0 ≤ Δω_ub := by dsimp only [Δω_ub]; positivity
    have hP1n : ‖P1‖ ≤ 1 := by
      refine le_trans (schur_test_opNorm_le P1 (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
      · intro a; fin_cases a <;> simp [P1, Fin.sum_univ_two]
      · intro b; fin_cases b <;> simp [P1, Fin.sum_univ_two]
    have hjwNum1 : ∀ p : Fin (4 + 2 * n), ‖jwNum p‖ ≤ 1 := by
      intro p; rw [jwNum_eq_diagonal p]
      refine le_trans (schur_test_opNorm_le _ (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
      · intro a; rw [Finset.sum_eq_single a]
        · simp only [Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> norm_num
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b; rw [Finset.sum_eq_single b]
        · simp only [Matrix.diagonal_apply, ↓reduceIte]; split_ifs <;> norm_num
        · intro a _ hab; simp [hab]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hHtune_le : ∀ r : Fin M, ‖H_tune n Δω (j r)‖ ≤ 4 * ((n : ℝ) + 1) * Δω_ub := by
      intro r; rw [hΔ_eq]; unfold H_tune
      refine le_trans (norm_sum_le _ _) ?_
      calc ∑ α : Fin 2, ‖∑ s : Fin 2, ((((j r α).1 + 1 : ℕ) : ℝ) * Δω_ub : ℂ) • jwNum (busMode n α s)‖
          ≤ ∑ _α : Fin 2, 2 * ((n : ℝ) + 1) * Δω_ub := by
            refine Finset.sum_le_sum fun α _ => le_trans (norm_sum_le _ _) ?_
            calc ∑ s : Fin 2, _ ≤ ∑ _s : Fin 2, ((n : ℝ) + 1) * Δω_ub := by
                  refine Finset.sum_le_sum fun s _ => ?_
                  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_natCast, Complex.norm_real,
                    Real.norm_of_nonneg hΔ_nn]
                  have hjle : (((j r α).1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
                    have hnat : ((j r α).1 + 1 : ℕ) ≤ n := (j r α).2
                    have h' : (((j r α).1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
                    linarith
                  calc _ ≤ (((j r α).1 + 1 : ℕ) : ℝ) * Δω_ub * 1 :=
                        mul_le_mul_of_nonneg_left (hjwNum1 _) (by positivity)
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
      · have hg_ub_nn : 0 ≤ g_ub := le_trans (le_of_lt hg_pos) hg_le
        linarith
    have hclk_n : ‖H_clk‖ ≤ 2 * (k_ub : ℝ) ^ 8 := by
      have hJ_ub' : J ≤ (k_ub : ℝ) ^ 8 := hJ_ub
      calc ‖H_clk‖ ≤ ‖ringTightBinding L J‖ * ‖(1 : Matrix D D ℂ)‖ := norm_kroneckerMap_le _ _
        _ ≤ (2 * J) * 1 := mul_le_mul (norm_ringTightBinding_le hL (le_of_lt hJ_pos))
            (norm_unitary_le_one 1 (by simp)) (norm_nonneg _) (by positivity)
        _ = 2 * J := mul_one _
        _ ≤ 2 * (k_ub : ℝ) ^ 8 := by linarith
    have hsum_n : ‖∑ k : Fin (3 * M), Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)‖ ≤ G_sum_ub := by
      refine le_trans (norm_sum_le _ _) ?_
      calc ∑ k : Fin (3 * M), ‖Matrix.kroneckerMap (· * ·) (plateauProj (S k)) (G_imp k)‖
          ≤ ∑ k : Fin (3 * M), (4 * ((n : ℝ) + 1) * Δω_ub + g_ub) := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc _ ≤ ‖plateauProj (S k)‖ * ‖G_imp k‖ := norm_kroneckerMap_le _ _
              _ ≤ 1 * (4 * ((n : ℝ) + 1) * Δω_ub + g_ub) :=
                  mul_le_mul (norm_plateauProj_le (S k)) (hGk k) (norm_nonneg _) (by norm_num)
              _ = 4 * ((n : ℝ) + 1) * Δω_ub + g_ub := one_mul _
        _ = (3 * (M : ℝ)) * (4 * ((n : ℝ) + 1) * Δω_ub + g_ub) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        _ ≤ G_sum_ub := by
            dsimp only [G_sum_ub]; linarith [show (0 : ℝ) ≤ 16 * (n : ℝ) + 2 * (n : ℝ) * ((n : ℝ) + 1) * Δω_ub by positivity]
    exact le_trans (norm_add_le _ _) (add_le_add hclk_n hsum_n)
  -- Full fermionic Hamiltonian and exact correlator equality:
  set H_tot_ferm := H_imp_ferm + H_hyb_ferm c n 1 + H_bath_ferm c n Δω
  have hH_tot_ferm_herm : H_tot_ferm.IsHermitian :=
    (hH_imp_ferm_herm.add (H_hyb_ferm_isHermitian c n 1)).add (H_bath_ferm_isHermitian c n Δω)
  have hH_tot_ferm_par : fermionParityMat (fermTotModes c n) * H_tot_ferm =
      H_tot_ferm * fermionParityMat (fermTotModes c n) := by
    dsimp only [H_tot_ferm]
    simp only [Matrix.mul_add, Matrix.add_mul, hH_imp_tot_par,
      H_hyb_ferm_comm_parity, H_bath_ferm_comm_parity]
  have hinter : H_tot_ferm * W_emb = W_emb * H_tot := by
    have h1 : H_imp_ferm * W_emb = W_emb * H_imp := by
      dsimp only [H_imp_ferm]
      rw [Matrix.mul_assoc, hW_iso, Matrix.mul_one]
    have h2 : H_hyb_ferm c n 1 * W_emb = W_emb * H_hyb_tot := by
      rw [H_hyb_ferm_eq_fockEmbedKron, fockEmbedKron_one_mul_fermFullEmbed]
    have h3 : H_bath_ferm c n Δω * W_emb = W_emb * H_bath_tot := by
      rw [H_bath_ferm_eq_fockEmbedKron, fockEmbedKron_one_mul_fermFullEmbed]
    dsimp only [H_tot_ferm, H_tot]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3]
  have htrace_eq :
      ((fockEvol H_tot_ferm T)ᴴ * A_ferm * fockEvol H_tot_ferm T * B_ferm).trace =
      ((fockEvol H_tot T)ᴴ * A_tot * fockEvol H_tot T * B_tot).trace :=
    isometry_trace_correlator_eq W_emb hW_iso H_tot_ferm H_tot hH_tot_ferm_herm hH_tot_herm
      hinter A_tot B_tot T
  -- Match the normalized correlator prefactor: `2^(2c + 5) * C_AB_ferm = 16 * L * C_AB`!
  have hcorr_eq :
      ((2 ^ (fermImpModes c - 1) : ℕ) : ℂ) *
        ((((2 ^ fermTotModes c n : ℕ) : ℝ) : ℂ)⁻¹ *
          ((fockEvol H_tot_ferm T)ᴴ * A_ferm * fockEvol H_tot_ferm T * B_ferm).trace) =
      (16 * (L : ℝ) : ℂ) *
        ((((L * Fintype.card D : ℕ) : ℝ) : ℂ)⁻¹ *
          ((fockEvol H_tot T)ᴴ * A_tot * fockEvol H_tot T * B_tot).trace) := by
    rw [htrace_eq]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    have hcardD : (Fintype.card D : ℕ) = 32 * 4 ^ n := by
      have h1 : Fintype.card D = 2 * 2 ^ (4 + 2 * n) := by
        simp [D, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rw [h1, pow_add, pow_mul]; norm_num; ring
    have hpow_tot : (2 ^ fermTotModes c n : ℕ) = 2 * 2 ^ (fermImpModes c - 1) * 4 ^ n := by
      have h1 : fermTotModes c n = 1 + (fermImpModes c - 1) + 2 * n := by
        unfold fermTotModes fermImpModes; omega
      rw [h1, pow_add, pow_add, pow_mul]; norm_num
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL)
    have h4n_ne : ((4 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have hp_ne : ((2 : ℂ) ^ (fermImpModes c - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hcardD, hpow_tot]
    push_cast
    field_simp [hL_ne, h4n_ne, hp_ne]
    ring
  refine ⟨m_Δ, g, L, c, W, J, T, H_imp_ferm, A_ferm, B_ferm,
    hm_pos, hg_pos, hL, hW, hJ_pos, hT_nn, rfl, hLc, hc_lt,
    fermImpModes_eq_two_mul_orb c, fermTotModes_eq_imp_add_bath c n, hdim_bound,
    hm_eq, hg_le, hL_ub, hW_ub, hJ_ub, hT_ub,
    hH_imp_ferm_herm, hA_ferm_herm, hB_ferm_herm,
    hH_imp_loc, hA_loc, hB_loc,
    hH_imp_imp_par, hH_imp_tot_par, hH_imp_cc_L, hH_imp_cc_R,
    hA_imp_par, hB_imp_par, hH_imp_bath_comm,
    hH_imp_norm, hA_norm, hB_norm,
    hH_tot_ferm_herm, hH_tot_ferm_par, ?_⟩
  dsimp only
  rw [hcorr_eq]
  exact hcorr

/-- **Concrete Non-Vacuous Witness for `theorem_seven_fermionic_orbital_closure`:**
    Instantiates the pure fermionic orbital Theorem 7 closure on a 2-qubit entangling
    circuit (`n = 2`, `M = 1`, `X ⊗ Z` gate, `θ = π/4`, `ε = 1/10`), verifying an explicit
    strictly impurity-local, strictly fermion-parity-even Hamiltonian on `fermImpModes c = 2(c + 3)`
    impurity modes + `4` bath modes with zero abstract registers and `≤ 1/10` DQC1 readout error. -/
theorem theorem_seven_fermionic_nonvacuous_witness :
    let j : Fin 1 → Fin 2 → Fin 2 := fun _ α => α
    let gates : Fin 1 → BusPauli2Q := fun _ => (.X, .Z)
    let θ : Fin 1 → ℝ := fun _ => Real.pi / 4
    ∃ (m_Δ : ℕ) (g : ℝ) (L c W : ℕ) (J T : ℝ)
      (H_imp_ferm A_ferm B_ferm :
        Matrix (Fin (fermTotModes c 2) → Bool) (Fin (fermTotModes c 2) → Bool) ℂ),
      0 < m_Δ ∧ 0 < g ∧ 0 < L ∧ 0 < W ∧ 0 < J ∧ 0 ≤ T ∧
      c = Nat.clog 2 L ∧ L ≤ 2 ^ c ∧ 2 ^ c < 2 * L ∧
      H_imp_ferm.IsHermitian ∧ A_ferm.IsHermitian ∧ B_ferm.IsHermitian ∧
      isImpurityLocal c 2 H_imp_ferm ∧
      isImpurityLocal c 2 A_ferm ∧
      isImpurityLocal c 2 B_ferm ∧
      impFermionParity c 2 * H_imp_ferm = H_imp_ferm * impFermionParity c 2 ∧
      fermionParityMat (fermTotModes c 2) * H_imp_ferm =
        H_imp_ferm * fermionParityMat (fermTotModes c 2) ∧
      clockCleanFermionParity c 2 * H_imp_ferm = H_imp_ferm ∧
      ‖A_ferm‖ ≤ 1 ∧ ‖B_ferm‖ ≤ 1 ∧
      let Δω : ℝ := 4 * (m_Δ : ℝ)
      let H_tot_ferm := H_imp_ferm + H_hyb_ferm c 2 1 + H_bath_ferm c 2 Δω
      H_tot_ferm.IsHermitian ∧
      fermionParityMat (fermTotModes c 2) * H_tot_ferm =
        H_tot_ferm * fermionParityMat (fermTotModes c 2) ∧
      let C_AB_ferm : ℂ := (((2 ^ fermTotModes c 2 : ℕ) : ℝ) : ℂ)⁻¹ *
        ((fockEvol H_tot_ferm T)ᴴ * A_ferm * fockEvol H_tot_ferm T * B_ferm).trace
      let U_bath := gateProd 1 (fun r =>
        fockEvol ((busBathSwap 2 (j r))ᴴ * busPauli2QMat 2 (gates r) * busBathSwap 2 (j r)) (θ r))
      ‖((2 ^ (fermImpModes c - 1) : ℕ) : ℂ) * C_AB_ferm -
        ((((U_bath * P_bus0 2).trace.re / (4 : ℝ) ^ 2 : ℝ) : ℂ))‖ ≤ 1 / 10 := by
  intro j gates θ
  have hj : ∀ r : Fin 1, j r 0 ≠ j r 1 := fun _ => by decide
  have hθ : ∀ r : Fin 1, 0 ≤ θ r := fun _ => by dsimp only [θ]; positivity
  obtain ⟨m_Δ, g, L, c, W, J, T, H_imp_ferm, A_ferm, B_ferm,
    hm_pos, hg_pos, hL, hW, hJ_pos, hT_nn, hc_eq, hLc, hc_lt, _, _, _,
    _, _, _, _, _, _,
    hH_herm, hA_herm, hB_herm, hH_loc, hA_loc, hB_loc,
    hH_imp_par, hH_tot_par, hH_cc_L, _, _, _, _,
    _, hA_norm, hB_norm, hTot_herm, hTot_par, hcorr⟩ :=
    theorem_seven_fermionic_orbital_closure 2 1 (by norm_num) j hj gates θ hθ (ε := 1 / 10) (by norm_num)
  exact ⟨m_Δ, g, L, c, W, J, T, H_imp_ferm, A_ferm, B_ferm,
    hm_pos, hg_pos, hL, hW, hJ_pos, hT_nn, hc_eq, hLc, hc_lt,
    hH_herm, hA_herm, hB_herm, hH_loc, hA_loc, hB_loc,
    hH_imp_par, hH_tot_par, hH_cc_L, hA_norm, hB_norm, hTot_herm, hTot_par, hcorr⟩

end ImpurityComplexity
