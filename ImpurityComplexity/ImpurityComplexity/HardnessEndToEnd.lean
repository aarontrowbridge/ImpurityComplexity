import ImpurityComplexity.HardnessFockAssembly
import ImpurityComplexity.HardnessPerturbative

/-!
# Discharged End-to-End Fock-Space Assembly for Theorems 7 and 8

This module discharges the three previously abstract hypotheses of
`theorem_seven_fock_assembly` and `theorem_eight_fock_assembly` (`HardnessFockAssembly.lean`)
directly from the concrete Hermitian Fock-space Hamiltonian and companion perturbative theorems:

1. `fockEvol_eigenvec_exact`: If `H *ᵥ ψ = E₀ • ψ`, then `fockEvol H t *ᵥ ψ = e^{-i E₀ t} • ψ`
   identically. In Theorem 8, exact Fermi-sea annihilation `W *ᵥ ψ = 0` therefore discharges
   `hgs_drift` with `ε_gs = 0`.
2. `gibbs_ground_state_psd_gap`: For a diagonal dressed quadratic Fock Hamiltonian
   `H₀ = diagonal E` with unique ground configuration `i₀` (`E i₀ = E₀`) and gap `Δ ≥ 0`
   to all `i ≠ i₀`, proves `(gibbs H₀ β - p • |e_{i₀}⟩⟨e_{i₀}|).PosSemidef` unconditionally
   with `1 - p ≤ (card n - 1) * exp(-β Δ)` (discharging `hdiff_psd`).
3. `rwa_per_gate_fock_error`: Connects `rwa_schrieffer_wolff_evolution_bound`
   (`HardnessPerturbative.lean`) directly to `fockEvol`, discharging `herr`.
4. `theorem_seven_rwa_fock_assembly`: End-to-end Theorem 7 (`DQC1`) assembly with per-step
   Schrieffer–Wolff RWA error discharged directly from `[H0 j, S j] = W_off j`.
5. `theorem_eight_rwa_fock_assembly`: End-to-end Theorem 8 (`BQP`) assembly discharging
   `hdiff_psd`, `hgs_drift` (`ε_gs = 0`), and `herr` simultaneously.
-/

namespace ImpurityComplexity

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Section 1: Exact eigenvector evolution (discharging `hgs_drift` with `ε_gs = 0`) -/

section EigenvecEvol

private lemma mulVec_pow_eigenvec (M : Matrix n n ℂ) (v : n → ℂ) (c : ℂ)
    (hv : M *ᵥ v = c • v) : ∀ k : ℕ, (M ^ k) *ᵥ v = (c ^ k) • v
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
      mulVec_pow_eigenvec M v c hv k, smul_smul, pow_succ']

private lemma exp_smul_mulVec_eigenvec (H : Matrix n n ℂ) (v : n → ℂ) (z c : ℂ)
    (hv : H *ᵥ v = c • v) :
    (NormedSpace.exp (z • H)) *ᵥ v = Complex.exp (z * c) • v := by
  have hL : ∀ k : ℕ, ((z • H) ^ k) *ᵥ v = ((z * c) ^ k) • v := by
    intro k
    rw [smul_pow, Matrix.smul_mulVec, mulVec_pow_eigenvec H v c hv k, smul_smul, mul_pow]
  have hsum_mat : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (z • H) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℂ) (z • H))
  let f : Matrix n n ℂ →L[ℂ] (n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M *ᵥ v
        map_add' := fun A B => Matrix.add_mulVec A B v
        map_smul' := fun a A => Matrix.smul_mulVec a A v }
  have hexp_mat : NormedSpace.exp (z • H) = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (z • H) ^ k :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) (z • H)
  have hmul_tsum : (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (z • H) ^ k) *ᵥ v =
      ∑' k : ℕ, (((k.factorial : ℂ)⁻¹) • (z • H) ^ k) *ᵥ v :=
    f.map_tsum hsum_mat
  have hterm : ∀ k : ℕ, (((k.factorial : ℂ)⁻¹) • (z • H) ^ k) *ᵥ v =
      (((z * c) ^ k / (k.factorial : ℂ))) • v := by
    intro k
    rw [Matrix.smul_mulVec, hL k, smul_smul, div_eq_inv_mul]
  have hsum_c : Summable (fun k : ℕ => (z * c) ^ k / (k.factorial : ℂ)) := by
    refine (NormedSpace.expSeries_summable (𝕂 := ℂ) (z * c)).congr fun k => ?_
    rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, div_eq_inv_mul]
  have hexp_c : Complex.exp (z * c) = ∑' k : ℕ, (z * c) ^ k / (k.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp_mat, hmul_tsum]
  simp_rw [hterm]
  rw [hexp_c]
  let g : ℂ →L[ℂ] (n → ℂ) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v
  simpa [g] using (g.map_tsum hsum_c).symm

/-- Exact Fock-space evolution of an eigenstate `ψ` of `H` (`H *ᵥ ψ = E₀ • ψ`):
    `fockEvol H t *ᵥ ψ = exp(-i E₀ t) • ψ`. -/
theorem fockEvol_eigenvec_exact (H : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) (E₀ t : ℝ)
    (hψ : H *ᵥ ψ.ofLp = (E₀ : ℂ) • ψ.ofLp) :
    Matrix.toEuclideanLin (fockEvol H t) ψ = Complex.exp (-I * ((E₀ * t : ℝ) : ℂ)) • ψ := by
  ext i
  change (fockEvol H t *ᵥ ψ.ofLp) i = (Complex.exp (-I * ((E₀ * t : ℝ) : ℂ)) • ψ.ofLp) i
  have hfock : fockEvol H t = NormedSpace.exp ((-(I * (t : ℂ))) • H) := by
    unfold fockEvol heat
    rw [smul_neg, ← neg_smul]
  have harg : -(I * (t : ℂ)) * (E₀ : ℂ) = -I * ((E₀ * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [hfock, exp_smul_mulVec_eigenvec H ψ.ofLp (-(I * (t : ℂ))) (E₀ : ℂ) hψ, harg]

end EigenvecEvol

/-! ## Section 2: Diagonal dressed Fock Hamiltonian Gibbs gap (discharging `hdiff_psd`) -/

section DiagonalGibbsGap

/-- Standard basis vector `|e_{i₀}⟩` in `EuclideanSpace ℂ n`. -/
def fockBasisVec (i₀ : n) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 (fun i : n => if i = i₀ then (1 : ℂ) else 0)

lemma norm_fockBasisVec (i₀ : n) : ‖fockBasisVec i₀‖ = 1 := by
  have hsq : ‖fockBasisVec i₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ i : n, ‖(fockBasisVec i₀) i‖ ^ 2 = if i = i₀ then (1 : ℝ) else 0 := by
      intro i
      by_cases hi : i = i₀ <;> simp [fockBasisVec, hi]
    simp [h1]
  nlinarith [norm_nonneg (fockBasisVec i₀)]

omit [Fintype n] in
lemma rankOneProj_fockBasisVec (i₀ : n) :
    rankOneProj (fockBasisVec i₀) = Matrix.diagonal (fun i : n => if i = i₀ then (1 : ℂ) else 0) := by
  ext i j
  simp only [rankOneProj, Matrix.of_apply, fockBasisVec, Matrix.diagonal_apply]
  by_cases hi : i = i₀ <;> by_cases hj : j = i₀
  · subst hi; subst hj; simp
  · subst hi; simp [hj, Ne.symm hj]
  · subst hj; simp [hi]
  · by_cases hij : i = j <;> simp [hi, hj, hij]

lemma diagonal_mulVec_fockBasisVec (E : n → ℝ) (i₀ : n) :
    Matrix.diagonal (fun i : n => (E i : ℂ)) *ᵥ (fockBasisVec i₀).ofLp =
      (E i₀ : ℂ) • (fockBasisVec i₀).ofLp := by
  ext i
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, fockBasisVec]
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi]

private lemma exp_diagonal_eq (d : n → ℂ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hpow : ∀ k : ℕ, (Matrix.diagonal d) ^ k = Matrix.diagonal (fun i => (d i) ^ k) := by
    intro k
    induction k with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ k ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; rfl
  have hterm : ∀ k : ℕ, ((k.factorial : ℂ)⁻¹) • (Matrix.diagonal d) ^ k =
      Matrix.diagonal (fun i => (d i) ^ k / (k.factorial : ℂ)) := by
    intro k
    rw [hpow k]
    ext i j
    by_cases h : i = j
    · subst h; simp [div_eq_inv_mul]
    · simp [h]
  simp_rw [hterm]
  ext i j
  have hsum : Summable (fun k : ℕ => Matrix.diagonal (fun l => (d l) ^ k / (k.factorial : ℂ))) := by
    have hs := NormedSpace.expSeries_summable (𝕂 := ℂ) (Matrix.diagonal d)
    refine hs.congr fun k => ?_
    rw [NormedSpace.expSeries_apply_eq, ← hterm k]
  let ev : Matrix n n ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hev := ev.map_tsum hsum
  change (∑' k : ℕ, Matrix.diagonal (fun l => (d l) ^ k / (k.factorial : ℂ))) i j = _
  rw [show (∑' k : ℕ, Matrix.diagonal (fun l => (d l) ^ k / (k.factorial : ℂ))) i j =
      ∑' k : ℕ, (Matrix.diagonal (fun l => (d l) ^ k / (k.factorial : ℂ))) i j from hev]
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  · simp [Matrix.diagonal_apply_ne _ h]

/-- Unconditional Gibbs ground-state PSD bound for a diagonal dressed quadratic Fock
    Hamiltonian `H₀ = diagonal E` with unique ground state `i₀` (`E i₀ = E₀`) and spectral
    gap `Δ ≥ 0` to all `i ≠ i₀`:
    `∃ p ≤ 1, (gibbs H₀ β - p • |e_{i₀}⟩⟨e_{i₀}|).PosSemidef ∧ 1 - p ≤ (card n - 1) * exp(-β Δ)`. -/
theorem gibbs_ground_state_psd_gap [Nonempty n] (E : n → ℝ) (i₀ : n) {β Δ : ℝ}
    (hβ : 0 ≤ β) (hgap : ∀ i : n, i ≠ i₀ → E i₀ + Δ ≤ E i) :
    let H₀ : Matrix n n ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    ∃ p : ℝ, p ≤ 1 ∧
      (gibbs H₀ β - (p : ℂ) • rankOneProj (fockBasisVec i₀)).PosSemidef ∧
      1 - p ≤ ((Fintype.card n - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) := by
  intro H₀
  have hheat : heat H₀ (β : ℂ) = Matrix.diagonal (fun i : n => (Real.exp (-(β * E i)) : ℂ)) := by
    unfold heat
    have hsmul : (β : ℂ) • (-H₀) = Matrix.diagonal (fun i : n => ((-(β * E i) : ℝ) : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [H₀]
      · simp [H₀, h]
    rw [hsmul, exp_diagonal_eq]
    congr 1; ext i
    exact (Complex.ofReal_exp (-(β * E i))).symm
  set Z : ℝ := ∑ i : n, Real.exp (-(β * E i)) with hZdef
  have hZ_eq : partitionFn H₀ β = (Z : ℂ) := by
    unfold partitionFn
    rw [hheat, Matrix.trace_diagonal, Complex.ofReal_sum]
  have hZ_pos : 0 < Z := by
    have hterm : 0 < Real.exp (-(β * E i₀)) := Real.exp_pos _
    have hle : Real.exp (-(β * E i₀)) ≤ Z :=
      Finset.single_le_sum (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i₀)
    linarith
  set p : ℝ := Real.exp (-(β * E i₀)) / Z with hpdef
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [hpdef, div_le_one hZ_pos]
    exact Finset.single_le_sum (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i₀)
  · have hdiff_diag : gibbs H₀ β - (p : ℂ) • rankOneProj (fockBasisVec i₀) =
        Matrix.diagonal (fun i : n =>
          if i = i₀ then (0 : ℂ) else ((Real.exp (-(β * E i)) / Z : ℝ) : ℂ)) := by
      unfold gibbs
      rw [hheat, hZ_eq, rankOneProj_fockBasisVec]
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = i₀
        · subst hi
          simp [hpdef, div_eq_inv_mul]
        · simp [hi, div_eq_inv_mul]
      · simp [hij]
    rw [hdiff_diag, Matrix.posSemidef_diagonal_iff]
    intro i
    by_cases hi : i = i₀
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      exact_mod_cast div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)
  · have hZ_split : Z = Real.exp (-(β * E i₀)) + ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(β * E i)) := by
      rw [hZdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h1mp : 1 - p = (∑ i ∈ Finset.univ.erase i₀, Real.exp (-(β * E i))) / Z := by
      rw [hpdef]
      field_simp [ne_of_gt hZ_pos]
      linarith [hZ_split]
    rw [h1mp]
    have hnum : ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(β * E i)) ≤
        ((Fintype.card n - 1 : ℕ) : ℝ) * (Real.exp (-(β * E i₀)) * Real.exp (-(β * Δ))) := by
      have hterm : ∀ i ∈ Finset.univ.erase i₀,
          Real.exp (-(β * E i)) ≤ Real.exp (-(β * E i₀)) * Real.exp (-(β * Δ)) := by
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hgi := hgap i hne
        nlinarith
      calc ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(β * E i))
          ≤ ∑ _i ∈ Finset.univ.erase i₀, (Real.exp (-(β * E i₀)) * Real.exp (-(β * Δ))) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase i₀).card : ℝ) * (Real.exp (-(β * E i₀)) * Real.exp (-(β * Δ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card n - 1 : ℕ) : ℝ) * (Real.exp (-(β * E i₀)) * Real.exp (-(β * Δ))) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    have hZ_ge : Real.exp (-(β * E i₀)) ≤ Z :=
      Finset.single_le_sum (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i₀)
    have hpos0 : 0 < Real.exp (-(β * E i₀)) := Real.exp_pos _
    calc (∑ i ∈ Finset.univ.erase i₀, Real.exp (-(β * E i))) / Z
        ≤ (∑ i ∈ Finset.univ.erase i₀, Real.exp (-(β * E i))) / Real.exp (-(β * E i₀)) :=
          div_le_div_of_nonneg_left
            (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) hpos0 hZ_ge
      _ ≤ (((Fintype.card n - 1 : ℕ) : ℝ) * (Real.exp (-(β * E i₀)) * Real.exp (-(β * Δ)))) /
            Real.exp (-(β * E i₀)) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hpos0)
      _ = ((Fintype.card n - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) := by
          field_simp [ne_of_gt hpos0]

end DiagonalGibbsGap

/-! ## Section 3: Discharged RWA + Fock-space assembly for Theorems 7 and 8 -/

section DischargedAssembly

/-- Bridge from `rwa_schrieffer_wolff_evolution_bound` (`HardnessPerturbative.lean`)
    to `fockEvol`: for Hermitian `H0, W_res, W_off` and Schrieffer–Wolff generator `S`
    satisfying `H0 * S - S * H0 = W_off`,
    `‖fockEvol (H0 + W_res + W_off) t - fockEvol (H0 + W_res) t‖ ≤ 2 ‖S‖ + t (‖[W_res, S]‖ + ‖S W_off‖)`. -/
theorem rwa_per_gate_fock_error
    (H0 W_res W_off S : Matrix n n ℂ)
    (hH0 : H0.IsHermitian) (hWr : W_res.IsHermitian) (hWo : W_off.IsHermitian)
    (hSW : H0 * S - S * H0 = W_off) {t : ℝ} (ht : 0 ≤ t) :
    ‖fockEvol (H0 + W_res + W_off) t - fockEvol (H0 + W_res) t‖ ≤
      2 * ‖S‖ + t * (‖W_res * S - S * W_res‖ + ‖S * W_off‖) := by
  have hf : ∀ M : Matrix n n ℂ, fockEvol M t = NormedSpace.exp ((-(I * (t : ℂ))) • M) := by
    intro M; unfold fockEvol heat; rw [smul_neg, ← neg_smul]
  rw [hf, hf]
  exact rwa_schrieffer_wolff_evolution_bound H0 W_res W_off S hH0.eq hWr.eq hWo.eq hSW ht

/-- **Discharged Theorem 7 (End-to-end RWA + Fock-space assembly):**
    Discharges the per-gate error hypothesis of `theorem_seven_fock_assembly` directly from
    per-step Schrieffer–Wolff decompositions `H = H0 j + W_res j + W_off j` with
    `H0 j * S j - S j * H0 j = W_off j`, bounding the actual infinite-temperature Fock-space
    correlator readout against the ideal `M`-gate `DQC1` circuit `gateProd M (fun j => fockEvol (H0 j + W_res j) (t j))`. -/
theorem theorem_seven_rwa_fock_assembly [Nonempty n]
    (H A B : Matrix n n ℂ) (hH : H.IsHermitian) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {M : ℕ} (t : Fin M → ℝ) (ht : ∀ j, 0 ≤ t j)
    (H0 W_res W_off S : Fin M → Matrix n n ℂ)
    (hH0 : ∀ j, (H0 j).IsHermitian) (hWr : ∀ j, (W_res j).IsHermitian)
    (hWo : ∀ j, (W_off j).IsHermitian)
    (hdecomp : ∀ j, H = H0 j + W_res j + W_off j)
    (hSW : ∀ j, H0 j * S j - S j * H0 j = W_off j) :
    let T := ∑ j : Fin M, t j
    let V : Fin M → Matrix n n ℂ := fun j => fockEvol (H0 j + W_res j) (t j)
    let c_exact := ((Fintype.card n : ℂ)⁻¹) * ((fockEvol H T)ᴴ * A * fockEvol H T * B).trace
    let τ_ideal := ((Fintype.card n : ℂ)⁻¹) * ((gateProd M V)ᴴ * A * gateProd M V * B).trace
    |(1 + c_exact.re) / 2 - (1 + τ_ideal.re) / 2| ≤
      ∑ j : Fin M, (2 * ‖S j‖ + t j * (‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖)) := by
  intro T V c_exact τ_ideal
  refine theorem_seven_fock_assembly H A B hH hA hB t V
    (fun j => 2 * ‖S j‖ + t j * (‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖))
    (fun j => fockEvol_unitary_left (H0 j + W_res j) ((hH0 j).add (hWr j)) (t j))
    (fun j => by
      rw [hdecomp j]
      exact rwa_per_gate_fock_error (H0 j) (W_res j) (W_off j) (S j)
        (hH0 j) (hWr j) (hWo j) (hSW j) (ht j))

/-- **Discharged Theorem 8 (End-to-end Gibbs + Fermi-sea + RWA + Fock-space assembly):**
    Discharges all three previously abstract hypotheses of `theorem_eight_fock_assembly`
    simultaneously:
    - `hdiff_psd` is proved from `gibbs_ground_state_psd_gap` on the dressed quadratic
      Hamiltonian `H₀ = diagonal E` with spectral gap `Δ`;
    - `hgs_drift` is proved with `ε_gs = 0` from `fockEvol_eigenvec_exact` and exact
      Fermi-sea annihilation `W *ᵥ |e_{i₀}⟩ = 0`;
    - `herr` is proved from `rwa_per_gate_fock_error` via per-step Schrieffer–Wolff
      generators `S j` satisfying `H_diag j * S j - S j * H_diag j = W_off j`. -/
theorem theorem_eight_rwa_fock_assembly [Nonempty n]
    (E : n → ℝ) (i₀ : n) {β Δ : ℝ} (hβ : 0 ≤ β)
    (hgap : ∀ i : n, i ≠ i₀ → E i₀ + Δ ≤ E i)
    (W A B : Matrix n n ℂ) (hW : W.IsHermitian) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hW_ann : W *ᵥ (fockBasisVec i₀).ofLp = 0)
    {M : ℕ} (t : Fin M → ℝ) (ht : ∀ j, 0 ≤ t j)
    (H_diag W_res W_off S : Fin M → Matrix n n ℂ)
    (hHd : ∀ j, (H_diag j).IsHermitian) (hWr : ∀ j, (W_res j).IsHermitian)
    (hWo : ∀ j, (W_off j).IsHermitian)
    (hdecomp : ∀ j, Matrix.diagonal (fun i => (E i : ℂ)) + W = H_diag j + W_res j + W_off j)
    (hSW : ∀ j, H_diag j * S j - S j * H_diag j = W_off j)
    (Q : Fin (M + 1) → Matrix n n ℂ)
    (hQnorm : ∀ j : Fin M, ‖Q j.castSucc‖ ≤ 1)
    (hQcomm : ∀ j : Fin M,
      fockEvol (H_diag j + W_res j) (t j) * Q j.castSucc =
        Q j.succ * fockEvol (H_diag j + W_res j) (t j))
    (hQinit : Matrix.toEuclideanLin (Q 0) (Matrix.toEuclideanLin B (fockBasisVec i₀)) =
      Matrix.toEuclideanLin B (fockBasisVec i₀)) :
    let H₀ : Matrix n n ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let H := H₀ + W
    let T := ∑ j : Fin M, t j
    let V : Fin M → Matrix n n ℂ := fun j => fockEvol (H_diag j + W_res j) (t j)
    let G_meas := (gibbs H β * ((fockEvol H T)ᴴ * A * fockEvol H T * B)).trace
    let A_ideal := Complex.exp (I * ((E i₀ * T : ℝ) : ℂ)) *
      @inner ℂ _ _ (fockBasisVec i₀) (Matrix.toEuclideanLin (A * gateProd M V * B) (fockBasisVec i₀))
    ‖G_meas - A_ideal‖ ≤
      2 * β * ‖W‖ +
      2 * ((Fintype.card n - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) +
      ∑ j : Fin M, (2 * ‖S j‖ + t j * (‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖)) := by
  intro H₀ H T V G_meas A_ideal
  have hH₀ : H₀.IsHermitian := by
    simp [H₀, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  obtain ⟨p, hp1, hdiff_psd, h1mp⟩ := gibbs_ground_state_psd_gap E i₀ hβ hgap
  have hH_eig : H *ᵥ (fockBasisVec i₀).ofLp = (E i₀ : ℂ) • (fockBasisVec i₀).ofLp := by
    simp only [H, Matrix.add_mulVec, hW_ann, add_zero]
    exact diagonal_mulVec_fockBasisVec E i₀
  have hgs_exact : Matrix.toEuclideanLin (fockEvol H T) (fockBasisVec i₀) =
      Complex.exp (-I * ((E i₀ * T : ℝ) : ℂ)) • fockBasisVec i₀ :=
    fockEvol_eigenvec_exact H (fockBasisVec i₀) (E i₀) T hH_eig
  have hgs_drift : ‖Matrix.toEuclideanLin (fockEvol (H₀ + W) (∑ j, t j)) (fockBasisVec i₀) -
      Complex.exp (-I * ((E i₀ * ∑ j, t j : ℝ) : ℂ)) • fockBasisVec i₀‖ ≤ 0 := by
    have hsub : Matrix.toEuclideanLin (fockEvol H T) (fockBasisVec i₀) -
        Complex.exp (-I * ((E i₀ * T : ℝ) : ℂ)) • fockBasisVec i₀ = 0 := by
      rw [hgs_exact, sub_self]
    change ‖Matrix.toEuclideanLin (fockEvol H T) (fockBasisVec i₀) -
        Complex.exp (-I * ((E i₀ * T : ℝ) : ℂ)) • fockBasisVec i₀‖ ≤ 0
    rw [hsub, norm_zero]
  have herr : ∀ j : Fin M,
      ‖(fockEvol (H₀ + W) (t j) - V j) * Q j.castSucc‖ ≤
        2 * ‖S j‖ + t j * (‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖) := by
    intro j
    have hstep := rwa_per_gate_fock_error (H_diag j) (W_res j) (W_off j) (S j)
      (hHd j) (hWr j) (hWo j) (hSW j) (ht j)
    calc ‖(fockEvol (H₀ + W) (t j) - V j) * Q j.castSucc‖
        ≤ ‖fockEvol (H₀ + W) (t j) - V j‖ * ‖Q j.castSucc‖ := norm_mul_le _ _
      _ ≤ ‖fockEvol (H₀ + W) (t j) - V j‖ * 1 :=
          mul_le_mul_of_nonneg_left (hQnorm j) (norm_nonneg _)
      _ = ‖fockEvol (H₀ + W) (t j) - V j‖ := mul_one _
      _ ≤ 2 * ‖S j‖ + t j * (‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖) := by
          have heq : fockEvol (H₀ + W) (t j) = fockEvol (H_diag j + W_res j + W_off j) (t j) :=
            congrArg (fun M => fockEvol M (t j)) (hdecomp j)
          rw [heq]
          exact hstep
  have hmain : ‖G_meas - A_ideal‖ ≤
      2 * β * ‖W‖ + 2 * (1 - p) + 0 +
      ∑ j : Fin M, (2 * ‖S j‖ + t j * (‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖)) :=
    theorem_eight_fock_assembly H₀ W A B hH₀ hW hA hB hβ hp1
      (fockBasisVec i₀) (norm_fockBasisVec i₀) hdiff_psd t V Q
      (fun j => 2 * ‖S j‖ + t j * (‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖))
      (fun j => fockEvol_unitary_left (H_diag j + W_res j) ((hHd j).add (hWr j)) (t j))
      hQcomm hQinit herr hgs_drift
  have hbound : 2 * (1 - p) ≤ 2 * (((Fintype.card n - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ))) :=
    mul_le_mul_of_nonneg_left h1mp (by norm_num)
  calc ‖G_meas - A_ideal‖
      ≤ 2 * β * ‖W‖ + 2 * (1 - p) + 0 +
          ∑ j : Fin M, (2 * ‖S j‖ + t j * (‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖)) :=
        hmain
    _ ≤ 2 * β * ‖W‖ + 2 * ((Fintype.card n - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ)) +
          ∑ j : Fin M, (2 * ‖S j‖ + t j * (‖W_res j * S j - S j * W_res j‖ + ‖S j * W_off j‖)) := by
        linarith

end DischargedAssembly

end ImpurityComplexity
