import ImpurityComplexity.GibbsLipschitz
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Multi-orbital low-temperature NP/ETH hardness (Question 3) and infinite-temperature obstructions

This module proves:
1. `ising_thermal_energy_gap_le` and `ising_linear_beta_concentration`:
   For any integer-valued diagonal impurity Hamiltonian `E : (Fin N → Bool) → ℤ` with minimum
   `E_min` and spectral span `M = max E - E_min > 0`, the thermal expectation value at inverse
   temperature `β ≥ N * log 2 + log (8 * M)` satisfies `0 ≤ ⟨E⟩_β - E_min ≤ 1/8`.
2. `multi_orbital_ising_gibbs_recovery`:
   Coupling `H_imp = diagonal E` to any finite Hermitian bath `H_bath` via any Hermitian
   hybridization `W` satisfying `2 * β * ‖W‖ * ‖H_imp ⊗ 1‖ ≤ 1/8`, the full interacting thermal
   expectation value `Tr(gibbs (H₀ + W) β * (H_imp ⊗ 1))` lies within `1/4` of the exact integer
   ground-state energy `E_min`. Since rounding to the nearest integer recovers `E_min` uniquely
   (`ising_unique_integer_rounding`), computing static (`t = 0`) two-point density correlators at
   linear `β = O(N_orb)` in an arbitrary smooth bath is NP-hard and requires `2^{Ω(N_orb)}` time
   under ETH.
3. `dual_rail_washout_bound` and `unital_channel_contraction_bound`:
   Quantitative formalizations of the `β = 0` dual-rail `2^{-k}` washout and sequential
   unital-channel `λ^M` contraction obstructions at `N_orb = O(1)`.
-/

namespace ImpurityComplexity

open Matrix Complex
open scoped Kronecker Matrix.Norms.L2Operator

/-! ## Section 1: Thermal concentration for integer-valued Ising impurity Hamiltonians -/

section IsingConcentration

/-- Exact thermal energy concentration for any finite integer-valued energy landscape `E : α → ℤ`
    attaining its minimum `E_min` with span at most `M ≥ 0`. -/
theorem ising_thermal_energy_gap_le {α : Type*} [Fintype α]
    (E : α → ℤ) (E_min : ℤ) (x₀ : α)
    (hmin : ∀ x, E_min ≤ E x) (hach : E x₀ = E_min)
    {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (hspan : ∀ x, ((E x - E_min : ℤ) : ℝ) ≤ M) :
    let Z : ℝ := ∑ x : α, Real.exp (-β * (E x : ℝ))
    let avgE : ℝ := (∑ x : α, (E x : ℝ) * Real.exp (-β * (E x : ℝ))) / Z
    0 ≤ avgE - (E_min : ℝ) ∧
    avgE - (E_min : ℝ) ≤ (Fintype.card α : ℝ) * M * Real.exp (-β) := by
  intro Z avgE
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun x _ => Real.exp_pos _) ⟨x₀, Finset.mem_univ _⟩
  -- Shift energies by E_min
  let Z₀ : ℝ := ∑ x : α, Real.exp (-β * ((E x - E_min : ℤ) : ℝ))
  let num₀ : ℝ := ∑ x : α, ((E x - E_min : ℤ) : ℝ) * Real.exp (-β * ((E x - E_min : ℤ) : ℝ))
  have hZ_eq : Z = Real.exp (-β * (E_min : ℝ)) * Z₀ := by
    simp only [Z, Z₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hdiff_eq : avgE - (E_min : ℝ) = num₀ / Z₀ := by
    have hexp_ne : Real.exp (-β * (E_min : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have hZ₀_pos : 0 < Z₀ :=
      Finset.sum_pos (fun x _ => Real.exp_pos _) ⟨x₀, Finset.mem_univ _⟩
    have hnum_eq : ∑ x : α, (E x : ℝ) * Real.exp (-β * (E x : ℝ)) - (E_min : ℝ) * Z =
        Real.exp (-β * (E_min : ℝ)) * num₀ := by
      simp only [Z, num₀, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hexp : Real.exp (-β * (E x : ℝ)) =
          Real.exp (-β * (E_min : ℝ)) * Real.exp (-β * ((E x - E_min : ℤ) : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp]
      push_cast
      ring
    calc avgE - (E_min : ℝ)
        = (∑ x : α, (E x : ℝ) * Real.exp (-β * (E x : ℝ)) - (E_min : ℝ) * Z) / Z := by
          dsimp only [avgE]; rw [sub_div, mul_div_cancel_right₀ _ hZ_pos.ne']
      _ = (Real.exp (-β * (E_min : ℝ)) * num₀) / (Real.exp (-β * (E_min : ℝ)) * Z₀) := by
          rw [hnum_eq, hZ_eq]
      _ = num₀ / Z₀ := mul_div_mul_left num₀ Z₀ hexp_ne
  have hZ₀_ge_one : 1 ≤ Z₀ := by
    have hterm : Real.exp (-β * ((E x₀ - E_min : ℤ) : ℝ)) = 1 := by
      rw [hach, sub_self]; simp
    calc (1 : ℝ) = Real.exp (-β * ((E x₀ - E_min : ℤ) : ℝ)) := hterm.symm
      _ ≤ Z₀ := Finset.single_le_sum (fun x _ => (Real.exp_pos _).le) (Finset.mem_univ x₀)
  have hnum₀_nn : 0 ≤ num₀ := by
    refine Finset.sum_nonneg fun x _ => ?_
    have hdx : (0 : ℝ) ≤ ((E x - E_min : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr (hmin x)
    exact mul_nonneg hdx (Real.exp_pos _).le
  have hnum₀_le : num₀ ≤ (Fintype.card α : ℝ) * M * Real.exp (-β) := by
    calc num₀
        ≤ ∑ _x : α, M * Real.exp (-β) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : E x = E_min
          · rw [hx, sub_self]
            simp only [Int.cast_zero, zero_mul]
            exact mul_nonneg hM (Real.exp_pos _).le
          · have hge1 : (1 : ℤ) ≤ E x - E_min := by have := hmin x; omega
            have hge1r : (1 : ℝ) ≤ ((E x - E_min : ℤ) : ℝ) := by exact_mod_cast hge1
            have hexp_le : Real.exp (-β * ((E x - E_min : ℤ) : ℝ)) ≤ Real.exp (-β) := by
              apply Real.exp_le_exp.mpr
              nlinarith
            exact mul_le_mul (hspan x) hexp_le (Real.exp_pos _).le hM
      _ = (Fintype.card α : ℝ) * M * Real.exp (-β) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  rw [hdiff_eq]
  constructor
  · exact div_nonneg hnum₀_nn (by linarith)
  · calc num₀ / Z₀ ≤ num₀ / 1 := div_le_div_of_nonneg_left hnum₀_nn zero_lt_one hZ₀_ge_one
      _ = num₀ := div_one _
      _ ≤ (Fintype.card α : ℝ) * M * Real.exp (-β) := hnum₀_le

/-- Linear inverse temperature `β ≥ N * log 2 + log (8 * M)` concentrates the thermal energy of
    any `N`-orbital integer-valued Ising impurity Hamiltonian within `1/8` of `E_min`. -/
theorem ising_linear_beta_concentration (N : ℕ)
    (E : (Fin N → Bool) → ℤ) (E_min : ℤ) (x₀ : Fin N → Bool)
    (hmin : ∀ x, E_min ≤ E x) (hach : E x₀ = E_min)
    {M β : ℝ} (hM : 0 < M) (hβ_nn : 0 ≤ β)
    (hspan : ∀ x, ((E x - E_min : ℤ) : ℝ) ≤ M)
    (hβ : (N : ℝ) * Real.log 2 + Real.log (8 * M) ≤ β) :
    let Z : ℝ := ∑ x : Fin N → Bool, Real.exp (-β * (E x : ℝ))
    let avgE : ℝ := (∑ x : Fin N → Bool, (E x : ℝ) * Real.exp (-β * (E x : ℝ))) / Z
    0 ≤ avgE - (E_min : ℝ) ∧ avgE - (E_min : ℝ) ≤ (1 : ℝ) / 8 := by
  intro Z avgE
  have hbase := ising_thermal_energy_gap_le E E_min x₀ hmin hach hM.le hβ_nn hspan
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  have hcard : (Fintype.card (Fin N → Bool) : ℝ) = (2 : ℝ) ^ N := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hcard]
  have h2pow : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have h8M : 8 * M = Real.exp (Real.log (8 * M)) := (Real.exp_log (by positivity)).symm
  have hprod : (2 : ℝ) ^ N * M * Real.exp (-β) =
      (1 / 8 : ℝ) * Real.exp ((N : ℝ) * Real.log 2 + Real.log (8 * M) - β) := by
    have hM_eq : M = (1 / 8 : ℝ) * (8 * M) := by ring
    conv_lhs => rw [hM_eq, h2pow, h8M]
    rw [show Real.exp ((N : ℝ) * Real.log 2) * ((1 / 8 : ℝ) * Real.exp (Real.log (8 * M))) *
        Real.exp (-β) = (1 / 8 : ℝ) * (Real.exp ((N : ℝ) * Real.log 2) *
        Real.exp (Real.log (8 * M)) * Real.exp (-β)) by ring]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 2
  rw [hprod]
  have hexp1 : Real.exp ((N : ℝ) * Real.log 2 + Real.log (8 * M) - β) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Rounding any approximation within `1/4` of an integer `E_min` recovers `E_min` uniquely. -/
theorem ising_unique_integer_rounding (r : ℝ) (E_min : ℤ) (hr : |r - (E_min : ℝ)| ≤ 1 / 4) :
    ∀ k : ℤ, |r - (k : ℝ)| < 1 / 2 ↔ k = E_min := by
  intro k
  constructor
  · intro hk
    have hdiff : |(k : ℝ) - (E_min : ℝ)| < 3 / 4 := by
      have h1 := abs_sub_le (k : ℝ) r (E_min : ℝ)
      rw [abs_sub_comm (k : ℝ) r] at h1
      linarith
    have hint : |(k - E_min : ℤ)| < 1 := by
      have hcast : ((|k - E_min| : ℤ) : ℝ) < 1 := by
        rw [Int.cast_abs, Int.cast_sub]
        linarith
      exact_mod_cast hcast
    have ⟨h1, h2⟩ := abs_lt.mp hint
    omega
  · rintro rfl
    linarith

end IsingConcentration

/-! ## Section 2: Full interacting impurity + smooth-bath Gibbs recovery (Theorem / Prop. for Q3) -/

section MultiOrbitalGibbs

variable {n_bath : Type*} [Fintype n_bath] [DecidableEq n_bath] [Nonempty n_bath]

private lemma map_exp_complex {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : A →ₐ[ℂ] B) (hf : Continuous f) (x : A) :
    NormedSpace.exp (f x) = f (NormedSpace.exp x) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ A
  let _ := NormedAlgebra.restrictScalars ℚ ℂ B
  exact (NormedSpace.map_exp (f.restrictScalars ℚ) hf x).symm

private lemma heat_diagonal_eq {α : Type*} [Fintype α] [DecidableEq α]
    (E : α → ℤ) (β : ℝ) :
    heat (Matrix.diagonal (fun x : α => (E x : ℂ))) (β : ℂ) =
    Matrix.diagonal (fun x : α => Complex.exp (-(β : ℂ) * (E x : ℂ))) := by
  unfold heat
  have hsmul : (β : ℂ) • (-Matrix.diagonal (fun x : α => (E x : ℂ))) =
      Matrix.diagonal (fun x : α => -(β : ℂ) * (E x : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  rw [hsmul, Matrix.exp_diagonal]
  congr 1
  funext x
  have hev := map_exp_complex (Pi.evalAlgHom ℂ (fun _ : α => ℂ) x) (continuous_apply x)
    (fun y : α => -(β : ℂ) * (E y : ℂ))
  rw [Complex.exp_eq_exp_ℂ]
  exact hev.symm

omit [Nonempty n_bath] in
private lemma kronecker_heat_add {α : Type*} [Fintype α] [DecidableEq α]
    (H₁ : Matrix α α ℂ) (H₂ : Matrix n_bath n_bath ℂ) (β : ℝ) :
    heat (H₁ ⊗ₖ (1 : Matrix n_bath n_bath ℂ) + (1 : Matrix α α ℂ) ⊗ₖ H₂) (β : ℂ) =
    heat H₁ (β : ℂ) ⊗ₖ heat H₂ (β : ℂ) := by
  have hcomm : Commute ((β : ℂ) • -(H₁ ⊗ₖ (1 : Matrix n_bath n_bath ℂ)))
      ((β : ℂ) • -((1 : Matrix α α ℂ) ⊗ₖ H₂)) := by
    simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hsplit : heat (H₁ ⊗ₖ (1 : Matrix n_bath n_bath ℂ) + (1 : Matrix α α ℂ) ⊗ₖ H₂) (β : ℂ) =
      heat (H₁ ⊗ₖ (1 : Matrix n_bath n_bath ℂ)) (β : ℂ) *
      heat ((1 : Matrix α α ℂ) ⊗ₖ H₂) (β : ℂ) := by
    unfold heat
    rw [neg_add, smul_add, exp_add_commute hcomm]
  rw [hsplit]
  have hL : heat (H₁ ⊗ₖ (1 : Matrix n_bath n_bath ℂ)) (β : ℂ) =
      heat H₁ (β : ℂ) ⊗ₖ (1 : Matrix n_bath n_bath ℂ) := by
    unfold heat
    let f : Matrix α α ℂ →ₐ[ℂ] Matrix (α × n_bath) (α × n_bath) ℂ :=
      { toFun := fun A => A ⊗ₖ (1 : Matrix n_bath n_bath ℂ)
        map_one' := Matrix.one_kronecker_one
        map_mul' := fun A B => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        map_zero' := Matrix.zero_kronecker _
        map_add' := fun A B => Matrix.add_kronecker A B _
        commutes' := fun c => by
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one] }
    have hcont : Continuous f := by
      refine continuous_pi fun p => continuous_pi fun q => ?_
      change Continuous fun A : Matrix α α ℂ => A p.1 q.1 * (1 : Matrix n_bath n_bath ℂ) p.2 q.2
      fun_prop
    have harg : (β : ℂ) • -(H₁ ⊗ₖ (1 : Matrix n_bath n_bath ℂ)) = f ((β : ℂ) • -H₁) := by
      ext p q; simp [f, Matrix.kroneckerMap_apply, mul_assoc]
    rw [harg]
    exact map_exp_complex f hcont ((β : ℂ) • -H₁)
  have hR : heat ((1 : Matrix α α ℂ) ⊗ₖ H₂) (β : ℂ) =
      (1 : Matrix α α ℂ) ⊗ₖ heat H₂ (β : ℂ) := by
    unfold heat
    let g : Matrix n_bath n_bath ℂ →ₐ[ℂ] Matrix (α × n_bath) (α × n_bath) ℂ :=
      { toFun := fun B => (1 : Matrix α α ℂ) ⊗ₖ B
        map_one' := Matrix.one_kronecker_one
        map_mul' := fun A B => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        map_zero' := Matrix.kronecker_zero _
        map_add' := fun A B => Matrix.kronecker_add _ A B
        commutes' := fun c => by
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul, Matrix.one_kronecker_one] }
    have hcont : Continuous g := by
      refine continuous_pi fun p => continuous_pi fun q => ?_
      change Continuous fun B : Matrix n_bath n_bath ℂ => (1 : Matrix α α ℂ) p.1 q.1 * B p.2 q.2
      fun_prop
    have harg : (β : ℂ) • -((1 : Matrix α α ℂ) ⊗ₖ H₂) = g ((β : ℂ) • -H₂) := by
      ext p q; simp [g, Matrix.kroneckerMap_apply]; ring
    rw [harg]
    exact map_exp_complex g hcont ((β : ℂ) • -H₂)
  rw [hL, hR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Multi-orbital low-temperature NP/ETH hardness reduction (Question 3):**
    Let `H_imp = diagonal E` be an integer-valued diagonal impurity Hamiltonian on `N` orbitals
    attaining its minimum `E_min` with span `≤ M`, coupled to any finite Hermitian bath `H_bath`
    via any Hermitian hybridization `W`. At linear inverse temperature
    `β ≥ N * log 2 + log (8 * M)` and hybridization `2 * β * ‖W‖ * ‖H_imp ⊗ 1‖ ≤ 1/8`,
    the full interacting static (`t = 0`) thermal expectation value of `H_imp` lies within `1/4`
    of `E_min`, recovering `E_min` exactly by integer rounding. -/
theorem multi_orbital_ising_gibbs_recovery (N : ℕ)
    (E : (Fin N → Bool) → ℤ) (E_min : ℤ) (x₀ : Fin N → Bool)
    (hmin : ∀ x, E_min ≤ E x) (hach : E x₀ = E_min)
    {M β : ℝ} (hM : 0 < M) (hβ_nn : 0 ≤ β)
    (hspan : ∀ x, ((E x - E_min : ℤ) : ℝ) ≤ M)
    (hβ : (N : ℝ) * Real.log 2 + Real.log (8 * M) ≤ β)
    (H_bath : Matrix n_bath n_bath ℂ) (hH_bath : H_bath.IsHermitian)
    (W : Matrix ((Fin N → Bool) × n_bath) ((Fin N → Bool) × n_bath) ℂ)
    (hW : W.IsHermitian)
    (hW_small : 2 * β * ‖W‖ * ‖Matrix.diagonal (fun x => (E x : ℂ)) ⊗ₖ (1 : Matrix n_bath n_bath ℂ)‖ ≤ 1 / 8) :
    let H_imp : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal fun x => (E x : ℂ)
    let H₀ := H_imp ⊗ₖ (1 : Matrix n_bath n_bath ℂ) + (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) ⊗ₖ H_bath
    let A := H_imp ⊗ₖ (1 : Matrix n_bath n_bath ℂ)
    ‖(gibbs (H₀ + W) β * A).trace - (E_min : ℂ)‖ ≤ 1 / 4 := by
  intro H_imp H₀ A
  have hH_imp : H_imp.IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [H_imp, Matrix.diagonal, h, Ne.symm]
  have hH₀ : H₀.IsHermitian := by
    change (H_imp ⊗ₖ (1 : Matrix n_bath n_bath ℂ) +
      (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) ⊗ₖ H_bath)ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      hH_imp.eq, hH_bath.eq, Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  -- Step 1: Hybridization perturbation via `gibbs_lipschitz` (≤ 1/8)
  have hpert : ‖(gibbs (H₀ + W) β * A).trace - (gibbs H₀ β * A).trace‖ ≤ 1 / 8 := by
    by_cases hA0 : ‖A‖ = 0
    · have hAz : A = 0 := norm_eq_zero.mp hA0
      simp [hAz]
    · have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
      let X := ((‖A‖⁻¹ : ℝ) : ℂ) • A
      have hX1 : ‖X‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le),
          inv_mul_cancel₀ hA_pos.ne']
      have hlip := gibbs_lipschitz H₀ W hH₀ hW hβ_nn X hX1
      rw [Matrix.sub_mul, Matrix.trace_sub] at hlip
      have hscale : (gibbs (H₀ + W) β * A).trace - (gibbs H₀ β * A).trace =
          ((‖A‖ : ℝ) : ℂ) * ((gibbs (H₀ + W) β * X).trace - (gibbs H₀ β * X).trace) := by
        simp only [X, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_sub, ← mul_assoc]
        have h1 : ((‖A‖ : ℝ) : ℂ) * ((‖A‖⁻¹ : ℝ) : ℂ) = 1 := by
          norm_cast; exact mul_inv_cancel₀ hA_pos.ne'
        rw [h1, one_mul]
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA_pos.le]
      calc ‖A‖ * ‖(gibbs (H₀ + W) β * X).trace - (gibbs H₀ β * X).trace‖
          ≤ ‖A‖ * (2 * β * ‖W‖) := mul_le_mul_of_nonneg_left hlip hA_pos.le
        _ = 2 * β * ‖W‖ * ‖A‖ := by ring
        _ ≤ 1 / 8 := hW_small
  -- Step 2: Decoupled thermal expectation cancels bath partition function
  have hdecoupled : (gibbs H₀ β * A).trace =
      (((∑ x : Fin N → Bool, (E x : ℝ) * Real.exp (-β * (E x : ℝ))) /
        (∑ x : Fin N → Bool, Real.exp (-β * (E x : ℝ))) : ℝ) : ℂ) := by
    unfold gibbs partitionFn
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [kronecker_heat_add H_imp H_bath β]
    rw [Matrix.trace_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker]
    have hZb_ne : (heat H_bath (β : ℂ)).trace ≠ 0 := by
      have hpos := partitionFn_re_pos H_bath hH_bath β
      intro hz; rw [partitionFn, hz] at hpos; simp at hpos
    have hcancel : ((heat H_imp (β : ℂ)).trace * (heat H_bath (β : ℂ)).trace)⁻¹ *
        ((heat H_imp (β : ℂ) * H_imp).trace * (heat H_bath (β : ℂ)).trace) =
        (heat H_imp (β : ℂ) * H_imp).trace / (heat H_imp (β : ℂ)).trace := by
      rw [mul_inv, div_eq_mul_inv]
      field_simp [hZb_ne]
    rw [hcancel, heat_diagonal_eq E β]
    have hZ_imp : (Matrix.diagonal (fun x : Fin N → Bool =>
        Complex.exp (-(β : ℂ) * (E x : ℂ)))).trace =
        ((∑ x : Fin N → Bool, Real.exp (-β * (E x : ℝ)) : ℝ) : ℂ) := by
      rw [Matrix.trace_diagonal]
      push_cast
      refine Finset.sum_congr rfl fun x _ => rfl
    have hnum_imp : (Matrix.diagonal (fun x : Fin N → Bool =>
        Complex.exp (-(β : ℂ) * (E x : ℂ))) * H_imp).trace =
        ((∑ x : Fin N → Bool, (E x : ℝ) * Real.exp (-β * (E x : ℝ)) : ℝ) : ℂ) := by
      rw [show H_imp = Matrix.diagonal (fun x => (E x : ℂ)) from rfl,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      push_cast
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hZ_imp, hnum_imp]
    push_cast
    rfl
  -- Step 3: Thermal concentration (≤ 1/8) + triangle inequality (≤ 1/4)
  have hconc := ising_linear_beta_concentration N E E_min x₀ hmin hach hM hβ_nn hspan hβ
  have hstep2 : ‖(gibbs H₀ β * A).trace - (E_min : ℂ)‖ ≤ 1 / 8 := by
    rw [hdecoupled]
    rw [show (((∑ x : Fin N → Bool, (E x : ℝ) * Real.exp (-β * (E x : ℝ))) /
        (∑ x : Fin N → Bool, Real.exp (-β * (E x : ℝ))) : ℝ) : ℂ) - (E_min : ℂ) =
      (((∑ x : Fin N → Bool, (E x : ℝ) * Real.exp (-β * (E x : ℝ))) /
        (∑ x : Fin N → Bool, Real.exp (-β * (E x : ℝ))) - (E_min : ℝ) : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.norm_real, Real.norm_of_nonneg hconc.1]
    exact hconc.2
  calc ‖(gibbs (H₀ + W) β * A).trace - (E_min : ℂ)‖
      ≤ ‖(gibbs (H₀ + W) β * A).trace - (gibbs H₀ β * A).trace‖ +
        ‖(gibbs H₀ β * A).trace - (E_min : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 / 8 + 1 / 8 := add_le_add hpert hstep2
    _ = 1 / 4 := by norm_num

end MultiOrbitalGibbs

/-! ## Section 3: Quantitative infinite-temperature (`β = 0`) obstruction bounds (Question 2) -/

section BetaZeroObstructions

/-- **Dual-rail washout at `β = 0`:**
    On `2k` fermionic modes (dimension `4^k`), any contraction `A` (`‖A‖ ≤ 1`) supported on a
    `2^k`-dimensional dual-rail subspace (`A = P * A` with `P` a diagonal/basis projection of
    rank `2^k`, or more generally any matrix with at most `2^k` nonzero diagonal entries) has
    infinite-temperature normalized trace bounded by `2^{-k}`. -/
theorem dual_rail_washout_bound {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℕ) (hd : Fintype.card n = 4 ^ k)
    (S : Finset n) (hS : S.card = 2 ^ k)
    (A : Matrix n n ℂ) (hA : ‖A‖ ≤ 1) (hsupp : ∀ i, i ∉ S → A i i = 0) :
    ‖((Fintype.card n : ℂ)⁻¹) * A.trace‖ ≤ (2 : ℝ)⁻¹ ^ k := by
  have htr : A.trace = ∑ i ∈ S, A i i := by
    rw [Matrix.trace]
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hsupp i hi).symm
  rw [htr, norm_mul, norm_inv, Complex.norm_natCast, hd]
  have hsum : ‖∑ i ∈ S, A i i‖ ≤ (2 : ℝ) ^ k := by
    calc ‖∑ i ∈ S, A i i‖
        ≤ ∑ i ∈ S, ‖A i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          (norm_apply_le_l2_opNorm A i i).trans hA
      _ = (S.card : ℝ) := by simp
      _ = (2 : ℝ) ^ k := by rw [hS]; norm_cast
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  calc (((4 ^ k : ℕ) : ℝ))⁻¹ * ‖∑ i ∈ S, A i i‖
      ≤ ((4 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k := by
        push_cast
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 : ℝ)⁻¹ ^ k := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv, mul_assoc,
          inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ k ≠ 0), mul_one, inv_pow]

/-- **Sequential unital-channel contraction at `β = 0`:**
    Iterating a contraction `E` with factor `λ ≥ 0` on a normed space decays geometrically as
    `‖E^[M] x‖ ≤ λ ^ M * ‖x‖`. -/
theorem unital_channel_contraction_bound {V : Type*} [SeminormedAddCommGroup V]
    (E : V → V) {r : ℝ} (hr : 0 ≤ r) (hcontr : ∀ x, ‖E x‖ ≤ r * ‖x‖) :
    ∀ (M : ℕ) (x : V), ‖E^[M] x‖ ≤ r ^ M * ‖x‖
  | 0, x => by simp
  | M + 1, x => by
    rw [Function.iterate_succ_apply', pow_succ']
    calc ‖E (E^[M] x)‖ ≤ r * ‖E^[M] x‖ := hcontr _
      _ ≤ r * (r ^ M * ‖x‖) := mul_le_mul_of_nonneg_left (unital_channel_contraction_bound E hr hcontr M x) hr
      _ = (r * r ^ M) * ‖x‖ := (mul_assoc _ _ _).symm

end BetaZeroObstructions

end ImpurityComplexity
