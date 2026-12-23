import ImpurityComplexity.SpinBosonCutoff
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exact Parametric Two-Photon Squeezing in Fock Space and Bogoliubov Picture

This module formalizes Proposition 8(b): for a single bosonic mode under the
parametric two-photon squeezing Hamiltonian
`H_sq = i g ((a†)² - a²)`,
starting from the vacuum state `|0⟩`, the exact mean photon number equals
`⟨n(t)⟩ = sinh²(2 g t)`, and therefore grows exponentially as
`⟨n(t)⟩ ≥ (1/4) exp(4 g t) - 1/2`.

We establish this in two independent, exact formulations on the infinite-dimensional
bosonic Fock space `ℕ → ℂ`:

1. **Exact Fock-space Schrödinger solution (`squeezedVacuum`)**:
   - Concrete bosonic ladder endomorphisms `fockAnnih`, `fockCreate : Module.End ℂ (ℕ → ℂ)`
     satisfying the canonical commutation relation `[a, a†] = 1` (`fock_ccr`).
   - Formal squeezing Hamiltonian `squeezingHamiltonian g = (i g) • ((a†)² - a²)` with
     explicit Fock-basis action (`squeezingHamiltonian_apply`).
   - Exact squeezed vacuum wavefunction
     `ψ_{2k}(t) = (sech(2 g t))^{1/2} (√((2k)!) / (2^k k!)) tanh^k(2 g t)`,
     `ψ_{2k+1}(t) = 0`.
   - Exact initial condition `ψ(0) = |0⟩` (`squeezedVacuum_zero`).
   - Exact Schrödinger equation `d/dt ψ_m(t) = -i (H_sq ψ(t))_m` for all `m : ℕ` and
     `g, t : ℝ` (`squeezedVacuum_schrodinger`).
   - Exact unit-norm preservation `∑_m ‖ψ_m(t)‖² = 1` (`squeezedVacuum_hasSum_norm_sq`).
   - Exact mean photon number `∑_m m ‖ψ_m(t)‖² = sinh²(2 g t)`
     (`squeezedVacuum_hasSum_photon_number`, `squeezedVacuum_mean_photon_number`).
   - Exponential photon-number growth lower bound composed with
     `parametric_squeezing_photon_growth` (`squeezedVacuum_photon_growth_lower_bound`).

2. **Exact Bogoliubov Heisenberg solution (`bogoliubovAnnih`, `bogoliubovCreate`)**:
   - `a(t) = cosh(2 g t) a + sinh(2 g t) a†` and
     `a†(t) = sinh(2 g t) a + cosh(2 g t) a†` as elements of `Module.End ℂ (ℕ → ℂ)`.
   - Exact Heisenberg equations `d/dt a(t) = i [H_sq, a(t)] = 2 g a†(t)` and
     `d/dt a†(t) = i [H_sq, a†(t)] = 2 g a(t)` (`bogoliubovAnnih_heisenberg`,
     `bogoliubovCreate_heisenberg`).
   - Preservation of `[a(t), a†(t)] = 1` (`bogoliubov_ccr`).
   - Exact vacuum expectation value `⟨0 | a†(t) a(t) | 0⟩ = sinh²(2 g t)`
     (`bogoliubov_vacuum_photon_number`, `bogoliubov_vacuum_norm_sq`).
   - 2×2 symplectic Bogoliubov matrix `bogoliubovMatrix` solving the linear ODE
     with unit determinant (`bogoliubovMatrix_det`, `bogoliubovMatrix_deriv`).
-/

namespace ImpurityComplexity

open Real Complex

/-! ### Section 1: Bosonic Fock-Space Ladder Operators and Squeezing Hamiltonian -/

/-- Bosonic annihilation operator `a` on Fock-space amplitudes `ℕ → ℂ`:
`(a ψ)_m = √(m + 1) ψ_{m + 1}`. -/
noncomputable def fockAnnih : Module.End ℂ (ℕ → ℂ) where
  toFun ψ m := ((Real.sqrt ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ψ (m + 1)
  map_add' ψ φ := by
    ext m
    simp [mul_add]
  map_smul' c ψ := by
    ext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Bosonic creation operator `a†` on Fock-space amplitudes `ℕ → ℂ`:
`(a† ψ)_0 = 0` and `(a† ψ)_m = √m ψ_{m - 1}`. -/
noncomputable def fockCreate : Module.End ℂ (ℕ → ℂ) where
  toFun ψ m := ((Real.sqrt (m : ℝ) : ℝ) : ℂ) * ψ (m - 1)
  map_add' ψ φ := by
    ext m
    simp [mul_add]
  map_smul' c ψ := by
    ext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Bosonic number operator `N = a† a` on Fock-space amplitudes `ℕ → ℂ`. -/
noncomputable def fockNumber : Module.End ℂ (ℕ → ℂ) :=
  fockCreate * fockAnnih

/-- Vacuum state `|0⟩` in the Fock basis `ℕ → ℂ`. -/
def fockVacuum : ℕ → ℂ := fun m => if m = 0 then 1 else 0

@[simp]
lemma fockAnnih_apply (ψ : ℕ → ℂ) (m : ℕ) :
    fockAnnih ψ m = ((Real.sqrt ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ψ (m + 1) := rfl

@[simp]
lemma fockCreate_apply (ψ : ℕ → ℂ) (m : ℕ) :
    fockCreate ψ m = ((Real.sqrt (m : ℝ) : ℝ) : ℂ) * ψ (m - 1) := rfl

lemma fockCreate_apply_zero (ψ : ℕ → ℂ) : fockCreate ψ 0 = 0 := by
  simp [fockCreate_apply]

lemma fockAnnih_vacuum : fockAnnih fockVacuum = 0 := by
  ext m
  simp [fockAnnih_apply, fockVacuum]

lemma fockCreate_vacuum (m : ℕ) :
    fockCreate fockVacuum m = if m = 1 then 1 else 0 := by
  rcases m with _ | m
  · simp [fockCreate_apply]
  · rcases m with _ | m
    · simp [fockCreate_apply, fockVacuum]
    · simp [fockCreate_apply, fockVacuum]

/-- Action of the number operator `a† a`: `((a† a) ψ)_m = m ψ_m`. -/
theorem fockNumber_apply (ψ : ℕ → ℂ) (m : ℕ) :
    fockNumber ψ m = (m : ℂ) * ψ m := by
  rcases m with _ | m
  · simp [fockNumber, fockCreate_apply]
  · simp only [fockNumber, mul_apply_eq_comp, fockCreate_apply, fockAnnih_apply,
      Nat.add_sub_cancel]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    norm_cast

/-- Action of `a a†`: `((a a†) ψ)_m = (m + 1) ψ_m`. -/
lemma fockAnnih_mul_fockCreate_apply (ψ : ℕ → ℂ) (m : ℕ) :
    (fockAnnih * fockCreate) ψ m = ((m + 1 : ℕ) : ℂ) * ψ m := by
  simp only [mul_apply_eq_comp, fockAnnih_apply, fockCreate_apply, Nat.add_sub_cancel]
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  norm_cast

/-- Exact canonical commutation relation `[a, a†] = 1` on Fock space `ℕ → ℂ`. -/
theorem fock_ccr :
    fockAnnih * fockCreate - fockCreate * fockAnnih = (1 : Module.End ℂ (ℕ → ℂ)) := by
  ext ψ m
  simp only [LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply]
  rw [fockAnnih_mul_fockCreate_apply]
  change ((m + 1 : ℕ) : ℂ) * ψ m - fockNumber ψ m = ψ m
  rw [fockNumber_apply]
  push_cast
  ring

/-- Parametric two-photon squeezing Hamiltonian `H_sq = i g ((a†)² - a²)`
acting on bosonic Fock space `ℕ → ℂ`. -/
noncomputable def squeezingHamiltonian (g : ℝ) : Module.End ℂ (ℕ → ℂ) :=
  (Complex.I * (g : ℂ)) • (fockCreate * fockCreate - fockAnnih * fockAnnih)

/-- Explicit Fock-basis action of `H_sq = i g ((a†)² - a²)`:
`(H_sq ψ)_m = i g (√(m(m - 1)) ψ_{m - 2} - √((m + 1)(m + 2)) ψ_{m + 2})`. -/
theorem squeezingHamiltonian_apply (g : ℝ) (ψ : ℕ → ℂ) (m : ℕ) :
    squeezingHamiltonian g ψ m =
      Complex.I * (g : ℂ) *
        (((Real.sqrt ((m * (m - 1) : ℕ) : ℝ) : ℝ) : ℂ) * ψ (m - 2) -
         ((Real.sqrt (((m + 1) * (m + 2) : ℕ) : ℝ) : ℝ) : ℂ) * ψ (m + 2)) := by
  simp only [squeezingHamiltonian, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    fockCreate_apply, fockAnnih_apply]
  congr 1
  congr 1
  · rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg m)]
    have hsub : m - 1 - 1 = m - 2 := by omega
    rw [hsub]
    push_cast
    rfl
  · rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg (m + 1))]
    have hadd : m + 1 + 1 = m + 2 := by omega
    rw [hadd]
    push_cast
    rfl

/-! ### Section 2: Exact Squeezed Vacuum Wavefunction and Schrödinger Equation -/

/-- Even Fock-basis combinatorial coefficient `c_k = √((2k)!) / (2^k k!)`. -/
noncomputable def squeezedEvenCoeff (k : ℕ) : ℝ :=
  Real.sqrt (((2 * k).factorial : ℝ)) / ((2 : ℝ) ^ k * (k.factorial : ℝ))

lemma squeezedEvenCoeff_zero : squeezedEvenCoeff 0 = 1 := by
  simp [squeezedEvenCoeff]

lemma squeezedEvenCoeff_sq (k : ℕ) :
    squeezedEvenCoeff k ^ 2 =
      ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) := by
  unfold squeezedEvenCoeff
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, ← pow_mul]
  have h4 : ((2 : ℝ) ^ 2) ^ k = (4 : ℝ) ^ k := by norm_num
  rw [← h4, ← pow_mul, mul_comm 2 k]

lemma squeezedEvenCoeff_nonneg (k : ℕ) : 0 ≤ squeezedEvenCoeff k := by
  unfold squeezedEvenCoeff
  positivity

/-- Recurrence `√((2k + 1)(2k + 2)) c_{k+1} = (2k + 1) c_k`. -/
lemma squeezedEvenCoeff_succ_mul (k : ℕ) :
    Real.sqrt (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) * squeezedEvenCoeff (k + 1) =
      ((2 * k + 1 : ℕ) : ℝ) * squeezedEvenCoeff k := by
  unfold squeezedEvenCoeff
  have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
  have hkfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hden_pos : (2 : ℝ) ^ k * (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1_pos : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [hfac]
  push_cast
  have hnonneg1 : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) := by positivity
  have hsq : Real.sqrt ((2 * (k : ℝ) + 2) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ))) =
      Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) *
        Real.sqrt (((2 * k).factorial : ℝ)) := by
    rw [← Real.sqrt_mul hnonneg1]
    congr 1; ring
  rw [hsq]
  have hmul_sq : Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) *
      Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) =
      (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) :=
    Real.mul_self_sqrt hnonneg1
  rw [hkfac, pow_succ]
  calc Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) *
        (Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) *
          Real.sqrt (((2 * k).factorial : ℝ)) /
          ((2 : ℝ) ^ k * 2 * (((k : ℝ) + 1) * (k.factorial : ℝ))))
      = (Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) *
          Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2))) *
          Real.sqrt (((2 * k).factorial : ℝ)) /
          ((2 : ℝ) ^ k * 2 * (((k : ℝ) + 1) * (k.factorial : ℝ))) := by ring
    _ = ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) *
          Real.sqrt (((2 * k).factorial : ℝ)) /
          ((2 : ℝ) ^ k * 2 * (((k : ℝ) + 1) * (k.factorial : ℝ))) := by rw [hmul_sq]
    _ = (2 * (k : ℝ) + 1) *
          (Real.sqrt (((2 * k).factorial : ℝ)) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) := by
        field_simp [hden_pos, hk1_pos]

/-- Recurrence `√(2(k+1)(2k+1)) c_k = 2(k+1) c_{k+1}`. -/
lemma squeezedEvenCoeff_pred_mul (k : ℕ) :
    Real.sqrt (((2 * (k + 1)) * (2 * (k + 1) - 1) : ℕ) : ℝ) * squeezedEvenCoeff k =
      ((2 * (k + 1) : ℕ) : ℝ) * squeezedEvenCoeff (k + 1) := by
  unfold squeezedEvenCoeff
  have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
  have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [hsub, hfac, h2k2]
  have hkfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hden_pos : (2 : ℝ) ^ k * (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1' : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  have hnonneg1 : (0 : ℝ) ≤ (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) := by positivity
  have hsq : Real.sqrt ((2 * (k : ℝ) + 2) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ))) =
      Real.sqrt ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) *
        Real.sqrt (((2 * k).factorial : ℝ)) := by
    rw [← Real.sqrt_mul hnonneg1]
    congr 1; ring
  rw [hsq, hkfac, pow_succ]
  field_simp [hden_pos, hk1']

/-- Real-valued Fock amplitude of the squeezed vacuum state
`ψ_{2k}(t) = (sech(2 g t))^{1/2} c_k tanh^k(2 g t)`, `ψ_{2k+1}(t) = 0`. -/
noncomputable def squeezedVacuumReal (g : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  if Even m then
    Real.sqrt ((Real.cosh (2 * g * t))⁻¹) *
      squeezedEvenCoeff (m / 2) *
      (Real.tanh (2 * g * t)) ^ (m / 2)
  else 0

/-- Exact squeezed vacuum state in bosonic Fock space `ℕ → ℂ`. -/
noncomputable def squeezedVacuum (g t : ℝ) : ℕ → ℂ :=
  fun m => (squeezedVacuumReal g m t : ℂ)

lemma squeezedVacuumReal_even (g t : ℝ) (k : ℕ) :
    squeezedVacuumReal g (2 * k) t =
      Real.sqrt ((Real.cosh (2 * g * t))⁻¹) *
        squeezedEvenCoeff k *
        (Real.tanh (2 * g * t)) ^ k := by
  have hev : Even (2 * k) := ⟨k, by omega⟩
  have hdiv : (2 * k) / 2 = k := by omega
  simp [squeezedVacuumReal, hev, hdiv]

lemma squeezedVacuumReal_odd (g t : ℝ) (k : ℕ) :
    squeezedVacuumReal g (2 * k + 1) t = 0 := by
  have hodd : ¬ Even (2 * k + 1) := by
    rintro ⟨r, hr⟩
    omega
  simp [squeezedVacuumReal, hodd]

lemma squeezedVacuum_even (g t : ℝ) (k : ℕ) :
    squeezedVacuum g t (2 * k) =
      ((Real.sqrt ((Real.cosh (2 * g * t))⁻¹) *
        squeezedEvenCoeff k *
        (Real.tanh (2 * g * t)) ^ k : ℝ) : ℂ) := by
  simp [squeezedVacuum, squeezedVacuumReal_even]

lemma squeezedVacuum_odd (g t : ℝ) (k : ℕ) :
    squeezedVacuum g t (2 * k + 1) = 0 := by
  simp [squeezedVacuum, squeezedVacuumReal_odd]

/-- Exact initial condition: at `t = 0`, the squeezed vacuum state equals the
Fock vacuum `|0⟩`. -/
theorem squeezedVacuum_zero (g : ℝ) : squeezedVacuum g 0 = fockVacuum := by
  ext m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · change squeezedVacuum g 0 (2 * 0) = fockVacuum 0
      rw [squeezedVacuum_even]
      simp [squeezedEvenCoeff_zero, fockVacuum]
    · simp [squeezedVacuum_even, fockVacuum, zero_pow (Nat.succ_ne_zero k)]
  · simp [squeezedVacuum_odd, fockVacuum]

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => (f s : ℂ)) (f' : ℂ) t := by
  simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h)

private lemma hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have hfun : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
    ext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [hfun]
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_ne
  convert hdiv using 1
  dsimp only
  have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh_ne]

private lemma hasDerivAt_sqrt_inv_cosh (g t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sqrt ((Real.cosh (2 * g * s))⁻¹))
      (-g * Real.sqrt ((Real.cosh (2 * g * t))⁻¹) * Real.tanh (2 * g * t)) t := by
  have hcosh_pos : 0 < Real.cosh (2 * g * t) := Real.cosh_pos _
  have hcosh_ne : Real.cosh (2 * g * t) ≠ 0 := ne_of_gt hcosh_pos
  have hinv_pos : 0 < (Real.cosh (2 * g * t))⁻¹ := inv_pos.mpr hcosh_pos
  have hinv_ne : (Real.cosh (2 * g * t))⁻¹ ≠ 0 := ne_of_gt hinv_pos
  have hlin : HasDerivAt (fun s : ℝ => 2 * g * s) (2 * g) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * g)
  have hcosh : HasDerivAt (fun s : ℝ => Real.cosh (2 * g * s))
      (Real.sinh (2 * g * t) * (2 * g)) t :=
    (Real.hasDerivAt_cosh (2 * g * t)).comp t hlin
  have hinv : HasDerivAt (fun s : ℝ => (Real.cosh (2 * g * s))⁻¹)
      (-(Real.sinh (2 * g * t) * (2 * g)) / Real.cosh (2 * g * t) ^ 2) t :=
    hcosh.inv hcosh_ne
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt ((Real.cosh (2 * g * s))⁻¹))
      (1 / (2 * Real.sqrt ((Real.cosh (2 * g * t))⁻¹)) *
        (-(Real.sinh (2 * g * t) * (2 * g)) / Real.cosh (2 * g * t) ^ 2)) t :=
    (Real.hasDerivAt_sqrt hinv_ne).comp t hinv
  convert hsqrt using 1
  have hsqrt_pos : 0 < Real.sqrt ((Real.cosh (2 * g * t))⁻¹) := Real.sqrt_pos.mpr hinv_pos
  have hsqrt_ne : Real.sqrt ((Real.cosh (2 * g * t))⁻¹) ≠ 0 := ne_of_gt hsqrt_pos
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_ne, hsqrt_ne]
  rw [Real.sq_sqrt (div_nonneg zero_le_one (le_of_lt (Real.cosh_pos _)))]
  have hcosh_ne' : Real.cosh (g * 2 * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  field_simp [hcosh_ne']

private lemma hasDerivAt_squeezedVacuumReal_even (g t : ℝ) (k : ℕ) :
    HasDerivAt (fun s : ℝ => squeezedVacuumReal g (2 * k) s)
      (g * (Real.sqrt (((2 * k) * (2 * k - 1) : ℕ) : ℝ) * squeezedVacuumReal g (2 * k - 2) t -
            Real.sqrt (((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) * squeezedVacuumReal g (2 * k + 2) t))
      t := by
  have hfun : (fun s : ℝ => squeezedVacuumReal g (2 * k) s) =
      fun s => (Real.sqrt ((Real.cosh (2 * g * s))⁻¹) * squeezedEvenCoeff k) *
        (Real.tanh (2 * g * s)) ^ k := by
    ext s; exact squeezedVacuumReal_even g s k
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => Real.sqrt ((Real.cosh (2 * g * s))⁻¹) * squeezedEvenCoeff k)
      ((-g * Real.sqrt ((Real.cosh (2 * g * t))⁻¹) * Real.tanh (2 * g * t)) *
        squeezedEvenCoeff k) t :=
    (hasDerivAt_sqrt_inv_cosh g t).mul_const (squeezedEvenCoeff k)
  have hlin : HasDerivAt (fun s : ℝ => 2 * g * s) (2 * g) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * g)
  have htanh : HasDerivAt (fun s : ℝ => Real.tanh (2 * g * s))
      ((1 - Real.tanh (2 * g * t) ^ 2) * (2 * g)) t :=
    (hasDerivAt_tanh_real (2 * g * t)).comp t hlin
  have hpow : HasDerivAt (fun s : ℝ => (Real.tanh (2 * g * s)) ^ k)
      ((k : ℝ) * (Real.tanh (2 * g * t)) ^ (k - 1) *
        ((1 - Real.tanh (2 * g * t) ^ 2) * (2 * g))) t :=
    htanh.pow k
  have hprod := h1.mul hpow
  convert hprod using 1
  set S : ℝ := Real.sqrt ((Real.cosh (2 * g * t))⁻¹)
  set u : ℝ := Real.tanh (2 * g * t)
  have hnext : squeezedVacuumReal g (2 * k + 2) t = S * squeezedEvenCoeff (k + 1) * u ^ (k + 1) := by
    have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [h2, squeezedVacuumReal_even]
  rw [hnext]
  have hrec_next := squeezedEvenCoeff_succ_mul k
  rcases k with _ | k'
  · simp only [Nat.zero_sub, Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_sub,
      Nat.zero_add, pow_zero, pow_one, mul_one, mul_zero, add_zero]
    have hrec0 : Real.sqrt ((1 * 2 : ℕ) : ℝ) * squeezedEvenCoeff 1 =
        (1 : ℝ) * squeezedEvenCoeff 0 := by simpa using hrec_next
    calc g * -(Real.sqrt ((1 * 2 : ℕ) : ℝ) * (S * squeezedEvenCoeff 1 * u))
        = -g * S * (Real.sqrt ((1 * 2 : ℕ) : ℝ) * squeezedEvenCoeff 1) * u := by ring
      _ = -g * S * ((1 : ℝ) * squeezedEvenCoeff 0) * u := by rw [hrec0]
      _ = -g * S * u * squeezedEvenCoeff 0 := by ring
  · have hprev_idx : 2 * (k' + 1) - 2 = 2 * k' := by omega
    have hprev : squeezedVacuumReal g (2 * (k' + 1) - 2) t =
        S * squeezedEvenCoeff k' * u ^ k' := by
      rw [hprev_idx, squeezedVacuumReal_even]
    rw [hprev]
    have hrec_prev := squeezedEvenCoeff_pred_mul k'
    have hsub1 : k' + 1 - 1 = k' := by omega
    rw [hsub1]
    have hnext_rew :
        Real.sqrt (((2 * (k' + 1) + 1) * (2 * (k' + 1) + 2) : ℕ) : ℝ) *
          (S * squeezedEvenCoeff (k' + 1 + 1) * u ^ (k' + 1 + 1)) =
        S * (((2 * (k' + 1) + 1 : ℕ) : ℝ) * squeezedEvenCoeff (k' + 1)) * u ^ (k' + 1 + 1) := by
      calc Real.sqrt (((2 * (k' + 1) + 1) * (2 * (k' + 1) + 2) : ℕ) : ℝ) *
              (S * squeezedEvenCoeff (k' + 1 + 1) * u ^ (k' + 1 + 1))
          = S * (Real.sqrt (((2 * (k' + 1) + 1) * (2 * (k' + 1) + 2) : ℕ) : ℝ) *
              squeezedEvenCoeff (k' + 1 + 1)) * u ^ (k' + 1 + 1) := by ring
        _ = S * (((2 * (k' + 1) + 1 : ℕ) : ℝ) * squeezedEvenCoeff (k' + 1)) *
              u ^ (k' + 1 + 1) := by rw [hrec_next]
    have hprev_rew :
        Real.sqrt (((2 * (k' + 1)) * (2 * (k' + 1) - 1) : ℕ) : ℝ) *
          (S * squeezedEvenCoeff k' * u ^ k') =
        S * (((2 * (k' + 1) : ℕ) : ℝ) * squeezedEvenCoeff (k' + 1)) * u ^ k' := by
      calc Real.sqrt (((2 * (k' + 1)) * (2 * (k' + 1) - 1) : ℕ) : ℝ) *
              (S * squeezedEvenCoeff k' * u ^ k')
          = S * (Real.sqrt (((2 * (k' + 1)) * (2 * (k' + 1) - 1) : ℕ) : ℝ) *
              squeezedEvenCoeff k') * u ^ k' := by ring
        _ = S * (((2 * (k' + 1) : ℕ) : ℝ) * squeezedEvenCoeff (k' + 1)) * u ^ k' := by
            rw [hrec_prev]
    rw [hnext_rew, hprev_rew]
    push_cast
    rw [pow_succ u (k' + 1), pow_succ u k']
    ring

/-- Exact Fock-space Schrödinger equation for the squeezed vacuum state:
`d/dt ψ_m(t) = -i (H_sq ψ(t))_m` (equivalently `i d/dt ψ(t) = H_sq ψ(t)`)
for every Fock index `m : ℕ` and all `g, t : ℝ`. -/
theorem squeezedVacuum_schrodinger (g t : ℝ) (m : ℕ) :
    HasDerivAt (fun s : ℝ => squeezedVacuum g s m)
      (-Complex.I * squeezingHamiltonian g (squeezedVacuum g t) m) t := by
  rw [squeezingHamiltonian_apply]
  have hnegII : -Complex.I * (Complex.I * (g : ℂ)) = (g : ℂ) := by
    calc -Complex.I * (Complex.I * (g : ℂ))
        = -(Complex.I * Complex.I) * (g : ℂ) := by ring
      _ = (g : ℂ) := by simp
  have hrhs : -Complex.I *
      (Complex.I * (g : ℂ) *
        (((Real.sqrt ((m * (m - 1) : ℕ) : ℝ) : ℝ) : ℂ) * squeezedVacuum g t (m - 2) -
         ((Real.sqrt (((m + 1) * (m + 2) : ℕ) : ℝ) : ℝ) : ℂ) * squeezedVacuum g t (m + 2))) =
      ((g * (Real.sqrt ((m * (m - 1) : ℕ) : ℝ) * squeezedVacuumReal g (m - 2) t -
             Real.sqrt (((m + 1) * (m + 2) : ℕ) : ℝ) * squeezedVacuumReal g (m + 2) t) : ℝ) : ℂ) := by
    rw [← mul_assoc, hnegII]
    simp [squeezedVacuum]
  rw [hrhs]
  have hreal : HasDerivAt (fun s : ℝ => squeezedVacuumReal g m s)
      (g * (Real.sqrt ((m * (m - 1) : ℕ) : ℝ) * squeezedVacuumReal g (m - 2) t -
            Real.sqrt (((m + 1) * (m + 2) : ℕ) : ℝ) * squeezedVacuumReal g (m + 2) t)) t := by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact hasDerivAt_squeezedVacuumReal_even g t k
    · have hzero : (fun s : ℝ => squeezedVacuumReal g (2 * k + 1) s) = fun _ => 0 := by
        ext s; exact squeezedVacuumReal_odd g s k
      rw [hzero]
      have hnext_odd : squeezedVacuumReal g (2 * k + 1 + 2) t = 0 := by
        have hidx : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
        rw [hidx]; exact squeezedVacuumReal_odd g t (k + 1)
      have hprev_zero : Real.sqrt (((2 * k + 1) * (2 * k + 1 - 1) : ℕ) : ℝ) *
          squeezedVacuumReal g (2 * k + 1 - 2) t = 0 := by
        rcases k with _ | k'
        · simp
        · have hidx : 2 * (k' + 1) + 1 - 2 = 2 * k' + 1 := by omega
          rw [hidx, squeezedVacuumReal_odd, mul_zero]
      rw [hprev_zero, hnext_odd, mul_zero, sub_self, mul_zero]
      exact hasDerivAt_const t (0 : ℝ)
  exact hasDerivAt_ofReal_comp hreal

/-- Equivalent `deriv` form of the Fock-space Schrödinger equation:
`i (d/dt ψ_m(t)) = (H_sq ψ(t))_m`. -/
theorem squeezedVacuum_schrodinger_deriv (g t : ℝ) (m : ℕ) :
    Complex.I * deriv (fun s : ℝ => squeezedVacuum g s m) t =
      squeezingHamiltonian g (squeezedVacuum g t) m := by
  rw [(squeezedVacuum_schrodinger g t m).deriv]
  calc Complex.I * (-Complex.I * squeezingHamiltonian g (squeezedVacuum g t) m)
      = -(Complex.I * Complex.I) * squeezingHamiltonian g (squeezedVacuum g t) m := by ring
    _ = squeezingHamiltonian g (squeezedVacuum g t) m := by simp

/-! ### Section 3: Exact Unit Norm and Exact Mean Photon Number `sinh²(2 g t)` -/

/-- Identification of the squared squeezing coefficients with the binomial series
coefficients for `(1 - x)^{-1/2}`:
`Ring.choose (1/2 + k - 1) k = (2k)! / (4^k (k!)²) = c_k²`. -/
private lemma ring_choose_half_eq_squeezedEvenCoeff_sq (k : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k = squeezedEvenCoeff k ^ 2 := by
  rw [squeezedEvenCoeff_sq]
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hrec := Ring.choose_add_smul_choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k 1
    simp only [Nat.choose_one_right, Nat.cast_one, nsmul_eq_mul, Ring.choose_one_right] at hrec
    have hshift : (1 / 2 : ℝ) + (k : ℝ) - 1 + 1 = (1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 := by
      push_cast; ring
    rw [hshift] at hrec
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep : Ring.choose ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) (k + 1) =
        (((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)) *
          Ring.choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k := by
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hk1_ne]
      linear_combination -hrec
    rw [hstep, ih]
    have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    have hkfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, hkfac, pow_succ]
    push_cast
    have hden_ne : (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 ≠ 0 := by positivity
    have hk1' : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden_ne, hk1']
    ring

/-- The binomial power series `∑_{k=0}^∞ c_k² x^k = 1 / √(1 - x)` for `0 ≤ x < 1`. -/
private lemma hasSum_squeezedEvenCoeff_sq_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ => squeezedEvenCoeff k ^ 2 * x ^ k) (1 / Real.sqrt (1 - x)) := by
  have hball := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx0]
    exact ENNReal.ofReal_lt_one.mpr hx1
  have hsum := hball.hasSum hmem
  have hrhs : 1 / (1 - (0 + x)) ^ (1 / 2 : ℝ) = 1 / Real.sqrt (1 - x) := by
    rw [zero_add, Real.sqrt_eq_rpow]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun k => ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [ring_choose_half_eq_squeezedEvenCoeff_sq k]

/-- Uniform bound `c_k² ≤ 1` for all `k : ℕ`. -/
private lemma squeezedEvenCoeff_sq_le_one (k : ℕ) : squeezedEvenCoeff k ^ 2 ≤ 1 := by
  induction k with
  | zero => simp [squeezedEvenCoeff_zero]
  | succ k ih =>
    rw [squeezedEvenCoeff_sq]
    have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    have hkfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, hkfac, pow_succ]
    have hratio : (((2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) : ℕ) : ℝ) /
        ((4 : ℝ) ^ k * 4 * (((k : ℝ) + 1) * (k.factorial : ℝ)) ^ 2) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * squeezedEvenCoeff k ^ 2 := by
      rw [squeezedEvenCoeff_sq]
      push_cast
      have hden_ne : (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 ≠ 0 := by positivity
      have hk1' : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden_ne, hk1']
      ring
    rw [hratio]
    have hfrac_le : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hck_nonneg : 0 ≤ squeezedEvenCoeff k ^ 2 := sq_nonneg _
    nlinarith

/-- Key identity `(2k + 2) c_{k+1}² = (2k + 1) c_k²`. -/
private lemma two_mul_succ_mul_squeezedEvenCoeff_sq (k : ℕ) :
    ((2 * (k + 1) : ℕ) : ℝ) * squeezedEvenCoeff (k + 1) ^ 2 =
      ((2 * k + 1 : ℕ) : ℝ) * squeezedEvenCoeff k ^ 2 := by
  rw [squeezedEvenCoeff_sq, squeezedEvenCoeff_sq]
  have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
  have hkfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac, hkfac, pow_succ]
  push_cast
  have hden_ne : (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 ≠ 0 := by positivity
  have hk1' : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden_ne, hk1']
  ring

private lemma tanh_sq_lt_one (y : ℝ) : Real.tanh y ^ 2 < 1 := by
  have hcosh_pos : 0 < Real.cosh y := Real.cosh_pos y
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (by positivity)]
  have hcs := Real.cosh_sq_sub_sinh_sq y
  linarith

private lemma one_sub_tanh_sq (y : ℝ) :
    1 - Real.tanh y ^ 2 = (Real.cosh y ^ 2)⁻¹ := by
  have hcosh_ne : Real.cosh y ≠ 0 := ne_of_gt (Real.cosh_pos y)
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hcs := Real.cosh_sq_sub_sinh_sq y
  field_simp [hcosh_ne]
  linarith

private lemma sqrt_one_sub_tanh_sq (y : ℝ) :
    Real.sqrt (1 - Real.tanh y ^ 2) = (Real.cosh y)⁻¹ := by
  rw [one_sub_tanh_sq, ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr (le_of_lt (Real.cosh_pos y)))]

private lemma norm_sq_squeezedVacuum_even (g t : ℝ) (k : ℕ) :
    ‖squeezedVacuum g t (2 * k)‖ ^ 2 =
      (Real.cosh (2 * g * t))⁻¹ * (squeezedEvenCoeff k ^ 2 * (Real.tanh (2 * g * t) ^ 2) ^ k) := by
  rw [squeezedVacuum_even, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hinv_nonneg : 0 ≤ (Real.cosh (2 * g * t))⁻¹ :=
    inv_nonneg.mpr (le_of_lt (Real.cosh_pos _))
  rw [mul_pow, mul_pow, Real.sq_sqrt hinv_nonneg, ← pow_mul, mul_comm k 2, pow_mul]
  ring

private lemma hasSum_of_even_support {f : ℕ → ℝ} {L : ℝ}
    (hodd : ∀ k : ℕ, f (2 * k + 1) = 0)
    (heven : HasSum (fun k : ℕ => f (2 * k)) L) :
    HasSum f L := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
    intro a b h
    dsimp only at h
    omega
  refine (hinj.hasSum_iff ?_).mp heven
  intro m hm
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exfalso; exact hm ⟨k, rfl⟩
  · exact hodd k

/-- Exact unit-norm preservation of the squeezed vacuum state:
`∑_{m=0}^∞ ‖ψ_m(t)‖² = 1` for all `g, t : ℝ`. -/
theorem squeezedVacuum_hasSum_norm_sq (g t : ℝ) :
    HasSum (fun m : ℕ => ‖squeezedVacuum g t m‖ ^ 2) 1 := by
  apply hasSum_of_even_support
  · intro k
    simp [squeezedVacuum_odd]
  · set x : ℝ := Real.tanh (2 * g * t) ^ 2
    have hx0 : 0 ≤ x := sq_nonneg _
    have hx1 : x < 1 := tanh_sq_lt_one (2 * g * t)
    have hsum_x := hasSum_squeezedEvenCoeff_sq_mul_pow hx0 hx1
    have hmul := hsum_x.mul_left ((Real.cosh (2 * g * t))⁻¹)
    have hval : (Real.cosh (2 * g * t))⁻¹ * (1 / Real.sqrt (1 - x)) = 1 := by
      rw [sqrt_one_sub_tanh_sq (2 * g * t)]
      have hcosh_ne : Real.cosh (2 * g * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
      field_simp [hcosh_ne]
    rw [hval] at hmul
    refine hmul.congr_fun fun k => ?_
    exact norm_sq_squeezedVacuum_even g t k

/-- Exact mean photon number `⟨n(t)⟩ = ∑_{m=0}^∞ m ‖ψ_m(t)‖² = sinh²(2 g t)`
for the Fock-space squeezed vacuum solution, for all `g, t : ℝ`. -/
theorem squeezedVacuum_hasSum_photon_number (g t : ℝ) :
    HasSum (fun m : ℕ => (m : ℝ) * ‖squeezedVacuum g t m‖ ^ 2) (Real.sinh (2 * g * t) ^ 2) := by
  apply hasSum_of_even_support
  · intro k
    simp [squeezedVacuum_odd]
  · set x : ℝ := Real.tanh (2 * g * t) ^ 2
    set c : ℝ := (Real.cosh (2 * g * t))⁻¹
    have hx0 : 0 ≤ x := sq_nonneg _
    have hx1 : x < 1 := tanh_sq_lt_one (2 * g * t)
    have hc_nonneg : 0 ≤ c := inv_nonneg.mpr (le_of_lt (Real.cosh_pos _))
    have hnorm_even : HasSum (fun k : ℕ => ‖squeezedVacuum g t (2 * k)‖ ^ 2) 1 := by
      have hsum_x := hasSum_squeezedEvenCoeff_sq_mul_pow hx0 hx1
      have hmul := hsum_x.mul_left c
      have hval : c * (1 / Real.sqrt (1 - x)) = 1 := by
        rw [sqrt_one_sub_tanh_sq (2 * g * t)]
        have hcosh_ne : Real.cosh (2 * g * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
        dsimp only [c]
        field_simp [hcosh_ne]
      rw [hval] at hmul
      exact hmul.congr_fun fun k => norm_sq_squeezedVacuum_even g t k
    -- Prove summability of `(2k) * ‖ψ_{2k}(t)‖²` by comparison with `2 c * k * x^k`
    have hsumm_kx : Summable (fun k : ℕ => (k : ℝ) * x ^ k) := by
      have hnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
      have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
      simpa using h1
    have hsumm_even : Summable (fun k : ℕ => ((2 * k : ℕ) : ℝ) * ‖squeezedVacuum g t (2 * k)‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ (hsumm_kx.mul_left (2 * c))
      intro k
      rw [norm_sq_squeezedVacuum_even]
      have hck : squeezedEvenCoeff k ^ 2 ≤ 1 := squeezedEvenCoeff_sq_le_one k
      have hxk : 0 ≤ x ^ k := pow_nonneg hx0 k
      push_cast
      have h1 : squeezedEvenCoeff k ^ 2 * x ^ k ≤ 1 * x ^ k :=
        mul_le_mul_of_nonneg_right hck hxk
      have h2 : c * (squeezedEvenCoeff k ^ 2 * x ^ k) ≤ c * x ^ k := by
        simpa using mul_le_mul_of_nonneg_left h1 hc_nonneg
      have h3 : (2 * (k : ℝ)) * (c * (squeezedEvenCoeff k ^ 2 * x ^ k)) ≤
          (2 * (k : ℝ)) * (c * x ^ k) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    -- Use the algebraic recurrence `(2k+2) c_{k+1}² = (2k+1) c_k²` to obtain
    -- `T = x * (T + 1)`, hence `T = x / (1 - x) = sinh²(2 g t)`.
    set T : ℝ := ∑' k : ℕ, ((2 * k : ℕ) : ℝ) * ‖squeezedVacuum g t (2 * k)‖ ^ 2
    have hT_hasSum : HasSum (fun k : ℕ => ((2 * k : ℕ) : ℝ) * ‖squeezedVacuum g t (2 * k)‖ ^ 2) T :=
      hsumm_even.hasSum
    have hshift : HasSum
        (fun k : ℕ => ((2 * (k + 1) : ℕ) : ℝ) * ‖squeezedVacuum g t (2 * (k + 1))‖ ^ 2) T := by
      have h0 := (hasSum_nat_add_iff' 1 (f := fun k : ℕ =>
          ((2 * k : ℕ) : ℝ) * ‖squeezedVacuum g t (2 * k)‖ ^ 2)).mpr hT_hasSum
      simpa [add_comm] using h0
    have hrec_hasSum : HasSum
        (fun k : ℕ => ((2 * (k + 1) : ℕ) : ℝ) * ‖squeezedVacuum g t (2 * (k + 1))‖ ^ 2)
        (x * (T + 1)) := by
      have hadd := (hT_hasSum.add hnorm_even).mul_left x
      refine hadd.congr_fun fun k => ?_
      rw [norm_sq_squeezedVacuum_even g t (k + 1), norm_sq_squeezedVacuum_even g t k]
      change ((2 * (k + 1) : ℕ) : ℝ) * (c * (squeezedEvenCoeff (k + 1) ^ 2 * x ^ (k + 1))) =
        x * (((2 * k : ℕ) : ℝ) * (c * (squeezedEvenCoeff k ^ 2 * x ^ k)) +
              c * (squeezedEvenCoeff k ^ 2 * x ^ k))
      rw [pow_succ x k]
      have hcoeff := two_mul_succ_mul_squeezedEvenCoeff_sq k
      calc ((2 * (k + 1) : ℕ) : ℝ) * (c * (squeezedEvenCoeff (k + 1) ^ 2 * (x ^ k * x)))
          = c * ((((2 * (k + 1) : ℕ) : ℝ) * squeezedEvenCoeff (k + 1) ^ 2) * (x ^ k * x)) := by
            ring
        _ = c * ((((2 * k + 1 : ℕ) : ℝ) * squeezedEvenCoeff k ^ 2) * (x ^ k * x)) := by
            rw [hcoeff]
        _ = x * (((2 * k : ℕ) : ℝ) * (c * (squeezedEvenCoeff k ^ 2 * x ^ k)) +
              c * (squeezedEvenCoeff k ^ 2 * x ^ k)) := by
            push_cast; ring
    have hTeq : T = x * (T + 1) := hshift.unique hrec_hasSum
    have h1mx : 1 - x = (Real.cosh (2 * g * t) ^ 2)⁻¹ := one_sub_tanh_sq (2 * g * t)
    have hT_val : T = Real.sinh (2 * g * t) ^ 2 := by
      have hsolve : (1 - x) * T = x := by linarith
      have hcosh_ne : Real.cosh (2 * g * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
      have hx_eq : x = Real.sinh (2 * g * t) ^ 2 / Real.cosh (2 * g * t) ^ 2 := by
        simp only [x, Real.tanh_eq_sinh_div_cosh, div_pow]
      rw [h1mx, hx_eq] at hsolve
      have hmul_cosh := congrArg (fun z => Real.cosh (2 * g * t) ^ 2 * z) hsolve
      field_simp [hcosh_ne] at hmul_cosh
      exact hmul_cosh
    rw [← hT_val]
    exact hT_hasSum

/-- `tsum` form of the exact Fock-space mean photon number:
`∑'_{m=0}^∞ m ‖ψ_m(t)‖² = sinh²(2 g t)`. -/
theorem squeezedVacuum_mean_photon_number (g t : ℝ) :
    (∑' m : ℕ, (m : ℝ) * ‖squeezedVacuum g t m‖ ^ 2) = Real.sinh (2 * g * t) ^ 2 :=
  (squeezedVacuum_hasSum_photon_number g t).tsum_eq

/-- Composition with `parametric_squeezing_photon_growth` from `SpinBosonCutoff.lean`:
for the exact Fock-space Schrödinger solution `ψ(t)` of `H_sq = i g ((a†)² - a²)`
starting from `|0⟩`, the mean photon number grows exponentially:
`∑'_{m=0}^∞ m ‖ψ_m(t)‖² ≥ (1/4) exp(4 g t) - 1/2`. -/
theorem squeezedVacuum_photon_growth_lower_bound (g t : ℝ) :
    (∑' m : ℕ, (m : ℝ) * ‖squeezedVacuum g t m‖ ^ 2) ≥
      (1 / 4 : ℝ) * Real.exp (4 * g * t) - 1 / 2 := by
  rw [squeezedVacuum_mean_photon_number]
  exact parametric_squeezing_photon_growth g t

/-! ### Section 4: Exact Bogoliubov Heisenberg Solution -/

/-- Exact Heisenberg-evolved bosonic annihilation operator
`a(t) = cosh(2 g t) a + sinh(2 g t) a†` on Fock space `ℕ → ℂ`. -/
noncomputable def bogoliubovAnnih (g t : ℝ) : Module.End ℂ (ℕ → ℂ) :=
  ((Real.cosh (2 * g * t) : ℝ) : ℂ) • fockAnnih +
    ((Real.sinh (2 * g * t) : ℝ) : ℂ) • fockCreate

/-- Exact Heisenberg-evolved bosonic creation operator
`a†(t) = sinh(2 g t) a + cosh(2 g t) a†` on Fock space `ℕ → ℂ`. -/
noncomputable def bogoliubovCreate (g t : ℝ) : Module.End ℂ (ℕ → ℂ) :=
  ((Real.sinh (2 * g * t) : ℝ) : ℂ) • fockAnnih +
    ((Real.cosh (2 * g * t) : ℝ) : ℂ) • fockCreate

theorem bogoliubovAnnih_zero (g : ℝ) : bogoliubovAnnih g 0 = fockAnnih := by
  simp [bogoliubovAnnih]

theorem bogoliubovCreate_zero (g : ℝ) : bogoliubovCreate g 0 = fockCreate := by
  simp [bogoliubovCreate]

/-- Algebraic commutator identity `i [H_sq, a] = 2 g a†` in `Module.End ℂ (ℕ → ℂ)`. -/
theorem squeezingHamiltonian_comm_annih (g : ℝ) :
    Complex.I • (squeezingHamiltonian g * fockAnnih - fockAnnih * squeezingHamiltonian g) =
      ((2 * g : ℝ) : ℂ) • fockCreate := by
  have hccr : fockAnnih * fockCreate = fockCreate * fockAnnih + 1 :=
    eq_add_of_sub_eq' fock_ccr
  have hcomm_create_sq :
      fockCreate * fockCreate * fockAnnih - fockAnnih * (fockCreate * fockCreate) =
        -((2 : ℂ) • fockCreate) := by
    calc fockCreate * fockCreate * fockAnnih - fockAnnih * (fockCreate * fockCreate)
        = fockCreate * (fockCreate * fockAnnih) - (fockAnnih * fockCreate) * fockCreate := by
            simp only [mul_assoc]
      _ = fockCreate * (fockCreate * fockAnnih) -
            (fockCreate * fockAnnih + 1) * fockCreate := by rw [hccr]
      _ = fockCreate * (fockCreate * fockAnnih) -
            fockCreate * (fockAnnih * fockCreate) - fockCreate := by
            simp only [add_mul, one_mul, mul_assoc]
            abel
      _ = fockCreate * (fockCreate * fockAnnih) -
            fockCreate * (fockCreate * fockAnnih + 1) - fockCreate := by rw [hccr]
      _ = -((2 : ℂ) • fockCreate) := by
            simp only [mul_add, mul_one, two_smul]
            abel
  ext ψ m
  have hc := congrArg (fun T : Module.End ℂ (ℕ → ℂ) => T ψ m) hcomm_create_sq
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hc
  simp only [squeezingHamiltonian, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_smul, map_sub]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination (Complex.I * Complex.I * (g : ℂ)) * hc -
    ((2 : ℂ) * (g : ℂ) * fockCreate ψ m) * hI2

/-- Algebraic commutator identity `i [H_sq, a†] = 2 g a` in `Module.End ℂ (ℕ → ℂ)`. -/
theorem squeezingHamiltonian_comm_create (g : ℝ) :
    Complex.I • (squeezingHamiltonian g * fockCreate - fockCreate * squeezingHamiltonian g) =
      ((2 * g : ℝ) : ℂ) • fockAnnih := by
  have hccr : fockAnnih * fockCreate = fockCreate * fockAnnih + 1 :=
    eq_add_of_sub_eq' fock_ccr
  have hcomm_annih_sq :
      fockAnnih * fockAnnih * fockCreate - fockCreate * (fockAnnih * fockAnnih) =
        (2 : ℂ) • fockAnnih := by
    calc fockAnnih * fockAnnih * fockCreate - fockCreate * (fockAnnih * fockAnnih)
        = fockAnnih * (fockAnnih * fockCreate) - (fockCreate * fockAnnih) * fockAnnih := by
            simp only [mul_assoc]
      _ = fockAnnih * (fockCreate * fockAnnih + 1) - (fockCreate * fockAnnih) * fockAnnih := by
            rw [hccr]
      _ = (fockAnnih * fockCreate) * fockAnnih + fockAnnih -
            (fockCreate * fockAnnih) * fockAnnih := by
            simp only [mul_add, mul_one, mul_assoc]
      _ = (fockCreate * fockAnnih + 1) * fockAnnih + fockAnnih -
            (fockCreate * fockAnnih) * fockAnnih := by rw [hccr]
      _ = (2 : ℂ) • fockAnnih := by
            simp only [add_mul, one_mul, two_smul]
            abel
  ext ψ m
  have ha := congrArg (fun T : Module.End ℂ (ℕ → ℂ) => T ψ m) hcomm_annih_sq
  simp only [LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha
  simp only [squeezingHamiltonian, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_smul, map_sub]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination -(Complex.I * Complex.I * (g : ℂ)) * ha -
    ((2 : ℂ) * (g : ℂ) * fockAnnih ψ m) * hI2

/-- Commutator `i [H_sq, a(t)] = 2 g a†(t)` in `Module.End ℂ (ℕ → ℂ)`. -/
theorem squeezingHamiltonian_comm_bogoliubovAnnih (g t : ℝ) :
    Complex.I •
      (squeezingHamiltonian g * bogoliubovAnnih g t -
       bogoliubovAnnih g t * squeezingHamiltonian g) =
    ((2 * g : ℝ) : ℂ) • bogoliubovCreate g t := by
  ext ψ m
  have ha := congrArg (fun T : Module.End ℂ (ℕ → ℂ) => T ψ m) (squeezingHamiltonian_comm_annih g)
  have hc := congrArg (fun T : Module.End ℂ (ℕ → ℂ) => T ψ m) (squeezingHamiltonian_comm_create g)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at ha hc
  simp only [bogoliubovAnnih, bogoliubovCreate, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, mul_apply_eq_comp, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul, map_add, map_smul]
  linear_combination ((Real.cosh (2 * g * t) : ℝ) : ℂ) * ha +
    ((Real.sinh (2 * g * t) : ℝ) : ℂ) * hc

/-- Commutator `i [H_sq, a†(t)] = 2 g a(t)` in `Module.End ℂ (ℕ → ℂ)`. -/
theorem squeezingHamiltonian_comm_bogoliubovCreate (g t : ℝ) :
    Complex.I •
      (squeezingHamiltonian g * bogoliubovCreate g t -
       bogoliubovCreate g t * squeezingHamiltonian g) =
    ((2 * g : ℝ) : ℂ) • bogoliubovAnnih g t := by
  ext ψ m
  have ha := congrArg (fun T : Module.End ℂ (ℕ → ℂ) => T ψ m) (squeezingHamiltonian_comm_annih g)
  have hc := congrArg (fun T : Module.End ℂ (ℕ → ℂ) => T ψ m) (squeezingHamiltonian_comm_create g)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at ha hc
  simp only [bogoliubovAnnih, bogoliubovCreate, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, mul_apply_eq_comp, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul, map_add, map_smul]
  linear_combination ((Real.sinh (2 * g * t) : ℝ) : ℂ) * ha +
    ((Real.cosh (2 * g * t) : ℝ) : ℂ) * hc

/-- Exact Heisenberg equation of motion for `a(t)`:
`d/dt a(t) = i [H_sq, a(t)] = 2 g a†(t)` on every Fock state `ψ : ℕ → ℂ`. -/
theorem bogoliubovAnnih_heisenberg (g t : ℝ) (ψ : ℕ → ℂ) (m : ℕ) :
    HasDerivAt (fun s : ℝ => bogoliubovAnnih g s ψ m)
      (Complex.I *
        ((squeezingHamiltonian g * bogoliubovAnnih g t -
          bogoliubovAnnih g t * squeezingHamiltonian g) ψ m)) t := by
  have hcomm := congrArg (fun T : Module.End ℂ (ℕ → ℂ) => T ψ m)
    (squeezingHamiltonian_comm_bogoliubovAnnih g t)
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hcomm
  rw [hcomm]
  have hlin : HasDerivAt (fun s : ℝ => 2 * g * s) (2 * g) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * g)
  have hch_r : HasDerivAt (fun s : ℝ => Real.cosh (2 * g * s))
      (Real.sinh (2 * g * t) * (2 * g)) t :=
    (Real.hasDerivAt_cosh (2 * g * t)).comp t hlin
  have hsh_r : HasDerivAt (fun s : ℝ => Real.sinh (2 * g * s))
      (Real.cosh (2 * g * t) * (2 * g)) t :=
    (Real.hasDerivAt_sinh (2 * g * t)).comp t hlin
  have hch := hasDerivAt_ofReal_comp hch_r
  have hsh := hasDerivAt_ofReal_comp hsh_r
  have hfun : (fun s : ℝ => bogoliubovAnnih g s ψ m) =
      fun s => ((Real.cosh (2 * g * s) : ℝ) : ℂ) * fockAnnih ψ m +
        ((Real.sinh (2 * g * s) : ℝ) : ℂ) * fockCreate ψ m := by
    ext s
    simp [bogoliubovAnnih]
  rw [hfun]
  have hsum := (hch.mul_const (fockAnnih ψ m)).add (hsh.mul_const (fockCreate ψ m))
  convert hsum using 1
  simp only [bogoliubovCreate, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Exact Heisenberg equation of motion for `a†(t)`:
`d/dt a†(t) = i [H_sq, a†(t)] = 2 g a(t)` on every Fock state `ψ : ℕ → ℂ`. -/
theorem bogoliubovCreate_heisenberg (g t : ℝ) (ψ : ℕ → ℂ) (m : ℕ) :
    HasDerivAt (fun s : ℝ => bogoliubovCreate g s ψ m)
      (Complex.I *
        ((squeezingHamiltonian g * bogoliubovCreate g t -
          bogoliubovCreate g t * squeezingHamiltonian g) ψ m)) t := by
  have hcomm := congrArg (fun T : Module.End ℂ (ℕ → ℂ) => T ψ m)
    (squeezingHamiltonian_comm_bogoliubovCreate g t)
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hcomm
  rw [hcomm]
  have hlin : HasDerivAt (fun s : ℝ => 2 * g * s) (2 * g) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * g)
  have hch_r : HasDerivAt (fun s : ℝ => Real.cosh (2 * g * s))
      (Real.sinh (2 * g * t) * (2 * g)) t :=
    (Real.hasDerivAt_cosh (2 * g * t)).comp t hlin
  have hsh_r : HasDerivAt (fun s : ℝ => Real.sinh (2 * g * s))
      (Real.cosh (2 * g * t) * (2 * g)) t :=
    (Real.hasDerivAt_sinh (2 * g * t)).comp t hlin
  have hch := hasDerivAt_ofReal_comp hch_r
  have hsh := hasDerivAt_ofReal_comp hsh_r
  have hfun : (fun s : ℝ => bogoliubovCreate g s ψ m) =
      fun s => ((Real.sinh (2 * g * s) : ℝ) : ℂ) * fockAnnih ψ m +
        ((Real.cosh (2 * g * s) : ℝ) : ℂ) * fockCreate ψ m := by
    ext s
    simp [bogoliubovCreate]
  rw [hfun]
  have hsum := (hsh.mul_const (fockAnnih ψ m)).add (hch.mul_const (fockCreate ψ m))
  convert hsum using 1
  simp only [bogoliubovAnnih, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The Bogoliubov transformation preserves the canonical commutation relation
`[a(t), a†(t)] = 1` for all `g, t : ℝ`. -/
theorem bogoliubov_ccr (g t : ℝ) :
    bogoliubovAnnih g t * bogoliubovCreate g t -
      bogoliubovCreate g t * bogoliubovAnnih g t = (1 : Module.End ℂ (ℕ → ℂ)) := by
  unfold bogoliubovAnnih bogoliubovCreate
  set ch : ℂ := ((Real.cosh (2 * g * t) : ℝ) : ℂ)
  set sh : ℂ := ((Real.sinh (2 * g * t) : ℝ) : ℂ)
  have hexpand :
      (ch • fockAnnih + sh • fockCreate) * (sh • fockAnnih + ch • fockCreate) -
        (sh • fockAnnih + ch • fockCreate) * (ch • fockAnnih + sh • fockCreate) =
      (ch ^ 2 - sh ^ 2) • (fockAnnih * fockCreate - fockCreate * fockAnnih) := by
    ext ψ m
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_smul]
    ring
  rw [hexpand, fock_ccr]
  have hcs : ch ^ 2 - sh ^ 2 = 1 := by
    simp only [ch, sh]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Real.cosh_sq_sub_sinh_sq, Complex.ofReal_one]
  rw [hcs, one_smul]

/-- Action of `a(t)` on the vacuum: `a(t) |0⟩ = sinh(2 g t) |1⟩`. -/
theorem bogoliubovAnnih_vacuum (g t : ℝ) (m : ℕ) :
    bogoliubovAnnih g t fockVacuum m =
      if m = 1 then ((Real.sinh (2 * g * t) : ℝ) : ℂ) else 0 := by
  simp only [bogoliubovAnnih, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, fockAnnih_vacuum, Pi.zero_apply,
    mul_zero, zero_add, fockCreate_vacuum]
  split_ifs <;> simp

/-- Exact Bogoliubov Heisenberg vacuum expectation value of the photon number
operator `n(t) = a†(t) a(t)`:
`⟨0 | a†(t) a(t) | 0⟩ = sinh²(2 g t)`. -/
theorem bogoliubov_vacuum_photon_number (g t : ℝ) :
    (bogoliubovCreate g t * bogoliubovAnnih g t) fockVacuum 0 =
      ((Real.sinh (2 * g * t) ^ 2 : ℝ) : ℂ) := by
  simp only [mul_apply_eq_comp, bogoliubovCreate, LinearMap.add_apply,
    LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    fockCreate_apply_zero, mul_zero, add_zero, fockAnnih_apply,
    bogoliubovAnnih_vacuum]
  simp [sq]

/-- Equivalent norm-squared form `‖a(t) |0⟩‖² = ∑_m ‖(a(t) |0⟩)_m‖² = sinh²(2 g t)`. -/
theorem bogoliubov_vacuum_norm_sq (g t : ℝ) :
    HasSum (fun m : ℕ => ‖bogoliubovAnnih g t fockVacuum m‖ ^ 2)
      (Real.sinh (2 * g * t) ^ 2) := by
  have hsingle : HasSum
      (fun m : ℕ => if m = 1 then Real.sinh (2 * g * t) ^ 2 else 0)
      (Real.sinh (2 * g * t) ^ 2) :=
    hasSum_ite_eq 1 (Real.sinh (2 * g * t) ^ 2)
  refine hsingle.congr_fun fun m => ?_
  rw [bogoliubovAnnih_vacuum]
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp

/-- The 2×2 Bogoliubov symplectic matrix `M(t)` on `span{a, a†}`. -/
noncomputable def bogoliubovMatrix (g t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.cosh (2 * g * t), Real.sinh (2 * g * t)],
    ![Real.sinh (2 * g * t), Real.cosh (2 * g * t)]]

/-- The 2×2 Bogoliubov generator matrix `K(g) = 2 g σ_x`. -/
def bogoliubovGenerator (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 2 * g], ![2 * g, 0]]

theorem bogoliubovMatrix_zero (g : ℝ) : bogoliubovMatrix g 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bogoliubovMatrix]

theorem bogoliubovMatrix_det (g t : ℝ) : (bogoliubovMatrix g t).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [bogoliubovMatrix, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simpa [sq] using Real.cosh_sq_sub_sinh_sq (2 * g * t)

theorem bogoliubovMatrix_deriv (g t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ => bogoliubovMatrix g s i j)
      ((bogoliubovGenerator g * bogoliubovMatrix g t) i j) t := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * g * s) (2 * g) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * g)
  have hch : HasDerivAt (fun s : ℝ => Real.cosh (2 * g * s))
      (2 * g * Real.sinh (2 * g * t)) t := by
    have h : HasDerivAt (fun s : ℝ => Real.cosh (2 * g * s))
        (Real.sinh (2 * g * t) * (2 * g)) t :=
      (Real.hasDerivAt_cosh (2 * g * t)).comp t hlin
    convert h using 1
    ring
  have hsh : HasDerivAt (fun s : ℝ => Real.sinh (2 * g * s))
      (2 * g * Real.cosh (2 * g * t)) t := by
    have h : HasDerivAt (fun s : ℝ => Real.sinh (2 * g * s))
        (Real.cosh (2 * g * t) * (2 * g)) t :=
      (Real.hasDerivAt_sinh (2 * g * t)).comp t hlin
    convert h using 1
    ring
  fin_cases i <;> fin_cases j <;>
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [bogoliubovMatrix, bogoliubovGenerator]
    first | exact hch | exact hsh

/-! ### Section 5: Combined Proposition 8(b) Closure and Nontrivial Witness -/

/-- **Proposition 8(b) (Exact Parametric Squeezing Photon Growth)**:
For any coupling `g : ℝ` and evolution time `t : ℝ`, the parametric squeezing
Hamiltonian `H_sq = i g ((a†)² - a²)` on bosonic Fock space `ℕ → ℂ` satisfies:
1. `squeezedVacuum g t` starts in `|0⟩` at `t = 0`, solves the exact Fock-space
   Schrödinger equation `d/dt ψ_m(t) = -i (H_sq ψ(t))_m` for every `m : ℕ`,
   has unit `ℓ²` norm `∑_m ‖ψ_m(t)‖² = 1`, and has exact mean photon number
   `∑_m m ‖ψ_m(t)‖² = sinh²(2 g t)`.
2. The Bogoliubov Heisenberg operators `a(t) = cosh(2 g t) a + sinh(2 g t) a†`,
   `a†(t) = sinh(2 g t) a + cosh(2 g t) a†` start at `(a, a†)`, preserve
   `[a(t), a†(t)] = 1`, solve `d/dt a(t) = i [H_sq, a(t)] = 2 g a†(t)`, and give
   the identical vacuum expectation value `⟨0 | a†(t) a(t) | 0⟩ = sinh²(2 g t)`.
3. The mean photon number grows exponentially:
   `∑_m m ‖ψ_m(t)‖² ≥ (1/4) exp(4 g t) - 1/2`. -/
theorem proposition_8b_parametric_squeezing (g t : ℝ) :
    squeezedVacuum g 0 = fockVacuum ∧
    (∀ m : ℕ, HasDerivAt (fun s : ℝ => squeezedVacuum g s m)
      (-Complex.I * squeezingHamiltonian g (squeezedVacuum g t) m) t) ∧
    HasSum (fun m : ℕ => ‖squeezedVacuum g t m‖ ^ 2) 1 ∧
    HasSum (fun m : ℕ => (m : ℝ) * ‖squeezedVacuum g t m‖ ^ 2) (Real.sinh (2 * g * t) ^ 2) ∧
    bogoliubovAnnih g 0 = fockAnnih ∧
    bogoliubovAnnih g t * bogoliubovCreate g t -
      bogoliubovCreate g t * bogoliubovAnnih g t = 1 ∧
    (∀ (ψ : ℕ → ℂ) (m : ℕ), HasDerivAt (fun s : ℝ => bogoliubovAnnih g s ψ m)
      (Complex.I *
        ((squeezingHamiltonian g * bogoliubovAnnih g t -
          bogoliubovAnnih g t * squeezingHamiltonian g) ψ m)) t) ∧
    (bogoliubovCreate g t * bogoliubovAnnih g t) fockVacuum 0 =
      ((Real.sinh (2 * g * t) ^ 2 : ℝ) : ℂ) ∧
    (∑' m : ℕ, (m : ℝ) * ‖squeezedVacuum g t m‖ ^ 2) ≥
      (1 / 4 : ℝ) * Real.exp (4 * g * t) - 1 / 2 :=
  ⟨squeezedVacuum_zero g,
   squeezedVacuum_schrodinger g t,
   squeezedVacuum_hasSum_norm_sq g t,
   squeezedVacuum_hasSum_photon_number g t,
   bogoliubovAnnih_zero g,
   bogoliubov_ccr g t,
   bogoliubovAnnih_heisenberg g t,
   bogoliubov_vacuum_photon_number g t,
   squeezedVacuum_photon_growth_lower_bound g t⟩

/-- Nontrivial witness instance for Proposition 8(b): at `g = 1, t = 1`,
all Schrödinger and Bogoliubov identities hold, the exact mean photon number
equals `sinh²(2)`, and it strictly exceeds `10` (via `(1/4) exp(4) - 1/2`). -/
theorem proposition_8b_witness :
    (∑' m : ℕ, (m : ℝ) * ‖squeezedVacuum 1 1 m‖ ^ 2) = Real.sinh 2 ^ 2 ∧
    (bogoliubovCreate 1 1 * bogoliubovAnnih 1 1) fockVacuum 0 =
      ((Real.sinh 2 ^ 2 : ℝ) : ℂ) ∧
    (10 : ℝ) < ∑' m : ℕ, (m : ℝ) * ‖squeezedVacuum 1 1 m‖ ^ 2 := by
  have h1 : (∑' m : ℕ, (m : ℝ) * ‖squeezedVacuum 1 1 m‖ ^ 2) = Real.sinh 2 ^ 2 := by
    simpa using squeezedVacuum_mean_photon_number 1 1
  have h2 : (bogoliubovCreate 1 1 * bogoliubovAnnih 1 1) fockVacuum 0 =
      ((Real.sinh 2 ^ 2 : ℝ) : ℂ) := by
    simpa using bogoliubov_vacuum_photon_number 1 1
  have hlb : (∑' m : ℕ, (m : ℝ) * ‖squeezedVacuum 1 1 m‖ ^ 2) ≥
      (1 / 4 : ℝ) * Real.exp 4 - 1 / 2 := by
    simpa using squeezedVacuum_photon_growth_lower_bound 1 1
  have hexp4 : (42 : ℝ) < Real.exp 4 := by
    have hsum : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp 1 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 4
    have h83 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hpow : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [hpow]
    have hpow_le : (8 / 3 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h83 4
    have h42 : (42 : ℝ) < (8 / 3 : ℝ) ^ 4 := by norm_num
    linarith
  exact ⟨h1, h2, by linarith⟩

end ImpurityComplexity
