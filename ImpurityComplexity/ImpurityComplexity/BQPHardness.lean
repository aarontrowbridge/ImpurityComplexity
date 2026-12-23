import ImpurityComplexity.GibbsLipschitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Finite-temperature BQP-completeness at N_orb = O(1) (Theorem 8)

This module formalizes the mathematical core of Section 7.2:
1. `exact_fermi_sea_eigenstate` & `exact_fermi_sea_evolution`: exact annihilation
   `H_gate |gs⟩ = 0` implies `H |gs⟩ = E_gs |gs⟩` and `e^{±i H t} |gs⟩ = e^{±i E_gs t} |gs⟩`
   (zero Stark shift, zero real-time phase drift).
2. `fermi_sea_ground_prob_ge` & `interacting_gibbs_ground_bound`: free-fermion thermal ground-state
   weight `∏_{p=1}^L (1 + e^{-β |ε_p|})⁻¹ ≥ 1 - L e^{-β Δ_min}`, combined with Lemma 14
   (`gibbs_lipschitz`) to bound `|Tr((ρ_β(H) - |gs⟩⟨gs|) X)| ≤ ε_quad + 2 β ‖H_gate‖`.
3. `IsB3Sidon` & `sidon_detuning_ge`: Sidon-set energy-balance uniqueness and `≥ Δ_min` detuning
   for every unprogrammed transition of the fixed 3-body `H_gate`.
4. `bqp_uncompute_amplitude`, `bqp_green_function_readout`, & `bqp_decision_gap`:
   `⟨ψ₀| V† (1 - 2 P_acc) V |ψ₀⟩ = 1 - 2 p_acc`, exact `Θ(1)` single-particle greater Green's
   function readout error bound `ε_th + ε_dyn`, and `±7/30` BQP decision separation at `δ = 1/10`.
5. `lorentzian_damping_error_le` & `lorentzian_bath_extension_bound`: continuous width-`γ`
   Lorentzian bath kernel approximation bound `4 L_C^2 L V^2 γ t ≤ δ / 8`.
-/

namespace ImpurityComplexity

open Matrix NormedSpace Complex
open scoped Matrix.Norms.L2Operator

/-! ### 1. Exact Fermi-sea eigenstate and zero phase drift -/

section FermiSeaEigenstate

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- If `H_quad *ᵥ ψ = E • ψ` and `H_gate *ᵥ ψ = 0`, then `(H_quad + H_gate) *ᵥ ψ = E • ψ`. -/
theorem exact_fermi_sea_eigenstate (H_quad H_gate : Matrix n n ℂ) (ψ : n → ℂ) (E : ℂ)
    (hquad : H_quad *ᵥ ψ = E • ψ) (hgate : H_gate *ᵥ ψ = 0) :
    (H_quad + H_gate) *ᵥ ψ = E • ψ := by
  rw [Matrix.add_mulVec, hquad, hgate, add_zero]

/-- Powers of `A` act on an eigenvector `ψ` as `E^k • ψ`. -/
lemma pow_mulVec_of_eigenvector (A : Matrix n n ℂ) (ψ : n → ℂ) (E : ℂ)
    (hA : A *ᵥ ψ = E • ψ) (k : ℕ) :
    (A ^ k) *ᵥ ψ = (E ^ k) • ψ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

/-- **Theorem 8 (Zero phase drift):** If `H *ᵥ ψ = E • ψ`, then for any `z : ℂ`,
    `exp(z • H) *ᵥ ψ = Complex.exp (z * E) • ψ`. -/
theorem exact_fermi_sea_evolution (H : Matrix n n ℂ) (ψ : n → ℂ) (E z : ℂ)
    (hH : H *ᵥ ψ = E • ψ) :
    (NormedSpace.exp (z • H)) *ᵥ ψ = Complex.exp (z * E) • ψ := by
  have hzH : (z • H) *ᵥ ψ = (z * E) • ψ := by
    rw [Matrix.smul_mulVec, hH, smul_smul]
  have hpow : ∀ k : ℕ, ((z • H) ^ k) *ᵥ ψ = ((z * E) ^ k) • ψ :=
    pow_mulVec_of_eigenvector (z • H) ψ (z * E) hzH
  ext i
  rw [Pi.smul_apply, smul_eq_mul]
  let L : Matrix n n ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => (M *ᵥ ψ) i
        map_add' := fun A B => by rw [Matrix.add_mulVec, Pi.add_apply]
        map_smul' := fun c A => by
          rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul] }
  have hsum_mat : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • ((z • H) ^ k)) (NormedSpace.exp (z • H)) := by
    have heq : NormedSpace.exp (z • H) = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • ((z • H) ^ k) :=
      congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) (z • H)
    rw [heq]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • H)).hasSum
  have hsum_L := hsum_mat.map L L.continuous
  have hterm : ∀ k : ℕ, L ((k.factorial : ℂ)⁻¹ • ((z • H) ^ k)) =
      ((k.factorial : ℂ)⁻¹ * (z * E) ^ k) * ψ i := by
    intro k
    change (((k.factorial : ℂ)⁻¹ • ((z • H) ^ k)) *ᵥ ψ) i = _
    rw [Matrix.smul_mulVec, hpow k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hsum_exp : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * (z * E) ^ k) * ψ i)
      (Complex.exp (z * E) * ψ i) := by
    have hexp : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * (z * E) ^ k) (Complex.exp (z * E)) := by
      have heq : Complex.exp (z * E) = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • ((z * E) ^ k) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) (z * E)
      rw [heq]
      simpa [smul_eq_mul] using (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z * E)).hasSum
    exact hexp.mul_right (ψ i)
  have hsum_L' : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * (z * E) ^ k) * ψ i)
      ((NormedSpace.exp (z • H) *ᵥ ψ) i) := by
    have hfn : (L ∘ fun k : ℕ => (k.factorial : ℂ)⁻¹ • ((z • H) ^ k)) =
        (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * (z * E) ^ k) * ψ i) :=
      funext hterm
    rw [← hfn]
    exact hsum_L
  exact hsum_L'.unique hsum_exp

end FermiSeaEigenstate

/-! ### 2. Free-fermion thermal ground-state fidelity & interacting Gibbs bound -/

section ThermalFidelity

/-- Elementary product bound: if `0 ≤ a_p ≤ 1` for all `p ∈ s`, then
    `∏_{p ∈ s} (1 - a_p) ≥ 1 - ∑_{p ∈ s} a_p`. -/
lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ p ∈ s, 0 ≤ a p) (ha1 : ∀ p ∈ s, a p ≤ 1) :
    1 - ∑ p ∈ s, a p ≤ ∏ p ∈ s, (1 - a p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have h1x : 0 ≤ 1 - a x := sub_nonneg.mpr hx1
    have hih := ih (fun p hp => ha0 p (Finset.mem_insert_of_mem hp))
                   (fun p hp => ha1 p (Finset.mem_insert_of_mem hp))
    have hsum_nonneg : 0 ≤ ∑ p ∈ s, a p :=
      Finset.sum_nonneg fun p hp => ha0 p (Finset.mem_insert_of_mem hp)
    nlinarith

/-- **Theorem 8 (Fermi-sea thermal weight):** For `L` free fermionic modes with single-particle
    gaps `|ε_p| ≥ Δ_min ≥ 0` and inverse temperature `β ≥ 0`, the Fermi-sea occupation probability
    satisfies `∏_{p ∈ s} (1 + e^{-β |ε_p|})⁻¹ ≥ 1 - |s| e^{-β Δ_min}`. -/
theorem fermi_sea_ground_prob_ge {ι : Type*} (s : Finset ι) (ε : ι → ℝ) {β Δ_min : ℝ}
    (hβ : 0 ≤ β) (hΔ : 0 ≤ Δ_min) (hgap : ∀ p ∈ s, Δ_min ≤ |ε p|) :
    1 - (s.card : ℝ) * Real.exp (-(β * Δ_min)) ≤
      ∏ p ∈ s, (1 + Real.exp (-(β * |ε p|)))⁻¹ := by
  have hle1 : Real.exp (-(β * Δ_min)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : ∀ p ∈ s, 1 - Real.exp (-(β * Δ_min)) ≤ (1 + Real.exp (-(β * |ε p|)))⁻¹ := by
    intro p hp
    have hexp_le : Real.exp (-(β * |ε p|)) ≤ Real.exp (-(β * Δ_min)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (hgap p hp) hβ
      linarith
    have hexp_pos : 0 < 1 + Real.exp (-(β * |ε p|)) := by positivity
    have hprod : (1 - Real.exp (-(β * Δ_min))) * (1 + Real.exp (-(β * |ε p|))) ≤ 1 := by
      have hpos1 : 0 ≤ Real.exp (-(β * Δ_min)) := (Real.exp_pos _).le
      have hpos2 : 0 ≤ Real.exp (-(β * |ε p|)) := (Real.exp_pos _).le
      nlinarith
    rw [← one_div, le_div_iff₀ hexp_pos]
    exact hprod
  have h2 : ∏ p ∈ s, (1 - Real.exp (-(β * Δ_min))) ≤
      ∏ p ∈ s, (1 + Real.exp (-(β * |ε p|)))⁻¹ :=
    by gcongr with p hp; exact h1 p hp
  have h3 := prod_one_sub_ge_one_sub_sum s (fun _ => Real.exp (-(β * Δ_min)))
    (fun _ _ => (Real.exp_pos _).le) (fun _ _ => hle1)
  simp only [Finset.sum_const, nsmul_eq_mul] at h3
  exact h3.trans h2

/-- **Theorem 8 (Combined interacting Gibbs ground-state bound):**
    Combining Lemma 14 (`gibbs_lipschitz`) with the quadratic thermal fidelity bound
    `‖Tr((ρ_β(H_quad) - P_gs) X)‖ ≤ ε_quad` gives
    `‖Tr((ρ_β(H_quad + H_gate) - P_gs) X)‖ ≤ ε_quad + 2 β ‖H_gate‖`. -/
theorem interacting_gibbs_ground_bound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (H_quad H_gate P_gs X : Matrix n n ℂ)
    (hHq : H_quad.IsHermitian) (hHg : H_gate.IsHermitian)
    {β ε_quad : ℝ} (hβ : 0 ≤ β) (hX : ‖X‖ ≤ 1)
    (hquad : ‖((gibbs H_quad β - P_gs) * X).trace‖ ≤ ε_quad) :
    ‖((gibbs (H_quad + H_gate) β - P_gs) * X).trace‖ ≤ ε_quad + 2 * β * ‖H_gate‖ := by
  have hlip := gibbs_lipschitz H_quad H_gate hHq hHg hβ X hX
  have hsplit : ((gibbs (H_quad + H_gate) β - P_gs) * X).trace =
      ((gibbs (H_quad + H_gate) β - gibbs H_quad β) * X).trace +
      ((gibbs H_quad β - P_gs) * X).trace := by
    rw [← Matrix.trace_add, ← add_mul]
    congr 2; abel
  rw [hsplit]
  calc ‖((gibbs (H_quad + H_gate) β - gibbs H_quad β) * X).trace +
        ((gibbs H_quad β - P_gs) * X).trace‖
      ≤ ‖((gibbs (H_quad + H_gate) β - gibbs H_quad β) * X).trace‖ +
        ‖((gibbs H_quad β - P_gs) * X).trace‖ := norm_add_le _ _
    _ ≤ 2 * β * ‖H_gate‖ + ε_quad := add_le_add hlip hquad
    _ = ε_quad + 2 * β * ‖H_gate‖ := add_comm _ _

end ThermalFidelity

/-! ### 3. Sidon-set energy-balance uniqueness and resonance detuning -/

section SidonSet

/-- A finite set of natural numbers satisfies the 3-body resonance-uniqueness (`B_3`/`B_6` Sidon)
    property if whenever `a₁ + a₂ + a₃ = b₁ + b₂ + b₃` with `a_i, b_j ∈ S`, the multisets
    `{a₁, a₂, a₃}` and `{b₁, b₂, b₃}` coincide. -/
def IsB3Sidon (S : Finset ℕ) : Prop :=
  ∀ a₁ ∈ S, ∀ a₂ ∈ S, ∀ a₃ ∈ S, ∀ b₁ ∈ S, ∀ b₂ ∈ S, ∀ b₃ ∈ S,
    a₁ + a₂ + a₃ = b₁ + b₂ + b₃ →
    ({a₁, a₂, a₃} : Multiset ℕ) = {b₁, b₂, b₃}

/-- Scaling an integer Sidon set by `Δ_min > 0` ensures every distinct 3-body energy balance
    `a₁ + a₂ + a₃ ≠ b₁ + b₂ + b₃` is detuned by at least `Δ_min`. -/
theorem sidon_detuning_ge {S : Finset ℕ} (hS : IsB3Sidon S) {Δ_min : ℝ} (hΔ : 0 < Δ_min)
    {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (ha₃ : a₃ ∈ S)
    (hb₁ : b₁ ∈ S) (hb₂ : b₂ ∈ S) (hb₃ : b₃ ∈ S)
    (hne : ({a₁, a₂, a₃} : Multiset ℕ) ≠ {b₁, b₂, b₃}) :
    Δ_min ≤ |((a₁ : ℝ) + a₂ + a₃ - (b₁ + b₂ + b₃)) * Δ_min| := by
  have hsum_ne : a₁ + a₂ + a₃ ≠ b₁ + b₂ + b₃ := fun heq =>
    hne (hS a₁ ha₁ a₂ ha₂ a₃ ha₃ b₁ hb₁ b₂ hb₂ b₃ hb₃ heq)
  have hdiff_ge : (1 : ℝ) ≤ |(a₁ : ℝ) + a₂ + a₃ - (b₁ + b₂ + b₃)| := by
    have hint : ((a₁ + a₂ + a₃ : ℕ) : ℤ) ≠ ((b₁ + b₂ + b₃ : ℕ) : ℤ) := by exact_mod_cast hsum_ne
    have habs : (1 : ℤ) ≤ |((a₁ + a₂ + a₃ : ℕ) : ℤ) - ((b₁ + b₂ + b₃ : ℕ) : ℤ)| := by
      have hne0 : ((a₁ + a₂ + a₃ : ℕ) : ℤ) - ((b₁ + b₂ + b₃ : ℕ) : ℤ) ≠ 0 := sub_ne_zero.mpr hint
      exact Int.one_le_abs hne0
    have hreal : (1 : ℝ) ≤ |((a₁ + a₂ + a₃ : ℕ) : ℝ) - ((b₁ + b₂ + b₃ : ℕ) : ℝ)| := by
      exact_mod_cast habs
    simpa [Nat.cast_add, add_assoc] using hreal
  rw [abs_mul, abs_of_pos hΔ]
  nlinarith

end SidonSet

/-! ### 4. Theorem 8: Θ(1) single-particle Green's function BQP readout & promise gap -/

section BQPReadout

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Theorem 8 (Uncomputation amplitude):** For unitary `V` (`Vᴴ * V = 1`), orthogonal projector
    `P_acc` (`P_accᴴ = P_acc`, `P_acc * P_acc = P_acc`), and unit vector `ψ₀` (`‖ψ₀‖ = 1`),
    with `U = Vᴴ * (1 - 2 • P_acc) * V`,
    `inner ℂ ψ₀ (U *ᵥ ψ₀) = 1 - 2 * ‖P_acc *ᵥ (V *ᵥ ψ₀)‖^2`. -/
theorem bqp_uncompute_amplitude (V P_acc : Matrix n n ℂ)
    (hV : Vᴴ * V = 1) (hPh : P_accᴴ = P_acc) (hP2 : P_acc * P_acc = P_acc)
    (ψ₀ : EuclideanSpace ℂ n) (hψ₀ : ‖ψ₀‖ = 1) :
    let U := Vᴴ * (1 - (2 : ℂ) • P_acc) * V
    let ϕ : EuclideanSpace ℂ n := (WithLp.equiv 2 _).symm (V *ᵥ ψ₀)
    let p_acc : ℝ := ‖((WithLp.equiv 2 _).symm (P_acc *ᵥ ϕ) : EuclideanSpace ℂ n)‖ ^ 2
    inner ℂ ψ₀ ((WithLp.equiv 2 _).symm (U *ᵥ ψ₀)) = ((1 - 2 * p_acc : ℝ) : ℂ) := by
  intro U ϕ p_acc
  have hU_exp : U = 1 - (2 : ℂ) • (Vᴴ * P_acc * V) := by
    simp only [U, mul_sub, sub_mul, mul_one, hV, Matrix.mul_smul, Matrix.smul_mul]
  have h1 : inner ℂ ψ₀ ((WithLp.equiv 2 _).symm ((1 : Matrix n n ℂ) *ᵥ ψ₀)) = (1 : ℂ) := by
    simp [hψ₀]
  have h2 : inner ℂ ψ₀ ((WithLp.equiv 2 _).symm ((Vᴴ * P_acc * V) *ᵥ ψ₀)) = (p_acc : ℂ) := by
    have hinner :
        inner ℂ ((WithLp.equiv 2 _).symm (P_acc *ᵥ ϕ) : EuclideanSpace ℂ n)
              ((WithLp.equiv 2 _).symm (P_acc *ᵥ ϕ) : EuclideanSpace ℂ n) = (p_acc : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp only [p_acc]; push_cast; rfl
    rw [← hinner]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Eq.comm, dotProduct_comm, Eq.comm]
    have hstep1 : star (P_acc *ᵥ (V *ᵥ ψ₀)) ⬝ᵥ (P_acc *ᵥ (V *ᵥ ψ₀)) =
        star (V *ᵥ ψ₀) ⬝ᵥ ((P_accᴴ * P_acc) *ᵥ (V *ᵥ ψ₀)) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    have hstep2 : star (V *ᵥ ψ₀) ⬝ᵥ (P_acc *ᵥ (V *ᵥ ψ₀)) =
        star ψ₀ ⬝ᵥ ((Vᴴ * P_acc * V) *ᵥ ψ₀) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
    change star ψ₀ ⬝ᵥ ((Vᴴ * P_acc * V) *ᵥ ψ₀) =
      star (P_acc *ᵥ (V *ᵥ ψ₀)) ⬝ᵥ (P_acc *ᵥ (V *ᵥ ψ₀))
    rw [hstep1, hPh, hP2, hstep2]
  rw [hU_exp]
  have hsplit : ((WithLp.equiv 2 _).symm (((1 - (2 : ℂ) • (Vᴴ * P_acc * V)) *ᵥ ψ₀)) :
      EuclideanSpace ℂ n) =
      ((WithLp.equiv 2 _).symm ((1 : Matrix n n ℂ) *ᵥ ψ₀)) -
      (2 : ℂ) • ((WithLp.equiv 2 _).symm ((Vᴴ * P_acc * V) *ᵥ ψ₀)) := by
    ext i
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [hsplit, inner_sub_right, inner_smul_right, h1, h2]
  push_cast
  ring

/-- **Theorem 8 (BQP Green's function readout error bound):**
    Combining thermal error `|G_β - G_gs| ≤ ε_th` and dynamical Krawtchouk/RWA error
    `|G_gs - e^{-i ω₀ t} (-i)^M (1 - 2 p_acc)| ≤ ε_dyn`, the full equilibrium greater Green's
    function satisfies `|G_β - e^{-i ω₀ t} (-i)^M (1 - 2 p_acc)| ≤ ε_th + ε_dyn`. -/
theorem bqp_green_function_readout {G_β G_gs : ℂ} {ω₀ t p_acc ε_th ε_dyn : ℝ} {M : ℕ}
    (hth : ‖G_β - G_gs‖ ≤ ε_th)
    (hdyn : ‖G_gs - Complex.exp (-(I * (ω₀ * t))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)‖ ≤ ε_dyn) :
    ‖G_β - Complex.exp (-(I * (ω₀ * t))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)‖ ≤
      ε_th + ε_dyn := by
  calc ‖G_β - Complex.exp (-(I * (ω₀ * t))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)‖
      = ‖(G_β - G_gs) +
         (G_gs - Complex.exp (-(I * (ω₀ * t))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ))‖ := by
        congr 1; ring
    _ ≤ ‖G_β - G_gs‖ +
        ‖G_gs - Complex.exp (-(I * (ω₀ * t))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ ε_th + ε_dyn := add_le_add hth hdyn

/-- **Theorem 8 (BQP promise separation):**
    If `|G_β - e^{-i ω₀ t} (-i)^M (1 - 2 p_acc)| ≤ δ` with `δ ≤ 1/10`, then the phase-rotated
    real part `r = Re(i^M e^{i ω₀ t} G_β)` separates YES (`p_acc ≥ 2/3 ⇒ r ≤ -7/30`) from
    NO (`p_acc ≤ 1/3 ⇒ r ≥ 7/30`). -/
theorem bqp_decision_gap {G_β : ℂ} {ω₀ t p_acc δ : ℝ} {M : ℕ}
    (hG : ‖G_β - Complex.exp (-(I * (ω₀ * t))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)‖ ≤ δ)
    (hδ : δ ≤ 1 / 10) :
    let r := (I ^ M * Complex.exp (I * (ω₀ * t)) * G_β).re
    (2 / 3 ≤ p_acc → r ≤ -(7 / 30)) ∧ (p_acc ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro r
  have hunit1 : ‖I ^ M‖ = 1 := by simp [norm_pow]
  have hunit2 : ‖Complex.exp (I * ((ω₀ : ℂ) * (t : ℂ)))‖ = 1 := by
    have : I * ((ω₀ : ℂ) * (t : ℂ)) = ((ω₀ * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hcancel :
      I ^ M * Complex.exp (I * (ω₀ * t)) *
        (Complex.exp (-(I * (ω₀ * t))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)) =
        ((1 - 2 * p_acc : ℝ) : ℂ) := by
    have hpow : I ^ M * (-I) ^ M = 1 := by
      rw [← mul_pow]
      have : I * (-I) = 1 := by simp
      rw [this, one_pow]
    have hexp : Complex.exp (I * (ω₀ * t)) * Complex.exp (-(I * (ω₀ * t))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc I ^ M * Complex.exp (I * (ω₀ * t)) *
          (Complex.exp (-(I * (ω₀ * t))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ))
        = (I ^ M * (-I) ^ M) *
          (Complex.exp (I * (ω₀ * t)) * Complex.exp (-(I * (ω₀ * t)))) *
          ((1 - 2 * p_acc : ℝ) : ℂ) := by ring
      _ = ((1 - 2 * p_acc : ℝ) : ℂ) := by rw [hpow, hexp, one_mul, one_mul]
  have hrot : ‖I ^ M * Complex.exp (I * (ω₀ * t)) * G_β - ((1 - 2 * p_acc : ℝ) : ℂ)‖ ≤ δ := by
    calc ‖I ^ M * Complex.exp (I * (ω₀ * t)) * G_β - ((1 - 2 * p_acc : ℝ) : ℂ)‖
        = ‖(I ^ M * Complex.exp (I * (ω₀ * t))) *
            (G_β - Complex.exp (-(I * (ω₀ * t))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ))‖ := by
          congr 1; rw [mul_sub, hcancel]
      _ = ‖I ^ M * Complex.exp (I * (ω₀ * t))‖ *
          ‖G_β - Complex.exp (-(I * (ω₀ * t))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)‖ :=
          norm_mul _ _
      _ = ‖G_β - Complex.exp (-(I * (ω₀ * t))) * (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)‖ := by
          rw [norm_mul, hunit1, hunit2, one_mul, one_mul]
      _ ≤ δ := hG
  have hre : |r - (1 - 2 * p_acc)| ≤ δ := by
    have h1 : |r - (1 - 2 * p_acc)| =
        |(I ^ M * Complex.exp (I * (ω₀ * t)) * G_β - ((1 - 2 * p_acc : ℝ) : ℂ)).re| := by
      simp [r]
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans hrot
  rw [abs_le] at hre
  constructor
  · intro hyes; linarith
  · intro hno; linarith

end BQPReadout

/-! ### 5. Theorem 8: Continuous Lorentzian bath extension -/

section LorentzianExtension

/-- Elementary damping bound: for `γ ≥ 0` and `|s| ≤ t`, `|e^{-γ |s|} - 1| ≤ γ t`. -/
theorem lorentzian_damping_error_le {γ s t : ℝ} (hγ : 0 ≤ γ) (hs : |s| ≤ t) :
    |Real.exp (-(γ * |s|)) - 1| ≤ γ * t := by
  have hnonneg : 0 ≤ γ * |s| := mul_nonneg hγ (abs_nonneg s)
  have hle1 : Real.exp (-(γ * |s|)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hge : 1 - γ * |s| ≤ Real.exp (-(γ * |s|)) := by
    have := Real.add_one_le_exp (-(γ * |s|))
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
  have hmul : γ * |s| ≤ γ * t := mul_le_mul_of_nonneg_left hs hγ
  linarith

/-- **Theorem 8 (Continuous Lorentzian bath extension):**
    Setting `γ = δ / (32 L_C^2 L V^2 t)` keeps the contour kernel error `4 L_C^2 L V^2 γ t ≤ δ / 8`,
    so Lemma 2 (`contour_stability`, Lipschitz constant 4) keeps `|G_cont^> - G_disc^>| ≤ δ / 2 ≤ δ`. -/
theorem lorentzian_bath_extension_bound {δ L_C L V t : ℝ}
    (hδ : 0 < δ) (hLC : 0 < L_C) (hL : 0 < L) (hV : 0 < V) (ht : 0 < t) :
    let γ := δ / (32 * L_C ^ 2 * L * V ^ 2 * t)
    4 * (4 * L_C ^ 2 * L * V ^ 2 * γ * t) ≤ δ := by
  intro γ
  have hden : 32 * L_C ^ 2 * L * V ^ 2 * t ≠ 0 := by positivity
  have heq : 4 * (4 * L_C ^ 2 * L * V ^ 2 * γ * t) = δ / 2 := by
    simp only [γ]
    field_simp
    ring
  linarith

end LorentzianExtension

end ImpurityComplexity
