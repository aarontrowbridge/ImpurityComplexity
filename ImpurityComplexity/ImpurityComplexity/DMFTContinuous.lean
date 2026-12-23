import ImpurityComplexity.DMFTKernel
import ImpurityComplexity.StaticsDiscrete

/-!
# Step 2 of the DMFT theorem in continuous time

On a contour in continuous time, `t²` times the Green's function of an impurity coupled to a
discrete bath is the hybridization function of another discrete bath, with levels `E_n - E_m`,
weights `t² (p_m + p_n) |⟨m|d|n⟩|²` and total weight `t²` (`iterate_isBath`,
`discrete_iterate_isBath`). With a drive the couplings of that bath depend on time
(`driven_iterate_isBath`). So the map sends kernels of baths to kernels of baths, and part (a) needs
no assumption on the later iterates (`dmft_finite_continuous`); for continuous baths, limits of
discrete ones, it holds with any smaller guard (`dmft_finite_continuum`).
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix ComplexConjugate
open scoped Matrix.Norms.L2Operator

/-! ### Contour Green's functions are bath kernels -/

section Contour

variable {n : Type*} [Fintype n] [DecidableEq n] {T : Type*} [LinearOrder T]

private lemma trace_heat_ne_zero [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (heat H (β : ℂ)).trace ≠ 0 := by
  obtain ⟨V, h1, -, hV⟩ := heat_spectral hH
  rw [hV, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, trace_diagonal]
  have h : ∑ i, Complex.exp (-(β : ℂ) * hH.eigenvalues i) =
      ((∑ i, Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h, Complex.ofReal_ne_zero]
  exact (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma thermalAvg_one [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalAvg H β 1 = 1 := by
  rw [thermalAvg, Matrix.mul_one, div_self (trace_heat_ne_zero hH β)]

/-- The operator `A` at complex time `z`: `e^{izH} A e^{-izH}`. -/
noncomputable def heis (H : Matrix n n ℂ) (z : ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  heat H (-(Complex.I * z)) * A * heat H (Complex.I * z)

/-- The contour Green's function `⟨T_C d(z) d†(z')⟩` of a system with Hamiltonian `H` in its thermal
    state. The point `s` of the contour has complex time `z s`; later points stand to the left, with
    the fermionic sign. -/
noncomputable def contourGreen (H : Matrix n n ℂ) (β : ℝ) (d : Matrix n n ℂ) (z : T → ℂ)
    (s s' : T) : ℂ :=
  if s' ≤ s then thermalAvg H β (heis H (z s) d * heis H (z s') dᴴ)
  else -thermalAvg H β (heis H (z s') dᴴ * heis H (z s) d)

/-- The hybridization function of a bath with levels `ω p` and weights `Γ p`, the form (Delta) with
    `Γ(ω) = π Σ_p Γ_p δ(ω - ω_p)`: `Σ_p Γ_p e^{-iω_p (z - z')} (θ(z, z') - n(ω_p))`. -/
noncomputable def bathKernel {ι : Type*} [Fintype ι] (β : ℝ) (ω Γ : ι → ℝ) (z : T → ℂ)
    (s s' : T) : ℂ :=
  ∑ p, (Γ p : ℂ) * Complex.exp (-Complex.I * ω p * (z s - z s')) *
    ((if s' ≤ s then 1 else 0) - fermiOcc β (ω p))

/-- `K` is the hybridization function of a discrete bath with total weight `W`. -/
def IsBath (β W : ℝ) (z : T → ℂ) (K : T → T → ℂ) : Prop :=
  ∃ (k : ℕ) (ω Γ : Fin k → ℝ), (∀ p, 0 ≤ Γ p) ∧ ∑ p, Γ p = W ∧ K = bathKernel β ω Γ z

private lemma bathKernel_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (β : ℝ)
    (ω Γ : ι → ℝ) (z : T → ℂ) : bathKernel β (ω ∘ e) (Γ ∘ e) z = bathKernel β ω Γ z := by
  funext s s'
  exact e.sum_comp fun p => (Γ p : ℂ) * Complex.exp (-Complex.I * ω p * (z s - z s')) *
    ((if s' ≤ s then 1 else 0) - fermiOcc β (ω p))

/-- **Lehmann representation on the contour.** The contour Green's function of every system has the
    form of the hybridization function of a bath, with levels `ω p` and weights `Γ p ≥ 0` that do
    not depend on the contour; the total weight is `⟨d d† + d† d⟩`. -/
theorem contourGreen_bath [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (d : Matrix n n ℂ) : ∃ ω Γ : n × n → ℝ, (∀ p, 0 ≤ Γ p) ∧
      ((∑ p, Γ p : ℝ) : ℂ) = thermalAvg H β (d * dᴴ + dᴴ * d) ∧
      ∀ z : T → ℂ, contourGreen H β d z = bathKernel β ω Γ z := by
  obtain ⟨ω, Γ, hΓ, hW, h⟩ := green_is_bath hH β d
  refine ⟨ω, Γ, hΓ, hW, fun z => ?_⟩
  funext s s'
  obtain ⟨h1, h2⟩ := h (Complex.I * z s) (Complex.I * z s')
  have he : ∀ p, Complex.exp (-(Complex.I * z s - Complex.I * z s') * ω p) =
      Complex.exp (-Complex.I * ω p * (z s - z s')) := fun p => by congr 1; ring
  simp only [he] at h1 h2
  unfold contourGreen bathKernel thermalAvg heis
  by_cases hs : s' ≤ s
  · simp only [hs, ite_true]
    rw [← Matrix.mul_assoc (heat H (β : ℂ)), h1]
  · simp only [hs, ite_false]
    rw [← Matrix.mul_assoc (heat H (β : ℂ)), h2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring

/-- **The exact iterates are baths.** For an annihilator, `d d† + d† d = 1`, the function `t² G` is
    the hybridization function of a discrete bath with weights `t² (p_m + p_n) |⟨m|d|n⟩|² ≥ 0` and
    total weight `t²`, the same bath on every contour. -/
theorem iterate_isBath [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    {d : Matrix n n ℂ} (hd : d * dᴴ + dᴴ * d = 1) (t : ℝ) :
    ∃ (k : ℕ) (ω Γ : Fin k → ℝ), (∀ p, 0 ≤ Γ p) ∧ ∑ p, Γ p = t ^ 2 ∧
      ∀ z : T → ℂ, (fun s s' => (t : ℂ) ^ 2 * contourGreen H β d z s s') = bathKernel β ω Γ z := by
  obtain ⟨ω, Γ, hΓ, hW, h⟩ := contourGreen_bath (T := T) hH β d
  rw [hd, thermalAvg_one hH] at hW
  have hW' : ∑ p, Γ p = 1 := by exact_mod_cast hW
  set e := (Fintype.equivFin (n × n)).symm
  refine ⟨_, ω ∘ e, (fun p => t ^ 2 * Γ p) ∘ e, fun p => mul_nonneg (sq_nonneg t) (hΓ _), ?_,
    fun z => ?_⟩
  · simp only [Function.comp_apply]
    rw [e.sum_comp (fun p => t ^ 2 * Γ p), ← Finset.mul_sum, hW', mul_one]
  · rw [bathKernel_comp, h z]
    funext s s'
    rw [bathKernel, bathKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast; ring

lemma DiscreteModel.d_car {m L : ℕ} (α : Fin m) :
    (DiscreteModel.d α : Matrix (Occ m L) (Occ m L) ℂ) * (DiscreteModel.d α)ᴴ +
      (DiscreteModel.d α)ᴴ * DiscreteModel.d α = 1 := by
  simp only [DiscreteModel.d, DiscreteModel.imp, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, ← add_kronecker]
  rw [add_comm, jw_car, ite_eq_left_iff.mpr (fun h => absurd rfl h), one_kronecker_one]

/-- **The impurity coupled to a discrete bath.** For the model `D` (impurity, hybridization and
    bath levels) the exact iterate `t² G` of the spin-orbital `α` is the hybridization function of a
    discrete bath with total weight `t²`. -/
theorem discrete_iterate_isBath {m L : ℕ} (D : DiscreteModel m L) (hh : D.Himp.IsHermitian)
    (α : Fin m) (β t : ℝ) :
    ∃ (k : ℕ) (ω Γ : Fin k → ℝ), (∀ p, 0 ≤ Γ p) ∧ ∑ p, Γ p = t ^ 2 ∧
      ∀ z : T → ℂ, (fun s s' => (t : ℂ) ^ 2 * contourGreen D.Ham β (DiscreteModel.d α) z s s') =
        bathKernel β ω Γ z :=
  iterate_isBath (D.Ham_herm hh) β (DiscreteModel.d_car α) t

end Contour

/-! ### Driven impurities: time-dependent couplings -/

section Driven

variable {n : Type*} [Fintype n] [DecidableEq n] {T : Type*} [LinearOrder T]

/-- The operator `A` at the point of complex time `z` of a driven system: `e^{τH₀} U† A U e^{-τH₀}`
    with `τ = -Im z`, where `U = u (Re z)` is the propagator from time `0` to the physical time
    `Re z`, and `H₀` the Hamiltonian at time `0`. -/
noncomputable def drivenOp (H₀ : Matrix n n ℂ) (u : ℝ → Matrix n n ℂ) (z : ℂ)
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  heat H₀ (z.im : ℂ) * ((u z.re)ᴴ * A * u z.re) * heat H₀ (-(z.im : ℂ))

/-- The contour Green's function of a driven system that starts in the thermal state of `H₀`. -/
noncomputable def drivenGreen (H₀ : Matrix n n ℂ) (β : ℝ) (d : Matrix n n ℂ) (u : ℝ → Matrix n n ℂ)
    (z : T → ℂ) (s s' : T) : ℂ :=
  if s' ≤ s then thermalAvg H₀ β (drivenOp H₀ u (z s) d * drivenOp H₀ u (z s') dᴴ)
  else -thermalAvg H₀ β (drivenOp H₀ u (z s') dᴴ * drivenOp H₀ u (z s) d)

/-- The hybridization function of a bath with levels `ω p` and couplings `v p x` at the physical
    time `x = Re z`: `Σ_p v_p(x) v̄_p(x') e^{-iω_p (z - z')} (θ(z, z') - n(ω_p))`. On the imaginary
    leg (`Re z = 0`) the couplings are those of time `0`. -/
noncomputable def drivenKernel {ι : Type*} [Fintype ι] (β : ℝ) (ω : ι → ℝ) (v : ι → ℝ → ℂ)
    (z : T → ℂ) (s s' : T) : ℂ :=
  ∑ p, v p (z s).re * conj (v p (z s').re) * Complex.exp (-Complex.I * ω p * (z s - z s')) *
    ((if s' ≤ s then 1 else 0) - fermiOcc β (ω p))

/-- `K` is the hybridization function of a discrete bath with time-dependent couplings. -/
def IsDrivenBath (β : ℝ) (z : T → ℂ) (K : T → T → ℂ) : Prop :=
  ∃ (k : ℕ) (ω : Fin k → ℝ) (v : Fin k → ℝ → ℂ), K = drivenKernel β ω v z

private lemma drivenKernel_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (β : ℝ)
    (ω : ι → ℝ) (v : ι → ℝ → ℂ) (z : T → ℂ) :
    drivenKernel β (ω ∘ e) (v ∘ e) z = drivenKernel β ω v z := by
  funext s s'
  exact e.sum_comp fun p => v p (z s).re * conj (v p (z s').re) *
    Complex.exp (-Complex.I * ω p * (z s - z s')) * ((if s' ≤ s then 1 else 0) - fermiOcc β (ω p))

/-- A bath with constant couplings `√Γ_p`. -/
lemma IsBath.isDrivenBath {β W : ℝ} {z : T → ℂ} {K : T → T → ℂ} (h : IsBath β W z K) :
    IsDrivenBath β z K := by
  obtain ⟨k, ω, Γ, hΓ, -, rfl⟩ := h
  refine ⟨k, ω, fun p _ => (Real.sqrt (Γ p) : ℂ), ?_⟩
  funext s s'
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hΓ p)]

private lemma exp_shift (ω : ℝ) (ζ ζ' : ℂ) :
    Complex.exp (Complex.I * ω * ζ.re) * Complex.exp (-(Complex.I * ω * ζ'.re)) *
        Complex.exp (-Complex.I * ω * (ζ - ζ')) =
      Complex.exp (ζ.im * ω) * Complex.exp (-(ζ'.im * ω)) := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  linear_combination (Complex.I * ω) * Complex.re_add_im ζ -
    (Complex.I * ω) * Complex.re_add_im ζ' - (ω * (ζ.im - ζ'.im)) * Complex.I_sq

/-- **Lehmann representation of a driven system.** With `D(x) = u(x)† d u(x)`, the contour Green's
    function times `t²` is the hybridization function of a bath with levels `E_n - E_m` and
    couplings `v_p(x) = t √(p_m + p_n) ⟨m|D(x)|n⟩ e^{iω_p x}`; their total weight at the time `x`
    is `t² ⟨D(x) D(x)† + D(x)† D(x)⟩`. -/
theorem drivenGreen_bath [Nonempty n] {H₀ : Matrix n n ℂ} (hH : H₀.IsHermitian) (β : ℝ)
    (d : Matrix n n ℂ) (u : ℝ → Matrix n n ℂ) (t : ℝ) :
    ∃ (ω : n × n → ℝ) (v : n × n → ℝ → ℂ),
      (∀ x, ((∑ p, ‖v p x‖ ^ 2 : ℝ) : ℂ) = (t : ℂ) ^ 2 * thermalAvg H₀ β
        ((u x)ᴴ * d * u x * ((u x)ᴴ * d * u x)ᴴ + ((u x)ᴴ * d * u x)ᴴ * ((u x)ᴴ * d * u x))) ∧
      ∀ z : T → ℂ, (fun s s' => (t : ℂ) ^ 2 * drivenGreen H₀ β d u z s s') =
        drivenKernel β ω v z := by
  obtain ⟨ω, w, a, b, hw, hg, hl, hab, ha, hb⟩ := lehmann hH β
  set D : ℝ → Matrix n n ℂ := fun x => (u x)ᴴ * d * u x with hD
  have hDH : ∀ x, (u x)ᴴ * dᴴ * u x = (D x)ᴴ := fun x => by
    simp only [hD, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hA : ∀ p (ζ : ℂ), a p (drivenOp H₀ u ζ d) =
      Complex.exp (ζ.im * ω p) * a p (D ζ.re) := fun p ζ => by
    have h := ha p (D ζ.re) (-(ζ.im : ℂ))
    rw [neg_neg] at h
    rw [drivenOp, h]
  have hB : ∀ p (ζ : ℂ), b p (drivenOp H₀ u ζ dᴴ) =
      Complex.exp (-(ζ.im * ω p)) * conj (a p (D ζ.re)) := fun p ζ => by
    have h := hb p (D ζ.re)ᴴ (-(ζ.im : ℂ))
    rw [neg_neg] at h
    rw [drivenOp, hDH, h, hab, neg_mul]
  set v : n × n → ℝ → ℂ := fun p x =>
    (t : ℂ) * (Real.sqrt (w p) : ℂ) * a p (D x) * Complex.exp (Complex.I * ω p * x) with hv
  have key : ∀ p (ζ ζ' : ℂ), (t : ℂ) ^ 2 * ((w p : ℂ) *
      (Complex.exp (ζ.im * ω p) * a p (D ζ.re) *
        (Complex.exp (-(ζ'.im * ω p)) * conj (a p (D ζ'.re))))) =
      v p ζ.re * conj (v p ζ'.re) * Complex.exp (-Complex.I * ω p * (ζ - ζ')) := by
    intro p ζ ζ'
    have hc : conj (Complex.exp (Complex.I * ω p * ζ'.re)) =
        Complex.exp (-(Complex.I * ω p * ζ'.re)) := by
      rw [← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    have hs : ((Real.sqrt (w p) : ℂ)) * (Real.sqrt (w p) : ℂ) = w p := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw p)]
    have h3 := exp_shift (ω p) ζ ζ'
    simp only [hv, map_mul, Complex.conj_ofReal, hc]
    calc (t : ℂ) ^ 2 * ((w p : ℂ) * (Complex.exp (ζ.im * ω p) * a p (D ζ.re) *
          (Complex.exp (-(ζ'.im * ω p)) * conj (a p (D ζ'.re)))))
        = (t : ℂ) ^ 2 * (Real.sqrt (w p) * Real.sqrt (w p)) * a p (D ζ.re) *
            conj (a p (D ζ'.re)) * (Complex.exp (ζ.im * ω p) * Complex.exp (-(ζ'.im * ω p))) := by
          rw [hs]; ring
      _ = _ := by rw [← h3]; ring
  refine ⟨ω, v, fun x => ?_, fun z => ?_⟩
  · change _ = _ * thermalAvg H₀ β (D x * (D x)ᴴ + (D x)ᴴ * D x)
    have hn : ∀ p, ‖v p x‖ ^ 2 = t ^ 2 * w p * ‖a p (D x)‖ ^ 2 := fun p => by
      have he : ‖Complex.exp (Complex.I * ω p * x)‖ = 1 := by rw [Complex.norm_exp]; simp
      simp only [hv, norm_mul, Complex.norm_real, he, mul_one, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (hw p)]
    simp only [hn]
    rw [thermalAvg, Matrix.mul_add, trace_add, add_div, ← Matrix.mul_assoc _ (D x),
      ← Matrix.mul_assoc _ (D x)ᴴ, hg, hl, ← Finset.sum_add_distrib, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hab, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  · funext s s'
    unfold drivenGreen drivenKernel thermalAvg
    by_cases hs : s' ≤ s
    · simp only [hs, ite_true]
      rw [← Matrix.mul_assoc (heat H₀ (β : ℂ)), hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hA, hB, ← key]
      push_cast; ring
    · simp only [hs, ite_false]
      rw [← Matrix.mul_assoc (heat H₀ (β : ℂ)), hl, mul_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hA, hB, ← key]
      push_cast; ring

/-- **With a drive the exact iterates are baths with time-dependent couplings.** For an
    annihilator, `d d† + d† d = 1`, the function `t² G` is the hybridization function of a discrete
    bath whose couplings depend on the physical time; at every time `x` where the propagator `u x`
    is unitary their total weight is `t²`. -/
theorem driven_iterate_isBath [Nonempty n] {H₀ : Matrix n n ℂ} (hH : H₀.IsHermitian) (β : ℝ)
    {d : Matrix n n ℂ} (hd : d * dᴴ + dᴴ * d = 1) (u : ℝ → Matrix n n ℂ) (t : ℝ) :
    ∃ (k : ℕ) (ω : Fin k → ℝ) (v : Fin k → ℝ → ℂ),
      (∀ x, u x ∈ unitaryGroup n ℂ → ∑ p, ‖v p x‖ ^ 2 = t ^ 2) ∧
      ∀ z : T → ℂ, (fun s s' => (t : ℂ) ^ 2 * drivenGreen H₀ β d u z s s') =
        drivenKernel β ω v z := by
  obtain ⟨ω, v, hW, h⟩ := drivenGreen_bath (T := T) hH β d u t
  set e := (Fintype.equivFin (n × n)).symm
  refine ⟨_, ω ∘ e, v ∘ e, fun x hx => ?_, fun z => by rw [drivenKernel_comp, h z]⟩
  have hU1 : u x * (u x)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hx
  have hU2 : (u x)ᴴ * u x = 1 := Matrix.mem_unitaryGroup_iff'.mp hx
  have hc : (u x)ᴴ * d * u x * ((u x)ᴴ * d * u x)ᴴ +
      ((u x)ᴴ * d * u x)ᴴ * ((u x)ᴴ * d * u x) = 1 := by
    have h3 : ∀ X, u x * ((u x)ᴴ * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, h3]
    rw [← Matrix.mul_add, ← Matrix.mul_assoc d, ← Matrix.mul_assoc dᴴ, ← Matrix.add_mul, hd,
      Matrix.one_mul, hU2]
  have h4 := hW x
  rw [hc, thermalAvg_one hH, mul_one] at h4
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun p => ‖v p x‖ ^ 2)]
  exact_mod_cast h4

lemma isDrivenBath_drivenGreen [Nonempty n] {H₀ : Matrix n n ℂ} (hH : H₀.IsHermitian) (β : ℝ)
    (d : Matrix n n ℂ) (u : ℝ → Matrix n n ℂ) (t : ℝ) (z : T → ℂ) :
    IsDrivenBath β z ((t ^ 2 : ℝ) • drivenGreen H₀ β d u z) := by
  obtain ⟨ω, v, -, h⟩ := drivenGreen_bath (T := T) hH β d u t
  refine ⟨_, ω ∘ (Fintype.equivFin (n × n)).symm, v ∘ (Fintype.equivFin (n × n)).symm, ?_⟩
  rw [drivenKernel_comp, ← h z]
  funext s s'
  simp [Complex.real_smul]

private lemma heat_conjTranspose {H : Matrix n n ℂ} (hH : H.IsHermitian) (x : ℝ) :
    (heat H (Complex.I * x))ᴴ = heat H (-(Complex.I * x)) := by
  rw [heat, heat, ← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_neg, hH.eq]
  congr 2
  simp

/-- **Without a drive** the propagators are `u x = e^{-iHx}`, and the driven Green's function is
    the contour Green's function. -/
lemma drivenGreen_static {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (d : Matrix n n ℂ)
    (z : T → ℂ) : drivenGreen H β d (fun x => heat H (Complex.I * x)) z = contourGreen H β d z := by
  have h : ∀ (ζ : ℂ) (A : Matrix n n ℂ),
      drivenOp H (fun x => heat H (Complex.I * x)) ζ A = heis H ζ A := fun ζ A => by
    rw [drivenOp, heat_conjTranspose hH, heis]
    have e1 : (ζ.im : ℂ) + -(Complex.I * ζ.re) = -(Complex.I * ζ) := by
      linear_combination (-Complex.I) * Complex.re_add_im ζ + ζ.im * Complex.I_sq
    have e2 : Complex.I * ζ.re + -(ζ.im : ℂ) = Complex.I * ζ := by
      linear_combination Complex.I * Complex.re_add_im ζ - ζ.im * Complex.I_sq
    rw [← e1, ← e2, heat_add, heat_add]
    simp only [Matrix.mul_assoc]
  funext s s'
  simp only [drivenGreen, contourGreen, h]

end Driven

/-! ### The iteration in continuous time -/

section Iteration

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {T : Type*} [LinearOrder T]

/-- The kernels of discrete baths, with couplings that may depend on time: `J g` for the functions
    `g` whose values `ev g` on the contour have the form `drivenKernel`. -/
def bathKernels (ev : F →ₗ[ℝ] T → T → ℂ) (J : F →ₗ[ℝ] E) (β : ℝ) (z : T → ℂ) : Set E :=
  {Δ | ∃ g, Δ = J g ∧ IsDrivenBath β z (ev g)}

/-- The functional `G` integrates out baths: at the kernel of a discrete bath its values are the
    contour Green's function of a system of impurity and bath, with Hamiltonian `H₀` at time `0`
    and propagators `u`. This is how the functional is defined, by integrating out the bath. -/
def IntegratesOut (ev : F →ₗ[ℝ] T → T → ℂ) (J : F →ₗ[ℝ] E) (β : ℝ) (z : T → ℂ) (G : E → F) :
    Prop :=
  ∀ Δ ∈ bathKernels ev J β z, ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (_ : Nonempty N)
    (H₀ d : Matrix N N ℂ) (u : ℝ → Matrix N N ℂ), H₀.IsHermitian ∧ ev (G Δ) = drivenGreen H₀ β d u z

variable {ev : F →ₗ[ℝ] T → T → ℂ} {J : F →ₗ[ℝ] E} {β : ℝ} {z : T → ℂ} {G : E → F}

/-- **Step 2 in continuous time.** If `G` integrates out baths, the map `Δ ↦ t² G[Δ]` sends kernels
    of baths to kernels of baths. -/
theorem dmftMap_mem_bathKernels (hG : IntegratesOut ev J β z G) (t : ℝ) {Δ : E}
    (hΔ : Δ ∈ bathKernels ev J β z) : dmftMap J t G Δ ∈ bathKernels ev J β z := by
  obtain ⟨N, _, _, _, H₀, d, u, hH, he⟩ := hG Δ hΔ
  refine ⟨t ^ 2 • G Δ, by rw [dmftMap, map_smul], ?_⟩
  rw [map_smul, he]
  exact isDrivenBath_drivenGreen hH β d u t z

/-- **Finite iterations in continuous time.** Let `G` integrate out baths, and let the contour
    stability estimate hold around kernels of baths. If the exact iteration starts at the
    kernel of a bath, all exact iterates are kernels of baths, and the estimate of part (a) holds
    with no assumption on them. -/
theorem dmft_finite_continuous {t c L g η : ℝ} {R : ℕ} (hJ : ∀ f, ‖J f‖ ≤ L ^ 2 * ‖f‖)
    (hc : 0 ≤ c) (hG : IntegratesOut ev J β z G)
    (hstab : ∀ Δ ∈ bathKernels ev J β z, ∀ Δ', c * ‖Δ' - Δ‖ ≤ g →
      ‖G Δ' - G Δ‖ ≤ 4 * c * ‖Δ' - Δ‖)
    {Δ Δt : ℕ → E} {Gt : ℕ → F} (h0 : Δ 0 ∈ bathKernels ev J β z)
    (hΔ : ∀ r < R, Δ (r + 1) = dmftMap J t G (Δ r))
    (hGt : ∀ r < R, ‖Gt r - G (Δt r)‖ ≤ η) (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • J (Gt r))
    (he0 : c * ‖Δt 0 - Δ 0‖ ≤ g) (hR : c * dmftError c t L ‖Δt 0 - Δ 0‖ η (R - 1) ≤ g) :
    (∀ r ≤ R, Δ r ∈ bathKernels ev J β z) ∧
      (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ dmftError c t L ‖Δt 0 - Δ 0‖ η r) ∧
      (c * ‖Δt R - Δ R‖ ≤ g → ‖G (Δt R) - G (Δ R)‖ ≤ 4 * c * ‖Δt R - Δ R‖) := by
  have hP : ∀ r ≤ R, Δ r ∈ bathKernels ev J β z := by
    intro r
    induction r with
    | zero => intro _; exact h0
    | succ r ih =>
      intro hr
      rw [hΔ r (by omega)]
      exact dmftMap_mem_bathKernels hG t (ih (by omega))
  exact ⟨hP, dmft_error_propagation_guard hJ hc hstab hP hΔ hGt hΔt he0 hR⟩

/-! ### Continuous baths -/

/-- Around limits of kernels the stability estimate holds with any smaller guard. -/
lemma stab_closure {P : Set E} {c g g' : ℝ} (hc : 0 ≤ c) (hg : g' < g)
    (hstab : ∀ Δ ∈ P, ∀ Δ', c * ‖Δ' - Δ‖ ≤ g → ‖G Δ' - G Δ‖ ≤ 4 * c * ‖Δ' - Δ‖) :
    ∀ Δ ∈ closure P, ∀ Δ', c * ‖Δ' - Δ‖ ≤ g' → ‖G Δ' - G Δ‖ ≤ 4 * c * ‖Δ' - Δ‖ := by
  intro Δ hΔ Δ' h
  have hg' : 0 ≤ g' := (mul_nonneg hc (norm_nonneg _)).trans h
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set δ := min ((g - g') / (c + 1)) (ε / (8 * c + 1))
  have hδ : 0 < δ := lt_min (div_pos (by linarith) (by linarith)) (div_pos hε (by linarith))
  have hcδ : c * δ ≤ g - g' := by
    calc c * δ ≤ c * ((g - g') / (c + 1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc
      _ ≤ g - g' := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
  have h8 : 8 * c * δ < ε := by
    calc 8 * c * δ ≤ 8 * c * (ε / (8 * c + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.mp hΔ δ hδ
  rw [dist_eq_norm] at hdb
  have hcb : c * ‖Δ - b‖ ≤ c * δ := mul_le_mul_of_nonneg_left hdb.le hc
  have h3 := norm_sub_le_norm_sub_add_norm_sub Δ' Δ b
  have h1 : c * ‖Δ' - b‖ ≤ g := by nlinarith
  have e1 := hstab b hb Δ' h1
  have e2 := hstab b hb Δ (by linarith)
  have h4 := norm_sub_le_norm_sub_add_norm_sub (G Δ') (G b) (G Δ)
  rw [norm_sub_rev (G b)] at h4
  nlinarith

/-- The map sends limits of kernels to limits of kernels. -/
lemma dmftMap_closure {t c L g : ℝ} (hJ : ∀ f, ‖J f‖ ≤ L ^ 2 * ‖f‖) {P : Set E} (hc : 0 ≤ c)
    (hg : 0 < g) (hstab : ∀ Δ ∈ P, ∀ Δ', c * ‖Δ' - Δ‖ ≤ g → ‖G Δ' - G Δ‖ ≤ 4 * c * ‖Δ' - Δ‖)
    (hP : ∀ Δ ∈ P, dmftMap J t G Δ ∈ P) : ∀ Δ ∈ closure P, dmftMap J t G Δ ∈ closure P := by
  intro Δ hΔ
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hq : 0 ≤ dmftRate c t L := dmftRate_nonneg hc
  set δ := min (g / (c + 1)) (ε / (dmftRate c t L + 1))
  have hδ : 0 < δ := lt_min (div_pos hg (by linarith)) (div_pos hε (by linarith))
  obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.mp hΔ δ hδ
  refine ⟨dmftMap J t G b, hP b hb, ?_⟩
  rw [dist_eq_norm] at hdb ⊢
  have h1 : c * ‖Δ - b‖ ≤ g := by
    calc c * ‖Δ - b‖ ≤ c * (g / (c + 1)) :=
          mul_le_mul_of_nonneg_left (hdb.le.trans (min_le_left _ _)) hc
      _ ≤ g := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
  calc ‖dmftMap J t G Δ - dmftMap J t G b‖ ≤ dmftRate c t L * ‖Δ - b‖ :=
        dmft_lipschitz hJ (hstab b hb Δ h1)
    _ ≤ dmftRate c t L * (ε / (dmftRate c t L + 1)) :=
        mul_le_mul_of_nonneg_left (hdb.le.trans (min_le_right _ _)) hq
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

/-- **Finite iterations for continuous baths.** Let the exact iteration start at a limit of kernels
    of discrete baths, for example at the kernel of a continuous bath. Then all exact iterates are
    such limits, and the estimate of part (a) holds with any guard `g' < g`. -/
theorem dmft_finite_continuum {t c L g g' η : ℝ} {R : ℕ} (hJ : ∀ f, ‖J f‖ ≤ L ^ 2 * ‖f‖)
    (hc : 0 ≤ c) (hg : g' < g) (hG : IntegratesOut ev J β z G)
    (hstab : ∀ Δ ∈ bathKernels ev J β z, ∀ Δ', c * ‖Δ' - Δ‖ ≤ g →
      ‖G Δ' - G Δ‖ ≤ 4 * c * ‖Δ' - Δ‖)
    {Δ Δt : ℕ → E} {Gt : ℕ → F} (h0 : Δ 0 ∈ closure (bathKernels ev J β z))
    (hΔ : ∀ r < R, Δ (r + 1) = dmftMap J t G (Δ r))
    (hGt : ∀ r < R, ‖Gt r - G (Δt r)‖ ≤ η) (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • J (Gt r))
    (he0 : c * ‖Δt 0 - Δ 0‖ ≤ g') (hR : c * dmftError c t L ‖Δt 0 - Δ 0‖ η (R - 1) ≤ g') :
    (∀ r ≤ R, Δ r ∈ closure (bathKernels ev J β z)) ∧
      (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ dmftError c t L ‖Δt 0 - Δ 0‖ η r) ∧
      (c * ‖Δt R - Δ R‖ ≤ g' → ‖G (Δt R) - G (Δ R)‖ ≤ 4 * c * ‖Δt R - Δ R‖) := by
  have hg0 : 0 < g := lt_of_le_of_lt ((mul_nonneg hc (norm_nonneg _)).trans he0) hg
  have hcl := dmftMap_closure (t := t) hJ hc hg0 hstab fun Δ hΔ => dmftMap_mem_bathKernels hG t hΔ
  have hP : ∀ r ≤ R, Δ r ∈ closure (bathKernels ev J β z) := by
    intro r
    induction r with
    | zero => intro _; exact h0
    | succ r ih =>
      intro hr
      rw [hΔ r (by omega)]
      exact hcl _ (ih (by omega))
  exact ⟨hP, dmft_error_propagation_guard hJ hc (stab_closure hc hg hstab) hP hΔ hGt hΔt he0 hR⟩

end Iteration

end ImpurityComplexity
