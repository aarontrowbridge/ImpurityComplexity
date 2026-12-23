import ImpurityComplexity.ExpLemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Weighted propagators and excitation tails (Lemmas 4 and 5)

A Hamiltonian `H = H_imp + H_bath + V + V†` whose coupling `V` raises the excitation number `N` by
one, with `Δ N ≤ H_bath ≤ E N` and `0 ≤ H_imp ≤ Λ`. The imaginary-time propagators satisfy
`‖e^{λΔN} e^{-λH}‖ ≤ exp ((v/Δ) sinh λΔ)` and `‖e^{λH} e^{-λEN}‖ ≤ exp (λΛ + (v/E) sinh λE)`, and
energy conservation turns this into a bound on the number of excitations at all real times.
-/

namespace ImpurityComplexity

open NormedSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Growth of a linear flow.** If the Hermitian part of the generator is at most `c = C'`, the
    norm of the flow grows at most by `exp (C l - C 0)`. -/
theorem norm_le_of_growth {Y G : ℝ → E →L[ℂ] E} {C c : ℝ → ℝ}
    (hY : ∀ s, HasDerivAt Y (G s * Y s) s) (hC : ∀ s, HasDerivAt C (c s) s)
    (hG : ∀ s ψ, (⟪ψ, G s ψ⟫_ℂ).re ≤ c s * ‖ψ‖ ^ 2) {l : ℝ} (hl : 0 ≤ l) :
    ‖Y l‖ ≤ Real.exp (C l - C 0) * ‖Y 0‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
  have hy : ∀ s, HasDerivAt (fun s => Y s φ) (G s (Y s φ)) s := fun s =>
    (((ContinuousLinearMap.apply ℂ E φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hY s))
  have hn : ∀ s, HasDerivAt (fun s => ‖Y s φ‖ ^ 2) (2 * (⟪Y s φ, G s (Y s φ)⟫_ℂ).re) s := by
    intro s
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hy s).inner ℂ (hy s))
    have e : (fun s => ‖Y s φ‖ ^ 2) = Complex.reCLM ∘ fun t => ⟪Y t φ, Y t φ⟫_ℂ := by
      ext t; simp only [Function.comp, Complex.reCLM_apply]
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [e]
    convert h using 1
    rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm (G s (Y s φ)), Complex.conj_re]
    ring
  let f : ℝ → ℝ := fun s => Real.exp (-2 * C s) * ‖Y s φ‖ ^ 2
  have hf : ∀ s, HasDerivAt f (Real.exp (-2 * C s) * (-2 * c s) * ‖Y s φ‖ ^ 2 +
      Real.exp (-2 * C s) * (2 * (⟪Y s φ, G s (Y s φ)⟫_ℂ).re)) s := fun s =>
    (((hC s).const_mul (-2)).exp).mul (hn s)
  have hanti : Antitone f := antitone_of_deriv_nonpos (fun s => (hf s).differentiableAt) fun s => by
    rw [(hf s).deriv]
    nlinarith [hG s (Y s φ), Real.exp_pos (-2 * C s)]
  have h := hanti hl
  have h1 : ‖Y l φ‖ ^ 2 ≤ (Real.exp (C l - C 0) * ‖Y 0 φ‖) ^ 2 := by
    have e1 : ‖Y l φ‖ ^ 2 = Real.exp (2 * C l) * f l := by
      simp only [f]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    have e2 : (Real.exp (C l - C 0) * ‖Y 0 φ‖) ^ 2 = Real.exp (2 * C l) * f 0 := by
      simp only [f]; rw [← mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
    rw [e1, e2]; gcongr
  have h2 := abs_le_of_sq_le_sq h1 (by positivity)
  rw [mul_assoc]
  exact (abs_le.mp h2).2.trans (by gcongr; exact (Y 0).le_opNorm φ)

/-- An impurity coupled to a gapped bath, seen through the number `N` of bath excitations. -/
structure GappedHam (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  /-- number of excitations, bath, impurity, and the part of the coupling that raises `N` -/
  N : E →L[ℂ] E
  Hb : E →L[ℂ] E
  Hi : E →L[ℂ] E
  V : E →L[ℂ] E
  N_sa : star N = N
  Hb_sa : star Hb = Hb
  Hi_sa : star Hi = Hi
  comm_b : Commute N Hb
  comm_i : Commute N Hi
  raise : V * (N + 1) = N * V
  /-- bath gap, bandwidth, impurity energy scale and coupling strength -/
  Δ : ℝ
  W : ℝ
  Λ : ℝ
  v : ℝ
  Δ_pos : 0 < Δ
  Δ_le : Δ ≤ W
  gap : ∀ ψ, Δ * (⟪ψ, N ψ⟫_ℂ).re ≤ (⟪ψ, Hb ψ⟫_ℂ).re
  band : ∀ ψ, (⟪ψ, Hb ψ⟫_ℂ).re ≤ W * (⟪ψ, N ψ⟫_ℂ).re
  imp_nonneg : ∀ ψ, 0 ≤ (⟪ψ, Hi ψ⟫_ℂ).re
  imp_le : ∀ ψ, (⟪ψ, Hi ψ⟫_ℂ).re ≤ Λ * ‖ψ‖ ^ 2
  hyb : ‖V + star V‖ ≤ v

namespace GappedHam

variable (M : GappedHam E)

/-- The full Hamiltonian. -/
noncomputable def H : E →L[ℂ] E := M.Hi + M.Hb + (M.V + star M.V)

lemma H_sa : star M.H = M.H := by
  simp only [H, star_add, star_star, M.Hi_sa, M.Hb_sa]; abel

lemma v_nonneg : 0 ≤ M.v := (norm_nonneg _).trans M.hyb

lemma W_pos : 0 < M.W := M.Δ_pos.trans_le M.Δ_le

/-- `e^{aN}`. -/
noncomputable def wt (a : ℝ) : E →L[ℂ] E := exp (a • M.N)

lemma wt_star (a : ℝ) : star (M.wt a) = M.wt a := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  rw [wt, star_exp, star_smul, M.N_sa]; simp

lemma wt_V (a : ℝ) : M.wt a * M.V = Real.exp a • (M.V * M.wt a) := by
  have h : SemiconjBy M.V (a • M.N + algebraMap ℝ _ a) (a • M.N) := by
    show M.V * (a • M.N + algebraMap ℝ _ a) = a • M.N * M.V
    rw [Algebra.algebraMap_eq_smul_one, ← smul_add, mul_smul_comm, M.raise, smul_mul_assoc]
  have h2 := semiconj_exp h
  rw [SemiconjBy, exp_add_commute (Algebra.commutes a _).symm, ← algebraMap_exp_comm,
    ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, mul_smul_comm] at h2
  exact h2.symm

lemma wt_Vs (a : ℝ) : M.wt a * star M.V = Real.exp (-a) • (star M.V * M.wt a) := by
  have h := congrArg star (M.wt_V a)
  rw [star_mul, M.wt_star, star_smul, star_mul, M.wt_star, star_trivial (Real.exp a)] at h
  rw [h, smul_smul, ← Real.exp_add]; simp

lemma wt_commute {X : E →L[ℂ] E} (h : Commute M.N X) (a : ℝ) : M.wt a * X = X * M.wt a :=
  (commute_exp (h.symm.smul_right a)).eq.symm

lemma re_coupling (a b : ℝ) (ψ : E) :
    (⟪ψ, (a • M.V + b • star M.V) ψ⟫_ℂ).re = (a + b) / 2 * (⟪ψ, (M.V + star M.V) ψ⟫_ℂ).re := by
  have h : (⟪ψ, star M.V ψ⟫_ℂ).re = (⟪ψ, M.V ψ⟫_ℂ).re := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, Complex.conj_re]
  have e : (a • M.V + b • star M.V) ψ = (a : ℂ) • M.V ψ + (b : ℂ) • star M.V ψ := rfl
  have e' : (M.V + star M.V) ψ = M.V ψ + star M.V ψ := rfl
  rw [e, e', inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  simp only [Complex.add_re, Complex.re_ofReal_mul, h]; ring

lemma abs_coupling_le (ψ : E) : |(⟪ψ, (M.V + star M.V) ψ⟫_ℂ).re| ≤ M.v * ‖ψ‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have := ((M.V + star M.V).le_opNorm ψ).trans
    (mul_le_mul_of_nonneg_right M.hyb (norm_nonneg ψ))
  nlinarith [norm_nonneg ψ]

/-- Both weighted bounds at once: `Y(s) = e^{sκN} e^{sσH}` with `σ = ±1`. -/
theorem weighted (κ σ m : ℝ) (hκ : κ ≠ 0) (hσ : |σ| = 1)
    (hm : ∀ ψ, κ * (⟪ψ, M.N ψ⟫_ℂ).re + σ * ((⟪ψ, M.Hi ψ⟫_ℂ).re + (⟪ψ, M.Hb ψ⟫_ℂ).re) ≤ m * ‖ψ‖ ^ 2)
    {l : ℝ} (hl : 0 ≤ l) :
    ‖M.wt (l * κ) * exp ((l * σ) • M.H)‖ ≤ Real.exp (l * m + M.v / κ * Real.sinh (l * κ)) := by
  let Y : ℝ → E →L[ℂ] E := fun s => exp (s • (κ • M.N)) * exp (s • (σ • M.H))
  let G : ℝ → E →L[ℂ] E := fun s => κ • M.N + σ • (M.Hi + M.Hb) +
    ((σ * Real.exp (s * κ)) • M.V + (σ * Real.exp (-(s * κ))) • star M.V)
  have hw : ∀ s, exp (s • (κ • M.N)) = M.wt (s * κ) := fun s => by rw [wt, smul_smul]
  have hY : ∀ s, HasDerivAt Y (G s * Y s) s := by
    intro s
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (κ • M.N) s).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (σ • M.H) s)
    convert h using 1
    simp only [Y, G, hw]
    have h1 : M.wt (s * κ) * (σ • M.H) = (σ • (M.Hi + M.Hb) +
        ((σ * Real.exp (s * κ)) • M.V + (σ * Real.exp (-(s * κ))) • star M.V)) * M.wt (s * κ) := by
      rw [H, mul_smul_comm, mul_add, mul_add, mul_add, M.wt_commute M.comm_i, M.wt_commute M.comm_b,
        M.wt_V, M.wt_Vs]
      simp only [add_mul, smul_mul_assoc, smul_add, smul_smul]
    rw [← mul_assoc (M.wt (s * κ)), h1]
    simp only [add_mul, mul_assoc]; abel
  have hC : ∀ s, HasDerivAt (fun s => s * m + M.v / κ * Real.sinh (s * κ))
      (m + M.v * Real.cosh (s * κ)) s := by
    intro s
    have h := ((hasDerivAt_id s).mul_const m).fun_add
      ((((hasDerivAt_id s).mul_const κ).sinh).const_mul (M.v / κ))
    refine h.congr_deriv ?_
    simp only [id]; field_simp
  have hG : ∀ s ψ, (⟪ψ, G s ψ⟫_ℂ).re ≤ (m + M.v * Real.cosh (s * κ)) * ‖ψ‖ ^ 2 := by
    intro s ψ
    have e : G s ψ = (κ : ℂ) • M.N ψ + (σ : ℂ) • (M.Hi ψ + M.Hb ψ) +
      ((σ * Real.exp (s * κ)) • M.V + (σ * Real.exp (-(s * κ))) • star M.V) ψ := rfl
    rw [e, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_add_right]
    simp only [Complex.add_re, Complex.re_ofReal_mul, M.re_coupling]
    have h1 : (σ * Real.exp (s * κ) + σ * Real.exp (-(s * κ))) / 2 = σ * Real.cosh (s * κ) := by
      rw [Real.cosh_eq]; ring
    rw [h1]
    have h2 : σ * Real.cosh (s * κ) * (⟪ψ, (M.V + star M.V) ψ⟫_ℂ).re ≤
        Real.cosh (s * κ) * (M.v * ‖ψ‖ ^ 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos (Real.cosh_pos _)]
      exact mul_le_mul_of_nonneg_left (M.abs_coupling_le ψ) (Real.cosh_pos _).le
    linarith [hm ψ]
  have h := norm_le_of_growth hY hC hG hl
  have h0 : ‖Y 0‖ ≤ 1 := by
    simp only [Y, zero_smul, exp_zero, mul_one]; exact ContinuousLinearMap.norm_id_le
  have hYl : Y l = M.wt (l * κ) * exp ((l * σ) • M.H) := by
    simp only [Y]; rw [hw, smul_smul]
  rw [← hYl]
  refine h.trans ((mul_le_of_le_one_right (Real.exp_pos _).le h0).trans (le_of_eq ?_))
  simp

/-- **Lemma 4, first bound.** `‖e^{λΔN} e^{-λH}‖ ≤ exp ((v/Δ) sinh λΔ)`. -/
theorem weighted_down {l : ℝ} (hl : 0 ≤ l) :
    ‖M.wt (l * M.Δ) * exp (-(l • M.H))‖ ≤ Real.exp (M.v / M.Δ * Real.sinh (l * M.Δ)) := by
  have h := M.weighted M.Δ (-1) 0 M.Δ_pos.ne' (by simp)
    (fun ψ => by linarith [M.gap ψ, M.imp_nonneg ψ]) hl
  simpa using h

/-- **Lemma 4, second bound.** `‖e^{λH} e^{-λEN}‖ ≤ exp (λΛ + (v/E) sinh λE)`. -/
theorem weighted_up {l : ℝ} (hl : 0 ≤ l) :
    ‖exp (l • M.H) * M.wt (-(l * M.W))‖ ≤
      Real.exp (l * M.Λ + M.v / M.W * Real.sinh (l * M.W)) := by
  have h := M.weighted (-M.W) 1 M.Λ (neg_ne_zero.mpr M.W_pos.ne') (by simp)
    (fun ψ => by linarith [M.band ψ, M.imp_le ψ]) hl
  have e : star (M.wt (l * -M.W) * exp ((l * 1) • M.H)) =
      exp (l • M.H) * M.wt (-(l * M.W)) := by
    let := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
    rw [star_mul, M.wt_star, star_exp, star_smul, M.H_sa]; simp
  rw [← e, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
  refine h.trans (le_of_eq ?_)
  congr 2
  rw [mul_neg, Real.sinh_neg, div_neg]; ring

end GappedHam

end ImpurityComplexity
