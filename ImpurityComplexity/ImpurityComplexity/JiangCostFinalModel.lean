import ImpurityComplexity.JiangParams
import ImpurityComplexity.JiangCostFinalAssembly

/-!
# Instances of Theorem 5

`Inst m L` is one instance of the problem: a discrete model with `m` orbitals and `L` bath modes,
the operators `A`, `B`, the inverse temperature and the time, with the hypotheses of Theorem 5.
`Inst.Within θ` says that it belongs to the size class of the bounds `θ`: `β Λ ≤ X` and
`κ(t) ≤ κ`. For the parameters of `JiangParams` all runs are good with probability at least
`1 - η` (`Inst.Within.good_prob`), and then numbers within `ε` of the Monte Carlo estimates give
`C_AB(t)` to error `δ` (`Inst.Within.corr_of_good`).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Majorana Real Exchange
open scoped Matrix.Norms.L2Operator

/-- **An instance of Theorem 5**: a number-conserving impurity model with `m` orbitals and `L` bath
    modes, observables `A`, `B` of norm at most one, inverse temperature `β` and time `t`. `Λi` is
    the width of the spectrum of the impurity Hamiltonian, which lies in `[0, Λi]`, and `E` bounds
    the bath energies. -/
structure Inst (m L : ℕ) where
  D : DiscreteModel m L
  A : IOp m
  B : IOp m
  Λi : ℝ
  E : ℝ
  β : ℝ
  t : ℝ
  even : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)
  herm : D.Himp.IsHermitian
  width : ‖D.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : IOp m)‖ ≤ Λi / 2
  E_nonneg : 0 ≤ E
  energy : ∀ p, |D.ε p| ≤ E
  β_pos : 0 < β
  norm_A : ‖A‖ ≤ 1
  norm_B : ‖B‖ ≤ 1
  Λ_pos : 0 < max (Λi + 4 * D.v) (E + D.v)

namespace Inst

variable {m L : ℕ} (I : Inst m L)

/-- The local energy scale `Λ = max (Λi + 4 v) (E + v)`. -/
noncomputable def Λ : ℝ := max (I.Λi + 4 * I.D.v) (I.E + I.D.v)

/-- The width `β' = β + 1/Λ` of the strip of analyticity. -/
noncomputable def b : ℝ := I.β + 1 / I.Λ

/-- The angle `ϑ = π / (2 Λ β')`. -/
noncomputable def ϑ : ℝ := Real.pi / (2 * I.Λ * I.b)

/-- `κ(t) = 1 + sinh² (π t / 2 β') / sin² (π / 2 Λ β')`. -/
noncomputable def κ : ℝ := kappa I.b I.ϑ I.t

/-- The correlator `C_AB(t)`. -/
noncomputable def corr : ℂ := correlator I.D.Ham I.β (imp I.A) (imp I.B) I.t

/-- The weights of the continuation from the Taylor coefficients to `C_AB(t)`. -/
noncomputable def w (N k : ℕ) : ℂ := weight I.b I.ϑ I.t N k

lemma v_nonneg : 0 ≤ I.D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma Λi_nonneg : 0 ≤ I.Λi := by linarith [(norm_nonneg _).trans I.width]

lemma E_le : I.E ≤ I.Λ := le_trans (by linarith [I.v_nonneg]) (le_max_right _ _)

lemma v_le : I.D.v ≤ I.Λ := le_trans (by linarith [I.E_nonneg]) (le_max_right _ _)

lemma Λi_le : I.Λi ≤ I.Λ := le_trans (by linarith [I.v_nonneg]) (le_max_left _ _)

lemma norm_Himp_le : ‖I.D.Himp‖ ≤ I.Λ := by
  refine le_trans ?_ I.Λi_le
  have h0 := I.Λi_nonneg
  have h1 : ‖((I.Λi / 2 : ℝ) : ℂ) • (1 : IOp m)‖ ≤ I.Λi / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) norm_one_le
  calc ‖I.D.Himp‖ = ‖(I.D.Himp - ((I.Λi / 2 : ℝ) : ℂ) • (1 : IOp m)) +
        ((I.Λi / 2 : ℝ) : ℂ) • (1 : IOp m)‖ := by rw [sub_add_cancel]
    _ ≤ I.Λi / 2 + I.Λi / 2 := (norm_add_le _ _).trans (add_le_add I.width h1)
    _ = I.Λi := by ring

/-- **The size class** of the bounds `θ`: `β Λ ≤ X` and `κ(t) ≤ κ`. -/
structure Within (θ : Par) (I : Inst m θ.L) : Prop where
  βΛ_le : I.β * I.Λ ≤ θ.X
  κ_le : I.κ ≤ θ.κ

section Within

variable {θ : Par} {I : Inst m θ.L} (hI : I.Within θ)

include hI

lemma Within.mul_E_le : I.β * I.E ≤ θ.X :=
  (mul_le_mul_of_nonneg_left I.E_le I.β_pos.le).trans hI.βΛ_le

/-- The bound on the scales that enter the operation count of a run. -/
lemma Within.scales_le : I.β * (‖I.D.Himp‖ + I.D.v + I.E) ≤ 3 * θ.X := by
  have h := mul_le_mul_of_nonneg_left (add_le_add (add_le_add I.norm_Himp_le I.v_le) I.E_le)
    I.β_pos.le
  linarith [hI.βΛ_le]

/-- The order `N` of the size class is enough for each instance. -/
lemma Within.le_N : 2 * kappa I.b I.ϑ I.t * Real.log (16 * kappa I.b I.ϑ I.t / θ.δ) ≤ θ.N := by
  refine le_trans ?_ (Nat.le_ceil _)
  have h1 : 1 ≤ kappa I.b I.ϑ I.t := one_le_kappa _
  have h2 : kappa I.b I.ϑ I.t ≤ θ.κ := hI.κ_le
  have hδ := θ.δ_pos
  have h0 := θ.one_le_κ
  have h3 : 0 ≤ Real.log (16 * kappa I.b I.ϑ I.t / θ.δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith [θ.δ_le])
  gcongr

variable {M : ℕ} {P : Fin M → Fin m × Fin θ.N} (hP : I.D.Pivots P) (ι : Fin M ↪ Fin θ.L)
  (T : DarkForm I.D (freq θ.L I.β))

omit hI in
/-- The runs of the instance are good: for each monomial `γ_S`, `S ⊆ frameSet ι`, orders at most
    `K`, ordered times, a denominator above `d/2`, and an estimate within `ε`. -/
def Good {θ : Par} (I : Inst m θ.L) {M : ℕ} {P : Fin M → Fin m × Fin θ.N} (hP : I.D.Pivots P)
    (ι : Fin M ↪ Fin θ.L) (T : DarkForm I.D (freq θ.L I.β))
    (x : cfgSpace ((Fin m ⊕ Fin θ.L) × Fin 2) (T.a * 2)) : Prop :=
  ∀ S ∈ (frameSet (m := m) ι).powerset, T.GoodRun (Par.freq_pos I.β_pos) I.E_nonneg I.energy
    I.herm I.even (I.D.majU (I.D.rot P ι hP.indep)) θ.τ (θ.Tc m) I.β (θ.ε m)
    (θ.K m) (θ.Ms m) S x

omit hI in
lemma card_frame_le (hP : I.D.Pivots P) (ι : Fin M ↪ Fin θ.L) :
    (frameSet (m := m) ι).card ≤ 2 * (m * (θ.N + 1)) := by
  have hM : M ≤ m * θ.N := by
    have h := Fintype.card_le_of_injective P (hP.indep.injective.of_comp)
    simpa using h
  rw [card_frameSet]
  have e : m * (θ.N + 1) = m * θ.N + m := by ring
  omega

/-- **The good event has probability at least `1 - η`.** -/
theorem Within.good_prob : 1 - θ.η ≤ (cfgLaw ((Fin m ⊕ Fin θ.L) × Fin 2) I.β T.vw (θ.K m)).real
    {x | I.Good hP ι T x} := by
  have hε := θ.ε_pos m
  exact T.goodRuns_prob (Par.freq_pos I.β_pos) I.E_nonneg I.energy I.herm I.even
    (I.D.majU_majorana _) (frameSet ι) I.β_pos Par.τ_nonneg (half_pos hε)
    (by linarith [θ.ε_le m]) (Θ := θ.L ^ 2 * I.E)
    (by have := Par.card_res_le T; have := I.E_nonneg; gcongr)
    (Par.le_Tc I.β_pos T I.E_nonneg I.energy I.herm I.even hI.mul_E_le)
    (Par.card_mul_exp_le T) hε (θ.ε_le m) le_rfl θ.η_pos (Par.le_K I.β_pos T)
    (Par.le_Ms I.β_pos T (card_frame_le hP ι))

/-- **Accuracy on the good event.** Numbers within `ε` of the Monte Carlo estimates give the
    correlator to error `δ`. -/
theorem Within.corr_of_good {x : cfgSpace ((Fin m ⊕ Fin θ.L) × Fin 2) (T.a * 2)}
    (hx : I.Good hP ι T x)
    {z : Finset ((Fin m ⊕ Fin θ.L) × Fin 2) → ℂ}
    (hz : ∀ S ∈ (frameSet (m := m) ι).powerset, ‖z S - T.monoEst (Par.freq_pos I.β_pos) I.E_nonneg
      I.energy I.herm I.even (I.D.majU (I.D.rot P ι hP.indep)) θ.τ (θ.Tc m) I.β (θ.Ms m) S 0 x‖ ≤
        θ.ε m) :
    ‖corrEst I.D I.A I.B P hP ι (I.w θ.N) z - I.corr‖ ≤ θ.δ := by
  have h2 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hε := θ.ε_pos m
  refine correlator_of_values I.D I.even I.herm I.width I.energy I.E_nonneg rfl I.Λ_pos I.β_pos.le
    I.norm_A I.norm_B rfl rfl I.t θ.δ_pos hI.le_N P hP ι (θ.budget m) fun S hS => ?_
  have h1 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hz S hS) (hx S hS).2.2)
  nlinarith

end Within

end Inst

end ImpurityComplexity.Jiang
