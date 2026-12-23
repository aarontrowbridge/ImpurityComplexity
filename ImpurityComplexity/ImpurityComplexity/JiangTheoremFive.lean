import ImpurityComplexity.JiangStatics
import ImpurityComplexity.StaticsMedian
import ImpurityComplexity.StaticsCompute
import ImpurityComplexity.Dqc1Majorana

/-! # Theorem 5 without a statics oracle

Theorem 5 for discrete number-conserving baths with the statics computed by the algorithm of
Jiang et al. (`jiang_statics`) instead of an oracle. Each of the at most `4^(m (N+1))` monomials
`γ_S` of the computed frame is made Hermitian, `P_S = z_S γ_S` with `|z_S| = 1`, and estimated by
`r` independent CT-QMC runs, each good with probability `2/3`; the complex medians give `C_AB(t)`
to `δ` with probability `1 - η` (`theorem_five_jiang`). All runs live on one product space
(`cfgLaw`).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix MeasureTheory ProbabilityTheory DepthModel CTQMC DiscreteModel Majorana Real Exchange
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

/-! ## Measurability and independence -/

section Prob

variable {n : Type*} [Fintype n] [DecidableEq n] {R : ℕ}

lemma measurable_muHat {Ω : Type*} [MeasurableSpace Ω] (A : Matrix n n ℂ)
    (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ) (O : Matrix n n ℂ)
    {c : ℕ → Ω → Cfg R} (hc : ∀ i, Measurable (c i)) (M : ℕ) :
    Measurable (muHat A U v β O c M) := by
  have h : ∀ X : Matrix n n ℂ, Measurable (empMean A U v β X c M) := fun X => by
    unfold empMean sampleMean
    exact (Finset.measurable_sum _ fun i _ => (measurable_sample A U v β X).comp (hc i)).div_const _
  exact Measurable.ite (measurableSet_lt measurable_const (h 1)) ((h O).div (h 1)) measurable_const

/-- The coordinates of a product of probability measures are independent. -/
lemma iIndepFun_eval {ν α : Type*} [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q] :
    iIndepFun (fun i (x : ν → α) => x i) (Measure.infinitePi fun _ : ν => Q) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i => measurable_pi_apply i]
  simp only [Measure.infinitePi_map_eval]
  exact Measure.map_id

end Prob

/-! ## Theorem 5 in the computed frame with median amplification -/

variable {m L : ℕ}

/-- **Theorem 5 in the computed frame with median amplification.** As `theorem_five_median`,
    for the frame `frameSet ι` and rotation `rot P ι` computed from pivots `P`:
    if the repetitions `X S i` are independent for each `S`, each within `ε` of
    `Tr (γ_S ρ_β)` with probability at least `2/3`, then the estimate from the complex medians of
    `r ≥ 18 (2 m (N + 1) log 2 + log (1/η))` repetitions is within `δ` of `C_AB(t)` with
    probability at least `1 - η`. -/
theorem theorem_five_computed_median (D : DiscreteModel m L) (hev : parity (Fin m) * D.Himp =
    D.Himp * parity (Fin m)) (hh : D.Himp.IsHermitian) {Λi E Λ : ℝ}
    (hHi : ‖D.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : IOp m)‖ ≤ Λi / 2) (hE : ∀ p, |D.ε p| ≤ E)
    (hE0 : 0 ≤ E) (hΛdef : Λ = max (Λi + 4 * D.v) (E + D.v)) (hΛ : 0 < Λ) {β : ℝ} (hβ : 0 ≤ β)
    {A B : IOp m} (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {b ϑ : ℝ} (hb : b = β + 1 / Λ)
    (hϑ : ϑ = Real.pi / (2 * Λ * b)) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : 2 * kappa b ϑ t * Real.log (16 * kappa b ϑ t / δ) ≤ N) {M : ℕ}
    (P : Fin M → Fin m × Fin N) (hP : D.Pivots P) (ι : Fin M ↪ Fin L) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Finset ((Fin m ⊕ Fin L) × Fin 2) → ℕ → Ω → ℂ) {ε η : ℝ} {r : ℕ}
    (hind : ∀ S ∈ (frameSet (m := m) ι).powerset, iIndepFun (X S) μ)
    (hm : ∀ S ∈ (frameSet (m := m) ι).powerset, ∀ i, Measurable (X S i))
    (hp : ∀ S ∈ (frameSet (m := m) ι).powerset, ∀ i, 2 / 3 ≤ μ.real
      {x | ‖X S i x - thermalAvg D.Ham β (mono (D.majU (D.rot P ι hP.indep)) S)‖ ≤ ε})
    (hε : 4 ^ (m * (N + 1)) * (√2 * ε) * 6 ^ (N + 1) ≤ δ / 2) (hη : 0 < η)
    (hr : 18 * (2 * m * (N + 1) * log 2 + log (1 / η)) ≤ r) :
    1 - η ≤ μ.real {x | ‖correlator D.Ham β (imp A) (imp B) t -
      ∑ k ∈ Finset.range (N + 1), weight b ϑ t N k * staticEst D.Ham (imp A) (imp B)
        (D.majU (D.rot P ι hP.indep)) (frameSet ι)
          (fun S => cmedian fun i : Fin r => X S i x) k‖ ≤ δ} := by
  have hMN : M ≤ m * N := by
    have h := Fintype.card_le_of_injective P (hP.indep.injective.of_comp)
    simpa using h
  have hcard : (frameSet (m := m) ι).card ≤ 2 * m * (N + 1) := by
    rw [card_frameSet]; nlinarith
  have hr' : 18 * ((frameSet (m := m) ι).card * log 2 + log (1 / η)) ≤ r := by
    have h1 : ((frameSet (m := m) ι).card : ℝ) * log 2 ≤ 2 * m * (N + 1) * log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by norm_num))
    linarith
  refine (median_union (frameSet ι) hind hm hp hη hr').trans (measureReal_mono fun x hx => ?_)
  let O : StaticsOracle D.Ham β (D.majU (D.rot P ι hP.indep)) (√2 * ε) :=
    { query := fun S => if S ∈ (frameSet (m := m) ι).powerset then
        cmedian (fun i : Fin r => X S i x)
        else thermalAvg D.Ham β (mono (D.majU (D.rot P ι hP.indep)) S)
      err := fun S => by
        split_ifs with hS
        · exact hx S hS
        · rw [sub_self, norm_zero]
          exact (norm_nonneg _).trans (hx ∅ (Finset.empty_mem_powerset _)) }
  have h := theorem_five_computed D hev hh hHi hE hE0 hΛdef hΛ hβ hA1 hB1 hb hϑ t hδ hN P hP ι O
    hε
  have e : ∀ k, staticEst D.Ham (imp A) (imp B) (D.majU (D.rot P ι hP.indep)) (frameSet ι)
      O.query k =
      staticEst D.Ham (imp A) (imp B) (D.majU (D.rot P ι hP.indep)) (frameSet ι)
        (fun S => cmedian fun i : Fin r => X S i x) k := fun k =>
    Finset.sum_congr rfl fun S hS => by simp [O, hS]
  simp only [e] at h
  exact h

/-! ## The CT-QMC estimates of the monomials -/

lemma thermalAvg_smul {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (β : ℝ) (z : ℂ)
    (X : Matrix n n ℂ) : thermalAvg H β (z • X) = z * thermalAvg H β X := by
  rw [thermalAvg, thermalAvg, mul_smul_comm, trace_smul, smul_eq_mul, mul_div_assoc]

lemma mono_eq_hmono {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (γ : κ → Matrix n n ℂ) (S : Finset κ) : mono γ S = star (hph S) • hmono γ S := by
  rw [hmono, smul_smul, star_hph_mul, one_smul]

/-- The space of all configurations: for every monomial `S` and repetition `i`, a sequence of
    independent configurations with law `law β v K`. -/
abbrev cfgSpace (κ : Type*) (R : ℕ) := Finset κ × ℕ → ℕ → Cfg R

/-- The product law on `cfgSpace`. -/
noncomputable def cfgLaw (κ : Type*) {R : ℕ} (β : ℝ) (v : Fin R → ℝ) (K : ℕ) :
    Measure (cfgSpace κ R) :=
  Measure.infinitePi fun _ => Measure.infinitePi fun _ => law β v K

instance {κ : Type*} {R : ℕ} {β : ℝ} [Fact (0 < β)] {v : Fin R → ℝ} {K : ℕ} :
    IsProbabilityMeasure (cfgLaw κ β v K) := by
  have := isProbabilityMeasure_law (v := v) (K := K) (Fact.out : 0 < β)
  unfold cfgLaw; infer_instance

namespace DarkForm

variable {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω) (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J)
  (hJ : ∀ p, |D.ε p| ≤ J) (hH : D.Himp.IsHermitian)
  (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))

/-- The `i`-th CT-QMC estimate of `Tr (γ_S ρ_β)`: `z_S^*` times the estimate of the Hermitian
    `P_S = z_S γ_S` from the configurations `x (S, i)`. -/
noncomputable def monoEst {κ : Type*} [Fintype κ] [DecidableEq κ] (γ : κ → Op m L)
    (τ Tc β : ℝ) (Ms : ℕ) (S : Finset κ) (i : ℕ) (x : cfgSpace κ (T.a * 2)) : ℂ :=
  star (hph S) * (T.est hω hJ0 hJ hH hpar τ Tc β (hmono γ S) (fun j y => y j) Ms (x (S, i)) : ℂ)

lemma measurable_monoEst {κ : Type*} [Fintype κ] [DecidableEq κ] (γ : κ → Op m L)
    (τ Tc β : ℝ) (Ms : ℕ) (S : Finset κ) (i : ℕ) :
    Measurable (T.monoEst hω hJ0 hJ hH hpar γ τ Tc β Ms S i) := by
  unfold monoEst est
  refine measurable_const.mul (Complex.measurable_ofReal.comp ?_)
  exact (measurable_muHat _ _ _ _ _ (fun j => measurable_pi_apply j) Ms).comp
    (measurable_pi_apply (S, i))

end DarkForm

/-- **Theorem 5 for discrete baths without an oracle** (Theorems 6.6 and 6.8 and Lemma 6.5 of
    Jiang et al.). Setting of `theorem_five_computed`, with the dark form `T` of the bath at
    frequency `ω > 0`. Every monomial `γ_S`, `S ⊆ frameSet ι`, of the computed frame is estimated
    by `r` independent runs of `jiang_statics` (cutoffs `τ, T_c` for accuracy `δc ≤ ε/2`, order
    `K`, `Ms` configurations each), all on the product space `cfgLaw`. If
    `4^(m (N+1)) √2 ε 6^(N+1) ≤ δ/2` and `r ≥ 18 (2 m (N + 1) log 2 + log (1/η))`, the estimate
    from the complex medians is within `δ` of `C_AB(t)` with probability at least `1 - η`. -/
theorem theorem_five_jiang (D : DiscreteModel m L) (hev : parity (Fin m) * D.Himp =
    D.Himp * parity (Fin m)) (hh : D.Himp.IsHermitian) {Λi E Λ : ℝ}
    (hHi : ‖D.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : IOp m)‖ ≤ Λi / 2) (hE : ∀ p, |D.ε p| ≤ E)
    (hE0 : 0 ≤ E) (hΛdef : Λ = max (Λi + 4 * D.v) (E + D.v)) (hΛ : 0 < Λ) {β : ℝ} (hβ : 0 < β)
    {A B : IOp m} (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {b ϑ : ℝ} (hb : b = β + 1 / Λ)
    (hϑ : ϑ = Real.pi / (2 * Λ * b)) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : 2 * kappa b ϑ t * Real.log (16 * kappa b ϑ t / δ) ≤ N) {M : ℕ}
    (P : Fin M → Fin m × Fin N) (hP : D.Pivots P) (ι : Fin M ↪ Fin L) {ω : ℝ} (hω : 0 < ω)
    (T : DarkForm D ω) {τ δc Θ Tc : ℝ} (hτ : 0 ≤ τ) (hδc0 : 0 < δc) (hδc1 : δc < 1)
    (hΘ : (Fintype.card T.K.Res : ℝ) ^ 2 * E ≤ Θ)
    (hT : 4 * Real.log (2 / (δc / (4 * (1 + β * Θ))) ^ 4) +
      2 * Real.log (Real.exp (8 * (T.depthModel hω hE0 hE hh hev).κ) *
        (1 + 4 * (T.depthModel hω hE0 hE hh hev).η (hcap τ) β *
          Real.exp ((T.depthModel hω hE0 hE hh hev).η (hcap τ) β) /
            (Real.exp 1 * β * ω))) ≤ Tc)
    (hn : (Fintype.card T.K.Res : ℝ) * Real.exp (-(8 * τ)) ≤ 1) {ε η : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hδc : δc ≤ ε / 2) {K : ℕ}
    (hK : 4 * Real.exp 1 * (β * totalWeight T.vw) + Real.logb 2 (16 / (ε / 2)) ≤ K) {Ms : ℕ}
    (hM : 128 / (ε / 2 * gap β T.vw) ^ 2 * Real.log 12 ≤ Ms)
    (hε : 4 ^ (m * (N + 1)) * (√2 * ε) * 6 ^ (N + 1) ≤ δ / 2) (hη : 0 < η) {r : ℕ}
    (hr : 18 * (2 * m * (N + 1) * log 2 + log (1 / η)) ≤ r) :
    1 - η ≤ (cfgLaw ((Fin m ⊕ Fin L) × Fin 2) β T.vw K).real {x |
      ‖correlator D.Ham β (imp A) (imp B) t - ∑ k ∈ Finset.range (N + 1), weight b ϑ t N k *
        staticEst D.Ham (imp A) (imp B) (D.majU (D.rot P ι hP.indep)) (frameSet ι)
          (fun S => cmedian fun i : Fin r => T.monoEst hω hE0 hE hh hev
            (D.majU (D.rot P ι hP.indep)) τ Tc β Ms S i x) k‖ ≤ δ} := by
  have : Fact (0 < β) := ⟨hβ⟩
  set γ := D.majU (D.rot P ι hP.indep)
  have hγ := D.majU_majorana (D.rot P ι hP.indep)
  have hlaw := isProbabilityMeasure_law (v := T.vw) (K := K) hβ
  set Q : Measure (ℕ → Cfg (T.a * 2)) := Measure.infinitePi fun _ => law β T.vw K
  have hQ : IsProbabilityMeasure Q := by infer_instance
  set μ := cfgLaw ((Fin m ⊕ Fin L) × Fin 2) β T.vw K
  have hcoord := iIndepFun_eval (ν := Finset ((Fin m ⊕ Fin L) × Fin 2) × ℕ) Q
  set F : Finset ((Fin m ⊕ Fin L) × Fin 2) → (ℕ → Cfg (T.a * 2)) → ℂ := fun S y =>
    star (hph S) * (T.est hω hE0 hE hh hev τ Tc β (hmono γ S) (fun j y => y j) Ms y : ℂ)
  have hF : ∀ S, Measurable (F S) := fun S =>
    measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_muHat _ _ _ _ _ (fun j => measurable_pi_apply j) Ms))
  refine theorem_five_computed_median D hev hh hHi hE hE0 hΛdef hΛ hβ.le hA1 hB1 hb hϑ t hδ hN
    P hP ι μ _ (fun S _ => ?_) (fun S _ i => T.measurable_monoEst hω hE0 hE hh hev γ τ Tc β Ms S i)
    (fun S _ i => ?_) hε hη hr
  · have h := (hcoord.precomp (g := fun i : ℕ => (S, i)) fun i j h => by
      simpa using h).comp (fun _ => F S) fun _ => hF S
    exact h
  · have hstat := T.jiang_statics hω hE0 hE hh hev hβ hτ hδc0 hδc1 hΘ hT hn
      ((hγ.hmono_isHermitian S)) (norm_isometry_le (hγ.hmono_unitary S)) hε0 hε1 hδc
      (by norm_num : (0 : ℝ) < 1 / 3) hK (by
        rw [show (4 : ℝ) / (1 / 3) = 12 by norm_num]; exact hM)
      (P := Q) (fun j => measurable_pi_apply j) (iIndepFun_eval _)
      (fun j => Measure.infinitePi_map_eval _ j)
    have hset : MeasurableSet {y : ℕ → Cfg (T.a * 2) | ‖(T.est hω hE0 hE hh hev τ Tc β
        (hmono γ S) (fun j y => y j) Ms y : ℂ) - thermalAvg D.Ham β (hmono γ S)‖ ≤ ε} :=
      measurableSet_le ((Complex.measurable_ofReal.comp (measurable_muHat _ _ _ _ _
        (fun j => measurable_pi_apply j) Ms)).sub_const _).norm measurable_const
    have hpre : {x | ‖T.monoEst hω hE0 hE hh hev γ τ Tc β Ms S i x -
        thermalAvg D.Ham β (mono γ S)‖ ≤ ε} = (fun x : cfgSpace _ _ => x (S, i)) ⁻¹'
        {y | ‖(T.est hω hE0 hE hh hev τ Tc β (hmono γ S) (fun j y => y j) Ms y : ℂ) -
          thermalAvg D.Ham β (hmono γ S)‖ ≤ ε} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, DarkForm.monoEst]
      rw [mono_eq_hmono, thermalAvg_smul, ← mul_sub, norm_mul]
      have h1 : ‖star (hph S)‖ = 1 := by
        unfold hph; split_ifs <;> simp
      rw [h1, one_mul]
    rw [hpre, measureReal_def, ← Measure.map_apply (measurable_pi_apply (S, i)) hset]
    have hmap : μ.map (fun x : cfgSpace _ _ => x (S, i)) = Q := Measure.infinitePi_map_eval _ _
    rw [hmap, ← measureReal_def]
    linarith

end ImpurityComplexity.Jiang
