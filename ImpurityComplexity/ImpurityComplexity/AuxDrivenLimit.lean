import ImpurityComplexity.AuxDriven
import ImpurityComplexity.ThermalZeroBeta

/-!
# Constant steps converge to the driven auxiliary model

`tendsto_steps`: the products of `N` constant steps converge to the ordered exponential, for every
continuous generator. So `auxValD` is the limit of the values `auxValF` of the refined legs
(`tendsto_auxValD`), and the driven correlator of impurity and bath, given by Schrödinger's
equation, is the limit of the correlators of constant steps (`tendsto_corrD`).
`phys_representation_driven`: a driven discrete bath has the representation of
`aux_representation_driven` with its own kernel. `auxValD_idle`: real-time evolution with a drive
conserves the denominator.
-/

namespace ImpurityComplexity.ModeWords

open Matrix NormedSpace Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `k` constant steps of length `τ` with the generator `A`. -/
noncomputable def stepsP (A : ℝ → Matrix n n ℂ) (τ : ℝ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 => exp ((τ : ℂ) • A (k * τ)) * stepsP A τ k

lemma norm_exp_mat (X : Matrix n n ℂ) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim (exp X) 0, norm_zero]; exact (Real.exp_pos _).le
  · exact norm_exp_le' X

/-- One constant step. -/
lemma step_le {A : ℝ → Matrix n n ℂ} (e : Evo A) (hA : Continuous A) {a b κ M B : ℝ} (hab : a ≤ b)
    (hM : ‖A a‖ ≤ M) (hκ : ∀ s ∈ Icc a b, ‖A s - A a‖ ≤ κ)
    (hV : ∀ s ∈ Icc a b, ‖e.V s‖ ≤ B) :
    ‖e.V b - exp (((b - a : ℝ) : ℂ) • A a) * e.V a‖ ≤
      Real.exp (M * (b - a)) * (κ * B) * (b - a) := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hκ a ⟨le_rfl, hab⟩)
  have h1 := (Evo.const (A a)).duhamel e (W := fun s => A s - A a) (fun s => by abel)
    (hA.sub continuous_const) a b
  rw [Evo.const_p] at h1
  have hp : ∀ u, e.p a u * e.V a = e.V u := fun u => by
    rw [Evo.p, mul_assoc, e.ViV, mul_one]
  have hc : Continuous fun u => (Evo.const (A a)).p u b * ((A u - A a) * e.p a u) :=
    ((Evo.const (A a)).cont_p continuous_id continuous_const).mul
      ((hA.sub continuous_const).mul (e.cont_p continuous_const continuous_id))
  have h2 : e.V b - exp (((b - a : ℝ) : ℂ) • A a) * e.V a =
      ∫ u in a..b, (Evo.const (A a)).p u b * ((A u - A a) * e.V u) := by
    rw [← hp b, h1, add_mul, add_sub_cancel_left, ← int_mul_right _ (hc.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    show _ * (_ * e.p a u) * e.V a = _
    rw [mul_assoc, mul_assoc, hp]
  rw [h2]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun u => (Evo.const (A a)).p u b * ((A u - A a) * e.V u))
    (C := Real.exp (M * (b - a)) * (κ * B)) fun u hu => by
      rw [uIoc_of_le hab] at hu
      have hu' : u ∈ Icc a b := Ioc_subset_Icc_self hu
      rw [Evo.const_p]
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ ((norm_mul_le _ _).trans
        (mul_le_mul (hκ u hu') (hV u hu') (norm_nonneg _) hκ0)) (norm_nonneg _)
          (Real.exp_pos _).le)
      refine (norm_exp_mat _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2]), mul_comm]
      have : 0 ≤ M := (norm_nonneg _).trans hM
      exact mul_le_mul hM (by linarith [hu.1]) (by linarith [hu.2]) this
  rwa [abs_of_nonneg (by linarith)] at h3

/-- **The product of constant steps converges to the ordered exponential**, for every generator
    that is continuous on `[0, t]`. -/
theorem tendsto_steps {A : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn A (Icc 0 t)) :
    Tendsto (fun N : ℕ => stepsP A (t / N) N) atTop (𝓝 (ordExp A t)) := by
  set e := evoC ht hc with he
  have hA : Continuous fun s => A (clamp t s) :=
    hc.comp_continuous (continuous_clamp t) (clamp_mem ht)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (e.cont_V.continuousOn (s := Icc 0 t))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, ht⟩)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, ht⟩)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff_le] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c := B * t * Real.exp (M * t) with hcdef
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨δ, hδ, hU⟩ := huc (ε / (2 * (c + 1))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / δ)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set τ := t / N with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hNτ : N * τ = t := by rw [hτ]; field_simp
  have hτδ : τ ≤ δ := by
    rw [hτ, div_le_iff₀ hN0]
    have h1 : (N₀ : ℝ) ≤ N := by exact_mod_cast (show N₀ ≤ N by omega)
    rw [div_lt_iff₀ hδ] at hN₀
    nlinarith
  have hk : ∀ k : ℕ, k ≤ N → k * τ ∈ Icc 0 t := fun k hk =>
    ⟨by positivity, by rw [← hNτ]; gcongr⟩
  set κ := ε / (2 * (c + 1)) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hE1 : 1 ≤ Real.exp (M * τ) := Real.one_le_exp (by positivity)
  have main : ∀ k : ℕ, k ≤ N →
      ‖e.V (k * τ) - stepsP A τ k‖ ≤ k * (κ * B * τ) * Real.exp (M * τ) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [stepsP, e.V0]
    | succ k ih =>
      intro hkN
      have hm := hk k (by omega)
      have hs := hk (k + 1) hkN
      have e1 : ((k + 1 : ℕ) : ℝ) * τ - k * τ = τ := by push_cast; ring
      have hsub : Icc (k * τ) ((k + 1 : ℕ) * τ) ⊆ Icc 0 t := Icc_subset_Icc hm.1 hs.2
      have h1 := step_le e hA (a := k * τ) (b := (k + 1 : ℕ) * τ) (κ := κ) (M := M) (B := B)
        (by linarith) (by simp only [clamp_eq hm]; exact hM _ hm) (fun s hs' => by
          simp only [clamp_eq hm, clamp_eq (hsub hs')]
          rw [← dist_eq_norm]
          refine hU s (hsub hs') _ hm ?_
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs'.1])]
          linarith [hs'.2]) (fun s hs' => hB s (hsub hs'))
      rw [e1] at h1
      simp only [clamp_eq hm] at h1
      have h2 : ‖exp ((τ : ℂ) • A (k * τ))‖ ≤ Real.exp (M * τ) := by
        refine (norm_exp_mat _).trans (Real.exp_le_exp.mpr ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _ hm) hτ0
      have e2 : e.V ((k + 1 : ℕ) * τ) - stepsP A τ (k + 1) =
          (e.V ((k + 1 : ℕ) * τ) - exp ((τ : ℂ) • A (k * τ)) * e.V (k * τ)) +
            exp ((τ : ℂ) • A (k * τ)) * (e.V (k * τ) - stepsP A τ k) := by
        rw [stepsP, Matrix.mul_sub]; abel
      rw [e2]
      have h3 := norm_add_le_of_le h1 ((norm_mul_le _ _).trans (mul_le_mul h2 (ih (by omega))
        (norm_nonneg _) (Real.exp_pos _).le))
      refine h3.trans ?_
      obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (M * τ) := ⟨_, rfl⟩
      rw [← hE] at hE1 ⊢
      have h4 : 1 ≤ E ^ k := one_le_pow₀ hE1
      have h5 : 0 ≤ E * (κ * B * τ) := by positivity
      push_cast
      calc E * (κ * B) * τ + E * (k * (κ * B * τ) * E ^ k) =
            E * (κ * B * τ) * 1 + k * (E * (κ * B * τ)) * E ^ k := by ring
        _ ≤ E * (κ * B * τ) * E ^ k + k * (E * (κ * B * τ)) * E ^ k := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have h := main N le_rfl
  rw [hNτ, evoC_V, ← Real.exp_natCast_mul] at h
  have e3 : (N : ℝ) * (M * τ) = M * t := by rw [← hNτ]; ring
  have e4 : N * (κ * B * τ) * Real.exp (M * t) = κ * c := by rw [hcdef, ← hNτ]; ring
  rw [e3, e4] at h
  rw [dist_eq_norm, norm_sub_rev]
  refine h.trans_lt ?_
  rw [hκ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

end ImpurityComplexity.ModeWords

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial ComplexConjugate Set Filter Topology
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

/-! ## The auxiliary model -/

section aux
variable (G' : Fam J m) (β : ℝ) (h₀ : IOp m)

lemma ext_op_one (k : Fin (P + 1)) : (ext (Mode P J)
    (dr (sp (pp m)) false k (eo (1 : IOp m) true false)) :
      Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ) = 1 := by
  rw [eo_one, dr_one]; exact ext_one

lemma auxProdF_steps (g : FLeg m P) (τ : ℝ) (hτ : 0 ≤ τ) (l : List (FStep m P)) : ∀ k : ℕ,
    auxProdF G' β h₀ ((g.toLeg.steps τ hτ k).map (fun s => (⟨s, g.fold⟩ : FStep m P)) ++ l) =
      stepsP (fun s => auxGenF G' P β true (g.h s) (g.lam s)) τ k * auxProdF G' β h₀ l
  | 0 => (Matrix.one_mul _).symm
  | k + 1 => by
    have ih := auxProdF_steps g τ hτ l k
    show ext _ (dr (sp (pp m)) false g.fold (eo (1 : IOp m) true false)) *
      exp ((τ : ℂ) • auxGenF G' P β true (g.h (k * τ)) (g.lam (k * τ))) *
        auxProdF G' β h₀ ((g.toLeg.steps τ hτ k).map (fun s => (⟨s, g.fold⟩ : FStep m P)) ++ l) = _
    rw [ih, ext_op_one, Matrix.one_mul, stepsP, Matrix.mul_assoc]

lemma auxProdF_refine (g : FLeg m P) (N : ℕ) (l : List (FStep m P)) :
    auxProdF G' β h₀ (g.refine N ++ l) =
      ext _ (dr (sp (pp m)) g.o g.fold (eo g.A g.left g.o)) *
        stepsP (fun s => auxGenF G' P β true (g.h s) (g.lam s)) (g.t / N) N *
          auxProdF G' β h₀ l := by
  have h := auxProdF_steps G' β h₀ g (g.t / N) (div_nonneg g.t_nonneg N.cast_nonneg) l N
  show ext _ (dr (sp (pp m)) g.o g.fold (eo g.A g.left g.o)) *
    exp (((0 : ℝ) : ℂ) • auxGenF G' P β true (g.h 0) (g.lam 0)) * auxProdF G' β h₀ _ = _
  rw [Complex.ofReal_zero, zero_smul, exp_zero, Matrix.mul_one, Matrix.mul_assoc]
  exact congrArg _ h

/-- **Constant steps converge to the driven auxiliary model**: if every leg is replaced by `N`
    constant steps, the value converges to that of the ordered exponentials. -/
theorem tendsto_auxValD (l : List (CLeg m P)) : Tendsto (fun N : ℕ =>
    auxValF G' β h₀ ((l.map CLeg.toFLeg).flatMap (FLeg.refine N))) atTop
      (𝓝 (auxValD G' β h₀ (l.map CLeg.toFLeg))) := by
  have h : Tendsto (fun N : ℕ => auxProdF G' β h₀ ((l.map CLeg.toFLeg).flatMap (FLeg.refine N)))
      atTop (𝓝 (auxProdD G' β h₀ (l.map CLeg.toFLeg))) := by
    induction l with
    | nil => exact tendsto_const_nhds
    | cons g l ih =>
      have h1 := tendsto_steps g.t_nonneg (continuousOn_gen G' β g)
      have h2 := (h1.const_mul (ext (Mode P J)
        (dr (sp (pp m)) g.o g.fold (eo g.A g.left g.o)))).mul ih
      refine h2.congr fun N => ?_
      rw [List.map_cons, List.flatMap_cons]
      exact (auxProdF_refine G' β h₀ g.toFLeg N _).symm
  exact ((continuous_fn _ _).tendsto _).comp h

/-- Same signs. -/
def SameSg (l l' : List (FStep m P)) : Prop := sgnF l = sgnF l' ∧ ∀ k, cov l k = cov l' k

lemma SameSg.skip {l l' : List (FStep m P)} (h : SameSg l l') {s : FStep m P} (hs : s.o = false) :
    SameSg (s :: l) l' := by
  refine ⟨?_, fun k => ?_⟩
  · rw [sgnF, hs, h.1]; simp
  · rw [cov, hs, h.2]; simp

lemma SameSg.cons {l l' : List (FStep m P)} (h : SameSg l l') {s s' : FStep m P}
    (h1 : s.o = s'.o) (h2 : s.fold = s'.fold) (h3 : s.left = s'.left) :
    SameSg (s :: l) (s' :: l') := by
  refine ⟨?_, fun k => ?_⟩
  · rw [sgnF, sgnF, h1, h2, h.1, h.2]
  · rw [cov, cov, h1, h2, h3, h.2]

lemma SameSg.steps (g : FLeg m P) (τ : ℝ) (hτ : 0 ≤ τ) {l l' : List (FStep m P)}
    (h : SameSg l l') : ∀ j : ℕ,
      SameSg ((g.toLeg.steps τ hτ j).map (fun s => (⟨s, g.fold⟩ : FStep m P)) ++ l) l'
  | 0 => h
  | j + 1 => SameSg.skip (SameSg.steps g τ hτ h j) rfl

lemma sgnF_refine (l : List (CLeg m P)) (N : ℕ) :
    SameSg ((l.map CLeg.toFLeg).flatMap (FLeg.refine N)) (froz l) := by
  induction l with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons g l ih => exact SameSg.cons (SameSg.steps g.toFLeg _ _ ih N) rfl rfl rfl

/-- The correlators with constant steps converge to the driven one. -/
theorem tendsto_auxCorrD (l : List (CLeg m P)) : Tendsto (fun N : ℕ =>
    auxCorrF G' β h₀ ((l.map CLeg.toFLeg).flatMap (FLeg.refine N))) atTop
      (𝓝 (auxCorrD G' β h₀ (l.map CLeg.toFLeg))) := by
  have h := ((tendsto_auxValD G' β h₀ l).div_const
    (auxValF G' β h₀ ([] : List (FStep m P)))).const_mul (sgnF (froz l))
  have e : (l.map CLeg.toFLeg).map (fun g => g.at 0) = froz l := by rw [List.map_map]; rfl
  rw [auxCorrD, e]
  exact h.congr fun N => by rw [auxCorrF, (sgnF_refine l N).1]

/-- **The denominator is conserved with a drive**: legs without external operators do not change the
    value, because `⟨⟨1,0| G_R(s) = 0` at every time (`vL_auxGenF`). -/
theorem auxValD_idle (l : List (CLeg m P)) (hl : ∀ g ∈ l, g.A = 1 ∧ g.o = false) :
    auxValD G' β h₀ (l.map CLeg.toFLeg) = auxValF G' β h₀ ([] : List (FStep m P)) := by
  refine tendsto_nhds_unique (tendsto_auxValD G' β h₀ l)
    (tendsto_const_nhds.congr fun N => (auxValF_idle G' β h₀ _ fun s hs => ?_).symm)
  obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
  have hst : ∀ (τ : ℝ) (hτ : 0 ≤ τ) (k : ℕ), ∀ s ∈ g'.toLeg.steps τ hτ k,
      s.A = 1 ∧ s.o = false := by
    intro τ hτ k
    induction k with
    | zero => intro s hs; exact absurd hs List.not_mem_nil
    | succ k ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨rfl, rfl⟩
      · exact ih s hs
  rcases List.mem_cons.mp hs' with rfl | hs'
  · exact hl g' hg'
  · exact hst _ _ N s' hs'

end aux

/-! ## Impurity and bath -/

section phys
variable (D : DiscreteModel m L) (β : ℝ) (h₀ : IOp m)

lemma continuousOn_legH (g : CLeg m P) : ContinuousOn (legH D g.toLeg) (Icc 0 g.t) := by
  have h1 : Continuous fun h : IOp m => (imp h : Matrix (Occ m L) (Occ m L) ℂ) :=
    continuous_matrix fun p q => (continuous_id.matrix_elem _ _).mul continuous_const
  have h2 : Continuous fun μ : Fin m → ℂ => HD D μ := by
    unfold HD
    refine continuous_finsetSum _ fun α _ => ?_
    exact ((continuous_apply α).smul continuous_const).add
      ((Complex.continuous_conj.comp (continuous_apply α)).smul continuous_const)
  exact ((h1.comp_continuousOn g.h_cont).add (h2.comp_continuousOn g.lam_cont)).add
    continuousOn_const

/-- Schrödinger's equation has a solution on every leg with a continuous drive. -/
lemma exists_props_cont (l : List (CLeg m P)) : ∃ U, Props D (l.map CLeg.toFLeg) U := by
  classical
  have h : ∀ g : FLeg m P, ∃ V, g ∈ l.map CLeg.toFLeg → IsProp (legH D g.toLeg) g.t V := by
    intro g
    by_cases hg : g ∈ l.map CLeg.toFLeg
    · obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
      obtain ⟨V, hV⟩ := exists_isProp g'.t_nonneg (continuousOn_legH D g')
      exact ⟨V, fun _ => hV⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose U hU using h
  exact ⟨U, hU⟩

lemma prodE_eq (H : ℝ → Matrix (Occ m L) (Occ m L) ℂ) (τ : ℝ) :
    ∀ k : ℕ, prodE H τ k = stepsP (fun s => (-Complex.I) • H s) τ k
  | 0 => rfl
  | k + 1 => by
    rw [prodE, stepsP, prodE_eq H τ k, stepE, smul_smul]
    congr 3; ring

/-- Constant steps converge to the propagator of a leg. -/
lemma tendsto_prodE (g : CLeg m P) {U : Matrix (Occ m L) (Occ m L) ℂ}
    (hU : IsProp (legH D g.toLeg) g.t U) :
    Tendsto (fun N : ℕ => prodE (legH D g.toLeg) (g.t / N) N) atTop (𝓝 U) := by
  have hc : ContinuousOn (fun s => (-Complex.I) • legH D g.toLeg s) (Icc 0 g.t) :=
    (continuousOn_const (c := -Complex.I)).smul (continuousOn_legH D g)
  have h1 := tendsto_steps g.t_nonneg hc
  have h2 : IsOrdExp (fun s => (-Complex.I) • legH D g.toLeg s) g.t U := by
    obtain ⟨V, v0, v1, v2⟩ := hU
    exact ⟨V, v0, v1, fun s hs => by rw [smul_mul_assoc]; exact v2 s hs⟩
  have h3 : U = ordExp (fun s => (-Complex.I) • legH D g.toLeg s) g.t :=
    IsOrdExp.unique g.t_nonneg hc h2 (isOrdExp_ordExp g.t_nonneg hc)
  rw [h3]
  exact h1.congr fun N => (prodE_eq (legH D g.toLeg) (g.t / N) N).symm

lemma tendsto_oP :
    ∀ (k : ℕ) (F : ℕ → Fin k → Matrix (Occ m L) (Occ m L) ℂ)
      (F' : Fin k → Matrix (Occ m L) (Occ m L) ℂ),
      (∀ j, Tendsto (fun N => F N j) atTop (𝓝 (F' j))) →
        Tendsto (fun N => oP k (F N)) atTop (𝓝 (oP k F'))
  | 0, _, _, _ => tendsto_const_nhds
  | k + 1, F, F', h => (tendsto_oP k (fun N j => F N j.succ) (fun j => F' j.succ)
      fun j => h j.succ).mul (h 0)

/-- **The driven correlator of impurity and bath** is the limit of the correlators of constant
    steps, for continuous drives. -/
theorem tendsto_corrD (l : List (CLeg m P)) (hl : ∀ g ∈ l, ∀ s, (g.h s).IsHermitian)
    {U : FLeg m P → Matrix (Occ m L) (Occ m L) ℂ} (hU : Props D (l.map CLeg.toFLeg) U) :
    Tendsto (fun N : ℕ => corrF D β h₀ ((l.map CLeg.toFLeg).flatMap (FLeg.refine N))) atTop
      (𝓝 (corrD D β h₀ (l.map CLeg.toFLeg) U)) := by
  have key : ∀ i : Fin (P + 1), Tendsto (fun N : ℕ =>
        fwd D ((l.map CLeg.toFLeg).flatMap (FLeg.refine N)) i) atTop
          (𝓝 (fwdD U (l.map CLeg.toFLeg) i)) ∧
      Tendsto (fun N : ℕ => bwd D ((l.map CLeg.toFLeg).flatMap (FLeg.refine N)) i) atTop
        (𝓝 (bwdD U (l.map CLeg.toFLeg) i)) := by
    intro i
    induction l with
    | nil => exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
    | cons g l ih =>
      obtain ⟨i1, i2⟩ := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
        fun g hg => hU g (List.mem_cons_of_mem _ hg)
      have h1 := tendsto_prodE D g (hU g.toFLeg List.mem_cons_self)
      have hH : ∀ s, (legH D g.toLeg s).IsHermitian := fun s =>
        herm_HW D (hl g List.mem_cons_self s) _
      have h2 : Tendsto (fun N : ℕ => (prodE (legH D g.toLeg) (g.t / N) N)ᴴ) atTop
          (𝓝 (U g.toFLeg)ᴴ) := ((continuous_id.matrix_conjTranspose).tendsto _).comp h1
      constructor
      · refine ((h1.mul i1).const_mul
          (if g.fold = i ∧ g.left = true then imp g.A else 1)).congr fun N => ?_
        rw [List.map_cons, List.flatMap_cons, (words_refine D hH N _ i).1]
      · refine ((i2.mul h2).mul_const
          (if g.fold = i ∧ g.left = false then imp g.A else 1)).congr fun N => ?_
        rw [List.map_cons, List.flatMap_cons, (words_refine D hH N _ i).2]
  have h1 : Tendsto (fun N : ℕ => Cw D ((l.map CLeg.toFLeg).flatMap (FLeg.refine N))) atTop
      (𝓝 (CwD U (l.map CLeg.toFLeg))) :=
    tendsto_oP (P + 1) _ _ fun k => (key k).2.mul (key k).1
  have h2 : Continuous fun X : Matrix (Occ m L) (Occ m L) ℂ =>
      (X * heat (HW D h₀ fun _ => 1) β).trace / (heat (HW D h₀ fun _ => 1) β).trace :=
    ((continuous_id.mul continuous_const).matrix_trace).div_const _
  exact (h2.tendsto _).comp h1

/-- **A driven discrete bath has the same representation**, `β ≥ 0`. The contour-ordered correlator
    of impurity and bath, given by Schrödinger's equation with the continuous drives `H_imp(s)` and
    `λ(s)`, is the quotient of the expansions of `aux_representation_driven` for the kernel of the
    bath. So the driven auxiliary correlator is the driven correlator with the kernel `K` replaced
    by `K̃`. -/
theorem phys_representation_driven {β : ℝ} (hβ : 0 ≤ β) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (l : List (CLeg m P))
    (hl : ∀ g ∈ l, (∀ s, (g.h s).IsHermitian) ∧ ‖g.A‖ ≤ 1)
    {U : FLeg m P → Matrix (Occ m L) (Occ m L) ℂ} (hU : Props D (l.map CLeg.toFLeg) U) :
    corrD D β h₀ (l.map CLeg.toFLeg) U =
      sgnF (froz l) * ((∑' n, hybTermD ((physFam D).K β) h₀ H hβ l n) /
        ∑' n, hybTerm ((physFam D).K β) h₀ H hβ ([] : List (FStep m P)) n) := by
  have hc : ∀ T, Fam.Close (physFam D) (physFam D) β T 0 := by
    intro T α α' s u _ _ _ _; simp
  have hs : ∀ N : ℕ, ∀ s ∈ (l.map CLeg.toFLeg).flatMap (FLeg.refine N),
      s.h.IsHermitian ∧ ‖s.A‖ ≤ 1 := by
    intro N s hs
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    obtain ⟨h1, h2⟩ := hl g' hg'
    have hst : ∀ (τ : ℝ) (hτ : 0 ≤ τ) (k : ℕ), ∀ s ∈ g'.toLeg.steps τ hτ k,
        s.h.IsHermitian ∧ ‖s.A‖ ≤ 1 := by
      intro τ hτ k
      induction k with
      | zero => intro s hs; exact absurd hs (List.not_mem_nil)
      | succ k ih =>
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨h1 _, norm_one_matrix_le⟩
        · exact ih s hs
    rcases List.mem_cons.mp hs' with rfl | hs'
    · exact ⟨h1 0, h2⟩
    · exact hst _ _ N s' hs'
  have h1 := tendsto_auxCorrD (physFam D) β h₀ l
  have h2 := tendsto_corrD D β h₀ l (fun g hg => (hl g hg).1) hU
  have h3 : ∀ N : ℕ, auxCorrF (physFam D) β h₀ ((l.map CLeg.toFLeg).flatMap (FLeg.refine N)) =
      corrF D β h₀ ((l.map CLeg.toFLeg).flatMap (FLeg.refine N)) := by
    intro N
    have h := (folds_of_nonneg (physFam D) D H hh hβ _ (hs N) le_rfl le_rfl (hc _)
      (by rw [zero_mul]; norm_num)).2
    rw [zero_mul, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have h4 := tendsto_nhds_unique (h1.congr h3) h2
  have e : (l.map CLeg.toFLeg).map (fun g => g.at 0) = froz l := by rw [List.map_map]; rfl
  rw [← h4, auxCorrD, e, ← (aux_exact_driven (physFam D) hβ H l).tsum_eq,
    ← (aux_exact (physFam D) hβ H ([] : List (FStep m P))).tsum_eq]

end phys

end ImpurityComplexity.Folds
