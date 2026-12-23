import ImpurityComplexity.BosonQuenchTheorem
import ImpurityComplexity.BosonCorrelatedTheorem
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Infinite-Dimensional Bosonic Semigroup Construction and Continuum-Bath Limit for Theorem 9

This module formalizes the two analytical closure pillars for **Theorem 9** (`thm:bosonic`):

## Part 1: Infinite-Dimensional Bosonic Fock Space & Strongly Continuous Contraction Semigroup
1. **Infinite-dimensional bosonic spaces** (`BosonFock`, `BosonLiouville`, `BosonSector`):
   - `BosonFock d_imp M := lp (fun _ : Fin d_imp × (Fin M → ℕ) => ℂ) 2` is the genuine
     infinite-dimensional $M$-mode bosonic Fock Hilbert space (`InnerProductSpace ℂ`,
     `CompleteSpace`).
   - `BosonLiouville d_imp M := lp (fun _ : (Fin d_imp × (Fin M → ℕ)) × (Fin d_imp × (Fin M → ℕ)) => ℂ) 1`
     is the infinite-dimensional $\ell^1$ density-operator Banach space (`CompleteSpace`).
   - Finite-cutoff projections `lpCutoffProj`, `fockCutoffProj`, `liouvilleCutoffProj` onto
     total boson number `∑ m, n m < K`, strong convergence `P_K → 1` (`lpCutoffProj_tendsto_id`),
     density of the finite-boson-number subspace (`dense_finiteDegreeSubspace`), and clean
     algebra-homomorphic embedding `embedFockMatrix` of finite-$K$ matrices into continuous linear
     operators on `BosonFock d_imp M`.
2. **Infinite-dimensional contraction semigroup construction** (`bosonInfDimSemigroup`,
   `boson_infdim_semigroup_zero`, `boson_infdim_semigroup_comp`,
   `boson_infdim_semigroup_continuous`, `boson_infdim_truncation_bound`,
   `boson_infdim_semigroup_exists`, `boson_infdim_exp_moment_preserved`):
   - Given any sequence of $K$-truncated contractive evolutions `T_K(t)` satisfying the
     finite-$K$ Duhamel truncation bound on the dense subspace of finite-boson-number states,
     `{T_K(t) x}` converges strongly on the **entire** infinite-dimensional Banach space to a
     **unique strongly continuous contraction semigroup** `T : ℝ≥0 → (X →L[ℂ] X)` with
     `T 0 = 1`, `T (s + t) = T s * T t`, strong continuity `Continuous (fun t => T t x)` for
     every `x : X`, and direct truncation bound `‖T t ρ - T_K K t ρ‖ ≤ δ` for `K ≥ K_*(δ)`.
3. **Concrete infinite-dimensional witness** (`boson_damped_harmonic_semigroup_witness`):
   - Non-vacuous instantiation on the genuinely infinite-dimensional damped harmonic oscillator /
     pseudomode system on `BosonFock 1 1`, including explicit exponential convergence on an
     infinite-support geometric Fock state `ψ_geo(n) = (1 / 2)^n`.

## Part 2: Continuum-Bath Limit Existence & Theorem 9(a)–(c) Continuum Closure
1. **Quench continuum limit** (`IsBosonQuenchContCorr`, `boson_continuum_quench_limit_exists`,
   `boson_quench_discrete_to_cont_bound`):
   - Existence and uniqueness of the continuum-bath quench correlator as $L^1$ kernel error
     `ε → 0`, proved from `CompleteSpace ℂ` and `boson_fv_stability` (`BosonQuenchTheorem.lean`).
2. **Thermal / correlated continuum limit** (`IsBosonThermalContCorr`,
   `boson_continuum_thermal_limit_exists`, `boson_thermal_discrete_to_cont_bound`):
   - Existence and uniqueness of the continuum-bath static and correlated Kadanoff–Baym
     correlator as $L^1$ contour-kernel error `ε → 0`, proved from `CompleteSpace ℂ` and
     `boson_kb_contour_stability` (`BosonCorrelatedTheorem.lean`).
3. **End-to-end Theorem 9 continuum closure** (`theorem_nine_a_continuum_closure`,
   `theorem_nine_b_continuum_closure`, `theorem_nine_c_continuum_closure`,
   `theorem_nine_continuum_closure`, `theorem_nine_continuum_closure_witness`):
   - Combines the continuum-bath limits with `theorem_nine_boson_quench`,
     `theorem_nine_boson_static`, and `theorem_nine_boson_correlated_ohmic` to prove that the
     finite-dimensional truncated algorithms compute the unique continuum bosonic correlator to
     error `≤ δ` in time `2^{O(log³ X)} · poly(Λ_imp, ℓ_d)`.
-/

namespace ImpurityComplexity.BosonSemigroupLimit

open Real Complex MeasureTheory Set Filter Topology
open scoped NNReal InnerProductSpace

/-! ============================================================================
# Part 1: Infinite-Dimensional Bosonic Fock Space & Contractive Semigroup
============================================================================ -/

/-! ### 1.1 Infinite-Dimensional Bosonic Fock & Liouville Spaces -/

/-- Basis index for a `d_imp`-level impurity coupled to `M` bosonic modes:
an impurity index `i : Fin d_imp` together with occupation numbers `n : Fin M → ℕ`. -/
abbrev BosonBasis (d_imp M : ℕ) : Type := Fin d_imp × (Fin M → ℕ)

/-- Total boson occupation number `∑ m, n m` of a Fock basis state. -/
def totalBosons {d_imp M : ℕ} (α : BosonBasis d_imp M) : ℕ :=
  ∑ m : Fin M, α.2 m

/-- Maximum total boson number of a density-operator basis pair `(α, β)`. -/
def totalBosonsPair {d_imp M : ℕ} (p : BosonBasis d_imp M × BosonBasis d_imp M) : ℕ :=
  max (totalBosons p.1) (totalBosons p.2)

/-- Genuine infinite-dimensional `M`-mode bosonic Fock Hilbert space
`ℓ²(Fin d_imp × (Fin M → ℕ), ℂ)` with `InnerProductSpace ℂ` and `CompleteSpace`. -/
abbrev BosonFock (d_imp M : ℕ) : Type :=
  lp (fun _ : BosonBasis d_imp M => ℂ) 2

/-- Genuine infinite-dimensional bosonic density-operator `ℓ¹` Banach space
`ℓ¹((Fin d_imp × (Fin M → ℕ))², ℂ)` with `NormedSpace ℂ` and `CompleteSpace`. -/
abbrev BosonLiouville (d_imp M : ℕ) : Type :=
  lp (fun _ : BosonBasis d_imp M × BosonBasis d_imp M => ℂ) 1

/-- The bosonic basis is genuinely infinite whenever `1 ≤ d_imp` and `1 ≤ M`. -/
theorem bosonBasis_infinite {d_imp M : ℕ} (hd : 1 ≤ d_imp) (hM : 1 ≤ M) :
    Infinite (BosonBasis d_imp M) := by
  let emb : ℕ → BosonBasis d_imp M := fun n =>
    (⟨0, by omega⟩, fun m => if m.val = 0 then n else 0)
  refine Infinite.of_injective emb ?_
  intro n₁ n₂ h
  have h2 := congrArg (fun x : BosonBasis d_imp M => x.2 ⟨0, by omega⟩) h
  simpa [emb] using h2

/-- Finite-cutoff Fock sector of states with total boson number `< K`. -/
abbrev BosonSector (d_imp M K : ℕ) : Type :=
  {α : BosonBasis d_imp M // totalBosons α < K}

/-- Every finite-cutoff sector `{α | ∑ m, n m < K}` is finite. -/
theorem finite_bosonSector (d_imp M K : ℕ) : Finite (BosonSector d_imp M K) := by
  let f : BosonSector d_imp M K → Fin d_imp × (Fin M → Fin K) := fun α =>
    (α.1.1, fun m => ⟨α.1.2 m, lt_of_le_of_lt
      (Finset.single_le_sum (fun j _ => Nat.zero_le (α.1.2 j)) (Finset.mem_univ m)) α.2⟩)
  refine Finite.of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun p : Fin d_imp × (Fin M → Fin K) => p.1) h
  · ext m
    exact congrArg (fun p : Fin d_imp × (Fin M → Fin K) => (p.2 m).val) h

noncomputable instance instFintypeBosonSector (d_imp M K : ℕ) : Fintype (BosonSector d_imp M K) :=
  @Fintype.ofFinite _ (finite_bosonSector d_imp M K)

/-! ### 1.2 Finite-Cutoff Projections, Density, and Matrix Embeddings -/

section LpCutoff

variable {ι : Type*}

private lemma lp_indicator_memℓp (deg : ι → ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (K : ℕ) (x : lp (fun _ : ι => ℂ) p) :
    Memℓp (fun i : ι => if deg i < K then x i else 0) p := by
  rw [memℓp_gen_iff hp0]
  have hx : Summable (fun i : ι => ‖x i‖ ^ p.toReal) := (memℓp_gen_iff hp0).mp x.2
  refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (norm_nonneg _) _) (fun i => ?_) hx
  split_ifs
  · exact le_rfl
  · rw [norm_zero, Real.zero_rpow (ne_of_gt hp0)]
    exact Real.rpow_nonneg (norm_nonneg _) _

private lemma lp_cutoff_norm_le_raw (deg : ι → ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (K : ℕ) (x : lp (fun _ : ι => ℂ) p) :
    ‖(⟨fun i : ι => if deg i < K then x i else 0, lp_indicator_memℓp deg p hp0 K x⟩ :
        lp (fun _ : ι => ℂ) p)‖ ≤ ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow hp0, lp.norm_eq_tsum_rpow hp0]
  apply Real.rpow_le_rpow
  · exact tsum_nonneg fun i => Real.rpow_nonneg (norm_nonneg _) _
  · have hsum_x : Summable (fun i : ι => ‖x i‖ ^ p.toReal) := (memℓp_gen_iff hp0).mp x.2
    have hsum_cut : Summable (fun i : ι => ‖(if deg i < K then x i else 0)‖ ^ p.toReal) :=
      (memℓp_gen_iff hp0).mp (lp_indicator_memℓp deg p hp0 K x)
    refine hsum_cut.tsum_le_tsum (fun i => ?_) hsum_x
    change ‖if deg i < K then x i else 0‖ ^ p.toReal ≤ ‖x i‖ ^ p.toReal
    split_ifs
    · exact le_rfl
    · rw [norm_zero, Real.zero_rpow (ne_of_gt hp0)]
      exact Real.rpow_nonneg (norm_nonneg _) _
  · positivity

/-- Continuous linear projection `P_K` onto `{i | deg i < K}` on the infinite-dimensional
Banach space `lp (fun _ : ι => ℂ) p` (`1 ≤ p < ∞`). -/
noncomputable def lpCutoffProj (deg : ι → ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (K : ℕ) :
    lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => if deg i < K then x i else 0, lp_indicator_memℓp deg p hp0 K x⟩
      map_add' := fun x y => by
        apply lp.ext; ext i
        change (if deg i < K then (x + y) i else 0) =
          (if deg i < K then x i else 0) + (if deg i < K then y i else 0)
        simp only [FunLike.coe_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x => by
        apply lp.ext; ext i
        change (if deg i < K then (c • x) i else 0) =
          c * (if deg i < K then x i else 0)
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp }
    1
    (fun x => by
      rw [one_mul]
      exact lp_cutoff_norm_le_raw deg p hp0 K x)

lemma lpCutoffProj_apply (deg : ι → ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (K : ℕ) (x : lp (fun _ : ι => ℂ) p) (i : ι) :
    (lpCutoffProj deg p hp0 K x) i = if deg i < K then x i else 0 := rfl

lemma lpCutoffProj_norm_le (deg : ι → ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (K : ℕ) (x : lp (fun _ : ι => ℂ) p) :
    ‖lpCutoffProj deg p hp0 K x‖ ≤ ‖x‖ :=
  lp_cutoff_norm_le_raw deg p hp0 K x

lemma lpCutoffProj_opNorm_le (deg : ι → ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (K : ℕ) :
    ‖lpCutoffProj deg p hp0 K‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact lpCutoffProj_norm_le deg p hp0 K x

lemma lpCutoffProj_idem (deg : ι → ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (K : ℕ) :
    lpCutoffProj deg p hp0 K * lpCutoffProj deg p hp0 K = lpCutoffProj deg p hp0 K := by
  ext x i
  change (lpCutoffProj deg p hp0 K (lpCutoffProj deg p hp0 K x)) i = _
  simp only [lpCutoffProj_apply]
  split_ifs <;> rfl

private lemma tsum_le_sub_finset {ι : Type*} {f g : ι → ℝ} (s : Finset ι)
    (hf : Summable f) (hg0 : ∀ i, 0 ≤ g i) (hgle : ∀ i, g i ≤ f i)
    (hgz : ∀ i ∈ s, g i = 0) :
    (∑' i, g i) ≤ (∑' i, f i) - ∑ i ∈ s, f i := by
  classical
  have hg : Summable g := Summable.of_nonneg_of_le hg0 hgle hf
  have hsum_ind : Summable (fun i : ι => if i ∈ s then f i else 0) :=
    summable_of_ne_finset_zero (s := s) fun i hi => by simp [hi]
  have hterm : ∀ i : ι, (if i ∈ s then f i else 0) + g i ≤ f i := by
    intro i
    by_cases hi : i ∈ s
    · simp [hi, hgz i hi]
    · simp [hi, hgle i]
  have hle := (hsum_ind.add hg).tsum_le_tsum hterm hf
  rw [hsum_ind.tsum_add hg] at hle
  have htsum_ind : (∑' i : ι, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
    rw [tsum_eq_sum (s := s) (fun i hi => by simp [hi])]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  rw [htsum_ind] at hle
  linarith

/-- Strong convergence `P_K x → x` as `K → ∞` for EVERY element `x` of `lp (fun _ : ι => ℂ) p`
(`1 ≤ p < ∞`). -/
theorem lpCutoffProj_tendsto_id (deg : ι → ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (x : lp (fun _ : ι => ℂ) p) :
    Tendsto (fun K : ℕ => lpCutoffProj deg p hp0 K x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set f : ι → ℝ := fun i => ‖x i‖ ^ p.toReal
  have hx : Summable f := (memℓp_gen_iff hp0).mp x.2
  have hεp : 0 < ε ^ p.toReal := Real.rpow_pos_of_pos hε p.toReal
  have hhas : ∀ᶠ s : Finset ι in atTop, dist (∑ i ∈ s, f i) (∑' i : ι, f i) < ε ^ p.toReal :=
    Metric.tendsto_nhds.mp hx.hasSum (ε ^ p.toReal) hεp
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp hhas
  refine ⟨s.sup deg + 1, fun K hK => ?_⟩
  rw [dist_eq_norm]
  have hdiff_pow : ‖lpCutoffProj deg p hp0 K x - x‖ ^ p.toReal < ε ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hp0]
    have hle := tsum_le_sub_finset (g := fun i => ‖(lpCutoffProj deg p hp0 K x - x) i‖ ^ p.toReal) s hx
      (fun i => Real.rpow_nonneg (norm_nonneg _) _)
      (fun i => by
        have hval : (lpCutoffProj deg p hp0 K x - x) i = if deg i < K then 0 else -x i := by
          simp only [FunLike.coe_sub, Pi.sub_apply, lpCutoffProj_apply]
          split_ifs <;> simp
        rw [hval]
        split_ifs
        · rw [norm_zero, Real.zero_rpow (ne_of_gt hp0)]
          exact Real.rpow_nonneg (norm_nonneg _) _
        · rw [norm_neg])
      (fun i hi => by
        have hdeg : deg i < K := by
          have hle_sup : deg i ≤ s.sup deg := Finset.le_sup (f := deg) hi
          omega
        have hval : (lpCutoffProj deg p hp0 K x - x) i = 0 := by
          simp only [FunLike.coe_sub, Pi.sub_apply, lpCutoffProj_apply, hdeg, ↓reduceIte, sub_self]
        rw [hval, norm_zero, Real.zero_rpow (ne_of_gt hp0)])
    have hdist := hs s le_rfl
    rw [Real.dist_eq] at hdist
    have habs := abs_lt.mp hdist
    linarith
  by_contra hge
  push Not at hge
  have hpow := Real.rpow_le_rpow (le_of_lt hε) hge (le_of_lt hp0)
  linarith

/-- The subspace of states supported on finitely many degree sectors (`∃ K, P_K x = x`). -/
def FiniteDegreeSubspace (deg : ι → ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) : Submodule ℂ (lp (fun _ : ι => ℂ) p) where
  carrier := {x | ∃ K : ℕ, lpCutoffProj deg p hp0 K x = x}
  add_mem' := by
    rintro x y ⟨Kx, hx⟩ ⟨Ky, hy⟩
    refine ⟨max Kx Ky, ?_⟩
    apply lp.ext; ext i
    simp only [lpCutoffProj_apply, FunLike.coe_add, Pi.add_apply]
    have hx' : (if deg i < Kx then x i else 0) = x i := congrArg (fun z => z i) hx
    have hy' : (if deg i < Ky then y i else 0) = y i := congrArg (fun z => z i) hy
    split_ifs with h
    · rfl
    · have h1 : ¬ deg i < Kx := fun hc => h (lt_of_lt_of_le hc (le_max_left _ _))
      have h2 : ¬ deg i < Ky := fun hc => h (lt_of_lt_of_le hc (le_max_right _ _))
      simp only [h1, ↓reduceIte] at hx'
      simp only [h2, ↓reduceIte] at hy'
      rw [← hx', ← hy', add_zero]
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c x ⟨Kx, hx⟩
    refine ⟨Kx, ?_⟩
    rw [map_smul, hx]

/-- The finite-boson-number subspace is dense in `lp (fun _ : ι => ℂ) p` (`1 ≤ p < ∞`). -/
theorem dense_finiteDegreeSubspace (deg : ι → ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) :
    Dense (FiniteDegreeSubspace deg p hp0 : Set (lp (fun _ : ι => ℂ) p)) := by
  rw [Metric.dense_iff]
  intro x r hr
  have ht := Metric.tendsto_atTop.mp (lpCutoffProj_tendsto_id deg p hp0 x) r hr
  obtain ⟨K, hK⟩ := ht
  refine ⟨lpCutoffProj deg p hp0 K x, ?_, ?_⟩
  · rw [Metric.mem_ball]
    exact hK K le_rfl
  · refine ⟨K, ?_⟩
    exact congrArg (fun T : _ →L[ℂ] _ => T x) (lpCutoffProj_idem deg p hp0 K)

end LpCutoff

private lemma ennreal_two_toReal_pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
private lemma ennreal_one_toReal_pos : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num

/-- Orthogonal finite-cutoff projection `P_K` onto total boson number `∑ m, n m < K`
on the infinite-dimensional Fock Hilbert space `BosonFock d_imp M`. -/
noncomputable def fockCutoffProj (d_imp M K : ℕ) :
    BosonFock d_imp M →L[ℂ] BosonFock d_imp M :=
  lpCutoffProj (@totalBosons d_imp M) 2 ennreal_two_toReal_pos K

/-- Finite-cutoff projection `Q_K` onto `max(∑ n, ∑ n') < K` on the infinite-dimensional
density-operator Banach space `BosonLiouville d_imp M`. -/
noncomputable def liouvilleCutoffProj (d_imp M K : ℕ) :
    BosonLiouville d_imp M →L[ℂ] BosonLiouville d_imp M :=
  lpCutoffProj (@totalBosonsPair d_imp M) 1 ennreal_one_toReal_pos K

/-- Dense subspace of finite-boson-number vectors in `BosonFock d_imp M`. -/
def FiniteBosonFockSubspace (d_imp M : ℕ) : Submodule ℂ (BosonFock d_imp M) :=
  FiniteDegreeSubspace (@totalBosons d_imp M) 2 ennreal_two_toReal_pos

/-- Dense subspace of finite-boson-number density operators in `BosonLiouville d_imp M`. -/
def FiniteBosonLiouvilleSubspace (d_imp M : ℕ) : Submodule ℂ (BosonLiouville d_imp M) :=
  FiniteDegreeSubspace (@totalBosonsPair d_imp M) 1 ennreal_one_toReal_pos

theorem fockCutoffProj_tendsto_id (d_imp M : ℕ) (ψ : BosonFock d_imp M) :
    Tendsto (fun K : ℕ => fockCutoffProj d_imp M K ψ) atTop (𝓝 ψ) :=
  lpCutoffProj_tendsto_id (@totalBosons d_imp M) 2 ennreal_two_toReal_pos ψ

theorem liouvilleCutoffProj_tendsto_id (d_imp M : ℕ) (ρ : BosonLiouville d_imp M) :
    Tendsto (fun K : ℕ => liouvilleCutoffProj d_imp M K ρ) atTop (𝓝 ρ) :=
  lpCutoffProj_tendsto_id (@totalBosonsPair d_imp M) 1 ennreal_one_toReal_pos ρ

theorem dense_finiteBosonFock (d_imp M : ℕ) :
    Dense (FiniteBosonFockSubspace d_imp M : Set (BosonFock d_imp M)) :=
  dense_finiteDegreeSubspace (@totalBosons d_imp M) 2 ennreal_two_toReal_pos

theorem dense_finiteBosonLiouville (d_imp M : ℕ) :
    Dense (FiniteBosonLiouvilleSubspace d_imp M : Set (BosonLiouville d_imp M)) :=
  dense_finiteDegreeSubspace (@totalBosonsPair d_imp M) 1 ennreal_one_toReal_pos

/-! #### Embedding finite-`K` matrices into continuous linear operators on `BosonFock d_imp M` -/

private lemma embedFockMatrix_memℓp {d_imp M K : ℕ}
    (A : Matrix (BosonSector d_imp M K) (BosonSector d_imp M K) ℂ)
    (ψ : BosonFock d_imp M) :
    Memℓp (fun α : BosonBasis d_imp M =>
      if h : totalBosons α < K then
        ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * ψ β.1
      else 0) 2 := by
  rw [memℓp_gen_iff ennreal_two_toReal_pos]
  let s : Finset (BosonBasis d_imp M) :=
    (Finset.univ : Finset (BosonSector d_imp M K)).image Subtype.val
  refine summable_of_ne_finset_zero (s := s) fun α hα => ?_
  have hnot : ¬ totalBosons α < K := by
    intro hlt
    apply hα
    exact Finset.mem_image.mpr ⟨⟨α, hlt⟩, Finset.mem_univ _, rfl⟩
  simp [hnot]

/-- Clean algebra-homomorphic embedding of any finite-dimensional `K`-cutoff matrix
`A : Matrix (BosonSector d_imp M K) (BosonSector d_imp M K) ℂ` into a continuous linear operator
on the infinite-dimensional Fock Hilbert space `BosonFock d_imp M`. -/
noncomputable def embedFockMatrix {d_imp M K : ℕ}
    (A : Matrix (BosonSector d_imp M K) (BosonSector d_imp M K) ℂ) :
    BosonFock d_imp M →L[ℂ] BosonFock d_imp M :=
  LinearMap.mkContinuous
    { toFun := fun ψ =>
        ⟨fun α => if h : totalBosons α < K then
            ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * ψ β.1
          else 0, embedFockMatrix_memℓp A ψ⟩
      map_add' := fun ψ φ => by
        apply lp.ext; ext α
        change (if h : totalBosons α < K then
            ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * (ψ + φ) β.1 else 0) =
          (if h : totalBosons α < K then
            ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * ψ β.1 else 0) +
          (if h : totalBosons α < K then
            ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * φ β.1 else 0)
        split_ifs with h
        · simp only [FunLike.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        · simp
      map_smul' := fun c ψ => by
        apply lp.ext; ext α
        change (if h : totalBosons α < K then
            ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * (c • ψ) β.1 else 0) =
          c * (if h : totalBosons α < K then
            ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * ψ β.1 else 0)
        split_ifs with h
        · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by ring
        · simp }
    (Real.sqrt (∑ α : BosonSector d_imp M K, (∑ β : BosonSector d_imp M K, ‖A α β‖) ^ 2))
    (fun ψ => by
      set C_sq : ℝ := ∑ α : BosonSector d_imp M K, (∑ β : BosonSector d_imp M K, ‖A α β‖) ^ 2
      have hC_nn : 0 ≤ C_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hψ_le : ∀ β : BosonSector d_imp M K, ‖ψ β.1‖ ≤ ‖ψ‖ := fun β =>
        lp.norm_apply_le_norm (by simp) ψ β.1
      have hnorm_sq :
          ‖(⟨fun α => if h : totalBosons α < K then
              ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * ψ β.1
            else 0, embedFockMatrix_memℓp A ψ⟩ : BosonFock d_imp M)‖ ^ 2 ≤
          C_sq * ‖ψ‖ ^ 2 := by
        have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
        have hpow := lp.norm_rpow_eq_tsum ennreal_two_toReal_pos
          (⟨fun α => if h : totalBosons α < K then
              ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * ψ β.1
            else 0, embedFockMatrix_memℓp A ψ⟩ : BosonFock d_imp M)
        rw [h2, Real.rpow_two] at hpow
        rw [hpow]
        simp only [Real.rpow_two]
        let s : Finset (BosonBasis d_imp M) :=
          (Finset.univ : Finset (BosonSector d_imp M K)).image Subtype.val
        rw [tsum_eq_sum (s := s) (fun α hα => by
          have hnot : ¬ totalBosons α < K := fun hlt =>
            hα (Finset.mem_image.mpr ⟨⟨α, hlt⟩, Finset.mem_univ _, rfl⟩)
          simp [hnot])]
        have himg : (∑ α ∈ s,
            ‖if h : totalBosons α < K then
                ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * ψ β.1 else 0‖ ^ 2) =
            ∑ α : BosonSector d_imp M K,
              ‖∑ β : BosonSector d_imp M K, A α β * ψ β.1‖ ^ 2 := by
          rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
          refine Finset.sum_congr rfl fun α _ => ?_
          simp [α.2]
        change (∑ α ∈ s,
            ‖if h : totalBosons α < K then
                ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * ψ β.1 else 0‖ ^ 2) ≤ C_sq * ‖ψ‖ ^ 2
        rw [himg, Finset.sum_mul]
        refine Finset.sum_le_sum fun α _ => ?_
        have htri : ‖∑ β : BosonSector d_imp M K, A α β * ψ β.1‖ ≤
            (∑ β : BosonSector d_imp M K, ‖A α β‖) * ‖ψ‖ := by
          calc ‖∑ β : BosonSector d_imp M K, A α β * ψ β.1‖
              ≤ ∑ β : BosonSector d_imp M K, ‖A α β * ψ β.1‖ := norm_sum_le _ _
            _ = ∑ β : BosonSector d_imp M K, ‖A α β‖ * ‖ψ β.1‖ := by
                  refine Finset.sum_congr rfl fun β _ => norm_mul _ _
            _ ≤ ∑ β : BosonSector d_imp M K, ‖A α β‖ * ‖ψ‖ :=
                  Finset.sum_le_sum fun β _ =>
                    mul_le_mul_of_nonneg_left (hψ_le β) (norm_nonneg _)
            _ = (∑ β : BosonSector d_imp M K, ‖A α β‖) * ‖ψ‖ := (Finset.sum_mul _ _ _).symm
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        simpa [mul_pow] using hsq
      have hrhs_sq : (Real.sqrt C_sq * ‖ψ‖) ^ 2 = C_sq * ‖ψ‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC_nn]
      rw [← hrhs_sq] at hnorm_sq
      have habs := abs_le_of_sq_le_sq hnorm_sq (by positivity)
      exact (abs_le.mp habs).2)

lemma embedFockMatrix_apply {d_imp M K : ℕ}
    (A : Matrix (BosonSector d_imp M K) (BosonSector d_imp M K) ℂ)
    (ψ : BosonFock d_imp M) (α : BosonBasis d_imp M) :
    (embedFockMatrix A ψ) α =
      if h : totalBosons α < K then
        ∑ β : BosonSector d_imp M K, A ⟨α, h⟩ β * ψ β.1
      else 0 := rfl

lemma embedFockMatrix_proj {d_imp M K : ℕ}
    (A : Matrix (BosonSector d_imp M K) (BosonSector d_imp M K) ℂ) :
    fockCutoffProj d_imp M K * embedFockMatrix A * fockCutoffProj d_imp M K =
      embedFockMatrix A := by
  ext ψ α
  change (fockCutoffProj d_imp M K (embedFockMatrix A (fockCutoffProj d_imp M K ψ))) α =
    (embedFockMatrix A ψ) α
  simp only [fockCutoffProj, lpCutoffProj_apply, embedFockMatrix_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun β _ => ?_
    simp [β.2]
  · rfl

lemma embedFockMatrix_one (d_imp M K : ℕ) :
    embedFockMatrix (1 : Matrix (BosonSector d_imp M K) (BosonSector d_imp M K) ℂ) =
      fockCutoffProj d_imp M K := by
  ext ψ α
  simp only [embedFockMatrix_apply, fockCutoffProj, lpCutoffProj_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨α, h⟩ : BosonSector d_imp M K)]
    · simp [Matrix.one_apply_eq]
    · intro β _ hβ
      simp [Matrix.one_apply_ne (Ne.symm hβ)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rfl

lemma embedFockMatrix_mul {d_imp M K : ℕ}
    (A B : Matrix (BosonSector d_imp M K) (BosonSector d_imp M K) ℂ) :
    embedFockMatrix (A * B) = embedFockMatrix A * embedFockMatrix B := by
  ext ψ α
  change (embedFockMatrix (A * B) ψ) α = (embedFockMatrix A (embedFockMatrix B ψ)) α
  simp only [embedFockMatrix_apply]
  split_ifs with h
  · simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [γ.2, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  · rfl

/-! ### 1.3 Infinite-Dimensional Strongly Continuous Contraction Semigroup Construction -/

/-- A strongly continuous contraction semigroup (`C₀`-semigroup of contractions) on a complex
Banach space `X`. -/
structure IsStronglyContinuousContractionSemigroup
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : ℝ≥0 → (X →L[ℂ] X)) : Prop where
  zero : T 0 = 1
  comp : ∀ s t : ℝ≥0, T (s + t) = T s * T t
  contractive : ∀ t : ℝ≥0, ‖T t‖ ≤ 1
  strong_cont : ∀ x : X, Continuous (fun t : ℝ≥0 => T t x)

/-- Data for a sequence of `K`-truncated contractive bosonic evolutions `T_K(t)` on a complex
Banach space `X` (such as `BosonFock d_imp M` or `BosonLiouville d_imp M`) satisfying the
finite-`K` Duhamel truncation bound on a dense core `D` (the finite-boson-number states). -/
structure BosonTruncatedFamily
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] where
  D : Submodule ℂ X
  dense_D : Dense (D : Set X)
  T_K : ℕ → ℝ≥0 → (X →L[ℂ] X)
  contractive : ∀ (K : ℕ) (t : ℝ≥0), ‖T_K K t‖ ≤ 1
  zero_tendsto : ∀ x ∈ D, Tendsto (fun K : ℕ => T_K K 0 x) atTop (𝓝 x)
  semigroup_K : ∀ (K : ℕ) (s t : ℝ≥0), T_K K (s + t) = T_K K s * T_K K t
  strong_cont_K : ∀ (K : ℕ) (x : X), Continuous (fun t : ℝ≥0 => T_K K t x)
  duhamel_cauchy : ∀ x ∈ D, ∀ t_max : ℝ≥0,
    ∃ (C θ : ℝ), 0 ≤ C ∧ 0 < θ ∧
      ∀ t ≤ t_max, ∀ K K' : ℕ,
        ‖T_K K t x - T_K K' t x‖ ≤ C * Real.exp (-θ * ((min K K' : ℕ) : ℝ))

section SemigroupConstruction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma contractive_apply_le (F : BosonTruncatedFamily X) (K : ℕ) (t : ℝ≥0) (x : X) :
    ‖F.T_K K t x‖ ≤ ‖x‖ :=
  (F.T_K K t).le_opNorm x |>.trans (mul_le_of_le_one_left (norm_nonneg x) (F.contractive K t))

private lemma exp_neg_mul_nat_tendsto_zero {C θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun K : ℕ => C * Real.exp (-θ * (K : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun K : ℕ => -θ * (K : ℝ)) atTop atBot := by
    have hnat : Tendsto (fun K : ℕ => (K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun K : ℕ => θ * (K : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hθ hnat
    exact (tendsto_neg_atTop_atBot.comp hmul).congr fun K => by simp [neg_mul]
  have h2 : Tendsto (fun K : ℕ => Real.exp (-θ * (K : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  simpa using h2.const_mul C

/-- Exponential Duhamel Cauchy bound implies `CauchySeq` on `D`. -/
lemma boson_infdim_cauchy_on_core (F : BosonTruncatedFamily X) (t : ℝ≥0) {x : X} (hx : x ∈ F.D) :
    CauchySeq (fun K : ℕ => F.T_K K t x) := by
  obtain ⟨C, θ, hC, hθ, hbound⟩ := F.duhamel_cauchy x hx t
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have htend := (Metric.tendsto_atTop.mp (exp_neg_mul_nat_tendsto_zero (C := C) hθ)) ε hε
  obtain ⟨N, hN⟩ := htend
  refine ⟨N, fun K hK K' hK' => ?_⟩
  rw [dist_eq_norm]
  have hle := hbound t le_rfl K K'
  have hmin : N ≤ min K K' := le_min hK hK'
  have hlt := hN (min K K') hmin
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (le_of_lt (Real.exp_pos _)))] at hlt
  exact lt_of_le_of_lt hle hlt

/-- Uniform contractivity + density extends the Cauchy property from `F.D` to EVERY `x : X`. -/
theorem boson_infdim_cauchy_on_all (F : BosonTruncatedFamily X) (t : ℝ≥0) (x : X) :
    CauchySeq (fun K : ℕ => F.T_K K t x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := F.dense_D.exists_dist_lt x (show (0 : ℝ) < ε / 3 by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (boson_infdim_cauchy_on_core F t hy) (ε / 3) (by positivity)
  refine ⟨N, fun K hK K' hK' => ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  have hy_diff := hN K hK K' hK'
  rw [dist_eq_norm] at hy_diff
  have hsplit : F.T_K K t x - F.T_K K' t x =
      F.T_K K t (x - y) + (F.T_K K t y - F.T_K K' t y) - F.T_K K' t (x - y) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  have h1 : ‖F.T_K K t (x - y)‖ < ε / 3 :=
    (contractive_apply_le F K t (x - y)).trans_lt hxy
  have h2 : ‖F.T_K K' t (x - y)‖ < ε / 3 :=
    (contractive_apply_le F K' t (x - y)).trans_lt hxy
  have htri : ‖F.T_K K t (x - y) + (F.T_K K t y - F.T_K K' t y) - F.T_K K' t (x - y)‖ ≤
      ‖F.T_K K t (x - y)‖ + ‖F.T_K K t y - F.T_K K' t y‖ + ‖F.T_K K' t (x - y)‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  linarith

private noncomputable def bosonLimFun (F : BosonTruncatedFamily X) (t : ℝ≥0) (x : X) : X :=
  (cauchySeq_tendsto_of_complete (boson_infdim_cauchy_on_all F t x)).choose

private lemma bosonLimFun_tendsto (F : BosonTruncatedFamily X) (t : ℝ≥0) (x : X) :
    Tendsto (fun K : ℕ => F.T_K K t x) atTop (𝓝 (bosonLimFun F t x)) :=
  (cauchySeq_tendsto_of_complete (boson_infdim_cauchy_on_all F t x)).choose_spec

/-- The unique infinite-dimensional strongly continuous contraction semigroup
`T : ℝ≥0 → (X →L[ℂ] X)` obtained as the strong limit of the `K`-truncated evolutions `F.T_K`. -/
noncomputable def bosonInfDimSemigroup (F : BosonTruncatedFamily X) (t : ℝ≥0) : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := bosonLimFun F t
      map_add' := fun x y => by
        refine tendsto_nhds_unique (bosonLimFun_tendsto F t (x + y)) ?_
        have h := (bosonLimFun_tendsto F t x).add (bosonLimFun_tendsto F t y)
        exact h.congr fun K => (map_add (F.T_K K t) x y).symm
      map_smul' := fun c x => by
        refine tendsto_nhds_unique (bosonLimFun_tendsto F t (c • x)) ?_
        have h := (bosonLimFun_tendsto F t x).const_smul c
        exact h.congr fun K => (map_smul (F.T_K K t) c x).symm }
    1
    (fun x => by
      rw [one_mul]
      exact le_of_tendsto (bosonLimFun_tendsto F t x).norm
        (.of_forall fun K => contractive_apply_le F K t x))

/-- Strong convergence `T_K(t) x → T(t) x` for EVERY `t : ℝ≥0` and EVERY `x : X`. -/
theorem boson_infdim_semigroup_tendsto (F : BosonTruncatedFamily X) (t : ℝ≥0) (x : X) :
    Tendsto (fun K : ℕ => F.T_K K t x) atTop (𝓝 (bosonInfDimSemigroup F t x)) :=
  bosonLimFun_tendsto F t x

/-- Contractivity of the infinite-dimensional semigroup: `‖T(t)‖ ≤ 1` for all `t ≥ 0`. -/
theorem boson_infdim_semigroup_contractive (F : BosonTruncatedFamily X) (t : ℝ≥0) :
    ‖bosonInfDimSemigroup F t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact le_of_tendsto (boson_infdim_semigroup_tendsto F t x).norm
      (.of_forall fun K => contractive_apply_le F K t x)

/-- **Identity law:** `T(0) = 1` on the entire infinite-dimensional space `X`. -/
theorem boson_infdim_semigroup_zero (F : BosonTruncatedFamily X) :
    bosonInfDimSemigroup F 0 = 1 := by
  refine ContinuousLinearMap.ext_on (s := (F.D : Set X))
    (by rw [Submodule.span_eq]; exact F.dense_D) fun x hx => ?_
  exact tendsto_nhds_unique (boson_infdim_semigroup_tendsto F 0 x) (F.zero_tendsto x hx)

/-- **Semigroup composition law:** `T(s + t) = T(s) ∘ T(t)` for all `s, t ≥ 0` on the entire
infinite-dimensional space `X`. -/
theorem boson_infdim_semigroup_comp (F : BosonTruncatedFamily X) (s t : ℝ≥0) :
    bosonInfDimSemigroup F (s + t) =
      bosonInfDimSemigroup F s * bosonInfDimSemigroup F t := by
  ext x
  change bosonInfDimSemigroup F (s + t) x =
    bosonInfDimSemigroup F s (bosonInfDimSemigroup F t x)
  refine tendsto_nhds_unique (boson_infdim_semigroup_tendsto F (s + t) x) ?_
  have h1 : Tendsto (fun K : ℕ => F.T_K K s (bosonInfDimSemigroup F t x)) atTop
      (𝓝 (bosonInfDimSemigroup F s (bosonInfDimSemigroup F t x))) :=
    boson_infdim_semigroup_tendsto F s (bosonInfDimSemigroup F t x)
  have h2 : Tendsto (fun K : ℕ => F.T_K K s (F.T_K K t x - bosonInfDimSemigroup F t x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun K => contractive_apply_le F K s _) ?_
    have hsub := ((boson_infdim_semigroup_tendsto F t x).sub_const
      (bosonInfDimSemigroup F t x)).norm
    rwa [sub_self, norm_zero] at hsub
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr fun K => ?_
  have hcomp := congrArg (fun op : X →L[ℂ] X => op x) (F.semigroup_K K s t)
  change F.T_K K (s + t) x = F.T_K K s (F.T_K K t x) at hcomp
  rw [map_sub, sub_add_cancel, ← hcomp]

/-- Direct exponential truncation bound against the true infinite-dimensional semigroup `T(t)`:
for any state `ρ : X` (in `F.D` or any finite-exponential-moment state) satisfying the finite-`K`
Duhamel Cauchy bound `‖T_K(t) ρ - T_{K'}(t) ρ‖ ≤ C e^{-θ min(K, K')}`, we have
`‖T(t) ρ - T_K(t) ρ‖ ≤ C e^{-θ K}` for all `K`, and for every `δ > 0`,
`‖T(t) ρ - T_K(t) ρ‖ ≤ δ` for all `K ≥ K_*(δ) := ⌈(1 / θ) log((C + 1) / δ)⌉₊`. -/
theorem boson_infdim_truncation_bound (F : BosonTruncatedFamily X)
    (t : ℝ≥0) (ρ : X) (C θ : ℝ) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hcauchy : ∀ K K' : ℕ, ‖F.T_K K t ρ - F.T_K K' t ρ‖ ≤ C * Real.exp (-θ * ((min K K' : ℕ) : ℝ))) :
    (∀ K : ℕ, ‖bosonInfDimSemigroup F t ρ - F.T_K K t ρ‖ ≤ C * Real.exp (-θ * (K : ℝ))) ∧
      ∀ δ : ℝ, 0 < δ →
        let K_star : ℕ := ⌈(1 / θ) * Real.log ((C + 1) / δ)⌉₊
        ∀ K : ℕ, K_star ≤ K → ‖bosonInfDimSemigroup F t ρ - F.T_K K t ρ‖ ≤ δ := by
  have hexp_bound : ∀ K : ℕ,
      ‖bosonInfDimSemigroup F t ρ - F.T_K K t ρ‖ ≤ C * Real.exp (-θ * (K : ℝ)) := by
    intro K
    have htend : Tendsto (fun K' : ℕ => ‖F.T_K K' t ρ - F.T_K K t ρ‖) atTop
        (𝓝 ‖bosonInfDimSemigroup F t ρ - F.T_K K t ρ‖) :=
      ((boson_infdim_semigroup_tendsto F t ρ).sub_const (F.T_K K t ρ)).norm
    refine le_of_tendsto htend ?_
    rw [Filter.eventually_atTop]
    refine ⟨K, fun K' hK' => ?_⟩
    have h := hcauchy K' K
    rw [min_eq_right hK'] at h
    exact h
  refine ⟨hexp_bound, fun δ hδ => ?_⟩
  intro K_star K hK
  refine (hexp_bound K).trans ?_
  by_cases hCδ : C + 1 ≤ δ
  · have hle1 : Real.exp (-θ * (K : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    have h1 : C * Real.exp (-θ * (K : ℝ)) ≤ C * 1 := mul_le_mul_of_nonneg_left hle1 hC
    linarith
  · push Not at hCδ
    have harg_gt1 : 1 < (C + 1) / δ := (one_lt_div hδ).mpr hCδ
    have hK_ge : (1 / θ) * Real.log ((C + 1) / δ) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hK)
    have hθK : Real.log ((C + 1) / δ) ≤ θ * (K : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hK_ge (le_of_lt hθ)
      have hsimp : θ * ((1 / θ) * Real.log ((C + 1) / δ)) = Real.log ((C + 1) / δ) := by
        field_simp [ne_of_gt hθ]
      linarith
    have hexp_le : Real.exp (-θ * (K : ℝ)) ≤ δ / (C + 1) := by
      calc Real.exp (-θ * (K : ℝ))
          ≤ Real.exp (-Real.log ((C + 1) / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = ((C + 1) / δ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (C + 1) := inv_div _ _
    have hC1_pos : 0 < C + 1 := by linarith
    have hmul : C * Real.exp (-θ * (K : ℝ)) ≤ C * (δ / (C + 1)) :=
      mul_le_mul_of_nonneg_left hexp_le hC
    have hfrac : C * (δ / (C + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ hC1_pos]
      nlinarith
    exact hmul.trans hfrac

/-- **Strong continuity:** `t ↦ T(t) x` is continuous on `ℝ≥0` for EVERY `x : X` in the
infinite-dimensional bosonic space. -/
theorem boson_infdim_semigroup_continuous (F : BosonTruncatedFamily X) (x : X) :
    Continuous (fun t : ℝ≥0 => bosonInfDimSemigroup F t x) := by
  have hcont_core : ∀ y ∈ F.D, Continuous (fun t : ℝ≥0 => bosonInfDimSemigroup F t y) := by
    intro y hy
    rw [continuous_iff_continuousAt]
    intro t₀
    set t_max : ℝ≥0 := t₀ + 1
    obtain ⟨C, θ, hC, hθ, hbound⟩ := F.duhamel_cauchy y hy t_max
    have hunif : TendstoUniformlyOn (fun K : ℕ => fun t : ℝ≥0 => F.T_K K t y)
        (fun t : ℝ≥0 => bosonInfDimSemigroup F t y) atTop (Set.Icc 0 t_max) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have htend := (Metric.tendsto_atTop.mp (exp_neg_mul_nat_tendsto_zero (C := C) hθ)) ε hε
      obtain ⟨N, hN⟩ := htend
      rw [Filter.eventually_atTop]
      refine ⟨N, fun K hK t ht => ?_⟩
      rw [dist_eq_norm]
      have htrunc := (boson_infdim_truncation_bound F t y C θ hC hθ (hbound t ht.2)).1 K
      have hlt := hN K hK
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (le_of_lt (Real.exp_pos _)))] at hlt
      exact lt_of_le_of_lt htrunc hlt
    have hcontOn : ContinuousOn (fun t : ℝ≥0 => bosonInfDimSemigroup F t y) (Set.Icc 0 t_max) :=
      hunif.continuousOn (.of_forall fun K => (F.strong_cont_K K y).continuousOn)
    have hmem : Set.Icc (0 : ℝ≥0) t_max ∈ 𝓝 t₀ := by
      refine Filter.mem_of_superset (isOpen_Iio.mem_nhds (show t₀ < t_max by simp [t_max])) ?_
      intro t ht
      exact ⟨bot_le, le_of_lt ht⟩
    exact hcontOn.continuousAt hmem
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨y, hy, hxy⟩ := F.dense_D.exists_dist_lt x (show (0 : ℝ) < ε / 3 by positivity)
  obtain ⟨δ, hδ, hty⟩ := Metric.continuous_iff.mp (hcont_core y hy) t₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have h1 := hty t ht
  rw [dist_eq_norm] at hxy h1 ⊢
  have hsplit : bosonInfDimSemigroup F t x - bosonInfDimSemigroup F t₀ x =
      bosonInfDimSemigroup F t (x - y) +
        (bosonInfDimSemigroup F t y - bosonInfDimSemigroup F t₀ y) -
        bosonInfDimSemigroup F t₀ (x - y) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  have hT_le : ∀ s : ℝ≥0, ‖bosonInfDimSemigroup F s (x - y)‖ ≤ ‖x - y‖ := fun s =>
    (bosonInfDimSemigroup F s).le_opNorm (x - y) |>.trans
      (mul_le_of_le_one_left (norm_nonneg _) (boson_infdim_semigroup_contractive F s))
  have htri :
      ‖bosonInfDimSemigroup F t (x - y) +
          (bosonInfDimSemigroup F t y - bosonInfDimSemigroup F t₀ y) -
          bosonInfDimSemigroup F t₀ (x - y)‖ ≤
        ‖bosonInfDimSemigroup F t (x - y)‖ +
          ‖bosonInfDimSemigroup F t y - bosonInfDimSemigroup F t₀ y‖ +
          ‖bosonInfDimSemigroup F t₀ (x - y)‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  linarith [hT_le t, hT_le t₀]

/-- **Infinite-dimensional bosonic semigroup existence and uniqueness theorem:**
Every `K`-truncated contractive bosonic evolution family `F : BosonTruncatedFamily X`
converges strongly on the entire infinite-dimensional Banach space `X` to a **unique** strongly
continuous contraction semigroup `T : ℝ≥0 → (X →L[ℂ] X)`. -/
theorem boson_infdim_semigroup_exists (F : BosonTruncatedFamily X) :
    ∃! T : ℝ≥0 → (X →L[ℂ] X),
      IsStronglyContinuousContractionSemigroup T ∧
        ∀ (t : ℝ≥0) (x : X), Tendsto (fun K : ℕ => F.T_K K t x) atTop (𝓝 (T t x)) := by
  refine ⟨bosonInfDimSemigroup F,
    ⟨⟨boson_infdim_semigroup_zero F,
      boson_infdim_semigroup_comp F,
      boson_infdim_semigroup_contractive F,
      boson_infdim_semigroup_continuous F⟩,
     boson_infdim_semigroup_tendsto F⟩,
    ?_⟩
  intro T ⟨_, hT_lim⟩
  funext t
  ext x
  exact tendsto_nhds_unique (hT_lim t x) (boson_infdim_semigroup_tendsto F t x)

/-- Uniqueness from the dense core alone: any bounded operator family agreeing with the strong
limit of `F.T_K` on `F.D` equals `bosonInfDimSemigroup F` on all of `X`. -/
theorem boson_infdim_semigroup_unique_on_dense (F : BosonTruncatedFamily X)
    (T : ℝ≥0 → (X →L[ℂ] X))
    (hT_core : ∀ (t : ℝ≥0), ∀ x ∈ F.D, Tendsto (fun K : ℕ => F.T_K K t x) atTop (𝓝 (T t x))) :
    T = bosonInfDimSemigroup F := by
  funext t
  refine ContinuousLinearMap.ext_on (s := (F.D : Set X))
    (by rw [Submodule.span_eq]; exact F.dense_D) fun x hx => ?_
  exact tendsto_nhds_unique (hT_core t x hx) (boson_infdim_semigroup_tendsto F t x)

/-- Preservation of uniform exponential boson-number moments in the infinite-dimensional limit
(connecting `bosonicExpWeight` and `boson_lindblad_exp_moment_gronwall` directly to the true
infinite-dimensional Fock semigroup): if every finite-`K` truncation satisfies the uniform
exponential-moment bound `∑_{α ∈ s} f_a(totalBosons α) ‖(T_K(t) ψ) α‖² ≤ B`, then the true
infinite-dimensional semigroup state `T(t) ψ` has summable exponential moment bounded by `B`. -/
theorem boson_infdim_exp_moment_preserved {d_imp M : ℕ}
    (F : BosonTruncatedFamily (BosonFock d_imp M))
    (t : ℝ≥0) (ψ : BosonFock d_imp M) (a B : ℝ)
    (hB : ∀ (K : ℕ) (s : Finset (BosonBasis d_imp M)),
      ∑ α ∈ s, bosonicExpWeight a (totalBosons α) * ‖(F.T_K K t ψ) α‖ ^ 2 ≤ B) :
    Summable (fun α : BosonBasis d_imp M =>
        bosonicExpWeight a (totalBosons α) * ‖(bosonInfDimSemigroup F t ψ) α‖ ^ 2) ∧
      (∑' α : BosonBasis d_imp M,
        bosonicExpWeight a (totalBosons α) * ‖(bosonInfDimSemigroup F t ψ) α‖ ^ 2) ≤ B := by
  have hfin : ∀ s : Finset (BosonBasis d_imp M),
      ∑ α ∈ s, bosonicExpWeight a (totalBosons α) * ‖(bosonInfDimSemigroup F t ψ) α‖ ^ 2 ≤ B := by
    intro s
    have hcoord : ∀ α : BosonBasis d_imp M,
        Tendsto (fun K : ℕ => ‖(F.T_K K t ψ) α‖ ^ 2) atTop
          (𝓝 (‖(bosonInfDimSemigroup F t ψ) α‖ ^ 2)) := by
      intro α
      have hconv : Tendsto (fun K : ℕ => (F.T_K K t ψ) α) atTop
          (𝓝 ((bosonInfDimSemigroup F t ψ) α)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (boson_infdim_semigroup_tendsto F t ψ) ε hε
        refine ⟨N, fun K hK => ?_⟩
        rw [dist_eq_norm]
        have hle := lp.norm_apply_le_norm (by simp) (F.T_K K t ψ - bosonInfDimSemigroup F t ψ) α
        have hdiff := hN K hK
        rw [dist_eq_norm] at hdiff
        exact lt_of_le_of_lt hle hdiff
      exact (hconv.norm).pow 2
    have hsum_tend :
        Tendsto (fun K : ℕ =>
            ∑ α ∈ s, bosonicExpWeight a (totalBosons α) * ‖(F.T_K K t ψ) α‖ ^ 2) atTop
          (𝓝 (∑ α ∈ s, bosonicExpWeight a (totalBosons α) *
            ‖(bosonInfDimSemigroup F t ψ) α‖ ^ 2)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert α t' hα ih =>
          simp only [Finset.sum_insert hα]
          exact ((hcoord α).const_mul _).add ih
    exact le_of_tendsto hsum_tend (.of_forall fun K => hB K s)
  have hnn : ∀ α : BosonBasis d_imp M,
      0 ≤ bosonicExpWeight a (totalBosons α) * ‖(bosonInfDimSemigroup F t ψ) α‖ ^ 2 := fun α =>
    mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
  have hsum : Summable (fun α : BosonBasis d_imp M =>
      bosonicExpWeight a (totalBosons α) * ‖(bosonInfDimSemigroup F t ψ) α‖ ^ 2) :=
    summable_of_sum_le hnn hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end SemigroupConstruction

/-! ### 1.4 Concrete Witness: Infinite-Dimensional Damped Harmonic Oscillator / Pseudomode Semigroup -/

/-- Exact damped harmonic oscillator / pseudomode phase-and-decay factor
`exp(-t * ∑ m, (γ_m + i ω_m) n_m)` for a Fock basis state `α`. -/
noncomputable def dampedHarmonicFactor {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (t : ℝ≥0) (α : BosonBasis d_imp M) : ℂ :=
  Complex.exp (-((t : ℝ) : ℂ) * ∑ m : Fin M, ((γ m : ℂ) + Complex.I * (ω m : ℂ)) * (α.2 m : ℂ))

private lemma norm_dampedHarmonicFactor_le_one {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (hγ : ∀ m : Fin M, 0 < γ m) (t : ℝ≥0) (α : BosonBasis d_imp M) :
    ‖dampedHarmonicFactor ω γ t α‖ ≤ 1 := by
  unfold dampedHarmonicFactor
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (-((t : ℝ) : ℂ) *
      ∑ m : Fin M, ((γ m : ℂ) + Complex.I * (ω m : ℂ)) * (α.2 m : ℂ)).re =
      -(t : ℝ) * ∑ m : Fin M, γ m * (α.2 m : ℝ) := by
    simp [Complex.mul_re, Complex.re_sum]
  rw [hre]
  have hsum_nn : 0 ≤ ∑ m : Fin M, γ m * (α.2 m : ℝ) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (le_of_lt (hγ m)) (Nat.cast_nonneg _)
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := t.2
  nlinarith

private lemma dampedHarmonicFactor_zero {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (α : BosonBasis d_imp M) :
    dampedHarmonicFactor ω γ 0 α = 1 := by
  simp [dampedHarmonicFactor]

private lemma dampedHarmonicFactor_add {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (s t : ℝ≥0) (α : BosonBasis d_imp M) :
    dampedHarmonicFactor ω γ (s + t) α =
      dampedHarmonicFactor ω γ s α * dampedHarmonicFactor ω γ t α := by
  unfold dampedHarmonicFactor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `K`-truncated damped harmonic oscillator / pseudomode evolution on `BosonFock d_imp M`,
obtained directly by embedding the finite-`K` diagonal matrix via `embedFockMatrix`. -/
noncomputable def dampedHarmonicTruncOp {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (K : ℕ) (t : ℝ≥0) :
    BosonFock d_imp M →L[ℂ] BosonFock d_imp M :=
  embedFockMatrix (Matrix.diagonal fun α : BosonSector d_imp M K =>
    dampedHarmonicFactor ω γ t α.1)

lemma dampedHarmonicTruncOp_apply {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (K : ℕ) (t : ℝ≥0) (ψ : BosonFock d_imp M) (α : BosonBasis d_imp M) :
    (dampedHarmonicTruncOp ω γ K t ψ) α =
      if totalBosons α < K then dampedHarmonicFactor ω γ t α * ψ α else 0 := by
  unfold dampedHarmonicTruncOp
  rw [embedFockMatrix_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨α, h⟩ : BosonSector d_imp M K)]
    · simp [Matrix.diagonal_apply_eq]
    · intro β _ hβ
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hβ)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rfl

private lemma dampedHarmonicTruncOp_contractive {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (hγ : ∀ m : Fin M, 0 < γ m) (K : ℕ) (t : ℝ≥0) :
    ‖dampedHarmonicTruncOp (d_imp := d_imp) ω γ K t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
  rw [one_mul, lp.norm_eq_tsum_rpow ennreal_two_toReal_pos,
    lp.norm_eq_tsum_rpow ennreal_two_toReal_pos]
  apply Real.rpow_le_rpow
  · exact tsum_nonneg fun α => Real.rpow_nonneg (norm_nonneg _) _
  · have hsum_lhs : Summable (fun α : BosonBasis d_imp M =>
        ‖(dampedHarmonicTruncOp ω γ K t ψ) α‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff ennreal_two_toReal_pos).mp (dampedHarmonicTruncOp ω γ K t ψ).2
    have hsum_rhs : Summable (fun α : BosonBasis d_imp M =>
        ‖ψ α‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff ennreal_two_toReal_pos).mp ψ.2
    refine hsum_lhs.tsum_le_tsum (fun α => ?_) hsum_rhs
    rw [dampedHarmonicTruncOp_apply]
    split_ifs
    · apply Real.rpow_le_rpow (norm_nonneg _) _ (le_of_lt ennreal_two_toReal_pos)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_dampedHarmonicFactor_le_one ω γ hγ t α)
    · rw [norm_zero, Real.zero_rpow (ne_of_gt ennreal_two_toReal_pos)]
      exact Real.rpow_nonneg (norm_nonneg _) _
  · positivity

private lemma dampedHarmonicTruncOp_semigroup {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (K : ℕ) (s t : ℝ≥0) :
    dampedHarmonicTruncOp (d_imp := d_imp) ω γ K (s + t) =
      dampedHarmonicTruncOp ω γ K s * dampedHarmonicTruncOp ω γ K t := by
  unfold dampedHarmonicTruncOp
  rw [← embedFockMatrix_mul, Matrix.diagonal_mul_diagonal]
  congr 2; ext α
  exact dampedHarmonicFactor_add ω γ s t α.1

private lemma dampedHarmonicTruncOp_zero {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (K : ℕ) :
    dampedHarmonicTruncOp (d_imp := d_imp) ω γ K 0 = fockCutoffProj d_imp M K := by
  unfold dampedHarmonicTruncOp
  have h1 : (Matrix.diagonal fun α : BosonSector d_imp M K =>
      dampedHarmonicFactor ω γ 0 α.1) = 1 := by
    ext α β
    by_cases h : α = β
    · subst h; simp [dampedHarmonicFactor_zero]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [h1, embedFockMatrix_one]

private lemma dampedHarmonicTruncOp_continuous {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (K : ℕ) (ψ : BosonFock d_imp M) :
    Continuous (fun t : ℝ≥0 => dampedHarmonicTruncOp ω γ K t ψ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set f : ℝ≥0 → ℝ := fun t =>
    ∑ α : BosonSector d_imp M K,
      ‖dampedHarmonicFactor ω γ t α.1 * ψ α.1 - dampedHarmonicFactor ω γ t₀ α.1 * ψ α.1‖ ^ 2
  have hf_eq : ∀ t : ℝ≥0,
      ‖dampedHarmonicTruncOp ω γ K t ψ - dampedHarmonicTruncOp ω γ K t₀ ψ‖ ^ 2 = f t := by
    intro t
    have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
    have hpow := lp.norm_rpow_eq_tsum ennreal_two_toReal_pos
      (dampedHarmonicTruncOp ω γ K t ψ - dampedHarmonicTruncOp ω γ K t₀ ψ)
    rw [h2, Real.rpow_two] at hpow
    rw [hpow]
    simp only [Real.rpow_two]
    let s : Finset (BosonBasis d_imp M) :=
      (Finset.univ : Finset (BosonSector d_imp M K)).image Subtype.val
    rw [tsum_eq_sum (s := s) (fun α hα => by
      have hnot : ¬ totalBosons α < K := fun hlt =>
        hα (Finset.mem_image.mpr ⟨⟨α, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [dampedHarmonicTruncOp_apply, hnot])]
    rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [dampedHarmonicTruncOp_apply, α.2]
  have hf_cont : Continuous f := by
    have hterm : ∀ α : BosonSector d_imp M K,
        Continuous (fun t : ℝ≥0 =>
          ‖dampedHarmonicFactor ω γ t α.1 * ψ α.1 - dampedHarmonicFactor ω γ t₀ α.1 * ψ α.1‖ ^ 2) := by
      intro α
      have hfac : Continuous (fun t : ℝ≥0 => dampedHarmonicFactor ω γ t α.1) := by
        unfold dampedHarmonicFactor
        fun_prop
      exact (((hfac.mul continuous_const).sub continuous_const).norm).pow 2
    change Continuous (fun t : ℝ≥0 => ∑ α ∈ (Finset.univ : Finset (BosonSector d_imp M K)),
      ‖dampedHarmonicFactor ω γ t α.1 * ψ α.1 - dampedHarmonicFactor ω γ t₀ α.1 * ψ α.1‖ ^ 2)
    induction (Finset.univ : Finset (BosonSector d_imp M K)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert α s' hα ih =>
        have heq : (fun t : ℝ≥0 => ∑ β ∈ insert α s',
            ‖dampedHarmonicFactor ω γ t β.1 * ψ β.1 - dampedHarmonicFactor ω γ t₀ β.1 * ψ β.1‖ ^ 2) =
          fun t : ℝ≥0 =>
            ‖dampedHarmonicFactor ω γ t α.1 * ψ α.1 - dampedHarmonicFactor ω γ t₀ α.1 * ψ α.1‖ ^ 2 +
            ∑ β ∈ s',
              ‖dampedHarmonicFactor ω γ t β.1 * ψ β.1 - dampedHarmonicFactor ω γ t₀ β.1 * ψ β.1‖ ^ 2 := by
          ext t; exact Finset.sum_insert hα
        rw [heq]
        exact (hterm α).add ih
  have hf_zero : f t₀ = 0 := by simp [f]
  have hsqrt : Tendsto (fun t : ℝ≥0 => Real.sqrt (f t)) (𝓝 t₀) (𝓝 (Real.sqrt (f t₀))) :=
    (Real.continuous_sqrt.comp hf_cont).continuousAt
  rw [hf_zero, Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun t => ?_
  rw [← hf_eq t, Real.sqrt_sq (norm_nonneg _)]

/-- Complete `BosonTruncatedFamily` instance for the `M`-mode damped harmonic oscillator /
pseudomode system on the infinite-dimensional Fock Hilbert space `BosonFock d_imp M`. -/
noncomputable def dampedHarmonicFamily (d_imp M : ℕ)
    (ω γ : Fin M → ℝ) (hγ : ∀ m : Fin M, 0 < γ m) :
    BosonTruncatedFamily (BosonFock d_imp M) where
  D := FiniteBosonFockSubspace d_imp M
  dense_D := dense_finiteBosonFock d_imp M
  T_K := dampedHarmonicTruncOp ω γ
  contractive := dampedHarmonicTruncOp_contractive ω γ hγ
  zero_tendsto := fun ψ _ => by
    simp only [dampedHarmonicTruncOp_zero]
    exact fockCutoffProj_tendsto_id d_imp M ψ
  semigroup_K := dampedHarmonicTruncOp_semigroup ω γ
  strong_cont_K := dampedHarmonicTruncOp_continuous ω γ
  duhamel_cauchy := fun ψ hψ _ => by
    obtain ⟨K₀, hK₀⟩ := hψ
    refine ⟨2 * Real.exp (K₀ : ℝ) * ‖ψ‖, 1, by positivity, zero_lt_one, fun t _ K K' => ?_⟩
    by_cases hle : K₀ ≤ min K K'
    · have hzero : dampedHarmonicTruncOp ω γ K t ψ - dampedHarmonicTruncOp ω γ K' t ψ = 0 := by
        apply lp.ext; ext α
        simp only [FunLike.coe_sub, Pi.sub_apply, dampedHarmonicTruncOp_apply, FunLike.coe_zero,
          Pi.zero_apply]
        by_cases hα : totalBosons α < K₀
        · have h1 : totalBosons α < K := lt_of_lt_of_le hα (le_trans hle (min_le_left _ _))
          have h2 : totalBosons α < K' := lt_of_lt_of_le hα (le_trans hle (min_le_right _ _))
          simp [h1, h2]
        · have hψ0 : ψ α = 0 := by
            have h := congrArg (fun z : BosonFock d_imp M => z α) hK₀
            simp only [lpCutoffProj_apply, hα, ↓reduceIte] at h
            exact h.symm
          simp [hψ0]
      rw [hzero, norm_zero]
      positivity
    · push Not at hle
      have h1 : ‖dampedHarmonicTruncOp ω γ K t ψ‖ ≤ ‖ψ‖ :=
        (dampedHarmonicTruncOp ω γ K t).le_opNorm ψ |>.trans
          (mul_le_of_le_one_left (norm_nonneg ψ) (dampedHarmonicTruncOp_contractive ω γ hγ K t))
      have h2 : ‖dampedHarmonicTruncOp ω γ K' t ψ‖ ≤ ‖ψ‖ :=
        (dampedHarmonicTruncOp ω γ K' t).le_opNorm ψ |>.trans
          (mul_le_of_le_one_left (norm_nonneg ψ) (dampedHarmonicTruncOp_contractive ω γ hγ K' t))
      have htri : ‖dampedHarmonicTruncOp ω γ K t ψ - dampedHarmonicTruncOp ω γ K' t ψ‖ ≤ 2 * ‖ψ‖ := by
        linarith [norm_sub_le (dampedHarmonicTruncOp ω γ K t ψ) (dampedHarmonicTruncOp ω γ K' t ψ)]
      have hexp : (1 : ℝ) ≤ Real.exp (K₀ : ℝ) * Real.exp (-(1 : ℝ) * ((min K K' : ℕ) : ℝ)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        have hlt : ((min K K' : ℕ) : ℝ) < (K₀ : ℝ) := Nat.cast_lt.mpr hle
        linarith
      calc ‖dampedHarmonicTruncOp ω γ K t ψ - dampedHarmonicTruncOp ω γ K' t ψ‖
          ≤ 2 * ‖ψ‖ := htri
        _ = 2 * ‖ψ‖ * 1 := (mul_one _).symm
        _ ≤ 2 * ‖ψ‖ * (Real.exp (K₀ : ℝ) * Real.exp (-(1 : ℝ) * ((min K K' : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 2 * Real.exp (K₀ : ℝ) * ‖ψ‖ * Real.exp (-(1 : ℝ) * ((min K K' : ℕ) : ℝ)) := by ring

private lemma dampedHarmonicExact_memℓp {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (hγ : ∀ m : Fin M, 0 < γ m) (t : ℝ≥0) (ψ : BosonFock d_imp M) :
    Memℓp (fun α : BosonBasis d_imp M => dampedHarmonicFactor ω γ t α * ψ α) 2 := by
  rw [memℓp_gen_iff ennreal_two_toReal_pos]
  have hψ : Summable (fun α : BosonBasis d_imp M => ‖ψ α‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff ennreal_two_toReal_pos).mp ψ.2
  refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun α => ?_) hψ
  apply Real.rpow_le_rpow (norm_nonneg _) _ (le_of_lt ennreal_two_toReal_pos)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_dampedHarmonicFactor_le_one ω γ hγ t α)

/-- Exact infinite-dimensional damped harmonic oscillator / pseudomode contraction semigroup
on `BosonFock d_imp M`. -/
noncomputable def dampedHarmonicExact {d_imp M : ℕ}
    (ω γ : Fin M → ℝ) (hγ : ∀ m : Fin M, 0 < γ m) (t : ℝ≥0) :
    BosonFock d_imp M →L[ℂ] BosonFock d_imp M :=
  LinearMap.mkContinuous
    { toFun := fun ψ =>
        ⟨fun α => dampedHarmonicFactor ω γ t α * ψ α, dampedHarmonicExact_memℓp ω γ hγ t ψ⟩
      map_add' := fun ψ φ => by
        apply lp.ext; ext α
        change dampedHarmonicFactor ω γ t α * (ψ + φ) α =
          dampedHarmonicFactor ω γ t α * ψ α + dampedHarmonicFactor ω γ t α * φ α
        simp only [FunLike.coe_add, Pi.add_apply, mul_add]
      map_smul' := fun c ψ => by
        apply lp.ext; ext α
        change dampedHarmonicFactor ω γ t α * (c • ψ) α =
          c * (dampedHarmonicFactor ω γ t α * ψ α)
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    1
    (fun ψ => by
      rw [one_mul, lp.norm_eq_tsum_rpow ennreal_two_toReal_pos,
        lp.norm_eq_tsum_rpow ennreal_two_toReal_pos]
      apply Real.rpow_le_rpow
      · exact tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      · have hl : Summable (fun α : BosonBasis d_imp M =>
            ‖dampedHarmonicFactor ω γ t α * ψ α‖ ^ (2 : ENNReal).toReal) :=
          (memℓp_gen_iff ennreal_two_toReal_pos).mp (dampedHarmonicExact_memℓp ω γ hγ t ψ)
        have hr : Summable (fun α : BosonBasis d_imp M => ‖ψ α‖ ^ (2 : ENNReal).toReal) :=
          (memℓp_gen_iff ennreal_two_toReal_pos).mp ψ.2
        refine hl.tsum_le_tsum (fun α => ?_) hr
        change ‖dampedHarmonicFactor ω γ t α * ψ α‖ ^ (2 : ENNReal).toReal ≤
          ‖ψ α‖ ^ (2 : ENNReal).toReal
        apply Real.rpow_le_rpow (norm_nonneg _) _ (le_of_lt ennreal_two_toReal_pos)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_dampedHarmonicFactor_le_one ω γ hγ t α)
      · positivity)

lemma dampedHarmonicExact_eq_semigroup (d_imp M : ℕ)
    (ω γ : Fin M → ℝ) (hγ : ∀ m : Fin M, 0 < γ m) :
    bosonInfDimSemigroup (dampedHarmonicFamily d_imp M ω γ hγ) =
      dampedHarmonicExact ω γ hγ := by
  symm
  refine boson_infdim_semigroup_unique_on_dense (dampedHarmonicFamily d_imp M ω γ hγ)
    (dampedHarmonicExact ω γ hγ) fun t ψ hψ => ?_
  obtain ⟨K₀, hK₀⟩ := hψ
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨K₀, fun K hK => ?_⟩
  apply lp.ext; ext α
  change (dampedHarmonicExact ω γ hγ t ψ) α = (dampedHarmonicTruncOp ω γ K t ψ) α
  rw [dampedHarmonicTruncOp_apply]
  change dampedHarmonicFactor ω γ t α * ψ α = _
  split_ifs with hα
  · rfl
  · have hnot : ¬ totalBosons α < K₀ := fun hc => hα (lt_of_lt_of_le hc hK)
    have hψ0 : ψ α = 0 := by
      have h := congrArg (fun z : BosonFock d_imp M => z α) hK₀
      simp only [lpCutoffProj_apply, hnot, ↓reduceIte] at h
      exact h.symm
    simp [hψ0]

private def bosonBasis11EquivNat : BosonBasis 1 1 ≃ ℕ where
  toFun := fun α => α.2 ⟨0, by omega⟩
  invFun := fun n => (⟨0, by omega⟩, fun _ => n)
  left_inv := fun ⟨i, f⟩ => by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · ext m; fin_cases m; rfl
  right_inv := fun _ => rfl

private lemma totalBosons_11 (α : BosonBasis 1 1) : totalBosons α = bosonBasis11EquivNat α := by
  unfold totalBosons bosonBasis11EquivNat
  simp

private lemma geometricFockState_memℓp :
    Memℓp (fun α : BosonBasis 1 1 => (((1 / 2 : ℝ) ^ (totalBosons α) : ℝ) : ℂ)) 2 := by
  rw [memℓp_gen_iff ennreal_two_toReal_pos]
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2]
  have hsum_nat : Summable (fun n : ℕ => ((1 / 4 : ℝ) ^ n)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun α : BosonBasis 1 1 =>
      ‖(((1 / 2 : ℝ) ^ (totalBosons α) : ℝ) : ℂ)‖ ^ (2 : ℝ)) =
      (fun n : ℕ => (1 / 4 : ℝ) ^ n) ∘ bosonBasis11EquivNat := by
    ext α
    rw [Function.comp_apply, ← totalBosons_11, Real.rpow_two, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [heq]
  exact hsum_nat.comp_injective bosonBasis11EquivNat.injective

/-- Concrete infinite-support geometric Fock state `ψ_geo(n) = (1 / 2)^n` in `BosonFock 1 1`. -/
noncomputable def geometricFockState : BosonFock 1 1 :=
  ⟨fun α => (((1 / 2 : ℝ) ^ (totalBosons α) : ℝ) : ℂ), geometricFockState_memℓp⟩

/-- **Concrete infinite-dimensional witness (`boson_damped_harmonic_semigroup_witness`):**
On the genuinely infinite-dimensional bosonic Fock Hilbert space `BosonFock 1 1`
(with `ω = 1`, `γ = 1`), the `K`-truncated damped harmonic oscillator family
`F := dampedHarmonicFamily 1 1 (fun _ => 1) (fun _ => 1)` satisfies all hypotheses of
`boson_infdim_semigroup_exists` non-vacuously:
1. `BosonBasis 1 1` is genuinely infinite (`Infinite (BosonBasis 1 1)`),
2. `T := bosonInfDimSemigroup F` is a strongly continuous contraction semigroup on `BosonFock 1 1`,
3. `T` equals the exact infinite-dimensional damped oscillator semigroup `dampedHarmonicExact`,
4. `T` is non-trivial (`T 1 ≠ 1`),
5. `geometricFockState` has strictly non-zero amplitude on EVERY Fock level `n : ℕ` (infinite
   support), and `boson_infdim_truncation_bound` yields the explicit exponential convergence
   `‖T t ψ_geo - T_K K t ψ_geo‖ ≤ 2 * exp(-(log 2) * K)` for ALL `t : ℝ≥0` and `K : ℕ`. -/
theorem boson_damped_harmonic_semigroup_witness :
    let ω : Fin 1 → ℝ := fun _ => 1
    let γ : Fin 1 → ℝ := fun _ => 1
    let hγ : ∀ m : Fin 1, 0 < γ m := fun _ => zero_lt_one
    let F := dampedHarmonicFamily 1 1 ω γ hγ
    let T := bosonInfDimSemigroup F
    Infinite (BosonBasis 1 1) ∧
      IsStronglyContinuousContractionSemigroup T ∧
      T = dampedHarmonicExact ω γ hγ ∧
      T 1 ≠ 1 ∧
      (∀ α : BosonBasis 1 1, geometricFockState α ≠ 0) ∧
      (∀ (t : ℝ≥0) (K : ℕ),
        ‖T t geometricFockState - F.T_K K t geometricFockState‖ ≤
          2 * Real.exp (-Real.log 2 * (K : ℝ))) := by
  intro ω γ hγ F T
  have hinf : Infinite (BosonBasis 1 1) := bosonBasis_infinite le_rfl le_rfl
  have hsemi : IsStronglyContinuousContractionSemigroup T :=
    ⟨boson_infdim_semigroup_zero F,
     boson_infdim_semigroup_comp F,
     boson_infdim_semigroup_contractive F,
     boson_infdim_semigroup_continuous F⟩
  have hexact : T = dampedHarmonicExact ω γ hγ :=
    dampedHarmonicExact_eq_semigroup 1 1 ω γ hγ
  have hnontriv : T 1 ≠ 1 := by
    intro h1
    let α₁ : BosonBasis 1 1 := bosonBasis11EquivNat.symm 1
    have happly := congrArg (fun op : BosonFock 1 1 →L[ℂ] BosonFock 1 1 =>
      (op geometricFockState) α₁) h1
    rw [hexact] at happly
    change dampedHarmonicFactor ω γ 1 α₁ * geometricFockState α₁ = geometricFockState α₁ at happly
    have hψ_ne : geometricFockState α₁ ≠ 0 := by
      change (((1 / 2 : ℝ) ^ (totalBosons α₁) : ℝ) : ℂ) ≠ 0
      exact_mod_cast (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (totalBosons α₁)).ne'
    have hfac1 : dampedHarmonicFactor ω γ 1 α₁ = 1 :=
      mul_right_cancel₀ hψ_ne (by simpa using happly)
    have hnorm := congrArg norm hfac1
    rw [norm_one] at hnorm
    have hnorm_val : ‖dampedHarmonicFactor ω γ 1 α₁‖ = Real.exp (-1) := by
      unfold dampedHarmonicFactor
      rw [Complex.norm_exp]
      congr 1
      simp [ω, γ, α₁, bosonBasis11EquivNat]
    rw [hnorm_val] at hnorm
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hsupp : ∀ α : BosonBasis 1 1, geometricFockState α ≠ 0 := by
    intro α
    change (((1 / 2 : ℝ) ^ (totalBosons α) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (totalBosons α)).ne'
  have htrunc : ∀ (t : ℝ≥0) (K : ℕ),
      ‖T t geometricFockState - F.T_K K t geometricFockState‖ ≤
        2 * Real.exp (-Real.log 2 * (K : ℝ)) := by
    intro t
    refine (boson_infdim_truncation_bound F t geometricFockState 2 (Real.log 2)
      (by norm_num) (Real.log_pos (by norm_num)) ?_).1
    intro K K'
    set m : ℕ := min K K'
    have hsq : ‖F.T_K K t geometricFockState - F.T_K K' t geometricFockState‖ ^ 2 ≤
        (2 * Real.exp (-Real.log 2 * (m : ℝ))) ^ 2 := by
      have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
      have hpow := lp.norm_rpow_eq_tsum ennreal_two_toReal_pos
        (F.T_K K t geometricFockState - F.T_K K' t geometricFockState)
      rw [h2, Real.rpow_two] at hpow
      rw [hpow]
      simp only [Real.rpow_two]
      have hterm : ∀ α : BosonBasis 1 1,
          ‖(F.T_K K t geometricFockState - F.T_K K' t geometricFockState) α‖ ^ 2 ≤
            if m ≤ bosonBasis11EquivNat α then (1 / 4 : ℝ) ^ (bosonBasis11EquivNat α) else 0 := by
        intro α
        change ‖(dampedHarmonicTruncOp ω γ K t geometricFockState) α -
          (dampedHarmonicTruncOp ω γ K' t geometricFockState) α‖ ^ 2 ≤ _
        rw [dampedHarmonicTruncOp_apply, dampedHarmonicTruncOp_apply, totalBosons_11]
        have hfac_le := norm_dampedHarmonicFactor_le_one ω γ hγ t α
        have hgeo_sq : ‖geometricFockState α‖ ^ 2 = (1 / 4 : ℝ) ^ (bosonBasis11EquivNat α) := by
          change ‖(((1 / 2 : ℝ) ^ (totalBosons α) : ℝ) : ℂ)‖ ^ 2 = _
          rw [totalBosons_11, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity), ← pow_mul, mul_comm, pow_mul]
          norm_num
        by_cases h1 : bosonBasis11EquivNat α < K
        · by_cases h2 : bosonBasis11EquivNat α < K'
          · simp [h1, h2]
            split_ifs <;> positivity
          · have hm : m ≤ bosonBasis11EquivNat α := le_trans (min_le_right K K') (not_lt.mp h2)
            simp only [h1, h2, ↓reduceIte, sub_zero, hm, norm_mul, mul_pow]
            have hf2 : ‖dampedHarmonicFactor ω γ t α‖ ^ 2 ≤ 1 := by
              nlinarith [norm_nonneg (dampedHarmonicFactor ω γ t α)]
            rw [hgeo_sq]
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (bosonBasis11EquivNat α)]
        · by_cases h2 : bosonBasis11EquivNat α < K'
          · have hm : m ≤ bosonBasis11EquivNat α := le_trans (min_le_left K K') (not_lt.mp h1)
            simp only [h1, h2, ↓reduceIte, zero_sub, norm_neg, hm, norm_mul, mul_pow]
            have hf2 : ‖dampedHarmonicFactor ω γ t α‖ ^ 2 ≤ 1 := by
              nlinarith [norm_nonneg (dampedHarmonicFactor ω γ t α)]
            rw [hgeo_sq]
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (bosonBasis11EquivNat α)]
          · simp [h1, h2]
            split_ifs <;> positivity
      have hsum_lhs : Summable (fun α : BosonBasis 1 1 =>
          ‖(F.T_K K t geometricFockState - F.T_K K' t geometricFockState) α‖ ^ 2) := by
        have h := (memℓp_gen_iff ennreal_two_toReal_pos).mp
          (F.T_K K t geometricFockState - F.T_K K' t geometricFockState).2
        simpa [h2, Real.rpow_two] using h
      have hsum_nat : Summable (fun n : ℕ => if m ≤ n then (1 / 4 : ℝ) ^ n else 0) := by
        refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
          (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
        split_ifs
        · exact le_rfl
        · positivity
      have hsum_rhs : Summable (fun α : BosonBasis 1 1 =>
          if m ≤ bosonBasis11EquivNat α then (1 / 4 : ℝ) ^ (bosonBasis11EquivNat α) else 0) :=
        hsum_nat.comp_injective bosonBasis11EquivNat.injective
      have htsum_le := hsum_lhs.tsum_le_tsum hterm hsum_rhs
      have htsum_eq :
          (∑' α : BosonBasis 1 1,
            if m ≤ bosonBasis11EquivNat α then (1 / 4 : ℝ) ^ (bosonBasis11EquivNat α) else 0) =
          ∑' n : ℕ, (if m ≤ n then (1 / 4 : ℝ) ^ n else 0) :=
        bosonBasis11EquivNat.tsum_eq (fun n => if m ≤ n then (1 / 4 : ℝ) ^ n else 0)
      have htail_eq :
          (∑' n : ℕ, (if m ≤ n then (1 / 4 : ℝ) ^ n else 0)) =
            (1 / 4 : ℝ) ^ m * (4 / 3 : ℝ) := by
        have hsplit := (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
          (by norm_num)).sum_add_tsum_nat_add m
        have hgeom : (∑' n : ℕ, (1 / 4 : ℝ) ^ n) = 4 / 3 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        have hshift : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + m)) = (1 / 4 : ℝ) ^ m * (4 / 3 : ℝ) := by
          have hrew : (fun k : ℕ => (1 / 4 : ℝ) ^ (k + m)) =
              fun k : ℕ => (1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) ^ k := by
            ext k; rw [pow_add]; ring
          rw [hrew, tsum_mul_left, hgeom]
        have hpart : (∑' n : ℕ, (if m ≤ n then (1 / 4 : ℝ) ^ n else 0)) =
            ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + m) := by
          have hsp := hsum_nat.sum_add_tsum_nat_add m
          have hfin0 : (∑ i ∈ Finset.range m, if m ≤ i then (1 / 4 : ℝ) ^ i else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            rw [Finset.mem_range] at hi
            simp [not_le.mpr hi]
          rw [hfin0, zero_add] at hsp
          rw [← hsp]
          congr 1; ext k
          simp [Nat.le_add_left m k]
        rw [hpart, hshift]
      have hexp_eq : (2 * Real.exp (-Real.log 2 * (m : ℝ))) ^ 2 = 4 * (1 / 4 : ℝ) ^ m := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        have h1 : Real.exp ((2 : ℕ) * (-Real.log 2 * (m : ℝ))) = (1 / 4 : ℝ) ^ m := by
          have hrew : ((2 : ℕ) : ℝ) * (-Real.log 2 * (m : ℝ)) = (m : ℝ) * Real.log (1 / 4 : ℝ) := by
            rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub,
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
            push_cast; ring
          rw [hrew, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
        rw [h1]; norm_num
      rw [htsum_eq, htail_eq] at htsum_le
      rw [hexp_eq]
      have hpow_nn : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
      linarith
    have habs := abs_le_of_sq_le_sq hsq (by positivity)
    exact (abs_le.mp habs).2
  exact ⟨hinf, hsemi, hexact, hnontriv, hsupp, htrunc⟩


/-! ============================================================================
# Part 2: Continuum-Bath Limit Existence & Theorem 9(a)–(c) Continuum Closure
============================================================================ -/

/-! ### 2.1 $L^1$ Bath-Kernel Approximation & Quench Continuum-Bath Limit (Theorem 9(a)) -/

/-- `L¹` approximation predicate on `[0, L]` between a discrete bosonic bath correlation kernel
`K_disc` and a continuum bosonic bath correlation kernel `K_cont` to tolerance `ε`. -/
def BosonKernelApproxL1 (K_disc K_cont : ℝ → ℂ) (L ε : ℝ) : Prop :=
  IntervalIntegrable (fun s : ℝ => ‖K_disc s - K_cont s‖) volume 0 L ∧
    (∫ s in (0 : ℝ)..L, ‖K_disc s - K_cont s‖) ≤ ε

lemma BosonKernelApproxL1.mono {K_disc K_cont : ℝ → ℂ} {L ε₁ ε₂ : ℝ}
    (h : BosonKernelApproxL1 K_disc K_cont L ε₁) (hε : ε₁ ≤ ε₂) :
    BosonKernelApproxL1 K_disc K_cont L ε₂ :=
  ⟨h.1, h.2.trans hε⟩

lemma BosonKernelApproxL1.triangle {K₁ K₂ K_cont : ℝ → ℂ} {L ε₁ ε₂ : ℝ}
    (hL : 0 ≤ L)
    (h1 : BosonKernelApproxL1 K₁ K_cont L ε₁)
    (h2 : BosonKernelApproxL1 K₂ K_cont L ε₂)
    (hint : IntervalIntegrable (fun s : ℝ => ‖K₁ s - K₂ s‖) volume 0 L) :
    (∫ s in (0 : ℝ)..L, ‖K₁ s - K₂ s‖) ≤ ε₁ + ε₂ := by
  have hmono :
      (∫ s in (0 : ℝ)..L, ‖K₁ s - K₂ s‖) ≤
        ∫ s in (0 : ℝ)..L, (‖K₁ s - K_cont s‖ + ‖K₂ s - K_cont s‖) := by
    refine intervalIntegral.integral_mono_on hL hint (h1.1.add h2.1) fun s _ => ?_
    have hsub : K₁ s - K₂ s = (K₁ s - K_cont s) - (K₂ s - K_cont s) := by ring
    rw [hsub]
    exact norm_sub_le _ _
  rw [intervalIntegral.integral_add h1.1 h2.1] at hmono
  linarith [h1.2, h2.2]

/-- Continuum bosonic quench correlator predicate (mirroring `IsQuench` / `IsDrivenCorrF`):
`c : ℂ` is the continuum-bath quench correlator for kernel `K_cont` on `[0, t]` if for every
precision `κ > 0`, there is an `L¹` kernel tolerance `ε > 0` such that every discrete bosonic bath
approximating `K_cont` to `L¹` error `ε` has quench correlator within `κ` of `c`. -/
def IsBosonQuenchContCorr {Bath : Type*}
    (K_cont : ℝ → ℂ) (t : ℝ) (ker : Bath → ℝ → ℂ) (corr : Bath → ℂ) (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ ε > 0, ∀ B : Bath,
    BosonKernelApproxL1 (ker B) K_cont t ε → ‖corr B - c‖ ≤ κ

/-- Uniqueness of the continuum bosonic quench correlator whenever arbitrarily accurate discrete
bosonic baths exist. -/
theorem IsBosonQuenchContCorr.unique {Bath : Type*}
    {K_cont : ℝ → ℂ} {t : ℝ} {ker : Bath → ℝ → ℂ} {corr : Bath → ℂ} {c₁ c₂ : ℂ}
    (hex : ∀ ε > 0, ∃ B : Bath, BosonKernelApproxL1 (ker B) K_cont t ε)
    (h1 : IsBosonQuenchContCorr K_cont t ker corr c₁)
    (h2 : IsBosonQuenchContCorr K_cont t ker corr c₂) :
    c₁ = c₂ := by
  refine eq_of_forall_dist_le fun κ hκ => ?_
  obtain ⟨ε₁, hε₁, hc1⟩ := h1 (κ / 2) (by positivity)
  obtain ⟨ε₂, hε₂, hc2⟩ := h2 (κ / 2) (by positivity)
  obtain ⟨B, hB⟩ := hex (min ε₁ ε₂) (lt_min hε₁ hε₂)
  have a1 := hc1 B (hB.mono (min_le_left _ _))
  have a2 := hc2 B (hB.mono (min_le_right _ _))
  rw [dist_eq_norm]
  calc ‖c₁ - c₂‖ = ‖(corr B - c₂) - (corr B - c₁)‖ := by congr 1; ring
    _ ≤ ‖corr B - c₂‖ + ‖corr B - c₁‖ := norm_sub_le _ _
    _ ≤ κ / 2 + κ / 2 := add_le_add a2 a1
    _ = κ := add_halves κ

/-- **Existence and uniqueness of the continuum-bath quench limit for Theorem 9(a):**
Given a continuum bosonic kernel `K_cont` on `[0, t]` (`t ≥ 0`) and a family of discrete bosonic
baths whose pairwise quench-correlator differences admit the Feynman–Vernon perturbation series
of `boson_fv_stability` (`BosonQuenchTheorem.lean`), completeness of `ℂ` yields a **unique**
continuum bosonic quench correlator `c : ℂ` satisfying `IsBosonQuenchContCorr`. -/
theorem boson_continuum_quench_limit_exists {Bath : Type*}
    (K_cont : ℝ → ℂ) (t : ℝ) (ht : 0 ≤ t)
    (ker : Bath → ℝ → ℂ) (corr : Bath → ℂ)
    (hex : ∀ ε > 0, ∃ B : Bath, BosonKernelApproxL1 (ker B) K_cont t ε)
    (hint : ∀ B₁ B₂ : Bath, IntervalIntegrable (fun s : ℝ => ‖ker B₁ s - ker B₂ s‖) volume 0 t)
    (hfv : ∀ B₁ B₂ : Bath, ∃ a : ℕ → ℂ,
      corr B₁ - corr B₂ = (∑' n : ℕ, a (n + 1)) ∧
        ∀ n : ℕ, ‖a n‖ ≤
          (1 / (n.factorial : ℝ)) *
            (2 * (1 + t ^ 2) * (∫ s in (0 : ℝ)..t, ‖ker B₁ s - ker B₂ s‖)) ^ n) :
    ∃! c : ℂ, IsBosonQuenchContCorr K_cont t ker corr c := by
  -- Pairwise Feynman–Vernon stability directly from boson_fv_stability
  have hpair : ∀ B₁ B₂ : Bath, ∀ ε₁ ε₂ : ℝ,
      BosonKernelApproxL1 (ker B₁) K_cont t ε₁ →
      BosonKernelApproxL1 (ker B₂) K_cont t ε₂ →
      2 * (1 + t ^ 2) * (ε₁ + ε₂) ≤ 1 / 4 →
      ‖corr B₁ - corr B₂‖ ≤ 4 * (1 + t ^ 2) * (ε₁ + ε₂) := by
    intro B₁ B₂ ε₁ ε₂ hB1 hB2 hsmall
    obtain ⟨a, hdiff, ha⟩ := hfv B₁ B₂
    set δK : ℝ := ∫ s in (0 : ℝ)..t, ‖ker B₁ s - ker B₂ s‖
    have hδK_nn : 0 ≤ δK :=
      intervalIntegral.integral_nonneg ht fun s _ => norm_nonneg _
    have hδK_le : δK ≤ ε₁ + ε₂ := hB1.triangle ht hB2 (hint B₁ B₂)
    set E : ℝ := 2 * (1 + t ^ 2) * δK
    have hE0 : 0 ≤ E := by positivity
    have hE_le : E ≤ 2 * (1 + t ^ 2) * (ε₁ + ε₂) :=
      mul_le_mul_of_nonneg_left hδK_le (by positivity)
    have hfv_bd := boson_fv_stability a E hE0 ha
    rw [← hdiff] at hfv_bd
    have hlin := exp_sub_one_le_two_mul hE0 (hE_le.trans hsmall)
    linarith
  -- Choose discrete baths approximating K_cont to error 1 / (n + 1)
  have hseq_ex : ∀ n : ℕ, ∃ B : Bath,
      BosonKernelApproxL1 (ker B) K_cont t (1 / ((n : ℝ) + 1)) := fun n =>
    hex (1 / ((n : ℝ) + 1)) (by positivity)
  choose Bseq hBseq using hseq_ex
  have hcauchy : CauchySeq (fun n : ℕ => corr (Bseq n)) := by
    rw [Metric.cauchySeq_iff]
    intro κ hκ
    set M : ℝ := max (8 * (1 + t ^ 2) / κ) (16 * (1 + t ^ 2))
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1t : 0 < 1 + t ^ 2 := by positivity
    have hm1 : 1 / ((m : ℝ) + 1) < 1 / (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ M) hN
      have hm_ge : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      exact one_div_lt_one_div_of_lt hNpos (by linarith)
    have hn1 : 1 / ((n : ℝ) + 1) < 1 / (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ M) hN
      have hn_ge : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      exact one_div_lt_one_div_of_lt hNpos (by linarith)
    have hN_gt1 : 8 * (1 + t ^ 2) / κ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hN_gt2 : 16 * (1 + t ^ 2) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt2
    have hsmall : 2 * (1 + t ^ 2) * (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) ≤ 1 / 4 := by
      have hsum_lt : 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) < 2 / (N : ℝ) := by
        have : 2 / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
        linarith
      have hmul : 2 * (1 + t ^ 2) * (2 / (N : ℝ)) ≤ 1 / 4 := by
        rw [mul_div_assoc', div_le_iff₀ hNpos]
        linarith
      nlinarith
    have hbd := hpair (Bseq m) (Bseq n) (1 / ((m : ℝ) + 1)) (1 / ((n : ℝ) + 1))
      (hBseq m) (hBseq n) hsmall
    have hsum_lt : 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) < 2 / (N : ℝ) := by
      have : 2 / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
      linarith
    have hκ_lt : 4 * (1 + t ^ 2) * (2 / (N : ℝ)) < κ := by
      rw [mul_div_assoc', div_lt_iff₀ hNpos]
      have hmul := (div_lt_iff₀ hκ).mp hN_gt1
      linarith
    have hmul_lt : 4 * (1 + t ^ 2) * (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) <
        4 * (1 + t ^ 2) * (2 / (N : ℝ)) :=
      mul_lt_mul_of_pos_left hsum_lt (by positivity)
    linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  have his : IsBosonQuenchContCorr K_cont t ker corr c := by
    intro κ hκ
    set ε : ℝ := min (κ / (16 * (1 + t ^ 2))) (1 / (16 * (1 + t ^ 2)))
    have hε : 0 < ε := by positivity
    refine ⟨ε, hε, fun B hB => ?_⟩
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hc (κ / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
    set n : ℕ := max N₁ N₂
    have hn_ε : 1 / ((n : ℝ) + 1) ≤ ε := by
      have hle : 1 / ε < (n : ℝ) + 1 := by
        have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        linarith
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hε).mp hle
      linarith
    have hsmall : 2 * (1 + t ^ 2) * (ε + 1 / ((n : ℝ) + 1)) ≤ 1 / 4 := by
      have hε_le : ε ≤ 1 / (16 * (1 + t ^ 2)) := min_le_right _ _
      have h1t : 0 < 1 + t ^ 2 := by positivity
      have h2ε : 2 * (1 + t ^ 2) * (2 * ε) ≤ 1 / 4 := by
        have h1 : 2 * (1 + t ^ 2) * (2 * ε) ≤
            2 * (1 + t ^ 2) * (2 * (1 / (16 * (1 + t ^ 2)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : 2 * (1 + t ^ 2) * (2 * (1 / (16 * (1 + t ^ 2)))) = 1 / 4 := by
          field_simp [ne_of_gt h1t]; ring
        linarith
      nlinarith
    have hpair_bd := hpair B (Bseq n) ε (1 / ((n : ℝ) + 1)) hB (hBseq n) hsmall
    have h4ε : 4 * (1 + t ^ 2) * (ε + 1 / ((n : ℝ) + 1)) ≤ κ / 2 := by
      have hε_le : ε ≤ κ / (16 * (1 + t ^ 2)) := min_le_left _ _
      have h1t : 0 < 1 + t ^ 2 := by positivity
      have h1 : 4 * (1 + t ^ 2) * (2 * ε) ≤
          4 * (1 + t ^ 2) * (2 * (κ / (16 * (1 + t ^ 2)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 4 * (1 + t ^ 2) * (2 * (κ / (16 * (1 + t ^ 2)))) = κ / 2 := by
        field_simp [ne_of_gt h1t]; ring
      nlinarith
    have hdist := hN₁ n (le_max_left _ _)
    rw [dist_eq_norm] at hdist
    calc ‖corr B - c‖ = ‖(corr B - corr (Bseq n)) + (corr (Bseq n) - c)‖ := by congr 1; ring
      _ ≤ ‖corr B - corr (Bseq n)‖ + ‖corr (Bseq n) - c‖ := norm_add_le _ _
      _ ≤ κ / 2 + κ / 2 := by linarith
      _ = κ := add_halves κ
  exact ⟨c, his, fun c' hc' => IsBosonQuenchContCorr.unique hex hc' his⟩

/-- Quantitative discrete-to-continuum quench error bound:
any discrete bath approximating `K_cont` to `L¹` error `ε` with `2 * (1 + t²) * ε < 1 / 4`
has quench correlator within `4 * (1 + t²) * ε` of the unique continuum limit `c`. -/
theorem boson_quench_discrete_to_cont_bound {Bath : Type*}
    {K_cont : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    {ker : Bath → ℝ → ℂ} {corr : Bath → ℂ} {c : ℂ}
    (hex : ∀ ε > 0, ∃ B : Bath, BosonKernelApproxL1 (ker B) K_cont t ε)
    (hint : ∀ B₁ B₂ : Bath, IntervalIntegrable (fun s : ℝ => ‖ker B₁ s - ker B₂ s‖) volume 0 t)
    (hfv : ∀ B₁ B₂ : Bath, ∃ a : ℕ → ℂ,
      corr B₁ - corr B₂ = (∑' n : ℕ, a (n + 1)) ∧
        ∀ n : ℕ, ‖a n‖ ≤
          (1 / (n.factorial : ℝ)) *
            (2 * (1 + t ^ 2) * (∫ s in (0 : ℝ)..t, ‖ker B₁ s - ker B₂ s‖)) ^ n)
    (hc : IsBosonQuenchContCorr K_cont t ker corr c)
    (B : Bath) (ε : ℝ) (hB : BosonKernelApproxL1 (ker B) K_cont t ε)
    (hsmall : 2 * (1 + t ^ 2) * ε < 1 / 4) :
    ‖corr B - c‖ ≤ 4 * (1 + t ^ 2) * ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1t : 0 < 1 + t ^ 2 := by positivity
  obtain ⟨ε₁, hε₁, hc1⟩ := hc (η / 2) (by positivity)
  set ε₂ : ℝ := min ε₁ (min ((1 / 4 - 2 * (1 + t ^ 2) * ε) / (2 * (1 + t ^ 2)))
    (η / (8 * (1 + t ^ 2))))
  have hε₂_pos : 0 < ε₂ := by
    apply lt_min hε₁
    apply lt_min
    · exact div_pos (by linarith) (by positivity)
    · positivity
  obtain ⟨B', hB'⟩ := hex ε₂ hε₂_pos
  have hcB' : ‖corr B' - c‖ ≤ η / 2 := hc1 B' (hB'.mono (min_le_left _ _))
  obtain ⟨a, hdiff, ha⟩ := hfv B B'
  set δK : ℝ := ∫ s in (0 : ℝ)..t, ‖ker B s - ker B' s‖
  have hδK_nn : 0 ≤ δK := intervalIntegral.integral_nonneg ht fun s _ => norm_nonneg _
  have hδK_le : δK ≤ ε + ε₂ := hB.triangle ht hB' (hint B B')
  have hε₂_s : ε₂ ≤ (1 / 4 - 2 * (1 + t ^ 2) * ε) / (2 * (1 + t ^ 2)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε₂_η : ε₂ ≤ η / (8 * (1 + t ^ 2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsum_small : 2 * (1 + t ^ 2) * (ε + ε₂) ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hε₂_s (by positivity : 0 ≤ 2 * (1 + t ^ 2))
    have hsimp : 2 * (1 + t ^ 2) * ((1 / 4 - 2 * (1 + t ^ 2) * ε) / (2 * (1 + t ^ 2))) =
        1 / 4 - 2 * (1 + t ^ 2) * ε := by
      field_simp [ne_of_gt h1t]
    linarith
  have hE0 : 0 ≤ 2 * (1 + t ^ 2) * δK := by positivity
  have hE_le : 2 * (1 + t ^ 2) * δK ≤ 2 * (1 + t ^ 2) * (ε + ε₂) :=
    mul_le_mul_of_nonneg_left hδK_le (by positivity)
  have hfv_bd := boson_fv_stability a (2 * (1 + t ^ 2) * δK) hE0 ha
  rw [← hdiff] at hfv_bd
  have hlin := exp_sub_one_le_two_mul hE0 (hE_le.trans hsum_small)
  have h4ε₂ : 4 * (1 + t ^ 2) * ε₂ ≤ η / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hε₂_η (by positivity : 0 ≤ 4 * (1 + t ^ 2))
    have hsimp : 4 * (1 + t ^ 2) * (η / (8 * (1 + t ^ 2))) = η / 2 := by
      field_simp [ne_of_gt h1t]; ring
    linarith
  calc ‖corr B - c‖ = ‖(corr B - corr B') + (corr B' - c)‖ := by congr 1; ring
    _ ≤ ‖corr B - corr B'‖ + ‖corr B' - c‖ := norm_add_le _ _
    _ ≤ 4 * (1 + t ^ 2) * (ε + ε₂) + η / 2 := by linarith
    _ ≤ 4 * (1 + t ^ 2) * ε + η := by linarith

/-! ### 2.2 Thermal & Correlated Continuum-Bath Limit (Theorem 9(b)–(c)) -/

/-- Continuum bosonic thermal / correlated correlator predicate (Kadanoff–Baym contour of length
`L_c`): `c : ℂ` is the continuum bosonic correlator for contour kernel `K_cont` if for every
precision `κ > 0`, there is an `L¹` contour-kernel tolerance `ε > 0` such that every discrete
bosonic bath approximating `K_cont` to `L¹` error `ε` has nonvanishing partition function
`Z B ≠ 0` and correlator `N B / Z B` within `κ` of `c`. -/
def IsBosonThermalContCorr {Bath : Type*}
    (K_cont : ℝ → ℂ) (L_c : ℝ) (ker : Bath → ℝ → ℂ) (N Z : Bath → ℂ) (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ ε > 0, ∀ B : Bath,
    BosonKernelApproxL1 (ker B) K_cont L_c ε →
      Z B ≠ 0 ∧ ‖N B / Z B - c‖ ≤ κ

/-- Uniqueness of the continuum bosonic thermal / correlated correlator. -/
theorem IsBosonThermalContCorr.unique {Bath : Type*}
    {K_cont : ℝ → ℂ} {L_c : ℝ} {ker : Bath → ℝ → ℂ} {N Z : Bath → ℂ} {c₁ c₂ : ℂ}
    (hex : ∀ ε > 0, ∃ B : Bath, BosonKernelApproxL1 (ker B) K_cont L_c ε)
    (h1 : IsBosonThermalContCorr K_cont L_c ker N Z c₁)
    (h2 : IsBosonThermalContCorr K_cont L_c ker N Z c₂) :
    c₁ = c₂ := by
  refine eq_of_forall_dist_le fun κ hκ => ?_
  obtain ⟨ε₁, hε₁, hc1⟩ := h1 (κ / 2) (by positivity)
  obtain ⟨ε₂, hε₂, hc2⟩ := h2 (κ / 2) (by positivity)
  obtain ⟨B, hB⟩ := hex (min ε₁ ε₂) (lt_min hε₁ hε₂)
  have a1 := (hc1 B (hB.mono (min_le_left _ _))).2
  have a2 := (hc2 B (hB.mono (min_le_right _ _))).2
  rw [dist_eq_norm]
  calc ‖c₁ - c₂‖ = ‖(N B / Z B - c₂) - (N B / Z B - c₁)‖ := by congr 1; ring
    _ ≤ ‖N B / Z B - c₂‖ + ‖N B / Z B - c₁‖ := norm_sub_le _ _
    _ ≤ κ / 2 + κ / 2 := add_le_add a2 a1
    _ = κ := add_halves κ

/-- **Existence and uniqueness of the continuum-bath thermal / correlated limit for
Theorem 9(b)–(c):**
Given a continuum Kadanoff–Baym contour kernel `K_cont` on `[0, L_c]` (`L_c ≥ 0`), stability
constant `C_kb > 0`, and a family of discrete bosonic baths satisfying the Kadanoff–Baym contour
perturbation expansion of `boson_kb_contour_stability` (`BosonCorrelatedTheorem.lean`),
completeness of `ℂ` yields a **unique** continuum bosonic correlator `c : ℂ` satisfying
`IsBosonThermalContCorr`. -/
theorem boson_continuum_thermal_limit_exists {Bath : Type*}
    (K_cont : ℝ → ℂ) (L_c C_kb : ℝ) (hL : 0 ≤ L_c) (hC : 0 < C_kb)
    (ker : Bath → ℝ → ℂ) (N Z : Bath → ℂ)
    (hex : ∀ ε > 0, ∃ B : Bath, BosonKernelApproxL1 (ker B) K_cont L_c ε)
    (hint : ∀ B₁ B₂ : Bath, IntervalIntegrable (fun s : ℝ => ‖ker B₁ s - ker B₂ s‖) volume 0 L_c)
    (href : ∀ B : Bath, Z B ≠ 0 ∧ ‖N B / Z B‖ ≤ 1)
    (hkb : ∀ B₁ B₂ : Bath, ∃ I_N I_Z : ℕ → ℂ,
      N B₂ - N B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1)) ∧
      Z B₂ - Z B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_N n‖ ≤ ‖Z B₁‖ * (C_kb * (∫ s in (0 : ℝ)..L_c, ‖ker B₂ s - ker B₁ s‖)) ^ n) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_Z n‖ ≤ ‖Z B₁‖ * (C_kb * (∫ s in (0 : ℝ)..L_c, ‖ker B₂ s - ker B₁ s‖)) ^ n)) :
    ∃! c : ℂ, IsBosonThermalContCorr K_cont L_c ker N Z c := by
  -- Pairwise Kadanoff–Baym contour stability directly from boson_kb_contour_stability
  have hpair : ∀ B₁ B₂ : Bath, ∀ ε₁ ε₂ : ℝ,
      BosonKernelApproxL1 (ker B₁) K_cont L_c ε₁ →
      BosonKernelApproxL1 (ker B₂) K_cont L_c ε₂ →
      (1 / 2 : ℝ) * (C_kb * (ε₁ + ε₂)) ≤ 1 / 4 →
      Z B₂ ≠ 0 ∧ ‖N B₂ / Z B₂ - N B₁ / Z B₁‖ ≤ 2 * C_kb * (ε₁ + ε₂) := by
    intro B₁ B₂ ε₁ ε₂ hB1 hB2 hsmall
    obtain ⟨I_N, I_Z, hNeq, hZeq, hIN, hIZ⟩ := hkb B₁ B₂
    set δK : ℝ := ∫ s in (0 : ℝ)..L_c, ‖ker B₂ s - ker B₁ s‖
    have hδK_nn : 0 ≤ δK := intervalIntegral.integral_nonneg hL fun s _ => norm_nonneg _
    have hδK_le : δK ≤ ε₂ + ε₁ := hB2.triangle hL hB1 (hint B₂ B₁)
    set E : ℝ := C_kb * δK
    have hE0 : 0 ≤ E := mul_nonneg (le_of_lt hC) hδK_nn
    have hE_le : E ≤ C_kb * (ε₁ + ε₂) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC)
    have hstab := boson_kb_contour_stability (N B₁) (N B₂) (Z B₁) (Z B₂) I_N I_Z E
      (href B₁).1 hE0 (by linarith) (href B₁).2 hNeq hZeq hIN hIZ
    exact ⟨hstab.1, hstab.2.2.trans (by linarith)⟩
  -- Choose discrete baths approximating K_cont to error 1 / (n + 1)
  have hseq_ex : ∀ n : ℕ, ∃ B : Bath,
      BosonKernelApproxL1 (ker B) K_cont L_c (1 / ((n : ℝ) + 1)) := fun n =>
    hex (1 / ((n : ℝ) + 1)) (by positivity)
  choose Bseq hBseq using hseq_ex
  have hcauchy : CauchySeq (fun n : ℕ => N (Bseq n) / Z (Bseq n)) := by
    rw [Metric.cauchySeq_iff]
    intro κ hκ
    set M : ℝ := max (4 * C_kb / κ) (4 * C_kb)
    obtain ⟨Num, hNum⟩ := exists_nat_gt M
    refine ⟨Num, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hN_gt1 : 4 * C_kb / κ < (Num : ℝ) := lt_of_le_of_lt (le_max_left _ _) hNum
    have hN_gt2 : 4 * C_kb < (Num : ℝ) := lt_of_le_of_lt (le_max_right _ _) hNum
    have hNpos : (0 : ℝ) < (Num : ℝ) := lt_trans (by positivity) hN_gt2
    have hm1 : 1 / ((m : ℝ) + 1) < 1 / (Num : ℝ) := by
      have hm_ge : (Num : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      exact one_div_lt_one_div_of_lt hNpos (by linarith)
    have hn1 : 1 / ((n : ℝ) + 1) < 1 / (Num : ℝ) := by
      have hn_ge : (Num : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      exact one_div_lt_one_div_of_lt hNpos (by linarith)
    have hsum_lt : 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) < 2 / (Num : ℝ) := by
      have : 2 / (Num : ℝ) = 1 / (Num : ℝ) + 1 / (Num : ℝ) := by ring
      linarith
    have hsmall : (1 / 2 : ℝ) * (C_kb * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1))) ≤ 1 / 4 := by
      have h1 : C_kb * (2 / (Num : ℝ)) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hNpos]
        linarith
      nlinarith
    have hbd := (hpair (Bseq n) (Bseq m) (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1))
      (hBseq n) (hBseq m) hsmall).2
    have hκ_lt : 2 * C_kb * (2 / (Num : ℝ)) < κ := by
      rw [mul_div_assoc', div_lt_iff₀ hNpos]
      have hmul := (div_lt_iff₀ hκ).mp hN_gt1
      linarith
    have hmul_lt : 2 * C_kb * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) <
        2 * C_kb * (2 / (Num : ℝ)) :=
      mul_lt_mul_of_pos_left hsum_lt (by positivity)
    linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  have his : IsBosonThermalContCorr K_cont L_c ker N Z c := by
    intro κ hκ
    set ε : ℝ := min (κ / (8 * C_kb)) (1 / (4 * C_kb))
    have hε : 0 < ε := by positivity
    refine ⟨ε, hε, fun B hB => ?_⟩
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hc (κ / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
    set n : ℕ := max N₁ N₂
    have hn_ε : 1 / ((n : ℝ) + 1) ≤ ε := by
      have hle : 1 / ε < (n : ℝ) + 1 := by
        have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        linarith
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hε).mp hle
      linarith
    have hsmall : (1 / 2 : ℝ) * (C_kb * (1 / ((n : ℝ) + 1) + ε)) ≤ 1 / 4 := by
      have hε_le : ε ≤ 1 / (4 * C_kb) := min_le_right _ _
      have h1 : C_kb * (2 * ε) ≤ 1 / 2 := by
        have h2 : C_kb * (2 * ε) ≤ C_kb * (2 * (1 / (4 * C_kb))) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC)
        have h3 : C_kb * (2 * (1 / (4 * C_kb))) = 1 / 2 := by
          field_simp [ne_of_gt hC]; ring
        linarith
      nlinarith
    have hpair_bd := hpair (Bseq n) B (1 / ((n : ℝ) + 1)) ε (hBseq n) hB hsmall
    have h2ε : 2 * C_kb * (1 / ((n : ℝ) + 1) + ε) ≤ κ / 2 := by
      have hε_le : ε ≤ κ / (8 * C_kb) := min_le_left _ _
      have h1 : 2 * C_kb * (2 * ε) ≤ 2 * C_kb * (2 * (κ / (8 * C_kb))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 2 * C_kb * (2 * (κ / (8 * C_kb))) = κ / 2 := by
        field_simp [ne_of_gt hC]; ring
      nlinarith
    have hdist := hN₁ n (le_max_left _ _)
    rw [dist_eq_norm] at hdist
    refine ⟨hpair_bd.1, ?_⟩
    calc ‖N B / Z B - c‖
        = ‖(N B / Z B - N (Bseq n) / Z (Bseq n)) + (N (Bseq n) / Z (Bseq n) - c)‖ := by
            congr 1; ring
      _ ≤ ‖N B / Z B - N (Bseq n) / Z (Bseq n)‖ + ‖N (Bseq n) / Z (Bseq n) - c‖ :=
            norm_add_le _ _
      _ ≤ κ / 2 + κ / 2 := by linarith [hpair_bd.2]
      _ = κ := add_halves κ
  exact ⟨c, his, fun c' hc' => IsBosonThermalContCorr.unique hex hc' his⟩

/-- Quantitative discrete-to-continuum thermal / correlated error bound:
any discrete bath approximating `K_cont` to `L¹` error `ε` with `(1 / 2) * (C_kb * ε) < 1 / 4`
has correlator `N B / Z B` within `2 * C_kb * ε` of the unique continuum limit `c`. -/
theorem boson_thermal_discrete_to_cont_bound {Bath : Type*}
    {K_cont : ℝ → ℂ} {L_c C_kb : ℝ} (hL : 0 ≤ L_c) (hC : 0 < C_kb)
    {ker : Bath → ℝ → ℂ} {N Z : Bath → ℂ} {c : ℂ}
    (hex : ∀ ε > 0, ∃ B : Bath, BosonKernelApproxL1 (ker B) K_cont L_c ε)
    (hint : ∀ B₁ B₂ : Bath, IntervalIntegrable (fun s : ℝ => ‖ker B₁ s - ker B₂ s‖) volume 0 L_c)
    (href : ∀ B : Bath, Z B ≠ 0 ∧ ‖N B / Z B‖ ≤ 1)
    (hkb : ∀ B₁ B₂ : Bath, ∃ I_N I_Z : ℕ → ℂ,
      N B₂ - N B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1)) ∧
      Z B₂ - Z B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_N n‖ ≤ ‖Z B₁‖ * (C_kb * (∫ s in (0 : ℝ)..L_c, ‖ker B₂ s - ker B₁ s‖)) ^ n) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_Z n‖ ≤ ‖Z B₁‖ * (C_kb * (∫ s in (0 : ℝ)..L_c, ‖ker B₂ s - ker B₁ s‖)) ^ n))
    (hc : IsBosonThermalContCorr K_cont L_c ker N Z c)
    (B : Bath) (ε : ℝ) (hB : BosonKernelApproxL1 (ker B) K_cont L_c ε)
    (hsmall : (1 / 2 : ℝ) * (C_kb * ε) < 1 / 4) :
    ‖N B / Z B - c‖ ≤ 2 * C_kb * ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε₁, hε₁, hc1⟩ := hc (η / 2) (by positivity)
  set ε₂ : ℝ := min ε₁ (min ((1 / 2 - C_kb * ε) / C_kb) (η / (4 * C_kb)))
  have hε₂_pos : 0 < ε₂ := by
    apply lt_min hε₁
    apply lt_min
    · exact div_pos (by linarith) hC
    · positivity
  obtain ⟨B', hB'⟩ := hex ε₂ hε₂_pos
  have hcB' : ‖N B' / Z B' - c‖ ≤ η / 2 := (hc1 B' (hB'.mono (min_le_left _ _))).2
  obtain ⟨I_N, I_Z, hNeq, hZeq, hIN, hIZ⟩ := hkb B' B
  set δK : ℝ := ∫ s in (0 : ℝ)..L_c, ‖ker B s - ker B' s‖
  have hδK_nn : 0 ≤ δK := intervalIntegral.integral_nonneg hL fun s _ => norm_nonneg _
  have hδK_le : δK ≤ ε + ε₂ := hB.triangle hL hB' (hint B B')
  have hε₂_s : ε₂ ≤ (1 / 2 - C_kb * ε) / C_kb :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε₂_η : ε₂ ≤ η / (4 * C_kb) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsum_small : (1 / 2 : ℝ) * (C_kb * (ε + ε₂)) ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hε₂_s (le_of_lt hC)
    have hsimp : C_kb * ((1 / 2 - C_kb * ε) / C_kb) = 1 / 2 - C_kb * ε := by
      field_simp [ne_of_gt hC]
    linarith
  set E : ℝ := C_kb * δK
  have hE0 : 0 ≤ E := mul_nonneg (le_of_lt hC) hδK_nn
  have hE_le : E ≤ C_kb * (ε + ε₂) := mul_le_mul_of_nonneg_left hδK_le (le_of_lt hC)
  have hstab := boson_kb_contour_stability (N B') (N B) (Z B') (Z B) I_N I_Z E
    (href B').1 hE0 (by linarith) (href B').2 hNeq hZeq hIN hIZ
  have h2ε₂ : 2 * C_kb * ε₂ ≤ η / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hε₂_η (by positivity : 0 ≤ 2 * C_kb)
    have hsimp : 2 * C_kb * (η / (4 * C_kb)) = η / 2 := by
      field_simp [ne_of_gt hC]; ring
    linarith
  calc ‖N B / Z B - c‖
      = ‖(N B / Z B - N B' / Z B') + (N B' / Z B' - c)‖ := by congr 1; ring
    _ ≤ ‖N B / Z B - N B' / Z B'‖ + ‖N B' / Z B' - c‖ := norm_add_le _ _
    _ ≤ 2 * C_kb * (ε + ε₂) + η / 2 := by linarith [hstab.2.2]
    _ ≤ 2 * C_kb * ε + η := by linarith

/-! ### 2.3 End-to-End Theorem 9(a)–(c) Continuum Closure -/

private lemma exp_eq_two_rpow (x : ℝ) :
    Real.exp x = (2 : ℝ) ^ (x / Real.log 2) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  field_simp [hlog2]

/-- **Theorem 9(a) Continuum Closure (Factorized Quench):**
Combines `boson_continuum_quench_limit_exists`, `boson_quench_discrete_to_cont_bound`, and
`theorem_nine_boson_quench` (`BosonQuenchTheorem.lean`):
there exists a **unique** continuum bosonic quench correlator `c_q`, and the finite-dimensional
truncated algorithm computes `c_q` to total error `≤ δ` (`≤ δ / 2` from discrete-to-continuum
`L¹` kernel approximation + `≤ δ / 2` from Theorem 9(a)) in time
`2^{O(log³ X)} · poly(Λ_imp, ℓ_d)`. -/
theorem theorem_nine_a_continuum_closure {Bath : Type*}
    (K_cont : ℝ → ℂ) (ker : Bath → ℝ → ℂ) (corr : Bath → ℂ)
    (β t δ Λ_imp ℓ_d : ℝ)
    (err_drive err_rat err_trunc err_step : ℝ)
    (G_alg : ℂ) (B_ref : Bath) (ε_disc : ℝ)
    (C_M C_K C_mat C_step C_stepX : ℝ)
    (M K d_imp p_mat p_Λ p_ℓ : ℕ)
    (cost : ℝ)
    (hβ : 0 < β) (ht : 0 ≤ t) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hΛ : 0 ≤ Λ_imp) (hℓ : 0 ≤ ℓ_d) (hd : 1 ≤ d_imp)
    (hCM : 0 ≤ C_M) (hCK : 0 ≤ C_K) (hCmat : 0 ≤ C_mat) (hCstep : 0 ≤ C_step) (hCstepX : 0 ≤ C_stepX)
    -- Continuum-limit hypotheses (Feynman–Vernon stability)
    (hex : ∀ ε > 0, ∃ B : Bath, BosonKernelApproxL1 (ker B) K_cont t ε)
    (hint : ∀ B₁ B₂ : Bath, IntervalIntegrable (fun s : ℝ => ‖ker B₁ s - ker B₂ s‖) volume 0 t)
    (hfv : ∀ B₁ B₂ : Bath, ∃ a : ℕ → ℂ,
      corr B₁ - corr B₂ = (∑' n : ℕ, a (n + 1)) ∧
        ∀ n : ℕ, ‖a n‖ ≤
          (1 / (n.factorial : ℝ)) *
            (2 * (1 + t ^ 2) * (∫ s in (0 : ℝ)..t, ‖ker B₁ s - ker B₂ s‖)) ^ n)
    -- Discrete reference bath approximating K_cont to error ε_disc ≤ δ / (8 (1 + t²))
    (hB_ref : BosonKernelApproxL1 (ker B_ref) K_cont t ε_disc)
    (hε_disc : ε_disc ≤ δ / (16 * (1 + t ^ 2)))
    -- Theorem 9(a) finite-dimensional algorithm hypotheses against corr B_ref
    (hX : Real.exp 1 ≤ (1 + 1 / β) * (1 + t) / δ)
    (h_alg_err : ‖G_alg - corr B_ref‖ ≤ err_drive + err_rat + err_trunc + err_step)
    (h_drive : err_drive ≤ δ / 8)
    (h_rat : err_rat ≤ δ / 8)
    (h_trunc : err_trunc ≤ δ / 8)
    (h_step : err_step ≤ δ / 8)
    (hM : (M : ℝ) ≤ C_M * (Real.log ((1 + 1 / β) * (1 + t) / δ)) ^ 2)
    (hK : ((K + 1 : ℕ) : ℝ) ≤ Real.exp (C_K * Real.log ((1 + 1 / β) * (1 + t) / δ)))
    (hcost : cost ≤
      (C_step * (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ *
        ((1 + 1 / β) * (1 + t) / δ) ^ C_stepX) *
      (C_mat * ((d_imp : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (2 * M)) ^ p_mat)) :
    let X : ℝ := (1 + 1 / β) * (1 + t) / δ
    let C_dim : ℝ := 2 * Real.log (d_imp : ℝ) + 2 * C_M * C_K
    let C_exp : ℝ := C_stepX + (p_mat : ℝ) * C_dim
    ∃! c_q : ℂ, IsBosonQuenchContCorr K_cont t ker corr c_q ∧
      ‖G_alg - c_q‖ ≤ δ ∧
      cost ≤ (C_step * C_mat) * (2 : ℝ) ^ ((C_exp / Real.log 2) * (Real.log X) ^ 3) *
        (1 + Λ_imp) ^ p_Λ * (1 + ℓ_d) ^ p_ℓ := by
  intro X C_dim C_exp
  obtain ⟨c_q, hc_q, hc_uniq⟩ := boson_continuum_quench_limit_exists K_cont t ht ker corr hex hint hfv
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hsmall : 2 * (1 + t ^ 2) * ε_disc < 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hε_disc (by positivity : 0 ≤ 2 * (1 + t ^ 2))
    have hsimp : 2 * (1 + t ^ 2) * (δ / (16 * (1 + t ^ 2))) = δ / 8 := by
      field_simp [ne_of_gt h1t]; ring
    linarith
  have hcont_bd := boson_quench_discrete_to_cont_bound ht hex hint hfv hc_q B_ref ε_disc hB_ref hsmall
  have hcont_half : ‖corr B_ref - c_q‖ ≤ δ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hε_disc (by positivity : 0 ≤ 4 * (1 + t ^ 2))
    have hsimp : 4 * (1 + t ^ 2) * (δ / (16 * (1 + t ^ 2))) = δ / 4 := by
      field_simp [ne_of_gt h1t]; ring
    linarith
  have h9a := theorem_nine_boson_quench β t δ Λ_imp ℓ_d
    err_drive err_rat err_trunc err_step ‖G_alg - corr B_ref‖
    C_M C_K C_mat C_step C_stepX M K d_imp p_mat p_Λ p_ℓ cost
    hβ ht hδ0 hδ1 hΛ hℓ hd hCM hCK hCmat hCstep hCstepX
    hX h_alg_err h_drive h_rat h_trunc h_step hM hK hcost
  have herr_tot : ‖G_alg - c_q‖ ≤ δ := by
    calc ‖G_alg - c_q‖ = ‖(G_alg - corr B_ref) + (corr B_ref - c_q)‖ := by congr 1; ring
      _ ≤ ‖G_alg - corr B_ref‖ + ‖corr B_ref - c_q‖ := norm_add_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add h9a.1 hcont_half
      _ = δ := add_halves δ
  exact ⟨c_q, ⟨hc_q, herr_tot, h9a.2.2.2.2⟩, fun c' hc' => hc_uniq c' hc'.1⟩

/-- **Theorem 9(b) Continuum Closure (Static / Imaginary-Time for ALL `r > 0`):**
Combines `boson_continuum_thermal_limit_exists`, `boson_thermal_discrete_to_cont_bound`, and
`theorem_nine_boson_static` (`BosonCorrelatedTheorem.lean`):
there exists a **unique** continuum static bosonic correlator `c_s`, and the finite-dimensional
truncated algorithm computes `c_s` to total error `≤ δ` in time
`2^{O(log³ X_eq)} · poly(Λ_imp, ℓ_d)`. -/
theorem theorem_nine_b_continuum_closure {Bath : Type*}
    (K_cont : ℝ → ℂ) (C_kb : ℝ) (hCkb : 0 < C_kb)
    (ker : Bath → ℝ → ℂ) (N_bath Z_bath : Bath → ℂ)
    (r β Λ_imp ℓ_d δ X_eq : ℝ) (d_imp M : ℕ) (K : Fin M → ℕ)
    (hr : 0 < r) (hβ : 0 < β) (hΛ_imp : 0 ≤ Λ_imp) (hℓ : 0 ≤ ℓ_d)
    (hδ : 0 < δ) (hX : Real.exp 1 ≤ X_eq) (hd : 1 ≤ d_imp)
    -- Continuum-limit hypotheses (Kadanoff–Baym contour stability)
    (hex : ∀ ε > 0, ∃ B : Bath, BosonKernelApproxL1 (ker B) K_cont β ε)
    (hint : ∀ B₁ B₂ : Bath, IntervalIntegrable (fun s : ℝ => ‖ker B₁ s - ker B₂ s‖) volume 0 β)
    (href : ∀ B : Bath, Z_bath B ≠ 0 ∧ ‖N_bath B / Z_bath B‖ ≤ 1)
    (hkb : ∀ B₁ B₂ : Bath, ∃ I_N I_Z : ℕ → ℂ,
      N_bath B₂ - N_bath B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1)) ∧
      Z_bath B₂ - Z_bath B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_N n‖ ≤ ‖Z_bath B₁‖ * (C_kb * (∫ s in (0 : ℝ)..β, ‖ker B₂ s - ker B₁ s‖)) ^ n) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_Z n‖ ≤ ‖Z_bath B₁‖ * (C_kb * (∫ s in (0 : ℝ)..β, ‖ker B₂ s - ker B₁ s‖)) ^ n))
    -- Discrete reference bath approximating K_cont to error ε_disc
    (B_ref : Bath) (ε_disc : ℝ)
    (hB_ref : BosonKernelApproxL1 (ker B_ref) K_cont β ε_disc)
    (hε_small : (1 / 2 : ℝ) * (C_kb * ε_disc) < 1 / 4)
    (hε_budget : 2 * C_kb * ε_disc ≤ δ / 2)
    -- Theorem 9(b) algorithm hypotheses against B_ref at target accuracy δ / 2
    (N_quad Z_quad : ℂ) (I_N I_Z : ℕ → ℂ) (E_imag : ℝ)
    (hE0 : 0 ≤ E_imag) (hE_half : (1 / 2 : ℝ) * E_imag ≤ 1 / 4)
    (hE_budget : 2 * E_imag ≤ (δ / 2) / 3)
    (hN_ser : N_quad - N_bath B_ref =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1))
    (hZ_ser : Z_quad - Z_bath B_ref =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1))
    (hIN : ∀ n : ℕ, 1 ≤ n → ‖I_N n‖ ≤ ‖Z_bath B_ref‖ * E_imag ^ n)
    (hIZ : ∀ n : ℕ, 1 ≤ n → ‖I_Z n‖ ≤ ‖Z_bath B_ref‖ * E_imag ^ n)
    (Φ : ℝ → ℂ) (G_trunc G_alg : ℂ) (Z_tilde B_left B_right : ℝ)
    (hZt : 0 < Z_tilde) (hBl : 0 ≤ B_left) (hBr : 0 ≤ B_right)
    (hduhamel : (G_trunc - N_quad / Z_quad) * (Z_tilde : ℂ) = - ∫ u in (0 : ℝ)..β, Φ u)
    (hint_l : IntervalIntegrable Φ volume 0 (β / 2))
    (hint_r : IntervalIntegrable Φ volume (β / 2) β)
    (hbd_l : ∀ u ∈ Set.uIoc (0 : ℝ) (β / 2), ‖Φ u‖ ≤ B_left * Z_tilde)
    (hbd_r : ∀ u ∈ Set.uIoc (β / 2) β, ‖Φ u‖ ≤ B_right * Z_tilde)
    (hduhamel_budget : (β / 2) * (B_left + B_right) ≤ (δ / 2) / 3)
    (hnum_err : ‖G_alg - G_trunc‖ ≤ (δ / 2) / 3)
    (C_M C_K C_alg T_stat : ℝ) (p q : ℕ)
    (hCK : 0 ≤ C_K) (hCalg : 0 ≤ C_alg)
    (hM_bound : (M : ℝ) ≤ C_M * (Real.log X_eq) ^ 2)
    (hK_bound : ∀ m : Fin M, ((K m + 1 : ℕ) : ℝ) ≤ X_eq ^ C_K)
    (hT_stat : T_stat ≤
      C_alg * (((d_imp : ℝ) * (∏ m : Fin M, ((K m + 1 : ℕ) : ℝ))) ^ p) *
        (1 + Λ_imp + ℓ_d) ^ q) :
    let C_exp : ℝ := (p : ℝ) * (Real.log (d_imp : ℝ) + C_M * C_K)
    ∃! c_s : ℂ, IsBosonThermalContCorr K_cont β ker N_bath Z_bath c_s ∧
      0 < r ∧ Z_quad ≠ 0 ∧ ‖G_alg - c_s‖ ≤ δ ∧
      T_stat ≤ (2 : ℝ) ^ ((C_exp / Real.log 2) * (Real.log X_eq) ^ 3) *
        (C_alg * (1 + Λ_imp + ℓ_d) ^ q) := by
  intro C_exp
  obtain ⟨c_s, hc_s, hc_uniq⟩ :=
    boson_continuum_thermal_limit_exists K_cont β C_kb (le_of_lt hβ) hCkb ker N_bath Z_bath
      hex hint href hkb
  have hcont_bd := boson_thermal_discrete_to_cont_bound (le_of_lt hβ) hCkb hex hint href hkb
    hc_s B_ref ε_disc hB_ref hε_small
  have h9b := theorem_nine_boson_static r β Λ_imp ℓ_d (δ / 2) X_eq d_imp M K
    hr hβ hΛ_imp hℓ (by positivity) hX hd
    (N_bath B_ref) (Z_bath B_ref) N_quad Z_quad I_N I_Z E_imag
    (href B_ref).1 hE0 hE_half hE_budget (href B_ref).2 hN_ser hZ_ser hIN hIZ
    Φ G_trunc G_alg Z_tilde B_left B_right hZt hBl hBr hduhamel hint_l hint_r
    hbd_l hbd_r hduhamel_budget hnum_err
    C_M C_K C_alg T_stat p q hCK hCalg hM_bound hK_bound hT_stat
  have herr_tot : ‖G_alg - c_s‖ ≤ δ := by
    calc ‖G_alg - c_s‖
        = ‖(G_alg - N_bath B_ref / Z_bath B_ref) + (N_bath B_ref / Z_bath B_ref - c_s)‖ := by
            congr 1; ring
      _ ≤ ‖G_alg - N_bath B_ref / Z_bath B_ref‖ + ‖N_bath B_ref / Z_bath B_ref - c_s‖ :=
            norm_add_le _ _
      _ ≤ δ / 2 + δ / 2 := by linarith [h9b.2.2.1, hcont_bd, hε_budget]
      _ = δ := add_halves δ
  have hcost_two :
      T_stat ≤ (2 : ℝ) ^ ((C_exp / Real.log 2) * (Real.log X_eq) ^ 3) *
        (C_alg * (1 + Λ_imp + ℓ_d) ^ q) := by
    have hpow := exp_eq_two_rpow (C_exp * (Real.log X_eq) ^ 3)
    have hrw : C_exp * (Real.log X_eq) ^ 3 / Real.log 2 =
        (C_exp / Real.log 2) * (Real.log X_eq) ^ 3 := by ring
    rw [hrw] at hpow
    rw [← hpow]
    exact h9b.2.2.2.2
  exact ⟨c_s, ⟨hc_s, h9b.1, h9b.2.1, herr_tot, hcost_two⟩, fun c' hc' => hc_uniq c' hc'.1⟩

/-- **Theorem 9(c) Continuum Closure (Correlated Real-Time Ohmic & Super-Ohmic `r ≥ 1`):**
Combines `boson_continuum_thermal_limit_exists`, `boson_thermal_discrete_to_cont_bound`, and
`theorem_nine_boson_correlated_ohmic` (`BosonCorrelatedTheorem.lean`):
there exists a **unique** continuum correlated bosonic correlator `c_c`, and the finite-dimensional
truncated algorithm computes `c_c` to total error `≤ δ` in time
`2^{O(log³ X)} · poly(Λ_imp, ℓ_d)`. -/
theorem theorem_nine_c_continuum_closure {Bath : Type*}
    (K_cont : ℝ → ℂ) (L_c C_kb : ℝ) (hL : 0 ≤ L_c) (hCkb : 0 < C_kb)
    (ker : Bath → ℝ → ℂ) (N_bath Z_bath : Bath → ℂ)
    (J : ℝ → ℝ) (C_J r a β t Λ_imp ℓ_d δ X : ℝ)
    (hCJ : 0 ≤ C_J) (hr : 1 ≤ r) (ha : 0 < a) (hβ : 0 < β) (ht : 0 ≤ t)
    (hΛ_imp : 0 ≤ Λ_imp) (hℓ : 0 ≤ ℓ_d) (hδ : 0 < δ)
    (hX : Real.exp 1 ≤ X) (htX : 1 + t ≤ X) (hδX : 16 / δ ≤ X)
    (hJ_meas : AEStronglyMeasurable J (volume.restrict (Set.Ioi (0 : ℝ))))
    (hJ_nn : ∀ x : ℝ, 0 < x → 0 ≤ J x)
    (hJ_bound : ∀ x : ℝ, 0 < x → J x ≤ C_J * min (x ^ r) (x ^ (-(1 + a))))
    -- Continuum-limit hypotheses (Kadanoff–Baym contour stability)
    (hex : ∀ ε > 0, ∃ B : Bath, BosonKernelApproxL1 (ker B) K_cont L_c ε)
    (hint : ∀ B₁ B₂ : Bath, IntervalIntegrable (fun s : ℝ => ‖ker B₁ s - ker B₂ s‖) volume 0 L_c)
    (href : ∀ B : Bath, Z_bath B ≠ 0 ∧ ‖N_bath B / Z_bath B‖ ≤ 1)
    (hkb : ∀ B₁ B₂ : Bath, ∃ I_N I_Z : ℕ → ℂ,
      N_bath B₂ - N_bath B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1)) ∧
      Z_bath B₂ - Z_bath B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_N n‖ ≤ ‖Z_bath B₁‖ * (C_kb * (∫ s in (0 : ℝ)..L_c, ‖ker B₂ s - ker B₁ s‖)) ^ n) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_Z n‖ ≤ ‖Z_bath B₁‖ * (C_kb * (∫ s in (0 : ℝ)..L_c, ‖ker B₂ s - ker B₁ s‖)) ^ n))
    -- Discrete reference bath approximating K_cont to error ε_disc
    (B_ref : Bath) (ε_disc : ℝ)
    (hB_ref : BosonKernelApproxL1 (ker B_ref) K_cont L_c ε_disc)
    (hε_small : (1 / 2 : ℝ) * (C_kb * ε_disc) < 1 / 4)
    (hε_budget : 2 * C_kb * ε_disc ≤ δ / 2)
    -- Theorem 9(c) algorithm hypotheses against B_ref at target accuracy δ / 2
    (N_mix Z_mix : ℂ) (I_N I_Z : ℕ → ℂ) (E_mix : ℝ)
    (hEm0 : 0 ≤ E_mix) (hEm_half : (1 / 2 : ℝ) * E_mix ≤ 1 / 4)
    (hEm_budget : 2 * E_mix ≤ (δ / 2) / 8)
    (hN_ser : N_mix - N_bath B_ref =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1))
    (hZ_ser : Z_mix - Z_bath B_ref =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1))
    (hIN : ∀ n : ℕ, 1 ≤ n → ‖I_N n‖ ≤ ‖Z_bath B_ref‖ * E_mix ^ n)
    (hIZ : ∀ n : ℕ, 1 ≤ n → ‖I_Z n‖ ≤ ‖Z_bath B_ref‖ * E_mix ^ n)
    (T_exact T_imag T_real T_alg : ℕ → ℂ)
    (hsum_eq : N_mix / Z_mix = ∑' n : ℕ, T_exact n)
    (hT_bound : ∀ n : ℕ,
      ‖T_exact n‖ ≤
        (2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x))) ^ n / (n.factorial : ℝ))
    (ε_imag ε_real ε_step : ℝ)
    (hε_imag : ε_imag ≤
      ((δ / 2) / 4) * Real.exp (-(2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x)))))
    (hε_real : ε_real ≤
      ((δ / 2) / 4) * Real.exp (-(2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x)))))
    (hε_step : ε_step ≤
      ((δ / 2) / 4) * Real.exp (-(2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x)))))
    (hT_imag : ∀ n : ℕ, ‖T_imag n - T_exact n‖ ≤
      ((2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x))) ^ n / (n.factorial : ℝ)) * ε_imag)
    (hT_real : ∀ n : ℕ, ‖T_real n - T_imag n‖ ≤
      ((2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x))) ^ n / (n.factorial : ℝ)) * ε_real)
    (hT_alg : ∀ n : ℕ, ‖T_alg n - T_real n‖ ≤
      ((2 * (∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x))) ^ n / (n.factorial : ℝ)) * ε_step)
    (M M_mix d_imp K : ℕ) (C_M C_K C_poly T_tot : ℝ) (q : ℕ)
    (hCM : 0 ≤ C_M) (hCK : 0 ≤ C_K) (hCpoly : 0 ≤ C_poly)
    (hM_bound : (M : ℝ) ≤ C_M * (Real.log X) ^ 2)
    (hMmix_bound : (M_mix : ℝ) ≤ C_M * (Real.log X) ^ 2)
    (hK_bound : ((K + 1 : ℕ) : ℝ) ≤ X ^ C_K)
    (hT_tot :
      let Λ_tilde := ∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x)
      let n_star : ℕ := ⌈2 * Real.exp 1 * (2 * Λ_tilde) + Real.log (8 / (δ / 2))⌉₊
      T_tot ≤
        (((M_mix + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star * (d_imp : ℝ) ^ 2 *
          ((K + 1 : ℕ) : ℝ) ^ (2 * M)) * (C_poly * (1 + Λ_imp + ℓ_d) ^ q)) :
    let Λ_tilde := ∫ x in Set.Ioi (0 : ℝ), (J x / x) * min t (1 / x)
    let C_1 := C_J * (1 + 1 / a)
    let C_n := 8 * Real.exp 1 * C_1 + 2
    let C_tot := C_n * (C_M + 3) + 2 * Real.log (d_imp : ℝ) + 2 * C_M * C_K
    let n_star : ℕ := ⌈2 * Real.exp 1 * (2 * Λ_tilde) + Real.log (8 / (δ / 2))⌉₊
    let G_alg : ℂ := ∑ n ∈ Finset.range (n_star + 1), T_alg n
    ∃! c_c : ℂ, IsBosonThermalContCorr K_cont L_c ker N_bath Z_bath c_c ∧
      Z_mix ≠ 0 ∧ ‖G_alg - c_c‖ ≤ δ ∧
      T_tot ≤ (2 : ℝ) ^ ((C_tot / Real.log 2) * (Real.log X) ^ 3) *
        (C_poly * (1 + Λ_imp + ℓ_d) ^ q) := by
  intro Λ_tilde C_1 C_n C_tot n_star G_alg
  obtain ⟨c_c, hc_c, hc_uniq⟩ :=
    boson_continuum_thermal_limit_exists K_cont L_c C_kb hL hCkb ker N_bath Z_bath
      hex hint href hkb
  have hcont_bd := boson_thermal_discrete_to_cont_bound hL hCkb hex hint href hkb
    hc_c B_ref ε_disc hB_ref hε_small
  have hδX' : 8 / (δ / 2) ≤ X := by
    have heq : 8 / (δ / 2) = 16 / δ := by field_simp [ne_of_gt hδ]; ring
    linarith
  have h9c := theorem_nine_boson_correlated_ohmic
    J C_J r a β t Λ_imp ℓ_d (δ / 2) X
    hCJ hr ha hβ ht hΛ_imp hℓ (by positivity) hX htX hδX'
    hJ_meas hJ_nn hJ_bound
    (N_bath B_ref) (Z_bath B_ref) N_mix Z_mix I_N I_Z E_mix
    (href B_ref).1 hEm0 hEm_half hEm_budget (href B_ref).2 hN_ser hZ_ser hIN hIZ
    T_exact T_imag T_real T_alg trivial hsum_eq hT_bound
    ε_imag ε_real ε_step hε_imag hε_real hε_step hT_imag hT_real hT_alg
    M M_mix d_imp K C_M C_K C_poly T_tot q
    hCM hCK hCpoly hM_bound hMmix_bound hK_bound hT_tot
  have h9c_err : ‖G_alg - N_bath B_ref / Z_bath B_ref‖ ≤ δ / 2 := h9c.2.2.2.2.2.1
  have herr_tot : ‖G_alg - c_c‖ ≤ δ := by
    calc ‖G_alg - c_c‖
        = ‖(G_alg - N_bath B_ref / Z_bath B_ref) + (N_bath B_ref / Z_bath B_ref - c_c)‖ := by
            congr 1; ring
      _ ≤ ‖G_alg - N_bath B_ref / Z_bath B_ref‖ + ‖N_bath B_ref / Z_bath B_ref - c_c‖ :=
            norm_add_le _ _
      _ ≤ δ / 2 + δ / 2 := by linarith [h9c_err, hcont_bd, hε_budget]
      _ = δ := add_halves δ
  have hcost_two :
      T_tot ≤ (2 : ℝ) ^ ((C_tot / Real.log 2) * (Real.log X) ^ 3) *
        (C_poly * (1 + Λ_imp + ℓ_d) ^ q) := by
    have hpow := exp_eq_two_rpow (C_tot * (Real.log X) ^ 3)
    have hrw : C_tot * (Real.log X) ^ 3 / Real.log 2 =
        (C_tot / Real.log 2) * (Real.log X) ^ 3 := by ring
    rw [hrw] at hpow
    rw [← hpow]
    exact h9c.2.2.2.2.2.2
  exact ⟨c_c, ⟨hc_c, h9c.2.1, herr_tot, hcost_two⟩, fun c' hc' => hc_uniq c' hc'.1⟩

/-- **Unified Theorem 9(a)–(c) Continuum Closure (`theorem_nine_continuum_closure`):**
Assembles all three regimes of Theorem 9—(a) factorized thermal quench, (b) static / imaginary-time
correlators for all `r > 0`, and (c) correlated real-time Ohmic / super-Ohmic dynamics (`r ≥ 1`)—
showing that in every regime:
1. the continuum bosonic correlator exists and is **unique** as `L¹` kernel error `ε → 0`,
2. the finite-dimensional truncated algorithm computes the unique continuum correlator to error
   `≤ δ`, and
3. the runtime is bounded by `2^{O(log³ X)} · poly(Λ_imp, ℓ_d)`. -/
theorem theorem_nine_continuum_closure
    {BathQ BathS BathC : Type*}
    -- (a) Factorized quench parameters
    (K_q : ℝ → ℂ) (ker_q : BathQ → ℝ → ℂ) (corr_q : BathQ → ℂ)
    (β_q t_q δ_q Λ_q ℓ_q : ℝ)
    (err_d err_r err_tr err_st : ℝ)
    (G_q : ℂ) (B_q : BathQ) (ε_q : ℝ)
    (CM_q CK_q Cmat_q Cst_q CstX_q : ℝ)
    (M_q K_q_cut d_q pmat_q pΛ_q pℓ_q : ℕ) (cost_q : ℝ)
    (hβq : 0 < β_q) (htq : 0 ≤ t_q) (hδq0 : 0 < δ_q) (hδq1 : δ_q ≤ 1)
    (hΛq : 0 ≤ Λ_q) (hℓq : 0 ≤ ℓ_q) (hdq : 1 ≤ d_q)
    (hCMq : 0 ≤ CM_q) (hCKq : 0 ≤ CK_q) (hCmatq : 0 ≤ Cmat_q)
    (hCstq : 0 ≤ Cst_q) (hCstXq : 0 ≤ CstX_q)
    (hex_q : ∀ ε > 0, ∃ B : BathQ, BosonKernelApproxL1 (ker_q B) K_q t_q ε)
    (hint_q : ∀ B₁ B₂ : BathQ, IntervalIntegrable (fun s : ℝ => ‖ker_q B₁ s - ker_q B₂ s‖) volume 0 t_q)
    (hfv_q : ∀ B₁ B₂ : BathQ, ∃ a : ℕ → ℂ,
      corr_q B₁ - corr_q B₂ = (∑' n : ℕ, a (n + 1)) ∧
        ∀ n : ℕ, ‖a n‖ ≤
          (1 / (n.factorial : ℝ)) *
            (2 * (1 + t_q ^ 2) * (∫ s in (0 : ℝ)..t_q, ‖ker_q B₁ s - ker_q B₂ s‖)) ^ n)
    (hBq : BosonKernelApproxL1 (ker_q B_q) K_q t_q ε_q)
    (hεq : ε_q ≤ δ_q / (16 * (1 + t_q ^ 2)))
    (hXq : Real.exp 1 ≤ (1 + 1 / β_q) * (1 + t_q) / δ_q)
    (hGq_err : ‖G_q - corr_q B_q‖ ≤ err_d + err_r + err_tr + err_st)
    (hed : err_d ≤ δ_q / 8) (her : err_r ≤ δ_q / 8)
    (hetr : err_tr ≤ δ_q / 8) (hest : err_st ≤ δ_q / 8)
    (hMq : (M_q : ℝ) ≤ CM_q * (Real.log ((1 + 1 / β_q) * (1 + t_q) / δ_q)) ^ 2)
    (hKq : ((K_q_cut + 1 : ℕ) : ℝ) ≤ Real.exp (CK_q * Real.log ((1 + 1 / β_q) * (1 + t_q) / δ_q)))
    (hcostq : cost_q ≤
      (Cst_q * (1 + Λ_q) ^ pΛ_q * (1 + ℓ_q) ^ pℓ_q *
        ((1 + 1 / β_q) * (1 + t_q) / δ_q) ^ CstX_q) *
      (Cmat_q * ((d_q : ℝ) ^ 2 * ((K_q_cut + 1 : ℕ) : ℝ) ^ (2 * M_q)) ^ pmat_q))
    -- (b) Static / imaginary-time parameters
    (K_s : ℝ → ℂ) (Ckb_s : ℝ) (hCkbs : 0 < Ckb_s)
    (ker_s : BathS → ℝ → ℂ) (N_s Z_s : BathS → ℂ)
    (r_s β_s Λ_s ℓ_s δ_s X_s : ℝ) (d_s M_s : ℕ) (K_s_cut : Fin M_s → ℕ)
    (hrs : 0 < r_s) (hβs : 0 < β_s) (hΛs : 0 ≤ Λ_s) (hℓs : 0 ≤ ℓ_s)
    (hδs : 0 < δ_s) (hXs : Real.exp 1 ≤ X_s) (hds : 1 ≤ d_s)
    (hex_s : ∀ ε > 0, ∃ B : BathS, BosonKernelApproxL1 (ker_s B) K_s β_s ε)
    (hint_s : ∀ B₁ B₂ : BathS, IntervalIntegrable (fun s : ℝ => ‖ker_s B₁ s - ker_s B₂ s‖) volume 0 β_s)
    (href_s : ∀ B : BathS, Z_s B ≠ 0 ∧ ‖N_s B / Z_s B‖ ≤ 1)
    (hkb_s : ∀ B₁ B₂ : BathS, ∃ I_N I_Z : ℕ → ℂ,
      N_s B₂ - N_s B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1)) ∧
      Z_s B₂ - Z_s B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_N n‖ ≤ ‖Z_s B₁‖ * (Ckb_s * (∫ s in (0 : ℝ)..β_s, ‖ker_s B₂ s - ker_s B₁ s‖)) ^ n) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_Z n‖ ≤ ‖Z_s B₁‖ * (Ckb_s * (∫ s in (0 : ℝ)..β_s, ‖ker_s B₂ s - ker_s B₁ s‖)) ^ n))
    (B_s : BathS) (ε_s : ℝ)
    (hBs : BosonKernelApproxL1 (ker_s B_s) K_s β_s ε_s)
    (hεs_sm : (1 / 2 : ℝ) * (Ckb_s * ε_s) < 1 / 4)
    (hεs_bd : 2 * Ckb_s * ε_s ≤ δ_s / 2)
    (Nq_s Zq_s : ℂ) (IN_s IZ_s : ℕ → ℂ) (E_s : ℝ)
    (hEs0 : 0 ≤ E_s) (hEsh : (1 / 2 : ℝ) * E_s ≤ 1 / 4) (hEsb : 2 * E_s ≤ (δ_s / 2) / 3)
    (hNs_ser : Nq_s - N_s B_s =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * IN_s (k + 1))
    (hZs_ser : Zq_s - Z_s B_s =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * IZ_s (k + 1))
    (hINs : ∀ n : ℕ, 1 ≤ n → ‖IN_s n‖ ≤ ‖Z_s B_s‖ * E_s ^ n)
    (hIZs : ∀ n : ℕ, 1 ≤ n → ‖IZ_s n‖ ≤ ‖Z_s B_s‖ * E_s ^ n)
    (Φ_s : ℝ → ℂ) (Gtr_s G_s : ℂ) (Zt_s Bl_s Br_s : ℝ)
    (hZts : 0 < Zt_s) (hBls : 0 ≤ Bl_s) (hBrs : 0 ≤ Br_s)
    (hduh_s : (Gtr_s - Nq_s / Zq_s) * (Zt_s : ℂ) = - ∫ u in (0 : ℝ)..β_s, Φ_s u)
    (hintl_s : IntervalIntegrable Φ_s volume 0 (β_s / 2))
    (hintr_s : IntervalIntegrable Φ_s volume (β_s / 2) β_s)
    (hbdl_s : ∀ u ∈ Set.uIoc (0 : ℝ) (β_s / 2), ‖Φ_s u‖ ≤ Bl_s * Zt_s)
    (hbdr_s : ∀ u ∈ Set.uIoc (β_s / 2) β_s, ‖Φ_s u‖ ≤ Br_s * Zt_s)
    (hduhb_s : (β_s / 2) * (Bl_s + Br_s) ≤ (δ_s / 2) / 3)
    (hnum_s : ‖G_s - Gtr_s‖ ≤ (δ_s / 2) / 3)
    (CM_s CK_s Calg_s cost_s : ℝ) (p_s q_s : ℕ)
    (hCKs : 0 ≤ CK_s) (hCalgs : 0 ≤ Calg_s)
    (hMs_bd : (M_s : ℝ) ≤ CM_s * (Real.log X_s) ^ 2)
    (hKs_bd : ∀ m : Fin M_s, ((K_s_cut m + 1 : ℕ) : ℝ) ≤ X_s ^ CK_s)
    (hcosts : cost_s ≤
      Calg_s * (((d_s : ℝ) * (∏ m : Fin M_s, ((K_s_cut m + 1 : ℕ) : ℝ))) ^ p_s) *
        (1 + Λ_s + ℓ_s) ^ q_s)
    -- (c) Correlated real-time Ohmic / super-Ohmic parameters
    (K_c : ℝ → ℂ) (L_c Ckb_c : ℝ) (hLc : 0 ≤ L_c) (hCkbc : 0 < Ckb_c)
    (ker_c : BathC → ℝ → ℂ) (N_c Z_c : BathC → ℂ)
    (J_c : ℝ → ℝ) (CJ_c r_c a_c β_c t_c Λ_c ℓ_c δ_c X_c : ℝ)
    (hCJc : 0 ≤ CJ_c) (hrc : 1 ≤ r_c) (hac : 0 < a_c) (hβc : 0 < β_c) (htc : 0 ≤ t_c)
    (hΛc : 0 ≤ Λ_c) (hℓc : 0 ≤ ℓ_c) (hδc : 0 < δ_c)
    (hXc : Real.exp 1 ≤ X_c) (htXc : 1 + t_c ≤ X_c) (hδXc : 16 / δ_c ≤ X_c)
    (hJ_meas : AEStronglyMeasurable J_c (volume.restrict (Set.Ioi (0 : ℝ))))
    (hJ_nn : ∀ x : ℝ, 0 < x → 0 ≤ J_c x)
    (hJ_bd : ∀ x : ℝ, 0 < x → J_c x ≤ CJ_c * min (x ^ r_c) (x ^ (-(1 + a_c))))
    (hex_c : ∀ ε > 0, ∃ B : BathC, BosonKernelApproxL1 (ker_c B) K_c L_c ε)
    (hint_c : ∀ B₁ B₂ : BathC, IntervalIntegrable (fun s : ℝ => ‖ker_c B₁ s - ker_c B₂ s‖) volume 0 L_c)
    (href_c : ∀ B : BathC, Z_c B ≠ 0 ∧ ‖N_c B / Z_c B‖ ≤ 1)
    (hkb_c : ∀ B₁ B₂ : BathC, ∃ I_N I_Z : ℕ → ℂ,
      N_c B₂ - N_c B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1)) ∧
      Z_c B₂ - Z_c B₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_N n‖ ≤ ‖Z_c B₁‖ * (Ckb_c * (∫ s in (0 : ℝ)..L_c, ‖ker_c B₂ s - ker_c B₁ s‖)) ^ n) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖I_Z n‖ ≤ ‖Z_c B₁‖ * (Ckb_c * (∫ s in (0 : ℝ)..L_c, ‖ker_c B₂ s - ker_c B₁ s‖)) ^ n))
    (B_c : BathC) (ε_c : ℝ)
    (hBc : BosonKernelApproxL1 (ker_c B_c) K_c L_c ε_c)
    (hεc_sm : (1 / 2 : ℝ) * (Ckb_c * ε_c) < 1 / 4)
    (hεc_bd : 2 * Ckb_c * ε_c ≤ δ_c / 2)
    (Nm_c Zm_c : ℂ) (IN_c IZ_c : ℕ → ℂ) (Em_c : ℝ)
    (hEmc0 : 0 ≤ Em_c) (hEmch : (1 / 2 : ℝ) * Em_c ≤ 1 / 4) (hEmcb : 2 * Em_c ≤ (δ_c / 2) / 8)
    (hNc_ser : Nm_c - N_c B_c =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * IN_c (k + 1))
    (hZc_ser : Zm_c - Z_c B_c =
      ∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * IZ_c (k + 1))
    (hINc : ∀ n : ℕ, 1 ≤ n → ‖IN_c n‖ ≤ ‖Z_c B_c‖ * Em_c ^ n)
    (hIZc : ∀ n : ℕ, 1 ≤ n → ‖IZ_c n‖ ≤ ‖Z_c B_c‖ * Em_c ^ n)
    (Tex_c Tim_c Tre_c Talg_c : ℕ → ℂ)
    (hsum_c : Nm_c / Zm_c = ∑' n : ℕ, Tex_c n)
    (hTbd_c : ∀ n : ℕ,
      ‖Tex_c n‖ ≤
        (2 * (∫ x in Set.Ioi (0 : ℝ), (J_c x / x) * min t_c (1 / x))) ^ n / (n.factorial : ℝ))
    (εim_c εre_c εst_c : ℝ)
    (hεim_c : εim_c ≤
      ((δ_c / 2) / 4) * Real.exp (-(2 * (∫ x in Set.Ioi (0 : ℝ), (J_c x / x) * min t_c (1 / x)))))
    (hεre_c : εre_c ≤
      ((δ_c / 2) / 4) * Real.exp (-(2 * (∫ x in Set.Ioi (0 : ℝ), (J_c x / x) * min t_c (1 / x)))))
    (hεst_c : εst_c ≤
      ((δ_c / 2) / 4) * Real.exp (-(2 * (∫ x in Set.Ioi (0 : ℝ), (J_c x / x) * min t_c (1 / x)))))
    (hTim_c : ∀ n : ℕ, ‖Tim_c n - Tex_c n‖ ≤
      ((2 * (∫ x in Set.Ioi (0 : ℝ), (J_c x / x) * min t_c (1 / x))) ^ n / (n.factorial : ℝ)) * εim_c)
    (hTre_c : ∀ n : ℕ, ‖Tre_c n - Tim_c n‖ ≤
      ((2 * (∫ x in Set.Ioi (0 : ℝ), (J_c x / x) * min t_c (1 / x))) ^ n / (n.factorial : ℝ)) * εre_c)
    (hTalg_c : ∀ n : ℕ, ‖Talg_c n - Tre_c n‖ ≤
      ((2 * (∫ x in Set.Ioi (0 : ℝ), (J_c x / x) * min t_c (1 / x))) ^ n / (n.factorial : ℝ)) * εst_c)
    (M_c Mmix_c d_c K_c_cut : ℕ) (CM_c CK_c Cpoly_c cost_c : ℝ) (q_c : ℕ)
    (hCMc : 0 ≤ CM_c) (hCKc : 0 ≤ CK_c) (hCpolyc : 0 ≤ Cpoly_c)
    (hMc_bd : (M_c : ℝ) ≤ CM_c * (Real.log X_c) ^ 2)
    (hMmix_bd : (Mmix_c : ℝ) ≤ CM_c * (Real.log X_c) ^ 2)
    (hKc_bd : ((K_c_cut + 1 : ℕ) : ℝ) ≤ X_c ^ CK_c)
    (hcostc :
      let Λ_tilde := ∫ x in Set.Ioi (0 : ℝ), (J_c x / x) * min t_c (1 / x)
      let n_star : ℕ := ⌈2 * Real.exp 1 * (2 * Λ_tilde) + Real.log (8 / (δ_c / 2))⌉₊
      cost_c ≤
        (((Mmix_c + 1 : ℕ) : ℝ) ^ n_star * (2 : ℝ) ^ n_star * (d_c : ℝ) ^ 2 *
          ((K_c_cut + 1 : ℕ) : ℝ) ^ (2 * M_c)) * (Cpoly_c * (1 + Λ_c + ℓ_c) ^ q_c)) :
    let X_q : ℝ := (1 + 1 / β_q) * (1 + t_q) / δ_q
    let Cexp_q : ℝ := CstX_q + (pmat_q : ℝ) * (2 * Real.log (d_q : ℝ) + 2 * CM_q * CK_q)
    let Cexp_s : ℝ := (p_s : ℝ) * (Real.log (d_s : ℝ) + CM_s * CK_s)
    let Λ_tilde := ∫ x in Set.Ioi (0 : ℝ), (J_c x / x) * min t_c (1 / x)
    let Ctot_c := (8 * Real.exp 1 * (CJ_c * (1 + 1 / a_c)) + 2) * (CM_c + 3) +
      2 * Real.log (d_c : ℝ) + 2 * CM_c * CK_c
    let n_star : ℕ := ⌈2 * Real.exp 1 * (2 * Λ_tilde) + Real.log (8 / (δ_c / 2))⌉₊
    let G_c : ℂ := ∑ n ∈ Finset.range (n_star + 1), Talg_c n
    (∃! c_q : ℂ, IsBosonQuenchContCorr K_q t_q ker_q corr_q c_q ∧
      ‖G_q - c_q‖ ≤ δ_q ∧
      cost_q ≤ (Cst_q * Cmat_q) * (2 : ℝ) ^ ((Cexp_q / Real.log 2) * (Real.log X_q) ^ 3) *
        (1 + Λ_q) ^ pΛ_q * (1 + ℓ_q) ^ pℓ_q) ∧
    (∃! c_s : ℂ, IsBosonThermalContCorr K_s β_s ker_s N_s Z_s c_s ∧
      0 < r_s ∧ Zq_s ≠ 0 ∧ ‖G_s - c_s‖ ≤ δ_s ∧
      cost_s ≤ (2 : ℝ) ^ ((Cexp_s / Real.log 2) * (Real.log X_s) ^ 3) *
        (Calg_s * (1 + Λ_s + ℓ_s) ^ q_s)) ∧
    (∃! c_c : ℂ, IsBosonThermalContCorr K_c L_c ker_c N_c Z_c c_c ∧
      Zm_c ≠ 0 ∧ ‖G_c - c_c‖ ≤ δ_c ∧
      cost_c ≤ (2 : ℝ) ^ ((Ctot_c / Real.log 2) * (Real.log X_c) ^ 3) *
        (Cpoly_c * (1 + Λ_c + ℓ_c) ^ q_c)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact theorem_nine_a_continuum_closure K_q ker_q corr_q β_q t_q δ_q Λ_q ℓ_q
      err_d err_r err_tr err_st G_q B_q ε_q CM_q CK_q Cmat_q Cst_q CstX_q
      M_q K_q_cut d_q pmat_q pΛ_q pℓ_q cost_q
      hβq htq hδq0 hδq1 hΛq hℓq hdq hCMq hCKq hCmatq hCstq hCstXq
      hex_q hint_q hfv_q hBq hεq hXq hGq_err hed her hetr hest hMq hKq hcostq
  · exact theorem_nine_b_continuum_closure K_s Ckb_s hCkbs ker_s N_s Z_s
      r_s β_s Λ_s ℓ_s δ_s X_s d_s M_s K_s_cut hrs hβs hΛs hℓs hδs hXs hds
      hex_s hint_s href_s hkb_s B_s ε_s hBs hεs_sm hεs_bd
      Nq_s Zq_s IN_s IZ_s E_s hEs0 hEsh hEsb hNs_ser hZs_ser hINs hIZs
      Φ_s Gtr_s G_s Zt_s Bl_s Br_s hZts hBls hBrs hduh_s hintl_s hintr_s
      hbdl_s hbdr_s hduhb_s hnum_s CM_s CK_s Calg_s cost_s p_s q_s
      hCKs hCalgs hMs_bd hKs_bd hcosts
  · exact theorem_nine_c_continuum_closure K_c L_c Ckb_c hLc hCkbc ker_c N_c Z_c
      J_c CJ_c r_c a_c β_c t_c Λ_c ℓ_c δ_c X_c
      hCJc hrc hac hβc htc hΛc hℓc hδc hXc htXc hδXc hJ_meas hJ_nn hJ_bd
      hex_c hint_c href_c hkb_c B_c ε_c hBc hεc_sm hεc_bd
      Nm_c Zm_c IN_c IZ_c Em_c hEmc0 hEmch hEmcb hNc_ser hZc_ser hINc hIZc
      Tex_c Tim_c Tre_c Talg_c hsum_c hTbd_c
      εim_c εre_c εst_c hεim_c hεre_c hεst_c hTim_c hTre_c hTalg_c
      M_c Mmix_c d_c K_c_cut CM_c CK_c Cpoly_c cost_c q_c
      hCMc hCKc hCpolyc hMc_bd hMmix_bd hKc_bd hcostc

/-- Concrete non-vacuous witness instantiating `boson_continuum_quench_limit_exists` and
`boson_continuum_thermal_limit_exists` on a concrete continuum bath kernel `K_cont(s) = exp(-s)`
with a nontrivial family of discrete approximations `K_n(s) = exp(-s) + 1 / (n + 1)` whose
correlators genuinely depend on `K_n` and converge to the unique continuum limit. -/
theorem theorem_nine_continuum_closure_witness :
    let K_cont : ℝ → ℂ := fun s => Complex.exp (-(s : ℂ))
    let ker : ℕ → ℝ → ℂ := fun n s => Complex.exp (-(s : ℂ)) + (1 / ((n : ℝ) + 1 : ℝ) : ℂ)
    let corr_q : ℕ → ℂ := fun n => (1 / 2 : ℂ) + (1 / ((n : ℝ) + 1 : ℝ) : ℂ)
    let N_th : ℕ → ℂ := fun n => (1 / 2 : ℂ) + (1 / 4 : ℂ) * (1 / ((n : ℝ) + 1 : ℝ) : ℂ)
    let Z_th : ℕ → ℂ := fun _ => (1 : ℂ)
    (∃! c_q : ℂ, IsBosonQuenchContCorr K_cont 1 ker corr_q c_q) ∧
      IsBosonQuenchContCorr K_cont 1 ker corr_q (1 / 2 : ℂ) ∧
      (∃! c_th : ℂ, IsBosonThermalContCorr K_cont 1 ker N_th Z_th c_th) ∧
      IsBosonThermalContCorr K_cont 1 ker N_th Z_th (1 / 2 : ℂ) := by
  intro K_cont ker corr_q N_th Z_th
  have hL1_diff : ∀ n : ℕ,
      (∫ s in (0 : ℝ)..1, ‖ker n s - K_cont s‖) = 1 / ((n : ℝ) + 1) := by
    intro n
    have hfun : (fun s : ℝ => ‖ker n s - K_cont s‖) = fun _ => 1 / ((n : ℝ) + 1) := by
      ext s
      simp only [ker, K_cont, add_sub_cancel_left]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hcast : (1 / ((n : ℝ) + 1 : ℝ) : ℂ) = (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    rw [hfun, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hL1_pair : ∀ n₁ n₂ : ℕ,
      (∫ s in (0 : ℝ)..1, ‖ker n₁ s - ker n₂ s‖) =
        |1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1)| := by
    intro n₁ n₂
    have hfun : (fun s : ℝ => ‖ker n₁ s - ker n₂ s‖) =
        fun _ => |1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1)| := by
      ext s
      have hsub : ker n₁ s - ker n₂ s =
          (((1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1) : ℝ) : ℂ)) := by
        simp only [ker]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    rw [hfun, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hex : ∀ ε > 0, ∃ n : ℕ, BosonKernelApproxL1 (ker n) K_cont 1 ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨n, ?_, ?_⟩
    · have hfun : (fun s : ℝ => ‖ker n s - K_cont s‖) = fun _ => 1 / ((n : ℝ) + 1) := by
        ext s
        simp only [ker, K_cont, add_sub_cancel_left]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hcast : (1 / ((n : ℝ) + 1 : ℝ) : ℂ) = (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by
          push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      rw [hfun]; exact intervalIntegrable_const
    · rw [hL1_diff n]
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hε).mp hn
      linarith
  have hint : ∀ n₁ n₂ : ℕ,
      IntervalIntegrable (fun s : ℝ => ‖ker n₁ s - ker n₂ s‖) volume 0 1 := by
    intro n₁ n₂
    have hfun : (fun s : ℝ => ‖ker n₁ s - ker n₂ s‖) =
        fun _ => |1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1)| := by
      ext s
      have hsub : ker n₁ s - ker n₂ s =
          (((1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1) : ℝ) : ℂ)) := by
        simp only [ker]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    rw [hfun]; exact intervalIntegrable_const
  have hfv : ∀ n₁ n₂ : ℕ, ∃ a : ℕ → ℂ,
      corr_q n₁ - corr_q n₂ = (∑' k : ℕ, a (k + 1)) ∧
        ∀ k : ℕ, ‖a k‖ ≤
          (1 / (k.factorial : ℝ)) *
            (2 * (1 + (1 : ℝ) ^ 2) * (∫ s in (0 : ℝ)..1, ‖ker n₁ s - ker n₂ s‖)) ^ k := by
    intro n₁ n₂
    refine ⟨fun k => if k = 1 then corr_q n₁ - corr_q n₂ else 0, ?_, ?_⟩
    · rw [tsum_eq_single 0]
      · simp
      · intro b hb; simp [hb]
    · intro k
      rw [hL1_pair n₁ n₂]
      cases k with
      | zero => simp
      | succ m =>
        cases m with
        | zero =>
          simp only [Nat.reduceAdd, ↓reduceIte, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
          have hsub : corr_q n₁ - corr_q n₂ =
              (((1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1) : ℝ) : ℂ)) := by
            simp only [corr_q]; push_cast; ring
          rw [hsub, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [abs_nonneg (1 / ((n₁ : ℝ) + 1) - 1 / ((n₂ : ℝ) + 1))]
        | succ m' =>
          simp
          positivity
  have hq_ex := boson_continuum_quench_limit_exists K_cont 1 zero_le_one ker corr_q hex hint hfv
  have hq_val : IsBosonQuenchContCorr K_cont 1 ker corr_q (1 / 2 : ℂ) := by
    intro κ hκ
    refine ⟨κ, hκ, fun n hn => ?_⟩
    have hsub : corr_q n - (1 / 2 : ℂ) = (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by
      simp only [corr_q]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 := hn.2
    rwa [hL1_diff n] at h2
  have href : ∀ n : ℕ, Z_th n ≠ 0 ∧ ‖N_th n / Z_th n‖ ≤ 1 := by
    intro n
    refine ⟨one_ne_zero, ?_⟩
    rw [div_one]
    have hval : N_th n = (((1 / 2 + (1 / 4) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) := by
      simp only [N_th]; push_cast; ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hkb : ∀ n₁ n₂ : ℕ, ∃ I_N I_Z : ℕ → ℂ,
      N_th n₂ - N_th n₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_N (k + 1)) ∧
      Z_th n₂ - Z_th n₁ =
        (∑' k : ℕ, ((-1 / 2 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * I_Z (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖I_N k‖ ≤ ‖Z_th n₁‖ * ((1 : ℝ) * (∫ s in (0 : ℝ)..1, ‖ker n₂ s - ker n₁ s‖)) ^ k) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖I_Z k‖ ≤ ‖Z_th n₁‖ * ((1 : ℝ) * (∫ s in (0 : ℝ)..1, ‖ker n₂ s - ker n₁ s‖)) ^ k) := by
    intro n₁ n₂
    refine ⟨fun k => if k = 1 then (-2 : ℂ) * (N_th n₂ - N_th n₁) else 0, fun _ => 0,
      ?_, ?_, ?_, ?_⟩
    · rw [tsum_eq_single 0]
      · simp; ring
      · intro b hb; simp [hb]
    · simp [Z_th]
    · intro k hk
      rw [hL1_pair n₂ n₁]
      cases k with
      | zero => omega
      | succ m =>
        cases m with
        | zero =>
          simp only [Nat.reduceAdd, ↓reduceIte, Z_th, norm_one, one_mul, pow_one]
          have hsub : (-2 : ℂ) * (N_th n₂ - N_th n₁) =
              ((((-1 / 2 : ℝ) * (1 / ((n₂ : ℝ) + 1) - 1 / ((n₁ : ℝ) + 1)) : ℝ) : ℂ)) := by
            simp only [N_th]; push_cast; ring
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hhalf : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
          rw [hhalf]
          linarith [abs_nonneg (1 / ((n₂ : ℝ) + 1) - 1 / ((n₁ : ℝ) + 1))]
        | succ m' =>
          simp
          positivity
    · intro k _; rw [hL1_pair n₂ n₁]; simp [Z_th]
  have hth_ex := boson_continuum_thermal_limit_exists K_cont 1 1 zero_le_one zero_lt_one
    ker N_th Z_th hex hint href hkb
  have hth_val : IsBosonThermalContCorr K_cont 1 ker N_th Z_th (1 / 2 : ℂ) := by
    intro κ hκ
    refine ⟨κ, hκ, fun n hn => ⟨one_ne_zero, ?_⟩⟩
    rw [div_one]
    have hsub : N_th n - (1 / 2 : ℂ) = (((1 / 4 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) := by
      simp only [N_th]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 := hn.2
    rw [hL1_diff n] at h2
    linarith
  exact ⟨hq_ex, hq_val, hth_ex, hth_val⟩

end ImpurityComplexity.BosonSemigroupLimit
