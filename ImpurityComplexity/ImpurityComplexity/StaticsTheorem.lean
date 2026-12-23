import ImpurityComplexity.DynamicsFromStatics
import ImpurityComplexity.BathSupport
import ImpurityComplexity.StaticsMajorana
import Mathlib.MeasureTheory.Measure.Basic

/-!
# Theorem 5 relative to an oracle for the statics

A Majorana frame for order `N` is a family of Majorana operators `γ` and a set `T` of them that
generates the impurity and the bath modes reached by `N` commutators. Then each static value
`Tr (ρ ad_H^k(A) B) / k!`, `k ≤ N`, is a combination of the `2 ^ |T|` thermal expectation values of
the monomials `γ_S`, `S ⊆ T`, with coefficients at most `Λ^k` (`statics_reduction`). From an oracle
that returns these expectation values to accuracy `δ'` with `2^|T| δ' 6^(N+1) ≤ δ/2`, the correlator
follows to accuracy `δ` (`theorem_five_oracle`); a union bound covers a randomized oracle.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix Majorana MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ] [DecidableEq κ]

section Coef

variable [Nonempty n] {γ : κ → Matrix n n ℂ}

/-- The coefficient of `γ_S` is the infinite-temperature expectation value of `γ_S† X`. -/
lemma coef_eq_thermalAvg (S : Finset κ) (X : Matrix n n ℂ) :
    coef γ S X = thermalAvg 0 0 ((mono γ S)ᴴ * X) := by
  simp [coef, thermalAvg, heat_zero]

lemma norm_coef_le (hγ : IsMajorana γ) (S : Finset κ) (X : Matrix n n ℂ) : ‖coef γ S X‖ ≤ ‖X‖ := by
  rcases (norm_nonneg X).eq_or_lt with h | h
  · rw [norm_eq_zero.mp h.symm]; simp [coef]
  · rw [coef_eq_thermalAvg]
    refine norm_thermalAvg_le isHermitian_zero le_rfl h ?_
    have hu : ‖(mono γ S)ᴴ‖ ≤ 1 := norm_le_one_of_unitary (by
      rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp (hγ.mono_unitary S))
    calc ‖(mono γ S)ᴴ * X‖ ≤ ‖(mono γ S)ᴴ‖ * ‖X‖ := norm_mul_le _ _
      _ ≤ 1 * ‖X‖ := by gcongr
      _ = ‖X‖ := one_mul _

end Coef

/-- The coefficient of `γ_S` in `ad_H^k(A) B / k!`. -/
noncomputable def staticCoef (H A B : Matrix n n ℂ) (γ : κ → Matrix n n ℂ) (k : ℕ) (S : Finset κ) :
    ℂ :=
  coef γ S (((k.factorial : ℂ)⁻¹ • (ImpurityModel.adj H ^ k) A) * B)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

namespace ImpurityModel

variable (M : ImpurityModel (Matrix n n ℂ) V ι)

lemma krylov_mono {k N : ℕ} (h : k ≤ N) : M.krylov k ≤ M.krylov N :=
  Submodule.span_mono (by
    rintro _ ⟨⟨α, j⟩, rfl⟩
    exact ⟨(α, Fin.castLE h j), rfl⟩)

lemma cluster_mono {W W' : Submodule ℂ V} (h : W ≤ W') : M.cluster W ≤ M.cluster W' :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ (by
    rintro _ ⟨x, hx, e⟩
    exact ⟨x, h hx, e⟩))

lemma imp_le_cluster (W : Submodule ℂ V) : M.imp ≤ M.cluster W := fun _ h =>
  Algebra.subset_adjoin (Or.inl h)

end ImpurityModel

/-- A **Majorana frame** for order `N`: Majorana operators `γ`, indexed by a type of even
    cardinality, and a set `T` of them that generates the impurity and the bath modes reached by
    `N` commutators. -/
structure Frame (M : ImpurityModel (Matrix n n ℂ) V ι) (N : ℕ) (γ : κ → Matrix n n ℂ)
    (T : Finset κ) : Prop where
  majorana : IsMajorana γ
  even : Even (Fintype.card κ)
  cover : M.cluster (M.krylov N) ≤ Algebra.adjoin ℂ (γ '' (T : Set κ))

variable [Nonempty n] {M : ImpurityModel (Matrix n n ℂ) V ι} {N : ℕ} {γ : κ → Matrix n n ℂ}
  {T : Finset κ}

/-- The operators `ad_H^k(A) B / k!` lie in the span of the monomials of the frame. -/
lemma Frame.mem_monoSpan (hF : Frame M N γ T) {A B : Matrix n n ℂ} (hA : A ∈ M.imp)
    (hB : B ∈ M.imp) {k : ℕ} (hk : k ≤ N) :
    ((k.factorial : ℂ)⁻¹ • (ImpurityModel.adj M.H ^ k) A) * B ∈ monoSpan γ T := by
  refine hF.majorana.adjoin_le_monoSpan T (hF.cover ?_)
  have h1 := M.cluster_mono (M.krylov_mono hk) (M.nested_commutator_mem_cluster hA k)
  exact Subalgebra.mul_mem _ (Subalgebra.smul_mem _ h1 _) (M.imp_le_cluster _ hB)

/-- **Statics reduction.** For `k ≤ N` the static value `Tr (ρ ad_H^k(A) B) / k!` is a combination
    of the thermal expectation values of the `2 ^ |T|` monomials `γ_S`, `S ⊆ T`, with coefficients
    at most `Λ^k` and independent of `β`. -/
theorem statics_reduction (hF : Frame M N γ T) {Λi E : ℝ}
    (hHi : ‖M.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)‖ ≤ Λi / 2)
    (hE : ∀ x, ‖M.h x‖ ≤ E * ‖x‖) (hE0 : 0 ≤ E) {A B : Matrix n n ℂ} (hA : A ∈ M.imp)
    (hA1 : ‖A‖ ≤ 1) (hB : B ∈ M.imp) (hB1 : ‖B‖ ≤ 1) {k : ℕ} (hk : k ≤ N) :
    T.powerset.card = 2 ^ T.card ∧
    (∀ β : ℝ, staticValue M.H β A B k =
      ∑ S ∈ T.powerset, staticCoef M.H A B γ k S * thermalAvg M.H β (mono γ S)) ∧
    ∀ S, ‖staticCoef M.H A B γ k S‖ ≤
      max (Λi + 4 * ∑ α, ‖M.hyb α‖) (E + ∑ α, ‖M.hyb α‖) ^ k := by
  refine ⟨Finset.card_powerset T, fun β => ?_, fun S => ?_⟩
  · have h := hF.majorana.expansion hF.even (hF.mem_monoSpan hA hB hk)
    rw [staticValue, ← avgL_apply]
    conv_lhs => rw [h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul, avgL_apply, smul_eq_mul, staticCoef]
  · refine (norm_coef_le hF.majorana S _).trans ?_
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have h := M.nested_commutator_le hHi hE hE0 hA hA1 k
    calc _ ≤ ‖((k.factorial : ℂ)⁻¹ • (ImpurityModel.adj M.H ^ k) A)‖ * 1 :=
          (norm_mul_le _ _).trans (by gcongr)
      _ = (k.factorial : ℝ)⁻¹ * ‖(ImpurityModel.adj M.H ^ k) A‖ := by
          rw [mul_one, norm_smul, norm_inv, Complex.norm_natCast]
      _ ≤ (k.factorial : ℝ)⁻¹ * (k.factorial *
          max (Λi + 4 * ∑ α, ‖M.hyb α‖) (E + ∑ α, ‖M.hyb α‖) ^ k) := by gcongr
      _ = _ := by field_simp

/-- An **oracle for the statics**: for every Majorana monomial a number within `δ'` of its thermal
    expectation value. -/
structure StaticsOracle (H : Matrix n n ℂ) (β : ℝ) (γ : κ → Matrix n n ℂ) (δ' : ℝ) where
  query : Finset κ → ℂ
  err : ∀ S, ‖query S - thermalAvg H β (mono γ S)‖ ≤ δ'

/-- The estimate of the static value `c_k` from the answers of the oracle. -/
noncomputable def staticEst (H A B : Matrix n n ℂ) (γ : κ → Matrix n n ℂ) (T : Finset κ)
    (o : Finset κ → ℂ) (k : ℕ) : ℂ :=
  ∑ S ∈ T.powerset, staticCoef H A B γ k S * o S

/-- **Theorem 5 relative to an oracle for the statics.** With `N` as in `dynamics_from_statics` and
    oracle accuracy `δ'` with `2^|T| δ' 6^(N+1) ≤ δ/2`, the `2 ^ |T|` answers of the oracle,
    combined with the coefficients `staticCoef` and the weights, give `C_AB(t)` to accuracy `δ`. -/
theorem theorem_five_oracle (hH : M.H.IsHermitian) (hF : Frame M N γ T) {Λi E Λ : ℝ}
    (hHi : ‖M.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)‖ ≤ Λi / 2)
    (hE : ∀ x, ‖M.h x‖ ≤ E * ‖x‖) (hE0 : 0 ≤ E)
    (hΛdef : Λ = max (Λi + 4 * ∑ α, ‖M.hyb α‖) (E + ∑ α, ‖M.hyb α‖)) (hΛ : 0 < Λ) {β : ℝ}
    (hβ : 0 ≤ β) {A B : Matrix n n ℂ} (hA : A ∈ M.imp) (hA1 : ‖A‖ ≤ 1) (hB : B ∈ M.imp)
    (hB1 : ‖B‖ ≤ 1) {b ϑ : ℝ} (hb : b = β + 1 / Λ) (hϑ : ϑ = Real.pi / (2 * Λ * b)) (t : ℝ)
    {δ δ' : ℝ} (hδ : 0 < δ) (hN : 2 * kappa b ϑ t * Real.log (16 * kappa b ϑ t / δ) ≤ N)
    (O : StaticsOracle M.H β γ δ') (hδ' : 2 ^ T.card * δ' * 6 ^ (N + 1) ≤ δ / 2) :
    ‖correlator M.H β A B t -
      ∑ k ∈ Finset.range (N + 1), weight b ϑ t N k * staticEst M.H A B γ T O.query k‖ ≤ δ := by
  refine dynamics_from_statics M hH hHi hE hE0 hΛdef hΛ hβ hA hA1 hB1 hb hϑ t hδ hN
    (ε := 2 ^ T.card * δ') (fun k hk => ?_) hδ'
  obtain ⟨hcard, hexp, hbd⟩ := statics_reduction hF hHi hE hE0 hA hA1 hB hB1 hk
  rw [staticEst, hexp β, ← Finset.sum_sub_distrib]
  rw [← hΛdef] at hbd
  calc _ ≤ ∑ S ∈ T.powerset, ‖staticCoef M.H A B γ k S * O.query S -
        staticCoef M.H A B γ k S * thermalAvg M.H β (mono γ S)‖ := norm_sum_le _ _
    _ ≤ ∑ S ∈ T.powerset, Λ ^ k * δ' := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [← mul_sub, norm_mul]
        exact mul_le_mul (hbd S) (O.err S) (norm_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring

/-- **Union bound for a randomized oracle.** If each of the `2 ^ |T|` queries misses its accuracy
    with probability at most `p`, all are accurate with probability at least `1 - 2^|T| p`. -/
theorem oracle_union_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q : Ω → Finset κ → ℂ) (val : Finset κ → ℂ) (δ' : ℝ) (p : ℝ≥0∞)
    (hp : ∀ S ∈ T.powerset, μ {ω | δ' < ‖q ω S - val S‖} ≤ p) :
    μ {ω | ∃ S ∈ T.powerset, δ' < ‖q ω S - val S‖} ≤ 2 ^ T.card * p := by
  have e : {ω | ∃ S ∈ T.powerset, δ' < ‖q ω S - val S‖} =
      ⋃ S ∈ T.powerset, {ω | δ' < ‖q ω S - val S‖} := by ext; simp
  rw [e]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum hp).trans ?_
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  push_cast; rfl

end ImpurityComplexity
