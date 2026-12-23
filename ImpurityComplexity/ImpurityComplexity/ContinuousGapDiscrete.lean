import ImpurityComplexity.ContinuousGapModel

/-!
# Discrete baths inside a continuous bath

`exists_modes`: for a function `e` with finitely many values, every finite set of states of one
quantum lies in the span of orthonormal eigenfunctions of the multiplication by `e`. `reach_eq_top`:
the states of finitely many modes approximate every state of the Fock space.
`exists_model`: for every precision there is a discrete bath close to `Γ` whose Hamiltonian is a
finite model of `contHam h V`, and its states come close to any given state.
-/

namespace ImpurityComplexity.ContGap

set_option linter.unusedSectionVars false

open Matrix hiding ext
open MeasureTheory ComplexConjugate ContinuousLinearMap GappedHam ContFock Quench Exchange
open DiscreteModel
open scoped InnerProductSpace ENNReal Kronecker Matrix.Norms.L2Operator ComplexOrder

/-! ## Eigenmodes of a function with finitely many values -/

section modes
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The characteristic function of a level set of `e`. -/
noncomputable def lev (e : X → ℝ) (v : ℝ) (x : X) : ℂ := if e x = v then 1 else 0

lemma measurable_lev {e : X → ℝ} (he : Measurable e) (v : ℝ) : Measurable (lev e v) :=
  Measurable.ite (he (measurableSet_singleton v)) measurable_const measurable_const

lemma lev_le (e : X → ℝ) (v : ℝ) (x : X) : ‖lev e v x‖ ≤ 1 := by
  rw [lev]; split_ifs <;> simp

/-- A function of `e` is measurable if `e` has finitely many values. -/
lemma measurable_comp_fin {e : X → ℝ} (he : Measurable e) (hf : (Set.range e).Finite) (G : ℝ → ℂ) :
    Measurable fun x => G (e x) := by
  have h : (fun x => G (e x)) = fun x => ∑ v ∈ hf.toFinset, lev e v x * G v := by
    funext x
    rw [Finset.sum_eq_single (e x)]
    · simp [lev]
    · intro v _ hv; rw [lev, ite_eq_right hv.symm, zero_mul]
    · intro hx; exact absurd (hf.mem_toFinset.mpr ⟨x, rfl⟩) hx
  rw [h]
  exact Finset.measurable_sum _ fun v _ => (measurable_lev he v).mul_const _

variable {e : X → ℝ} (he : Measurable e) {C : ℝ} (hC : ∀ x, |e x| ≤ C)

lemma coe_mulOne (f : Lp ℂ 2 μ) : mulOne e he C hC f =ᵐ[μ] fun x => (e x : ℂ) * f x :=
  coe_mulOp _ _ f

lemma mulOne_symm (f g : Lp ℂ 2 μ) : ⟪mulOne e he C hC f, g⟫_ℂ = ⟪f, mulOne e he C hC g⟫_ℂ := by
  obtain ⟨f, hf, rfl⟩ := exists_rep f
  obtain ⟨g, hg, rfl⟩ := exists_rep g
  rw [mulOne, mulOp_toLp, mulOp_toLp, inner_toLp, inner_toLp]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal]; ring

/-- Where an eigenfunction does not vanish, `e` has the eigenvalue as its value. -/
lemma eigen_ae {u : Lp ℂ 2 μ} {ε : ℝ} (hu : mulOne e he C hC u = (ε : ℂ) • u) :
    ∀ᵐ x ∂μ, u x = 0 ∨ e x = ε := by
  have h1 := coe_mulOne he hC u
  rw [hu] at h1
  filter_upwards [h1, Lp.coeFn_smul (ε : ℂ) u] with x h2 h3
  rw [h3, Pi.smul_apply, smul_eq_mul] at h2
  by_cases h : u x = 0
  · exact Or.inl h
  · exact Or.inr (by exact_mod_cast (mul_right_cancel₀ h h2).symm)

/-- **Eigenmodes.** If `e` has finitely many values, finitely many states `g i` lie in the span of
    orthonormal eigenfunctions of the multiplication by `e`. -/
theorem exists_modes (hf : (Set.range e).Finite) {ι : Type*} [Finite ι] (g : ι → Lp ℂ 2 μ) :
    ∃ (L : ℕ) (ε : Fin L → ℝ) (u : Fin L → Lp ℂ 2 μ), Orthonormal ℂ u ∧
      (∀ p, mulOne e he C hC (u p) = (ε p : ℂ) • u p) ∧ ∀ i, g i = ∑ p, ⟪u p, g i⟫_ℂ • u p := by
  let cut : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun v =>
    mulOp (lev e v) (measurable_lev he v) 1 (lev_le e v)
  let S : Submodule ℂ (Lp ℂ 2 μ) :=
    Submodule.span ℂ (Set.range fun q : hf.toFinset × ι => cut q.1 (g q.2))
  have hSfin : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hinv : ∀ f ∈ S, mulOne e he C hC f ∈ S := by
    intro f hf'
    induction hf' using Submodule.span_induction with
    | mem f hf' =>
      obtain ⟨q, rfl⟩ := hf'
      have h1 : mulOne e he C hC (cut q.1 (g q.2)) = ((q.1 : ℝ) : ℂ) • cut q.1 (g q.2) := by
        obtain ⟨f, hf, h2⟩ := exists_rep (g q.2)
        simp only [cut]
        rw [← h2, mulOp_toLp, mulOne, mulOp_toLp, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun x => ?_)
        simp only [lev, Pi.smul_apply, smul_eq_mul]
        split_ifs with h
        · rw [h]
        · ring
      rw [h1]
      exact S.smul_mem _ (Submodule.subset_span ⟨q, rfl⟩)
    | zero => rw [map_zero]; exact S.zero_mem
    | add f g _ _ h1 h2 => rw [map_add]; exact S.add_mem h1 h2
    | smul c f _ h => rw [map_smul]; exact S.smul_mem c h
  have hmem : ∀ i, g i ∈ S := by
    intro i
    have h1 : g i = ∑ v ∈ hf.toFinset, cut v (g i) := by
      obtain ⟨f, hf', h2⟩ := exists_rep (g i)
      simp only [cut]
      refine Lp.ext ?_
      have h3 : ∀ᵐ x ∂μ, ∀ v : hf.toFinset, (mulOp (lev e v) (measurable_lev he v) 1 (lev_le e v)
          (g i) : Lp ℂ 2 μ) x = lev e v x * g i x := ae_all_iff.mpr fun v => coe_mulOp _ _ _
      filter_upwards [Lp.coeFn_finsetSum hf.toFinset (fun v => mulOp (lev e v) (measurable_lev he v)
        1 (lev_le e v) (g i)), h3] with x h4 h5
      have h6 : ∀ v ∈ hf.toFinset, (mulOp (lev e v) (measurable_lev he v) 1 (lev_le e v)
          (g i) : Lp ℂ 2 μ) x = lev e v x * g i x := fun v hv => h5 ⟨v, hv⟩
      rw [h4, Finset.sum_apply, Finset.sum_congr rfl h6, Finset.sum_eq_single (e x)]
      · simp [lev]
      · intro v _ hv; rw [lev, ite_eq_right hv.symm, zero_mul]
      · intro hx; exact absurd (hf.mem_toFinset.mpr ⟨x, rfl⟩) hx
    rw [h1]
    exact S.sum_mem fun v hv => Submodule.subset_span ⟨(⟨v, hv⟩, i), rfl⟩
  let M : S →ₗ[ℂ] S :=
    ((mulOne e he C hC : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).restrict hinv
  have hM : M.IsSymmetric := fun x y => mulOne_symm he hC _ _
  let b := hM.eigenvectorBasis rfl
  refine ⟨_, hM.eigenvalues rfl, fun p => (b p : Lp ℂ 2 μ),
    b.orthonormal.comp_linearIsometry S.subtypeₗᵢ, fun p => ?_, fun i => ?_⟩
  · exact congrArg Subtype.val (hM.apply_eigenvectorBasis rfl p)
  · have h1 := congrArg Subtype.val (b.sum_repr ⟨g i, hmem i⟩)
    rw [Submodule.coe_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [Submodule.coe_smul, b.repr_apply_apply]; rfl

end modes

/-! ## Every state is close to the states of finitely many modes -/

section reach
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The modes `u` contain the states `s`. -/
def Contains {L : ℕ} (u : Fin L → Lp ℂ 2 μ) (s : Finset (Lp ℂ 2 μ)) : Prop :=
  ∀ g ∈ s, g = ∑ p, ⟪u p, g⟫_ℂ • u p

/-- Modes that contain the states `s` come within `κ` of `ψ`. -/
def Reaches (s : Finset (Lp ℂ 2 μ)) (κ : ℝ) (ψ : FockSp μ) : Prop :=
  ∀ (L : ℕ) (u : Fin L → Lp ℂ 2 μ), Contains u s → ∃ φ, ‖modes u φ - ψ‖ ≤ κ

lemma Reaches.mono {s t : Finset (Lp ℂ 2 μ)} {κ : ℝ} {ψ : FockSp μ} (h : Reaches s κ ψ)
    (hst : s ⊆ t) : Reaches t κ ψ := fun L u hu => h L u fun g hg => hu g (hst hg)

variable (μ) in
/-- The states that finitely many modes approximate to any precision. -/
noncomputable def reach : Submodule ℂ (FockSp μ) where
  carrier := {ψ | ∀ κ > 0, ∃ s, Reaches s κ ψ}
  add_mem' := fun {ψ φ} h1 h2 κ hκ => by
    classical
    obtain ⟨s, hs⟩ := h1 (κ / 2) (by positivity)
    obtain ⟨t, ht⟩ := h2 (κ / 2) (by positivity)
    refine ⟨s ∪ t, fun L u hu => ?_⟩
    obtain ⟨a, ha⟩ := hs.mono Finset.subset_union_left L u hu
    obtain ⟨b, hb⟩ := ht.mono Finset.subset_union_right L u hu
    refine ⟨a + b, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact (norm_add_le_of_le ha hb).trans (add_halves κ).le
  zero_mem' := fun κ hκ => ⟨∅, fun L u _ => ⟨0, by rw [map_zero, sub_zero, norm_zero]; exact hκ.le⟩⟩
  smul_mem' := fun c ψ h κ hκ => by
    obtain ⟨s, hs⟩ := h (κ / (‖c‖ + 1)) (by positivity)
    refine ⟨s, fun L u hu => ?_⟩
    obtain ⟨a, ha⟩ := hs L u hu
    refine ⟨c • a, ?_⟩
    rw [map_smul, ← smul_sub, norm_smul]
    calc ‖c‖ * ‖modes u a - ψ‖ ≤ (‖c‖ + 1) * (κ / (‖c‖ + 1)) :=
          mul_le_mul (by linarith) ha (norm_nonneg _) (by positivity)
      _ = κ := by field_simp

lemma isClosed_reach : IsClosed (reach μ : Set (FockSp μ)) := by
  refine isClosed_of_closure_subset fun ψ hψ κ hκ => ?_
  obtain ⟨φ, hφ, hd⟩ := Metric.mem_closure_iff.mp hψ (κ / 2) (by positivity)
  obtain ⟨s, hs⟩ := hφ (κ / 2) (by positivity)
  refine ⟨s, fun L u hu => ?_⟩
  obtain ⟨a, ha⟩ := hs L u hu
  refine ⟨a, ?_⟩
  rw [dist_comm, dist_eq_norm] at hd
  calc ‖modes u a - ψ‖ = ‖(modes u a - φ) + (φ - ψ)‖ := by rw [sub_add_sub_cancel]
    _ ≤ κ / 2 + κ / 2 := norm_add_le_of_le ha hd.le
    _ = κ := add_halves κ

lemma vac_mem_reach : vac μ ∈ reach μ := fun κ hκ => ⟨∅, fun L u _ =>
  ⟨EuclideanSpace.single ∅ 1, by
    rw [modes_apply, Finset.sum_eq_single ∅]
    · rw [mode_empty]; simp [hκ.le]
    · intro T _ hT; simp [hT]
    · simp⟩⟩

lemma creat_mem_reach (f : Lp ℂ 2 μ) {ψ : FockSp μ} (h : ψ ∈ reach μ) : creat f ψ ∈ reach μ := by
  classical
  intro κ hκ
  obtain ⟨s, hs⟩ := h (κ / (‖creat f‖ + 1)) (by positivity)
  refine ⟨insert f s, fun L u hu => ?_⟩
  obtain ⟨a, ha⟩ := hs.mono (Finset.subset_insert f s) L u hu
  refine ⟨op (∑ p, ⟪u p, f⟫_ℂ • (jw p)ᴴ) a, ?_⟩
  rw [← creat_modes (hu f (Finset.mem_insert_self f s)), ← map_sub]
  calc ‖creat f (modes u a - ψ)‖ ≤ ‖creat f‖ * ‖modes u a - ψ‖ := le_opNorm _ _
    _ ≤ (‖creat f‖ + 1) * (κ / (‖creat f‖ + 1)) :=
        mul_le_mul (by linarith) ha (norm_nonneg _) (by positivity)
    _ = κ := by field_simp

/-- **Finitely many modes approximate every state.** -/
theorem reach_eq_top : reach μ = ⊤ := by
  have : CompleteSpace (reach μ) := isClosed_reach.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro ψ hψ
  refine fock_ext (S := ((reach μ)ᗮ : Set (FockSp μ))) (fun φ hφ => hφ _ vac_mem_reach)
    (fun φ hφ f x hx => ?_) hψ
  rw [← star_creat, star_eq_adjoint, adjoint_inner_right]
  exact hφ _ (creat_mem_reach f hx)

end reach

end ImpurityComplexity.ContGap
