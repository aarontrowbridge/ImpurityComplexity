import ImpurityComplexity.StaticsModel
import ImpurityComplexity.StaticsTheorem
import ImpurityComplexity.FockRotation

/-!
# A Majorana frame for the discrete impurity model

Fermionic modes `f` give Majorana operators `f + f†` and `i (f† - f)` (`IsCAR.majorana`). For the
discrete model, the impurity modes `d_α` and the bath modes `a (u_j)` of an orthonormal basis `u`
of `ℂ^L` are such modes. The Majorana monomials of the impurity modes span all impurity operators,
by orthogonality and a dimension count (`monoSpan_eq_top`). Choosing `u` so that its first `M`
vectors span the Krylov space of order `N` gives a frame with `2 (m + M)` Majorana operators,
`M ≤ m N` (`exists_frame`).
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix Majorana Exchange DiscreteModel
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Majorana

variable {n ν : Type*} [Fintype n] [DecidableEq n] [DecidableEq ν]

/-- The Majorana operators `f + f†` and `i (f† - f)` of modes `f`. -/
noncomputable def majOf (f : ν → Matrix n n ℂ) : ν × Fin 2 → Matrix n n ℂ := fun i =>
  if i.2 = 0 then f i.1 + (f i.1)ᴴ else Complex.I • ((f i.1)ᴴ - f i.1)

/-- Fermionic modes: the canonical anticommutation relations. -/
structure IsCAR (f : ν → Matrix n n ℂ) : Prop where
  anti : ∀ μ ν, f μ * f ν = -(f ν * f μ)
  car : ∀ μ ν, (f μ)ᴴ * f ν + f ν * (f μ)ᴴ = if μ = ν then 1 else 0

variable {f : ν → Matrix n n ℂ}

lemma majOf_zero (μ : ν) : majOf f (μ, 0) = f μ + (f μ)ᴴ := by simp [majOf]

lemma majOf_one (μ : ν) : majOf f (μ, 1) = Complex.I • ((f μ)ᴴ - f μ) := by simp [majOf]

lemma mode_eq (μ : ν) : f μ = (1 / 2 : ℂ) • (majOf f (μ, 0) + Complex.I • majOf f (μ, 1)) := by
  rw [majOf_zero, majOf_one, smul_smul, Complex.I_mul_I]
  have : f μ + (f μ)ᴴ + (-1 : ℂ) • ((f μ)ᴴ - f μ) = (2 : ℂ) • f μ := by
    rw [neg_one_smul, two_smul]; abel
  rw [this, smul_smul]; norm_num

lemma modeH_eq (μ : ν) : (f μ)ᴴ = (1 / 2 : ℂ) • (majOf f (μ, 0) - Complex.I • majOf f (μ, 1)) := by
  rw [majOf_zero, majOf_one, smul_smul, Complex.I_mul_I]
  have : f μ + (f μ)ᴴ - (-1 : ℂ) • ((f μ)ᴴ - f μ) = (2 : ℂ) • (f μ)ᴴ := by
    rw [neg_one_smul, two_smul]; abel
  rw [this, smul_smul]; norm_num

/-- **Majorana operators of fermionic modes.** -/
theorem IsCAR.majorana (hf : IsCAR f) : IsMajorana (majOf f) := by
  have R1 : ∀ μ ν, f μ * f ν + f ν * f μ = 0 := fun μ ν => by rw [hf.anti]; abel
  have R2 : ∀ μ ν, (f μ)ᴴ * (f ν)ᴴ + (f ν)ᴴ * (f μ)ᴴ = 0 := fun μ ν => by
    have h := congrArg conjTranspose (R1 ν μ)
    rwa [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_zero] at h
  have R3 := hf.car
  have R4 : ∀ μ ν, f μ * (f ν)ᴴ + (f ν)ᴴ * f μ = if μ = ν then 1 else 0 := fun μ ν => by
    rw [add_comm, hf.car ν μ]; simp [eq_comm]
  have key : ∀ i j, majOf f i * majOf f j + majOf f j * majOf f i = if i = j then 2 else 0 := by
    rintro ⟨μ, a⟩ ⟨ν, b⟩
    fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, majOf_zero]
      rw [show (f μ + (f μ)ᴴ) * (f ν + (f ν)ᴴ) + (f ν + (f ν)ᴴ) * (f μ + (f μ)ᴴ) =
        (f μ * f ν + f ν * f μ) + ((f μ)ᴴ * (f ν)ᴴ + (f ν)ᴴ * (f μ)ᴴ) +
          (f μ * (f ν)ᴴ + (f ν)ᴴ * f μ) + ((f μ)ᴴ * f ν + f ν * (f μ)ᴴ) by noncomm_ring,
        R1, R2, R3, R4]
      by_cases h : μ = ν <;> simp [h]; norm_num
    · simp only [Fin.zero_eta, Fin.isValue, majOf_zero, Fin.mk_one, majOf_one]
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add,
        show (f μ + (f μ)ᴴ) * ((f ν)ᴴ - f ν) + ((f ν)ᴴ - f ν) * (f μ + (f μ)ᴴ) =
          (f μ * (f ν)ᴴ + (f ν)ᴴ * f μ) - (f μ * f ν + f ν * f μ) +
            ((f μ)ᴴ * (f ν)ᴴ + (f ν)ᴴ * (f μ)ᴴ) - ((f μ)ᴴ * f ν + f ν * (f μ)ᴴ) by noncomm_ring,
        R1, R2, R3, R4]
      simp
    · simp only [Fin.zero_eta, Fin.isValue, majOf_zero, Fin.mk_one, majOf_one]
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add,
        show ((f μ)ᴴ - f μ) * (f ν + (f ν)ᴴ) + (f ν + (f ν)ᴴ) * ((f μ)ᴴ - f μ) =
          ((f μ)ᴴ * f ν + f ν * (f μ)ᴴ) + ((f μ)ᴴ * (f ν)ᴴ + (f ν)ᴴ * (f μ)ᴴ) -
            (f μ * f ν + f ν * f μ) - (f μ * (f ν)ᴴ + (f ν)ᴴ * f μ) by noncomm_ring,
        R1, R2, R3, R4]
      simp
    · simp only [Fin.mk_one, Fin.isValue, majOf_one]
      rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, Complex.I_mul_I,
        show ((f μ)ᴴ - f μ) * ((f ν)ᴴ - f ν) + ((f ν)ᴴ - f ν) * ((f μ)ᴴ - f μ) =
          ((f μ)ᴴ * (f ν)ᴴ + (f ν)ᴴ * (f μ)ᴴ) - ((f μ)ᴴ * f ν + f ν * (f μ)ᴴ) -
            (f μ * (f ν)ᴴ + (f ν)ᴴ * f μ) + (f μ * f ν + f ν * f μ) by noncomm_ring,
        R1, R2, R3, R4]
      by_cases h : μ = ν <;> simp [h]; norm_num
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨μ, a⟩ := i
    fin_cases a
    · simp [majOf, add_comm]
    · simp only [Fin.mk_one, Fin.isValue, majOf_one, conjTranspose_smul, conjTranspose_sub,
        conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I]
      rw [neg_smul, ← smul_neg, neg_sub]
  · have h := key i i
    rw [ite_eq_left rfl] at h
    have h2 : (2 : ℂ) • (majOf f i * majOf f i) = (2 : ℂ) • (1 : Matrix n n ℂ) := by
      rw [two_smul, two_smul, h, one_add_one_eq_two]
    exact smul_right_injective _ two_ne_zero h2
  · have h := key i j
    rw [ite_eq_right hij] at h
    exact eq_neg_of_add_eq_zero_left h

/-- **Majorana monomials span all matrices** if their number is the dimension. -/
theorem IsMajorana.monoSpan_eq_top {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty n]
    {γ : κ → Matrix n n ℂ} (hγ : IsMajorana γ) (hκ : Even (Fintype.card κ))
    (hd : Fintype.card n * Fintype.card n = 2 ^ Fintype.card κ) :
    monoSpan γ Finset.univ = ⊤ := by
  have hli : LinearIndependent ℂ (mono γ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg T
    have h := congrArg (fun X => ((mono γ T)ᴴ * X).trace) hg
    simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, hγ.trace_mono_mul hκ,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, trace_zero] at h
    have hd0 : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp h).resolve_right hd0
  have h := hli.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_finset, Module.finrank_matrix, Module.finrank_self, mul_one, hd])
  rw [monoSpan, Finset.powerset_univ, Finset.coe_univ, Set.image_univ, h]

end Majorana

namespace DiscreteModel

variable {m L : ℕ} (D : DiscreteModel m L)

/-- The impurity modes and the bath modes `a (u_j)`. -/
noncomputable def modes (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L))) :
    Fin m ⊕ Fin L → Op m L
  | .inl α => d α
  | .inr j => D.ann (u j)

/-- The Majorana operators of the impurity and of the rotated bath modes. -/
noncomputable def majU (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L))) :
    (Fin m ⊕ Fin L) × Fin 2 → Op m L :=
  majOf (D.modes u)

lemma ann_d (x : EuclideanSpace ℂ (Fin L)) (α : Fin m) :
    d α * D.ann x = -(D.ann x * d α) := by
  rw [ann_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_neg, d, c_imp, parHom_imp, parity_jw, imp, imp,
    neg_kron, neg_mul, neg_neg]

lemma ann_dH (x : EuclideanSpace ℂ (Fin L)) (α : Fin m) :
    (d α)ᴴ * D.ann x = -(D.ann x * (d α)ᴴ) := by
  rw [ann_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_neg, d, imp_conj, c_imp, parHom_imp, parity_jwH, imp,
    imp, neg_kron, neg_mul, neg_neg]

lemma modes_car (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L))) :
    IsCAR (D.modes u) := by
  have hdd : ∀ α β : Fin m, (d α : Op m L) * d β = -(d β * d α) := fun α β => by
    rw [d, d, ← imp_mul, ← imp_mul, jw_anticomm, imp, imp, neg_kron]
  have hda : ∀ (α : Fin m) (x : EuclideanSpace ℂ (Fin L)), D.ann x * d α = -(d α * D.ann x) :=
    fun α x => by rw [D.ann_d, neg_neg]
  have hdHa : ∀ (α : Fin m) (x : EuclideanSpace ℂ (Fin L)),
      (D.ann x)ᴴ * d α + d α * (D.ann x)ᴴ = 0 := fun α x => by
    have h := congrArg conjTranspose (D.ann_dH x α)
    rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose] at h
    rw [h]; abel
  refine ⟨?_, ?_⟩
  · rintro (α | i) (β | j)
    · exact hdd α β
    · exact D.ann_d (u j) α
    · exact hda β (u i)
    · exact D.ann_car (u i) (u j)
  · rintro (α | i) (β | j)
    · show (d α)ᴴ * d β + d β * (d α)ᴴ = _
      rw [d, d, imp_conj, ← imp_mul, ← imp_mul, imp, imp, ← add_kronecker, jw_car]
      by_cases h : α = β
      · simp [h]
      · simp [h]
    · show (d α)ᴴ * D.ann (u j) + D.ann (u j) * (d α)ᴴ = _
      rw [D.ann_dH, neg_add_cancel]; simp
    · show (D.ann (u i))ᴴ * d β + d β * (D.ann (u i))ᴴ = _
      rw [hdHa]; simp
    · show (D.ann (u i))ᴴ * D.ann (u j) + D.ann (u j) * (D.ann (u i))ᴴ = _
      rw [← star_eq_conjTranspose, D.ann_car_star, orthonormal_iff_ite.mp u.orthonormal]
      by_cases h : i = j
      · simp [h]
      · simp [h]

lemma majU_majorana (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L))) :
    IsMajorana (D.majU u) :=
  (D.modes_car u).majorana

/-! ## Impurity Majorana operators -/

/-- The Majorana operators of the impurity alone. -/
noncomputable def majImp (m : ℕ) : Fin m × Fin 2 → IOp m := majOf jw

lemma majImp_majorana : IsMajorana (majImp m) := by
  refine IsCAR.majorana ⟨fun α β => jw_anticomm α β, fun α β => ?_⟩
  rw [jw_car]

/-- **The impurity Majorana monomials span all impurity operators.** -/
lemma monoSpan_majImp : monoSpan (majImp m) Finset.univ = ⊤ :=
  majImp_majorana.monoSpan_eq_top (by simp) (by
    simp only [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, ← pow_add]
    ring_nf)

lemma imp_majImp (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L))) (i : Fin m × Fin 2) :
    (imp (majImp m i) : Op m L) = D.majU u (.inl i.1, i.2) := by
  simp only [majImp, majU, majOf, modes]
  have hadd : ∀ X Y : IOp m, (imp (X + Y) : Op m L) = imp X + imp Y := fun X Y => by
    rw [imp, imp, imp, add_kronecker]
  have hneg : ∀ X : IOp m, (imp (-X) : Op m L) = -imp X := fun X => by rw [imp, imp, neg_kron]
  have hsmul : ∀ (c : ℂ) (X : IOp m), (imp (c • X) : Op m L) = c • imp X := fun c X => by
    rw [imp, imp, smul_kronecker]
  split_ifs
  · rw [hadd, d, imp_conj]
  · rw [hsmul, sub_eq_add_neg, hadd, hneg, d, imp_conj, ← sub_eq_add_neg]

/-! ## The frame -/

/-- The Majorana operators of the impurity and of the bath modes at the positions `ι`. -/
def frameSet {M : ℕ} (ι : Fin M ↪ Fin L) : Finset ((Fin m ⊕ Fin L) × Fin 2) :=
  (Finset.univ.map Function.Embedding.inl ∪
    Finset.univ.map (ι.trans Function.Embedding.inr)) ×ˢ Finset.univ

lemma card_frameSet {M : ℕ} (ι : Fin M ↪ Fin L) : (frameSet (m := m) ι).card = 2 * (m + M) := by
  rw [frameSet, Finset.card_product, Finset.card_union_of_disjoint]
  · simp; ring
  · rw [Finset.disjoint_left]
    simp

variable (hev : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))

/-- **A Majorana frame for the discrete model.** For every order `N` there is an orthonormal basis
    `u` of `ℂ^L` and a set of `2 (m + M)` Majorana operators of the impurity modes and the bath
    modes `a (u_j)`, with `M ≤ m N` the dimension of the Krylov space of order `N`, that is a
    frame. -/
theorem exists_frame (N : ℕ) :
    ∃ (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))
      (T : Finset ((Fin m ⊕ Fin L) × Fin 2)),
      T.card = 2 * (m + Module.finrank ℂ ((D.toModel hev).krylov N)) ∧
      Frame (D.toModel hev) N (D.majU u) T := by
  set W := (D.toModel hev).krylov N
  have hM : Module.finrank ℂ W ≤ L := by
    have := Submodule.finrank_le W
    simpa using this
  let ι : Fin (Module.finrank ℂ W) ↪ Fin L := Fin.castLEEmb hM
  obtain ⟨u, hu, -⟩ := exists_basis_subspace ι W rfl
  refine ⟨u, frameSet ι, card_frameSet ι, D.majU_majorana u, by simp, ?_⟩
  set B := Algebra.adjoin ℂ (D.majU u '' (frameSet (m := m) ι : Set ((Fin m ⊕ Fin L) × Fin 2)))
  have hgen : ∀ i ∈ frameSet ι, D.majU u i ∈ B := fun i hi => Algebra.subset_adjoin ⟨i, hi, rfl⟩
  have hmode : ∀ μ, (∀ b : Fin 2, (μ, b) ∈ frameSet ι) → D.modes u μ ∈ B ∧ (D.modes u μ)ᴴ ∈ B := by
    intro μ hμ
    have h0 := hgen _ (hμ 0)
    have h1 := hgen _ (hμ 1)
    exact ⟨by rw [mode_eq (f := D.modes u) μ]; exact B.smul_mem (B.add_mem h0 (B.smul_mem h1 _)) _,
      by rw [modeH_eq (f := D.modes u) μ]; exact B.smul_mem (B.sub_mem h0 (B.smul_mem h1 _)) _⟩
  -- impurity operators
  have himp : ∀ X : IOp m, (imp X : Op m L) ∈ B := by
    have hl : ∀ l : List (Fin m × Fin 2), (imp (lprod (majImp m) l) : Op m L) ∈ B := by
      intro l
      induction l with
      | nil => simp only [lprod_nil, imp, one_kronecker_one]; exact B.one_mem
      | cons a l ih =>
        rw [lprod_cons, imp_mul]
        refine B.mul_mem ?_ ih
        rw [D.imp_majImp u]
        exact hgen _ (by simp [frameSet])
    intro X
    have hX : X ∈ monoSpan (majImp m) Finset.univ := by rw [monoSpan_majImp]; trivial
    induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨S, -, rfl⟩ := hx; exact hl _
    | zero => simp only [imp, zero_kronecker]; exact B.zero_mem
    | add x y _ _ hx hy => rw [imp, add_kronecker]; exact B.add_mem hx hy
    | smul a x _ hx => rw [imp, smul_kronecker]; exact B.smul_mem hx a
  -- bath modes
  have hbath : ∀ x ∈ W, D.ann x ∈ B ∧ star (D.ann x) ∈ B := by
    intro x hx
    rw [← hu] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      have := hmode (.inr (ι k)) (fun b => by simp [frameSet])
      exact ⟨this.1, by rw [star_eq_conjTranspose]; exact this.2⟩
    | zero => simp only [map_zero, star_zero]; exact ⟨B.zero_mem, B.zero_mem⟩
    | add x y _ _ hx hy =>
      rw [map_add, star_add]; exact ⟨B.add_mem hx.1 hy.1, B.add_mem hx.2 hy.2⟩
    | smul a x _ hx =>
      rw [map_smul, star_smul]; exact ⟨B.smul_mem hx.1 a, B.smul_mem hx.2 _⟩
  refine Algebra.adjoin_le ?_
  rintro y (⟨X, rfl⟩ | ⟨x, hx, rfl | rfl⟩)
  · exact himp X
  · exact (hbath x hx).1
  · exact (hbath x hx).2

end DiscreteModel

end ImpurityComplexity
