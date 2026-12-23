import ImpurityComplexity.JiangBridge
import ImpurityComplexity.JiangThermal

/-! # Dark modes split off the Krylov form

The soft–hard decomposition of Jiang et al. (Section 6.2, Lemma 6.5) on the bandwise Krylov form.
With the dark modes last (`exists_darkForm`), the Fock space is (impurity and bright modes) ⊗
(dark modes), with bright Jordan–Wigner strings over the bright modes only (`DarkForm.Uf_bright`),
and `H = 𝒰 (H_bright ⊗ 1 + 1 ⊗ H_dark + V_res) 𝒰†` (`DarkForm.ham_eq`, `exists_brightModel`):
`H_bright` is a `DepthModel` with `c ≤ m + 2 m (nlev + 2)`, `H_dark` is quadratic and
number-conserving, and `V_res = Σ_j v_j U_j` with `Σ_j v_j ≤ 2 m ω` (`Vres_eq`, `heat_ham`).
-/

namespace ImpurityComplexity.Jiang

open Matrix DiscreteModel Exchange
open scoped InnerProductSpace ComplexConjugate Kronecker Matrix.Norms.L2Operator ComplexOrder

variable {m L a : ℕ}

namespace BD

/-- The last `L - a` modes. -/
def hi (a : ℕ) (j : Fin (L - a)) : Fin L := ⟨a + j, by omega⟩

lemma hi_val (j : Fin (L - a)) : (hi a j : ℕ) = a + j := rfl

lemma hi_inj {j j' : Fin (L - a)} : hi a j = hi a j' ↔ j = j' := by
  simp [Fin.ext_iff, hi]

variable (ha : a ≤ L)

/-- The first `a` modes. -/
def lo (j : Fin a) : Fin L := ⟨j, by omega⟩

lemma lo_val (j : Fin a) : (lo ha j : ℕ) = j := rfl

lemma lo_inj {j j' : Fin a} : lo ha j = lo ha j' ↔ j = j' := by
  simp [Fin.ext_iff, lo]

lemma lo_ne_hi (j : Fin a) (k : Fin (L - a)) : lo ha j ≠ hi a k := by
  simp [Fin.ext_iff, lo, hi]; omega

lemma hi_ne_lo (j : Fin a) (k : Fin (L - a)) : hi a k ≠ lo ha j := (lo_ne_hi ha j k).symm

omit ha in
lemma hi_lt_hi {j k : Fin (L - a)} : hi a j < hi a k ↔ j < k := by
  simp only [Fin.lt_def, hi_val]; omega

lemma lo_lt_hi (j : Fin a) (k : Fin (L - a)) : lo ha j < hi a k := by
  simp only [Fin.lt_def, lo_val, hi_val]; omega

lemma lo_or_hi (k : Fin L) : (∃ j, lo ha j = k) ∨ ∃ j, hi a j = k := by
  by_cases h : (k : ℕ) < a
  · exact Or.inl ⟨⟨k, h⟩, rfl⟩
  · exact Or.inr ⟨⟨k - a, by omega⟩, Fin.ext (by simp [hi]; omega)⟩

/-- `Fin a ⊕ Fin (L - a) ≃ Fin L`. -/
noncomputable def loHi : Fin a ⊕ Fin (L - a) ≃ Fin L :=
  Equiv.ofBijective (Sum.elim (lo ha) (hi a)) (by
    constructor
    · rintro (j | j) (k | k) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · rw [(lo_inj ha).mp h]
      · exact absurd h (lo_ne_hi ha j k)
      · exact absurd h.symm (lo_ne_hi ha k j)
      · rw [hi_inj.mp h]
    · intro k
      rcases lo_or_hi ha k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨Sum.inl j, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩)

lemma sum_lohi {M : Type*} [AddCommMonoid M] (F : Fin L → M) :
    ∑ k, F k = ∑ j, F (lo ha j) + ∑ j, F (hi a j) := by
  rw [← Equiv.sum_comp (loHi ha), Fintype.sum_sum_type]
  rfl

/-- The bright and dark parts of an occupation set. -/
def spl : Finset (Fin L) ≃ Finset (Fin a) × Finset (Fin (L - a)) where
  toFun S := (Finset.univ.filter (lo ha · ∈ S), Finset.univ.filter (hi a · ∈ S))
  invFun p := p.1.image (lo ha) ∪ p.2.image (hi a)
  left_inv S := by
    ext k
    rcases lo_or_hi ha k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [lo_inj, hi_ne_lo]
    · simp [hi_inj, lo_ne_hi]
  right_inv p := by
    ext j
    · simp [lo_inj, (lo_ne_hi ha _ _).symm]
    · simp [hi_inj, lo_ne_hi]

lemma mem_spl₁ (S : Finset (Fin L)) (j : Fin a) : j ∈ (spl ha S).1 ↔ lo ha j ∈ S := by
  simp [spl]

lemma mem_spl₂ (S : Finset (Fin L)) (j : Fin (L - a)) : j ∈ (spl ha S).2 ↔ hi a j ∈ S := by
  simp [spl]

lemma spl_insert_lo (S : Finset (Fin L)) (k : Fin a) :
    spl ha (insert (lo ha k) S) = (insert k (spl ha S).1, (spl ha S).2) := by
  ext j
  · simp [mem_spl₁, lo_inj]
  · simp [mem_spl₂, (lo_ne_hi ha _ _).symm]

lemma spl_insert_hi (S : Finset (Fin L)) (k : Fin (L - a)) :
    spl ha (insert (hi a k) S) = ((spl ha S).1, insert k (spl ha S).2) := by
  ext j
  · simp [mem_spl₁, lo_ne_hi]
  · simp [mem_spl₂, hi_inj]

lemma card_lo (S : Finset (Fin L)) (k : Fin a) :
    (S.filter (· < lo ha k)).card = ((spl ha S).1.filter (· < k)).card := by
  have e : S.filter (· < lo ha k) = ((spl ha S).1.filter (· < k)).image (lo ha) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, mem_spl₁]
    constructor
    · rintro ⟨hp, hpk⟩
      have : (p : ℕ) < a := lt_of_lt_of_le (Fin.lt_def.mp hpk) (by simp [lo])
      exact ⟨⟨p, this⟩, ⟨hp, Fin.lt_def.mpr hpk⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hjk⟩, rfl⟩
      exact ⟨hj, Fin.lt_def.mpr hjk⟩
  rw [e, Finset.card_image_of_injective _ fun j j' h => (lo_inj ha).mp h]

lemma card_hi (S : Finset (Fin L)) (k : Fin (L - a)) :
    (S.filter (· < hi a k)).card = (spl ha S).1.card + ((spl ha S).2.filter (· < k)).card := by
  have e : S.filter (· < hi a k) =
      (spl ha S).1.image (lo ha) ∪ ((spl ha S).2.filter (· < k)).image (hi a) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, mem_spl₁, mem_spl₂]
    constructor
    · rintro ⟨hp, hpk⟩
      rcases lo_or_hi ha p with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨j, hp, rfl⟩
      · exact Or.inr ⟨j, ⟨hp, hi_lt_hi.mp hpk⟩, rfl⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hjk⟩, rfl⟩)
      · exact ⟨hj, lo_lt_hi ha j k⟩
      · exact ⟨hj, hi_lt_hi.mpr hjk⟩
  rw [e, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ fun j j' h => (lo_inj ha).mp h,
    Finset.card_image_of_injective _ fun j j' h => hi_inj.mp h]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_image]
  rintro _ ⟨j, -, rfl⟩ ⟨k, -, h⟩
  exact lo_ne_hi ha j k h.symm

lemma sgn_lo (S : Finset (Fin L)) (k : Fin a) : sgn (lo ha k) S = sgn k (spl ha S).1 := by
  rw [sgn, sgn, card_lo]

lemma sgn_hi (S : Finset (Fin L)) (k : Fin (L - a)) :
    sgn (hi a k) S = (-1) ^ (spl ha S).1.card * sgn k (spl ha S).2 := by
  rw [sgn, sgn, card_hi ha, pow_add]

/-- **Jordan–Wigner string of a bright mode**: it runs over the bright modes only. -/
lemma jw_lo (k : Fin a) (S S' : Finset (Fin L)) :
    jw (lo ha k) S S' =
      jw k (spl ha S).1 (spl ha S').1 * (if (spl ha S).2 = (spl ha S').2 then 1 else 0) := by
  have h1 : lo ha k ∉ S ↔ k ∉ (spl ha S).1 := by rw [mem_spl₁]
  have h2 : S' = insert (lo ha k) S ↔
      (spl ha S').1 = insert k (spl ha S).1 ∧ (spl ha S).2 = (spl ha S').2 := by
    rw [← (spl ha).apply_eq_iff_eq, spl_insert_lo, Prod.ext_iff, eq_comm (a := (spl ha S).2)]
  simp only [jw, h1, h2, sgn_lo ha]
  by_cases hk : k ∉ (spl ha S).1 <;> by_cases h3 : (spl ha S').1 = insert k (spl ha S).1 <;>
    by_cases h4 : (spl ha S).2 = (spl ha S').2 <;> simp [hk, h3, h4]

/-- **Jordan–Wigner string of a dark mode**: the bright parity times the string over the dark
    modes. -/
lemma jw_hi (k : Fin (L - a)) (S S' : Finset (Fin L)) :
    jw (hi a k) S S' =
      (if (spl ha S).1 = (spl ha S').1 then (-1) ^ (spl ha S).1.card else 0) *
        jw k (spl ha S).2 (spl ha S').2 := by
  have h1 : hi a k ∉ S ↔ k ∉ (spl ha S).2 := by rw [mem_spl₂]
  have h2 : S' = insert (hi a k) S ↔
      (spl ha S).1 = (spl ha S').1 ∧ (spl ha S').2 = insert k (spl ha S).2 := by
    rw [← (spl ha).apply_eq_iff_eq, spl_insert_hi, Prod.ext_iff, eq_comm (a := (spl ha S').1)]
  simp only [jw, h1, h2, sgn_hi ha]
  by_cases hk : k ∉ (spl ha S).2 <;> by_cases h3 : (spl ha S).1 = (spl ha S').1 <;>
    by_cases h4 : (spl ha S').2 = insert k (spl ha S).2 <;> simp [hk, h3, h4]

/-- The bright and dark parts of a Fock basis state. -/
def eBD : Occ m L ≃ Occ m a × Finset (Fin (L - a)) where
  toFun x := ((x.1, (spl ha x.2).1), (spl ha x.2).2)
  invFun y := (y.1.1, (spl ha).symm (y.1.2, y.2))
  left_inv x := by simp
  right_inv y := by simp

/-- The Fock space as the tensor product of its bright and dark parts. -/
noncomputable def toBD : Op m L ≃ₐ[ℂ]
    Matrix (Occ m a × Finset (Fin (L - a))) (Occ m a × Finset (Fin (L - a))) ℂ :=
  reindexAlgEquiv ℂ ℂ (eBD ha)

lemma toBD_apply (X : Op m L) (y z : Occ m a × Finset (Fin (L - a))) :
    toBD ha X y z = X (y.1.1, (spl ha).symm (y.1.2, y.2)) (z.1.1, (spl ha).symm (z.1.2, z.2)) := rfl

lemma toBD_conj (X : Op m L) : toBD ha Xᴴ = (toBD ha X)ᴴ := by
  ext y z; simp [toBD_apply, conjTranspose_apply]

lemma toBD_one (X : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) :
    toBD ha (X ⊗ₖ 1) = (X ⊗ₖ 1) ⊗ₖ (1 : Matrix (Finset (Fin (L - a))) _ ℂ) := by
  ext ⟨⟨S, T⟩, U⟩ ⟨⟨S', T'⟩, U'⟩
  simp only [toBD_apply, kroneckerMap_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma toBD_lo (X : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) (k : Fin a) :
    toBD ha (X ⊗ₖ jw (lo ha k)) = (X ⊗ₖ jw k) ⊗ₖ (1 : Matrix (Finset (Fin (L - a))) _ ℂ) := by
  ext ⟨⟨S, T⟩, U⟩ ⟨⟨S', T'⟩, U'⟩
  simp only [toBD_apply, kroneckerMap_apply, jw_lo, Equiv.apply_symm_apply, Matrix.one_apply]
  ring

lemma toBD_hi (X : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) (k : Fin (L - a)) :
    toBD ha (X ⊗ₖ jw (hi a k)) = (X ⊗ₖ parity (Fin a)) ⊗ₖ jw k := by
  ext ⟨⟨S, T⟩, U⟩ ⟨⟨S', T'⟩, U'⟩
  simp only [toBD_apply, kroneckerMap_apply, parity, diagonal_apply]
  rw [jw_hi ha]
  simp only [Equiv.apply_symm_apply]
  ring

lemma toBD_imp (X : IOp m) : toBD ha (imp X : Op m L) = (imp X : Op m a) ⊗ₖ 1 := toBD_one ha X

lemma toBD_cs_lo (s : Fin L → Bool) (k : Fin a) :
    toBD ha (cs (m := m) s (lo ha k)) = cs (fun j => s (lo ha j)) k ⊗ₖ 1 := by
  unfold cs
  by_cases h : s (lo ha k)
  · simp only [h, ite_true]; exact toBD_lo ha _ k
  · simp only [h, Bool.false_eq_true, ite_false]
    have e : ∀ {n : ℕ} (Y : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ),
        parity (Fin m) ⊗ₖ Yᴴ = (parity (Fin m) ⊗ₖ Y)ᴴ := fun Y => by
      rw [conjTranspose_kronecker, parity_conj]
    rw [e, e, toBD_conj, toBD_lo, conjTranspose_kronecker, conjTranspose_one]

lemma toBD_cs_hi (s : Fin L → Bool) (k : Fin (L - a)) :
    toBD ha (cs (m := m) s (hi a k)) =
      (parity (Fin m) ⊗ₖ parity (Fin a)) ⊗ₖ (if s (hi a k) then jw k else (jw k)ᴴ) := by
  unfold cs
  by_cases h : s (hi a k)
  · simp only [h, ite_true]; exact toBD_hi ha _ k
  · simp only [h, Bool.false_eq_true, ite_false]
    rw [← parity_conj (κ := Fin m), ← conjTranspose_kronecker, toBD_conj, toBD_hi,
      conjTranspose_kronecker, conjTranspose_kronecker, parity_conj, parity_conj]

lemma toBD_eq (X : Op m L) : toBD ha X = X.submatrix (eBD ha).symm (eBD ha).symm := rfl

/-- The permutation of the Fock basis into its bright and dark parts. -/
noncomputable def permBD : Matrix (Occ m L) (Occ m a × Finset (Fin (L - a))) ℂ :=
  (1 : Op m L).submatrix id (eBD ha).symm

lemma permBD_left : (permBD (m := m) ha)ᴴ * permBD (m := m) ha = 1 := by
  ext y z
  simp only [permBD, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id, Matrix.one_apply,
    star_ite, star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Equiv.apply_eq_iff_eq]
  exact if_congr eq_comm rfl rfl

lemma permBD_right : permBD (m := m) ha * (permBD (m := m) ha)ᴴ = 1 := by
  ext x y
  simp only [permBD, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id, Matrix.one_apply,
    star_ite, star_one, star_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (eBD ha y)]
  · simp
  · intro b _ hb
    split_ifs with h1 h2 <;> try rfl
    exact absurd (by rw [h1, Equiv.apply_symm_apply]) hb
  · simp

lemma permBD_toBD (X : Op m L) : permBD ha * toBD ha X * (permBD ha)ᴴ = X := by
  rw [toBD_eq, permBD, conjTranspose_submatrix, conjTranspose_one, one_submatrix_mul,
    submatrix_submatrix, mul_submatrix_one, submatrix_submatrix]
  simp [Function.comp_def]
  rfl

end BD

open BD

section Order

variable {D : DiscreteModel m L} {ω : ℝ}

/-- **Krylov form with the dark modes last.** The modes `0, …, a - 1` are bright (the enlarged
    impurity and the residual bath, `dep ≠ none`), the modes `a, …, L - 1` are dark
    (`dep = none`). -/
structure DarkForm (D : DiscreteModel m L) (ω : ℝ) where
  K : KrylovForm D ω
  a : ℕ
  le : a ≤ L
  dark : ∀ k : Fin L, K.dep k = none ↔ a ≤ (k : ℕ)

lemma bathMat_reindex (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))
    (σ : Fin L ≃ Fin L) (j k : Fin L) :
    bathMat D (u.reindex σ.symm) j k = bathMat D u (σ j) (σ k) := by
  simp [bathMat, OrthonormalBasis.reindex_apply]

lemma hybMat_reindex (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))
    (σ : Fin L ≃ Fin L) (α : Fin m) (k : Fin L) :
    hybMat D (u.reindex σ.symm) α k = hybMat D u α (σ k) := by
  simp [hybMat, OrthonormalBasis.reindex_apply]

/-- The Krylov form with its modes permuted by `σ`. -/
noncomputable def KrylovForm.perm (K : KrylovForm D ω) (σ : Fin L ≃ Fin L) : KrylovForm D ω :=
  have hs : ∀ k p, (K.u.reindex σ.symm) k p ≠ 0 → decide (0 < D.ε p) = (K.band (σ k)).1 :=
    fun k p h => congrArg Prod.fst
      (K.supp (σ k) p (by simpa [OrthonormalBasis.reindex_apply] using h))
  have hU := exists_fock D hs
  { u := K.u.reindex σ.symm
    band := fun k => K.band (σ k)
    dep := fun k => K.dep (σ k)
    U := hU.choose
    U_left := hU.choose_spec.1
    U_right := hU.choose_spec.2.1
    U_imp := hU.choose_spec.2.2.1
    U_mode := hU.choose_spec.2.2.2
    supp := fun k p h => K.supp (σ k) p (by simpa [OrthonormalBasis.reindex_apply] using h)
    block := fun j k h => K.block (σ j) (σ k) (by rwa [bathMat_reindex] at h)
    hyb := fun α k h => K.hyb α (σ k) (by rwa [hybMat_reindex] at h)
    chain := fun j k h => K.chain (σ j) (σ k) (by rwa [bathMat_reindex] at h)
    soft := fun k => K.soft (σ k)
    shell_card := fun b d => by
      refine le_of_eq_of_le (Finset.card_equiv σ fun k => ?_) (K.shell_card b d)
      simp }

/-- **Dark modes last.** Every Krylov form can be reordered so that the dark modes come last. -/
theorem exists_darkForm (K : KrylovForm D ω) : ∃ T : DarkForm D ω,
    (Finset.univ.filter fun k => T.K.dep k ≠ none).card =
      (Finset.univ.filter fun k => K.dep k ≠ none).card := by
  set br : Fin L → Prop := fun k => K.dep k ≠ none
  set a := (Finset.univ.filter br).card
  have ha : a ≤ L := (Finset.card_le_univ _).trans (by simp)
  have hb : Fintype.card {k // br k} = a := Fintype.card_subtype br
  have hd : Fintype.card {k // ¬ br k} = L - a := by
    rw [Fintype.card_subtype_compl, hb, Fintype.card_fin]
  set eb := (Fintype.equivFinOfCardEq hb).symm
  set ed := (Fintype.equivFinOfCardEq hd).symm
  set σ : Fin L ≃ Fin L := (loHi ha).symm.trans ((Equiv.sumCongr eb ed).trans (Equiv.sumCompl br))
  have hlo : ∀ j, σ (lo ha j) = eb j := fun j => by
    have : (loHi ha).symm (lo ha j) = Sum.inl j := (Equiv.symm_apply_eq _).mpr rfl
    simp [σ, this]
  have hhi : ∀ j, σ (hi a j) = ed j := fun j => by
    have : (loHi ha).symm (hi a j) = Sum.inr j := (Equiv.symm_apply_eq _).mpr rfl
    simp [σ, this]
  refine ⟨⟨K.perm σ, a, ha, fun k => ?_⟩, ?_⟩
  · show K.dep (σ k) = none ↔ a ≤ (k : ℕ)
    rcases lo_or_hi ha k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hlo, lo_val]
      have := (eb j).2
      simp only [br] at this
      simp only [this, false_iff, not_le, j.2]
    · rw [hhi, hi_val]
      have := (ed j).2
      simp only [br, not_not] at this
      simp [this]
  · exact Finset.card_equiv σ fun k => by simp [KrylovForm.perm, br]

end Order

namespace BD

lemma sum_kron {a b : Type*} [Fintype a] [Fintype b] {ι : Type*} (t : Finset ι)
    (Y : ι → Matrix a a ℂ) (X : Matrix b b ℂ) : (∑ i ∈ t, Y i) ⊗ₖ X = ∑ i ∈ t, Y i ⊗ₖ X := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

lemma kron_neg {a b : Type*} (X : Matrix a a ℂ) (Y : Matrix b b ℂ) : X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by
  ext; simp

/-- The parity of the impurity and the bright modes. -/
noncomputable def pb (m a : ℕ) : Op m a := parity (Fin m) ⊗ₖ parity (Fin a)

lemma pb_conj : (pb m a)ᴴ = pb m a := by rw [pb, conjTranspose_kronecker, parity_conj, parity_conj]

lemma pb_sq : pb m a * pb m a = 1 := by
  rw [pb, ← mul_kronecker_mul, parity_sq, parity_sq, one_kronecker_one]

lemma cs_pb (s : Fin a → Bool) (k : Fin a) : cs (m := m) s k * pb m a = -(pb m a * cs s k) := by
  have h : ∀ X : Matrix (Finset (Fin a)) (Finset (Fin a)) ℂ, X * parity (Fin a) =
      -(parity (Fin a) * X) → parity (Fin m) ⊗ₖ X * pb m a = -(pb m a * parity (Fin m) ⊗ₖ X) :=
    fun X hX => by
      rw [pb, ← mul_kronecker_mul, ← mul_kronecker_mul, hX, parity_sq, kron_neg]
  unfold cs
  split_ifs
  · exact h _ (jw_parity k)
  · refine h _ ?_
    have := congrArg conjTranspose (jw_parity k)
    simp only [conjTranspose_mul, conjTranspose_neg, parity_conj] at this
    rw [this, neg_neg]

lemma cs_sq (s : Fin a → Bool) (k : Fin a) : cs (m := m) s k * cs s k = 0 := by
  have h := cs_anti (m := m) s k k
  have h2 : (2 : ℂ) • (cs (m := m) s k * cs s k) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  simpa using h2

lemma cs_qa (s : Fin L → Bool) {k i : Fin L} (h : k ≠ i) : Anti (cs (m := m) s k) (qa i) := by
  unfold Anti
  rw [qa, cs_true s i]
  split_ifs
  · exact cs_anti _ k i
  · exact cs_carH h.symm

lemma cs_qaH (s : Fin L → Bool) {k i : Fin L} (h : k ≠ i) :
    Anti (cs (m := m) s k) (qa i)ᴴ := by
  unfold Anti
  rw [qa, cs_true s i]
  split_ifs
  · exact cs_carH h.symm
  · rw [conjTranspose_conjTranspose]; exact cs_anti _ k i

lemma cs_B_car (s : Fin L → Bool) (q : Fin L → ℂ) :
    (∑ k, q k • cs (m := m) s k)ᴴ * (∑ k, q k • cs s k) +
      (∑ k, q k • cs s k) * (∑ k, q k • cs s k)ᴴ = ((∑ k, ‖q k‖ ^ 2 : ℝ) : ℂ) • 1 := by
  simp only [conjTranspose_sum, conjTranspose_smul, Finset.sum_mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have e : ∀ k j, (q j * star (q k)) • ((cs (m := m) s k)ᴴ * cs s j) +
      (star (q k) * q j) • (cs s j * (cs s k)ᴴ) =
      (star (q k) * q j) • (if k = j then 1 else 0) := fun k j => by
    rw [mul_comm (q j), ← smul_add, cs_car]
  simp only [← Finset.sum_add_distrib, e, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Complex.star_def, RCLike.conj_mul]
  norm_cast

/-- A one-orbital model with bath signs `s` and amplitudes `q`. -/
def dmod {n : ℕ} (s : Fin n → Bool) (q : Fin n → ℂ) : DiscreteModel 1 n :=
  ⟨0, fun p => if s p then 1 else -1, fun _ p => q p⟩

lemma dmod_c₀ {n : ℕ} (s : Fin n → Bool) (q : Fin n → ℂ) (p : Fin n) :
    (dmod s q).c₀ p = if s p then jw p else (jw p)ᴴ := by
  simp only [DiscreteModel.c₀, dmod]
  by_cases h : s p <;> simp [h, show ¬ (0 : ℝ) < -1 by norm_num]

end BD

section Thermal

open NormedSpace

variable {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype q]
  [DecidableEq q]

namespace BD

/-- `X ↦ X ⊗ 1`. -/
noncomputable def kronL : Matrix n n ℂ →+* Matrix (n × p) (n × p) ℂ where
  toFun X := X ⊗ₖ 1
  map_one' := one_kronecker_one
  map_mul' X Y := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := zero_kronecker _
  map_add' X Y := add_kronecker X Y 1

/-- `Y ↦ 1 ⊗ Y`. -/
noncomputable def kronR : Matrix p p ℂ →+* Matrix (n × p) (n × p) ℂ where
  toFun Y := 1 ⊗ₖ Y
  map_one' := one_kronecker_one
  map_mul' X Y := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := kronecker_zero _
  map_add' X Y := kronecker_add 1 X Y

lemma exp_kronL (X : Matrix n n ℂ) : exp (X ⊗ₖ (1 : Matrix p p ℂ)) = exp X ⊗ₖ 1 := by
  have hc : Continuous (kronL (n := n) (p := p)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact ((continuous_id.matrix_elem i.1 j.1).mul continuous_const)
  exact (map_exp_of_mem_ball (𝕂 := ℂ) _ hc X (by simp [expSeries_radius_eq_top])).symm

lemma exp_kronR (Y : Matrix p p ℂ) : exp ((1 : Matrix n n ℂ) ⊗ₖ Y) = 1 ⊗ₖ exp Y := by
  have hc : Continuous (kronR (n := n) (p := p)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_const.mul (continuous_id.matrix_elem i.2 j.2))
  exact (map_exp_of_mem_ball (𝕂 := ℂ) _ hc Y (by simp [expSeries_radius_eq_top])).symm

end BD

/-- **Eq. (6.29), the thermal state of decoupled parts factorizes**:
    `e^{-z(A ⊗ 1 + 1 ⊗ B)} = e^{-zA} ⊗ e^{-zB}`. -/
theorem heat_kron (A : Matrix n n ℂ) (B : Matrix p p ℂ) (z : ℂ) :
    heat (A ⊗ₖ 1 + 1 ⊗ₖ B) z = heat A z ⊗ₖ heat B z := by
  have e : z • -(A ⊗ₖ 1 + 1 ⊗ₖ B) = (z • -A) ⊗ₖ 1 + 1 ⊗ₖ (z • -B) := by
    rw [neg_add, smul_add, ← neg_kron, ← kron_neg, smul_kronecker, kronecker_smul]
  have hc : Commute ((z • -A) ⊗ₖ (1 : Matrix p p ℂ)) ((1 : Matrix n n ℂ) ⊗ₖ (z • -B)) := by
    unfold Commute SemiconjBy
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [heat, heat, heat, e, Matrix.exp_add_of_commute _ _ hc, exp_kronL, exp_kronR,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The Gibbs state of decoupled parts is the product of their Gibbs states. -/
theorem gibbs_kron (A : Matrix n n ℂ) (B : Matrix p p ℂ) (β : ℝ) :
    gibbs (A ⊗ₖ 1 + 1 ⊗ₖ B) β = gibbs A β ⊗ₖ gibbs B β := by
  rw [gibbs, gibbs, gibbs, heat_kron, trace_kronecker, mul_inv, smul_kronecker, kronecker_smul,
    smul_smul]

/-- Conjugation by a unitary between different index types commutes with `e^{-zH}`. -/
theorem heat_conj_unitary {W : Matrix q n ℂ} (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1)
    (X : Matrix n n ℂ) (z : ℂ) : heat (W * X * Wᴴ) z = W * heat X z * Wᴴ := by
  let f : Matrix n n ℂ →+* Matrix q q ℂ :=
    { toFun := fun Y => W * Y * Wᴴ
      map_one' := by rw [Matrix.mul_one, h2]
      map_mul' := fun Y Y' => by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul]
      map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
      map_add' := fun Y Y' => by rw [Matrix.mul_add, Matrix.add_mul] }
  have hc : Continuous f := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have e : z • -(W * X * Wᴴ) = f (z • -X) := by
    show _ = W * (z • -X) * Wᴴ
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul]
  rw [heat, heat, e]
  exact (map_exp_of_mem_ball (𝕂 := ℂ) f hc _ (by simp [expSeries_radius_eq_top])).symm

end Thermal

namespace DarkForm

variable {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)

/-- The bright mode `j`. -/
abbrev br (j : Fin T.a) : Fin L := lo T.le j

/-- The dark mode `j`. -/
abbrev dk (j : Fin (L - T.a)) : Fin L := hi T.a j

lemma dep_br (j : Fin T.a) : T.K.dep (T.br j) ≠ none := by
  rw [Ne, T.dark, lo_val]; exact not_le.mpr j.2

lemma dep_dk (j : Fin (L - T.a)) : T.K.dep (T.dk j) = none := by
  rw [T.dark, hi_val]; omega

lemma depth_dk (j : Fin (L - T.a)) : T.K.depth (T.dk j) = 0 := by
  simp [KrylovForm.depth, T.dep_dk j]

/-- The sign classes of the bright modes. -/
def sb (j : Fin T.a) : Bool := T.K.sgn (T.br j)

/-- The sign classes of the dark modes. -/
def sd (j : Fin (L - T.a)) : Bool := T.K.sgn (T.dk j)

/-- The standard bright mode `j` on the bright Fock space. -/
noncomputable abbrev cb (j : Fin T.a) : Op m T.a := cs T.sb j

/-- The standard dark mode `j` on the dark Fock space. -/
noncomputable def xd (j : Fin (L - T.a)) :
    Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ :=
  if T.sd j then jw j else (jw j)ᴴ

/-- The bright modes of depth zero: the enlarged impurity. -/
def shell : Finset (Fin T.a) := Finset.univ.filter fun j => T.K.depth (T.br j) = 0

/-- The hybridization operator on the bright Fock space. -/
noncomputable def Wb (α : Fin m) : Op m T.a := ∑ j, hybMat D T.K.u α (T.br j) • T.cb j

/-- The enlarged-impurity part on the bright Fock space. -/
noncomputable def Kb : Op m T.a :=
  imp D.Himp + ∑ α, ((d α)ᴴ * T.Wb α + (T.Wb α)ᴴ * d α) +
    ∑ j ∈ T.shell, ∑ k ∈ T.shell, bathMat D T.K.u (T.br j) (T.br k) • ((T.cb j)ᴴ * T.cb k) +
      T.K.cst • 1

/-- The coupling of the bright mode `i` to the enlarged impurity. -/
noncomputable def Xb (i : Fin T.a) : Op m T.a :=
  if T.sb i then ∑ k ∈ T.shell, bathMat D T.K.u (T.br i) (T.br k) • T.cb k
  else -∑ k ∈ T.shell, bathMat D T.K.u (T.br k) (T.br i) • (T.cb k)ᴴ

/-- The dark Hamiltonian: quadratic in the dark modes. -/
noncomputable def Hdark : Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ :=
  ∑ j, ∑ k, bathMat D T.K.u (T.dk j) (T.dk k) • ((T.xd j)ᴴ * T.xd k)

/-- The dark operator that the bright mode `j` couples to. -/
noncomputable def Bd (j : Fin T.a) : Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ :=
  ∑ k, bathMat D T.K.u (T.br j) (T.dk k) • T.xd k

/-- The coupling of the bright mode `j` to the dark modes. -/
noncomputable def Cb (j : Fin T.a) :
    Matrix (Occ m T.a × Finset (Fin (L - T.a))) (Occ m T.a × Finset (Fin (L - T.a))) ℂ :=
  ((T.cb j)ᴴ * pb m T.a) ⊗ₖ T.Bd j + (pb m T.a * T.cb j) ⊗ₖ (T.Bd j)ᴴ

/-- The residual coupling of the enlarged impurity to the dark modes. -/
noncomputable def Vres :
    Matrix (Occ m T.a × Finset (Fin (L - T.a))) (Occ m T.a × Finset (Fin (L - T.a))) ℂ :=
  ∑ j ∈ T.shell, T.Cb j

lemma sum_nonres {M : Type*} [AddCommMonoid M] (F : Fin L → M) :
    ∑ k ∈ T.K.nonres, F k = ∑ j ∈ T.shell, F (T.br j) + ∑ j, F (T.dk j) := by
  rw [KrylovForm.nonres, Finset.sum_filter, sum_lohi T.le, shell, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp [T.depth_dk j]

lemma toBD_d (α : Fin m) : toBD T.le (d α : Op m L) = (d α : Op m T.a) ⊗ₖ 1 := toBD_imp T.le _

lemma toBD_br (j : Fin T.a) : toBD T.le (T.K.sc (m := m) (T.br j)) = T.cb j ⊗ₖ 1 :=
  toBD_cs_lo T.le _ j

lemma toBD_dk (j : Fin (L - T.a)) : toBD T.le (T.K.sc (m := m) (T.dk j)) = pb m T.a ⊗ₖ T.xd j :=
  toBD_cs_hi T.le _ j

lemma toBD_qa (j : Fin T.a) : toBD T.le (qa (m := m) (T.br j)) = qa j ⊗ₖ 1 := toBD_cs_lo T.le _ j

lemma hyb_dk (α : Fin m) (j : Fin (L - T.a)) : hybMat D T.K.u α (T.dk j) = 0 := by
  by_contra h
  have := T.K.hyb α _ h
  rw [T.dep_dk j] at this
  exact absurd this (by simp)

lemma toBD_Wop (α : Fin m) : toBD T.le (T.K.Wop (m := m) α) = T.Wb α ⊗ₖ 1 := by
  rw [KrylovForm.Wop, sum_lohi T.le]
  simp only [T.hyb_dk, zero_smul, Finset.sum_const_zero, add_zero, map_sum, map_smul, T.toBD_br,
    Wb, sum_kron, smul_kronecker]

lemma toBD_hyb : toBD T.le (∑ α, ((d α)ᴴ * T.K.Wop α + (T.K.Wop α)ᴴ * d α) : Op m L) =
    (∑ α, ((d α)ᴴ * T.Wb α + (T.Wb α)ᴴ * d α)) ⊗ₖ 1 := by
  simp only [map_sum, map_add, map_mul, toBD_conj, T.toBD_d, T.toBD_Wop, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, sum_kron, add_kronecker]

lemma toBD_bb : toBD T.le (∑ j ∈ T.shell, ∑ k ∈ T.shell, bathMat D T.K.u (T.br j) (T.br k) •
    ((T.K.sc (m := m) (T.br j))ᴴ * T.K.sc (T.br k))) =
      (∑ j ∈ T.shell, ∑ k ∈ T.shell,
        bathMat D T.K.u (T.br j) (T.br k) • ((T.cb j)ᴴ * T.cb k)) ⊗ₖ 1 := by
  simp only [map_sum, map_smul, map_mul, toBD_conj, T.toBD_br, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, sum_kron, smul_kronecker]

lemma toBD_dd : toBD T.le (∑ j, ∑ k, bathMat D T.K.u (T.dk j) (T.dk k) •
    ((T.K.sc (m := m) (T.dk j))ᴴ * T.K.sc (T.dk k))) = 1 ⊗ₖ T.Hdark := by
  simp only [map_sum, map_smul, map_mul, toBD_conj, T.toBD_dk, conjTranspose_kronecker, pb_conj,
    ← mul_kronecker_mul, pb_sq, Hdark, kron_sum, kronecker_smul]

lemma Bd_conj (j : Fin T.a) :
    (T.Bd j)ᴴ = ∑ k, bathMat D T.K.u (T.dk k) (T.br j) • (T.xd k)ᴴ := by
  rw [Bd, conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [conjTranspose_smul, bathMat_star]

lemma toBD_bd : toBD T.le (∑ j ∈ T.shell, ∑ k, bathMat D T.K.u (T.br j) (T.dk k) •
    ((T.K.sc (m := m) (T.br j))ᴴ * T.K.sc (T.dk k))) =
      ∑ j ∈ T.shell, ((T.cb j)ᴴ * pb m T.a) ⊗ₖ T.Bd j := by
  simp only [map_sum, map_smul, map_mul, toBD_conj, T.toBD_br, T.toBD_dk, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, Bd, kron_sum, kronecker_smul]

lemma toBD_db : toBD T.le (∑ j, ∑ k ∈ T.shell, bathMat D T.K.u (T.dk j) (T.br k) •
    ((T.K.sc (m := m) (T.dk j))ᴴ * T.K.sc (T.br k))) =
      ∑ k ∈ T.shell, (pb m T.a * T.cb k) ⊗ₖ (T.Bd k)ᴴ := by
  simp only [map_sum, map_smul, map_mul, toBD_conj, T.toBD_br, T.toBD_dk, conjTranspose_kronecker,
    pb_conj, ← mul_kronecker_mul, Matrix.mul_one, Bd_conj, kron_sum, kronecker_smul]
  exact Finset.sum_comm

lemma nonres_split (G : Fin L → Fin L → Op m L) :
    ∑ j ∈ T.K.nonres, ∑ k ∈ T.K.nonres, G j k =
      ∑ j ∈ T.shell, ∑ k ∈ T.shell, G (T.br j) (T.br k) +
        ∑ j ∈ T.shell, ∑ k, G (T.br j) (T.dk k) + ∑ j, ∑ k ∈ T.shell, G (T.dk j) (T.br k) +
          ∑ j, ∑ k, G (T.dk j) (T.dk k) := by
  simp only [T.sum_nonres, Finset.sum_add_distrib]
  abel

/-- **The enlarged-impurity part splits**: the bright part, the dark Hamiltonian, and the coupling
    of the soft shell to the dark modes. -/
theorem toBD_Kop : toBD T.le (T.K.Kop (m := m)) = T.Kb ⊗ₖ 1 + 1 ⊗ₖ T.Hdark + T.Vres := by
  rw [KrylovForm.Kop, T.nonres_split, map_add, map_add, map_add, map_add, map_add, map_add,
    toBD_imp, T.toBD_hyb, T.toBD_bb, T.toBD_bd, T.toBD_db, T.toBD_dd, map_smul, map_one, Kb, Vres]
  simp only [Cb, Finset.sum_add_distrib, add_kronecker, smul_kronecker, one_kronecker_one]
  abel

lemma lt_of_res (i : T.K.Res) : (i.1 : ℕ) < T.a := by
  by_contra h
  have h1 := (T.dark i.1).mpr (not_lt.mp h)
  have h2 := i.2
  simp [KrylovForm.depth, h1] at h2

/-- A residual mode as a bright mode. -/
def bix (i : T.K.Res) : Fin T.a := ⟨i.1, T.lt_of_res i⟩

lemma br_bix (i : T.K.Res) : T.br (T.bix i) = i.1 := rfl

lemma bix_inj {i j : T.K.Res} : T.bix i = T.bix j ↔ i = j := by
  simp [bix, Fin.ext_iff, Subtype.ext_iff]

lemma shell_ne (i : T.K.Res) {j : Fin T.a} (hj : j ∈ T.shell) : j ≠ T.bix i := by
  rintro rfl
  simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and, br_bix] at hj
  have := i.2
  omega

lemma res_dk (i : T.K.Res) (k : Fin (L - T.a)) : bathMat D T.K.u i.1 (T.dk k) = 0 := by
  by_contra h
  have h1 := (T.K.chain _ _ h (by rw [T.K.band_res i.2]; simp)).1.mpr (T.dep_dk k)
  have h2 := i.2
  simp [KrylovForm.depth, h1] at h2

lemma dk_res (i : T.K.Res) (k : Fin (L - T.a)) : bathMat D T.K.u (T.dk k) i.1 = 0 := by
  rw [← bathMat_star, T.res_dk, star_zero]

lemma toBD_qa' (i : T.K.Res) : toBD T.le (qa (m := m) i.1) = qa (T.bix i) ⊗ₖ 1 :=
  T.toBD_qa (T.bix i)

lemma toBD_Xop (i : T.K.Res) : toBD T.le (T.K.Xop (m := m) i.1) = T.Xb (T.bix i) ⊗ₖ 1 := by
  unfold KrylovForm.Xop Xb
  simp only [sb, br_bix]
  by_cases h : T.K.sgn i.1
  · simp only [h, ite_true]
    rw [T.sum_nonres]
    simp only [T.res_dk, zero_smul, Finset.sum_const_zero, add_zero, map_sum, map_smul, T.toBD_br,
      sum_kron, smul_kronecker]
  · simp only [h, ite_false, Bool.false_eq_true]
    rw [T.sum_nonres]
    simp only [T.dk_res, zero_smul, Finset.sum_const_zero, add_zero, map_neg, map_sum, map_smul,
      toBD_conj, T.toBD_br, conjTranspose_kronecker, conjTranspose_one, sum_kron, smul_kronecker,
      neg_kron]

lemma bathR_res : T.K.bathR (m := m) = ∑ i : T.K.Res, ∑ j : T.K.Res,
    T.K.qmat i.1 j.1 • ((qa (m := m) i.1)ᴴ * qa j.1) := by
  rw [KrylovForm.bathR]
  symm
  rw [T.K.sum_res' (fun i => ∑ j : T.K.Res, T.K.qmat i j.1 • ((qa (m := m) i)ᴴ * qa j.1))]
  exact Finset.sum_congr rfl fun i _ =>
    T.K.sum_res' (fun j => T.K.qmat i j • ((qa (m := m) i)ᴴ * qa j))

lemma hybR_res : T.K.hybR (m := m) =
    ∑ i : T.K.Res, ((qa (m := m) i.1)ᴴ * T.K.Xop i.1 + (T.K.Xop i.1)ᴴ * qa i.1) :=
  (T.K.sum_res' (fun i => (qa (m := m) i)ᴴ * T.K.Xop i + (T.K.Xop i)ᴴ * qa i)).symm

lemma toBD_bathR : toBD T.le (T.K.bathR (m := m)) = (∑ i : T.K.Res, ∑ j : T.K.Res,
    T.K.qmat i.1 j.1 • ((qa (m := m) (T.bix i))ᴴ * qa (T.bix j))) ⊗ₖ 1 := by
  rw [T.bathR_res]
  simp only [map_sum, map_smul, map_mul, toBD_conj, T.toBD_qa', conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, sum_kron, smul_kronecker]

lemma toBD_hybR : toBD T.le (T.K.hybR (m := m)) = (∑ i : T.K.Res,
    ((qa (m := m) (T.bix i))ᴴ * T.Xb (T.bix i) + (T.Xb (T.bix i))ᴴ * qa (T.bix i))) ⊗ₖ 1 := by
  rw [T.hybR_res]
  simp only [map_sum, map_add, map_mul, toBD_conj, T.toBD_qa', T.toBD_Xop, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, sum_kron, add_kronecker]

lemma Kb_herm (hH : D.Himp.IsHermitian) : (T.Kb (m := m)).IsHermitian := by
  unfold Kb
  refine ((IsHermitian.add ?_ ?_).add ?_).add ?_
  · unfold IsHermitian; rw [imp_conj, hH.eq]
  · unfold IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, add_comm]
  · unfold IsHermitian
    simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_conjTranspose]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [bathMat_star]
  · unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_one, KrylovForm.cst, star_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => bathMat_star _ j j

lemma Wb_anti (α : Fin m) (i : T.K.Res) :
    Anti (T.Wb α) (qa (T.bix i)) ∧ Anti (T.Wb α) (qa (T.bix i))ᴴ := by
  have h0 : hybMat D T.K.u α (T.br (T.bix i)) = 0 := T.K.hyb_res (T.K.mem_resid i)
  constructor <;> refine Anti.sum _ fun k _ => ?_ <;> by_cases hk : k = T.bix i
  · rw [hk, h0, zero_smul]; exact Anti.zero _
  · exact (cs_qa _ hk).smul _
  · rw [hk, h0, zero_smul]; exact Anti.zero _
  · exact (cs_qaH _ hk).smul _

lemma Kb_comm (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)) (i : T.K.Res) :
    Commute (T.Kb (m := m)) (qa (T.bix i)) := by
  unfold Kb
  refine ((Commute.add_left ?_ ?_).add_left ?_).add_left ?_
  · exact (cs_imp hpar _ _).symm
  · refine Commute.sum_left _ _ _ fun α _ => Commute.add_left ?_ ?_
    · exact Anti.mul_comm (qaH_d _ α).conj (T.Wb_anti α i).1
    · exact Anti.mul_comm (T.Wb_anti α i).2.conj (qa_d _ α)
  · refine Commute.sum_left _ _ _ fun j hj => Commute.sum_left _ _ _ fun k hk => ?_
    exact (Anti.mul_comm (cs_qaH _ (T.shell_ne i hj)).conj
      (cs_qa _ (T.shell_ne i hk))).smul_left _
  · exact (Commute.one_left _).smul_left _

lemma Xb_anti (i : Fin T.a) (j : T.K.Res) :
    Anti (T.Xb (m := m) i) (qa (T.bix j)) ∧ Anti (T.Xb (m := m) i) (qa (T.bix j))ᴴ := by
  unfold Xb
  split_ifs
  · exact ⟨Anti.sum _ fun k hk => (cs_qa _ (T.shell_ne j hk)).smul _,
      Anti.sum _ fun k hk => (cs_qaH _ (T.shell_ne j hk)).smul _⟩
  · exact ⟨(Anti.sum _ fun k hk => (cs_qaH _ (T.shell_ne j hk)).conj.smul _).neg,
      (Anti.sum _ fun k hk => (cs_qa _ (T.shell_ne j hk)).conj'.smul _).neg⟩

lemma Xb_depth (i : T.K.Res) (h : T.K.depth i.1 ≠ 1) : T.Xb (m := m) (T.bix i) = 0 := by
  have h2 : 2 ≤ T.K.depth i.1 := by have := i.2; omega
  have hz : ∀ k ∈ T.shell, bathMat D T.K.u i.1 (T.br k) = 0 ∧
      bathMat D T.K.u (T.br k) i.1 = 0 := fun k hk => by
    simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have h1 := T.K.depth_one h2 hk
    refine ⟨h1, ?_⟩
    rw [← bathMat_star, h1, star_zero]
  unfold Xb
  split_ifs
  · exact Finset.sum_eq_zero fun k hk => by rw [br_bix, (hz k hk).1, zero_smul]
  · rw [Finset.sum_eq_zero fun k hk => by rw [br_bix, (hz k hk).2, zero_smul], neg_zero]

lemma Xb_le (i : Fin T.a) :
    (((∑ k ∈ T.shell, ‖bathMat D T.K.u (T.br i) (T.br k)‖ ^ 2 : ℝ) : ℂ) • (1 : Op m T.a) -
      (T.Xb i)ᴴ * T.Xb i).PosSemidef := by
  set q : Fin T.a → ℂ := fun k => if k ∈ T.shell then bathMat D T.K.u (T.br i) (T.br k) else 0
  set B : Op m T.a := ∑ k, q k • T.cb k
  have hq : ∑ k ∈ T.shell, ‖bathMat D T.K.u (T.br i) (T.br k)‖ ^ 2 = ∑ k, ‖q k‖ ^ 2 := by
    rw [← Finset.univ_inter T.shell, ← Finset.sum_ite_mem]
    exact Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ T.shell <;> simp [q, hk]
  have hB : B = ∑ k ∈ T.shell, bathMat D T.K.u (T.br i) (T.br k) • T.cb k := by
    rw [← Finset.univ_inter T.shell, ← Finset.sum_ite_mem]
    exact Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ T.shell <;> simp [q, hk]
  have hBH : Bᴴ = ∑ k ∈ T.shell, bathMat D T.K.u (T.br k) (T.br i) • (T.cb k)ᴴ := by
    rw [hB, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [conjTranspose_smul, bathMat_star]
  have hc := cs_B_car (m := m) T.sb q
  rw [hq]
  unfold Xb
  split_ifs
  · rw [← hB, ← hc, add_sub_cancel_left]
    exact posSemidef_self_mul_conjTranspose B
  · rw [← hBH, conjTranspose_neg, conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, ← hc, add_sub_cancel_right]
    exact posSemidef_conjTranspose_mul_self B

/-- The residual-bath modes occupied in a bright basis state. -/
def occ (x : Occ m T.a) : Finset T.K.Res := Finset.univ.filter fun i => T.bix i ∈ x.2

lemma num (i : T.K.Res) :
    (qa (m := m) (T.bix i))ᴴ * qa (T.bix i) = diagonal fun x => if i ∈ T.occ x then 1 else 0 := by
  rw [qa, cs, conjTranspose_kronecker, parity_conj, ← mul_kronecker_mul, parity_sq]
  simp only [ite_true]
  rw [jw_number]
  ext ⟨S, T'⟩ ⟨S', T''⟩
  simp only [kroneckerMap_apply, Matrix.one_apply, diagonal_apply, occ, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  by_cases h1 : S = S' <;> by_cases h2 : T' = T''
  · subst h1 h2; simp
  all_goals simp [h1, h2]

lemma fiber (S : Finset T.K.Res) :
    (Finset.univ.filter (T.occ (m := m) · = S)).card ≤ 2 ^ (m + T.shell.card) := by
  rw [pow_add]
  have hT : ((Finset.univ : Finset (Finset (Fin m))) ×ˢ T.shell.powerset).card =
      2 ^ m * 2 ^ T.shell.card := by
    rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  rw [← hT]
  refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2 ∩ T.shell)) (fun x _ => ?_) ?_
  · simp
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx hy
    simp only [Prod.mk.injEq] at hxy
    refine Prod.ext hxy.1 (Finset.ext fun k => ?_)
    by_cases hk : k ∈ T.shell
    · have := congrArg (k ∈ ·) hxy.2
      simpa [hk] using this
    · have hk' : 1 ≤ T.K.depth (T.br k) := by
        simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        omega
      have e1 : (⟨T.br k, hk'⟩ : T.K.Res) ∈ T.occ x ↔ (⟨T.br k, hk'⟩ : T.K.Res) ∈ T.occ y := by
        rw [hx, hy]
      have e2 : ∀ z : Occ m T.a, (⟨T.br k, hk'⟩ : T.K.Res) ∈ T.occ z ↔ k ∈ z.2 := fun z => by
        simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      rwa [e2, e2] at e1

lemma real_smul_one (r : ℝ) : r • (1 : Op m T.a) = (r : ℂ) • 1 := by
  ext a b; simp [Matrix.smul_apply]

variable (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J) (hH : D.Himp.IsHermitian)
  (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))

/-- **The bright depth model.** The residual bath of the Krylov form on the Fock space of the
    impurity and the bright modes only: same bands, depths and bath matrix as
    `KrylovForm.depthModel`, with the enlarged impurity `Kb` and couplings `Xb` restricted to the
    bright modes. -/
noncomputable def depthModel : DepthModel (Occ m T.a) T.K.Res where
  L := nlev ω J
  band i := ⟨T.K.lev i, Nat.lt_succ_of_le (T.K.lev_le hω hJ i)⟩
  depth i := T.K.depth i
  one_le_depth i := i.2
  a i := qa (T.bix i)
  anti i j := cs_anti _ _ _
  car i j := by rw [qa, qa, cs_car]; simp [T.bix_inj]
  ω := ω
  ω_pos := hω
  J := J
  E := T.K.qmat.submatrix Subtype.val Subtype.val
  E_herm := T.K.qmat_herm.submatrix _
  E_band := (T.K.depthModel hω hJ0 hJ hH hpar).E_band
  E_norm := T.K.E_norm hJ0 hJ
  pos := (T.K.depthModel hω hJ0 hJ hH hpar).pos
  K := T.Kb
  K_herm := T.Kb_herm hH
  K_comm i := T.Kb_comm hpar i
  X i := T.Xb (T.bix i)
  X_anti i j := (T.Xb_anti _ j).1
  X_antiH i j := (T.Xb_anti _ j).2
  X_depth i h := T.Xb_depth i h
  ξ ℓ := ∑ i ∈ Finset.univ.filter (fun i : T.K.Res => T.K.lev i = ℓ),
    ∑ k ∈ T.shell, ‖bathMat D T.K.u i (T.br k)‖ ^ 2
  X_le ℓ := by
    have hF : Finset.univ.filter (fun i : T.K.Res =>
        (⟨T.K.lev i, Nat.lt_succ_of_le (T.K.lev_le hω hJ i)⟩ : Fin (nlev ω J + 1)) = ℓ) =
        Finset.univ.filter (fun i : T.K.Res => T.K.lev i = ℓ) :=
      Finset.filter_congr fun i _ => Fin.ext_iff
    rw [hF, real_smul_one, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact posSemidef_sum _ fun i _ => T.Xb_le (T.bix i)

/-- The Fock basis of the bright depth model: `c = m + #(enlarged impurity)`. -/
noncomputable def depthFrame : (T.depthModel hω hJ0 hJ hH hpar).Frame where
  occ := T.occ
  num i := T.num i
  c := m + T.shell.card
  fiber := T.fiber

/-- **The rotated Hamiltonian on bright ⊗ dark.** `toBD` reorders the Fock basis into the bright
    and dark parts; the rotated Hamiltonian becomes `H_bright ⊗ 1 + 1 ⊗ H_dark + V_res`. -/
theorem toBD_hamStd : toBD T.le (hamStd D.Himp (hybMat D T.K.u) (bathMat D T.K.u) T.K.sgn) =
    (T.depthModel hω hJ0 hJ hH hpar).H ⊗ₖ 1 + 1 ⊗ₖ T.Hdark + T.Vres := by
  have hb : (T.depthModel hω hJ0 hJ hH hpar).bathH = ∑ i : T.K.Res, ∑ j : T.K.Res,
      T.K.qmat i.1 j.1 • ((qa (m := m) (T.bix i))ᴴ * qa (T.bix j)) := rfl
  have hy : (T.depthModel hω hJ0 hJ hH hpar).hybH = ∑ i : T.K.Res,
      ((qa (m := m) (T.bix i))ᴴ * T.Xb (T.bix i) + (T.Xb (T.bix i))ᴴ * qa (T.bix i)) := rfl
  have hk : (T.depthModel hω hJ0 hJ hH hpar).K = T.Kb := rfl
  rw [T.K.hamStd_split, map_add, map_add, T.toBD_Kop, T.toBD_bathR, T.toBD_hybR, DepthModel.H, hb,
    hy, hk, add_kronecker, add_kronecker]
  abel

/-- **Eq. (3.17) for the bright depth model.** `κ ≤ 8 m (nlev + 1)`. -/
theorem depthModel_kappa :
    (T.depthModel hω hJ0 hJ hH hpar).κ ≤ 8 * m * ((nlev ω J : ℝ) + 1) := by
  refine le_trans ?_ (T.K.depthModel_kappa hω hJ0 hJ hH hpar)
  unfold DepthModel.κ DepthModel.ωl
  refine Finset.sum_le_sum fun ℓ _ => div_le_div_of_nonneg_right ?_ (by positivity)
  show ∑ i ∈ Finset.univ.filter (fun i : T.K.Res => T.K.lev i = ℓ),
      ∑ k ∈ T.shell, ‖bathMat D T.K.u i (T.br k)‖ ^ 2 ≤
    ∑ i ∈ Finset.univ.filter (fun i : T.K.Res => T.K.lev i = ℓ),
      ∑ k ∈ T.K.nonres, ‖bathMat D T.K.u i k‖ ^ 2
  refine Finset.sum_le_sum fun i _ => ?_
  rw [T.sum_nonres]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The Fock unitary of the Krylov form followed by the split into bright and dark parts. -/
noncomputable def Uf : Matrix (Occ m L) (Occ m T.a × Finset (Fin (L - T.a))) ℂ :=
  T.K.U * permBD T.le

lemma Uf_left : T.Ufᴴ * T.Uf = 1 := by
  rw [Uf, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T.K.Uᴴ, T.K.U_left,
    Matrix.one_mul, permBD_left]

lemma Uf_right : T.Uf * T.Ufᴴ = 1 := by
  rw [Uf, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (permBD T.le), permBD_right,
    Matrix.one_mul, T.K.U_right]

lemma Uf_conj (X : Op m L) : T.Uf * toBD T.le X * T.Ufᴴ = T.K.U * X * T.K.Uᴴ := by
  have e : T.Uf * toBD T.le X * T.Ufᴴ =
      T.K.U * (permBD T.le * toBD T.le X * (permBD T.le)ᴴ) * T.K.Uᴴ := by
    simp only [Uf, conjTranspose_mul, Matrix.mul_assoc]
  rw [e, permBD_toBD]

/-- **Tensor factorization of the impurity.** `X ⊗ 1` on bright ⊗ dark is the impurity
    operator `X`. -/
theorem Uf_imp (X : IOp m) : T.Uf * ((imp X : Op m T.a) ⊗ₖ 1) * T.Ufᴴ = imp X := by
  rw [← toBD_imp T.le, T.Uf_conj, T.K.U_imp]

/-- **Tensor factorization of the bright modes.** The bright mode `j` is `c_j ⊗ 1`, with the
    Jordan–Wigner string over the impurity and the bright modes only. -/
theorem Uf_bright (j : Fin T.a) :
    T.Uf * (T.cb j ⊗ₖ 1) * T.Ufᴴ = D.ann (T.K.u (T.br j)) := by
  rw [← T.toBD_br, T.Uf_conj]; exact T.K.U_mode _

/-- **Tensor factorization of the dark modes.** The dark mode `j` is `pb ⊗ x_j`, with `pb` the
    parity of the impurity and the bright modes. -/
theorem Uf_dark (j : Fin (L - T.a)) :
    T.Uf * (pb m T.a ⊗ₖ T.xd j) * T.Ufᴴ = D.ann (T.K.u (T.dk j)) := by
  rw [← T.toBD_dk, T.Uf_conj]; exact T.K.U_mode _

/-- **The Hamiltonian on bright ⊗ dark**: `H = 𝒰 (H_bright ⊗ 1 + 1 ⊗ H_dark + V_res) 𝒰†`. -/
theorem ham_eq :
    D.Ham = T.Uf * ((T.depthModel hω hJ0 hJ hH hpar).H ⊗ₖ 1 + 1 ⊗ₖ T.Hdark + T.Vres) * T.Ufᴴ := by
  rw [← T.toBD_hamStd hω hJ0 hJ hH hpar, T.Uf_conj, T.K.ham]

include hω hJ in
/-- **Size of the enlarged impurity.** At most `m` modes per signed band and `2 (nlev + 2)`
    signed bands: `#(enlarged impurity) ≤ 2 m (nlev + 2)`, independent of the dark modes. -/
theorem card_shell : T.shell.card ≤ 2 * m * (nlev ω J + 2) := by
  set s := Finset.univ.filter fun k : Fin L => T.K.dep k = some 0
  have h1 : T.shell.card ≤ s.card := by
    refine Finset.card_le_card_of_injOn T.br (fun j hj => ?_) fun j _ k _ h => (lo_inj T.le).mp h
    have hj' : T.K.depth (T.br j) = 0 := by simpa [shell] using hj
    simp only [s, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
    have := T.dep_br j
    unfold KrylovForm.depth at hj'
    cases h : T.K.dep (T.br j) with
    | none => exact absurd h this
    | some d => rw [h] at hj'; simp only [Option.getD_some] at hj'; rw [hj']
  set Bs : Finset (Bool × Option ℕ) :=
    Finset.univ ×ˢ insert none ((Finset.range (nlev ω J + 1)).image some)
  have hBs : Bs.card ≤ 2 * (nlev ω J + 2) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    refine Nat.mul_le_mul_left 2 ((Finset.card_insert_le _ _).trans ?_)
    have := Finset.card_image_le (s := Finset.range (nlev ω J + 1)) (f := some)
    rw [Finset.card_range] at this
    omega
  have hmem : ∀ k ∈ s, T.K.band k ∈ Bs := fun k _ => by
    simp only [Bs, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, Finset.mem_range]
    cases h : (T.K.band k).2 with
    | none => exact Or.inl rfl
    | some ℓ => exact Or.inr ⟨ℓ, Nat.lt_succ_of_le (T.K.level_le_nlev hω hJ h), rfl⟩
  have h2 : s.card ≤ Bs.card * m := by
    rw [Finset.card_eq_sum_card_fiberwise hmem]
    refine (Finset.sum_le_sum fun b _ => ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    refine (Finset.card_le_card fun k hk => ?_).trans (T.K.shell_card b 0)
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.2, hk.1⟩
  calc T.shell.card ≤ Bs.card * m := h1.trans h2
    _ ≤ 2 * (nlev ω J + 2) * m := Nat.mul_le_mul_right m hBs
    _ = 2 * m * (nlev ω J + 2) := by ring

lemma Bd_eq (j : Fin T.a) :
    T.Bd j = (dmod T.sd fun k => bathMat D T.K.u (T.br j) (T.dk k)).B₀ 0 := by
  simp only [Bd, DiscreteModel.B₀, dmod_c₀, xd]
  rfl

/-- The strength `‖(M_jk)_{k dark}‖` of the coupling of the bright mode `j` to the dark modes. -/
noncomputable def rb (j : Fin T.a) : ℝ := √(∑ k, ‖bathMat D T.K.u (T.br j) (T.dk k)‖ ^ 2)

lemma rb_nonneg (j : Fin T.a) : 0 ≤ T.rb j := Real.sqrt_nonneg _

lemma Cb_herm (j : Fin T.a) : (T.Cb (m := m) j).IsHermitian := by
  unfold IsHermitian Cb
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, pb_conj, add_comm]

/-- **The coupling of one bright mode to the dark modes** has norm at most `‖(M_jk)_k‖`. -/
theorem norm_Cb (j : Fin T.a) : ‖T.Cb (m := m) j‖ ≤ T.rb j := by
  set q : Fin (L - T.a) → ℂ := fun k => bathMat D T.K.u (T.br j) (T.dk k)
  set E := dmod T.sd q
  have hB : T.Bd j = E.B₀ 0 := T.Bd_eq j
  have hv0 : 0 ≤ E.vsq 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrb : T.rb j = √(E.vsq 0) := rfl
  rcases hv0.eq_or_lt with h0 | h0
  · have hq : ∀ k, q k = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0.symm k
        (Finset.mem_univ _)
      simpa [E, dmod] using this
    have hB0 : T.Bd j = 0 := Finset.sum_eq_zero fun k _ => by
      rw [show bathMat D T.K.u (T.br j) (T.dk k) = q k from rfl, hq, zero_smul]
    rw [Cb, hB0, conjTranspose_zero, kronecker_zero, kronecker_zero, add_zero, norm_zero]
    exact T.rb_nonneg j
  · set r := √(E.vsq 0)
    have hr0 : 0 < r := Real.sqrt_pos.mpr h0
    have hrr : (r : ℂ) * r = E.vsq 0 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hst : star (r⁻¹ : ℂ) = (r⁻¹ : ℂ) := by simp
    set d : Matrix (Occ m T.a × Finset (Fin (L - T.a))) (Occ m T.a × Finset (Fin (L - T.a))) ℂ :=
      T.cb j ⊗ₖ 1
    set b : Matrix (Occ m T.a × Finset (Fin (L - T.a))) (Occ m T.a × Finset (Fin (L - T.a))) ℂ :=
      (r⁻¹ : ℂ) • (pb m T.a ⊗ₖ E.B₀ 0)
    have hsd : star d = (T.cb j)ᴴ ⊗ₖ 1 := by
      rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]
    have hsb : star b = (r⁻¹ : ℂ) • (pb m T.a ⊗ₖ (E.B₀ 0)ᴴ) := by
      rw [star_eq_conjTranspose, conjTranspose_smul, conjTranspose_kronecker, pb_conj, hst]
    have key := norm_hybridization_le_one d b
      (by rw [← mul_kronecker_mul, cs_sq, zero_kronecker])
      (by rw [smul_mul_smul_comm, ← mul_kronecker_mul, E.B₀_sq, kronecker_zero, smul_zero])
      (by
        rw [hsd, ← mul_kronecker_mul, ← mul_kronecker_mul, ← add_kronecker, add_comm, cs_car]
        simp)
      (by
        rw [hsb, smul_mul_smul_comm, smul_mul_smul_comm, ← mul_kronecker_mul,
          ← mul_kronecker_mul, pb_sq, ← smul_add, ← kronecker_add, E.B₀_car, kronecker_smul,
          one_kronecker_one, smul_smul, ← hrr]
        have : (r⁻¹ : ℂ) * (r⁻¹ : ℂ) * ((r : ℂ) * r) = 1 := by field_simp
        rw [this, one_smul])
      (by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_neg, ← mul_kronecker_mul, ← mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, cs_pb, neg_kron])
      (by
        rw [hsb, mul_smul_comm, smul_mul_assoc, ← smul_neg, ← mul_kronecker_mul,
          ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, cs_pb, neg_kron])
    have e : T.Cb j = (r : ℂ) • (star d * b + star b * d) := by
      rw [hsd, hsb, mul_smul_comm, smul_mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, ← smul_add, smul_smul, mul_inv_cancel₀ hr', one_smul, Cb,
        hB]
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hrb]
    exact mul_le_of_le_one_right hr0.le key

lemma rb_hard {j : Fin T.a} (h : (T.K.band (T.br j)).2 ≠ none) (k : Fin (L - T.a)) :
    bathMat D T.K.u (T.br j) (T.dk k) = 0 := by
  by_contra h1
  exact T.dep_br j ((T.K.chain _ _ h1 h).1.mpr (T.dep_dk k))

lemma rb_eq_zero {j : Fin T.a} (h : ∀ k, bathMat D T.K.u (T.br j) (T.dk k) = 0) : T.rb j = 0 := by
  simp [rb, h]

lemma rb_le {j : Fin T.a} (h : (T.K.band (T.br j)).2 = none) : T.rb j ≤ ω := by
  have hω : 0 ≤ ω := (norm_nonneg _).trans (T.K.norm_hOne_soft h)
  have hb := (T.K.u.orthonormal.comp T.dk fun k k' h => hi_inj.mp h).sum_inner_products_le
    (D.hOne (T.K.u (T.br j))) (s := Finset.univ)
  have hn := T.K.norm_hOne_soft h
  rw [rb, Real.sqrt_le_left hω]
  refine le_trans ?_ (hb.trans (pow_le_pow_left₀ (norm_nonneg _) hn 2))
  exact le_of_eq (Finset.sum_congr rfl fun k _ => rfl)

lemma dep_shell {j : Fin T.a} (hj : j ∈ T.shell) : T.K.dep (T.br j) = some 0 := by
  have hj' : T.K.depth (T.br j) = 0 := by simpa [shell] using hj
  unfold KrylovForm.depth at hj'
  cases h : T.K.dep (T.br j) with
  | none => exact absurd h (T.dep_br j)
  | some d => rw [h] at hj'; simp only [Option.getD_some] at hj'; rw [hj']

/-- At most `2m` modes of the enlarged impurity are soft: `m` per sign. -/
theorem card_soft : (T.shell.filter fun j => (T.K.band (T.br j)).2 = none).card ≤ 2 * m := by
  set F := fun b : Bool => Finset.univ.filter fun k : Fin L =>
    T.K.band k = (b, none) ∧ T.K.dep k = some 0
  refine (Finset.card_le_card_of_injOn T.br (t := F true ∪ F false) (fun j hj => ?_)
    fun j _ k _ h => (lo_inj T.le).mp h).trans ((Finset.card_union_le _ _).trans ?_)
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
    have h0 := T.dep_shell hj.1
    simp only [F, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_union, Set.mem_ofPred_eq, h0, and_true]
    cases hs : (T.K.band (T.br j)).1
    · exact Or.inr (Prod.ext hs hj.2)
    · exact Or.inl (Prod.ext hs hj.2)
  · have := T.K.shell_card (true, none) 0
    have := T.K.shell_card (false, none) 0
    simp only [F]
    omega

include hω in
theorem sum_rb_le : ∑ j ∈ T.shell, T.rb j ≤ 2 * m * ω := by
  rw [← Finset.sum_filter_add_sum_filter_not T.shell fun j => (T.K.band (T.br j)).2 = none]
  have h0 : ∑ j ∈ T.shell.filter (fun j => ¬ (T.K.band (T.br j)).2 = none), T.rb j = 0 :=
    Finset.sum_eq_zero fun j hj => T.rb_eq_zero (T.rb_hard (Finset.mem_filter.mp hj).2)
  rw [h0, add_zero]
  refine (Finset.sum_le_sum fun j hj => T.rb_le (Finset.mem_filter.mp hj).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have := T.card_soft
  have h2 : ((T.shell.filter fun j => (T.K.band (T.br j)).2 = none).card : ℝ) ≤ 2 * m := by
    exact_mod_cast this
  nlinarith

lemma Vres_herm : (T.Vres (m := m)).IsHermitian := by
  unfold IsHermitian Vres
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => T.Cb_herm j

include hω in
/-- **The residual coupling is small**: `‖V_res‖ ≤ 2 m ω`. -/
theorem norm_Vres : ‖T.Vres (m := m)‖ ≤ 2 * m * ω :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => T.norm_Cb j).trans (T.sum_rb_le hω))

include hω in
/-- **Lemma 6.5, residual term.** The form used by CT-QMC: `V_res = Σ_j v_j U_j` with Hermitian
    `‖U_j‖ ≤ 1`, `0 ≤ v_j ≤ ω` and `Σ_j v_j ≤ 2 m ω`; `v_j = 0` unless `j` is a soft mode of the
    enlarged impurity. -/
theorem Vres_eq : ∃ (v : Fin T.a → ℝ) (U : Fin T.a →
    Matrix (Occ m T.a × Finset (Fin (L - T.a))) (Occ m T.a × Finset (Fin (L - T.a))) ℂ),
      (∀ j, 0 ≤ v j ∧ v j ≤ ω) ∧ (∀ j, ‖U j‖ ≤ 1 ∧ (U j).IsHermitian) ∧
        T.Vres = ∑ j, (v j : ℂ) • U j ∧ ∑ j, v j ≤ 2 * m * ω := by
  refine ⟨fun j => if j ∈ T.shell then T.rb j else 0,
    fun j => if j ∈ T.shell ∧ T.rb j ≠ 0 then ((T.rb j)⁻¹ : ℂ) • T.Cb j else 0,
    fun j => ?_, fun j => ?_, ?_, ?_⟩
  · dsimp only
    by_cases hj : j ∈ T.shell
    · simp only [hj, ite_true]
      refine ⟨T.rb_nonneg j, ?_⟩
      by_cases hs : (T.K.band (T.br j)).2 = none
      · exact T.rb_le hs
      · rw [T.rb_eq_zero (T.rb_hard hs)]; exact hω.le
    · simp [hj, hω.le]
  · dsimp only
    split_ifs with h
    · refine ⟨?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (T.rb_nonneg j)]
        exact inv_mul_le_one_of_le₀ (T.norm_Cb j) (T.rb_nonneg j)
      · unfold IsHermitian
        rw [conjTranspose_smul, (T.Cb_herm j).eq]
        congr 1
        simp
    · exact ⟨by simp, isHermitian_zero⟩
  · rw [Vres, ← Finset.univ_inter T.shell, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ T.shell
    · by_cases hr : T.rb j = 0
      · have h0 : T.Cb (m := m) j = 0 := norm_le_zero_iff.mp (hr ▸ T.norm_Cb j)
        simp [hj, hr, h0]
      · simp [hj, hr, smul_smul]
    · simp [hj]
  · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact T.sum_rb_le hω

/-- **Appendix A.2.** If the soft levels are exactly zero, the residual coupling vanishes and the
    bright and dark parts decouple. -/
theorem Vres_zero (h0 : ∀ p, |D.ε p| < ω → D.ε p = 0) : T.Vres (m := m) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hB : T.Bd j = 0 := Finset.sum_eq_zero fun k _ => by
    by_cases hs : (T.K.band (T.br j)).2 = none
    · rw [T.K.bathMat_soft h0 hs, zero_smul]
    · rw [T.rb_hard hs, zero_smul]
  rw [Cb, hB, conjTranspose_zero, kronecker_zero, kronecker_zero, add_zero]

lemma Hdark_herm : T.Hdark.IsHermitian := by
  unfold IsHermitian Hdark
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [bathMat_star]

lemma jw_card {n : ℕ} {p : Fin n} {S S' : Finset (Fin n)} (h : jw p S S' ≠ 0) :
    S'.card = S.card + 1 := by
  unfold jw at h
  split_ifs at h with h1
  · rw [h1.2, Finset.card_insert_of_notMem h1.1]
  · exact absurd rfl h

/-- **The dark Hamiltonian conserves the number of dark particles.** -/
theorem Hdark_num {S S' : Finset (Fin (L - T.a))} (h : T.Hdark S S' ≠ 0) : S.card = S'.card := by
  unfold Hdark at h
  rw [Matrix.sum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at hj
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Matrix.smul_apply, smul_eq_mul] at hk
  have hM := left_ne_zero_of_mul hk
  have hP := right_ne_zero_of_mul hk
  have hs : T.sd j = T.sd k := by
    by_contra hne
    exact hM (T.K.bathMat_sgn hne)
  rw [Matrix.mul_apply] at hP
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  have h1 := left_ne_zero_of_mul hU
  have h2 := right_ne_zero_of_mul hU
  unfold xd at h1 h2
  rw [hs] at h1
  by_cases hk : T.sd k
  · simp only [hk, ite_true, conjTranspose_apply] at h1 h2
    have := jw_card (star_ne_zero.mp h1)
    have := jw_card h2
    omega
  · simp only [hk, Bool.false_eq_true, ite_false, conjTranspose_apply, star_star] at h1 h2
    have := jw_card h1
    have := jw_card (star_ne_zero.mp h2)
    omega

/-- **The thermal state factorizes** when the soft levels vanish:
    `e^{-zH} = 𝒰 (e^{-z H_bright} ⊗ e^{-z H_dark}) 𝒰†`. -/
theorem heat_ham (h0 : ∀ p, |D.ε p| < ω → D.ε p = 0) (z : ℂ) :
    heat D.Ham z =
      T.Uf * (heat (T.depthModel hω hJ0 hJ hH hpar).H z ⊗ₖ heat T.Hdark z) * T.Ufᴴ := by
  rw [T.ham_eq hω hJ0 hJ hH hpar, T.Vres_zero h0, add_zero,
    heat_conj_unitary T.Uf_left T.Uf_right, heat_kron]

end DarkForm

/-- **Bridge to the compression lemma, dark modes split off.** Every discrete impurity model with
    bath energies in `[-J, J]` and an even Hermitian impurity Hamiltonian has, for every `ω > 0`, a
    Krylov form with the dark modes last and a unitary `𝒰` from the Fock space onto
    (impurity and bright modes) ⊗ (dark modes) with `H = 𝒰 (H_bright ⊗ 1 + 1 ⊗ H_dark + V_res) 𝒰†`.
    `H_bright` is a `DepthModel` on the bright Fock space with `nlev + 1 = ⌈log₂ (J / ω)⌉ + 1`
    levels and `κ ≤ 8 m (nlev + 1)`, with a Fock frame with
    `c = m + #(enlarged impurity) ≤ m + 2 m (nlev + 2)`,
    independent of the number of dark modes; `H_dark` is quadratic and number-conserving
    (`Hdark_herm`, `Hdark_num`); `‖V_res‖ ≤ 2 m ω`, `V_res = Σ_j v_j U_j` with `‖U_j‖ ≤ 1`
    (`Vres_eq`), and `V_res = 0` if the soft levels vanish (`Vres_zero`, `heat_ham`). -/
theorem exists_brightModel (D : DiscreteModel m L) {ω J : ℝ} (hω : 0 < ω) (hJ0 : 0 ≤ J)
    (hJ : ∀ p, |D.ε p| ≤ J) (hH : D.Himp.IsHermitian)
    (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)) :
    ∃ (T : DarkForm D ω) (M : DepthModel (Occ m T.a) T.K.Res) (Φ : M.Frame),
      T.Ufᴴ * T.Uf = 1 ∧ T.Uf * T.Ufᴴ = 1 ∧
      D.Ham = T.Uf * (M.H ⊗ₖ 1 + 1 ⊗ₖ T.Hdark + T.Vres) * T.Ufᴴ ∧
      M.L = nlev ω J ∧ M.ω = ω ∧ M.J = J ∧ M.κ ≤ 8 * m * ((nlev ω J : ℝ) + 1) ∧
      Φ.c = m + T.shell.card ∧ Φ.c ≤ m + 2 * m * (nlev ω J + 2) ∧
      ‖T.Vres (m := m)‖ ≤ 2 * m * ω := by
  obtain ⟨K⟩ := exists_krylovForm D ω
  obtain ⟨T, -⟩ := exists_darkForm K
  exact ⟨T, T.depthModel hω hJ0 hJ hH hpar, T.depthFrame hω hJ0 hJ hH hpar, T.Uf_left,
    T.Uf_right, T.ham_eq hω hJ0 hJ hH hpar, rfl, rfl, rfl,
    T.depthModel_kappa hω hJ0 hJ hH hpar, rfl,
    Nat.add_le_add_left (T.card_shell hω hJ) m, T.norm_Vres hω⟩

end ImpurityComplexity.Jiang
