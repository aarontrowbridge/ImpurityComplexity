import ImpurityComplexity.JiangTheoremFive

/-!
# Computed Krylov forms for a family of models

The bandwise Krylov basis of `JiangKrylov` is chosen by existence. Here it is computed. A
combinatorial type `KType m L` fixes the band of every bath level and, for every mode of the basis,
the vector it is made from: a Krylov vector `h^i V_α` of a band or a bath level. If the type fits a
model (`KType.Fits`), Gram–Schmidt of these vectors, normalized, is a bandwise Krylov basis, and
`KType.form` is a dark form with the bands, depths and number of bright modes of the type. A
`DType` also records which bright modes do not couple to the dark ones. Every model has a type
(`exists_fits`, `exists_dtype`).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Submodule DiscreteModel
open scoped InnerProductSpace ComplexConjugate

variable {m L : ℕ}

/-- The vector a mode of the Krylov basis is made from: the Krylov vector `h^i V_α` of the band
    `b`, or the bath level `p`. -/
inductive Gen (m L : ℕ)
  | kry (b : Bool × Option ℕ) (i : Fin (L + 1)) (α : Fin m)
  | lev (p : Fin L)

namespace Gen

/-- The band of a generating vector. -/
def band (bl : Fin L → Bool × Option ℕ) : Gen m L → Bool × Option ℕ
  | kry b _ _ => b
  | lev p => bl p

/-- The Krylov depth of a generating vector; `none` for a bath level. -/
def dep : Gen m L → Option ℕ
  | kry _ i _ => some i
  | lev _ => none

/-- The entries of a generating vector, from the levels and hybridizations. -/
noncomputable def ent (bl : Fin L → Bool × Option ℕ) (D : DiscreteModel m L) (p : Fin L) :
    Gen m L → ℂ
  | kry b i α => if bl p = b then if b.2 = none ∧ (i : ℕ) ≠ 0 then 0 else
      (D.ε p : ℂ) ^ (i : ℕ) * D.V α p else 0
  | lev q => if p = q then 1 else 0

end Gen

/-- **Combinatorial type of a bandwise Krylov basis**: the number `a` of bright modes, the bands of
    the bath levels, and for every mode the vector it is made from; the first `a` modes come from
    Krylov vectors, with nondecreasing depth in every band, the other ones from bath levels. -/
structure KType (m L : ℕ) where
  a : ℕ
  le : a ≤ L
  bl : Fin L → Bool × Option ℕ
  gen : Fin L → Gen m L
  dark : ∀ k, (gen k).dep = none ↔ a ≤ (k : ℕ)
  mono : ∀ j k, j ≤ k → (gen j).band bl = (gen k).band bl → ∀ i i', (gen j).dep = some i →
    (gen k).dep = some i' → i ≤ i'

namespace KType

variable (τ : KType m L)

/-- The band of a mode. -/
def band (k : Fin L) : Bool × Option ℕ := (τ.gen k).band τ.bl

/-- The Krylov depth of a mode. -/
def dep (k : Fin L) : Option ℕ := (τ.gen k).dep

/-- The generating vectors. -/
noncomputable def vec (D : DiscreteModel m L) (k : Fin L) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 fun p => (τ.gen k).ent τ.bl D p

/-- **The type fits the model** at the threshold `ω`: it has the right bands, the generating vectors
    are linearly independent, and in every band the vectors of depth at most `i` span the Krylov
    vectors of depth at most `i`. -/
structure Fits (D : DiscreteModel m L) (ω : ℝ) : Prop where
  bl : ∀ p, bandOf D ω p = τ.bl p
  indep : LinearIndependent ℂ (τ.vec D)
  span : ∀ q α (i : Fin (L + 1)), ((opB D (τ.bl q)) ^ (i : ℕ)) (hybB D ω (τ.bl q) α) ∈
    span ℂ (τ.vec D '' {k | τ.band k = τ.bl q ∧ ∃ i' ≤ (i : ℕ), τ.dep k = some i'})

/-- The orthogonal vectors `w_k`: Gram–Schmidt of the generating vectors. -/
noncomputable def gsw (D : DiscreteModel m L) : Fin L → EuclideanSpace ℂ (Fin L) :=
  InnerProductSpace.gramSchmidt ℂ (τ.vec D)

/-- The computed basis: `w_k / ‖w_k‖`. -/
noncomputable def basis (D : DiscreteModel m L) :
    OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)) :=
  InnerProductSpace.gramSchmidtOrthonormalBasis (by simp) (τ.vec D)

lemma opB_pow_apply (D : DiscreteModel m L) (b : Bool × Option ℕ) (i : ℕ)
    (x : EuclideanSpace ℂ (Fin L)) (p : Fin L) :
    ((opB D b) ^ i) x p = if b.2 = none ∧ i ≠ 0 then 0 else (D.ε p : ℂ) ^ i * x p := by
  unfold opB
  by_cases hb : b.2 = none
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp [hb, hi.ne', zero_pow hi.ne']
  · simp only [hb, ite_false, false_and]
    exact D.hOne_pow_apply i x p

variable {τ} {D : DiscreteModel m L} {ω : ℝ}

namespace Fits

variable (h : τ.Fits D ω)
include h

lemma vec_kry {k : Fin L} {b : Bool × Option ℕ} {i : Fin (L + 1)} {α : Fin m}
    (hk : τ.gen k = .kry b i α) : τ.vec D k = ((opB D b) ^ (i : ℕ)) (hybB D ω b α) := by
  ext p
  rw [opB_pow_apply]
  simp only [vec, hk, Gen.ent, hybB, h.bl]
  by_cases h1 : τ.bl p = b <;> simp [h1]

lemma vec_lev {k : Fin L} {q : Fin L} (hk : τ.gen k = .lev q) :
    τ.vec D k = EuclideanSpace.single q 1 := by
  ext p
  simp [vec, hk, Gen.ent, PiLp.single_apply]

/-- The space of a mode: the Krylov space of its band and depth, or the band for a dark mode. -/
lemma vec_mem {k : Fin L} : (∀ i, τ.dep k = some i →
    τ.vec D k ∈ kry (opB D (τ.band k)) (hybB D ω (τ.band k)) i) ∧
      τ.vec D k ∈ bandSp D ω (τ.band k) := by
  rcases hk : τ.gen k with ⟨b, i, α⟩ | q
  · have hb : τ.band k = b := by simp [band, hk, Gen.band]
    have h1 : τ.vec D k ∈ kry (opB D b) (hybB D ω b) i := by
      rw [h.vec_kry hk]; exact pow_mem_kry _ _ le_rfl α
    rw [hb]
    refine ⟨fun i' hi' => ?_, kry_le_band _ _ h1⟩
    obtain rfl : (i : ℕ) = i' := by simpa [dep, hk, Gen.dep] using hi'
    exact h1
  · have hb : τ.band k = τ.bl q := by simp [band, hk, Gen.band]
    refine ⟨fun i hi => by simp [dep, hk, Gen.dep] at hi, ?_⟩
    rw [h.vec_lev hk, hb]
    exact single_mem_coord (P := fun p => bandOf D ω p = τ.bl q) (h.bl q)

lemma gsw_mem (k : Fin L) : (∀ i, τ.dep k = some i →
    τ.gsw D k ∈ kry (opB D (τ.band k)) (hybB D ω (τ.band k)) i) ∧
      τ.gsw D k ∈ bandSp D ω (τ.band k) := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    obtain ⟨v1, v2⟩ := h.vec_mem (k := k)
    have hj : ∀ j ∈ Finset.Iio k, τ.band j ≠ τ.band k →
        (ℂ ∙ τ.gsw D j).starProjection (τ.vec D k) = 0 := fun j hj hb => by
      rw [starProjection_singleton, inner_coord (P := fun p => bandOf D ω p = τ.band j)
        (Q := fun p => bandOf D ω p = τ.band k) (fun p h1 h2 => hb (h1.symm.trans h2))
        (ih j (Finset.mem_Iio.mp hj)).2 v2, zero_div, zero_smul]
    have hs : ∀ (N : Submodule ℂ (EuclideanSpace ℂ (Fin L))), τ.vec D k ∈ N →
        (∀ j < k, τ.band j = τ.band k → τ.gsw D j ∈ N) → τ.gsw D k ∈ N := fun N hv hN => by
      rw [gsw, InnerProductSpace.gramSchmidt_def]
      refine sub_mem hv (sum_mem fun j hjk => ?_)
      by_cases hb : τ.band j = τ.band k
      · exact (span_singleton_le_iff_mem _ _).mpr (hN j (Finset.mem_Iio.mp hjk) hb)
          (starProjection_apply_mem _ _)
      · have := hj j hjk hb
        rw [gsw] at this
        rw [this]; exact zero_mem _
    refine ⟨fun i hi => hs _ (v1 i hi) fun j hjk hb => ?_, hs _ v2 fun j hjk hb => ?_⟩
    · have hka : (k : ℕ) < τ.a := by
        by_contra hc
        have := (τ.dark k).mpr (not_lt.mp hc)
        rw [show (τ.gen k).dep = some i from hi] at this
        exact absurd this (by simp)
      obtain ⟨i', hi'⟩ : ∃ i', τ.dep j = some i' := by
        rw [← Option.ne_none_iff_exists']
        intro hc
        have := (τ.dark j).mp hc
        have : (j : ℕ) < k := hjk
        omega
      have hle := τ.mono j k hjk.le hb i' i hi' hi
      rw [← hb]
      exact kry_mono _ _ hle ((ih j hjk).1 i' hi')
    · rw [← hb]; exact (ih j hjk).2

lemma gsw_ne (k : Fin L) : τ.gsw D k ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero k h.indep

lemma basis_apply (k : Fin L) : τ.basis D k = ((‖τ.gsw D k‖ : ℝ) : ℂ)⁻¹ • τ.gsw D k := by
  have hn : InnerProductSpace.gramSchmidtNormed ℂ (τ.vec D) k ≠ 0 := by
    have := InnerProductSpace.gramSchmidtNormed_unit_length (𝕜 := ℂ) k h.indep
    intro h0; rw [h0, norm_zero] at this; exact zero_ne_one this
  rw [basis, InnerProductSpace.gramSchmidtOrthonormalBasis_apply _ hn]; rfl

/-- Every occurring band contains a bath level. -/
lemma band_level (k : Fin L) : ∃ q, τ.band k = τ.bl q := by
  by_contra hc
  push Not at hc
  refine h.gsw_ne k ?_
  ext p
  exact (h.gsw_mem k).2 p fun hp => hc p (hp.symm.trans (h.bl p))

/-- The Krylov space of depth `i` of a band is spanned by the generating vectors before any vector
    of larger depth or of a bath level. -/
lemma gsw_orth (k : Fin L) {i : ℕ} (hi : i ≤ L) (hk : ∀ i', τ.dep k = some i' → i < i') :
    τ.gsw D k ∈ (kry (opB D (τ.band k)) (hybB D ω (τ.band k)) i)ᗮ := by
  obtain ⟨q, hq⟩ := h.band_level k
  rw [Submodule.mem_orthogonal']
  have hle : kry (opB D (τ.band k)) (hybB D ω (τ.band k)) i ≤
      Submodule.span ℂ (τ.vec D '' {j | j < k}) := by
    refine span_le.mpr ?_
    rintro _ ⟨⟨α, e⟩, rfl⟩
    have he : (e : ℕ) < L + 1 := by omega
    have := h.span q α ⟨e, he⟩
    rw [← hq] at this
    refine Submodule.span_mono (Set.image_mono ?_) this
    rintro j ⟨hj1, i', hi', hj2⟩
    show j < k
    by_contra hc
    rw [not_lt] at hc
    rcases hdk : τ.dep k with _ | d
    · have h1 := (τ.dark k).mp hdk
      have h2 := (τ.dark j).mpr (h1.trans hc)
      rw [show (τ.gen j).dep = some i' from hj2] at h2
      exact absurd h2 (by simp)
    · have h1 := τ.mono k j hc hj1.symm d i' hdk hj2
      have h2 := hk d hdk
      simp only at hi'
      omega
  intro y hy
  have hy' := hle hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact InnerProductSpace.gramSchmidt_inv_triangular ℂ (τ.vec D) hj
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- The computed basis vectors lie in the pieces of the Krylov decomposition. -/
lemma exists_lab (k : Fin L) : ∃ i : Ix D ω, (i.1 : Bool × Option ℕ) = τ.band k ∧
    i.2.map Fin.val = τ.dep k ∧ τ.basis D k ∈ piece D ω i := by
  obtain ⟨q, hq⟩ := h.band_level k
  have hb : τ.band k ∈ bands D ω := by
    rw [hq, ← h.bl q]; exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
  obtain ⟨g1, g2⟩ := h.gsw_mem k
  rw [h.basis_apply k]
  rcases hd : τ.dep k with _ | d
  · refine ⟨(⟨_, hb⟩, none), rfl, rfl, ?_⟩
    refine smul_mem _ _ ⟨g2, h.gsw_orth k le_rfl fun i' hi' => ?_⟩
    rw [hd] at hi'; exact absurd hi' (by simp)
  · have hdL : d < L + 1 := by
      rcases hk : τ.gen k with ⟨b, i, α⟩ | q
      · have : (i : ℕ) = d := by simpa [dep, hk, Gen.dep] using hd
        omega
      · simp [dep, hk, Gen.dep] at hd
    refine ⟨(⟨_, hb⟩, some ⟨d, hdL⟩), rfl, rfl, ?_⟩
    refine smul_mem _ _ ?_
    show τ.gsw D k ∈ shell (opB D (τ.band k)) (hybB D ω (τ.band k)) d
    rcases d with _ | d
    · exact g1 0 hd
    · refine ⟨g1 _ hd, h.gsw_orth k (by omega) fun i' hi' => ?_⟩
      rw [hd] at hi'
      have := Option.some_inj.mp hi'
      omega

lemma supp (k p : Fin L) (hp : τ.basis D k p ≠ 0) : bandOf D ω p = τ.band k := by
  by_contra hc
  obtain ⟨i, h1, -, h3⟩ := h.exists_lab k
  exact hp (piece_le_band i h3 p (by rwa [h1]))

lemma sgn (k p : Fin L) (hp : τ.basis D k p ≠ 0) : decide (0 < D.ε p) = (τ.band k).1 := by
  rw [← h.supp k p hp]; rfl

lemma gen_injective : Function.Injective τ.gen := fun j k hjk =>
  h.indep.injective (by simp only [vec, hjk])

lemma card_shell (b : Bool × Option ℕ) (d : ℕ) :
    (Finset.univ.filter fun k => τ.band k = b ∧ τ.dep k = some d).card ≤ m := by
  classical
  by_cases hd : d < L + 1
  · refine (Finset.card_le_card_of_injOn (t := Finset.univ.image fun α : Fin m =>
      Gen.kry b ⟨d, hd⟩ α) τ.gen (fun k hk => ?_) h.gen_injective.injOn).trans
        (Finset.card_image_le.trans (by simp))
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    rcases hg : τ.gen k with ⟨b', i, α⟩ | q
    · have h1 : b' = b := by simpa [band, hg, Gen.band] using hk.1
      have h2 : (i : ℕ) = d := by simpa [dep, hg, Gen.dep] using hk.2
      subst h1; subst h2
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩)
    · simp [dep, hg, Gen.dep] at hk
  · rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    · refine Finset.filter_eq_empty_iff.mpr fun k _ hk => hd ?_
      rcases hg : τ.gen k with ⟨b', i, α⟩ | q
      · have h2 : (i : ℕ) = d := by simpa [dep, hg, Gen.dep] using hk.2
        omega
      · simp [dep, hg, Gen.dep] at hk

end Fits

/-- **The computed Krylov form.** The basis is `w_k / ‖w_k‖`; bands and depths are those of the
    type. -/
noncomputable def kform (h : τ.Fits D ω) : KrylovForm D ω :=
  have hU := exists_fock D h.sgn
  have hL := h.exists_lab
  { u := τ.basis D
    band := τ.band
    dep := τ.dep
    U := hU.choose
    U_left := hU.choose_spec.1
    U_right := hU.choose_spec.2.1
    U_imp := hU.choose_spec.2.2.1
    U_mode := hU.choose_spec.2.2.2
    supp := h.supp
    block := fun j k hjk => by
      by_contra hne
      obtain ⟨i, h1, -, h3⟩ := hL j
      obtain ⟨i', h1', -, h3'⟩ := hL k
      exact hjk (inner_hOne_band (fun hh => hne (h1.symm.trans (hh.trans h1')))
        (piece_le_band _ h3) (piece_le_band _ h3'))
    hyb := fun α k hk => by
      by_contra hd
      apply hk
      obtain ⟨i, h1, h2, h3⟩ := hL k
      have e1 : hybMat D (τ.basis D) α k = ⟪τ.basis D k, hybB D ω i.1 α⟫_ℂ := by
        rw [hybMat, PiLp.inner_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : τ.basis D k p = 0
        · simp [hp]
        · simp [hybB, (h.supp k p hp).trans h1.symm, hybV]
      rw [e1]
      exact inner_hybB_piece h3 (by rw [h2]; exact hd) α
    chain := fun j k hjk hj => by
      obtain ⟨i, h1, h2, h3⟩ := hL j
      obtain ⟨i', h1', h2', h3'⟩ := hL k
      have hbb : i.1 = i'.1 := by
        by_contra hne
        exact hjk (inner_hOne_band (fun hh => hne (Subtype.ext hh)) (piece_le_band _ h3)
          (piece_le_band _ h3'))
      obtain ⟨c1, c2⟩ := inner_hOne_piece h3 h3' hbb (by rwa [h1]) hjk
      rw [← h2, ← h2']
      refine ⟨by simpa using c1, fun d d' hd hd' => ?_⟩
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp hd'
      exact c2 e e' he he'
    soft := fun k hk => by
      obtain ⟨i, h1, h2, h3⟩ := hL k
      rw [← h2]
      rcases hi : i.2 with _ | e
      · left; rfl
      · right
        by_contra hne
        have he : (e : ℕ) ≠ 0 := fun h0 => hne (by simp [h0])
        have h0 := piece_soft (by rw [h1]; exact hk) hi he h3
        have := (τ.basis D).orthonormal.1 k
        rw [h0, norm_zero] at this
        exact zero_ne_one this
    shell_card := h.card_shell }

/-- **The computed dark form.** Its number of bright modes, bands and depths are those of the
    type. -/
noncomputable def form (h : τ.Fits D ω) : DarkForm D ω where
  K := τ.kform h
  a := τ.a
  le := τ.le
  dark := τ.dark

end KType

/-! ## The bright modes without dark coupling -/

/-- **Combinatorial type of a dark form**: a type of the Krylov basis, and which bright modes `j` do
    not couple to the dark modes (`r_j = 0`). -/
structure DType (m L : ℕ) extends KType m L where
  zr : Fin a → Bool

namespace DType

variable (τ : DType m L)

/-- The type fits the model at the threshold `ω`. -/
structure Fits (D : DiscreteModel m L) (ω : ℝ) : Prop where
  fits : τ.toKType.Fits D ω
  zr : ∀ j : Fin τ.a, (τ.toKType.form fits).rb j = 0 ↔ τ.zr j = true

variable {τ} {D : DiscreteModel m L} {ω : ℝ}

/-- **The computed dark form** of a model of type `τ`. -/
noncomputable def form (h : τ.Fits D ω) : DarkForm D ω := τ.toKType.form h.fits

end DType

/-! ## Every model has a type -/

section Exists

/-- **Greedy pivots.** The vectors that are not in the span of the earlier ones are linearly
    independent, and up to every index they span the same space as all vectors. -/
lemma exists_greedy {V ι : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LinearOrder ι] [Fintype ι] (v : ι → V) (hv : ⊤ ≤ span ℂ (Set.range v)) {n : ℕ}
    (hn : Module.finrank ℂ V = n) : ∃ e : Fin n ↪o ι, LinearIndependent ℂ (v ∘ e) ∧
      ∀ i, v i ∈ span ℂ (v '' (Set.range e ∩ Set.Iic i)) := by
  classical
  set I : Finset ι := Finset.univ.filter fun i => v i ∉ span ℂ (v '' Set.Iio i)
  have hI : ∀ i, i ∈ I ↔ v i ∉ span ℂ (v '' Set.Iio i) := fun i => by simp [I]
  have hsp : ∀ i, v i ∈ span ℂ (v '' ((I : Set ι) ∩ Set.Iic i)) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : i ∈ I
      · exact subset_span ⟨i, ⟨hi, le_rfl⟩, rfl⟩
      · rw [hI, not_not] at hi
        refine (span_le.mpr ?_ : span ℂ (v '' Set.Iio i) ≤ _) hi
        rintro _ ⟨j, hj, rfl⟩
        exact Submodule.span_mono (Set.image_mono (Set.inter_subset_inter_right _
          (Set.Iic_subset_Iic.mpr (le_of_lt hj)))) (ih j hj)
  have hli : LinearIndependent ℂ fun i : I => v i := by
    rw [linearIndependent_iff']
    intro s g hg
    by_contra hc
    push Not at hc
    obtain ⟨i₀, hi₀, hg₀⟩ := hc
    set t := s.filter fun i => g i ≠ 0
    have ht : t.Nonempty := ⟨i₀, by simp [t, hi₀, hg₀]⟩
    set j := t.max' ht
    have hj := Finset.mem_filter.mp (t.max'_mem ht)
    have hs : ∑ i ∈ t, g i • v i = 0 := by
      rw [← hg]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' => ?_
      have : g i = 0 := by simpa [t, hi] using hi'
      rw [this, zero_smul]
    rw [← Finset.add_sum_erase _ _ (t.max'_mem ht)] at hs
    refine (hI j).mp j.2 ?_
    have e : v j = -(g j)⁻¹ • ∑ i ∈ t.erase j, g i • v i := by
      have h1 : g j • v j = -∑ i ∈ t.erase j, g i • v i := eq_neg_of_add_eq_zero_left hs
      rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hj.2, one_smul]
    rw [e]
    refine smul_mem _ _ (sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i, ?_, rfl⟩))
    have h1 := t.le_max' i (Finset.mem_of_mem_erase hi)
    exact lt_of_le_of_ne h1 fun h => Finset.ne_of_mem_erase hi (Subtype.ext h)
  have hcard : I.card = n := by
    have h1 : span ℂ (Set.range fun i : I => v i) = ⊤ := by
      refine top_le_iff.mp (hv.trans (span_le.mpr ?_))
      rintro _ ⟨i, rfl⟩
      refine Submodule.span_mono ?_ (hsp i)
      rintro _ ⟨j, ⟨hj, -⟩, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
    have h2 := finrank_span_eq_card hli
    rw [h1, finrank_top, hn, Fintype.card_coe] at h2
    exact h2.symm
  refine ⟨I.orderEmbOfFin hcard, ?_, ?_⟩
  · have h1 := hli.comp (fun k => (⟨I.orderEmbOfFin hcard k, I.orderEmbOfFin_mem hcard k⟩ : I))
      fun j k h => (I.orderEmbOfFin hcard).injective (congrArg Subtype.val h)
    exact h1
  · intro i
    rw [Finset.range_orderEmbOfFin]
    exact hsp i

/-- An initial segment of `Fin n` with `a` elements is `{k | k < a}`. -/
lemma mem_iff_lt_card {n : ℕ} (s : Finset (Fin n)) (hs : ∀ j k, j ≤ k → k ∈ s → j ∈ s) (k : Fin n) :
    k ∈ s ↔ (k : ℕ) < s.card := by
  constructor
  · intro hk
    have : Finset.Iic k ⊆ s := fun j hj => hs j k (Finset.mem_Iic.mp hj) hk
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro hk
    by_contra hc
    have : s ⊆ Finset.Iio k := fun j hj => by
      rw [Finset.mem_Iio]
      by_contra h
      exact hc (hs k j (not_lt.mp h) hj)
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

/-- Restriction of a vector to a band. -/
noncomputable def bandPr (bl : Fin L → Bool × Option ℕ) (b : Bool × Option ℕ) :
    EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin L) where
  toFun x := WithLp.toLp 2 fun p => if bl p = b then x p else 0
  map_add' x y := by ext p; by_cases h : bl p = b <;> simp [h]
  map_smul' c x := by ext p; by_cases h : bl p = b <;> simp [h]

lemma bandPr_apply (bl : Fin L → Bool × Option ℕ) (b : Bool × Option ℕ)
    (x : EuclideanSpace ℂ (Fin L)) (p : Fin L) :
    bandPr bl b x p = if bl p = b then x p else 0 := rfl

/-- **Every model has a type** at every threshold: greedy pivots of the Krylov vectors of all bands,
    ordered by depth, followed by the bath levels. -/
theorem exists_fits (D : DiscreteModel m L) (ω : ℝ) : ∃ τ : KType m L, τ.Fits D ω := by
  classical
  let J := (Fin (L + 1) ×ₗ (Fin L ×ₗ Fin m)) ⊕ₗ Fin L
  let bl : Fin L → Bool × Option ℕ := bandOf D ω
  let G : J → Gen m L := fun j => Sum.elim
    (fun x => .kry (bl (ofLex (ofLex x).2).1) (ofLex x).1 (ofLex (ofLex x).2).2) .lev (ofLex j)
  let v : J → EuclideanSpace ℂ (Fin L) := fun j => WithLp.toLp 2 fun p => (G j).ent bl D p
  have hlev : ∀ q : Fin L, v (toLex (.inr q)) = EuclideanSpace.single q 1 := fun q => by
    ext p; simp [v, G, Gen.ent, PiLp.single_apply]
  have htop : ⊤ ≤ span ℂ (Set.range v) := by
    rw [← (EuclideanSpace.basisFun (Fin L) ℂ).toBasis.span_eq]
    refine span_mono ?_
    rintro _ ⟨q, rfl⟩
    refine ⟨toLex (.inr q), ?_⟩
    rw [hlev]; simp
  obtain ⟨e, he1, he2⟩ := exists_greedy v htop (n := L) finrank_V
  have hinl : ∀ j : J, (G j).dep ≠ none ↔ ∃ x, j = toLex (.inl x) := fun j => by
    rcases hj : ofLex j with x | q
    · have : j = toLex (.inl x) := by rw [← hj]; rfl
      simp [this, G, Gen.dep]
    · have : j = toLex (.inr q) := by rw [← hj]; rfl
      simp [this, G, Gen.dep]
  set s : Finset (Fin L) := Finset.univ.filter fun k => (G (e k)).dep ≠ none
  have hs : ∀ j k, j ≤ k → k ∈ s → j ∈ s := fun j k hjk hk => by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, hinl] at hk ⊢
    obtain ⟨x, hx⟩ := hk
    have h1 : e j ≤ toLex (.inl x) := hx ▸ e.monotone hjk
    rcases hj : ofLex (e j) with y | q
    · exact ⟨y, by rw [← hj]; rfl⟩
    · have h2 : e j = toLex (.inr q) := by rw [← hj]; rfl
      rw [h2] at h1
      exact absurd h1 (Sum.Lex.not_inr_le_inl)
  let τ : KType m L :=
    { a := s.card
      le := (Finset.card_le_univ s).trans (by simp)
      bl := bl
      gen := fun k => G (e k)
      dark := fun k => by
        rw [← not_lt, ← mem_iff_lt_card s hs k]
        simp [s]
      mono := fun j k hjk _ i i' hi hi' => by
        obtain ⟨x, hx⟩ := (hinl (e j)).mp (by rw [hi]; simp)
        obtain ⟨y, hy⟩ := (hinl (e k)).mp (by rw [hi']; simp)
        have h1 : toLex (Sum.inl x) ≤ toLex (Sum.inl y : _ ⊕ Fin L) := hx ▸ hy ▸ e.monotone hjk
        rw [Sum.Lex.inl_le_inl_iff] at h1
        have h2 := Prod.Lex.monotone_fst _ _ h1
        rw [hx] at hi; rw [hy] at hi'
        simp only [G, Gen.dep, ofLex_toLex, Sum.elim_inl, Option.some_inj] at hi hi'
        rw [← hi, ← hi']
        exact h2 }
  refine ⟨τ, fun p => rfl, he1, fun q α i => ?_⟩
  have hq := he2 (toLex (.inl (toLex (i, toLex (q, α)))))
  have hv : ((opB D (bl q)) ^ (i : ℕ)) (hybB D ω (bl q) α) =
      v (toLex (.inl (toLex (i, toLex (q, α))))) := by
    ext p
    rw [KType.opB_pow_apply]
    simp only [v, G, ofLex_toLex, Sum.elim_inl, Gen.ent, hybB]
    by_cases h1 : bl p = bl q <;> simp [h1, show bandOf D ω p = bl p from rfl]
  show ((opB D (bl q)) ^ (i : ℕ)) (hybB D ω (bl q) α) ∈ _
  rw [hv]
  have hp : ∀ j : J, bandPr bl (bl q) (v j) = if (G j).band bl = bl q then v j else 0 := by
    intro j
    ext p
    rw [bandPr_apply]
    rcases hj : G j with ⟨b, i, α⟩ | q'
    · have e1 : v j p = (Gen.kry b i α : Gen m L).ent bl D p := by simp only [v, hj]
      by_cases h1 : bl p = bl q <;> by_cases h2 : b = bl q
      · simp [Gen.band, h1, h2]
      · have : ¬ bl q = b := fun h => h2 h.symm
        simp [e1, Gen.ent, Gen.band, h1, h2, this]
      · simp [e1, Gen.ent, Gen.band, h1, h2]
      · simp [Gen.band, h1, h2]
    · have e1 : v j p = (Gen.lev q' : Gen m L).ent bl D p := by simp only [v, hj]
      by_cases h3 : p = q'
      · subst h3
        by_cases h1 : bl p = bl q <;> simp [Gen.band, h1]
      · by_cases h2 : bl q' = bl q <;> simp [e1, Gen.ent, Gen.band, h2, h3]
  have h1 := Submodule.mem_map_of_mem (f := bandPr bl (bl q)) hq
  rw [hp, ite_eq_left (by simp [G, Gen.band]), Submodule.map_span] at h1
  refine (span_le.mpr ?_) h1
  rintro _ ⟨_, ⟨j, ⟨⟨k, rfl⟩, hk⟩, rfl⟩, rfl⟩
  rw [hp]
  split_ifs with hb
  · refine subset_span ⟨k, ⟨hb, ?_⟩, rfl⟩
    rcases hj : ofLex (e k) with x | q'
    · have hj' : e k = toLex (.inl x) := by rw [← hj]; rfl
      rw [Set.mem_Iic, hj', Sum.Lex.inl_le_inl_iff] at hk
      refine ⟨(ofLex x).1, Prod.Lex.monotone_fst _ _ hk, ?_⟩
      show (G (e k)).dep = _
      rw [hj']; rfl
    · have hj' : e k = toLex (.inr q') := by rw [← hj]; rfl
      rw [Set.mem_Iic, hj'] at hk
      exact absurd hk Sum.Lex.not_inr_le_inl
  · exact zero_mem _

/-- **Every model has a type of a dark form** at every threshold. -/
theorem exists_dtype (D : DiscreteModel m L) (ω : ℝ) : ∃ τ : DType m L, τ.Fits D ω := by
  classical
  obtain ⟨τ, h⟩ := exists_fits D ω
  exact ⟨⟨τ, fun j => decide ((τ.form h).rb j = 0)⟩, h, fun j => by simp⟩

end Exists

end ImpurityComplexity.Jiang
