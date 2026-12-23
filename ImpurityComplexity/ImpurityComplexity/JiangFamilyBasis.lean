import ImpurityComplexity.JiangFamily
import ImpurityComplexity.JiangTheoremFiveCost
import ImpurityComplexity.ArithmeticSqrt

/-!
# Cost of the Krylov form for a family of models

For a family of models of one combinatorial type (`DType`), the entries of the bandwise Krylov basis
are computed from the levels and hybridizations by Gram–Schmidt with one square root for each vector
(`cost_basis`), and from them the bath matrix, the hybridization amplitudes (`cost_mats`), the
couplings to the dark modes and the normalized dark insertions (`cost_dkIn`), the dark one-particle
matrix (`cost_hDark`), and the inner products of the basis with the modes of the frame `rot P ι` of
Theorem 5 together with the norms of these modes (`cost_overlap`, `cost_scales`). All counts except
that of `cost_scales`, which lists all monomials, are polynomials in the number of levels, `m` and
the size of the frame.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open InnerProductSpace Quench
open scoped ComplexConjugate

variable {Ω : Type*} {S : Set (Ω → ℂ)} {n L : ℕ}

/-! ## Gram–Schmidt -/

/-- The Gram–Schmidt vectors `w_k` of the vectors `f` and the numbers `⟪w_k, w_k⟫`, for `k < j`. -/
def gsSet (f : Ω → Fin n → EuclideanSpace ℂ (Fin L)) (j : ℕ) : Set (Ω → ℂ) :=
  {z | ∃ k : Fin n, k.1 < j ∧ ((z = fun ω => ⟪gramSchmidt ℂ (f ω) k, gramSchmidt ℂ (f ω) k⟫_ℂ) ∨
    ∃ p, z = fun ω => gramSchmidt ℂ (f ω) k p)}

lemma gramSchmidt_apply (f : Fin n → EuclideanSpace ℂ (Fin L)) (k : Fin n) (p : Fin L) :
    gramSchmidt ℂ f k p = f k p - ∑ l ∈ Finset.Iio k, ⟪gramSchmidt ℂ f l, f k⟫_ℂ /
      ⟪gramSchmidt ℂ f l, gramSchmidt ℂ f l⟫_ℂ * gramSchmidt ℂ f l p := by
  have h := gramSchmidt_def'' ℂ f k
  have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin L) => v p) h
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul] at h2
  rw [h2]
  simp only [inner_self_eq_norm_sq_to_K]
  ring

/-- **Gram–Schmidt by arithmetic**, for `n` vectors in `ℂ^L` that are linearly independent for every
    instance. -/
theorem cost_gramSchmidt {f : Ω → Fin n → EuclideanSpace ℂ (Fin L)}
    (hf : ∀ ω, LinearIndependent ℂ (f ω)) (hS : ∀ k p, (fun ω => f ω k p) ∈ S) :
    Computes S (gsSet f n) (n * ((n + 1) * (5 * L + 2))) := by
  have hn : ∀ ω k, ⟪gramSchmidt ℂ (f ω) k, gramSchmidt ℂ (f ω) k⟫_ℂ ≠ 0 := fun ω k =>
    inner_self_ne_zero.mpr (gramSchmidt_ne_zero k (hf ω))
  refine Computes.loop (T := gsSet f) n (by rintro _ ⟨k, hk, -⟩; omega) fun j hj S' hS' hT => ?_
  set kj : Fin n := ⟨j, hj⟩
  have hw : ∀ l : Fin n, l < kj → ∀ p, (fun ω => gramSchmidt ℂ (f ω) l p) ∈ S' :=
    fun l hl p => hT ⟨l, hl, Or.inr ⟨p, rfl⟩⟩
  have hnm : ∀ l : Fin n, l < kj →
      (fun ω => ⟪gramSchmidt ℂ (f ω) l, gramSchmidt ℂ (f ω) l⟫_ℂ) ∈ S' :=
    fun l hl => hT ⟨l, hl, Or.inl rfl⟩
  have hf' : ∀ p, (fun ω => f ω kj p) ∈ S' := fun p => hS' (hS kj p)
  set qf : Fin n → Ω → ℂ := fun l ω => ⟪gramSchmidt ℂ (f ω) l, f ω kj⟫_ℂ /
    ⟪gramSchmidt ℂ (f ω) l, gramSchmidt ℂ (f ω) l⟫_ℂ
  have c1 : Computes S' (⋃ l ∈ Finset.Iio kj, {qf l}) (j * (3 * L + 2)) := by
    have := Computes.biUnion (S := S') (k := 3 * L + 2) (Finset.Iio kj) (T := fun l => {qf l})
      fun l hl => (cost_inner (fun p => hw l (Finset.mem_Iio.mp hl) p) hf').bind
        fun S'' h1 h2 => .op (.div (sub_single.mp h2) (h1 (hnm l (Finset.mem_Iio.mp hl)))
          fun ω => hn ω l)
    rwa [Fin.card_Iio] at this
  refine (c1.bind (k' := L * (2 * j + 2) + (3 * L + 1)) fun S₁ s1 g1 => ?_).le ?_
  · have hq : ∀ l ∈ Finset.Iio kj, qf l ∈ S₁ := fun l hl => g1 (Set.mem_biUnion hl rfl)
    have c2 : Computes S₁ (Set.range fun (p : Fin L) ω => gramSchmidt ℂ (f ω) kj p)
        (L * (2 * j + 2)) := by
      have := Computes.range (S := S₁) (k := 2 * j + 2)
        (f := fun (p : Fin L) ω => gramSchmidt ℂ (f ω) kj p) fun p => by
          have e : (fun ω => gramSchmidt ℂ (f ω) kj p) = fun ω => f ω kj p -
              ∑ l ∈ Finset.Iio kj, qf l ω * gramSchmidt ℂ (f ω) l p := by
            funext ω; rw [gramSchmidt_apply]
          rw [e]
          have := comp_sub (comp_mem (s1 (hf' p))) (cost_sum (S := S₁) (k := 1) (Finset.Iio kj)
            (f := fun l ω => qf l ω * gramSchmidt ℂ (f ω) l p) fun l hl =>
              cost_mul (hq l hl) (s1 (hw l (Finset.mem_Iio.mp hl) p)))
          rw [Fin.card_Iio] at this
          exact this.le (by simp only [kj]; omega)
      rwa [Fintype.card_fin] at this
    refine (c2.bind (k' := 3 * L + 1) fun S₂ s2 g2 =>
      ((cost_inner (x := fun ω => gramSchmidt ℂ (f ω) kj) (y := fun ω => gramSchmidt ℂ (f ω) kj)
        (fun p => g2 ⟨p, rfl⟩) (fun p => g2 ⟨p, rfl⟩)).mono subset_rfl subset_rfl le_rfl).union
        (Computes.of_subset (T := gsSet f j ∪ Set.range fun (p : Fin L) ω =>
          gramSchmidt ℂ (f ω) kj p)
          (Set.union_subset ((hT.trans s1).trans s2) g2) 0)).mono subset_rfl ?_ (by omega)
    rintro z ⟨k, hk, hz⟩
    rcases Nat.lt_or_ge k.1 j with h | h
    · exact Or.inr (Or.inl ⟨k, h, hz⟩)
    · obtain rfl : k = kj := Fin.ext (by simp [kj]; omega)
      rcases hz with rfl | ⟨p, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨p, rfl⟩)
  · have : j ≤ n := hj.le
    nlinarith

/-! ## Normalization -/

/-- The norm of a vector, from its norm squared. -/
lemma cost_norm {x : Ω → EuclideanSpace ℂ (Fin L)} (hx : (fun ω => ⟪x ω, x ω⟫_ℂ) ∈ S) :
    ComputesRt S {fun ω => ((‖x ω‖ : ℝ) : ℂ)} 1 := by
  have e : (fun ω => ⟪x ω, x ω⟫_ℂ) = fun ω => ((‖x ω‖ ^ 2 : ℝ) : ℂ) := by
    funext ω; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [e] at hx
  have := cost_sqrt hx fun ω => sq_nonneg _
  simpa only [Real.sqrt_sq (norm_nonneg _)] using this

/-- The norms and the normalized vectors. -/
def nmSet (w : Ω → Fin n → EuclideanSpace ℂ (Fin L)) : Set (Ω → ℂ) :=
  {z | ∃ k, z = fun ω => ((‖w ω k‖ : ℝ) : ℂ)} ∪
    {z | ∃ k p, z = fun ω => ((‖w ω k‖ : ℝ) : ℂ)⁻¹ * w ω k p}

/-- **Normalization**, one square root and `L` divisions for each vector. -/
lemma cost_normed {w : Ω → Fin n → EuclideanSpace ℂ (Fin L)}
    (hw : ∀ k p, (fun ω => w ω k p) ∈ S) (hn : ∀ k, (fun ω => ⟪w ω k, w ω k⟫_ℂ) ∈ S)
    (h0 : ∀ ω k, w ω k ≠ 0) : ComputesRt S (nmSet w) (n * (1 + L)) := by
  have h1 : ∀ k, ComputesRt S ({fun ω => ((‖w ω k‖ : ℝ) : ℂ)} ∪
      Set.range fun (p : Fin L) ω => ((‖w ω k‖ : ℝ) : ℂ)⁻¹ * w ω k p) (1 + L) := fun k =>
    (cost_norm (hn k)).bindA fun S' s1 g1 => by
      have h2 := Computes.range (S := S') (k := 1)
        (f := fun (p : Fin L) ω => ((‖w ω k‖ : ℝ) : ℂ)⁻¹ * w ω k p) fun p => by
          have e : (fun ω => ((‖w ω k‖ : ℝ) : ℂ)⁻¹ * w ω k p) =
              fun ω => w ω k p / ((‖w ω k‖ : ℝ) : ℂ) := by funext ω; rw [div_eq_inv_mul]
          rw [e]
          exact .op (.div (s1 (hw k p)) (sub_single.mp g1) fun ω => by
            exact_mod_cast norm_ne_zero_iff.mpr (h0 ω k))
      rw [Fintype.card_fin, mul_one] at h2
      have := (Computes.of_subset g1 0).union h2
      rwa [zero_add] at this
  have h2 := ComputesRt.iUnion h1
  rw [Fintype.card_fin] at h2
  refine h2.mono subset_rfl ?_ le_rfl
  rintro _ (⟨k, rfl⟩ | ⟨k, p, rfl⟩)
  · exact Set.mem_iUnion.mpr ⟨k, .inl rfl⟩
  · exact Set.mem_iUnion.mpr ⟨k, .inr ⟨p, rfl⟩⟩

end ImpurityComplexity.Arith

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Arith BD Exchange Quench
open scoped InnerProductSpace ComplexConjugate Kronecker

variable {Ω : Type*} {S : Set (Ω → ℂ)} {m L : ℕ}

section Family

variable (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (fr : Ω → ℝ) (τ : DType m L)
  (hτ : ∀ ω, τ.Fits (D ω) (fr ω))

/-! ## The basis -/

/-- The entries of the computed Krylov basis. -/
def baIn : Set (Ω → ℂ) := {z | ∃ k p, z = fun ω => τ.basis (D ω) k p}

/-- The operation count of the Krylov basis. -/
def baCost (L : ℕ) : ℕ := L * L * (L + 1) + (L * ((L + 1) * (5 * L + 2)) + L * (1 + L))

lemma cost_vec (hS : modelIn D A B ⊆ S) :
    Computes S {z | ∃ k p, z = fun ω => τ.vec (D ω) k p} (L * L * (L + 1)) := by
  have := Computes.range (S := S) (k := L + 1)
    (f := fun (x : Fin L × Fin L) ω => τ.vec (D ω) x.1 x.2) fun x => by
      show Computes S {fun ω => (τ.gen x.1).ent τ.bl (D ω) x.2} (L + 1)
      rcases τ.gen x.1 with ⟨b, i, α⟩ | q
      · by_cases h : τ.bl x.2 = b
        · by_cases h' : b.2 = none ∧ (i : ℕ) ≠ 0
          · simp only [Gen.ent, ite_eq_left h, ite_eq_left h']
            exact cost_zero.le (by omega)
          · simp only [Gen.ent, ite_eq_left h, ite_eq_right h']
            exact (cost_pow_mul (hS (eps_mem D A B x.2)) (hS (V_mem D A B α x.2)) i).le (by omega)
        · simp only [Gen.ent, ite_eq_right h]
          exact cost_zero.le (by omega)
      · by_cases h : x.2 = q
        · simp only [Gen.ent, ite_eq_left h]
          have := cost_rat (S := S) 1
          simp only [Rat.cast_one] at this
          exact this.le (by omega)
        · simp only [Gen.ent, ite_eq_right h]
          exact cost_zero.le (by omega)
  rw [Fintype.card_prod, Fintype.card_fin] at this
  refine this.mono subset_rfl ?_ le_rfl
  rintro _ ⟨k, p, rfl⟩
  exact ⟨(k, p), rfl⟩

include hτ in
/-- **Cost of the bandwise Krylov basis** for a family of models of one type, from the levels and
    the hybridizations: the generating vectors, Gram–Schmidt, and one square root and `L` divisions
    for each vector. -/
theorem cost_basis (hS : modelIn D A B ⊆ S) : ComputesRt S (baIn D τ) (baCost L) := by
  have hi : ∀ ω, LinearIndependent ℂ (τ.vec (D ω)) := fun ω => (hτ ω).fits.indep
  refine (cost_vec D A B τ hS).toRt.bind fun S₁ s1 g1 => ?_
  refine (cost_gramSchmidt (f := fun ω => τ.vec (D ω)) hi fun k p => g1 ⟨k, p, rfl⟩).toRt.bind
    fun S₂ s2 g2 => ?_
  refine (cost_normed (w := fun ω k => τ.gsw (D ω) k) (fun k p => g2 ⟨k, k.2, .inr ⟨p, rfl⟩⟩)
    (fun k => g2 ⟨k, k.2, .inl rfl⟩) fun ω k => (hτ ω).fits.gsw_ne k).mono subset_rfl ?_ le_rfl
  rintro _ ⟨k, p, rfl⟩
  refine .inr ⟨k, p, ?_⟩
  funext ω
  rw [(hτ ω).fits.basis_apply k]; rfl

/-! ## Bath matrix and hybridization -/

/-- The entries of the bath matrix and the hybridization amplitudes in the Krylov basis. -/
def maIn : Set (Ω → ℂ) :=
  {z | ∃ j k, z = fun ω => bathMat (D ω) (τ.basis (D ω)) j k} ∪
    {z | ∃ α k, z = fun ω => hybMat (D ω) (τ.basis (D ω)) α k}

/-- **Cost of the bath matrix and the hybridization** in the Krylov basis. -/
theorem cost_mats (hS : modelIn D A B ⊆ S) (hB : baIn D τ ⊆ S) :
    Computes S (maIn D τ) (L * L * (4 * L + 1) + m * L * (3 * L + 1)) := by
  have hb : ∀ k p, (fun ω => τ.basis (D ω) k p) ∈ S := fun k p => hB ⟨k, p, rfl⟩
  refine Computes.union ?_ ?_
  · have := Computes.range (S := S) (k := 4 * L + 1)
      (f := fun (x : Fin L × Fin L) ω => bathMat (D ω) (τ.basis (D ω)) x.1 x.2) fun x => by
        have e : (fun ω => bathMat (D ω) (τ.basis (D ω)) x.1 x.2) = fun ω => ∑ p,
            star (τ.basis (D ω) x.2 p) * (((D ω).ε p : ℂ) * τ.basis (D ω) x.1 p) := by
          funext ω
          rw [bathMat, inner_eq_sum]
          exact Finset.sum_congr rfl fun p _ => by rw [hOne_apply]; rfl
        rw [e]
        have := cost_sum (S := S) (k := 3) Finset.univ (f := fun p ω =>
          star (τ.basis (D ω) x.2 p) * (((D ω).ε p : ℂ) * τ.basis (D ω) x.1 p)) fun p _ =>
            ((comp_mem (hb x.2 p)).star.mul (cost_mul (hS (eps_mem D A B p)) (hb x.1 p))).le
              (by omega)
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact this.le (by omega)
    rw [Fintype.card_prod, Fintype.card_fin] at this
    refine this.mono subset_rfl ?_ le_rfl
    rintro _ ⟨j, k, rfl⟩
    exact ⟨(j, k), rfl⟩
  · have := Computes.range (S := S) (k := 3 * L + 1)
      (f := fun (x : Fin m × Fin L) ω => hybMat (D ω) (τ.basis (D ω)) x.1 x.2) fun x =>
        cost_inner (x := fun ω => τ.basis (D ω) x.2) (y := fun ω => (D ω).hybV x.1)
          (fun p => hb x.2 p) (fun p => hS (V_mem D A B x.1 p))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    refine this.mono subset_rfl ?_ le_rfl
    rintro _ ⟨α, k, rfl⟩
    exact ⟨(α, k), rfl⟩

/-! ## The dark part -/

/-- The entries of the normalized dark insertions `vDVec`. -/
def dkIn : Set (Ω → ℂ) :=
  {z | ∃ (b : Fin (τ.a * 2)) (k : Fin (L - τ.a)), z = fun ω => (τ.form (hτ ω)).vDVec b k}

/-- **Cost of the dark insertions**: the strengths `r_j` with one square root each, then one
    division for each entry; no division for the modes with `r_j = 0`. -/
theorem cost_dkIn (hM : maIn D τ ⊆ S) :
    ComputesRt S (dkIn D fr τ hτ) (L * (3 * L + 2) + 2 * L * L * 2) := by
  have hb : ∀ j k, (fun ω => bathMat (D ω) (τ.basis (D ω)) j k) ∈ S :=
    fun j k => hM (.inl ⟨j, k, rfl⟩)
  have haL : τ.a ≤ L := τ.le
  have c1 : ComputesRt S (Set.range fun (j : Fin τ.a) ω => (((τ.form (hτ ω)).rb j : ℝ) : ℂ))
      (L * (3 * L + 2)) := by
    have := ComputesRt.range (S := S) (k := 3 * L + 2)
      (f := fun (j : Fin τ.a) ω => (((τ.form (hτ ω)).rb j : ℝ) : ℂ)) fun j => by
        set x : Ω → ℝ := fun ω => ∑ k : Fin (L - τ.a),
          ‖bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)‖ ^ 2
        have e : (fun ω => (x ω : ℂ)) = fun ω => ∑ k : Fin (L - τ.a),
            star (bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) *
              bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k) := by
          funext ω
          simp only [x, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
        have h1 := cost_sum (S := S) (k := 2) Finset.univ (f := fun (k : Fin (L - τ.a)) ω =>
          star (bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) *
              bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) fun k _ =>
            ((comp_mem (hb (lo τ.le j) (hi τ.a k))).star.mul
              (comp_mem (hb (lo τ.le j) (hi τ.a k)))).le (by omega)
        rw [← e, Finset.card_univ, Fintype.card_fin] at h1
        exact (h1.toRt.bind fun S' _ g => cost_sqrt (sub_single.mp g) fun ω =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).le (by omega)
    rw [Fintype.card_fin] at this
    exact this.le (Nat.mul_le_mul_right _ haL)
  refine c1.bindA fun S₁ s1 g1 => ?_
  have hr : ∀ j : Fin τ.a, (fun ω => (((τ.form (hτ ω)).rb j : ℝ) : ℂ)) ∈ S₁ := fun j => g1 ⟨j, rfl⟩
  have := Computes.range (S := S₁) (k := 2)
    (f := fun (x : Fin (τ.a * 2) × Fin (L - τ.a)) ω => (τ.form (hτ ω)).vDVec x.1 x.2) fun x => by
      set j : Fin τ.a := (finProdFinEquiv.symm x.1).1
      set s : Fin 2 := (finProdFinEquiv.symm x.1).2
      have e : ∀ ω, (τ.form (hτ ω)).vDVec x.1 x.2 = if s = 0 then
          (((τ.form (hτ ω)).rb j : ℝ) : ℂ)⁻¹ *
            bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a x.2)
          else (((τ.form (hτ ω)).rb j : ℝ) : ℂ)⁻¹ *
            star (bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a x.2)) := fun ω => rfl
      simp only [e]
      by_cases hz : τ.zr j = true
      · have h0 : ∀ ω, (((τ.form (hτ ω)).rb j : ℝ) : ℂ)⁻¹ = 0 := fun ω => by
          rw [show (τ.form (hτ ω)).rb j = 0 from ((hτ ω).zr j).mpr hz]; simp
        simp only [h0, zero_mul, ite_self]
        exact cost_zero.le (by omega)
      · have h0 : ∀ ω, (((τ.form (hτ ω)).rb j : ℝ) : ℂ) ≠ 0 := fun ω => by
          have : (τ.form (hτ ω)).rb j ≠ 0 := fun h => hz (((hτ ω).zr j).mp h)
          exact_mod_cast this
        have hbx := s1 (hb (lo τ.le j) (hi τ.a x.2))
        by_cases hs : s = 0
        · simp only [ite_eq_left hs, inv_mul_eq_div]
          exact (Computes.op (.div hbx (hr j) h0)).le (by omega)
        · simp only [ite_eq_right hs, inv_mul_eq_div]
          exact (Computes.op (.conj hbx)).bind fun S' h1 h2 =>
            .op (.div (sub_single.mp h2) (h1 (hr j)) h0)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  refine this.mono subset_rfl ?_ ?_
  · rintro _ ⟨b, k, rfl⟩
    exact ⟨(b, k), rfl⟩
  · refine Nat.mul_le_mul_right 2 (Nat.mul_le_mul ?_ (Nat.sub_le _ _))
    omega

/-- **Cost of the dark one-particle matrix.** -/
theorem cost_hDark (hM : maIn D τ ⊆ S) :
    Computes S (mEnt (κ := Fin (L - τ.a)) (ι := Fin (L - τ.a)) fun ω => (τ.form (hτ ω)).hDark)
      (L * L * 2) := by
  have hb : ∀ j k, (fun ω => bathMat (D ω) (τ.basis (D ω)) j k) ∈ S :=
    fun j k => hM (.inl ⟨j, k, rfl⟩)
  have := cost_ent (S := S) (c := 2) (α := Fin (L - τ.a)) (β := Fin (L - τ.a))
    (X := fun ω => (τ.form (hτ ω)).hDark) fun j k => by
      have e : ∀ ω, (τ.form (hτ ω)).hDark j k = if (τ.band (hi τ.a j)).1 then
          if (τ.band (hi τ.a k)).1 then bathMat (D ω) (τ.basis (D ω)) (hi τ.a j) (hi τ.a k) else 0
          else if (τ.band (hi τ.a k)).1 then 0 else
            -bathMat (D ω) (τ.basis (D ω)) (hi τ.a k) (hi τ.a j) := fun ω => rfl
      simp only [e]
      by_cases h1 : (τ.band (hi τ.a j)).1 <;> by_cases h2 : (τ.band (hi τ.a k)).1
      · simp only [h1, h2, ite_true]; exact (comp_mem (hb _ _)).le (by omega)
      · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false]; exact cost_zero.le (by omega)
      · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false]; exact cost_zero.le (by omega)
      · simp only [h1, h2, Bool.false_eq_true, ite_false]
        exact (comp_mem (hb _ _)).neg.le (by omega)
  rw [Fintype.card_fin] at this
  exact this.le (Nat.mul_le_mul_right 2 (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)))

/-! ## The modes of the frame in the Krylov basis -/

variable {M N : ℕ} (P : Fin M → Fin m × Fin N) (ι : Fin M ↪ Fin L)
  (hP : ∀ ω, LinearIndependent ℂ ((D ω).kvec ∘ P))

/-- The inner products `⟪u_j, v_k⟫` of the Krylov basis with the modes `v_k = w_k / ‖w_k‖` of the
    frame, and the norms `‖w_k‖`. -/
def ovIn : Set (Ω → ℂ) :=
  {z | ∃ j k, z = fun ω => ⟪τ.basis (D ω) j, (D ω).rot P ι (hP ω) (ι k)⟫_ℂ} ∪
    {z | ∃ k, z = fun ω => ((‖(D ω).gsv P k‖ : ℝ) : ℂ)}

/-- The operation count of the overlaps. -/
def ovCost (M L N : ℕ) : ℕ :=
  M * L * N + M * ((M + 1) * (5 * L + 2)) + (M * (1 + L) + L * M * (3 * L + 1))

/-- **Cost of the frame in the Krylov basis**: Gram–Schmidt of the pivot vectors, one square root
    for each of them, and the inner products. -/
theorem cost_overlap (hS : modelIn D A B ⊆ S) (hB : baIn D τ ⊆ S) :
    ComputesRt S (ovIn D τ P ι hP) (ovCost M L N) := by
  refine ((cost_rotation D A B P ι hP).1.mono hS subset_rfl le_rfl).toRt.bind fun S₁ s1 g1 => ?_
  refine (cost_normed (w := fun ω k => (D ω).gsv P k) (fun k p => g1 ⟨k, k.2, .inr ⟨p, rfl⟩⟩)
    (fun k => g1 ⟨k, k.2, .inl rfl⟩) fun ω k => (D ω).gsv_ne (hP ω) k).bindA fun S₂ s2 g2 => ?_
  have := Computes.range (S := S₂) (k := 3 * L + 1)
    (f := fun (x : Fin L × Fin M) ω => ⟪τ.basis (D ω) x.1, (D ω).rot P ι (hP ω) (ι x.2)⟫_ℂ)
    fun x => cost_inner (x := fun ω => τ.basis (D ω) x.1)
      (y := fun ω => (D ω).rot P ι (hP ω) (ι x.2))
      (fun p => s2 (s1 (hB ⟨x.1, p, rfl⟩))) fun p => by
        have e : (fun ω => (D ω).rot P ι (hP ω) (ι x.2) p) =
            fun ω => ((‖(D ω).gsv P x.2‖ : ℝ) : ℂ)⁻¹ * (D ω).gsv P x.2 p := by
          funext ω; rw [rot_apply]; rfl
        rw [e]; exact g2 (.inr ⟨x.2, p, rfl⟩)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  have h2 := this.union (Computes.of_subset (T := {z | ∃ k, z = fun ω =>
    ((‖(D ω).gsv P k‖ : ℝ) : ℂ)}) (fun z hz => g2 (.inl hz)) 0)
  refine h2.mono subset_rfl (Set.union_subset_union_left _ ?_) le_rfl
  rintro _ ⟨j, k, rfl⟩
  exact ⟨(j, k), rfl⟩

/-- **Cost of the scale** `s_S` of the monomial `S`, the product of the norms `‖w_k‖` of its
    modes. -/
theorem cost_scl (hO : ∀ k, (fun ω => ((‖(D ω).gsv P k‖ : ℝ) : ℂ)) ∈ S)
    (Q : Finset ((Fin m ⊕ Fin L) × Fin 2)) :
    Computes S {fun ω => (D ω).scl P ι Q} (2 * Q.card + 1) := by
  have := cost_prod (S₀ := S) (k := 1) Q (f := fun i ω => (D ω).msc P ι i.1) fun i _ => by
    have h1 : Computes S {fun _ : Ω => (1 : ℂ)} 1 := by simpa using cost_rat (S := S) 1
    rcases hi : i.1 with α | j
    · exact h1
    · by_cases hj : ∃ k, ι k = j
      · obtain ⟨k, rfl⟩ := hj
        simp only [msc_emb]
        exact (comp_mem (hO k)).le (by omega)
      · have e : (fun ω => (D ω).msc P ι (.inr j)) = fun _ => (1 : ℂ) := by
          funext ω
          simp only [msc]
          rw [Function.extend_apply' _ _ _ hj]; rfl
        rw [e]; exact h1
  exact this.le (by omega)

include hP in
/-- **Cost of all scales** `s_S` of the monomials of the frame, from the levels and hybridizations,
    with one square root for each pivot. -/
theorem cost_scales (hS : modelIn D A B ⊆ S) :
    ComputesRt S {z | ∃ Q ∈ (frameSet (m := m) ι).powerset, z = fun ω => (D ω).scl P ι Q}
      (M * L * N + M * ((M + 1) * (5 * L + 2)) +
        (M * (1 + L) + 4 ^ (m + M) * (4 * (m + M) + 1))) := by
  refine ((cost_rotation D A B P ι hP).1.mono hS subset_rfl le_rfl).toRt.bind fun S₁ s1 g1 => ?_
  refine (cost_normed (w := fun ω k => (D ω).gsv P k) (fun k p => g1 ⟨k, k.2, .inr ⟨p, rfl⟩⟩)
    (fun k => g1 ⟨k, k.2, .inl rfl⟩) fun ω k => (D ω).gsv_ne (hP ω) k).bindA fun S₂ s2 g2 => ?_
  have h := Computes.biUnion (S := S₂) (k := 4 * (m + M) + 1) (frameSet (m := m) ι).powerset
    (T := fun Q => {fun ω => (D ω).scl P ι Q}) fun Q hQ => by
      refine (cost_scl D P ι (fun k => g2 (.inl ⟨k, rfl⟩)) Q).le ?_
      have := Finset.card_le_card (Finset.mem_powerset.mp hQ)
      rw [card_frameSet] at this
      omega
  rw [Finset.card_powerset, card_frameSet, pow_mul] at h
  refine h.mono subset_rfl ?_ (by norm_num)
  rintro _ ⟨Q, hQ, rfl⟩
  exact Set.mem_biUnion hQ rfl

end Family

end ImpurityComplexity.Jiang
