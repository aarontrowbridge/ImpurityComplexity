import ImpurityComplexity.JiangBitsRun
import ImpurityComplexity.JiangBitsPivot

/-!
# Size of the programs for the Krylov form

The programs of `JiangFamilyBasis` in the calculus `SC`: Gram–Schmidt (`sc_gramSchmidt`), its
normalization, the bandwise Krylov basis (`sc_basis`), the bath matrix, the dark insertions
(`sc_dkIn`) and the frame of Theorem 5 (`sc_overlap`). They divide by the squared norms of the
Gram–Schmidt vectors and by the norms, and take square roots of these and of the nonzero squared
couplings `r_j²`; the assumptions are that these numbers are at least `μ`.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open InnerProductSpace Quench
open scoped ComplexConjugate

variable {Ω : Type*} {S : Set (Ω → ℂ)} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ} [hμ : Fact (0 < μ)]
  {n L e : ℕ}

/-- A power times a number. -/
lemma sc_pow_mul {x y : Ω → ℂ} (hx : x ∈ S) (hy : y ∈ S) {j : ℕ} (hj : j ≤ Z ^ e) :
    SC Z μ S {fun ω => x ω ^ j * y ω} (2 * e + 2) := by
  refine (SC.loop (T := fun j => {fun ω => x ω ^ j * y ω}) (b := e + 1) (c := 1) hj
    (by simpa using hy) (fun i hi X hX _ hS t ht ω => ?_) fun i _ S' s1 g1 => ?_).le (by omega)
  · rw [Set.mem_singleton_iff.mp ht, norm_mul, norm_pow]
    calc ‖x ω‖ ^ i * ‖y ω‖ ≤ X ^ i * X :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hS _ hx ω) i) (hS _ hy ω) (norm_nonneg _)
            (by positivity)
      _ = X ^ (i + 1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (add_size (hi.le.trans hj) (one_le_pow_size Z 0)
          le_rfl (by omega))
  · have h1 : (fun ω => x ω ^ (i + 1) * y ω) = fun ω => x ω * (x ω ^ i * y ω) := by
      funext ω; ring
    rw [h1]
    exact sc_mul (s1 hx) (sub_single.mp g1)

/-- A scalar product in `ℂ^L`. -/
lemma sc_inner (hL : L ≤ Z ^ e) {x y : Ω → EuclideanSpace ℂ (Fin L)}
    (hx : ∀ p, (fun ω => x ω p) ∈ S) (hy : ∀ p, (fun ω => y ω p) ∈ S) :
    SC Z μ S {fun ω => ⟪x ω, y ω⟫_ℂ} (2 * e + 6) := by
  have e1 : (fun ω => ⟪x ω, y ω⟫_ℂ) = fun ω => ∑ p, star (x ω p) * y ω p := by
    funext ω; rw [inner_eq_sum]; rfl
  rw [e1]
  exact (sc_sum (S := S) Finset.univ (f := fun p ω => star (x ω p) * y ω p) (by simpa using hL)
    fun p _ => (SC.mem (hx p)).star.mul (SC.mem (hy p))).le (by omega)

lemma norm_sq_le_pow {x : EuclideanSpace ℂ (Fin L)} {X : ℝ} (hX : 2 ≤ X) (h : ∀ p, ‖x p‖ ≤ X) :
    ‖x‖ ^ 2 ≤ X ^ (L + 2) ∧ ‖x‖ ≤ X ^ (L + 2) := by
  have h1 : ‖x‖ ^ 2 ≤ X ^ (L + 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ p, ‖x p‖ ^ 2 ≤ ∑ _p : Fin L, X ^ 2 :=
          Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (h p) 2
      _ = L * X ^ 2 := by simp
      _ ≤ X ^ L * X ^ 2 := by gcongr; exact nat_le_pow hX le_rfl
      _ = _ := (pow_add _ _ _).symm
  refine ⟨h1, ?_⟩
  have h2 : 1 ≤ X ^ (L + 2) := one_le_pow₀ (by linarith)
  nlinarith [norm_nonneg x]

/-- **Size of Gram–Schmidt**, for `n` vectors in `ℂ^L` whose pivots are at least `μ`. -/
theorem sc_gramSchmidt (hL : L ≤ Z ^ e) (hn : n ≤ Z ^ e) {f : Ω → Fin n → EuclideanSpace ℂ (Fin L)}
    (hf : ∀ ω k, μ ≤ ‖gramSchmidt ℂ (f ω) k‖ ^ 2) (hS : ∀ k p, (fun ω => f ω k p) ∈ S) :
    SC Z μ S (gsSet f n) (12 * e + 30) := by
  have hself : ∀ ω k, ‖⟪gramSchmidt ℂ (f ω) k, gramSchmidt ℂ (f ω) k⟫_ℂ‖ =
      ‖gramSchmidt ℂ (f ω) k‖ ^ 2 := fun ω k => by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hnn : ∀ ω k, μ ≤ ‖⟪gramSchmidt ℂ (f ω) k, gramSchmidt ℂ (f ω) k⟫_ℂ‖ := fun ω k => by
    rw [hself]; exact hf ω k
  refine (SC.loop (T := gsSet f) (b := e + 2) (c := 8 * e + 27) hn
    (by rintro _ ⟨k, hk, -⟩; omega) (fun j hj X hX _ hSX t ht ω => ?_)
      fun j hj S' hS' hT => ?_).le (by omega)
  · obtain ⟨k, -, hz⟩ := ht
    obtain ⟨b1, b2⟩ := norm_sq_le_pow hX fun p => hSX _ (hS k p) ω
    have hp : X ^ (L + 2) ≤ X ^ Z ^ (e + 2) := pow_le_pow_right₀ (by linarith)
      (add_size hL (two_size Z) (by omega) (by omega))
    have hgs := Jiang.norm_gs_le (f ω) k
    rcases hz with rfl | ⟨p, rfl⟩
    · simp only [hself]
      exact (pow_le_pow_left₀ (norm_nonneg _) hgs 2).trans (b1.trans hp)
    · exact (PiLp.norm_apply_le _ p).trans (hgs.trans (b2.trans hp))
  set kj : Fin n := ⟨j, hj⟩
  have hcard : (Finset.Iio kj).card ≤ Z ^ e := by rw [Fin.card_Iio]; exact hj.le.trans hn
  have hw : ∀ l : Fin n, l < kj → ∀ p, (fun ω => gramSchmidt ℂ (f ω) l p) ∈ S' :=
    fun l hl p => hT ⟨l, hl, Or.inr ⟨p, rfl⟩⟩
  have hnm : ∀ l : Fin n, l < kj →
      (fun ω => ⟪gramSchmidt ℂ (f ω) l, gramSchmidt ℂ (f ω) l⟫_ℂ) ∈ S' :=
    fun l hl => hT ⟨l, hl, Or.inl rfl⟩
  have hf' : ∀ p, (fun ω => f ω kj p) ∈ S' := fun p => hS' (hS kj p)
  set qf : Fin n → Ω → ℂ := fun l ω => ⟪gramSchmidt ℂ (f ω) l, f ω kj⟫_ℂ /
    ⟪gramSchmidt ℂ (f ω) l, gramSchmidt ℂ (f ω) l⟫_ℂ
  have c1 : SC Z μ S' (⋃ l ∈ Finset.Iio kj, {qf l}) (3 * e + 8) :=
    (SC.biUnion (S := S') (c := 2 * e + 8) (Finset.Iio kj) (T := fun l => {qf l}) hcard
      fun l hl => ((sc_inner hL (fun p => hw l (Finset.mem_Iio.mp hl) p) hf').bind
        fun S'' h1 h2 => sc_div (sub_single.mp h2) (h1 (hnm l (Finset.mem_Iio.mp hl)))
          fun ω => hnn ω l)).le (by omega)
  refine (c1.bind (c' := 5 * e + 17) fun S₁ s1 g1 => ?_).le (by omega)
  have hq : ∀ l ∈ Finset.Iio kj, qf l ∈ S₁ := fun l hl => g1 (Set.mem_biUnion hl rfl)
  have c2 : SC Z μ S₁ (Set.range fun (p : Fin L) ω => gramSchmidt ℂ (f ω) kj p) (3 * e + 6) := by
    refine (SC.range (c := 2 * e + 6) (by simpa using hL) fun p => ?_).le (by omega)
    have e1 : (fun ω => gramSchmidt ℂ (f ω) kj p) = fun ω => f ω kj p -
        ∑ l ∈ Finset.Iio kj, qf l ω * gramSchmidt ℂ (f ω) l p := by
      funext ω; rw [gramSchmidt_apply]
    rw [e1]
    exact ((SC.mem (s1 (hf' p))).sub' (sc_sum (S := S₁) (c := 1) (Finset.Iio kj)
      (f := fun l ω => qf l ω * gramSchmidt ℂ (f ω) l p) hcard fun l hl =>
        sc_mul (hq l hl) (s1 (hw l (Finset.mem_Iio.mp hl) p)))).le (by omega)
  refine (c2.bind (c' := 2 * e + 7) fun S₂ s2 g2 =>
    (sc_inner hL (x := fun ω => gramSchmidt ℂ (f ω) kj) (y := fun ω => gramSchmidt ℂ (f ω) kj)
      (fun p => g2 ⟨p, rfl⟩) (fun p => g2 ⟨p, rfl⟩)).union
      (SC.of_subset (T := gsSet f j ∪ Set.range fun (p : Fin L) ω => gramSchmidt ℂ (f ω) kj p)
        (Set.union_subset ((hT.trans s1).trans s2) g2) 0)).mono subset_rfl ?_ (by omega)
  rintro z ⟨k, hk, hz⟩
  rcases Nat.lt_or_ge k.1 j with h | h
  · exact Or.inr (Or.inl ⟨k, h, hz⟩)
  · obtain rfl : k = kj := Fin.ext (by simp [kj]; omega)
    rcases hz with rfl | ⟨p, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨p, rfl⟩)

lemma le_norm_of_sq {x : ℝ} (hx : 0 ≤ x) (hμ1 : μ ≤ 1) (h : μ ≤ x ^ 2) : μ ≤ x := by
  have := hμ.out
  by_contra hc
  nlinarith

/-- **Normalization**, one square root and `L` divisions for each vector. -/
lemma sc_normed (hL : L ≤ Z ^ e) (hn : n ≤ Z ^ e) (hμ1 : μ ≤ 1)
    {w : Ω → Fin n → EuclideanSpace ℂ (Fin L)}
    (hw : ∀ k p, (fun ω => w ω k p) ∈ S) (hnn : ∀ k, (fun ω => ⟪w ω k, w ω k⟫_ℂ) ∈ S)
    (h0 : ∀ ω k, μ ≤ ‖w ω k‖ ^ 2) : SC Z μ S (nmSet w) (2 * e + 4) := by
  have h1 : ∀ k, SC Z μ S ({fun ω => ((‖w ω k‖ : ℝ) : ℂ)} ∪
      Set.range fun (p : Fin L) ω => ((‖w ω k‖ : ℝ) : ℂ)⁻¹ * w ω k p) (e + 3) := fun k => by
    have e1 : (fun ω => ⟪w ω k, w ω k⟫_ℂ) = fun ω => ((‖w ω k‖ ^ 2 : ℝ) : ℂ) := by
      funext ω; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h2 := sc_sqrt (Z := Z) (μ := μ) (e1 ▸ hnn k) fun ω => h0 ω k
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    refine (h2.bind (c' := e + 2) fun S' s1 g1 => ?_).le (by omega)
    refine ((SC.of_subset g1 0).union (c' := e + 1)
      (SC.range (by simpa using hL) fun p => ?_)).le (by omega)
    have e2 : (fun ω => ((‖w ω k‖ : ℝ) : ℂ)⁻¹ * w ω k p) =
        fun ω => w ω k p / ((‖w ω k‖ : ℝ) : ℂ) := by funext ω; rw [div_eq_inv_mul]
    rw [e2]
    exact sc_div (s1 (hw k p)) (sub_single.mp g1) fun ω => by
      rw [Complex.norm_real, norm_norm]; exact le_norm_of_sq (norm_nonneg _) hμ1 (h0 ω k)
  refine (SC.iUnion (by simpa using hn) h1).mono subset_rfl ?_ (by omega)
  rintro _ (⟨k, rfl⟩ | ⟨k, p, rfl⟩)
  · exact Set.mem_iUnion.mpr ⟨k, .inl rfl⟩
  · exact Set.mem_iUnion.mpr ⟨k, .inr ⟨p, rfl⟩⟩

end ImpurityComplexity.Arith

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Arith BD Exchange Quench
open scoped InnerProductSpace ComplexConjugate Kronecker

variable {Ω : Type*} {S : Set (Ω → ℂ)} {m L : ℕ} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ}
  [hμ : Fact (0 < μ)]

section Family

variable (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (fr : Ω → ℝ) (τ : DType m L)
  (hτ : ∀ ω, τ.Fits (D ω) (fr ω)) (hLZ : L + 1 ≤ Z) (hmZ : m ≤ Z) (hμ1 : μ ≤ 1)

include hLZ in
lemma sc_vec (hS : modelIn D A B ⊆ S) :
    SC Z μ S {z | ∃ k p, z = fun ω => τ.vec (D ω) k p} 6 := by
  have hL : Fintype.card (Fin L) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  have := SC.range (S := S) (μ := μ) (c := 4) (e := 2)
    (f := fun (x : Fin L × Fin L) ω => τ.vec (D ω) x.1 x.2)
    (by rw [Fintype.card_prod]; exact mul_size hL hL (by norm_num)) fun x => by
      show SC Z μ S {fun ω => (τ.gen x.1).ent τ.bl (D ω) x.2} 4
      rcases τ.gen x.1 with ⟨b, i, α⟩ | q
      · by_cases h : τ.bl x.2 = b
        · by_cases h' : b.2 = none ∧ (i : ℕ) ≠ 0
          · simp only [Gen.ent, ite_eq_left h, ite_eq_left h']
            exact sc_zero.le (by omega)
          · simp only [Gen.ent, ite_eq_left h, ite_eq_right h']
            exact (sc_pow_mul (e := 1) (hS (eps_mem D A B x.2)) (hS (V_mem D A B α x.2))
              (by rw [pow_one]; omega)).le (by omega)
        · simp only [Gen.ent, ite_eq_right h]
          exact sc_zero.le (by omega)
      · by_cases h : x.2 = q
        · simp only [Gen.ent, ite_eq_left h]
          exact sc_one.le (by omega)
        · simp only [Gen.ent, ite_eq_right h]
          exact sc_zero.le (by omega)
  refine this.sub subset_rfl ?_
  rintro _ ⟨k, p, rfl⟩
  exact ⟨(k, p), rfl⟩

include hτ hLZ hμ1 in
/-- **Size of the bandwise Krylov basis**, if the pivots are at least `μ`. -/
theorem sc_basis (hG : ∀ ω k, μ ≤ ‖τ.gsw (D ω) k‖ ^ 2) (hS : modelIn D A B ⊆ S) :
    SC Z μ S (baIn D τ) 60 := by
  have hL : L ≤ Z ^ 1 := by rw [pow_one]; omega
  refine ((sc_vec D A B τ hLZ hS).bind fun S₁ s1 g1 =>
    (sc_gramSchmidt (f := fun ω => τ.vec (D ω)) hL hL hG fun k p => g1 ⟨k, p, rfl⟩).bind
    fun S₂ s2 g2 => sc_normed (w := fun ω k => τ.gsw (D ω) k) hL hL hμ1
      (fun k p => g2 ⟨k, k.2, .inr ⟨p, rfl⟩⟩) (fun k => g2 ⟨k, k.2, .inl rfl⟩) hG).mono
        subset_rfl ?_ (by norm_num)
  rintro _ ⟨k, p, rfl⟩
  refine .inr ⟨k, p, ?_⟩
  funext ω
  rw [(hτ ω).fits.basis_apply k]; rfl

include hLZ hmZ in
/-- **Size of the bath matrix and the hybridization** in the Krylov basis. -/
theorem sc_mats (hS : modelIn D A B ⊆ S) (hB : baIn D τ ⊆ S) : SC Z μ S (maIn D τ) 40 := by
  have hL : L ≤ Z ^ 1 := by rw [pow_one]; omega
  have hLc : Fintype.card (Fin L) ≤ Z ^ 1 := by simpa using hL
  have hmc : Fintype.card (Fin m) ≤ Z ^ 1 := by simpa using hmZ
  have hb : ∀ k p, (fun ω => τ.basis (D ω) k p) ∈ S := fun k p => hB ⟨k, p, rfl⟩
  refine (SC.union (c := 16) (c' := 16) ?_ ?_).le (by norm_num)
  · refine (SC.range (S := S) (c := 12) (e := 2)
      (f := fun (x : Fin L × Fin L) ω => bathMat (D ω) (τ.basis (D ω)) x.1 x.2)
      (by rw [Fintype.card_prod]; exact mul_size hLc hLc (by norm_num)) fun x => ?_).mono
        subset_rfl ?_ (by norm_num)
    · have e : (fun ω => bathMat (D ω) (τ.basis (D ω)) x.1 x.2) = fun ω => ∑ p,
          star (τ.basis (D ω) x.2 p) * (((D ω).ε p : ℂ) * τ.basis (D ω) x.1 p) := by
        funext ω
        rw [bathMat, inner_eq_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [hOne_apply]; rfl
      rw [e]
      exact (sc_sum (S := S) (e := 1) Finset.univ (f := fun p ω =>
        star (τ.basis (D ω) x.2 p) * (((D ω).ε p : ℂ) * τ.basis (D ω) x.1 p))
        (by rwa [Finset.card_univ]) fun p _ =>
          (SC.mem (hb x.2 p)).star.mul (sc_mul (hS (eps_mem D A B p)) (hb x.1 p))).le
            (by norm_num)
    · rintro _ ⟨j, k, rfl⟩
      exact ⟨(j, k), rfl⟩
  · refine (SC.range (S := S) (c := 8) (e := 2)
      (f := fun (x : Fin m × Fin L) ω => hybMat (D ω) (τ.basis (D ω)) x.1 x.2)
      (by rw [Fintype.card_prod]; exact mul_size hmc hLc (by norm_num)) fun x =>
        sc_inner hL (x := fun ω => τ.basis (D ω) x.2) (y := fun ω => (D ω).hybV x.1)
          (fun p => hb x.2 p) (fun p => hS (V_mem D A B x.1 p))).mono subset_rfl ?_ (by norm_num)
    rintro _ ⟨α, k, rfl⟩
    exact ⟨(α, k), rfl⟩

include hLZ hμ1 in
/-- **Size of the dark insertions**, if the nonzero squared couplings are at least `μ`. -/
theorem sc_dkIn (hR : ∀ ω (j : Fin τ.a), τ.zr j ≠ true → μ ≤ ∑ k : Fin (L - τ.a),
      ‖bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)‖ ^ 2) (hM : maIn D τ ⊆ S) :
    SC Z μ S (dkIn D fr τ hτ) 30 := by
  have hb : ∀ j k, (fun ω => bathMat (D ω) (τ.basis (D ω)) j k) ∈ S :=
    fun j k => hM (.inl ⟨j, k, rfl⟩)
  have haL : τ.a ≤ L := τ.le
  have ha : Fintype.card (Fin τ.a) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  have hLa : Fintype.card (Fin (L - τ.a)) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  have ha2 : Fintype.card (Fin (τ.a * 2)) ≤ Z ^ 2 := by
    rw [Fintype.card_fin] at ha ⊢; exact mul_size ha (two_size Z) (by norm_num)
  set T : Fin τ.a → Set (Ω → ℂ) := fun j => if τ.zr j = true then ∅ else
    {fun ω => (((τ.form (hτ ω)).rb j : ℝ) : ℂ)}
  have c1 : SC Z μ S (⋃ j, T j) 11 := by
    refine (SC.iUnion (c := 10) ha fun j => ?_).le (by norm_num)
    by_cases hz : τ.zr j = true
    · simp only [T, ite_eq_left hz]; exact SC.of_subset (Set.empty_subset _) _
    simp only [T, ite_eq_right hz]
    set x : Ω → ℝ := fun ω => ∑ k : Fin (L - τ.a),
      ‖bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)‖ ^ 2
    have e : (fun ω => (x ω : ℂ)) = fun ω => ∑ k : Fin (L - τ.a),
        star (bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) *
          bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k) := by
      funext ω
      simp only [x, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have h1 := sc_sum (S := S) (μ := μ) (e := 1) Finset.univ (f := fun (k : Fin (L - τ.a)) ω =>
      star (bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) *
          bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) (by rwa [Finset.card_univ])
        fun k _ => (SC.mem (hb (lo τ.le j) (hi τ.a k))).star.mul
            (SC.mem (hb (lo τ.le j) (hi τ.a k)))
    rw [← e] at h1
    exact (h1.bind fun S' _ g => sc_sqrt (sub_single.mp g) fun ω => hR ω j hz).le (by norm_num)
  refine (c1.bind (c' := 7) fun S₁ s1 g1 => ?_).le (by norm_num)
  have hr : ∀ j : Fin τ.a, τ.zr j ≠ true → (fun ω => (((τ.form (hτ ω)).rb j : ℝ) : ℂ)) ∈ S₁ :=
    fun j hj => g1 (Set.mem_iUnion.mpr ⟨j, by simp only [T, ite_eq_right hj]; rfl⟩)
  refine (SC.range (S := S₁) (c := 3) (e := 3)
    (f := fun (x : Fin (τ.a * 2) × Fin (L - τ.a)) ω => (τ.form (hτ ω)).vDVec x.1 x.2)
    (by rw [Fintype.card_prod]; exact mul_size ha2 hLa (by norm_num)) fun x => ?_).mono
      subset_rfl ?_ (by norm_num)
  · set j : Fin τ.a := (finProdFinEquiv.symm x.1).1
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
      exact sc_zero.le (by omega)
    · have h0 : ∀ ω, μ ≤ ‖(((τ.form (hτ ω)).rb j : ℝ) : ℂ)‖ := fun ω => by
        rw [Complex.norm_real, Real.norm_of_nonneg ((τ.form (hτ ω)).rb_nonneg j)]
        refine le_norm_of_sq ((τ.form (hτ ω)).rb_nonneg j) hμ1 ((hR ω j hz).trans (le_of_eq ?_))
        exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      have hbx := s1 (hb (lo τ.le j) (hi τ.a x.2))
      by_cases hs : s = 0
      · simp only [ite_eq_left hs, inv_mul_eq_div]
        exact (sc_div hbx (hr j hz) h0).le (by omega)
      · simp only [ite_eq_right hs, inv_mul_eq_div]
        exact ((sc_conj hbx).bind fun S' h1 h2 =>
          sc_div (sub_single.mp h2) (h1 (hr j hz)) h0).le (by omega)
  · rintro _ ⟨b, k, rfl⟩
    exact ⟨(b, k), rfl⟩

include hLZ in
/-- **Size of the dark one-particle matrix.** -/
theorem sc_hDark (hM : maIn D τ ⊆ S) :
    SC Z μ S (mEnt (κ := Fin (L - τ.a)) (ι := Fin (L - τ.a)) fun ω => (τ.form (hτ ω)).hDark) 5 := by
  have hb : ∀ j k, (fun ω => bathMat (D ω) (τ.basis (D ω)) j k) ∈ S :=
    fun j k => hM (.inl ⟨j, k, rfl⟩)
  have hLa : Fintype.card (Fin (L - τ.a)) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  refine sc_ent (S := S) (c := 3) (α := Fin (L - τ.a)) (β := Fin (L - τ.a)) hLa hLa
    (X := fun ω => (τ.form (hτ ω)).hDark) fun j k => ?_
  have e : ∀ ω, (τ.form (hτ ω)).hDark j k = if (τ.band (hi τ.a j)).1 then
      if (τ.band (hi τ.a k)).1 then bathMat (D ω) (τ.basis (D ω)) (hi τ.a j) (hi τ.a k) else 0
      else if (τ.band (hi τ.a k)).1 then 0 else
        -bathMat (D ω) (τ.basis (D ω)) (hi τ.a k) (hi τ.a j) := fun ω => rfl
  simp only [e]
  by_cases h1 : (τ.band (hi τ.a j)).1 <;> by_cases h2 : (τ.band (hi τ.a k)).1
  · simp only [h1, h2, ite_true]; exact (SC.mem (hb _ _)).le (by omega)
  · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false]; exact sc_zero.le (by omega)
  · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false]; exact sc_zero.le (by omega)
  · simp only [h1, h2, Bool.false_eq_true, ite_false]
    exact (SC.mem (hb _ _)).neg.le (by omega)

/-! ## The modes of the frame in the Krylov basis -/

variable {M N : ℕ} (P : Fin M → Fin m × Fin N) (ι : Fin M ↪ Fin L)
  (hP : ∀ ω, LinearIndependent ℂ ((D ω).kvec ∘ P)) (hMZ : M ≤ Z) (hNZ : N ≤ Z)
  (hPG : ∀ ω k, μ ≤ ‖(D ω).gsv P k‖ ^ 2)

include hLZ hMZ hNZ in
lemma sc_kvec (hS : modelIn D A B ⊆ S) : SC Z μ S (kvIn D P) 6 := by
  have hL : Fintype.card (Fin L) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  have hMc : Fintype.card (Fin M) ≤ Z ^ 1 := by simpa using hMZ
  refine (SC.range (S := S) (c := 4) (e := 2) (f := fun (x : Fin M × Fin L) ω =>
    (D ω).kvec (P x.1) x.2) (by rw [Fintype.card_prod]; exact mul_size hMc hL (by norm_num))
      fun x => ?_).sub subset_rfl ?_
  · have e : (fun ω => (D ω).kvec (P x.1) x.2) =
        fun ω => ((D ω).ε x.2 : ℂ) ^ ((P x.1).2 : ℕ) * (D ω).V (P x.1).1 x.2 := by
      funext ω; rw [kvec_apply]
    rw [e]
    exact sc_pow_mul (e := 1) (hS (eps_mem D A B _)) (hS (V_mem D A B _ _))
      (by rw [pow_one]; exact (P x.1).2.2.le.trans hNZ)
  · rintro _ ⟨k, p, rfl⟩
    exact ⟨(k, p), rfl⟩

include hLZ hMZ hNZ hPG in
/-- **Size of the Gram–Schmidt vectors of the pivots** of the frame. -/
lemma sc_rotation (hS : modelIn D A B ⊆ S) : SC Z μ S (gsIn D P M) 49 := by
  refine ((sc_kvec D A B hLZ P hMZ hNZ hS).bind fun S₁ s1 g1 =>
    sc_gramSchmidt (e := 1) (f := fun ω => (D ω).kvec ∘ P) (by rw [pow_one]; omega)
      (by rwa [pow_one]) hPG fun k p => g1 ⟨k, p, rfl⟩).le (by norm_num)

include hLZ hMZ hNZ hPG hμ1 in
/-- The frame vectors, their norms, and the normalized vectors. -/
lemma sc_frame (hS : modelIn D A B ⊆ S) :
    SC Z μ S (nmSet fun ω k => (D ω).gsv P k) 56 :=
  ((sc_rotation D A B hLZ P hMZ hNZ hPG hS).bind fun S₁ s1 g1 =>
    sc_normed (e := 1) (w := fun ω k => (D ω).gsv P k) (by rw [pow_one]; omega) (by rwa [pow_one])
      hμ1 (fun k p => g1 ⟨k, k.2, .inr ⟨p, rfl⟩⟩) (fun k => g1 ⟨k, k.2, .inl rfl⟩) hPG).le
        (by norm_num)

include hLZ hMZ hNZ hPG hμ1 in
/-- **Size of the frame in the Krylov basis.** -/
theorem sc_overlap (hS : modelIn D A B ⊆ S) (hB : baIn D τ ⊆ S) :
    SC Z μ S (ovIn D τ P ι hP) 80 := by
  have hL : Fintype.card (Fin L) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  have hMc : Fintype.card (Fin M) ≤ Z ^ 1 := by simpa using hMZ
  refine ((sc_frame D A B hLZ hμ1 P hMZ hNZ hPG hS).bind (c' := 12) fun S₂ s2 g2 => ?_).le
    (by norm_num)
  have := SC.range (S := S₂) (μ := μ) (c := 8) (e := 2)
    (f := fun (x : Fin L × Fin M) ω => ⟪τ.basis (D ω) x.1, (D ω).rot P ι (hP ω) (ι x.2)⟫_ℂ)
    (by rw [Fintype.card_prod]; exact mul_size hL hMc (by norm_num))
    fun x => sc_inner (e := 1) (by rw [pow_one]; omega) (x := fun ω => τ.basis (D ω) x.1)
      (y := fun ω => (D ω).rot P ι (hP ω) (ι x.2)) (fun p => s2 (hB ⟨x.1, p, rfl⟩)) fun p => by
        have e : (fun ω => (D ω).rot P ι (hP ω) (ι x.2) p) =
            fun ω => ((‖(D ω).gsv P x.2‖ : ℝ) : ℂ)⁻¹ * (D ω).gsv P x.2 p := by
          funext ω; rw [rot_apply]; rfl
        rw [e]; exact g2 (.inr ⟨x.2, p, rfl⟩)
  refine (this.union (SC.of_subset (T := {z | ∃ k, z = fun ω =>
    ((‖(D ω).gsv P k‖ : ℝ) : ℂ)}) (fun z hz => g2 (.inl hz)) 0)).mono subset_rfl
      (Set.union_subset_union_left _ ?_) (by norm_num)
  rintro _ ⟨j, k, rfl⟩
  exact ⟨(j, k), rfl⟩

include hP hLZ hMZ hNZ hPG hμ1 in
/-- **Size of all scales** `s_S` of the monomials of the frame. -/
theorem sc_scales (h4 : 4 ^ (m + M) ≤ Z) (hmM : 2 * (m + M) ≤ Z) (hS : modelIn D A B ⊆ S) :
    SC Z μ S {z | ∃ Q ∈ (frameSet (m := m) ι).powerset, z = fun ω => (D ω).scl P ι Q} 70 := by
  refine ((sc_frame D A B hLZ hμ1 P hMZ hNZ hPG hS).bind (c' := 5) fun S₂ s2 g2 => ?_).le
    (by norm_num)
  have hcard : (frameSet (m := m) ι).powerset.card ≤ Z ^ 1 := by
    rw [Finset.card_powerset, card_frameSet, pow_mul, pow_one]; exact h4
  have h := SC.biUnion (Z := Z) (S := S₂) (μ := μ) (e := 1) (c := 4) (frameSet (m := m) ι).powerset
    (T := fun Q => {fun ω => (D ω).scl P ι Q}) hcard fun Q hQ => by
      have hc := Finset.card_le_card (Finset.mem_powerset.mp hQ)
      rw [card_frameSet] at hc
      refine sc_prod (S := S₂) (e := 1) (c := 0) Q (f := fun i ω => (D ω).msc P ι i.1)
        (by rw [pow_one]; omega) fun i _ => ?_
      rcases hi : i.1 with α | j
      · exact sc_one
      · by_cases hj : ∃ k, ι k = j
        · obtain ⟨k, rfl⟩ := hj
          simp only [msc_emb]
          exact SC.mem (g2 (.inl ⟨k, rfl⟩))
        · have e : (fun ω => (D ω).msc P ι (.inr j)) = fun _ => (1 : ℂ) := by
            funext ω
            simp only [msc]
            rw [Function.extend_apply' _ _ _ hj]; rfl
          rw [e]; exact sc_one
  refine h.mono subset_rfl ?_ (by norm_num)
  rintro _ ⟨Q, hQ, rfl⟩
  exact Set.mem_biUnion hQ rfl

end Family

end ImpurityComplexity.Jiang
