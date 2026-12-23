import ImpurityComplexity.HybFunctional

/-!
# Shifting the kernel of the hybridization functional

**The shift identity** (`hyb_add`): `N_{K+δ}[X] = ∑ₐ (1/a!) ∫ ∏ δ(u_j) N_K[X ∏ d†d(u)]` for all
integrable kernels `K` and `δ`. The proof expands `∏ (K + δ)` over subsets of the pairs, relabels
each subset, and uses that pairs `d†d` commute under contour ordering (`ctr_perm_pairs`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Finset
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] (C : Contour) (μ : Measure ℝ)

/-! ### Relabelling pairs -/

lemma ofFn_perm_split {α : Type*} {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) (u : Fin a → α)
    (v : Fin b → α) : (List.ofFn (Sum.elim u v ∘ e.symm)).Perm (List.ofFn u ++ List.ofFn v) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Fin.univ_val_map, ← Fin.univ_val_map,
    ← Fin.univ_val_map, ← Multiset.map_map, Multiset.map_univ_val_equiv, ← univ_disjSum_univ,
    val_disjSum]
  simp [Multiset.disjSum]

/-- The relabelling `(u, v) ↦ p` with `p (e (inl i)) = u i` and `p (e (inr k)) = v k`. -/
def relabel {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) :
    (Fin a → ℝ × ℝ) × (Fin b → ℝ × ℝ) ≃ᵐ (Fin m → ℝ × ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ × ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) e)

lemma relabel_apply {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) (w) :
    relabel e w = Sum.elim w.1 w.2 ∘ e.symm := by
  ext j <;> simp [relabel, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast] <;>
    rcases e.symm j <;> simp [MeasurableEquiv.sumPiEquivProdPi]

variable [IsFiniteMeasure μ]

lemma relabel_preserving {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) :
    MeasurePreserving (relabel e) ((pm μ a).prod (pm μ b)) (pm μ m) :=
  (measurePreserving_piCongrLeft (fun _ => μ.prod μ) e).comp
    (measurePreserving_sumPiEquivProdPi_symm fun _ => μ.prod μ)

variable {H d : Matrix n n ℂ}

lemma ctr_relabel (hdd : d * d = 0) (X : List (Ins n)) {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m)
    (w : (Fin a → ℝ × ℝ) × (Fin b → ℝ × ℝ)) :
    ctr C H (X ++ pairs d (relabel e w)) = ctr C H (X ++ pairs d w.1 ++ pairs d w.2) := by
  rw [relabel_apply, pairs, ctr_perm_pairs C H hdd (ofFn_perm_split e w.1 w.2), List.flatMap_append,
    List.append_assoc]
  rfl

lemma prod_relabel {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) (k : Fin m → ℝ × ℝ → ℂ)
    (w : (Fin a → ℝ × ℝ) × (Fin b → ℝ × ℝ)) :
    ∏ j, k j (relabel e w j) = (∏ i, k (e (.inl i)) (w.1 i)) * ∏ l, k (e (.inr l)) (w.2 l) := by
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp [relabel_apply]

/-- The integrand over `a` pairs `u` and `b` pairs `v`. -/
def split2 (k₁ k₂ : ℝ × ℝ → ℂ) (X : List (Ins n)) (a b : ℕ)
    (w : (Fin a → ℝ × ℝ) × (Fin b → ℝ × ℝ)) : ℂ :=
  (∏ i, k₁ (w.1 i)) * (∏ l, k₂ (w.2 l)) * ctr C H (X ++ pairs d w.1 ++ pairs d w.2)

lemma split2_relabel (hdd : d * d = 0) (X : List (Ins n)) {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m)
    (k : Fin m → ℝ × ℝ → ℂ) (k₁ k₂ : ℝ × ℝ → ℂ) (h₁ : ∀ i, k (e (.inl i)) = k₁)
    (h₂ : ∀ l, k (e (.inr l)) = k₂) (w) :
    (∏ j, k j (relabel e w j)) * ctr C H (X ++ pairs d (relabel e w)) =
      split2 C (H := H) (d := d) k₁ k₂ X a b w := by
  rw [prod_relabel, ctr_relabel C hdd, split2]
  simp [h₁, h₂]

/-! ### Integrability -/

variable (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1) {X : List (Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)

lemma norm_op_le_of_mem (hd : ‖d‖ ≤ 1) (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) {m : ℕ}
    (p : Fin m → ℝ × ℝ) : ∀ x ∈ X ++ pairs d p, ‖x.op‖ ≤ 1 := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hX x hx
  · simp only [pairs, pblock, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨q, -, rfl | rfl⟩ := hx
    · rwa [Matrix.l2_opNorm_conjTranspose]
    · exact hd

include hH hd hX in
lemma integrable_prod_ctr {m : ℕ} {k : Fin m → ℝ × ℝ → ℂ} (hk : ∀ j, Integrable (k j) (μ.prod μ)) :
    Integrable (fun p => (∏ j, k j (p j)) * ctr C H (X ++ pairs d p)) (pm μ m) := by
  refine Integrable.mono'
    ((Integrable.fintype_prod (f := fun j q => ‖k j q‖) fun j => (hk j).norm).const_mul
      (heat H C.β).trace.re)
    (((Integrable.fintype_prod (f := k) hk).aestronglyMeasurable).mul
      (measurable_ctr_pairs C H d X m).aestronglyMeasurable) (Filter.Eventually.of_forall
        fun p => ?_)
  rw [norm_mul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_ctr_pairs_le C hH hd hX p)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

variable {K δ : ℝ × ℝ → ℂ}

include hH hd hX in
lemma integrable_split2 (hK : Integrable K (μ.prod μ)) (hδ : Integrable δ (μ.prod μ))
    (hdd : d * d = 0) (a b : ℕ) : Integrable (split2 C (H := H) (d := d) δ K X a b)
      ((pm μ a).prod (pm μ b)) := by
  set e := finSumFinEquiv (m := a) (n := b)
  set k : Fin (a + b) → ℝ × ℝ → ℂ := fun j => Sum.elim (fun _ => δ) (fun _ => K) (e.symm j)
  have hk : ∀ j, Integrable (k j) (μ.prod μ) := fun j => by
    simp only [k]; rcases e.symm j <;> simpa
  have h := ((relabel_preserving μ e).integrable_comp_emb (relabel e).measurableEmbedding).mpr
    (integrable_prod_ctr C μ hH hd hX hk)
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  exact split2_relabel C hdd X e k δ K (fun i => by simp [k]) (fun l => by simp [k]) w

lemma norm_split2_le (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1) (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) (a b : ℕ)
    (w : (Fin a → ℝ × ℝ) × (Fin b → ℝ × ℝ)) :
    ‖split2 C (H := H) (d := d) δ K X a b w‖ ≤
      (heat H C.β).trace.re * ((∏ i, ‖δ (w.1 i)‖) * ∏ l, ‖K (w.2 l)‖) := by
  rw [split2, norm_mul, norm_mul, norm_prod, norm_prod, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  exact norm_ctr_le C hH _ (norm_op_le_of_mem hd (norm_op_le_of_mem hd hX w.1) w.2)

include hH hd hX in
lemma norm_integral_split2_le (hK : Integrable K (μ.prod μ)) (hδ : Integrable δ (μ.prod μ))
    (a b : ℕ) : ‖∫ w, split2 C (H := H) (d := d) δ K X a b w ∂(pm μ a).prod (pm μ b)‖ ≤
      (heat H C.β).trace.re * (knorm μ δ ^ a * knorm μ K ^ b) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable (fun w : (Fin a → ℝ × ℝ) × (Fin b → ℝ × ℝ) =>
      (∏ i, ‖δ (w.1 i)‖) * ∏ l, ‖K (w.2 l)‖) ((pm μ a).prod (pm μ b)) :=
    (integrable_prod_norm μ hδ a).mul_prod (integrable_prod_norm μ hK b)
  calc ∫ w, ‖split2 C (H := H) (d := d) δ K X a b w‖ ∂(pm μ a).prod (pm μ b)
      ≤ ∫ w, (heat H C.β).trace.re * ((∏ i, ‖δ (w.1 i)‖) * ∏ l, ‖K (w.2 l)‖)
          ∂(pm μ a).prod (pm μ b) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul _) (Filter.Eventually.of_forall fun w => norm_split2_le C hH hd hX a b w)
    _ = (heat H C.β).trace.re * (knorm μ δ ^ a * knorm μ K ^ b) := by
      rw [integral_const_mul, integral_prod_mul (f := fun u : Fin a → ℝ × ℝ => ∏ i, ‖δ (u i)‖)
        (g := fun v : Fin b → ℝ × ℝ => ∏ l, ‖K (v l)‖), integral_prod_norm, integral_prod_norm]

/-! ### Expanding the product over subsets -/

/-- Labels the pairs in `S` first. -/
def splitEquiv {m : ℕ} (S : Finset (Fin m)) : Fin S.card ⊕ Fin (m - S.card) ≃ Fin m :=
  (Equiv.sumCongr S.equivFin.symm (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])).symm).trans
    (Equiv.sumCompl (· ∈ S))

lemma splitEquiv_inl {m : ℕ} (S : Finset (Fin m)) (i : Fin S.card) : splitEquiv S (.inl i) ∈ S := by
  simp [splitEquiv]

lemma splitEquiv_inr {m : ℕ} (S : Finset (Fin m)) (l : Fin (m - S.card)) :
    splitEquiv S (.inr l) ∉ S := by
  simp only [splitEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.sumCompl_apply_inr]
  exact Subtype.prop (p := fun a => a ∉ S) _

lemma integral_subset (hdd : d * d = 0) {m : ℕ} (S : Finset (Fin m)) :
    ∫ p, (∏ j, (if j ∈ S then δ else K) (p j)) * ctr C H (X ++ pairs d p) ∂pm μ m =
      ∫ w, split2 C (H := H) (d := d) δ K X S.card (m - S.card) w
        ∂(pm μ S.card).prod (pm μ (m - S.card)) := by
  refine ((relabel_preserving μ (splitEquiv S)).integral_comp' _).symm.trans ?_
  congr 1
  ext w
  exact split2_relabel C hdd X (splitEquiv S) _ δ K (fun i => by simp [splitEquiv_inl])
    (fun l => by simp [splitEquiv_inr]) w

/-- The `(a, b)` term of the double series. -/
def F2 (H d : Matrix n n ℂ) (δ K : ℝ × ℝ → ℂ) (X : List (Ins n)) (ab : ℕ × ℕ) : ℂ :=
  (ab.1.factorial : ℂ)⁻¹ * (ab.2.factorial : ℂ)⁻¹ *
    ∫ w, split2 C (H := H) (d := d) δ K X ab.1 ab.2 w ∂(pm μ ab.1).prod (pm μ ab.2)

include hH hd hX in
lemma term_add (hK : Integrable K (μ.prod μ)) (hδ : Integrable δ (μ.prod μ)) (hdd : d * d = 0)
    (m : ℕ) : term C μ H d (K + δ) X m = ∑ ab ∈ antidiagonal m, F2 C μ H d δ K X ab := by
  have hexp : ∀ p : Fin m → ℝ × ℝ, (∏ j, (K + δ) (p j)) * ctr C H (X ++ pairs d p) =
      ∑ S ∈ (univ : Finset (Fin m)).powerset,
        (∏ j, (if j ∈ S then δ else K) (p j)) * ctr C H (X ++ pairs d p) := by
    intro p
    rw [← Finset.sum_mul]
    congr 1
    simp only [Pi.add_apply]
    rw [show (∏ j, (K (p j) + δ (p j))) = ∏ j, (δ (p j) + K (p j)) by simp only [add_comm],
      Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [show (∏ j, (if j ∈ S then δ else K) (p j)) = ∏ j, (if j ∈ S then δ (p j) else K (p j))
      from Finset.prod_congr rfl fun j _ => by split_ifs <;> rfl, Finset.prod_ite]
    congr 1
    · congr 1; ext j; simp
    · congr 1; ext j; simp
  have hint : ∀ S : Finset (Fin m), Integrable (fun p : Fin m → ℝ × ℝ =>
      (∏ j, (if j ∈ S then δ else K) (p j)) * ctr C H (X ++ pairs d p)) (pm μ m) :=
    fun S => integrable_prod_ctr C μ hH hd hX fun j => by split_ifs <;> assumption
  rw [term, integral_congr_ae (Filter.Eventually.of_forall hexp), integral_finsetSum _
    fun S _ => hint S]
  simp_rw [integral_subset C μ (X := X) (δ := δ) (K := K) hdd]
  rw [Finset.sum_powerset_apply_card
    (f := fun a => ∫ w, split2 C (H := H) (d := d) δ K X a (m - a) w ∂(pm μ a).prod (pm μ (m - a))),
    Finset.card_univ, Fintype.card_fin, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hf := Nat.choose_mul_factorial_mul_factorial ham
  rw [F2, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have h3 : ((m - a).factorial : ℂ) ≠ 0 := by exact_mod_cast (m - a).factorial_ne_zero
  have hf' : (m.choose a : ℂ) * a.factorial * (m - a).factorial = m.factorial := by
    exact_mod_cast hf
  field_simp
  rw [← hf']

/-! ### The shift identity -/

lemma hasSum_exp' (x : ℝ) : Summable fun m : ℕ => x ^ m / m.factorial :=
  (hasSum_exp x).summable

include hH hd hX in
lemma norm_F2_le (hK : Integrable K (μ.prod μ)) (hδ : Integrable δ (μ.prod μ)) (ab : ℕ × ℕ) :
    ‖F2 C μ H d δ K X ab‖ ≤ (heat H C.β).trace.re *
      ((knorm μ δ ^ ab.1 / ab.1.factorial) * (knorm μ K ^ ab.2 / ab.2.factorial)) := by
  rw [F2, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  have h := norm_integral_split2_le C μ hH hd hX hK hδ ab.1 ab.2
  calc (ab.1.factorial : ℝ)⁻¹ * (ab.2.factorial : ℝ)⁻¹ *
        ‖∫ w, split2 C (H := H) (d := d) δ K X ab.1 ab.2 w ∂(pm μ ab.1).prod (pm μ ab.2)‖
      ≤ (ab.1.factorial : ℝ)⁻¹ * (ab.2.factorial : ℝ)⁻¹ *
        ((heat H C.β).trace.re * (knorm μ δ ^ ab.1 * knorm μ K ^ ab.2)) := by gcongr
    _ = _ := by ring

lemma summable_bound (Z x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Summable fun ab : ℕ × ℕ => Z * ((x ^ ab.1 / ab.1.factorial) * (y ^ ab.2 / ab.2.factorial)) :=
  ((hasSum_exp' x).mul_of_nonneg (hasSum_exp' y) (fun _ => by positivity)
    (fun _ => by positivity)).mul_left Z

include hH hd hX in
lemma summable_F2 (hK : Integrable K (μ.prod μ)) (hδ : Integrable δ (μ.prod μ)) :
    Summable (F2 C μ H d δ K X) :=
  Summable.of_norm_bounded (summable_bound _ _ _ (knorm_nonneg μ δ) (knorm_nonneg μ K))
    (norm_F2_le C μ hH hd hX hK hδ)

lemma tsum_antidiagonal {F : ℕ × ℕ → ℂ} (hF : Summable F) :
    ∑' p, F p = ∑' m, ∑ p ∈ antidiagonal m, F p := by
  have hs : Summable fun c => F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd c) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).summable_iff.mpr hF
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
  refine (hs.tsum_sigma' (fun m => (hasSum_fintype _).summable)).trans ?_
  congr 1
  ext m
  rw [tsum_fintype]
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  exact Finset.sum_coe_sort _ _

include hH hd hX in
lemma tsum_F2 (hK : Integrable K (μ.prod μ)) (hδ : Integrable δ (μ.prod μ)) (hdd : d * d = 0)
    (a : ℕ) : ∑' b, F2 C μ H d δ K X (a, b) = (a.factorial : ℂ)⁻¹ *
      ∫ u, (∏ j, δ (u j)) * hyb C μ H d K (X ++ pairs d u) ∂pm μ a := by
  set G : ℕ → (Fin a → ℝ × ℝ) → ℂ := fun b u => (b.factorial : ℂ)⁻¹ *
    ∫ v, split2 C (H := H) (d := d) δ K X a b (u, v) ∂pm μ b
  have hG : ∀ b u, G b u = (∏ j, δ (u j)) * term C μ H d K (X ++ pairs d u) b := by
    intro b u
    simp only [G, split2, term]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1
    ext v
    ring
  have hGi : ∀ b, Integrable (G b) (pm μ a) := fun b =>
    ((integrable_split2 C μ hH hd hX hK hδ hdd a b).integral_prod_left).const_mul _
  have hF2 : ∀ b, F2 C μ H d δ K X (a, b) = (a.factorial : ℂ)⁻¹ * ∫ u, G b u ∂pm μ a := by
    intro b
    rw [F2, integral_prod _ (integrable_split2 C μ hH hd hX hK hδ hdd a b), mul_assoc,
      ← integral_const_mul]
  have hbound : ∀ b, ∫ u, ‖G b u‖ ∂pm μ a ≤
      (heat H C.β).trace.re * (knorm μ K ^ b / b.factorial) * knorm μ δ ^ a := by
    intro b
    rw [← integral_prod_norm μ δ a, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((integrable_prod_norm μ hδ a).const_mul _) (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [hG, norm_mul, norm_prod, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_term_le C μ hH hd hK (norm_op_le_of_mem hd hX u) b)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hsum : Summable fun b => ∫ u, ‖G b u‖ ∂pm μ a :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound
      (((hasSum_exp' _).mul_left _).mul_right _)
  simp_rw [hF2]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hGi hsum]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [hG]
  rw [tsum_mul_left]
  rfl

include hH hd hX in
/-- **The shift identity.** `N_{K+δ}[X] = ∑ₐ (1/a!) ∫ ∏ δ(u_j) N_K[X ∏ d†d(u)]`. -/
theorem hyb_add (hK : Integrable K (μ.prod μ)) (hδ : Integrable δ (μ.prod μ)) (hdd : d * d = 0) :
    hyb C μ H d (K + δ) X = ∑' a, (a.factorial : ℂ)⁻¹ *
      ∫ u, (∏ j, δ (u j)) * hyb C μ H d K (X ++ pairs d u) ∂pm μ a := by
  have hF := summable_F2 C μ hH hd hX hK hδ
  rw [hyb]
  simp_rw [term_add C μ hH hd hX hK hδ hdd]
  rw [← tsum_antidiagonal hF, hF.tsum_prod' hF.prod_factor]
  simp_rw [tsum_F2 C μ hH hd hX hK hδ hdd]

/-! ### Consequences -/

lemma pairs_zero (d : Matrix n n ℂ) (u : Fin 0 → ℝ × ℝ) : pairs d u = [] := rfl

lemma integral_pm_zero (f : (Fin 0 → ℝ × ℝ) → ℂ) : ∫ u, f u ∂pm μ 0 = f Fin.elim0 := by
  rw [pm, Measure.pi_of_empty (x := Fin.elim0), integral_dirac]

include hH hd hX in
/-- **Shifting a dominated kernel.** If `|N_K[X ∏ d†d(u)]| ≤ B` for all pairs `u`, then
    `|N_{K+δ}[X] - N_K[X]| ≤ B (e^{‖δ‖₁} - 1)`. -/
theorem norm_hyb_add_sub_le (hK : Integrable K (μ.prod μ)) (hδ : Integrable δ (μ.prod μ))
    (hdd : d * d = 0) {B : ℝ} (hB : ∀ (a : ℕ) (u : Fin a → ℝ × ℝ),
      ‖hyb C μ H d K (X ++ pairs d u)‖ ≤ B) :
    ‖hyb C μ H d (K + δ) X - hyb C μ H d K X‖ ≤ B * (Real.exp (knorm μ δ) - 1) := by
  set c : ℕ → ℂ := fun a => (a.factorial : ℂ)⁻¹ *
    ∫ u, (∏ j, δ (u j)) * hyb C μ H d K (X ++ pairs d u) ∂pm μ a
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 Fin.elim0)
  have hc : ∀ a, ‖c a‖ ≤ B * (knorm μ δ ^ a / a.factorial) := by
    intro a
    simp only [c]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h : ‖∫ u, (∏ j, δ (u j)) * hyb C μ H d K (X ++ pairs d u) ∂pm μ a‖ ≤
        B * knorm μ δ ^ a := by
      rw [← integral_prod_norm μ δ a, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((integrable_prod_norm μ hδ a).const_mul _)
        (Filter.Eventually.of_forall fun u => ?_)
      rw [norm_mul, norm_prod, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB a u) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    calc (a.factorial : ℝ)⁻¹ * ‖∫ u, (∏ j, δ (u j)) * hyb C μ H d K (X ++ pairs d u) ∂pm μ a‖
        ≤ (a.factorial : ℝ)⁻¹ * (B * knorm μ δ ^ a) := by gcongr
      _ = _ := by ring
  have hs : Summable c := Summable.of_norm_bounded ((hasSum_exp' _).mul_left B) hc
  have h0 : c 0 = hyb C μ H d K X := by
    simp only [c, integral_pm_zero, pairs_zero, Finset.univ_eq_empty, Finset.prod_empty,
      List.append_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  have hexp : HasSum (fun a => B * (knorm μ δ ^ (a + 1) / (a + 1).factorial))
      (B * (Real.exp (knorm μ δ) - 1)) := by
    refine HasSum.mul_left B ?_
    have := (hasSum_nat_add_iff' 1).mpr (hasSum_exp (knorm μ δ))
    simpa using this
  rw [hyb_add C μ hH hd hX hK hδ hdd, hs.tsum_eq_zero_add, h0, add_sub_cancel_left]
  exact tsum_of_norm_bounded hexp fun a => hc (a + 1)

include hH hd hX in
/-- **The functional is Lipschitz in the kernel.**
    `|N_{K'}[X] - N_K[X]| ≤ Tr e^{-βH} e^{‖K‖₁} (e^{‖K' - K‖₁} - 1)`. -/
theorem norm_hyb_sub_le {K' : ℝ × ℝ → ℂ} (hK : Integrable K (μ.prod μ))
    (hK' : Integrable K' (μ.prod μ)) (hdd : d * d = 0) :
    ‖hyb C μ H d K' X - hyb C μ H d K X‖ ≤
      (heat H C.β).trace.re * Real.exp (knorm μ K) * (Real.exp (knorm μ (K' - K)) - 1) := by
  have h := norm_hyb_add_sub_le C μ hH hd hX hK (hK'.sub hK) hdd (B := (heat H C.β).trace.re *
    Real.exp (knorm μ K)) fun a u => norm_hyb_le C μ hH hd hK (norm_op_le_of_mem hd hX u)
  rwa [add_sub_cancel] at h

include hH hd in
/-- **Stability of the normalized functional** around a kernel whose functional is dominated by
    its partition function `Z = N_K[∅] > 0`, such as a bath kernel: if `‖K' - K‖₁ ≤ 1/4` then
    `N_{K'}[∅] ≠ 0` and `|N_{K'}[X]/N_{K'}[∅] - N_K[X]/Z| ≤ 4 ‖K' - K‖₁`. -/
theorem hyb_stability {K' : ℝ × ℝ → ℂ} (hK : Integrable K (μ.prod μ))
    (hK' : Integrable K' (μ.prod μ)) (hdd : d * d = 0) (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) {Z : ℝ}
    (hZ : 0 < Z) (hZK : hyb C μ H d K [] = Z)
    (hdom : ∀ (a : ℕ) (u : Fin a → ℝ × ℝ),
      ‖hyb C μ H d K (X ++ pairs d u)‖ ≤ Z ∧ ‖hyb C μ H d K ([] ++ pairs d u)‖ ≤ Z)
    (hε : knorm μ (K' - K) ≤ 1 / 4) :
    hyb C μ H d K' [] ≠ 0 ∧
      ‖hyb C μ H d K' X / hyb C μ H d K' [] - hyb C μ H d K X / (Z : ℂ)‖ ≤
        4 * knorm μ (K' - K) := by
  have hK'' : K' = K + (K' - K) := by abel
  have hZn : ‖(Z : ℂ)‖ = Z := by simp [abs_of_pos hZ]
  have hN := norm_hyb_add_sub_le C μ hH hd hX hK (hK'.sub hK) hdd fun a u => (hdom a u).1
  have hD := norm_hyb_add_sub_le C μ hH hd (X := []) (by simp) hK (hK'.sub hK) hdd
    fun a u => (hdom a u).2
  rw [← hK''] at hN hD
  rw [hZK] at hD
  have hG : ‖hyb C μ H d K X / (Z : ℂ)‖ ≤ 1 := by
    rw [norm_div, hZn, div_le_one hZ]
    have h := (hdom 0 Fin.elim0).1
    rwa [pairs_zero, List.append_nil] at h
  have hN' : ‖hyb C μ H d K' X - hyb C μ H d K X‖ / Z ≤ Real.exp (knorm μ (K' - K)) - 1 := by
    rw [div_le_iff₀ hZ, mul_comm]; exact hN
  have hD' : ‖hyb C μ H d K' [] - (Z : ℂ)‖ / Z ≤ Real.exp (knorm μ (K' - K)) - 1 := by
    rw [div_le_iff₀ hZ, mul_comm]; exact hD
  exact ratio_stability hZ (knorm_nonneg μ _) hε hG hN' hD'

end

end ImpurityComplexity.Hyb
