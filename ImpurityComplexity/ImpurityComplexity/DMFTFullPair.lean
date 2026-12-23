import ImpurityComplexity.DMFTFullStable

/-!
# Functionals of a kernel over general pair insertions

Let `c` be a functional of insertion lists that is bounded by `B` on contractions, for example a
contour-ordered trace, possibly of a driven system, and let every label `y` of a finite measure
space carry a list of insertions `b y`, for example `d†_α(σ) d_α'(σ')` for `y = (σ, α, σ', α')`.
Then `phyb c ν b K X = ∑ₙ (1/n!) ∫ ∏ K(y_j) c(X ∏ b(y_j))` is the functional of a kernel `K` on
labels. The bounds of `HybFunctional` and the shift identity of `HybShift` hold for it with the same
proofs: `norm_phyb_le`, `phyb_add`, `norm_phyb_add_sub_le`, `norm_phyb_sub_le`, and with the first
order in the shift separated, `norm_phyb_add_first`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Finset
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {Y : Type*} [MeasurableSpace Y]

/-- `m` labels. -/
abbrev pnu (ν : Measure Y) (m : ℕ) : Measure (Fin m → Y) := Measure.pi fun _ => ν

/-- The insertions of `m` labels. -/
def bl (b : Y → List (Ins n)) {m : ℕ} (p : Fin m → Y) : List (Ins n) := (List.ofFn p).flatMap b

/-- The norm `∫ |K|`. -/
def knr (ν : Measure Y) (K : Y → ℂ) : ℝ := ∫ y, ‖K y‖ ∂ν

/-- The `m`-th term. -/
def pterm (c : List (Ins n) → ℂ) (ν : Measure Y) (b : Y → List (Ins n)) (K : Y → ℂ)
    (X : List (Ins n)) (m : ℕ) : ℂ :=
  (m.factorial : ℂ)⁻¹ * ∫ p, (∏ j, K (p j)) * c (X ++ bl b p) ∂pnu ν m

/-- **The functional of a kernel on labels.** -/
def phyb (c : List (Ins n) → ℂ) (ν : Measure Y) (b : Y → List (Ins n)) (K : Y → ℂ)
    (X : List (Ins n)) : ℂ := ∑' m, pterm c ν b K X m

/-- What is needed of the functional `c` and the insertions `b`: a bound on contractions,
    contractions as insertions, symmetry under permutations of the labels, and measurability. -/
structure Base (c : List (Ins n) → ℂ) (b : Y → List (Ins n)) (ν : Measure Y) (B : ℝ) : Prop where
  bound : ∀ L : List (Ins n), (∀ x ∈ L, ‖x.op‖ ≤ 1) → ‖c L‖ ≤ B
  norm : ∀ y, ∀ x ∈ b y, ‖x.op‖ ≤ 1
  perm : ∀ {L L' : List Y}, L.Perm L' → ∀ X : List (Ins n), (∀ x ∈ X, ‖x.op‖ ≤ 1) →
    c (X ++ L.flatMap b) = c (X ++ L'.flatMap b)
  meas : ∀ (X : List (Ins n)) (m : ℕ), (∀ x ∈ X, ‖x.op‖ ≤ 1) →
    AEStronglyMeasurable (fun p : Fin m → Y => c (X ++ bl b p)) (pnu ν m)

variable {c : List (Ins n) → ℂ} {ν : Measure Y} {b : Y → List (Ins n)} {B : ℝ}

lemma knr_nonneg (K : Y → ℂ) : 0 ≤ knr ν K := integral_nonneg fun _ => norm_nonneg _

lemma Base.B_nonneg (h : Base c b ν B) : 0 ≤ B := (norm_nonneg _).trans (h.bound [] (by simp))

lemma Base.mem (h : Base c b ν B) {X : List (Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) {m : ℕ}
    (p : Fin m → Y) : ∀ x ∈ X ++ bl b p, ‖x.op‖ ≤ 1 := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hX x hx
  · simp only [bl, List.mem_flatMap] at hx
    obtain ⟨y, -, hy⟩ := hx
    exact h.norm y x hy

lemma Base.le (h : Base c b ν B) {X : List (Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) {m : ℕ}
    (p : Fin m → Y) : ‖c (X ++ bl b p)‖ ≤ B := h.bound _ (h.mem hX p)

variable [IsFiniteMeasure ν]

lemma integral_prod_knr (K : Y → ℂ) (m : ℕ) : ∫ p, ∏ j, ‖K (p j)‖ ∂pnu ν m = knr ν K ^ m := by
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ q => ‖K q‖), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rfl

lemma integrable_prod_nrm {K : Y → ℂ} (hK : Integrable K ν) (m : ℕ) :
    Integrable (fun p => ∏ j, ‖K (p j)‖) (pnu ν m) :=
  Integrable.fintype_prod (f := fun _ q => ‖K q‖) fun _ => hK.norm

section
variable (h : Base c b ν B) {X : List (Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) {K δ : Y → ℂ}
include h hX

lemma norm_pterm_le (hK : Integrable K ν) (m : ℕ) :
    ‖pterm c ν b K X m‖ ≤ B * (knr ν K ^ m / m.factorial) := by
  rw [pterm, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∫ p, (∏ j, K (p j)) * c (X ++ bl b p) ∂pnu ν m‖ ≤ B * knr ν K ^ m := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_prod_knr, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((integrable_prod_nrm hK m).const_mul _) (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [norm_mul, norm_prod, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.le hX p) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc (m.factorial : ℝ)⁻¹ * ‖∫ p, (∏ j, K (p j)) * c (X ++ bl b p) ∂pnu ν m‖
      ≤ (m.factorial : ℝ)⁻¹ * (B * knr ν K ^ m) := by gcongr
    _ = _ := by ring

lemma summable_pterm (hK : Integrable K ν) : Summable (pterm c ν b K X) :=
  Summable.of_norm_bounded ((hasSum_exp (knr ν K)).summable.mul_left _) (norm_pterm_le h hX hK)

/-- **The functional is entire**: `|N_K[X]| ≤ B e^{‖K‖₁}`. -/
theorem norm_phyb_le (hK : Integrable K ν) : ‖phyb c ν b K X‖ ≤ B * Real.exp (knr ν K) :=
  tsum_of_norm_bounded ((hasSum_exp (knr ν K)).mul_left _) (norm_pterm_le h hX hK)

end

/-! ### Relabelling -/

/-- The relabelling `(u, v) ↦ p` with `p (e (inl i)) = u i` and `p (e (inr k)) = v k`. -/
def relab {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) : (Fin a → Y) × (Fin b → Y) ≃ᵐ (Fin m → Y) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ => Y).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Y) e)

lemma relab_apply {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) (w : (Fin a → Y) × (Fin b → Y)) :
    relab e w = Sum.elim w.1 w.2 ∘ e.symm := by
  ext j
  simp [relab, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rcases e.symm j <;> simp [MeasurableEquiv.sumPiEquivProdPi]

lemma relab_preserving {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) :
    MeasurePreserving (relab e) ((pnu ν a).prod (pnu ν b)) (pnu ν m) :=
  (measurePreserving_piCongrLeft (fun _ => ν) e).comp
    (measurePreserving_sumPiEquivProdPi_symm fun _ => ν)

lemma prod_relab {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) (k : Fin m → Y → ℂ)
    (w : (Fin a → Y) × (Fin b → Y)) :
    ∏ j, k j (relab e w j) = (∏ i, k (e (.inl i)) (w.1 i)) * ∏ l, k (e (.inr l)) (w.2 l) := by
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp [relab_apply]

/-- The integrand over `a` labels `u` and `r` labels `v`. -/
def psplit (c : List (Ins n) → ℂ) (b : Y → List (Ins n)) (k₁ k₂ : Y → ℂ) (X : List (Ins n))
    (a r : ℕ) (w : (Fin a → Y) × (Fin r → Y)) : ℂ :=
  (∏ i, k₁ (w.1 i)) * (∏ l, k₂ (w.2 l)) * c (X ++ bl b w.1 ++ bl b w.2)

/-- The `(a, r)` term of the double series. -/
def PF2 (c : List (Ins n) → ℂ) (ν : Measure Y) (b : Y → List (Ins n)) (δ K : Y → ℂ)
    (X : List (Ins n)) (ab : ℕ × ℕ) : ℂ :=
  (ab.1.factorial : ℂ)⁻¹ * (ab.2.factorial : ℂ)⁻¹ *
    ∫ w, psplit c b δ K X ab.1 ab.2 w ∂(pnu ν ab.1).prod (pnu ν ab.2)

section
variable (h : Base c b ν B) {X : List (Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) {K δ : Y → ℂ}
include h hX

lemma psplit_relab {a r m : ℕ} (e : Fin a ⊕ Fin r ≃ Fin m) (k : Fin m → Y → ℂ) (k₁ k₂ : Y → ℂ)
    (h₁ : ∀ i, k (e (.inl i)) = k₁) (h₂ : ∀ l, k (e (.inr l)) = k₂)
    (w : (Fin a → Y) × (Fin r → Y)) :
    (∏ j, k j (relab e w j)) * c (X ++ bl b (relab e w)) = psplit c b k₁ k₂ X a r w := by
  have hc : c (X ++ bl b (relab e w)) = c (X ++ bl b w.1 ++ bl b w.2) := by
    rw [relab_apply, bl, h.perm (ofFn_perm_split e w.1 w.2) X hX, List.flatMap_append,
      List.append_assoc]
    rfl
  rw [prod_relab, hc, psplit]
  simp [h₁, h₂]

lemma integrable_prod_c {m : ℕ} {k : Fin m → Y → ℂ} (hk : ∀ j, Integrable (k j) ν) :
    Integrable (fun p => (∏ j, k j (p j)) * c (X ++ bl b p)) (pnu ν m) := by
  refine Integrable.mono'
    ((Integrable.fintype_prod (f := fun j q => ‖k j q‖) fun j => (hk j).norm).const_mul B)
    (((Integrable.fintype_prod (f := k) hk).aestronglyMeasurable).mul (h.meas X m hX))
    (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.le hX p) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

lemma integrable_psplit (hK : Integrable K ν) (hδ : Integrable δ ν) (a r : ℕ) :
    Integrable (psplit c b δ K X a r) ((pnu ν a).prod (pnu ν r)) := by
  set e := finSumFinEquiv (m := a) (n := r)
  set k : Fin (a + r) → Y → ℂ := fun j => Sum.elim (fun _ => δ) (fun _ => K) (e.symm j)
  have hk : ∀ j, Integrable (k j) ν := fun j => by
    simp only [k]; rcases e.symm j <;> simpa
  have h1 := ((relab_preserving (ν := ν) e).integrable_comp_emb (relab e).measurableEmbedding).mpr
    (integrable_prod_c h hX hk)
  refine h1.congr (Filter.Eventually.of_forall fun w => ?_)
  exact psplit_relab h hX e k δ K (fun i => by simp [k]) (fun l => by simp [k]) w

lemma norm_psplit_le (a r : ℕ) (w : (Fin a → Y) × (Fin r → Y)) :
    ‖psplit c b δ K X a r w‖ ≤ B * ((∏ i, ‖δ (w.1 i)‖) * ∏ l, ‖K (w.2 l)‖) := by
  rw [psplit, norm_mul, norm_mul, norm_prod, norm_prod, mul_comm]
  refine mul_le_mul_of_nonneg_right (h.le (h.mem hX w.1) w.2)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))

lemma norm_integral_psplit_le (hK : Integrable K ν) (hδ : Integrable δ ν) (a r : ℕ) :
    ‖∫ w, psplit c b δ K X a r w ∂(pnu ν a).prod (pnu ν r)‖ ≤
      B * (knr ν δ ^ a * knr ν K ^ r) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable (fun w : (Fin a → Y) × (Fin r → Y) =>
      (∏ i, ‖δ (w.1 i)‖) * ∏ l, ‖K (w.2 l)‖) ((pnu ν a).prod (pnu ν r)) :=
    (integrable_prod_nrm hδ a).mul_prod (integrable_prod_nrm hK r)
  calc ∫ w, ‖psplit c b δ K X a r w‖ ∂(pnu ν a).prod (pnu ν r)
      ≤ ∫ w, B * ((∏ i, ‖δ (w.1 i)‖) * ∏ l, ‖K (w.2 l)‖) ∂(pnu ν a).prod (pnu ν r) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul _) (Filter.Eventually.of_forall fun w => norm_psplit_le h hX a r w)
    _ = B * (knr ν δ ^ a * knr ν K ^ r) := by
      rw [integral_const_mul, integral_prod_mul (f := fun u : Fin a → Y => ∏ i, ‖δ (u i)‖)
        (g := fun v : Fin r → Y => ∏ l, ‖K (v l)‖), integral_prod_knr, integral_prod_knr]

lemma integral_psubset {m : ℕ} (S : Finset (Fin m)) :
    ∫ p, (∏ j, (if j ∈ S then δ else K) (p j)) * c (X ++ bl b p) ∂pnu ν m =
      ∫ w, psplit c b δ K X S.card (m - S.card) w ∂(pnu ν S.card).prod (pnu ν (m - S.card)) := by
  refine ((relab_preserving (ν := ν) (splitEquiv S)).integral_comp' _).symm.trans ?_
  congr 1
  ext w
  exact psplit_relab h hX (splitEquiv S) _ δ K (fun i => by simp [splitEquiv_inl])
    (fun l => by simp [splitEquiv_inr]) w

lemma pterm_add (hK : Integrable K ν) (hδ : Integrable δ ν) (m : ℕ) :
    pterm c ν b (K + δ) X m = ∑ ab ∈ antidiagonal m, PF2 c ν b δ K X ab := by
  have hexp : ∀ p : Fin m → Y, (∏ j, (K + δ) (p j)) * c (X ++ bl b p) =
      ∑ S ∈ (univ : Finset (Fin m)).powerset,
        (∏ j, (if j ∈ S then δ else K) (p j)) * c (X ++ bl b p) := by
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
  have hint : ∀ S : Finset (Fin m), Integrable (fun p : Fin m → Y =>
      (∏ j, (if j ∈ S then δ else K) (p j)) * c (X ++ bl b p)) (pnu ν m) :=
    fun S => integrable_prod_c h hX fun j => by split_ifs <;> assumption
  rw [pterm, integral_congr_ae (Filter.Eventually.of_forall hexp), integral_finsetSum _
    fun S _ => hint S]
  simp_rw [integral_psubset h hX (δ := δ) (K := K)]
  rw [Finset.sum_powerset_apply_card
    (f := fun a => ∫ w, psplit c b δ K X a (m - a) w ∂(pnu ν a).prod (pnu ν (m - a))),
    Finset.card_univ, Fintype.card_fin, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hf := Nat.choose_mul_factorial_mul_factorial ham
  rw [PF2, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have h3 : ((m - a).factorial : ℂ) ≠ 0 := by exact_mod_cast (m - a).factorial_ne_zero
  have hf' : (m.choose a : ℂ) * a.factorial * (m - a).factorial = m.factorial := by
    exact_mod_cast hf
  field_simp
  rw [← hf']

lemma norm_PF2_le (hK : Integrable K ν) (hδ : Integrable δ ν) (ab : ℕ × ℕ) :
    ‖PF2 c ν b δ K X ab‖ ≤ B *
      ((knr ν δ ^ ab.1 / ab.1.factorial) * (knr ν K ^ ab.2 / ab.2.factorial)) := by
  rw [PF2, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  have h1 := norm_integral_psplit_le h hX hK hδ ab.1 ab.2
  calc (ab.1.factorial : ℝ)⁻¹ * (ab.2.factorial : ℝ)⁻¹ *
        ‖∫ w, psplit c b δ K X ab.1 ab.2 w ∂(pnu ν ab.1).prod (pnu ν ab.2)‖
      ≤ (ab.1.factorial : ℝ)⁻¹ * (ab.2.factorial : ℝ)⁻¹ *
        (B * (knr ν δ ^ ab.1 * knr ν K ^ ab.2)) := by gcongr
    _ = _ := by ring

lemma summable_PF2 (hK : Integrable K ν) (hδ : Integrable δ ν) : Summable (PF2 c ν b δ K X) :=
  Summable.of_norm_bounded (summable_bound _ _ _ (knr_nonneg δ) (knr_nonneg K))
    (norm_PF2_le h hX hK hδ)

lemma tsum_PF2 (hK : Integrable K ν) (hδ : Integrable δ ν) (a : ℕ) :
    ∑' r, PF2 c ν b δ K X (a, r) = (a.factorial : ℂ)⁻¹ *
      ∫ u, (∏ j, δ (u j)) * phyb c ν b K (X ++ bl b u) ∂pnu ν a := by
  set G : ℕ → (Fin a → Y) → ℂ := fun r u => (r.factorial : ℂ)⁻¹ *
    ∫ v, psplit c b δ K X a r (u, v) ∂pnu ν r
  have hG : ∀ r u, G r u = (∏ j, δ (u j)) * pterm c ν b K (X ++ bl b u) r := by
    intro r u
    simp only [G, psplit, pterm]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1
    ext v
    ring
  have hGi : ∀ r, Integrable (G r) (pnu ν a) := fun r =>
    ((integrable_psplit h hX hK hδ a r).integral_prod_left).const_mul _
  have hF2 : ∀ r, PF2 c ν b δ K X (a, r) = (a.factorial : ℂ)⁻¹ * ∫ u, G r u ∂pnu ν a := by
    intro r
    rw [PF2, integral_prod _ (integrable_psplit h hX hK hδ a r), mul_assoc, ← integral_const_mul]
  have hbound : ∀ r, ∫ u, ‖G r u‖ ∂pnu ν a ≤
      B * (knr ν K ^ r / r.factorial) * knr ν δ ^ a := by
    intro r
    rw [← integral_prod_knr δ a, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((integrable_prod_nrm hδ a).const_mul _) (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [hG, norm_mul, norm_prod, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_pterm_le h (h.mem hX u) hK r)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hsum : Summable fun r => ∫ u, ‖G r u‖ ∂pnu ν a :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound
      (((hasSum_exp' _).mul_left _).mul_right _)
  simp_rw [hF2]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hGi hsum]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [hG]
  rw [tsum_mul_left]
  rfl

/-- **The shift identity.** `N_{K+δ}[X] = ∑ₐ (1/a!) ∫ ∏ δ(u_j) N_K[X ∏ b(u_j)]`. -/
theorem phyb_add (hK : Integrable K ν) (hδ : Integrable δ ν) :
    phyb c ν b (K + δ) X = ∑' a, (a.factorial : ℂ)⁻¹ *
      ∫ u, (∏ j, δ (u j)) * phyb c ν b K (X ++ bl b u) ∂pnu ν a := by
  have hF := summable_PF2 h hX hK hδ
  rw [phyb]
  simp_rw [pterm_add h hX hK hδ]
  rw [← tsum_antidiagonal hF, hF.tsum_prod' hF.prod_factor]
  simp_rw [tsum_PF2 h hX hK hδ]

/-! ### Consequences -/

/-- The terms of the shift identity, dominated. -/
lemma norm_shift_term_le (hδ : Integrable δ ν) {B' : ℝ} (a : ℕ)
    (hB : ∀ᵐ u ∂pnu ν a, ‖phyb c ν b K (X ++ bl b u)‖ ≤ B') :
    ‖(a.factorial : ℂ)⁻¹ * ∫ u, (∏ j, δ (u j)) * phyb c ν b K (X ++ bl b u) ∂pnu ν a‖ ≤
      B' * (knr ν δ ^ a / a.factorial) := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∫ u, (∏ j, δ (u j)) * phyb c ν b K (X ++ bl b u) ∂pnu ν a‖ ≤
      B' * knr ν δ ^ a := by
    rw [← integral_prod_knr δ a, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_prod_nrm hδ a).const_mul _) ?_
    filter_upwards [hB] with u hu
    rw [norm_mul, norm_prod, mul_comm]
    exact mul_le_mul_of_nonneg_right hu (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc (a.factorial : ℝ)⁻¹ * ‖∫ u, (∏ j, δ (u j)) * phyb c ν b K (X ++ bl b u) ∂pnu ν a‖
      ≤ (a.factorial : ℝ)⁻¹ * (B' * knr ν δ ^ a) := by gcongr
    _ = _ := by ring

omit h hX [IsFiniteMeasure ν] in
lemma bl_zero (u : Fin 0 → Y) : bl b u = [] := rfl

omit h hX [IsFiniteMeasure ν] in
lemma integral_pnu_zero (f : (Fin 0 → Y) → ℂ) : ∫ u, f u ∂pnu ν 0 = f Fin.elim0 := by
  rw [pnu, Measure.pi_of_empty (x := Fin.elim0), integral_dirac]

/-- **Shifting a dominated kernel.** If `|N_K[X ∏ b(u)]| ≤ B'` for almost all labels `u`, then
    `|N_{K+δ}[X] - N_K[X]| ≤ B' (e^{‖δ‖₁} - 1)`. -/
theorem norm_phyb_add_sub_le (hK : Integrable K ν) (hδ : Integrable δ ν) {B' : ℝ}
    (hB : ∀ a : ℕ, ∀ᵐ u ∂pnu ν a, ‖phyb c ν b K (X ++ bl b u)‖ ≤ B') :
    ‖phyb c ν b (K + δ) X - phyb c ν b K X‖ ≤ B' * (Real.exp (knr ν δ) - 1) := by
  set s : ℕ → ℂ := fun a => (a.factorial : ℂ)⁻¹ *
    ∫ u, (∏ j, δ (u j)) * phyb c ν b K (X ++ bl b u) ∂pnu ν a
  have hc : ∀ a, ‖s a‖ ≤ B' * (knr ν δ ^ a / a.factorial) := fun a =>
    norm_shift_term_le h hX hδ a (hB a)
  have hs : Summable s := Summable.of_norm_bounded ((hasSum_exp' _).mul_left B') hc
  have h0 : s 0 = phyb c ν b K X := by
    simp only [s, integral_pnu_zero, bl_zero, Finset.univ_eq_empty, Finset.prod_empty,
      List.append_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  have hexp : HasSum (fun a => B' * (knr ν δ ^ (a + 1) / (a + 1).factorial))
      (B' * (Real.exp (knr ν δ) - 1)) := by
    refine HasSum.mul_left B' ?_
    have := (hasSum_nat_add_iff' 1).mpr (hasSum_exp (knr ν δ))
    simpa using this
  rw [phyb_add h hX hK hδ, hs.tsum_eq_zero_add, h0, add_sub_cancel_left]
  exact tsum_of_norm_bounded hexp fun a => hc (a + 1)

/-- **The first order of a shift.** `N_{K+δ}[X] = N_K[X] + ∫ δ(y) N_K[X b(y)] + O(‖δ‖₁²)`. -/
theorem norm_phyb_add_first (hK : Integrable K ν) (hδ : Integrable δ ν) :
    ‖phyb c ν b (K + δ) X - phyb c ν b K X - ∫ y, δ y * phyb c ν b K (X ++ b y) ∂ν‖ ≤
      B * Real.exp (knr ν K) * (Real.exp (knr ν δ) - 1 - knr ν δ) := by
  set B' := B * Real.exp (knr ν K)
  set s : ℕ → ℂ := fun a => (a.factorial : ℂ)⁻¹ *
    ∫ u, (∏ j, δ (u j)) * phyb c ν b K (X ++ bl b u) ∂pnu ν a
  have hc : ∀ a, ‖s a‖ ≤ B' * (knr ν δ ^ a / a.factorial) := fun a =>
    norm_shift_term_le h hX hδ a
      (Filter.Eventually.of_forall fun u => norm_phyb_le h (h.mem hX u) hK)
  have hs : Summable s := Summable.of_norm_bounded ((hasSum_exp' _).mul_left B') hc
  have h0 : s 0 = phyb c ν b K X := by
    simp only [s, integral_pnu_zero, bl_zero, Finset.univ_eq_empty, Finset.prod_empty,
      List.append_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  have h1 : s 1 = ∫ y, δ y * phyb c ν b K (X ++ b y) ∂ν := by
    simp only [s, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    have hmp := measurePreserving_funUnique ν (Fin 1)
    rw [← hmp.integral_comp' (fun y => δ y * phyb c ν b K (X ++ b y))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp [bl, MeasurableEquiv.funUnique]
  have hexp : HasSum (fun a => B' * (knr ν δ ^ (a + 2) / (a + 2).factorial))
      (B' * (Real.exp (knr ν δ) - 1 - knr ν δ)) := by
    refine HasSum.mul_left B' ?_
    have := (hasSum_nat_add_iff' 2).mpr (hasSum_exp (knr ν δ))
    simpa [Finset.sum_range_succ, sub_sub] using this
  rw [phyb_add h hX hK hδ, hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add,
    h0, h1]
  have he : phyb c ν b K X + (∫ y, δ y * phyb c ν b K (X ++ b y) ∂ν + ∑' a, s (a + 1 + 1)) -
      phyb c ν b K X - ∫ y, δ y * phyb c ν b K (X ++ b y) ∂ν = ∑' a, s (a + 2) := by ring_nf
  rw [he]
  exact tsum_of_norm_bounded hexp fun a => hc (a + 2)

/-- **The functional is Lipschitz in the kernel.** -/
theorem norm_phyb_sub_le {K' : Y → ℂ} (hK : Integrable K ν) (hK' : Integrable K' ν) :
    ‖phyb c ν b K' X - phyb c ν b K X‖ ≤
      B * Real.exp (knr ν K) * (Real.exp (knr ν (K' - K)) - 1) := by
  have h1 := norm_phyb_add_sub_le h hX hK (hK'.sub hK) (B' := B * Real.exp (knr ν K))
    fun a => Filter.Eventually.of_forall fun u => norm_phyb_le h (h.mem hX u) hK
  rwa [add_sub_cancel] at h1

end

/-- At `K = 0` only the insertions `X` remain. -/
lemma phyb_zero (X : List (Ins n)) : phyb c ν b 0 X = c X := by
  rw [phyb, tsum_eq_single 0]
  · rw [pterm, integral_pnu_zero]; simp [bl_zero]
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [pterm]

lemma phyb_congr {K K' : Y → ℂ} (hK : K =ᵐ[ν] K') (X : List (Ins n)) :
    phyb c ν b K X = phyb c ν b K' X := by
  rw [phyb, phyb]; congr 1; ext m
  simp only [pterm]; congr 1
  have hae : ∀ᵐ p ∂pnu ν m, ∀ j : Fin m, K (p j) = K' (p j) := ae_all_iff.mpr fun j =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => ν) j).ae hK
  refine integral_congr_ae ?_
  filter_upwards [hae] with p hp
  congr 1
  exact Finset.prod_congr rfl fun j _ => hp j

end

end ImpurityComplexity.Hyb
