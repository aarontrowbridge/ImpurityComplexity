import ImpurityComplexity.QuenchSector
import ImpurityComplexity.CutoffChoice

/-!
# Size of the sector and of the generator on it

`card_sec_le`: the sector has at most `d² K² (M + 1)^(2K)` configurations for an impurity of dimension
`d`, counters below `K` and `M` auxiliary modes of each type. `norm_secGen_le`: the generator is
bounded by a polynomial in the parameters of the model.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Thermofield Exchange ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {i : Type*} [Fintype i] [DecidableEq i] {n K : ℕ} {P : Matrix i i ℂ}
variable {J : Type*} [Fintype J] [LinearOrder J] {R : ℤ → Prop} [DecidablePred R]

/-! ## Dimension -/

/-- The number of sets with fewer than `K` elements. -/
lemma card_few_sets_le (J : Type*) [Fintype J] [DecidableEq J] (K : ℕ) :
    Fintype.card {S : Finset J // S.card < K} ≤ (Fintype.card J + 1) ^ K := by
  rw [Fintype.card_subtype]
  rcases K with _ | k
  · simp
  · have h : (Finset.univ.filter fun S : Finset J => S.card < k + 1) =
        (Finset.range (k + 1)).biUnion fun j => Finset.powersetCard j Finset.univ := by
      ext S; simp [Finset.mem_powersetCard]
    rw [h]
    refine Finset.card_biUnion_le.trans ?_
    simp only [Finset.card_powersetCard, Finset.card_univ]
    exact (card_small_subsets_le _ k).trans (Nat.pow_le_pow_right (by omega) (by omega))

lemma lf_rt_inj {S T : Finset (Lex (J ⊕ J))} (h1 : lf S = lf T) (h2 : rt S = rt T) : S = T := by
  ext m
  rcases hm : ofLex m with j | j
  · have := congrArg (j ∈ ·) h1
    obtain rfl : m = toLex (.inl j) := by rw [← hm]; rfl
    simpa [lf] using this
  · have := congrArg (j ∈ ·) h2
    obtain rfl : m = toLex (.inr j) := by rw [← hm]; rfl
    simpa [rt] using this

/-- **Dimension of the sector.** -/
theorem card_sec_le (R : ℤ → Prop) [DecidablePred R] (i J : Type*) [Fintype i] [Fintype J]
    [LinearOrder J] (K : ℕ) : Fintype.card (Sec R i J K) ≤
      Fintype.card i ^ 2 * K ^ 2 * (Fintype.card J + 1) ^ (2 * K) := by
  let φ : Sec R i J K → ((i × i) × (Fin K × Fin K)) ×
      ({S : Finset J // S.card < K} × {S : Finset J // S.card < K}) := fun a =>
    (((a.1.1.1.1, a.1.1.2.1), (a.1.1.1.2, a.1.1.2.2)),
      (⟨lf a.1.2, a.2.1.trans_lt a.1.1.1.2.isLt⟩, ⟨rt a.1.2, a.2.2.1.trans_lt a.1.1.2.2.isLt⟩))
  have hφ : Function.Injective φ := by
    rintro ⟨⟨⟨⟨x, k⟩, ⟨y, k'⟩⟩, S⟩, hS⟩ ⟨⟨⟨⟨x', l⟩, ⟨y', l'⟩⟩, T⟩, hT⟩ h
    simp only [φ, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, h1, h2⟩ := h
    obtain rfl := lf_rt_inj h1 h2
    rfl
  refine (Fintype.card_le_of_injective φ hφ).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc _ = Fintype.card i ^ 2 * K ^ 2 * (Fintype.card {S : Finset J // S.card < K}) ^ 2 := by ring
    _ ≤ Fintype.card i ^ 2 * K ^ 2 * ((Fintype.card J + 1) ^ K) ^ 2 := by
      gcongr; exact card_few_sets_le J K
    _ = _ := by rw [← pow_mul, mul_comm K 2]

/-! ## Norms -/

lemma norm_inc_le : ‖inc R i J K‖ ≤ 1 := by
  have h : ‖inc R i J K‖ * ‖inc R i J K‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, inc_iso]; exact norm_one_matrix_le
  nlinarith [norm_nonneg (inc R i J K)]

/-- Restriction does not increase the norm. -/
lemma norm_sec_le (M : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ) : ‖sec R M‖ ≤ ‖M‖ := by
  have e : sec R M = (inc R i J K)ᴴ * (M * inc R i J K) := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single a.1 (fun c _ h => by simp [inc, h]) (by simp), mul_inc]
    simp [inc, sec]
  rw [e]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  have h1 := norm_inc_le (R := R) (i := i) (J := J) (K := K)
  have h2 : ‖M * inc R i J K‖ ≤ ‖M‖ :=
    (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h1)
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2

section general
variable {a : Type*} [Fintype a] [DecidableEq a] {κ : Type*} [Fintype κ] [LinearOrder κ]

lemma norm_lgen_le (h : Matrix a a ℂ) : ‖lgen true h‖ ≤ 2 * ‖h‖ := by
  show ‖(-Complex.I) • (sl h - sr h)‖ ≤ _
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sl_le h) ((norm_sr_le h).trans (norm_T h)))

lemma norm_sp_par {P : Matrix a a ℂ} (hP : Par P) : ‖sp P‖ ≤ 1 := norm_sp_le ⟨hP.sq⟩ hP.herm

lemma norm_ao_le {P A : Matrix a a ℂ} (hP : Par P) (hA : ‖A‖ ≤ 1) (left o : Bool) :
    ‖ao P A left o‖ ≤ 1 := by
  have hr : ‖sr A‖ ≤ 1 := (norm_sr_le _).trans ((norm_T _).trans hA)
  unfold ao eop
  split_ifs
  · exact (norm_sl_le _).trans hA
  · exact (norm_mul_le _ _).trans ((mul_le_mul (norm_sp_par hP) hr (norm_nonneg _)
      zero_le_one).trans (one_mul 1).le)
  · exact hr

lemma norm_ef_le {Q : Matrix a a ℂ} (hQ : ‖Q‖ ≤ 1) (m : κ) : ‖ef Q m‖ ≤ 1 :=
  norm_kron_le hQ (norm_jw_le m)
lemma norm_efd_le {Q : Matrix a a ℂ} (hQ : ‖Q‖ ≤ 1) (m : κ) : ‖efd Q m‖ ≤ 1 :=
  norm_kron_le hQ (by rw [l2_opNorm_conjTranspose]; exact norm_jw_le m)

/-- A combination of contractions. -/
lemma norm_comb_le {ι : Type*} [Fintype ι] (z : ι → ℂ) {M : ι → Matrix a a ℂ} (hM : ∀ k, ‖M k‖ ≤ 1) :
    ‖∑ k, z k • M k‖ ≤ ∑ k, ‖z k‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hM k)
end general

/-! ## Amplitudes -/

lemma sum_modes (h : Lex (J ⊕ J) → ℝ) :
    ∑ q, h q = ∑ j, h (toLex (.inl j)) + ∑ j, h (toLex (.inr j)) :=
  Fintype.sum_sum_type fun q : J ⊕ J => h (toLex q)

variable (G' : Fam J n) {w₀ a₀ b₀ : ℝ}

lemma sum_le_card {x : J → ℂ} {c : ℝ} (h : ∀ j, ‖x j‖ ≤ c) : ∑ j, ‖x j‖ ≤ Fintype.card J * c :=
  (Finset.sum_le_sum fun j _ => h j).trans_eq (by simp)

lemma sum_z0_le (hw : ∀ j, ‖G'.w j‖ ≤ w₀) (on : Bool) :
    ∑ k, ‖z0 G' on k‖ ≤ 2 * (Fintype.card J * w₀) := by
  have h := sum_le_card hw
  have h0 : 0 ≤ ∑ j, ‖G'.w j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  cases on
  · have : ∑ k, ‖z0 G' false k‖ = 0 := Finset.sum_eq_zero fun k _ => by simp [z0]
    linarith
  · have h1 : ∀ j, ‖z0 G' true (toLex (.inl j))‖ = ‖G'.w j‖ := fun j => by simp [z0, Fam.z]
    have h2 : ∀ j, ‖z0 G' true (toLex (.inr j))‖ = ‖G'.w j‖ := fun j => by simp [z0, Fam.z]
    rw [sum_modes]; simp only [h1, h2]; linarith

lemma sum_fv_le (ha : ∀ c j, ‖G'.a c j‖ ≤ a₀) (t : Bool) (c : Fin n) :
    ∑ k, ‖G'.fv t c 1 0 0 k‖ ≤ Fintype.card J * a₀ := by
  refine le_trans (le_of_eq ?_) (sum_le_card (ha c))
  rw [sum_modes]
  cases t <;> simp [Fam.fv]

lemma sum_y0_le (hb : ∀ c j, ‖G'.b c j‖ ≤ b₀) (k : Fin 4) (c : Fin n) :
    ∑ q, ‖y0 G' k c q‖ ≤ Fintype.card J * b₀ := by
  have h := sum_le_card (hb c)
  have h0 : 0 ≤ ∑ j, ‖G'.b c j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [sum_modes]
  fin_cases k <;> simp [y0] <;> linarith

/-- The generator of impurity and auxiliary modes is bounded by the parameters of the model. -/
theorem norm_qauxGen_le (hP : Par P) {h : Matrix i i ℂ} {O : Fin n → Matrix i i ℂ}
    (hO : ∀ c, ‖O c‖ ≤ 1) (hw : ∀ j, ‖G'.w j‖ ≤ w₀) (ha : ∀ c j, ‖G'.a c j‖ ≤ a₀)
    (hb : ∀ c j, ‖G'.b c j‖ ≤ b₀) (on : Bool) :
    ‖qauxGen G' P h O on‖ ≤ 2 * ‖h‖ + Fintype.card J * (2 * w₀ + 4 * n * (a₀ + b₀)) := by
  have hs := norm_sp_par hP
  have h1 : ‖ext (Lex (J ⊕ J)) (lgen true h)‖ ≤ 2 * ‖h‖ := (norm_ext_le _).trans (norm_lgen_le h)
  have h2 : ‖∑ k, z0 G' on k • (efd (sp P) k * ef (sp P) k)‖ ≤ 2 * (Fintype.card J * w₀) :=
    (norm_comb_le _ fun k => (norm_mul_le _ _).trans ((mul_le_mul (norm_efd_le hs k) (norm_ef_le hs k)
      (norm_nonneg _) zero_le_one).trans (one_mul 1).le)).trans (sum_z0_le G' hw on)
  have hk : ∀ q : Fin 4 × Fin n, ‖opk O q‖ ≤ 1 := fun q => by
    unfold opk; split_ifs
    · rw [l2_opNorm_conjTranspose]; exact hO _
    · exact hO _
  have h3 : ∀ q : Fin 4 × Fin n, ‖ext (Lex (J ⊕ J)) (co true q.1 • ao P (opk O q) (lft q.1) true) *
      (∑ k, G'.fv (Fam.ty q.1) q.2 1 0 0 k • ef (sp P) k + ∑ k, y0 G' q.1 q.2 k • efd (sp P) k)‖ ≤
      Fintype.card J * (a₀ + b₀) := by
    intro q
    have e1 : ‖ext (Lex (J ⊕ J)) (co true q.1 • ao P (opk O q) (lft q.1) true)‖ ≤ 1 := by
      refine (norm_ext_le _).trans ?_
      rw [norm_smul]
      exact (mul_le_mul (norm_co _ _) (norm_ao_le hP (hk q) _ _) (norm_nonneg _)
        zero_le_one).trans (one_mul 1).le
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) e1).trans ?_)
    refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    exact add_le_add ((norm_comb_le _ (norm_ef_le hs)).trans (sum_fv_le G' ha _ _))
      ((norm_comb_le _ (norm_efd_le hs)).trans (sum_y0_le G' hb _ _))
  have h4 : ‖∑ c : Fin (4 * n), ext (Lex (J ⊕ J)) (co true (dec c).1 • ao P (opk O (dec c))
      (lft (dec c).1) true) * (∑ k, G'.fv (Fam.ty (dec c).1) (dec c).2 1 0 0 k • ef (sp P) k +
        ∑ k, y0 G' (dec c).1 (dec c).2 k • efd (sp P) k)‖ ≤
      4 * n * (Fintype.card J * (a₀ + b₀)) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => h3 (dec c)).trans_eq (by simp))
  unfold qauxGen
  refine (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h4).trans_eq ?_)
  ring

variable (R) in
/-- **The generator on the sector is bounded by the parameters of the model.** -/
theorem norm_secGen_le (hP : Par P) {h : Matrix i i ℂ} {O : Fin n → Matrix i i ℂ}
    (hO : ∀ c, ‖O c‖ ≤ 1) (hw : ∀ j, ‖G'.w j‖ ≤ w₀) (ha : ∀ c j, ‖G'.a c j‖ ≤ a₀)
    (hb : ∀ c j, ‖G'.b c j‖ ≤ b₀) (on : Bool) :
    ‖secGen R G' P K h O on‖ ≤ 2 * ‖h‖ + Fintype.card J * (2 * w₀ + 4 * n * (a₀ + b₀)) := by
  refine (norm_sec_le _).trans ((norm_qauxGen_le G' (cP_par hP)
    (fun c => norm_kron_le (hO c) norm_up_le) hw ha hb on).trans ?_)
  gcongr
  exact norm_kron_one_le h

variable (R) in
/-- External operators are contractions on the sector. -/
theorem norm_secAct_le (J : Type*) [Fintype J] [LinearOrder J] (K : ℕ) (hP : Par P)
    {A : Matrix i i ℂ} (hA : ‖A‖ ≤ 1) (left o : Bool) : ‖secAct R J P K A left o‖ ≤ 1 :=
  (norm_sec_le _).trans ((norm_ext_le _).trans
    (norm_ao_le (cP_par hP) ((norm_kron_one_le A).trans hA) left o))

end ImpurityComplexity.Quench
