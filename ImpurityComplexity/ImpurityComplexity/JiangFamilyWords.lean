import ImpurityComplexity.JiangFamilyHam
import ImpurityComplexity.JiangRunCost

/-!
# Scaling of a run, and the cost of the bright words

The CT-QMC estimate depends on `β A`, `β v` and the jump times in units of `β` only
(`muHat_scale`). `cost_word`: a matrix element of a word of creators and annihilators, as one
determinant. `cost_brT`: the blocks of the bright factors of a Majorana monomial (`brT`) on a set of
basis states, from the coefficients of its Majorana operators, in polynomially many steps.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Arith BD Exchange CTQMC Majorana Quench
open scoped InnerProductSpace ComplexConjugate Kronecker Matrix.Norms.L2Operator

/-! ## Scaling with the inverse temperature -/

section Scale

variable {n : Type*} [Fintype n] [DecidableEq n] {R : ℕ}

lemma heat_scale (A : Matrix n n ℂ) {b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    heat ((b : ℂ) • A) ((t / b : ℝ) : ℂ) = heat A (t : ℂ) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [heat, heat, ← smul_neg, smul_smul]
  congr 2
  push_cast
  field_simp

lemma chain_scale (A : Matrix n n ℂ) {b : ℝ} (hb : b ≠ 0) : ∀ (r : ℕ) (X : Fin r → Matrix n n ℂ)
    (t : ℝ) (τ : Fin r → ℝ),
    chain ((b : ℂ) • A) r X (t / b) (fun j => τ j / b) = chain A r X t τ
  | 0, X, t, τ => heat_scale A hb t
  | r + 1, X, t, τ => by
    rw [chain_succ, chain_succ, ← sub_div, heat_scale A hb]
    exact congrArg _ (chain_scale A hb r (Fin.tail X) (τ 0) (Fin.tail τ))

/-- A configuration with its jump times in units of `b`. -/
noncomputable def cfgS (b : ℝ) (c : Cfg R) : Cfg R := ⟨c.1, c.2.1, fun j => c.2.2 j / b⟩

lemma cfgTime_cfgS (b : ℝ) (c : Cfg R) (j : ℕ) : cfgTime (cfgS b c) j = cfgTime c j / b := by
  unfold cfgTime
  by_cases hj : j < c.1
  · rw [dite_eq_left (show j < (cfgS b c).1 from hj), dite_eq_left hj]; rfl
  · rw [dite_eq_right (show ¬ j < (cfgS b c).1 from hj), dite_eq_right hj, zero_div]

lemma cfgS_simplex {b : ℝ} (hb : 0 < b) {c : Cfg R} (h : c.2.2 ∈ simplex c.1 b) :
    (cfgS b c).2.2 ∈ simplex (cfgS b c).1 1 := fun i => by
  obtain ⟨h1, h2, h3⟩ := h i
  exact ⟨div_nonneg h1 hb.le, (div_le_one hb).mpr h2,
    fun j hij => div_le_div_of_nonneg_right (h3 j hij) hb.le⟩

lemma sgn_scale {b : ℝ} (hb : 0 < b) (v : Fin R → ℝ) (r : ℕ) (a : Fin r → Fin R) :
    CTQMC.sgn (fun k => b * v k) r a = CTQMC.sgn v r a := by
  unfold CTQMC.sgn
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [sign_mul, sign_pos hb, one_mul]

lemma gap_scale {b : ℝ} (hb : 0 < b) (v : Fin R → ℝ) : gap 1 (fun k => b * v k) = gap b v := by
  unfold gap totalWeight
  simp only [abs_mul, abs_of_pos hb, ← Finset.mul_sum]
  congr 3; ring

lemma sample_scale (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) {b : ℝ}
    (hb : 0 < b) (X : Matrix n n ℂ) (c : Cfg R) :
    sample ((b : ℂ) • A) U (fun k => b * v k) 1 X (cfgS b c) = sample A U v b X c := by
  have h1 := chain_scale A hb.ne' c.1 (fun j => U (c.2.1 j)) b c.2.2
  have h2 := heat_scale A hb.ne' b
  rw [div_self hb.ne'] at h1 h2
  show CTQMC.sgn (fun k => b * v k) c.1 c.2.1 * (X * chain ((b : ℂ) • A) c.1
    (fun j => U (c.2.1 j)) 1 fun j => c.2.2 j / b).trace.re /
      (heat ((b : ℂ) • A) ((1 : ℝ) : ℂ)).trace.re = _
  rw [h1, h2, sgn_scale hb]
  rfl

lemma empMean_scale {Ω Ω' : Type*} (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ)
    {b : ℝ} (hb : 0 < b) (X : Matrix n n ℂ) (c : ℕ → Ω → Cfg R) (c' : ℕ → Ω' → Cfg R) (M : ℕ)
    (ω : Ω) (ω' : Ω') (h : ∀ i, c' i ω' = cfgS b (c i ω)) :
    empMean ((b : ℂ) • A) U (fun k => b * v k) 1 X c' M ω' = empMean A U v b X c M ω := by
  simp only [empMean, sampleMean, h, sample_scale A U v hb]

/-- **Scaling.** The estimate `μ̂` depends on `β A`, `β v` and the jump times in units of `β`. -/
theorem muHat_scale {Ω Ω' : Type*} (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ)
    {b : ℝ} (hb : 0 < b) (O : Matrix n n ℂ) (c : ℕ → Ω → Cfg R) (c' : ℕ → Ω' → Cfg R) (M : ℕ)
    (ω : Ω) (ω' : Ω') (h : ∀ i, c' i ω' = cfgS b (c i ω)) :
    muHat ((b : ℂ) • A) U (fun k => b * v k) 1 O c' M ω' = muHat A U v b O c M ω := by
  simp only [muHat, empMean_scale A U v hb _ c c' M ω ω' h, gap_scale hb]

end Scale

/-! ## Words -/

section Words

variable {Ω : Type*} {S : Set (Ω → ℂ)} {n : ℕ}

/-- The operation count of a matrix element of a word of `q` operators of `n` modes. -/
def wCost (n q : ℕ) : ℕ := 4 + (q + n) * (q + n) * (2 * n + 3) + detCost (q + n)

lemma detCost_mono {a b : ℕ} (h : a ≤ b) : detCost a ≤ detCost b := by unfold detCost; gcongr

lemma wCost_mono {n n' q q' : ℕ} (hn : n ≤ n') (hq : q ≤ q') : wCost n q ≤ wCost n' q' := by
  unfold wCost
  have := detCost_mono (show q + n ≤ q' + n' by omega)
  gcongr

/-- **Cost of a matrix element of a word** of creators and annihilators, from the entries of their
    vectors. -/
theorem cost_word (l : List (Bool × (Ω → Fin n → ℂ))) (hl : ∀ x ∈ l, vEnt x.2 ⊆ S)
    (x y : Finset (Fin n)) : Computes S {fun ω => Free.word (l.map fun t =>
      if t.1 then Free.Op.cr (t.2 ω) else Free.Op.an (t.2 ω)) x y} (wCost n l.length) := by
  set d : Bool × (Ω → Fin n → ℂ) := (true, fun _ => 0)
  set p := l.map Prod.fst
  set U : Ω → ℕ → Fin n → ℂ := fun ω k => ((l.filter Prod.fst).getD k d).2 ω
  set V : Ω → ℕ → Fin n → ℂ := fun ω k => ((l.filter fun x => !x.1).getD k d).2 ω
  have e : ∀ ω, (l.map fun t => if t.1 then Free.Op.cr (t.2 ω) else Free.Op.an (t.2 ω)) =
      Free.opW (U ω) (V ω) p := fun ω =>
    (mergeL_filter Prod.fst d (fun t => Free.Op.cr (t.2 ω)) (fun t => Free.Op.an (t.2 ω)) l).symm
  have h1 : p.count true = (l.filter Prod.fst).length := count_map_true Prod.fst l
  have h2 : p.count false = (l.filter fun x => !x.1).length := count_map_false Prod.fst l
  have hg : ∀ (l' : List (Bool × (Ω → Fin n → ℂ))), (∀ x ∈ l', vEnt x.2 ⊆ S) → ∀ k < l'.length,
      vEnt (fun ω => (l'.getD k d).2 ω) ⊆ S := fun l' hl' k hk => by
    rw [List.getD_eq_getElem _ _ hk]
    exact hl' _ (List.getElem_mem hk)
  simp only [e]
  refine (cost_fock_word_elem p U V x y (fun k hk => ?_) fun k hk => ?_).le ?_
  · exact hg _ (fun x hx => hl x (List.mem_of_mem_filter hx)) k (by rwa [← h1])
  · exact hg _ (fun x hx => hl x (List.mem_of_mem_filter hx)) k (by rwa [← h2])
  · have h3 : p.count true ≤ l.length := by rw [h1]; exact List.length_filter_le _ _
    have h4 : y.card ≤ n := (Finset.card_le_univ y).trans (by simp)
    have h5 := detCost_mono (show p.count true + y.card ≤ l.length + n by omega)
    unfold wCost
    gcongr

end Words

/-! ## The bright factors -/

section BrT

variable {Ω : Type*} {S : Set (Ω → ℂ)} {m a : ℕ} {κ : Type*}

lemma pb_eq : pb m a = diagonal fun x : Occ m a => (-1 : ℂ) ^ x.1.card * (-1) ^ x.2.card := by
  rw [pb, parity, parity, diagonal_kronecker_diagonal]

lemma brT_apply (G : κ → Fin (m + a) → ℂ) (z : Choice κ) (x y : Occ m a) : brT G z x y =
    sgc z * ((-1) ^ x.1.card * (-1) ^ x.2.card) ^ ndk z *
      Free.word (brW G z) (occE m a x) (occE m a y) := by
  rw [brT, pb_eq, diagonal_pow, Matrix.smul_apply, diagonal_mul, smul_eq_mul, mul_assoc]
  rfl

lemma norm_pb_le : ‖pb m a‖ ≤ 1 := by
  rw [pb_eq]
  exact norm_diag_le _ zero_le_one fun x => by simp

lemma norm_word_le {n : ℕ} : ∀ w : List (Free.Op n), (∀ o ∈ w, ‖o.mat‖ ≤ 1) → ‖Free.word w‖ ≤ 1
  | [], _ => by simp [Free.word]
  | o :: w, h => by
    rw [Free.word_cons]
    exact (l2_opNorm_mul _ _).trans (mul_le_one_of (h o List.mem_cons_self) (norm_nonneg _)
      (norm_word_le w fun o' ho' => h o' (List.mem_cons_of_mem _ ho')))

lemma norm_opv_le {n : ℕ} (c : Bool) {v : Fin n → ℂ} (hv : ∑ k, ‖v k‖ ^ 2 ≤ 1) :
    ‖(opv c v).mat‖ ≤ 1 := by
  cases c with
  | false => exact norm_dkMat_le false hv
  | true => exact norm_dkMat_le true (v := star v) (by simpa using hv)

/-- The bright factors are contractions. -/
lemma norm_brT_le {G : κ → Fin (m + a) → ℂ} (hG : ∀ q, ∑ j, ‖G q j‖ ^ 2 ≤ 1) (z : Choice κ) :
    ‖brT G z‖ ≤ 1 := by
  rw [brT, norm_smul, norm_sgc, one_mul]
  refine (l2_opNorm_mul _ _).trans (mul_le_one_of ?_ (norm_nonneg _) ?_)
  · have h1 : ∀ k, ‖pb m a ^ k‖ ≤ 1 := fun k => by
      induction k with
      | zero => rw [pow_zero]; exact norm_one_le
      | succ k ih =>
        rw [pow_succ]
        exact (l2_opNorm_mul _ _).trans (mul_le_one_of ih (norm_nonneg _) norm_pb_le)
    exact h1 _
  · refine (norm_brF_le _).trans (norm_word_le _ fun o ho => ?_)
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp ho
    exact norm_opv_le _ (hG _)

/-- **Cost of a bright factor** on `d` basis states: `d²` matrix elements of a word of at most `|z|`
    operators, from the coefficients of the Majorana operators and their conjugates. -/
theorem cost_brT {ν : Type*} [Fintype ν] (f : ν → Occ m a) {c : ℂ} (hc : c ∈ gauss)
    (G : Ω → κ → Fin (m + a) → ℂ) (z : Choice κ)
    (hG : ∀ t ∈ z, vEnt (fun ω => G ω t.1) ⊆ S ∧ vEnt (fun ω => star (G ω t.1)) ⊆ S) :
    Computes S (mEnt fun ω => (c • brT (G ω) z).submatrix f f)
      (Fintype.card ν * Fintype.card ν * (wCost (m + a) z.length + 3)) := by
  refine cost_ent fun i j => ?_
  set l : List (Bool × (Ω → Fin (m + a) → ℂ)) := (z.filter fun t => !t.2.1).map fun t =>
    (t.2.2, fun ω => if t.2.2 then star (G ω t.1) else G ω t.1)
  have hl : ∀ x ∈ l, vEnt x.2 ⊆ S := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2⟩ := hG t (List.mem_of_mem_filter ht)
    cases h : t.2.2
    · simpa [h] using h1
    · simpa [h] using h2
  have hlen : l.length ≤ z.length := by
    simp only [l, List.length_map]; exact List.length_filter_le _ _
  have hw : ∀ ω, brW (G ω) z = l.map fun t =>
      if t.1 then Free.Op.cr (t.2 ω) else Free.Op.an (t.2 ω) := fun ω => by
    simp only [l, brW, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, opv]
    split_ifs <;> rfl
  have e : (fun ω => (c • brT (G ω) z).submatrix f f i j) = fun ω =>
      (c * (sgc z * ((-1) ^ (f i).1.card * (-1) ^ (f i).2.card) ^ ndk z)) *
        Free.word (l.map fun t => if t.1 then Free.Op.cr (t.2 ω) else Free.Op.an (t.2 ω))
          (occE m a (f i)) (occE m a (f j)) := by
    funext ω
    rw [submatrix_apply, Matrix.smul_apply, smul_eq_mul, brT_apply, hw]; ring
  rw [e]
  have hneg : ∀ k : ℕ, (-1 : ℂ) ^ k ∈ gauss := fun k =>
    gauss.pow_mem (gauss.neg_mem gauss.one_mem) k
  exact ((cost_gauss (gauss.mul_mem hc (gauss.mul_mem (sgc_gauss z)
    (gauss.pow_mem (gauss.mul_mem (hneg _) (hneg _)) _)))).mul
      (cost_word l hl _ _)).le (by have := wCost_mono (le_refl (m + a)) hlen; omega)

end BrT

end ImpurityComplexity.Jiang
