import ImpurityComplexity.FreeFermionCost
import ImpurityComplexity.FockModel

/-!
# Matrix elements of fermionic words in the Fock basis

A matrix element `⟨x| a₁ ⋯ aₙ |y⟩` of creators and annihilators of linear combinations of modes is
the vacuum expectation of the word `anW x ++ a₁ ⋯ aₙ ++ crW y` (`elem_eq_trace`). The vacuum
projector is Gaussian with single-particle matrix `0`, so Wick's theorem makes it a signed
determinant of the inner products `v · u` (`fock_word_elem`, `opW_elem`); it vanishes unless the
particle numbers match (`word_elem_eq_zero`, `trace_tord_eq_zero`). `cost_fock_word_elem` computes
it exactly; `cost_proj_ham` computes the block of `Himp ⊗ 1 + ∑ h_ij c_i† c_j` on a set of states.
-/

namespace ImpurityComplexity.Free

set_option linter.unusedSectionVars false

open Matrix
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

/-! ## Basis states from the vacuum -/

/-- The creators of the modes of `x`, in increasing order. -/
def crW (x : Finset (Fin L)) : List (Op L) := (x.sort (· ≤ ·)).map fun p => .cr (Pi.single p 1)

/-- The annihilators of the modes of `x`, in decreasing order. -/
def anW (x : Finset (Fin L)) : List (Op L) :=
  (x.sort (· ≤ ·)).reverse.map fun p => .an (Pi.single p 1)

lemma word_append (w w' : List (Op L)) : word (w ++ w') = word w * word w' := by
  simp [word, List.map_append, List.prod_append]

lemma ncr_append : ∀ w w' : List (Op L), ncr (w ++ w') = ncr w + ncr w'
  | [], _ => by simp [ncr]
  | .cr _ :: w, w' => by simp only [List.cons_append, ncr, ncr_append w w']; omega
  | .an _ :: w, w' => by simp only [List.cons_append, ncr, ncr_append w w']

lemma nan_append : ∀ w w' : List (Op L), nan (w ++ w') = nan w + nan w'
  | [], _ => by simp [nan]
  | .cr _ :: w, w' => by simp only [List.cons_append, nan, nan_append w w']
  | .an _ :: w, w' => by simp only [List.cons_append, nan, nan_append w w']; omega

lemma ncr_map_cr (l : List (Fin L → ℂ)) : ncr (l.map Op.cr) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ncr, ih]

lemma nan_map_cr (l : List (Fin L → ℂ)) : nan (l.map Op.cr) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [nan, ih]

lemma ncr_map_an (l : List (Fin L → ℂ)) : ncr (l.map Op.an) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ncr, ih]

lemma nan_map_an (l : List (Fin L → ℂ)) : nan (l.map Op.an) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [nan, ih]

lemma crW_eq (x : Finset (Fin L)) :
    crW x = ((x.sort (· ≤ ·)).map fun p => (Pi.single p 1 : Fin L → ℂ)).map Op.cr := by
  simp [crW, List.map_map, Function.comp_def]

lemma anW_eq (x : Finset (Fin L)) :
    anW x = ((x.sort (· ≤ ·)).reverse.map fun p => (Pi.single p 1 : Fin L → ℂ)).map Op.an := by
  simp [anW, List.map_map, Function.comp_def]

lemma ncr_crW (x : Finset (Fin L)) : ncr (crW x) = x.card := by
  rw [crW_eq, ncr_map_cr, List.length_map, Finset.length_sort]

lemma nan_crW (x : Finset (Fin L)) : nan (crW x) = 0 := by rw [crW_eq, nan_map_cr]

lemma ncr_anW (x : Finset (Fin L)) : ncr (anW x) = 0 := by rw [anW_eq, ncr_map_an]

lemma nan_anW (x : Finset (Fin L)) : nan (anW x) = x.card := by
  rw [anW_eq, nan_map_an, List.length_map, List.length_reverse, Finset.length_sort]

lemma prod_jwH_vac (l : List (Fin L)) (hl : l.Pairwise (· < ·)) :
    (l.map fun p => (jw p)ᴴ).prod * Quench.vacB L = Matrix.single l.toFinset ∅ 1 := by
  induction l with
  | nil => simp [Quench.vacB]
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hl
    have hp : p ∉ l.toFinset := fun h => lt_irrefl p (h1 p (List.mem_toFinset.mp h))
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih h2, List.toFinset_cons]
    ext S U
    rw [jw_conj_mul]
    by_cases hS : p ∈ S
    · by_cases hE : S.erase p = l.toFinset
      · have hS' : S = insert p l.toFinset := by rw [← hE, Finset.insert_erase hS]
        have hs : sgn p S = 1 := by
          rw [sgn, Finset.filter_eq_empty_iff.mpr]
          · simp
          · intro q hq hqp
            have hq' : q ∈ S.erase p := Finset.mem_erase.mpr ⟨ne_of_lt hqp, hq⟩
            rw [hE] at hq'
            exact lt_asymm hqp (h1 q (List.mem_toFinset.mp hq'))
        subst hS'
        simp [Finset.erase_insert hp, hs, single_apply]
      · have hS' : insert p l.toFinset ≠ S := by
          intro h; apply hE; rw [← h, Finset.erase_insert hp]
        simp [hS, hS', Ne.symm hE]
    · have hS' : insert p l.toFinset ≠ S := by
        intro h; exact hS (h ▸ Finset.mem_insert_self p _)
      simp [hS, hS']

lemma word_crW_vac (x : Finset (Fin L)) :
    word (crW x) * Quench.vacB L = Matrix.single x ∅ 1 := by
  have h := prod_jwH_vac (x.sort (· ≤ ·)) (Finset.sortedLT_sort x).pairwise
  rw [Finset.sort_toFinset] at h
  rw [← h, word, crW, List.map_map]
  congr 3
  funext p
  simp [Op.mat, cr_single]

lemma vac_word_anW (x : Finset (Fin L)) :
    Quench.vacB L * word (anW x) = Matrix.single ∅ x 1 := by
  have h := congrArg conjTranspose (word_crW_vac x)
  rw [conjTranspose_mul, Quench.vacB_H, conjTranspose_single, star_one] at h
  rw [← h]
  congr 1
  rw [word, word, conjTranspose_list_prod, crW, anW, List.map_map, List.map_map, List.map_map,
    List.map_reverse]
  congr 2
  congr 1
  funext p
  simp [Op.mat, cr_single, an_single]

/-- A matrix element as a vacuum expectation. -/
lemma elem_eq_trace (W : Fock L) (x y : Finset (Fin L)) :
    W x y = trace (Quench.vacB L * (word (anW x) * W * word (crW y))) := by
  have hv : Quench.vacB L = Quench.vacB L * Quench.vacB L := by
    simp [Quench.vacB]
  rw [hv, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
    word_crW_vac]
  simp only [← Matrix.mul_assoc]
  rw [vac_word_anW, single_mul_mul_single]
  simp

/-! ## Wick's theorem in the vacuum -/

lemma cr_zero : cr (0 : Fin L → ℂ) = 0 := by simp [cr]

lemma an_zero : an (0 : Fin L → ℂ) = 0 := by simp [an]

/-- The vacuum projector is Gaussian with the single-particle matrix `0`. -/
lemma isGauss_vac : IsGauss (0 : Matrix (Fin L) (Fin L) ℂ) (Quench.vacB L) where
  cr u := by
    rw [zero_mulVec, cr_zero, Matrix.zero_mul, cr, Matrix.mul_sum]
    exact Finset.sum_eq_zero fun p _ => by rw [Matrix.mul_smul, Quench.vacB_jwH, smul_zero]
  an v := by
    rw [transpose_zero, zero_mulVec, an_zero, Matrix.mul_zero, an, Matrix.sum_mul]
    exact Finset.sum_eq_zero fun p _ => by rw [Matrix.smul_mul, Quench.jw_vacB, smul_zero]

lemma contr_zero_cr (u v : Fin L → ℂ) : contr 0 (.cr u) (.an v) = 0 := by simp [contr]

lemma contr_zero_an (u v : Fin L → ℂ) : contr 0 (.an v) (.cr u) = v ⬝ᵥ u := by simp [contr]

/-- **Wick's theorem in the vacuum.** -/
theorem vac_wick {w : List (Op L)} {r : ℕ} (h1 : ncr w = r) (h2 : nan w = r) :
    trace (Quench.vacB L * word w) = sgnW w * det (tmat (contr 0) w r) := by
  rw [isGauss_vac.wick (by simp) h1 h2, Quench.trace_vacB, one_mul]

/-- **Matrix elements of a word.** `⟨x| a₁ ⋯ aₙ |y⟩` is the vacuum expectation of the word
    `anW x ++ a₁ ⋯ aₙ ++ crW y`: a sign times the determinant of the contractions, which are
    `0` or `-(v · u)`. -/
theorem fock_word_elem (w : List (Op L)) (x y : Finset (Fin L)) {r : ℕ}
    (h1 : ncr w + y.card = r) (h2 : nan w + x.card = r) :
    word w x y = sgnW (anW x ++ w ++ crW y) * det (tmat (contr 0) (anW x ++ w ++ crW y) r) := by
  rw [elem_eq_trace (word w) x y, ← word_append, ← word_append]
  exact vac_wick (by rw [ncr_append, ncr_append, ncr_anW, ncr_crW]; omega)
    (by rw [nan_append, nan_append, nan_anW, nan_crW]; omega)

/-! ## Particle number -/

/-- `2^N` for the particle number `N`. -/
def numD (L : ℕ) : Fock L := diagonal fun S => (2 : ℂ) ^ S.card

lemma jw_numD (p : Fin L) : jw p * numD L = (2 : ℂ) • (numD L * jw p) := by
  ext S T
  rw [Matrix.smul_apply, numD, mul_diagonal, diagonal_mul, jw]
  split_ifs with h
  · rw [h.2, Finset.card_insert_of_notMem h.1, pow_succ, smul_eq_mul]; ring
  · simp

lemma jwH_numD (p : Fin L) : (2 : ℂ) • ((jw p)ᴴ * numD L) = numD L * (jw p)ᴴ := by
  ext S T
  rw [Matrix.smul_apply, numD, mul_diagonal, diagonal_mul, jw_conj_apply]
  split_ifs with h
  · rw [h.2, smul_eq_mul, ← Finset.card_erase_add_one h.1, pow_succ]; ring
  · simp

lemma an_numD (v : Fin L → ℂ) : an v * numD L = (2 : ℂ) • (numD L * an v) := by
  simp only [an, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, jw_numD,
    mul_smul_comm]
  exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _

lemma cr_numD (u : Fin L → ℂ) : (2 : ℂ) • (cr u * numD L) = numD L * cr u := by
  simp only [cr, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_comm, jwH_numD]

lemma word_numD : ∀ w : List (Op L),
    (2 : ℂ) ^ ncr w • (word w * numD L) = (2 : ℂ) ^ nan w • (numD L * word w)
  | [] => by simp [word, ncr, nan]
  | .cr u :: w => by
    have ih := word_numD w
    rw [word_cons]
    simp only [ncr, nan, Op.mat]
    calc (2 : ℂ) ^ (ncr w + 1) • (cr u * word w * numD L) =
          (2 : ℂ) • (cr u * ((2 : ℂ) ^ ncr w • (word w * numD L))) := by
          rw [pow_succ, mul_smul_comm, smul_smul, Matrix.mul_assoc, mul_comm]
      _ = (2 : ℂ) ^ nan w • ((2 : ℂ) • (cr u * numD L) * word w) := by
          rw [ih, mul_smul_comm, smul_smul, smul_mul_assoc, smul_smul, Matrix.mul_assoc,
            mul_comm]
      _ = _ := by rw [cr_numD, Matrix.mul_assoc]
  | .an v :: w => by
    have ih := word_numD w
    rw [word_cons]
    simp only [ncr, nan, Op.mat]
    calc (2 : ℂ) ^ ncr w • (an v * word w * numD L) =
          an v * ((2 : ℂ) ^ ncr w • (word w * numD L)) := by
          rw [mul_smul_comm, Matrix.mul_assoc]
      _ = (2 : ℂ) ^ nan w • (an v * numD L * word w) := by
          rw [ih, mul_smul_comm, Matrix.mul_assoc]
      _ = _ := by rw [an_numD, smul_mul_assoc, smul_smul, ← pow_succ, Matrix.mul_assoc]

lemma two_pow_ne {a b : ℕ} (h : a ≠ b) : (2 : ℂ) ^ a ≠ (2 : ℂ) ^ b := by
  intro e
  apply h
  have : ((2 ^ a : ℕ) : ℂ) = ((2 ^ b : ℕ) : ℂ) := by push_cast; exact e
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective this)

/-- **Particle number.** `⟨x| a₁ ⋯ aₙ |y⟩ = 0` unless `#creators + |y| = #annihilators + |x|`. -/
theorem word_elem_eq_zero (w : List (Op L)) {x y : Finset (Fin L)}
    (h : ncr w + y.card ≠ nan w + x.card) : word w x y = 0 := by
  have e := congrFun (congrFun (word_numD w) x) y
  simp only [Matrix.smul_apply, numD, mul_diagonal, diagonal_mul, smul_eq_mul] at e
  have : word w x y * ((2 : ℂ) ^ (ncr w + y.card) - (2 : ℂ) ^ (nan w + x.card)) = 0 := by
    rw [pow_add, pow_add]; linear_combination e
  rcases mul_eq_zero.mp this with h' | h'
  · exact h'
  · exact absurd (sub_eq_zero.mp h') (two_pow_ne h)

lemma numD_inv : diagonal (fun S : Finset (Fin L) => ((2 : ℂ) ^ S.card)⁻¹) * numD L = 1 := by
  rw [numD, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext S
  exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)

lemma numD_inv' : numD L * diagonal (fun S : Finset (Fin L) => ((2 : ℂ) ^ S.card)⁻¹) = 1 := by
  rw [numD, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext S
  exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)

/-- **Particle number in a trace.** If `G` commutes with the particle number, then
    `Tr (G a₁ ⋯ aₙ) = 0` unless the word has as many creators as annihilators. -/
theorem trace_word_eq_zero {G : Fock L} (hG : G * numD L = numD L * G) (w : List (Op L))
    (h : ncr w ≠ nan w) : trace (G * word w) = 0 := by
  set D' := diagonal (fun S : Finset (Fin L) => ((2 : ℂ) ^ S.card)⁻¹)
  have e1 : (2 : ℂ) ^ ncr w • word w = (2 : ℂ) ^ nan w • (numD L * word w * D') := by
    have := congrArg (· * D') (word_numD w)
    rw [smul_mul_assoc, smul_mul_assoc, Matrix.mul_assoc, numD_inv', Matrix.mul_one] at this
    exact this
  have e2 : D' * G * numD L = G := by
    rw [Matrix.mul_assoc, hG, ← Matrix.mul_assoc, numD_inv, Matrix.one_mul]
  have e3 : trace (G * (numD L * word w * D')) = trace (G * word w) := by
    rw [show G * (numD L * word w * D') = G * numD L * word w * D' by
        simp only [Matrix.mul_assoc], trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      e2]
  have e4 : (2 : ℂ) ^ ncr w * trace (G * word w) = (2 : ℂ) ^ nan w * trace (G * word w) := by
    calc (2 : ℂ) ^ ncr w * trace (G * word w) = trace (G * ((2 : ℂ) ^ ncr w • word w)) := by
          rw [mul_smul_comm, trace_smul, smul_eq_mul]
      _ = (2 : ℂ) ^ nan w * trace (G * word w) := by
          rw [e1, mul_smul_comm, trace_smul, smul_eq_mul, e3]
  have : trace (G * word w) * ((2 : ℂ) ^ ncr w - (2 : ℂ) ^ nan w) = 0 := by
    linear_combination e4
  rcases mul_eq_zero.mp this with h' | h'
  · exact h'
  · exact absurd (sub_eq_zero.mp h') (two_pow_ne h)

lemma quad_numD (h : Matrix (Fin L) (Fin L) ℂ) : quad h * numD L = numD L * quad h := by
  simp only [quad, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [Matrix.mul_assoc, jw_numD, mul_smul_comm, ← Matrix.mul_assoc, ← smul_mul_assoc, jwH_numD,
    Matrix.mul_assoc]

lemma exp_quad_numD (h : Matrix (Fin L) (Fin L) ℂ) (z : ℂ) :
    NormedSpace.exp (-(z • quad h)) * numD L = numD L * NormedSpace.exp (-(z • quad h)) := by
  have h1 : SemiconjBy (numD L) (-(z • quad h)) (-(z • quad h)) := by
    show _ * _ = _ * _
    rw [Matrix.mul_neg, Matrix.neg_mul, mul_smul_comm, smul_mul_assoc, quad_numD]
  exact (semiconj_exp h1).symm

/-- A correlation of a free Hamiltonian vanishes unless the numbers of creators and
    annihilators agree. -/
theorem trace_tord_eq_zero (h : Matrix (Fin L) (Fin L) ℂ) (s : ℂ) (ts : List (ℂ × Op L))
    (hc : ncr (ts.map Prod.snd) ≠ nan (ts.map Prod.snd)) : trace (tord h s ts) = 0 := by
  rw [tord_eq]
  exact trace_word_eq_zero (exp_quad_numD h s) _ (by rwa [ncr_heisW, nan_heisW])

/-! ## Words with a fixed pattern -/

lemma mergeL_append {α : Type*} : ∀ (p q : List Bool) (c a : ℕ → α),
    mergeL (p ++ q) c a = mergeL p c a ++
      mergeL q (fun k => c (p.count true + k)) (fun l => a (p.count false + l))
  | [], q, c, a => by simp [mergeL]
  | true :: p, q, c, a => by
    simp only [List.cons_append, mergeL, mergeL_append p q, List.count_cons_self,
      List.count_cons, beq_iff_eq]
    congr 3
    funext k; congr 1; omega
  | false :: p, q, c, a => by
    simp only [List.cons_append, mergeL, mergeL_append p q, List.count_cons_self,
      List.count_cons, beq_iff_eq]
    congr 3
    funext l; congr 1; omega

lemma mergeL_congr {α : Type*} : ∀ (p : List Bool) {c c' a a' : ℕ → α},
    (∀ k < p.count true, c k = c' k) → (∀ l < p.count false, a l = a' l) →
      mergeL p c a = mergeL p c' a'
  | [], _, _, _, _, _, _ => rfl
  | true :: p, c, c', a, a', hc, ha => by
    simp only [List.count_cons_self] at hc
    simp only [List.count_cons, Bool.true_eq_false, beq_iff_eq, ite_false, add_zero] at ha
    simp only [mergeL]
    rw [hc 0 (by omega), mergeL_congr p (fun k hk => hc (k + 1) (by omega)) ha]
  | false :: p, c, c', a, a', hc, ha => by
    simp only [List.count_cons_self] at ha
    simp only [List.count_cons, Bool.false_eq_true, beq_iff_eq, ite_false, add_zero] at hc
    simp only [mergeL]
    rw [ha 0 (by omega), mergeL_congr p hc (fun l hl => ha (l + 1) (by omega))]

lemma mergeL_replicate_false {α : Type*} (m : ℕ) (c a : ℕ → α) :
    mergeL (List.replicate m false) c a = (List.range m).map a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, mergeL, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

lemma mergeL_replicate_true {α : Type*} (m : ℕ) (c a : ℕ → α) :
    mergeL (List.replicate m true) c a = (List.range m).map c := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, mergeL, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

lemma map_range_getD {β : Type*} : ∀ (l : List β) (d : β),
    (List.range l.length).map (fun i => l.getD i d) = l
  | [], _ => rfl
  | b :: l, d => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    rw [map_range_getD l d]

/-- The vectors of the creators of `crW y`. -/
def crVecs (y : Finset (Fin L)) : List (Fin L → ℂ) :=
  (y.sort (· ≤ ·)).map fun p => Pi.single p 1

/-- The vectors of the annihilators of `anW x`. -/
def anVecs (x : Finset (Fin L)) : List (Fin L → ℂ) :=
  (x.sort (· ≤ ·)).reverse.map fun p => Pi.single p 1

/-- The creator vectors of the word for a matrix element. -/
def crExt (c : ℕ) (U : ℕ → Fin L → ℂ) (y : Finset (Fin L)) (k : ℕ) : Fin L → ℂ :=
  if k < c then U k else (crVecs y).getD (k - c) 0

/-- The annihilator vectors of the word for a matrix element. -/
def anExt (x : Finset (Fin L)) (V : ℕ → Fin L → ℂ) (l : ℕ) : Fin L → ℂ :=
  if l < x.card then (anVecs x).getD l 0 else V (l - x.card)

/-- The pattern of the word for a matrix element. -/
def patExt (p : List Bool) (x y : Finset (Fin L)) : List Bool :=
  List.replicate x.card false ++ p ++ List.replicate y.card true

lemma opW_ext (p : List Bool) (U V : ℕ → Fin L → ℂ) (x y : Finset (Fin L)) :
    anW x ++ opW U V p ++ crW y =
      opW (crExt (p.count true) U y) (anExt x V) (patExt p x y) := by
  have hx : (anVecs x).length = x.card := by simp [anVecs]
  have hy : (crVecs y).length = y.card := by simp [crVecs]
  rw [patExt]
  simp only [opW]
  rw [mergeL_append, mergeL_append, mergeL_replicate_false, mergeL_replicate_true]
  simp only [List.count_append, List.count_replicate_self, List.count_replicate,
    Bool.false_eq_true, beq_iff_eq, ite_false, zero_add]
  congr 1
  congr 1
  · rw [show anW x = (anVecs x).map Op.an from anW_eq x, ← map_range_getD (anVecs x) 0,
      List.map_map, hx]
    refine List.map_congr_left fun l hl => ?_
    have hl' : l < x.card := List.mem_range.mp hl
    simp [anExt, hl']
  · exact mergeL_congr p (fun k hk => by simp [crExt, hk]) (fun l _ => by simp [anExt])
  · rw [show crW y = (crVecs y).map Op.cr from crW_eq y, ← map_range_getD (crVecs y) 0,
      List.map_map, hy]
    refine List.map_congr_left fun k _ => ?_
    simp [crExt]

/-- The contraction matrix of a word with the pattern `p` in the vacuum. -/
def vacMat (p : List Bool) (U V : ℕ → Fin L → ℂ) (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  of fun k l => if befP p k l then 0 else -(V l ⬝ᵥ U k)

lemma vac_opW (p : List Bool) {r : ℕ} (h1 : p.count true = r) (h2 : p.count false = r)
    (U V : ℕ → Fin L → ℂ) :
    trace (Quench.vacB L * word (opW U V p)) = sgnP p * det (vacMat p U V r) := by
  rw [vac_wick (by rw [ncr_opW, h1]) (by rw [nan_opW, h2]), sgnW_opW]
  congr 2
  ext k l
  rw [tmat, of_apply, tf_opW _ _ _ _ _ _ (h1 ▸ k.isLt) (h2 ▸ l.isLt), vacMat, of_apply]
  split_ifs <;> simp [contr_zero_cr, contr_zero_an]

/-- **Matrix elements of a word with the pattern `p`**, as one determinant. -/
theorem opW_elem (p : List Bool) (U V : ℕ → Fin L → ℂ) (x y : Finset (Fin L)) {r : ℕ}
    (h1 : p.count true + y.card = r) (h2 : p.count false + x.card = r) :
    word (opW U V p) x y = sgnP (patExt p x y) *
      det (vacMat (patExt p x y) (crExt (p.count true) U y) (anExt x V) r) := by
  rw [elem_eq_trace (word (opW U V p)) x y, ← word_append, ← word_append, opW_ext]
  exact vac_opW _ (by simp [patExt, List.count_replicate]; omega)
    (by simp [patExt, List.count_replicate]; omega) _ _

end ImpurityComplexity.Free

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix Free
open scoped Kronecker

variable {Ω : Type*} {S : Set (Ω → ℂ)} {L : ℕ}

/-! ## Cost of matrix elements -/

/-- The signed determinant of a vacuum expectation, from the entries of the vectors. -/
lemma cost_vacMat (p : List Bool) (r : ℕ) {U V : Ω → ℕ → Fin L → ℂ}
    (hU : ∀ k < r, vEnt (fun ω => U ω k) ⊆ S) (hV : ∀ l < r, vEnt (fun ω => V ω l) ⊆ S) :
    Computes S {fun ω => sgnP p * det (vacMat p (U ω) (V ω) r)}
      (r * r * (2 * L + 3) + detCost r + 2) := by
  have hE : Computes S (mEnt fun ω => vacMat p (U ω) (V ω) r) (r * r * (2 * L + 3)) := by
    have := cost_ent' (S := S) (X := fun ω => vacMat p (U ω) (V ω) r) (c := 2 * L + 3)
      fun k l => by
        by_cases hb : befP p k l = true
        · have e : (fun ω => vacMat p (U ω) (V ω) r k l) = fun _ => (0 : ℂ) := by
            funext ω; simp [vacMat, hb]
          rw [e]; exact cost_zero.le (by omega)
        · have e : (fun ω => vacMat p (U ω) (V ω) r k l) = fun ω => -(V ω l ⬝ᵥ U ω k) := by
            funext ω; simp [vacMat, hb]
          rw [e]
          have := (cost_dot (hV l l.isLt) (hU k k.isLt)).neg
          simpa using this
    simpa using this
  have hs : sgnP p ∈ gauss := gauss.pow_mem (gauss.neg_mem gauss.one_mem) _
  exact (hE.bind fun S₁ _ t1 => (cost_det t1).bind fun S₂ _ t2 =>
    (cost_gauss (S := S₂) hs).bind fun S₃ s3 t3 =>
      cost_mul (sub_single.mp t3) (s3 (sub_single.mp t2))).le (by omega)

lemma single_getD_mem (l : List (Fin L)) (i : ℕ) (q : Fin L) :
    (fun _ : Ω => ((l.map fun p => (Pi.single p 1 : Fin L → ℂ)).getD i 0) q) ∈
      ({fun _ => (0 : ℂ), fun _ => 1} : Set (Ω → ℂ)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : l[i]? with
  | none => simp
  | some p =>
    rcases eq_or_ne q p with rfl | hq
    · simp
    · simp [hq]

/-- **Cost of a matrix element.** `⟨x| a₁ ⋯ aₙ |y⟩` for the word with the pattern `p`, creators
    `c†(U k)` and annihilators `c(V l)`, exactly, from the entries of the vectors, in at most
    `4 + r² (2L + 3) + detCost r` steps with `r = #creators + |y|`. -/
theorem cost_fock_word_elem (p : List Bool) (U V : Ω → ℕ → Fin L → ℂ) (x y : Finset (Fin L))
    (hU : ∀ k < p.count true, vEnt (fun ω => U ω k) ⊆ S)
    (hV : ∀ l < p.count false, vEnt (fun ω => V ω l) ⊆ S) :
    Computes S {fun ω => Free.word (opW (U ω) (V ω) p) x y}
      (4 + (p.count true + y.card) * (p.count true + y.card) * (2 * L + 3) +
        detCost (p.count true + y.card)) := by
  set r := p.count true + y.card with hr
  have hd : 2 ≤ detCost r := by simp [detCost]
  by_cases hc : p.count true + y.card = p.count false + x.card
  · have e : (fun ω => Free.word (opW (U ω) (V ω) p) x y) = fun ω => sgnP (patExt p x y) *
        det (vacMat (patExt p x y) (crExt (p.count true) (U ω) y) (anExt x (V ω)) r) := by
      funext ω; exact opW_elem p _ _ x y rfl hc.symm
    rw [e]
    have h01 : Computes S {fun _ => (0 : ℂ), fun _ => 1} 2 := by
      refine (cost_zero.union (cost_rat 1)).mono subset_rfl ?_ le_rfl
      intro z hz
      rcases hz with rfl | rfl
      · exact .inl rfl
      · exact .inr (by simp)
    refine (h01.bind fun S₁ s1 t1 => cost_vacMat (S := S₁) (patExt p x y) r
      (fun k hk => ?_) (fun l hl => ?_)).le (by omega)
    · by_cases hk' : k < p.count true
      · have e : (fun ω => crExt (p.count true) (U ω) y k) = fun ω => U ω k := by
          funext ω; simp [crExt, hk']
        rw [e]; exact (hU k hk').trans s1
      · refine vEnt_sub.mpr fun q => t1 ?_
        have e : (fun ω => crExt (p.count true) (U ω) y k q) =
            fun _ => ((crVecs y).getD (k - p.count true) 0) q := by
          funext ω; simp [crExt, hk']
        rw [e]; exact single_getD_mem _ _ q
    · by_cases hl' : l < x.card
      · refine vEnt_sub.mpr fun q => t1 ?_
        have e : (fun ω => anExt x (V ω) l q) = fun _ => ((anVecs x).getD l 0) q := by
          funext ω; simp [anExt, hl']
        rw [e]; exact single_getD_mem _ _ q
      · have e : (fun ω => anExt x (V ω) l) = fun ω => V ω (l - x.card) := by
          funext ω; simp [anExt, hl']
        rw [e]; exact (hV _ (by omega)).trans s1
  · have e : (fun ω => Free.word (opW (U ω) (V ω) p) x y) = fun _ => (0 : ℂ) := by
      funext ω
      exact word_elem_eq_zero _ (by rw [ncr_opW, nan_opW]; exact hc)
    rw [e]
    exact cost_zero.le (by omega)

/-! ## Projected Hamiltonians -/

section Proj

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma gmat_mul {M N : Matrix ι ι ℂ} (hM : GMat M) (hN : GMat N) : GMat (M * N) := fun i j =>
  gauss.sum_mem fun k _ => gauss.mul_mem (hM i k) (hN k j)

lemma gmat_add {M N : Matrix ι ι ℂ} (hM : GMat M) (hN : GMat N) : GMat (M + N) := fun i j =>
  gauss.add_mem (hM i j) (hN i j)

lemma gmat_one : GMat (1 : Matrix ι ι ℂ) := one_mem_gauss'

lemma gmat_conjTranspose {M : Matrix ι ι ℂ} (hM : GMat M) : GMat Mᴴ := fun i j =>
  star_mem_gauss (hM j i)

lemma gmat_kron {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ} (hM : GMat M) (hN : GMat N) :
    GMat (M ⊗ₖ N) := fun _ _ => gauss.mul_mem (hM _ _) (hN _ _)

lemma gmat_single (i j : ι) : GMat (Matrix.single i j (1 : ℂ)) := fun _ _ => by
  rw [single_apply]; split_ifs
  exacts [gauss.one_mem, gauss.zero_mem]

lemma gmat_jw {κ : Type*} [Fintype κ] [LinearOrder κ] (p : κ) : GMat (jw p) := fun S T => by
  rw [jw]; split_ifs
  exacts [gauss.pow_mem (gauss.neg_mem gauss.one_mem) _, gauss.zero_mem]

lemma gmat_parity {κ : Type*} [Fintype κ] [LinearOrder κ] : GMat (parity κ) := fun S T => by
  rw [parity, diagonal_apply]; split_ifs
  exacts [gauss.pow_mem (gauss.neg_mem gauss.one_mem) _, gauss.zero_mem]

/-- **Projected Hamiltonians.** The block `(⟨x|H|y⟩)_{x, y ∈ s}` of a linear combination
    `H = ∑_a x_a G_a` of matrices with entries in `ℚ + iℚ`, from the coefficients. -/
theorem cost_proj {α : Type*} [Fintype α] (s : Finset ι) {k : ℕ} {x : α → Ω → ℂ}
    (hx : ∀ a, Computes S {x a} k) {G : α → Matrix ι ι ℂ} (hG : ∀ a, GMat (G a)) :
    Computes S (mEnt fun ω => (∑ a, x a ω • G a).submatrix (Subtype.val : s → ι)
      (Subtype.val : s → ι))
      (Fintype.card α * k + s.card * s.card * (3 * Fintype.card α + 1)) := by
  have h := cost_lincomb (S := S) hx (R := fun a => (G a).submatrix (Subtype.val : s → ι)
    (Subtype.val : s → ι)) fun a _ _ => hG a _ _
  rw [Fintype.card_coe] at h
  refine h.mono subset_rfl (le_of_eq ?_) le_rfl
  congr 1; funext ω; ext i j
  simp [Matrix.sum_apply]

end Proj

section Ham

open DiscreteModel

variable {m : ℕ}

/-- The modes of `Occ m L`: the impurity modes `d_α` and the bath modes `P ⊗ b_p`. -/
noncomputable def mode : Fin m ⊕ Fin L → Matrix (Occ m L) (Occ m L) ℂ
  | .inl α => d α
  | .inr p => parity (Fin m) ⊗ₖ jw p

/-- `H = Himp ⊗ 1 + ∑_{ij} h_ij c_i† c_j`. -/
noncomputable def projHam (Himp : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ)
    (h : Matrix (Fin m ⊕ Fin L) (Fin m ⊕ Fin L) ℂ) : Matrix (Occ m L) (Occ m L) ℂ :=
  imp Himp + ∑ i, ∑ j, h i j • ((mode i)ᴴ * mode j)

lemma gmat_mode (i : Fin m ⊕ Fin L) : GMat (mode (L := L) i) := by
  rcases i with α | p
  · exact gmat_kron (gmat_jw α) gmat_one
  · exact gmat_kron gmat_parity (gmat_jw p)

lemma projHam_eq (Himp : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ)
    (h : Matrix (Fin m ⊕ Fin L) (Fin m ⊕ Fin L) ℂ) :
    projHam Himp h = ∑ a : (Finset (Fin m) × Finset (Fin m)) ⊕
      ((Fin m ⊕ Fin L) × (Fin m ⊕ Fin L)),
      Sum.elim (fun b => Himp b.1 b.2) (fun c => h c.1 c.2) a •
        Sum.elim (fun b => imp (Matrix.single b.1 b.2 1)) (fun c => (mode c.1)ᴴ * mode c.2) a := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, projHam]
  congr 1
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [imp, Sum.elim_inl, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    single_apply, smul_eq_mul]
  simp [ite_and, Finset.sum_ite_eq']

/-- **The projected Hamiltonian.** For a fixed set `s` of Fock basis states of `m` impurity and
    `L` bath modes, the block `(⟨x|H|y⟩)_{x, y ∈ s}` of `H = Himp ⊗ 1 + ∑_{ij} h_ij c_i† c_j`,
    exactly, from the entries of `Himp` and `h`, in `|s|² (3 (4^m + (m + L)²) + 1)` steps. -/
theorem cost_proj_ham (s : Finset (Occ m L))
    {Himp : Ω → Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ}
    {h : Ω → Matrix (Fin m ⊕ Fin L) (Fin m ⊕ Fin L) ℂ} (hI : mEnt Himp ⊆ S) (hh : mEnt h ⊆ S) :
    Computes S (mEnt fun ω => (projHam (Himp ω) (h ω)).submatrix (Subtype.val : s → Occ m L)
      (Subtype.val : s → Occ m L)) (s.card * s.card * (3 * (4 ^ m + (m + L) ^ 2) + 1)) := by
  have hc := cost_proj (S := S) (k := 0) s
    (x := fun a ω => Sum.elim (fun b : Finset (Fin m) × Finset (Fin m) => Himp ω b.1 b.2)
      (fun c : (Fin m ⊕ Fin L) × (Fin m ⊕ Fin L) => h ω c.1 c.2) a)
    (G := fun a => Sum.elim (fun b : Finset (Fin m) × Finset (Fin m) =>
        imp (L := L) (Matrix.single b.1 b.2 (1 : ℂ)))
      (fun c : (Fin m ⊕ Fin L) × (Fin m ⊕ Fin L) => (mode (L := L) c.1)ᴴ * mode c.2) a)
    (fun a => by
      rcases a with b | c
      · exact .of_subset (sub_single.mpr (mEnt_sub.mp hI b.1 b.2)) 0
      · exact .of_subset (sub_single.mpr (mEnt_sub.mp hh c.1 c.2)) 0)
    (fun a => by
      rcases a with b | c
      · exact gmat_kron (gmat_single _ _) gmat_one
      · exact gmat_mul (gmat_conjTranspose (gmat_mode _)) (gmat_mode _))
  have e : Fintype.card ((Finset (Fin m) × Finset (Fin m)) ⊕
      ((Fin m ⊕ Fin L) × (Fin m ⊕ Fin L))) = 4 ^ m + (m + L) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    rw [← mul_pow]; ring
  rw [e, mul_zero, zero_add] at hc
  refine hc.mono subset_rfl (le_of_eq ?_) le_rfl
  congr 1; funext ω
  rw [projHam_eq]

end Ham

end ImpurityComplexity.Arith
