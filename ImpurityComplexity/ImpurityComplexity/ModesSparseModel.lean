import ImpurityComplexity.ModesSparseEvolve
import ImpurityComplexity.DrivenCost
import ImpurityComplexity.BitOne

/-!
# The auxiliary generator is sparse

Each term of the generator is a product of a few creation and annihilation operators, so it has at
most one nonzero entry in a row (`RowMono`). The impurity Hamiltonian is dense on the `2^m` states
of one side of one fold (`card_supp_op`). `applies_genW`: the generator is applied to a vector of
dimension `N` in `kgen = N (8 (P + 1) 2^m + 4 κ + 8 C κ + 7)` steps, for `κ` modes and `C`
couplings.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Arith ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

/-! ## Matrices with at most one nonzero entry in each row -/

/-- At most one nonzero entry in each row. -/
def RowMono {n n' : Type*} (M : Matrix n n' ℂ) : Prop :=
  ∀ i j j', M i j ≠ 0 → M i j' ≠ 0 → j = j'

namespace RowMono
variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

lemma one : RowMono (1 : Matrix n n ℂ) := by
  have h : ∀ i j, (1 : Matrix n n ℂ) i j ≠ 0 → i = j := fun i j h => by
    by_contra h2; exact h (Matrix.one_apply_ne h2)
  exact fun i j j' h1 h2 => (h i j h1).symm.trans (h i j' h2)

lemma diag (d : n → ℂ) : RowMono (diagonal d) := by
  have h : ∀ i j, (diagonal d) i j ≠ 0 → i = j := fun i j h => by
    by_contra h2; exact h (diagonal_apply_ne _ h2)
  exact fun i j j' h1 h2 => (h i j h1).symm.trans (h i j' h2)

lemma mul {X Y : Matrix n n ℂ} (hX : RowMono X) (hY : RowMono Y) : RowMono (X * Y) := by
  have h : ∀ i j, (X * Y) i j ≠ 0 → ∃ k, X i k ≠ 0 ∧ Y k j ≠ 0 := fun i j h => by
    rw [Matrix.mul_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩
  intro i j j' h1 h2
  obtain ⟨k, a1, a2⟩ := h i j h1
  obtain ⟨k', b1, b2⟩ := h i j' h2
  obtain rfl := hX i k k' a1 b1
  exact hY k j j' a2 b2

lemma kron {X : Matrix n n ℂ} {Y : Matrix n' n' ℂ} (hX : RowMono X) (hY : RowMono Y) :
    RowMono (X ⊗ₖ Y) := fun i _ _ h1 h2 =>
  Prod.ext (hX i.1 _ _ (left_ne_zero_of_mul h1) (left_ne_zero_of_mul h2))
    (hY i.2 _ _ (right_ne_zero_of_mul h1) (right_ne_zero_of_mul h2))

lemma Pr {p : ℕ} {M : Fin p → Matrix n n ℂ} (h : ∀ j, RowMono (M j)) : RowMono (Pr M) :=
  fun q _ _ h1 h2 => funext fun j => h j (q j) _ _
    (Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ j))
    (Finset.prod_ne_zero_iff.mp h2 j (Finset.mem_univ j))

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

lemma jw (p : κ) : RowMono (jw p) := by
  have h : ∀ S T, ImpurityComplexity.jw p S T ≠ 0 → T = insert p S := fun S T h => by
    rw [ImpurityComplexity.jw] at h
    by_contra h2; exact h (ite_eq_right fun h3 => h2 h3.2)
  exact fun S T T' h1 h2 => (h S T h1).trans (h S T' h2).symm

lemma jwH (p : κ) : RowMono (ImpurityComplexity.jw p)ᴴ := by
  have h : ∀ S T, (ImpurityComplexity.jw p)ᴴ S T ≠ 0 → T = S.erase p := fun S T h => by
    rw [conjTranspose_apply, ImpurityComplexity.jw] at h
    by_cases h3 : p ∉ T ∧ S = insert p T
    · rw [h3.2, Finset.erase_insert h3.1]
    · exact absurd (by rw [ite_eq_right h3, star_zero]) h
  exact fun S T T' h1 h2 => (h S T h1).trans (h S T' h2).symm

lemma parity : RowMono (parity κ) := diag _
lemma parityT : RowMono (ImpurityComplexity.parity κ)ᵀ := by
  rw [ImpurityComplexity.parity, diagonal_transpose]; exact diag _

lemma sp_pp (m : ℕ) : RowMono (sp (pp m)) := parity.kron parityT

lemma dr {p : ℕ} {Q X : Matrix n n ℂ} (hQ : RowMono Q) (hX : RowMono X) (o : Bool) (k : Fin p) :
    RowMono (dr Q o k X) := .Pr fun j => by unfold dc; split_ifs; exacts [hX, hQ, .one]
lemma ext {X : Matrix n n ℂ} (hX : RowMono X) : RowMono (ext κ X) := hX.kron .one
lemma ef {Q : Matrix n n ℂ} (hQ : RowMono Q) (k : κ) : RowMono (ef Q k) := hQ.kron (.jw k)
lemma efd {Q : Matrix n n ℂ} (hQ : RowMono Q) (k : κ) : RowMono (efd Q k) := hQ.kron (.jwH k)

lemma dd {m : ℕ} (α : Fin m) (b : Bool) : RowMono (dd α b) := by
  cases b
  · exact .jw α
  · exact .jwH α

lemma eo_dd {m : ℕ} (α : Fin m) (b left : Bool) : RowMono (eo (Exchange.dd α b) left true) := by
  cases left
  · refine (sp_pp m).mul (RowMono.one.kron ?_)
    rw [dd_T]; exact dd α _
  · exact (dd α b).kron .one

end RowMono

/-- A family of matrices with one entry in each row has as many entries in a row as members. -/
lemma card_supp_le {α ι κ : Type*} [Fintype α] [Fintype κ] {Q : α → Matrix ι κ ℂ}
    (h : ∀ a, RowMono (Q a)) (i : ι) : (supp Q i).card ≤ Fintype.card α := by
  classical
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    ?_
  rintro ⟨a, j⟩ hp ⟨a', j'⟩ hp' (rfl : a = a')
  rw [Finset.mem_coe, mem_supp] at hp hp'
  exact Prod.ext rfl (h a i j j' hp hp')

/-! ## Operators on one side of one fold -/

section oneside
variable {m P : ℕ} {κ : Type*} [Fintype κ] [LinearOrder κ]

lemma eo_single_ne {a b : Finset (Fin m)} {left o : Bool} {u v : IS m}
    (h : eo (Matrix.single a b (1 : ℂ)) left o u v ≠ 0) :
    (left = true → a = u.1 ∧ v = (b, u.2)) ∧ (left = false → b = u.2 ∧ v = (u.1, a)) := by
  have hr : ∀ u v : IS m, sr (Matrix.single a b (1 : ℂ)) u v ≠ 0 → b = u.2 ∧ v = (u.1, a) := by
    intro u v h
    have h1 : (1 : IOp m) u.1 v.1 ≠ 0 := left_ne_zero_of_mul h
    have h2 : Matrix.single a b (1 : ℂ) v.2 u.2 ≠ 0 := right_ne_zero_of_mul h
    have h3 : u.1 = v.1 := by by_contra h4; exact h1 (Matrix.one_apply_ne h4)
    have h4 : a = v.2 ∧ b = u.2 := by
      by_contra h5; exact h2 (Matrix.single_apply_of_ne _ _ _ _ _ h5)
    exact ⟨h4.2, Prod.ext h3.symm h4.1.symm⟩
  cases left
  · refine ⟨by simp, fun _ => ?_⟩
    cases o
    · exact hr u v h
    · have h' : (sp (pp m) * sr (Matrix.single a b (1 : ℂ))) u v ≠ 0 := h
      rw [Matrix.mul_apply] at h'
      obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
      have h1 : u = w := by
        by_contra h2; exact left_ne_zero_of_mul hw (sp_diag u w h2)
      subst h1
      exact hr u v (right_ne_zero_of_mul hw)
  · refine ⟨fun _ => ?_, by simp⟩
    have h' : Matrix.single a b (1 : ℂ) u.1 v.1 * (1 : IOp m) u.2 v.2 ≠ 0 := h
    have h3 : u.2 = v.2 := by
      by_contra h4; exact right_ne_zero_of_mul h' (Matrix.one_apply_ne h4)
    have h4 : a = u.1 ∧ b = v.1 := by
      by_contra h5; exact left_ne_zero_of_mul h' (Matrix.single_apply_of_ne _ _ _ _ _ h5)
    exact ⟨h4.1, Prod.ext h4.2.symm h3.symm⟩

lemma op_single_ne {a b : Finset (Fin m)} {left o : Bool} {k : Fin (P + 1)}
    {x y : (Fin (P + 1) → IS m) × Finset κ}
    (h : opPart P m κ left o k (Matrix.single a b (1 : ℂ)) x y ≠ 0) :
    y.2 = x.2 ∧ (∀ j, j ≠ k → y.1 j = x.1 j) ∧
      (left = true → a = (x.1 k).1 ∧ y.1 k = (b, (x.1 k).2)) ∧
        (left = false → b = (x.1 k).2 ∧ y.1 k = ((x.1 k).1, a)) := by
  have h' : dr (sp (pp m)) o k (eo (Matrix.single a b (1 : ℂ)) left o) x.1 y.1 *
      (1 : Matrix (Finset κ) (Finset κ) ℂ) x.2 y.2 ≠ 0 := h
  have h1 : x.2 = y.2 := by
    by_contra h4; exact right_ne_zero_of_mul h' (Matrix.one_apply_ne h4)
  have h2 := left_ne_zero_of_mul h'
  rw [dr_apply] at h2
  refine ⟨h1.symm, fun j hj => ?_, eo_single_ne (left_ne_zero_of_mul h2)⟩
  have h3 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h2) j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  by_contra h4
  refine h3 ?_
  split_ifs
  · exact sp_diag _ _ fun h5 => h4 h5.symm
  · exact one_diag _ _ fun h5 => h4 h5.symm

/-- The part of the entry of the operator that the row does not determine. -/
def free' (left : Bool) (p : Finset (Fin m) × Finset (Fin m)) : Finset (Fin m) :=
  if left then p.2 else p.1

lemma op_single_inj {left o : Bool} {k : Fin (P + 1)} {p p' : Finset (Fin m) × Finset (Fin m)}
    {x y y' : (Fin (P + 1) → IS m) × Finset κ}
    (h : opPart P m κ left o k (Matrix.single p.1 p.2 (1 : ℂ)) x y ≠ 0)
    (h' : opPart P m κ left o k (Matrix.single p'.1 p'.2 (1 : ℂ)) x y' ≠ 0)
    (e : free' left p = free' left p') : p = p' ∧ y = y' := by
  obtain ⟨a1, a2, a3, a4⟩ := op_single_ne h
  obtain ⟨b1, b2, b3, b4⟩ := op_single_ne h'
  have key : p = p' ∧ y.1 k = y'.1 k := by
    cases left
    · obtain ⟨c1, c2⟩ := a4 rfl
      obtain ⟨d1, d2⟩ := b4 rfl
      have e' : p.1 = p'.1 := e
      exact ⟨Prod.ext e' (c1.trans d1.symm), by rw [c2, d2, e']⟩
    · obtain ⟨c1, c2⟩ := a3 rfl
      obtain ⟨d1, d2⟩ := b3 rfl
      have e' : p.2 = p'.2 := e
      exact ⟨Prod.ext (c1.trans d1.symm) e', by rw [c2, d2, e']⟩
  refine ⟨key.1, Prod.ext (funext fun j => ?_) (a1.trans b1.symm)⟩
  by_cases hj : j = k
  · subst hj; exact key.2
  · rw [a2 j hj, b2 j hj]

/-- **An impurity operator has at most `2^m` entries in each row.** -/
lemma card_supp_op (left o : Bool) (k : Fin (P + 1)) (x : (Fin (P + 1) → IS m) × Finset κ) :
    (supp (fun p : Finset (Fin m) × Finset (Fin m) =>
      opPart P m κ left o k (Matrix.single p.1 p.2 (1 : ℂ))) x).card ≤ 2 ^ m := by
  classical
  have hc : (Finset.univ : Finset (Finset (Fin m))).card = 2 ^ m := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [← hc]
  refine Finset.card_le_card_of_injOn (fun p => free' left p.1)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  rintro ⟨p, y⟩ hp ⟨p', y'⟩ hp' e
  rw [Finset.mem_coe, mem_supp] at hp hp'
  obtain ⟨h1, h2⟩ := op_single_inj hp hp' e
  exact Prod.ext h1 h2

/-- Prefactor of the impurity Hamiltonian on fold `p.1`, acting from the left if `p.2`. -/
noncomputable def ic (re : Bool) (p : Fin (P + 1) × Bool) : ℂ :=
  (if re = true ∨ p.1 = 0 then 1 else 0) *
    if p.2 then (if re then -Complex.I else -1) else (if re then Complex.I else 0)

/-- The constant matrices of the impurity Hamiltonian. -/
noncomputable def impQ (P m : ℕ) (κ : Type*) [Fintype κ] [LinearOrder κ] (re : Bool)
    (p : (Fin (P + 1) × Bool) × (Finset (Fin m) × Finset (Fin m))) :
    Matrix ((Fin (P + 1) → IS m) × Finset κ) ((Fin (P + 1) → IS m) × Finset κ) ℂ :=
  ic re p.1 • opPart P m κ p.1.2 false p.1.1 (Matrix.single p.2.1 p.2.2 (1 : ℂ))

lemma lin_comb {n n' : Type*} (φ : IOp m →ₗ[ℂ] Matrix n n' ℂ) (A : IOp m) :
    φ A = ∑ p : Finset (Fin m) × Finset (Fin m), A p.1 p.2 • φ (Matrix.single p.1 p.2 (1 : ℂ)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

lemma impPart_eq (re : Bool) (h : IOp m) :
    impPart P m κ re h = ∑ p, h p.2.1 p.2.2 • impQ P m κ re p := by
  have e1 : ∑ p, h p.2.1 p.2.2 • impQ P m κ re p =
      ∑ q : Fin (P + 1) × Bool, ic re q • opPart P m κ q.2 false q.1 h := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [lin_comb (opPart P m κ q.2 false q.1) h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _
  rw [e1, Fintype.sum_prod_type]
  show ext _ (LF P (sp (pp m)) re (lgen re h)) = _
  rw [LF, ext_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, lgen_eop (pp m), dr_add, dr_smul, dr_smul, smul_add, ext_add, ext_smul,
    ext_smul, ext_smul, ext_smul, smul_smul, smul_smul]
  rfl

/-- **The impurity Hamiltonian has at most `2 (P + 1) 2^m` entries in each row.** -/
lemma card_supp_imp (re : Bool) (x : (Fin (P + 1) → IS m) × Finset κ) :
    (supp (impQ P m κ re) x).card ≤ 2 * (P + 1) * 2 ^ m := by
  classical
  have hc : (Finset.univ : Finset ((Fin (P + 1) × Bool) × Finset (Fin m))).card =
      2 * (P + 1) * 2 ^ m := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]; ring
  rw [← hc]
  refine Finset.card_le_card_of_injOn (fun p => (p.1.1, free' p.1.1.2 p.1.2))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  rintro ⟨⟨q, p⟩, y⟩ hp ⟨⟨q', p'⟩, y'⟩ hp' e
  rw [Finset.mem_coe, mem_supp] at hp hp'
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have h1 : opPart P m κ q.2 false q.1 (Matrix.single p.1 p.2 (1 : ℂ)) x y ≠ 0 :=
    right_ne_zero_of_mul (a := ic re q) hp
  have h2 : opPart P m κ q.2 false q.1 (Matrix.single p'.1 p'.2 (1 : ℂ)) x y' ≠ 0 :=
    right_ne_zero_of_mul (a := ic re q) hp'
  obtain ⟨h3, h4⟩ := op_single_inj h1 h2 e
  exact Prod.ext (Prod.ext rfl h3) h4

end oneside

/-! ## Application of the generator -/

section generator
variable {m P : ℕ} {J : Type*} [Fintype J] [LinearOrder J]
variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ : ℝ}

lemma ic_gauss (re : Bool) (p : Fin (P + 1) × Bool) : ic re p ∈ gauss :=
  gauss.mul_mem (g_ite gauss.one_mem gauss.zero_mem)
    (g_ite (g_ite (gauss.neg_mem I_mem_gauss) g_neg1) (g_ite I_mem_gauss gauss.zero_mem))

lemma norm_ic (re : Bool) (p : Fin (P + 1) × Bool) : ‖ic re p‖ ≤ 1 := by
  unfold ic
  split_ifs <;> simp

lemma op_gmat (κ : Type*) [Fintype κ] [LinearOrder κ] (left o : Bool) (k : Fin (P + 1))
    (p : Finset (Fin m) × Finset (Fin m)) :
    GMat (opPart P m κ left o k (Matrix.single p.1 p.2 (1 : ℂ))) :=
  ((GMat.parity.sp).dr ((GMat.single p.1 p.2).eo left o) o k).ext

lemma op_entry_le (κ : Type*) [Fintype κ] [LinearOrder κ] (left o : Bool) (k : Fin (P + 1))
    (p : Finset (Fin m) × Finset (Fin m)) (x y : (Fin (P + 1) → IS m) × Finset κ) :
    ‖opPart P m κ left o k (Matrix.single p.1 p.2 (1 : ℂ)) x y‖ ≤ 1 :=
  Quench.entry_le ((norm_opPart_le κ left o k _).trans (Quench.norm_single_le' p.1 p.2)) x y

/-- Steps for the application of an external operator. -/
def kop (N m : ℕ) : ℕ := N * (4 * 2 ^ m + 1)

/-- **Application of an external operator** with entries of modulus at most one. -/
lemma applies_op (left o : Bool) (k : Fin (P + 1)) {A : Ω → IOp m} (hA : mEnt A ⊆ S)
    (hA1 : ∀ ω p r, ‖A ω p r‖ ≤ 1) (h1R : 1 ≤ R) {N : ℕ} (hN : Fintype.card (AuxIxF m P J) = N) :
    Applies R μ S (fun ω => opPart P m (Mode P J) left o k (A ω)) (kop N m) (2 + m)
      (1 + 2 ^ m) := by
  have h := applies_sparse (S := S) (R := R) (μ := μ) (s := 2 ^ m) (D := m) (c := 1)
    (x := fun (p : Finset (Fin m) × Finset (Fin m)) ω => A ω p.1 p.2)
    (Q := fun p => opPart P m (Mode P J) left o k (Matrix.single p.1 p.2 (1 : ℂ)))
    (fun p => mEnt_sub.mp hA p.1 p.2) (fun p => op_gmat _ left o k p)
    (fun p => op_entry_le _ left o k p) zero_le_one (fun p ω => hA1 ω p.1 p.2) h1R
    (card_supp_op left o k) le_rfl
  rw [hN] at h
  rw [funext fun ω => lin_comb (opPart P m (Mode P J) left o k) (A ω)]
  push_cast at h
  rw [mul_one] at h
  exact h

/-- Steps for the application of the generator. -/
def kgen (N P m κ C : ℕ) : ℕ := N * (8 * (P + 1) * 2 ^ m + 4 * κ + 8 * (C * κ) + 7)

/-- Growth of a vector under the generator, coefficients at most `r`, Hamiltonian at most `B`. -/
noncomputable def cgen (P m κ C : ℕ) (B r : ℝ) : ℝ :=
  2 * (P + 1) * 2 ^ m * B + κ * r + 2 * (C * κ * r) + 4

/-- **Application of the generator.** Its cost is the dimension times the number of terms, and
    `2^m` for the impurity Hamiltonian on each side of each fold. -/
lemma applies_genW (re : Bool) {h : Ω → IOp m} (hh : mEnt h ⊆ S) {z : Mode P J → Ω → ℂ}
    {x y : Fin ((P + 1) * (4 * m)) × Mode P J → Ω → ℂ} (hz : ∀ k, z k ∈ S) (hx : ∀ p, x p ∈ S)
    (hy : ∀ p, y p ∈ S) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hhB : ∀ ω p q, ‖h ω p q‖ ≤ B)
    (hzr : ∀ k ω, ‖z k ω‖ ≤ r) (hxr : ∀ p ω, ‖x p ω‖ ≤ r) (hyr : ∀ p ω, ‖y p ω‖ ≤ r) (h1R : 1 ≤ R)
    {N κ C D : ℕ} (hN : Fintype.card (AuxIxF m P J) = N) (hκ : Fintype.card (Mode P J) = κ)
    (hC : (P + 1) * (4 * m) = C) (hD1 : 2 * (P + 1) * 2 ^ m ≤ 2 ^ D) (hD2 : κ ≤ 2 ^ D)
    (hD3 : C * κ ≤ 2 ^ D) :
    Applies R μ S (fun ω => genW re (h ω) (fun k => z k ω) (fun p => x p ω) (fun p => y p ω))
      (kgen N P m κ C) (D + 5) (cgen P m κ C B r) := by
  subst hC
  have hQ : GMat (Pr fun _ : Fin (P + 1) => sp (pp m)) := .Pr fun _ => GMat.parity.sp
  have hQ' : RowMono (Pr fun _ : Fin (P + 1) => sp (pp m)) := .Pr fun _ => RowMono.sp_pp m
  have hC : ∀ c, GMat (cplOp P m (Mode P J) c) := fun c =>
    ((GMat.parity.sp).dr ((GMat.dd _ _).eo _ _) _ _).ext
  have hC' : ∀ c, RowMono (cplOp P m (Mode P J) c) := fun c =>
    ((RowMono.sp_pp m).dr (RowMono.eo_dd _ _ _) _ _).ext
  have hcard : Fintype.card (Fin ((P + 1) * (4 * m)) × Mode P J) = (P + 1) * (4 * m) * κ := by
    rw [Fintype.card_prod, Fintype.card_fin, hκ]
  have a1 := applies_sparse (S := S) (R := R) (μ := μ) (s := 2 * (P + 1) * 2 ^ m) (D := D) (c := B)
    (x := fun (p : (Fin (P + 1) × Bool) × (Finset (Fin m) × Finset (Fin m))) ω => h ω p.2.1 p.2.2)
    (Q := impQ P m (Mode P J) re) (fun p => mEnt_sub.mp hh p.2.1 p.2.2)
    (fun p => (op_gmat _ p.1.2 false p.1.1 p.2).smul (ic_gauss re p.1))
    (fun p i j => by
      rw [impQ, Matrix.smul_apply, smul_eq_mul, norm_mul]
      exact Quench.mul_le_one' (norm_ic re p.1) (norm_nonneg _) (op_entry_le _ _ _ _ _ i j))
    hB (fun p ω => hhB ω p.2.1 p.2.2) h1R (card_supp_imp re) hD1
  have a2 := applies_sparse (S := S) (R := R) (μ := μ) (s := κ) (D := D) (c := r) (x := z)
    (Q := fun k => efd (Pr fun _ => sp (pp m)) k * ef (Pr fun _ => sp (pp m)) k) hz
    (fun k => (hQ.efd k).mul (hQ.ef k))
    (fun k => Quench.entry_le (norm_mul_one' (norm_efd_one k) (norm_ef_one k)))
    hr hzr h1R (fun i => (card_supp_le (fun k => (hQ'.efd k).mul (hQ'.ef k)) i).trans hκ.le) hD2
  have a3 := applies_sparse (S := S) (R := R) (μ := μ) (s := (P + 1) * (4 * m) * κ) (D := D)
    (c := r) (x := x)
    (Q := fun p => cplOp P m (Mode P J) p.1 * ef (Pr fun _ => sp (pp m)) p.2) hx
    (fun p => (hC p.1).mul (hQ.ef p.2))
    (fun p => Quench.entry_le (norm_mul_one' (norm_cplOp_le _ p.1) (norm_ef_one p.2)))
    hr hxr h1R (fun i => (card_supp_le (fun p : Fin ((P + 1) * (4 * m)) × Mode P J =>
      (hC' p.1).mul (hQ'.ef p.2)) i).trans hcard.le) hD3
  have a4 := applies_sparse (S := S) (R := R) (μ := μ) (s := (P + 1) * (4 * m) * κ) (D := D)
    (c := r) (x := y)
    (Q := fun p => cplOp P m (Mode P J) p.1 * efd (Pr fun _ => sp (pp m)) p.2) hy
    (fun p => (hC p.1).mul (hQ.efd p.2))
    (fun p => Quench.entry_le (norm_mul_one' (norm_cplOp_le _ p.1) (norm_efd_one p.2)))
    hr hyr h1R (fun i => (card_supp_le (fun p : Fin ((P + 1) * (4 * m)) × Mode P J =>
      (hC' p.1).mul (hQ'.efd p.2)) i).trans hcard.le) hD3
  have a5 := (a1.mono (d' := 2 + D + 1 + 1) subset_rfl le_rfl (by omega)).add
    ((a2.mono (d' := 2 + D + 1) subset_rfl le_rfl (by omega)).add (a3.add a4))
  rw [hN] at a5
  simp only [← impPart_eq] at a5
  have e : cgen P m κ ((P + 1) * (4 * m)) B r = 1 + ((2 * (P + 1) * 2 ^ m : ℕ) : ℝ) * B +
      (1 + κ * r + (1 + (((P + 1) * (4 * m) * κ : ℕ) : ℝ) * r +
        (1 + (((P + 1) * (4 * m) * κ : ℕ) : ℝ) * r))) := by
    rw [cgen]; push_cast; ring
  rw [e]
  refine a5.mono subset_rfl (le_of_eq ?_) (by omega)
  unfold kgen; ring

end generator

end ImpurityComplexity.Folds
