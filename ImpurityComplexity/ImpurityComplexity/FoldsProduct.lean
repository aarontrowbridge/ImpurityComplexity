import ImpurityComplexity.BathValue

/-!
# Operators and states on several folds

On `p` folds the state is a vector on `Fin p → n × n`, one density matrix per fold. `Pr` is a product
of operators, `dr` an operator on one fold dressed with the parity string of the earlier folds, and
`gg Y R` is a chain of matrices that joins the folds: `Y` closes the ring, `R k` joins the right
index of fold `k` to the left index of fold `k + 1`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace Thermofield Exchange
open scoped Kronecker Matrix.Norms.L2Operator

section products
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℕ}

/-- Product operator. -/
def Pr (M : Fin p → Matrix κ κ ℂ) : Matrix (Fin p → κ) (Fin p → κ) ℂ :=
  fun q q' => ∏ j, M j (q j) (q' j)

lemma sum_prod_pi {α : Type*} [Fintype α] [DecidableEq α] (f : Fin p → α → ℂ) :
    ∑ q : Fin p → α, ∏ j, f j (q j) = ∏ j, ∑ x, f j x := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma Pr_mul (M N : Fin p → Matrix κ κ ℂ) : Pr M * Pr N = Pr fun j => M j * N j := by
  ext q q'
  rw [Matrix.mul_apply]
  simp only [Pr, ← Finset.prod_mul_distrib, Matrix.mul_apply]
  exact sum_prod_pi fun j x => M j (q j) x * N j x (q' j)

lemma Pr_one : Pr (fun _ : Fin p => (1 : Matrix κ κ ℂ)) = 1 := by
  ext q q'
  by_cases h : q = q'
  · subst h; simp [Pr]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

lemma Pr_smul (c : Fin p → ℂ) (M : Fin p → Matrix κ κ ℂ) :
    Pr (fun j => c j • M j) = (∏ j, c j) • Pr M := by
  ext q q'
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [Pr, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Components of a dressed operator. -/
def dc (Q : Matrix κ κ ℂ) (o : Bool) (k : Fin p) (X : Matrix κ κ ℂ) (j : Fin p) : Matrix κ κ ℂ :=
  if j = k then X else if j < k ∧ o = true then Q else 1

/-- `X` on fold `k`, with a string `Q` on the earlier folds if `o`. -/
def dr (Q : Matrix κ κ ℂ) (o : Bool) (k : Fin p) (X : Matrix κ κ ℂ) :
    Matrix (Fin p → κ) (Fin p → κ) ℂ := Pr (dc Q o k X)

variable (Q : Matrix κ κ ℂ) (o : Bool) (k : Fin p)

lemma dr_apply (X : Matrix κ κ ℂ) (q q' : Fin p → κ) : dr Q o k X q q' =
    X (q k) (q' k) * ∏ j ∈ Finset.univ.erase k,
      (if j < k ∧ o = true then Q else 1) (q j) (q' j) := by
  rw [dr, Pr, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · simp [dc]
  · exact Finset.prod_congr rfl fun j hj => by simp [dc, Finset.ne_of_mem_erase hj]

lemma dr_add (X Y : Matrix κ κ ℂ) : dr Q o k (X + Y) = dr Q o k X + dr Q o k Y := by
  ext q q'; simp only [dr_apply, Matrix.add_apply, add_mul]
lemma dr_smul (c : ℂ) (X : Matrix κ κ ℂ) : dr Q o k (c • X) = c • dr Q o k X := by
  ext q q'; simp only [dr_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
lemma dr_zero : dr Q o k 0 = 0 := by ext q q'; simp [dr_apply]
lemma dr_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix κ κ ℂ) :
    dr Q o k (∑ i ∈ s, X i) = ∑ i ∈ s, dr Q o k (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dr_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, dr_add, ih, Finset.sum_insert ha]
lemma dr_neg (X : Matrix κ κ ℂ) : dr Q o k (-X) = -dr Q o k X := by
  have := dr_smul Q o k (-1) X; simpa using this
lemma dr_sub (X Y : Matrix κ κ ℂ) : dr Q o k (X - Y) = dr Q o k X - dr Q o k Y := by
  rw [sub_eq_add_neg, dr_add, dr_neg, ← sub_eq_add_neg]

lemma dr_one : dr Q false k 1 = 1 := by
  rw [dr, ← Pr_one]; congr 1; funext j; simp [dc]

variable {Q} (hQ : Q * Q = 1)
include hQ

lemma dr_mul (o' : Bool) (X Y : Matrix κ κ ℂ) :
    dr Q o k X * dr Q o' k Y = dr Q (xor o o') k (X * Y) := by
  rw [dr, dr, Pr_mul]
  congr 1; funext j
  by_cases h : j = k
  · simp [dc, h]
  · by_cases h2 : j < k <;> cases o <;> cases o' <;> simp [dc, h, h2, hQ]

/-- Exchange of two dressed operators on different folds. -/
lemma dr_swap_lt {k k' : Fin p} (h : k < k') (o o' : Bool) {X Y : Matrix κ κ ℂ}
    (hX : Q * X = sg o • (X * Q)) :
    dr Q o' k' Y * dr Q o k X = (if o' then sg o else 1) • (dr Q o k X * dr Q o' k' Y) := by
  have e : (if o' then sg o else 1) =
      ∏ j : Fin p, if j = k then (if o' then sg o else 1) else 1 := by simp
  rw [e, dr, dr, Pr_mul, Pr_mul, ← Pr_smul]
  congr 1; funext j
  by_cases h1 : j = k
  · subst h1
    cases o' <;> simp [dc, h, h.ne, hX]
  · by_cases h2 : j = k'
    · subst h2; simp [dc, h1, not_lt.mpr h.le]
    · by_cases h3 : j < k <;> by_cases h4 : j < k' <;> cases o <;> cases o' <;>
        simp [dc, h1, h2, h3, h4]

/-- The sign of an exchange. -/
def ss (o o' : Bool) : ℂ := if o then sg o' else 1

omit hQ in
lemma ss_symm (o o' : Bool) : ss o o' = ss o' o := by cases o <;> cases o' <;> simp [ss, sg]
omit hQ in
lemma ss_sq (o o' : Bool) : ss o o' * ss o o' = 1 := by cases o <;> cases o' <;> simp [ss, sg]

/-- Dressed operators on any folds exchange with the sign of their parities. -/
lemma dr_swap (k k' : Fin p) (o o' : Bool) {X Y : Matrix κ κ ℂ}
    (hX : Q * X = sg o • (X * Q)) (hY : Q * Y = sg o' • (Y * Q)) (hXY : X * Y = ss o o' • (Y * X)) :
    dr Q o k X * dr Q o' k' Y = ss o o' • (dr Q o' k' Y * dr Q o k X) := by
  rcases lt_trichotomy k k' with h | h | h
  · have := dr_swap_lt hQ h o o' (Y := Y) hX
    rw [this, smul_smul]
    change _ = (ss o o' * ss o' o) • _
    rw [ss_symm o' o, ss_sq, one_smul]
  · subst h
    rw [dr_mul _ _ hQ, dr_mul _ _ hQ, hXY, dr_smul, Bool.xor_comm]
  · exact dr_swap_lt hQ h o' o hY

lemma Q_dr {X : Matrix κ κ ℂ} (hX : Q * X = sg o • (X * Q)) :
    Pr (fun _ => Q) * dr Q o k X = sg o • (dr Q o k X * Pr fun _ => Q) := by
  have e : sg o = ∏ j : Fin p, if j = k then sg o else 1 := by simp
  rw [e, dr, Pr_mul, Pr_mul, ← Pr_smul]
  congr 1; funext j
  by_cases h1 : j = k
  · subst h1; simp [dc, hX]
  · by_cases h2 : j < k <;> cases o <;> simp [dc, h1, h2]

omit hQ

lemma Pr_conj (M : Fin p → Matrix κ κ ℂ) : (Pr M)ᴴ = Pr fun j => (M j)ᴴ := by
  ext q q'
  rw [conjTranspose_apply, Pr, star_prod]; rfl

/-- An even operator on one fold, as a homomorphism. -/
def atH (Q : Matrix κ κ ℂ) (k : Fin p) : Matrix κ κ ℂ →⋆ₐ[ℂ] Matrix (Fin p → κ) (Fin p → κ) ℂ where
  toFun := dr Q false k
  map_one' := dr_one Q k
  map_mul' X Y := by
    show Pr _ = Pr _ * Pr _
    rw [Pr_mul]; congr 1; funext j
    by_cases h : j = k <;> simp [dc, h]
  map_zero' := dr_zero _ _ _
  map_add' := dr_add _ _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, dr_smul, dr_one, Algebra.algebraMap_eq_smul_one]
  map_star' X := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, dr, dr, Pr_conj]
    congr 1; funext j
    by_cases h : j = k <;> simp [dc, h]

lemma dr_exp (X : Matrix κ κ ℂ) : exp (dr Q false k X) = dr Q false k (exp X) := by
  have h : Continuous (atH (p := p) Q k) :=
    LinearMap.continuous_of_finiteDimensional (atH Q k).toAlgHom.toLinearMap
  exact (map_exp_of_mem_ball (𝕂 := ℂ) (atH Q k) h X (by simp [expSeries_radius_eq_top])).symm

lemma norm_dr_le (hQ : Q * Q = 1) (hQ' : Qᴴ = Q) (X : Matrix κ κ ℂ) : ‖dr Q o k X‖ ≤ ‖X‖ := by
  have h1 : ‖dr Q false k X‖ ≤ ‖X‖ := NonUnitalStarAlgHom.norm_apply_le (atH Q k) X
  cases o
  · exact h1
  · have h2 : dr Q true k X = dr Q true k 1 * dr Q false k X := by
      rw [dr_mul _ _ hQ, one_mul]; rfl
    have h3 : ‖dr Q true k 1‖ ≤ 1 := by
      refine norm_le_one_of_unitary ?_
      have : (dr Q true k 1)ᴴ = dr Q true k 1 := by
        rw [dr, Pr_conj]; congr 1; funext j
        by_cases h : j = k
        · simp [dc, h]
        · by_cases h2 : j < k <;> simp [dc, h, h2, hQ']
      rw [this, dr_mul _ _ hQ, one_mul]; exact dr_one Q k
    rw [h2]
    exact (norm_mul_le _ _).trans ((mul_le_mul h3 h1 (norm_nonneg _) zero_le_one).trans
      (one_mul _).le)

/-- Independent evolutions of all folds. -/
lemma exp_sum_dr (Q : Matrix κ κ ℂ) (X : Fin p → Matrix κ κ ℂ) :
    exp (∑ k, dr Q false k (X k)) = Pr fun k => exp (X k) := by
  classical
  have key : ∀ s : Finset (Fin p), exp (∑ k ∈ s, dr Q false k (X k)) =
      Pr fun k => if k ∈ s then exp (X k) else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Pr_one]
    | insert a s ha ih =>
      have hc : Commute (dr Q false a (X a)) (∑ k ∈ s, dr Q false k (X k)) := by
        refine Commute.sum_right _ _ _ fun b hb => ?_
        have hab : a ≠ b := fun h => ha (h ▸ hb)
        show Pr _ * Pr _ = Pr _ * Pr _
        rw [Pr_mul, Pr_mul]; congr 1; funext j
        by_cases h1 : j = a
        · subst h1; simp [dc, hab]
        · by_cases h2 : j = b
          · subst h2; simp [dc, h1]
          · simp [dc, h1, h2]
      rw [Finset.sum_insert ha, exp_add_commute hc, ih, dr_exp, dr, Pr_mul]
      congr 1; funext j
      by_cases h1 : j = a
      · subst h1; simp [dc, ha]
      · simp [dc, h1]
  simpa using key Finset.univ

/-- Product of row vectors. -/
def Pv (r : Fin p → κ → ℂ) : (Fin p → κ) → ℂ := fun q => ∏ j, r j (q j)

lemma Pv_Pr (r : Fin p → κ → ℂ) (M : Fin p → Matrix κ κ ℂ) :
    Pv r ᵥ* Pr M = Pv fun j => r j ᵥ* M j := by
  funext q
  have : (Pv r ᵥ* Pr M) q = ∑ q' : Fin p → κ, ∏ j, r j (q' j) * M j (q' j) (q j) := by
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.prod_mul_distrib]; rfl
  rw [this]
  exact sum_prod_pi fun j x => r j x * M j x (q j)

end products

section glue
variable {n : Type*} [Fintype n] [DecidableEq n] {P : ℕ}

/-- The chain of the folds. -/
def gg (Y : Matrix n n ℂ) (R : Fin P → Matrix n n ℂ) : (Fin (P + 1) → n × n) → ℂ :=
  fun q => Y (q 0).1 (q (Fin.last P)).2 * ∏ k : Fin P, R k (q k.succ).1 (q k.castSucc).2

/-- Sum over all indices of the chain. -/
lemma sum_chain (f : (Fin (P + 1) → n × n) → ℂ) : ∑ q, f q = ∑ x₀ : n, ∑ y₀ : n,
    ∑ r : Fin P → n × n, f fun k => (Fin.cons (α := fun _ => n) x₀ (fun j => (r j).1) k,
      Fin.snoc (α := fun _ => n) (fun j => (r j).2) y₀ k) := by
  let e1 : (Fin (P + 1) → n × n) ≃ (Fin (P + 1) → n) × (Fin (P + 1) → n) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  let e2 : n × (Fin P → n) ≃ (Fin (P + 1) → n) := Fin.consEquiv fun _ => n
  let e3 : n × (Fin P → n) ≃ (Fin (P + 1) → n) := Fin.snocEquiv fun _ => n
  let e4 : (Fin P → n × n) ≃ (Fin P → n) × (Fin P → n) := Equiv.arrowProdEquivProdArrow _ _ _
  have h1 : ∑ q, f q = ∑ v : (Fin (P + 1) → n) × (Fin (P + 1) → n), f (e1.symm v) :=
    (e1.symm.sum_comp f).symm
  have h2 : ∑ v : (Fin (P + 1) → n) × (Fin (P + 1) → n), f (e1.symm v) =
      ∑ a : n × (Fin P → n), ∑ b : n × (Fin P → n), f (e1.symm (e2 a, e3 b)) := by
    rw [Fintype.sum_prod_type, ← e2.sum_comp]
    exact Finset.sum_congr rfl fun a _ => (e3.sum_comp fun y => f (e1.symm (e2 a, y))).symm
  rw [h1, h2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  have h3 : ∀ x' : Fin P → n, ∑ b : n × (Fin P → n), f (e1.symm (e2 (x₀, x'), e3 b)) =
      ∑ y₀, ∑ y', f (e1.symm (e2 (x₀, x'), e3 (y₀, y'))) := fun x' => Fintype.sum_prod_type _
  simp only [h3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  rw [← Fintype.sum_prod_type (f := fun v : (Fin P → n) × (Fin P → n) =>
    f (e1.symm (e2 (x₀, v.1), e3 (y₀, v.2)))), ← e4.sum_comp]
  rfl

/-- **Operators on the folds act on the links of the chain.** -/
lemma Pr_gg (A B : Fin (P + 1) → Matrix n n ℂ) (Y : Matrix n n ℂ) (R : Fin P → Matrix n n ℂ) :
    Pr (fun k => sl (A k) * sr (B k)) *ᵥ gg Y R =
      gg (A 0 * Y * B (Fin.last P)) fun k => A k.succ * R k * B k.castSucc := by
  funext q
  have he : ∀ (X Z : Matrix n n ℂ) (a b : n × n), (sl X * sr Z) a b = X a.1 b.1 * Z b.2 a.2 := by
    intro X Z a b
    rw [sl, sr, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; rfl
  have h1 : (Pr (fun k => sl (A k) * sr (B k)) *ᵥ gg Y R) q =
      ∑ q' : Fin (P + 1) → n × n, (∏ k, A k (q k).1 (q' k).1) * (∏ k, B k (q' k).2 (q k).2) *
        (Y (q' 0).1 (q' (Fin.last P)).2 * ∏ k : Fin P, R k (q' k.succ).1 (q' k.castSucc).2) := by
    refine Finset.sum_congr rfl fun q' _ => ?_
    simp only [Pr, he, Finset.prod_mul_distrib]; rfl
  rw [h1, sum_chain]
  have h2 : ∀ x₀ y₀ : n, ∀ r : Fin P → n × n,
      (∏ k, A k (q k).1 (Fin.cons (α := fun _ => n) x₀ (fun j => (r j).1) k)) *
        (∏ k, B k (Fin.snoc (α := fun _ => n) (fun j => (r j).2) y₀ k) (q k).2) *
        (Y (Fin.cons (α := fun _ => n) x₀ (fun j => (r j).1) 0)
          (Fin.snoc (α := fun _ => n) (fun j => (r j).2) y₀ (Fin.last P)) *
          ∏ k : Fin P, R k (Fin.cons (α := fun _ => n) x₀ (fun j => (r j).1) k.succ)
            (Fin.snoc (α := fun _ => n) (fun j => (r j).2) y₀ k.castSucc)) =
      (A 0 (q 0).1 x₀ * Y x₀ y₀ * B (Fin.last P) y₀ (q (Fin.last P)).2) *
        ∏ k : Fin P, A k.succ (q k.succ).1 (r k).1 * R k (r k).1 (r k).2 *
          B k.castSucc (r k).2 (q k.castSucc).2 := by
    intro x₀ y₀ r
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (n := P)
      (f := fun k => B k (Fin.snoc (α := fun _ => n) (fun j => (r j).2) y₀ k) (q k).2)]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc,
      Finset.prod_mul_distrib]
    ring
  simp only [h2, ← Finset.mul_sum]
  have h3 : ∑ r : Fin P → n × n, ∏ k : Fin P, A k.succ (q k.succ).1 (r k).1 *
      R k (r k).1 (r k).2 * B k.castSucc (r k).2 (q k.castSucc).2 =
      ∏ k : Fin P, (A k.succ * R k * B k.castSucc) (q k.succ).1 (q k.castSucc).2 := by
    rw [sum_prod_pi fun (k : Fin P) (x : n × n) => A k.succ (q k.succ).1 x.1 * R k x.1 x.2 *
      B k.castSucc x.2 (q k.castSucc).2]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [h3]
  simp only [← Finset.sum_mul]
  rw [gg]
  congr 1
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]

/-- Ordered product, the first factor to the right. -/
def oP : (n' : ℕ) → (Fin n' → Matrix n n ℂ) → Matrix n n ℂ
  | 0, _ => 1
  | k + 1, M => oP k (fun j => M j.succ) * M 0

/-- The trace on every fold. -/
def rr (n : Type*) [Fintype n] [DecidableEq n] (p : ℕ) : (Fin p → n × n) → ℂ :=
  Pv fun _ => vc (1 : Matrix n n ℂ)

lemma rr_sum (f : (Fin (P + 1) → n × n) → ℂ) :
    rr n (P + 1) ⬝ᵥ f = ∑ x : Fin (P + 1) → n, f fun k => (x k, x k) := by
  let e1 : (Fin (P + 1) → n × n) ≃ (Fin (P + 1) → n) × (Fin (P + 1) → n) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  have h1 : rr n (P + 1) ⬝ᵥ f = ∑ v : (Fin (P + 1) → n) × (Fin (P + 1) → n),
      (∏ k, (1 : Matrix n n ℂ) (v.1 k) (v.2 k)) * f fun k => (v.1 k, v.2 k) :=
    (e1.symm.sum_comp fun q => rr n (P + 1) q * f q).symm
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    have h0 : ∏ k, (1 : Matrix n n ℂ) (x k) (y k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj.symm)
    show (∏ k, (1 : Matrix n n ℂ) (x k) (y k)) * _ = 0
    rw [h0, zero_mul]
  · simp

/-- **The trace of a chain is a single trace.** -/
lemma rr_gg : ∀ (P : ℕ) (Y : Matrix n n ℂ) (R : Fin P → Matrix n n ℂ),
    rr n (P + 1) ⬝ᵥ gg Y R = (oP P R * Y).trace
  | 0, Y, R => by
    rw [rr_sum, oP, Matrix.one_mul, trace, ← (Equiv.funUnique (Fin 1) n).symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [gg, diag]
  | P + 1, Y, R => by
    rw [oP, Matrix.mul_assoc, ← rr_gg P (R 0 * Y) fun j => R j.succ, rr_sum, rr_sum,
      ← (Fin.consEquiv fun _ => n).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h : ∀ x₀ : n, gg Y R (fun k => ((Fin.consEquiv fun _ => n) (x₀, x) k,
        (Fin.consEquiv fun _ => n) (x₀, x) k)) =
        R 0 (x 0) x₀ * Y x₀ (x (Fin.last P)) * ∏ k : Fin P, R k.succ (x k.succ) (x k.castSucc) := by
      intro x₀
      have e0 : ∀ k : Fin (P + 1), (Fin.consEquiv fun _ : Fin (P + 2) => n) (x₀, x) k.succ = x k :=
        fun k => rfl
      have e1 : (Fin.consEquiv fun _ : Fin (P + 2) => n) (x₀, x) 0 = x₀ := rfl
      simp only [gg, Fin.prod_univ_succ (n := P), ← Fin.succ_last, e0, e1, Fin.castSucc_zero,
        ← Fin.succ_castSucc]
      ring
    simp only [h, ← Finset.sum_mul]
    rw [gg, Matrix.mul_apply]

lemma norm_oP {P : ℕ} (R : Fin P → Matrix n n ℂ) (hR : ∀ k, ‖R k‖ ≤ 1) : ‖oP P R‖ ≤ 1 := by
  induction P with
  | zero => exact norm_one_matrix_le
  | succ P ih =>
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul (ih _ fun k => hR _) (hR 0) (norm_nonneg _) zero_le_one).trans (one_mul 1).le

/-- Regrouping of the factors of a ring. -/
lemma oP_regroup : ∀ (P : ℕ) (A B : Fin (P + 1) → Matrix n n ℂ),
    oP (P + 1) (fun k => B k * A k) =
      B (Fin.last P) * oP P (fun k => A k.succ * B k.castSucc) * A 0
  | 0, A, B => by simp [oP]
  | P + 1, A, B => by
    have := oP_regroup P (fun k => A k.succ) fun k => B k.succ
    rw [oP, this, oP]
    simp only [Matrix.mul_assoc]; rfl

end glue

end ImpurityComplexity.Folds
