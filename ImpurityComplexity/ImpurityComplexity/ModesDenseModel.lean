import ImpurityComplexity.ModesSparse

/-!
# The auxiliary generator for sparse impurity Hamiltonians

`Pat S Z`: the set `Z` of matrix positions has at most `S` members in every row and every column;
`SuppIn Z A`: the entries of `A` outside `Z` vanish. `applies_genS`: if the Hamiltonians of a family
have their entries in such a set, the auxiliary generator is applied to a vector of dimension `N` in
`kgenS = N (8 (P + 1) S + 4 κ + 8 C κ + 7)` steps, without the factor `2^m` of `applies_genW`.
`applies_opS` is the same for the external operators.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Arith ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

/-- Positions of the matrix entries of an impurity operator in the occupation basis. -/
abbrev Pos (m : ℕ) := Finset (Fin m) × Finset (Fin m)

variable {m P S : ℕ}

/-- **At most `S` positions in every row and in every column.** -/
structure Pat (S : ℕ) (Z : Finset (Pos m)) : Prop where
  row : ∀ a, (Z.filter fun p => p.1 = a).card ≤ S
  col : ∀ b, (Z.filter fun p => p.2 = b).card ≤ S

/-- The entries of `A` outside `Z` vanish. -/
def SuppIn (Z : Finset (Pos m)) (A : IOp m) : Prop := ∀ p ∉ Z, A p.1 p.2 = 0

lemma card_univ_set (m : ℕ) : (Finset.univ : Finset (Finset (Fin m))).card = 2 ^ m := by
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- Every set of positions has at most `2^m` members in a row or column. -/
lemma Pat.dense (Z : Finset (Pos m)) : Pat (2 ^ m) Z where
  row a := by
    rw [← card_univ_set m]
    refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_coe.mpr
      (Finset.mem_univ _)) fun p hp q hq h => ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) h
  col b := by
    rw [← card_univ_set m]
    refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.mpr
      (Finset.mem_univ _)) fun p hp q hq h => ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext h (hp.2.trans hq.2.symm)

lemma Pat.min {Z : Finset (Pos m)} (h : Pat S Z) : Pat (min S (2 ^ m)) Z :=
  ⟨fun a => le_min (h.row a) ((Pat.dense Z).row a), fun b => le_min (h.col b) ((Pat.dense Z).col b)⟩

/-- The identity has one entry in every row and column. -/
lemma Pat.diag : Pat 1 (Finset.univ.image fun a : Finset (Fin m) => (a, a)) where
  row a := by
    refine Finset.card_le_one.mpr fun p hp q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    obtain ⟨⟨x, rfl⟩, hx⟩ := hp
    obtain ⟨⟨y, rfl⟩, hy⟩ := hq
    simp only at hx hy
    rw [hx, hy]
  col a := by
    refine Finset.card_le_one.mpr fun p hp q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    obtain ⟨⟨x, rfl⟩, hx⟩ := hp
    obtain ⟨⟨y, rfl⟩, hy⟩ := hq
    simp only at hx hy
    rw [hx, hy]

lemma Pat.mono {S' : ℕ} {Z : Finset (Pos m)} (h : Pat S Z) (hS : S ≤ S') : Pat S' Z :=
  ⟨fun a => (h.row a).trans hS, fun b => (h.col b).trans hS⟩

lemma suppIn_one : SuppIn (Finset.univ.image fun a : Finset (Fin m) => (a, a)) (1 : IOp m) := by
  intro p hp
  refine Matrix.one_apply_ne fun h => hp ?_
  exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl h⟩

/-- For Hermitian matrices a bound on the rows suffices. -/
lemma Pat.symm {Z : Finset (Pos m)} (h : ∀ a, (Z.filter fun p => p.1 = a).card ≤ S) :
    Pat S (Z.filter fun p => (p.2, p.1) ∈ Z) ∧
      ∀ A : IOp m, A.IsHermitian → SuppIn Z A → SuppIn (Z.filter fun p => (p.2, p.1) ∈ Z) A := by
  refine ⟨⟨fun a => ?_, fun b => ?_⟩, fun A hA hs p hp => ?_⟩
  · refine (Finset.card_le_card fun p hp => ?_).trans (h a)
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  · refine (Finset.card_le_card_of_injOn Prod.swap (fun p hp => ?_)
      (Prod.swap_injective.injOn)).trans (h b)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1.2, hp.2⟩
  · by_cases h1 : p ∈ Z
    · have h2 : (p.2, p.1) ∉ Z := fun h2 => hp (Finset.mem_filter.mpr ⟨h1, h2⟩)
      have h3 := hs _ h2
      rw [← hA.apply p.1 p.2, h3, star_zero]
    · exact hs p h1

/-! ## The rows of the operators -/

section rows
variable {κ : Type*} [Fintype κ] [LinearOrder κ] {Z : Finset (Pos m)}

/-- An operator with entries in `Z` as a combination of matrix units in `Z`. -/
lemma lin_combS {n n' : Type*} (φ : IOp m →ₗ[ℂ] Matrix n n' ℂ) {A : IOp m} (hA : SuppIn Z A) :
    φ A = ∑ p : Z, A p.1.1 p.1.2 • φ (Matrix.single p.1.1 p.1.2 (1 : ℂ)) := by
  rw [lin_comb φ A, Finset.sum_coe_sort Z
    fun p : Pos m => A p.1 p.2 • φ (Matrix.single p.1 p.2 (1 : ℂ))]
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
  rw [hA p hp, zero_smul]

/-- **An impurity operator with entries in `Z` has at most `S` entries in each row**, whether it
    acts from the left or from the right. -/
lemma card_supp_opS (hZ : Pat S Z) (left o : Bool) (k : Fin (P + 1))
    (x : (Fin (P + 1) → IS m) × Finset κ) :
    (supp (fun p : Z => opPart P m κ left o k (Matrix.single p.1.1 p.1.2 (1 : ℂ))) x).card ≤ S := by
  classical
  have hinj : ∀ q ∈ supp (fun p : Z =>
      opPart P m κ left o k (Matrix.single p.1.1 p.1.2 (1 : ℂ))) x, ∀ q' ∈ supp (fun p : Z =>
        opPart P m κ left o k (Matrix.single p.1.1 p.1.2 (1 : ℂ))) x, q.1.1 = q'.1.1 → q = q' := by
    rintro ⟨p, y⟩ hp ⟨p', y'⟩ hp' (e : p.1 = p'.1)
    rw [mem_supp] at hp hp'
    obtain ⟨-, h2⟩ := op_single_inj hp hp' (by rw [e])
    exact Prod.ext (Subtype.ext e) h2
  cases left
  · refine (Finset.card_le_card_of_injOn (fun q => q.1.1) (fun q hq => ?_) fun q hq q' hq' h =>
      hinj q hq q' hq' h).trans (hZ.col (x.1 k).2)
    rw [Finset.mem_coe, mem_supp] at hq
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨q.1.2, ((op_single_ne hq).2.2.2 rfl).1⟩)
  · refine (Finset.card_le_card_of_injOn (fun q => q.1.1) (fun q hq => ?_) fun q hq q' hq' h =>
      hinj q hq q' hq' h).trans (hZ.row (x.1 k).1)
    rw [Finset.mem_coe, mem_supp] at hq
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨q.1.2, ((op_single_ne hq).2.2.1 rfl).1⟩)

/-- The constant matrices of an impurity Hamiltonian with entries in `Z`. -/
noncomputable def impQS (P : ℕ) (κ : Type*) [Fintype κ] [LinearOrder κ] (Z : Finset (Pos m))
    (re : Bool) (p : (Fin (P + 1) × Bool) × Z) :
    Matrix ((Fin (P + 1) → IS m) × Finset κ) ((Fin (P + 1) → IS m) × Finset κ) ℂ :=
  impQ P m κ re (p.1, p.2.1)

lemma impPart_eqS (re : Bool) {h : IOp m} (hh : SuppIn Z h) :
    impPart P m κ re h = ∑ p, h p.2.1.1 p.2.1.2 • impQS P κ Z re p := by
  refine (impPart_eq re h).trans ((Fintype.sum_prod_type _).trans (Eq.trans ?_
    (Fintype.sum_prod_type _).symm))
  refine Finset.sum_congr rfl fun q _ => ?_
  let f : Pos m → Matrix ((Fin (P + 1) → IS m) × Finset κ) ((Fin (P + 1) → IS m) × Finset κ) ℂ :=
    fun p => h p.1 p.2 • impQ P m κ re (q, p)
  have h1 : ∑ p, f p = ∑ p ∈ Z, f p :=
    (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
      show h p.1 p.2 • _ = 0
      rw [hh p hp, zero_smul]).symm
  exact h1.trans (Finset.sum_coe_sort Z f).symm

/-- **An impurity Hamiltonian with entries in `Z` has at most `2 (P + 1) S` entries in each row** of
    the auxiliary model. -/
lemma card_supp_impS (hZ : Pat S Z) (re : Bool) (x : (Fin (P + 1) → IS m) × Finset κ) :
    (supp (impQS P κ Z re) x).card ≤ 2 * (P + 1) * S := by
  classical
  have h1 := Finset.card_le_mul_card_image (f := fun p => p.1.1) (supp (impQS P κ Z re) x) S
    fun q _ => by
      refine (Finset.card_le_card_of_injOn
        (t := supp (fun p : Z => opPart P m κ q.2 false q.1 (Matrix.single p.1.1 p.1.2 (1 : ℂ))) x)
          (fun p => (p.1.2, p.2)) (fun p hp => ?_) fun p hp p' hp' e => ?_).trans
            (card_supp_opS hZ q.2 false q.1 x)
      · rw [Finset.mem_coe, Finset.mem_filter, mem_supp] at hp
        obtain ⟨h1, rfl⟩ := hp
        rw [Finset.mem_coe, mem_supp]
        exact right_ne_zero_of_mul (a := ic re p.1.1) h1
      · rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
        simp only [Prod.mk.injEq] at e
        exact Prod.ext (Prod.ext (hp.2.trans hp'.2.symm) e.1) e.2
  refine h1.trans ?_
  have h2 : (Finset.image (fun p => p.1.1) (supp (impQS P κ Z re) x)).card ≤ 2 * (P + 1) := by
    refine (Finset.card_le_univ _).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  calc S * _ ≤ S * (2 * (P + 1)) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

end rows

/-! ## Application of the generator -/

section generator
variable {J : Type*} [Fintype J] [LinearOrder J]
variable {Ω : Type*} {U : Set (Ω → ℂ)} {R μ : ℝ} {Z : Finset (Pos m)}

/-- Steps for the application of an external operator with at most `S` entries in a row. -/
def kopS (N S : ℕ) : ℕ := N * (4 * S + 1)

/-- **Application of an external operator** with entries in `Z`. -/
lemma applies_opS (hZ : Pat S Z) (hS : S ≤ 2 ^ m) (left o : Bool) (k : Fin (P + 1)) {A : Ω → IOp m}
    (hA : mEnt A ⊆ U) (hs : ∀ ω, SuppIn Z (A ω)) (hA1 : ∀ ω p r, ‖A ω p r‖ ≤ 1) (h1R : 1 ≤ R)
    {N : ℕ} (hN : Fintype.card (AuxIxF m P J) = N) :
    Applies R μ U (fun ω => opPart P m (Mode P J) left o k (A ω)) (kopS N S) (2 + m)
      (1 + 2 ^ m) := by
  have h := applies_sparse (S := U) (R := R) (μ := μ) (s := S) (D := m) (c := 1)
    (x := fun (p : Z) ω => A ω p.1.1 p.1.2)
    (Q := fun p => opPart P m (Mode P J) left o k (Matrix.single p.1.1 p.1.2 (1 : ℂ)))
    (fun p => mEnt_sub.mp hA p.1.1 p.1.2) (fun p => op_gmat _ left o k p.1)
    (fun p => op_entry_le _ left o k p.1) zero_le_one (fun p ω => hA1 ω p.1.1 p.1.2) h1R
    (card_supp_opS hZ left o k) hS
  rw [hN] at h
  rw [funext fun ω => lin_combS (opPart P m (Mode P J) left o k) (hs ω)]
  refine h.weaken ?_
  have : (S : ℝ) ≤ 2 ^ m := by exact_mod_cast hS
  linarith

/-- Steps for the application of the generator when the Hamiltonian has at most `S` entries in a
    row. -/
def kgenS (N P S κ C : ℕ) : ℕ := N * (8 * (P + 1) * S + 4 * κ + 8 * (C * κ) + 7)

/-- **Application of the generator** for a Hamiltonian with entries in `Z`. -/
lemma applies_genWS (hZ : Pat S Z) (hS : S ≤ 2 ^ m) (re : Bool) {h : Ω → IOp m} (hh : mEnt h ⊆ U)
    (hs : ∀ ω, SuppIn Z (h ω)) {z : Mode P J → Ω → ℂ}
    {x y : Fin ((P + 1) * (4 * m)) × Mode P J → Ω → ℂ} (hz : ∀ k, z k ∈ U) (hx : ∀ p, x p ∈ U)
    (hy : ∀ p, y p ∈ U) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hhB : ∀ ω p q, ‖h ω p q‖ ≤ B)
    (hzr : ∀ k ω, ‖z k ω‖ ≤ r) (hxr : ∀ p ω, ‖x p ω‖ ≤ r) (hyr : ∀ p ω, ‖y p ω‖ ≤ r) (h1R : 1 ≤ R)
    {N κ C D : ℕ} (hN : Fintype.card (AuxIxF m P J) = N) (hκ : Fintype.card (Mode P J) = κ)
    (hC : (P + 1) * (4 * m) = C) (hD1 : 2 * (P + 1) * 2 ^ m ≤ 2 ^ D) (hD2 : κ ≤ 2 ^ D)
    (hD3 : C * κ ≤ 2 ^ D) :
    Applies R μ U (fun ω => genW re (h ω) (fun k => z k ω) (fun p => x p ω) (fun p => y p ω))
      (kgenS N P S κ C) (D + 5) (cgen P m κ C B r) := by
  subst hC
  have hQ : GMat (Pr fun _ : Fin (P + 1) => sp (pp m)) := .Pr fun _ => GMat.parity.sp
  have hQ' : RowMono (Pr fun _ : Fin (P + 1) => sp (pp m)) := .Pr fun _ => RowMono.sp_pp m
  have hC : ∀ c, GMat (cplOp P m (Mode P J) c) := fun c =>
    ((GMat.parity.sp).dr ((GMat.dd _ _).eo _ _) _ _).ext
  have hC' : ∀ c, RowMono (cplOp P m (Mode P J) c) := fun c =>
    ((RowMono.sp_pp m).dr (RowMono.eo_dd _ _ _) _ _).ext
  have hcard : Fintype.card (Fin ((P + 1) * (4 * m)) × Mode P J) = (P + 1) * (4 * m) * κ := by
    rw [Fintype.card_prod, Fintype.card_fin, hκ]
  have a1 := applies_sparse (S := U) (R := R) (μ := μ) (s := 2 * (P + 1) * S) (D := D) (c := B)
    (x := fun (p : (Fin (P + 1) × Bool) × Z) ω => h ω p.2.1.1 p.2.1.2)
    (Q := impQS P (Mode P J) Z re) (fun p => mEnt_sub.mp hh p.2.1.1 p.2.1.2)
    (fun p => (op_gmat _ p.1.2 false p.1.1 p.2.1).smul (ic_gauss re p.1))
    (fun p i j => by
      rw [impQS, impQ, Matrix.smul_apply, smul_eq_mul, norm_mul]
      exact Quench.mul_le_one' (norm_ic re p.1) (norm_nonneg _) (op_entry_le _ _ _ _ _ i j))
    hB (fun p ω => hhB ω p.2.1.1 p.2.1.2) h1R (card_supp_impS hZ re)
    ((Nat.mul_le_mul_left _ hS).trans hD1)
  have a2 := applies_sparse (S := U) (R := R) (μ := μ) (s := κ) (D := D) (c := r) (x := z)
    (Q := fun k => efd (Pr fun _ => sp (pp m)) k * ef (Pr fun _ => sp (pp m)) k) hz
    (fun k => (hQ.efd k).mul (hQ.ef k))
    (fun k => Quench.entry_le (norm_mul_one' (norm_efd_one k) (norm_ef_one k)))
    hr hzr h1R (fun i => (card_supp_le (fun k => (hQ'.efd k).mul (hQ'.ef k)) i).trans hκ.le) hD2
  have a3 := applies_sparse (S := U) (R := R) (μ := μ) (s := (P + 1) * (4 * m) * κ) (D := D)
    (c := r) (x := x)
    (Q := fun p => cplOp P m (Mode P J) p.1 * ef (Pr fun _ => sp (pp m)) p.2) hx
    (fun p => (hC p.1).mul (hQ.ef p.2))
    (fun p => Quench.entry_le (norm_mul_one' (norm_cplOp_le _ p.1) (norm_ef_one p.2)))
    hr hxr h1R (fun i => (card_supp_le (fun p : Fin ((P + 1) * (4 * m)) × Mode P J =>
      (hC' p.1).mul (hQ'.ef p.2)) i).trans hcard.le) hD3
  have a4 := applies_sparse (S := U) (R := R) (μ := μ) (s := (P + 1) * (4 * m) * κ) (D := D)
    (c := r) (x := y)
    (Q := fun p => cplOp P m (Mode P J) p.1 * efd (Pr fun _ => sp (pp m)) p.2) hy
    (fun p => (hC p.1).mul (hQ.efd p.2))
    (fun p => Quench.entry_le (norm_mul_one' (norm_cplOp_le _ p.1) (norm_efd_one p.2)))
    hr hyr h1R (fun i => (card_supp_le (fun p : Fin ((P + 1) * (4 * m)) × Mode P J =>
      (hC' p.1).mul (hQ'.efd p.2)) i).trans hcard.le) hD3
  have a5 := (a1.mono (d' := 2 + D + 1 + 1) subset_rfl le_rfl (by omega)).add
    ((a2.mono (d' := 2 + D + 1) subset_rfl le_rfl (by omega)).add (a3.add a4))
  rw [hN] at a5
  have e1 : ∀ ω, ∑ p : (Fin (P + 1) × Bool) × Z, h ω p.2.1.1 p.2.1.2 • impQS P (Mode P J) Z re p =
      impPart P m (Mode P J) re (h ω) := fun ω => (impPart_eqS re (hs ω)).symm
  simp only [e1] at a5
  refine (a5.weaken ?_).mono subset_rfl (le_of_eq ?_) (by omega)
  · have h2 : ((2 * (P + 1) * S : ℕ) : ℝ) ≤ 2 * (P + 1) * 2 ^ m := by
      exact_mod_cast Nat.mul_le_mul_left _ hS
    have h3 := mul_le_mul_of_nonneg_right h2 hB
    rw [cgen]; push_cast at h3 ⊢; linarith
  · unfold kgenS; ring

end generator

/-- Application of the auxiliary generator when its coefficients are known, for a Hamiltonian with
    entries in `Z`. -/
lemma applies_genS {J : Type*} [Fintype J] [LinearOrder J] {Ω : Type*} {U : Set (Ω → ℂ)}
    {R μ q : ℝ} {G' : Ω → Fam J m} {β : Ω → ℝ} {Z : Finset (Pos m)} {N κ C D : ℕ}
    (hκ : Fintype.card (Mode P J) = κ) (hC : (P + 1) * (4 * m) = C) (hZ : Pat S Z)
    (hS : S ≤ 2 ^ m) (K : NKnown G' U β q R μ) (re : Bool) {h : Ω → IOp m} (hh : mEnt h ⊆ U)
    (hs : ∀ ω, SuppIn Z (h ω)) {lam : Ω → Fin m → ℂ} (hl1 : ∀ ω α, ‖lam ω α‖ ≤ 1)
    (hU : coefs P G' β re lam ⊆ U) {B : ℝ} (hB : 0 ≤ B) (hhB : ∀ ω, ‖h ω‖ ≤ B)
    (hN : Fintype.card (AuxIxF m P J) = N) (hD1 : 2 * (P + 1) * 2 ^ m ≤ 2 ^ D) (hD2 : κ ≤ 2 ^ D)
    (hD3 : C * κ ≤ 2 ^ D) :
    Applies R μ U (fun ω => auxGenF (G' ω) P (β ω) re (h ω) (lam ω)) (kgenS N P S κ C) (D + 5)
      (cgen P m κ C B (q * (1 + q))) := by
  have npre : ∀ (c : Fin ((P + 1) * (4 * m))) ω, ‖pre (P := P) (lam ω) re c‖ ≤ 1 := fun c ω =>
    norm_clF (hl1 ω) _ _ _
  simp only [auxGenF_genW]
  refine applies_genWS (z := fun k ω => fz (G' ω) P re k)
    (x := fun p ω => pre (lam ω) re p.1 * ampX (G' ω) p.1 p.2)
    (y := fun p ω => pre (lam ω) re p.1 * ampY (G' ω) (β ω) re p.1 p.2) hZ hS re hh hs
    (fun k => hU (.inl ⟨k, rfl⟩)) (fun p => hU (.inr (.inl ⟨p, rfl⟩)))
    (fun p => hU (.inr (.inr ⟨p, rfl⟩))) hB (by linarith [K.one_le_r])
    (fun ω i j => Quench.entry_le (hhB ω) i j) (fun k ω => (K.norm_z ω re k).trans K.q_le)
    (fun p ω => ?_) (fun p ω => ?_) K.one_le_R hN hκ hC hD1 hD2 hD3
  · rw [norm_mul]
    exact (Quench.mul_le_one' (npre _ ω) (norm_nonneg _) (K.norm_x ω _ _)).trans K.one_le_r
  · rw [norm_mul]
    exact (mul_le_mul (npre _ ω) (K.norm_y ω re _ _) (norm_nonneg _) zero_le_one).trans
      (one_mul _).le

end ImpurityComplexity.Folds
